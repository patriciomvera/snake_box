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
private def s2746862 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15771959336) (lf 57349) (lf 57349)) (lf 1433763) (lf 14027432081) (lf 3080296)) (node (node (lf 918828892453707908) (lf 17047576702) (lf 918828892453707908) (lf 918828892453707908)) (lf 12282388627) (lf 123709890977949) (lf 3211543)) (node (lf 120407194820755) (lf 1135011022429847708) (lf 59930162520101) (lf 3318163)) (node (lf 55528894275589) (lf 15503777927) (lf 16980484301) (lf 10469269532))) (node (node (node (lf 1089541) (lf 116560447045686) (lf 1089541) (lf 1089541)) (lf 11611185293) (lf 1794259) (lf 68727732019293)) (node (lf 1204243) (lf 1396149973036711958) (lf 9298167940976811344028) (lf 3195179)) (node (lf 8117414157133615890572) (lf 105015911309471) (lf 57731273482279) (lf 3342701)) (node (lf 56628003282983) (lf 1794253) (lf 9372022478413690945710) (lf 10940039198))) (node (node (node (lf 13221798021) (lf 876611) (lf 13221798021) (lf 13221798021)) (lf 12819243183) (lf 14967005383) (lf 1720444884831944766)) (node (lf 14295408787) (lf 94905178124558541550665754) (lf 15101321375) (lf 3424567)) (node (lf 53328528793629) (lf 565315) (lf 9076870067985174806694) (lf 3506553)) (node (lf 127005875298439) (lf 14832738501) (lf 811059) (lf 12080021539))) (node (node (node (lf 1122313) (lf 126458870415456) (lf 1122313) (lf 1122313)) (lf 11879702697) (lf 14967070875) (lf 141304291885280)) (node (lf 10805747849) (lf 8389107765) (lf 141302345490653) (lf 3293511)) (node (lf 1335331) (lf 15369543813) (lf 893035) (lf 86871082516496)) (node (lf 101716705222823) (lf 16040714439) (lf 1859763) (lf 1925155)))) (node (node (node (node (lf 548883) (lf 12080144436) (lf 548883) (lf 548883)) (lf 1053944579064430754) (lf 1843409) (lf 8389615675)) (node (lf 96217938927759) (lf 1387141674136125460) (lf 123709890928845) (lf 3522847)) (node (lf 981886983818403986) (lf 8523341883) (lf 13134568226422340206628) (lf 3375461)) (node (lf 99517145063557) (lf 15637995657) (lf 139104127590573) (lf 100066027552796))) (node (node (node (lf 2483200005) (lf 12214689846) (lf 2483200005) (lf 2483200005)) (lf 1433647) (lf 6241820755) (lf 1711436585126035516)) (node (lf 14161240211) (lf 855785096552530086) (lf 1826911) (lf 3457327)) (node (lf 34636831121431) (lf 140200551833775) (lf 13208364209916567371814) (lf 3342703)) (node (lf 56628540203047) (lf 1925327) (lf 15906513073) (lf 10603749406))) (node (node (node (lf 4764803079) (lf 16912449603) (lf 4764803079) (lf 4764803079)) (lf 11745419407) (lf 16510599378) (lf 141304358756543)) (node (lf 10537312389) (lf 16845889723) (lf 17114587355) (lf 3375425)) (node (lf 6509830173) (lf 1614019) (lf 7047274537) (lf 3375485)) (node (lf 8486322021408760414342) (lf 14832738445) (lf 2056437) (lf 548899))) (node (node (node (lf 11342520455) (lf 139653010145376) (lf 11342520455) (lf 11342520455)) (lf 11879653521) (lf 68725987057755) (lf 3227907)) (node (lf 10738630792) (lf 33538661785629) (lf 141302345474209) (lf 3244363)) (node (lf 811043) (lf 8412670172895966150788) (lf 1941739) (lf 98965710602256)) (node (lf 8560118009301034123428) (lf 16040714383) (lf 16980549845) (lf 16912769148)))) (node (node (node (node (lf 1335429) (lf 125356405981236) (lf 1335429) (lf 1335429)) (lf 4094009381) (lf 1728595) (lf 17114833147)) (node (lf 927837191354318991) (lf 6936804533563976614036) (lf 123709890863261) (lf 3211559)) (node (lf 121506840682651) (lf 4228243487) (lf 134705543946405) (lf 3539301)) (node (lf 125906229436549) (lf 127556637982856) (lf 69826438291503) (lf 123155772080156))) (node (node (node (lf 10000343173) (lf 14227767363) (lf 10000343173) (lf 10000343173)) (lf 7449485359) (lf 117112149942421) (lf 9445872513900345131196)) (node (lf 46732801122323) (lf 1107989974287311014) (lf 69825364451359) (lf 3375413)) (node (lf 122608365609119) (lf 1144019321196232862) (lf 131407277777063) (lf 3424627)) (node (lf 100617059377319) (lf 1679437) (lf 1153052362330144944) (lf 125354929586206))) (node (node (node (lf 79187223900077411688054791) (lf 123159530176596) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 1450033) (lf 794709) (lf 9445881521099733975230)) (node (lf 14295408773) (lf 4094124085) (lf 14966972575) (lf 3522881)) (node (lf 123705863954589) (lf 1613893) (lf 1908967) (lf 3506557)) (node (lf 57727112241189) (lf 7449747535) (lf 2056439) (lf 14227767331))) (node (node (node (lf 11342520453) (lf 139653278580836) (lf 11342520453) (lf 11342520453)) (lf 3959857203) (lf 53332555767837) (lf 3326211)) (node (lf 101165808386184) (lf 139100906021045) (lf 9445746397716005126304) (lf 3277139)) (node (lf 1859747) (lf 1695943) (lf 1941613) (lf 116557896908816)) (node (lf 8560118009301034107016) (lf 53331750395921) (lf 16443416757) (lf 100066832859176)))) (node (node (node (node (lf 1597575) (lf 138550545711156) (lf 1597575) (lf 1597575)) (lf 12685025453) (lf 12470404363979179180050) (lf 17114816699)) (node (lf 7674638247921714299016) (lf 9002857884217955877012) (lf 139103053717661) (lf 3408169)) (node (lf 121508719763613) (lf 69823216705567) (lf 9003056068993060733092) (lf 3457383)) (node (lf 8412526037914533249156) (lf 647235) (lf 16040911055) (lf 15771861020))) (node (node (node (lf 11074117765) (lf 15301640259) (lf 11074117765) (lf 11074117765)) (lf 4228243471) (lf 990909030104334484) (lf 9445872510601273245884)) (node (lf 10182836931262867980292) (lf 12416639145) (lf 140202833862875) (lf 3506485)) (node (lf 999903581619609742) (lf 1441185969645944864) (lf 9076870068535266394278) (lf 3408249)) (node (lf 127005875314855) (lf 7315628109) (lf 1153051262549885104) (lf 138549069316126))) (node (node (node (lf 11208351879) (lf 15772319828) (lf 11208351879) (lf 11208351879)) (lf 3288702993) (lf 104576584825608357357961242) (lf 17249067261)) (node (lf 7822230220957683957892) (lf 68723570860085) (lf 1843297) (lf 3293509)) (node (lf 15100813469) (lf 15369609413) (lf 15638241449) (lf 3408255)) (node (lf 10920940888539839889416) (lf 14027448519) (lf 2056419) (lf 15301640227))) (node (node (node (lf 1384585) (lf 139653412798566) (lf 1384585) (lf 1384585)) (lf 12282405043) (lf 68725718491165) (lf 3383707)) (node (lf 120407194837147) (lf 139100905971869) (lf 15504023779) (lf 3293529)) (node (lf 29139809902597) (lf 15503777927) (lf 13429788191944845393964) (lf 15771762704)) (node (lf 1433773) (lf 123709085573265) (lf 17114783927) (lf 123156577386536))))) (node (node (node (node (node (lf 286725) (lf 138549740404776) (lf 286725) (lf 286725)) (lf 1925295) (lf 15101206733) (lf 2056315)) (node (node (lf 43432789811215) (lf 139654889193596) (lf 43432789811215) (lf 43432789811215)) (lf 12550824083) (lf 139103053766869) (lf 3277079)) (node (lf 120409073901723) (lf 1564735) (lf 59930430971941) (lf 3408225)) (node (lf 88255274378863047984037892) (lf 14027382981) (lf 16980484269) (lf 10940022812))) (node (node (node (lf 1409359877) (lf 123157516910646) (lf 1409359877) (lf 1409359877)) (lf 15906218149) (lf 1728659) (lf 1711436586065690716)) (node (lf 1543675923) (lf 1396146124410372118) (lf 9298167940976811278492) (lf 3244331)) (node (lf 1302559) (lf 140200551866551) (lf 61029942616103) (lf 3162479)) (node (lf 30239321546759) (lf 1925325) (lf 16040960233) (lf 92369580261406))) (node (node (node (lf 7231862348606289805445) (lf 1925187) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11879702671) (lf 16577716423) (lf 1720444884026638398)) (node (lf 99516339626131) (lf 12819341499) (lf 140202833862863) (lf 3522871)) (node (lf 2214846481) (lf 581699) (lf 1908841) (lf 3539321)) (node (lf 6715398561535624495238) (lf 15906480325) (lf 679987) (lf 12080930868))) (node (node (node (lf 1188959098322862084) (lf 15033262176) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 11879702673) (lf 14698569883) (lf 3162371)) (node (lf 12416458901) (lf 4094009373) (lf 141302345490593) (lf 3342663)) (node (lf 303139) (lf 125908377247941) (lf 909419) (lf 9663963152)) (node (lf 97318121824393) (lf 13893165199) (lf 1728691) (lf 1335403)))) (node (node (node (node (lf 9518817198302440767492) (lf 13087703092) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3288703013) (lf 15101206673) (lf 8523833435)) (node (lf 113810124972175) (lf 1387137825643986964) (lf 139103322218709) (lf 3178789)) (node (lf 981886983952621714) (lf 4228309039) (lf 13134550210374361710628) (lf 3391845)) (node (lf 125906229469349) (lf 15637979273) (lf 9298226494919463764140) (lf 10469531676))) (node (node (node (lf 4630683653) (lf 15772074038) (lf 4630683653) (lf 4630683653)) (lf 3288719399) (lf 5704933397) (lf 141304224522429)) (node (lf 945853788618653843) (lf 9076653869361651925158) (lf 69825498701915) (lf 3178801)) (node (lf 52229017165847) (lf 140200551833759) (lf 13208337187768711561254) (lf 3482023)) (node (lf 56628540137479) (lf 1794243) (lf 17248886961) (lf 13087522846))) (node (node (node (lf 2617434119) (lf 16913031292) (lf 2617434119) (lf 2617434119)) (lf 16040452263) (lf 16510501062) (lf 140203773386943)) (node (lf 12147990677) (lf 12550824091) (lf 14967070879) (lf 3408193)) (node (lf 6509830161) (lf 1630403) (lf 7047258153) (lf 3391869)) (node (lf 8486322024707295297670) (lf 15906480269) (lf 2007267) (lf 1597475))) (node (node (node (lf 1122439) (lf 126459138850916) (lf 1122439) (lf 1122439)) (lf 797232803100295312) (lf 68725718605909) (lf 3252619)) (node (lf 12349341844) (lf 68723570810925) (lf 1153045214564942032) (lf 3260747)) (node (lf 1351843) (lf 1630279) (lf 1958123) (lf 100065222246416)) (node (lf 8560081976655523119240) (lf 8781650092566125265038) (lf 16980549813) (lf 17046683683)))) (node (node (node (node (lf 1597573) (lf 126455917625396) (lf 1597573) (lf 1597573)) (lf 7315234853) (lf 6107603027) (lf 16980599003)) (node (lf 927837191354310790) (lf 9002857885867424759972) (lf 139103322218653) (lf 3227943)) (node (lf 121506572230805) (lf 8523341871) (lf 9003074085041039229124) (lf 3359079)) (node (lf 6641602578041397330052) (lf 127557309087880) (lf 13503516619794991923246) (lf 125354795368476))) (node (node (node (lf 11074084997) (lf 14228676692) (lf 11074084997) (lf 11074084997)) (lf 4228243495) (lf 134705007206597) (lf 9445872513900345000124)) (node (lf 29139004465157) (lf 1107989974220161190) (lf 69825364353055) (lf 3391797)) (node (lf 122608365592719) (lf 1441185969645944864) (lf 128108608413863) (lf 3539315)) (node (lf 96218610196615) (lf 7315529805) (lf 1071986469257216176) (lf 126454441230366))) (node (node (node (lf 9597689991) (lf 125358553464916) (lf 9597689991) (lf 9597689991)) (lf 3288719401) (lf 23086235732) (lf 9445881521099197104318)) (node (lf 14295670933) (lf 4094124061) (lf 17114587295) (lf 3547567)) (node (lf 10805829777) (lf 55531042021381) (lf 15638257833) (lf 3539325)) (node (lf 26940786647049) (lf 6375989319) (lf 2023651) (lf 14228414548))) (node (node (node (lf 1122437) (lf 15435915366) (lf 1122437) (lf 1122437)) (lf 3557187603) (lf 68725987057693) (lf 3350935)) (node (lf 1269787) (lf 139100906021021) (lf 1153045214564843680) (lf 3391829)) (node (lf 1351717) (lf 15503843527) (lf 68726792429645) (lf 123154966773776)) (node (lf 385069) (lf 15101206735) (lf 1135041811574325428) (lf 11274838056)))) (node (node (node (node (lf 1335443) (lf 139650057355316) (lf 1335443) (lf 1335443)) (lf 11879686285) (lf 1745107) (lf 16846119099)) (node (lf 7674638256168252850316) (lf 9002857885867424645268) (lf 139103053652125) (lf 3457321)) (node (lf 121506572181645) (lf 34638307647519) (lf 9003074083391570215076) (lf 3539303)) (node (lf 8412526040113556504708) (lf 12175328519692063703106) (lf 16040911023) (lf 138548935098396))) (node (node (node (lf 13221601413) (lf 15302418532) (lf 13221601413) (lf 13221601413)) (lf 7449600047) (lf 1098999269653364884) (lf 2089087)) (node (lf 10182981046450943836164) (lf 12416622761) (lf 123710025195679) (lf 3522869)) (node (lf 999903581552459918) (lf 175926021586976) (lf 8781695141208057757862) (lf 3424633)) (node (lf 127004935774343) (lf 14027432133) (lf 1007715) (lf 139648580960286))) (node (node (node (lf 13355835527) (lf 138552693194836) (lf 13355835527) (lf 13355835527)) (lf 3288670225) (lf 14967087323) (lf 141304359002337)) (node (lf 30238650327059) (lf 68723570860061) (lf 6510338141) (lf 3342661)) (node (lf 123705863938193) (lf 13758931077) (lf 15638241449) (lf 3441023)) (node (lf 10920940892388331929608) (lf 14966989007) (lf 2056403) (lf 15302156388))) (node (node (node (lf 112709673787525) (lf 16912449643) (lf 112709673787525) (lf 112709673787525)) (lf 12550840499) (lf 105180088500219139439820828) (lf 3522823)) (node (lf 102814874558611) (lf 139100905906333) (lf 8634112179769926238370) (lf 3391835)) (node (lf 55528894308389) (lf 15503843527) (lf 16980484325) (lf 138548129792016)) (node (lf 1417379) (lf 14027448465) (lf 2023655) (lf 125355600674856))))) (node (node (node (node (node (lf 548869) (lf 139649252048936) (lf 548869) (lf 548869)) (lf 1532067) (lf 123709085556881) (lf 8523849851)) (node (lf 87420906365063) (lf 1482805) (lf 121510733455517) (lf 3326231)) (node (lf 981871590655615122) (lf 4228341815) (lf 59930162274341) (lf 3490145)) (node (lf 99517413531813) (lf 13356277897) (lf 15906480301) (lf 92369446043676))) (node (node (node (lf 2483101701) (lf 125356540198966) (lf 2483101701) (lf 2483101701)) (lf 15906349229) (lf 14698569875) (lf 1711436586065690684)) (node (lf 5570207763) (lf 1396149973036613654) (lf 9298154428528259072156) (lf 3309867)) (node (lf 18144022454295) (lf 140200551866527) (lf 61029808365639) (lf 3211631)) (node (lf 56628540153895) (lf 1695939) (lf 16040960209) (lf 98966650126366))) (node (node (node (lf 1105927) (lf 1597547) (lf 1105927) (lf 1105927)) (lf 16040468655) (lf 135254830104774) (lf 14093884496544365527102)) (node (lf 117108525670547) (lf 12685107355) (lf 123710025097375) (lf 3359035)) (node (lf 6509830175) (lf 680003) (lf 7047274597) (lf 3187075)) (node (lf 8486322024707362447522) (lf 13758931085) (lf 1666398938913718322) (lf 12214255651))) (node (node (node (lf 9731907719) (lf 15772418144) (lf 9731907719) (lf 9731907719)) (lf 11879686313) (lf 9224371956933029675162) (lf 3187075)) (node (lf 12416360585) (lf 8389107757) (lf 141302345474257) (lf 3162443)) (node (lf 319523) (lf 125907840311429) (lf 876643) (lf 10939924496)) (node (lf 128104984289447) (lf 16040845519) (lf 9224480056518695862450) (lf 1925283)))) (node (node (node (node (lf 1106053) (lf 116560312827956) (lf 1106053) (lf 1106053)) (lf 4094042157) (lf 1712273) (lf 8523833403)) (node (lf 783713206245908614) (lf 1387141674136010772) (lf 123709890928797) (lf 3227941)) (node (lf 1286173) (lf 4228309023) (lf 130307766132933) (lf 3424613)) (node (lf 125905424130181) (lf 127557309087940) (lf 1957999) (lf 13087506460))) (node (node (node (lf 4630814725) (lf 138550679928886) (lf 4630814725) (lf 4630814725)) (lf 4228259887) (lf 6241820693) (lf 139104127525053)) (node (lf 1220629) (lf 1107989974287311026) (lf 69825498701903) (lf 3211569)) (node (lf 52229017165839) (lf 860289795624386718) (lf 13208364209916567142438) (lf 3359091)) (node (lf 88858040197222780681601030) (lf 1925339) (lf 15638077617) (lf 116558836432926))) (node (node (node (lf 4764917767) (lf 17046683715) (lf 4764917767) (lf 4764917767)) (lf 12819226767) (lf 16510599366) (lf 9445881521099734106334)) (node (lf 14295474325) (lf 16845856923) (lf 140202699612319) (lf 3440961)) (node (lf 10805829789) (lf 1728707) (lf 15638257893) (lf 3416479)) (node (lf 1384489) (lf 8707854109071898083468) (lf 2007251) (lf 1335363))) (node (node (node (lf 9731907717) (lf 15772450916) (lf 9731907717) (lf 9731907717)) (lf 1466419) (lf 68725718605853) (lf 3260675)) (node (lf 12349243528) (lf 68723570810909) (lf 1013431976714698912) (lf 3293515)) (node (lf 1368227) (lf 56630151012359) (lf 1925347) (lf 9664225296)) (node (lf 8560118005452542083208) (lf 1712209) (lf 16443547861) (lf 17046986878)))) (node (node (node (node (lf 1204359) (lf 12080472116) (lf 1204359) (lf 1204359)) (lf 7315365933) (lf 5704933395) (lf 16980598971)) (node (lf 88520417992841) (lf 9002857885867424759956) (lf 139103053717709) (lf 3309863)) (node (lf 103914386186381) (lf 8523341855) (lf 9003074085041039229092) (lf 3408231)) (node (lf 8412526040113757855906) (lf 127557309071496) (lf 13503584176538449985582) (lf 126454307012636))) (node (node (node (lf 13221568645) (lf 15033172035) (lf 13221568645) (lf 13221568645)) (lf 3154436111) (lf 121510330671253) (lf 9445872513899808129212)) (node (lf 46732801187861) (lf 101717107974313) (lf 12913153249393756454942) (lf 3424565)) (node (lf 999887088878043278) (lf 175926021685296) (lf 131407143297191) (lf 3252619)) (node (lf 127005338443943) (lf 6241755205) (lf 1153052362329948336) (lf 10604077086))) (node (node (node (lf 11208302727) (lf 126458065109076) (lf 11208302727) (lf 11208302727)) (lf 3288719377) (lf 6376104027) (lf 9445881518900173848766)) (node (lf 117110136348821) (lf 8389107771) (lf 140202699514015) (lf 3178821)) (node (lf 15100813471) (lf 11953868503918561476612) (lf 15638257833) (lf 3359103)) (node (lf 10920688686960707141640) (lf 7449731143) (lf 2023635) (lf 15033172003))) (node (node (node (lf 11342585993) (lf 15772467302) (lf 11342585993) (lf 11342585993)) (lf 3959873587) (lf 68725718556749) (lf 3416479)) (node (lf 10404369013426366930962) (lf 103915996946589) (lf 1153045214430625952) (lf 3490133)) (node (lf 29140078370853) (lf 1892551) (lf 68726792429613) (lf 125353990062096)) (node (lf 385059) (lf 1712335) (lf 17114783975) (lf 13087604776)))) (node (node (node (node (lf 1597587) (lf 12214362166) (lf 1597587) (lf 1597587)) (lf 15906250925) (lf 14698586323) (lf 9372081034554964132026)) (node (lf 7674638256168252850312) (lf 1499191) (lf 9298167940976811344076) (lf 3522857)) (node (lf 8117288054694580748428) (lf 69823216672815) (lf 9003074085041038983332) (lf 3178861)) (node (lf 1368103) (lf 1695949) (lf 17114718415) (lf 139648446742556))) (node (node (node (lf 11074183301) (lf 15435874371) (lf 11074183301) (lf 11074183301)) (lf 91277957943850287122137102) (lf 1098995421161226388) (lf 1720444884832075870)) (node (lf 10537312403) (lf 101717040857256) (lf 15101321423) (lf 3359031)) (node (lf 1318945) (lf 175925887369248) (lf 9076843046387410583718) (lf 3449251)) (node (lf 100617059360903) (lf 14832771277) (lf 1007699) (lf 11274616867))) (node (node (node (lf 13356032135) (lf 139652204838996) (lf 13356032135) (lf 13356032135)) (lf 11215841098488869093392) (lf 14832853147) (lf 17249067233)) (node (lf 30238650327047) (lf 4094074925) (lf 6510321697) (lf 3162439)) (node (lf 15100813457) (lf 15369674949) (lf 1908905) (lf 3539327)) (node (lf 10920940892388331913224) (lf 16040730831) (lf 2056371) (lf 15435874339))) (node (node (node (lf 112710479126669) (lf 16913358972) (lf 112710479126669) (lf 112710479126669)) (lf 12148170899) (lf 123709890978005) (lf 3178761)) (node (lf 120407060603027) (lf 851282596235411612) (lf 1876069) (lf 3178845)) (node (lf 55528088969221) (lf 13893165191) (lf 15906676941) (lf 139647641436176)) (node (lf 1532077) (lf 15101206733) (lf 16577781943) (lf 126455112319016))))) (node (node (node (node (node (lf 286727) (lf 100067638165556) (lf 286727) (lf 286727)) (lf 1925307) (lf 14027432081) (lf 8389615707)) (node (lf 113809185431687) (lf 1387141674136125476) (lf 139103053766813) (lf 3244315)) (node (lf 981886983952629915) (lf 4228341791) (lf 13134568226422340206660) (lf 3514795)) (node (lf 125905692598437) (lf 14027382921) (lf 139104127590605) (lf 98966515908636))) (node (node (node (lf 4630585349) (lf 126456051843126) (lf 4630585349) (lf 4630585349)) (lf 15906218125) (lf 1744981) (lf 1711436586065559612)) (node (lf 10403094675) (lf 101717107957927) (lf 9298167940976408625308) (lf 3326251)) (node (lf 52229017165851) (lf 105015642808479) (lf 13208364209916567371846) (lf 3285391)) (node (lf 56627600613383) (lf 1794255) (lf 17248919761) (lf 100066161770526))) (node (node (node (lf 1543577607) (lf 1925315) (lf 1543577607) (lf 1543577607)) (lf 12819226791) (lf 14899888326) (lf 141304358887647)) (node (lf 117110136283283) (lf 12819325083) (lf 140202833862815) (lf 3522875)) (node (lf 2214830097) (lf 811075) (lf 57731273498665) (lf 3219847)) (node (lf 8486285992611741450374) (lf 15906611405) (lf 2023669) (lf 12215148598))) (node (node (node (lf 9731907719) (lf 138553498501216) (lf 9731907719) (lf 9731907719)) (lf 11879686289) (lf 1810525) (lf 3195139)) (node (lf 101165808386184) (lf 8389107741) (lf 123709890896033) (lf 3195211)) (node (lf 417827) (lf 125908377182341) (lf 1007723) (lf 92368640737296)) (node (lf 128105521225897) (lf 14966972559) (lf 16980549861) (lf 16912449571)))) (node (node (node (node (lf 1204357) (lf 123157382692916) (lf 1204357) (lf 1204357)) (lf 7315267629) (lf 15101206673) (lf 8255135803)) (node (lf 927837190414786694) (lf 101716973625493) (lf 139103322218701) (lf 3309861)) (node (lf 51129505521685) (lf 8523341879) (lf 130307497435301) (lf 3457381)) (node (lf 125906229502117) (lf 114362498449544) (lf 69826438291535) (lf 116558702215196))) (node (node (node (lf 9463472261) (lf 139650191573046) (lf 9463472261) (lf 9463472261)) (lf 3288719375) (lf 12544200348022960848916) (lf 9445872513900345131228)) (node (lf 29139004465171) (lf 1107986675685277862) (lf 69825498701855) (lf 3244337)) (node (lf 86441664369572614550798350) (lf 1144019321196298414) (lf 13208364209366475784230) (lf 3391859)) (node (lf 88859811084653856798556166) (lf 1053962173398220994) (lf 1153052362330144976) (lf 123155906297886))) (node (node (node (lf 4765048839) (lf 17047249022) (lf 4765048839) (lf 4765048839)) (lf 16040583343) (lf 135254830104774) (lf 9445881521099734106302)) (node (lf 12147925125) (lf 1548349) (lf 17114587343) (lf 3506497)) (node (lf 88521357631633) (lf 1859779) (lf 15638257893) (lf 3441021)) (node (lf 26940786663461) (lf 1695823) (lf 2007219) (lf 1597603))) (node (node (node (lf 9731907717) (lf 138553766936676) (lf 9731907717) (lf 9731907717)) (lf 3691421747) (lf 68725987057749) (lf 3293443)) (node (lf 12349341832) (lf 103916399665309) (lf 1153045214564941984) (lf 3342667)) (node (lf 1466531) (lf 1468216364241534982) (lf 2056427) (lf 13087408144)) (node (lf 8560118009301034123400) (lf 53331750412305) (lf 16443547829) (lf 98967321215016)))) (node (node (node (node (lf 1335431) (lf 15772057652) (lf 1335431) (lf 1335431)) (lf 11879686309) (lf 6107586579) (lf 17114816731)) (node (lf 7674566190327676371080) (lf 9002839869819446395028) (lf 121510330736797) (lf 3375401)) (node (lf 121506840682637) (lf 34638576148511) (lf 8707908163813707907236) (lf 3424615)) (node (lf 8412490009117514285188) (lf 630851) (lf 17114718439) (lf 10469859356))) (node (node (node (lf 10000375941) (lf 15033983072) (lf 10000375941) (lf 10000375941)) (lf 7449468967) (lf 1098999269653364932) (lf 9335178535360133824700)) (node (lf 46732801122309) (lf 12416639157) (lf 15101321435) (lf 3473717)) (node (lf 999903581619609754) (lf 175926021685280) (lf 9076870068535266394310) (lf 3375481)) (node (lf 100616656707719) (lf 7315497029) (lf 1153052362061512880) (lf 15771877406))) (node (node (node (lf 13355786375) (lf 14227955796) (lf 13355786375) (lf 13355786375)) (lf 3288703017) (lf 6241869907) (lf 9408965512754617893054)) (node (lf 117110136283269) (lf 33539064504349) (lf 9371954918371161129118) (lf 3227973)) (node (lf 10805813393) (lf 14295867589) (lf 1908965) (lf 3383707)) (node (lf 10920940892388331929636) (lf 7449862223) (lf 2023603) (lf 15033720928))) (node (node (node (lf 1187977) (lf 138553901154406) (lf 1187977) (lf 1187977)) (lf 3691405331) (lf 68725718556701) (lf 3547567)) (node (lf 87421711769747) (lf 139100905971885) (lf 6913040483) (lf 3211609)) (node (lf 55528357437477) (lf 1630343) (lf 13429720636300764741676) (lf 126453501706256)) (node (lf 10994736881380318609442) (lf 15101206735) (lf 2089207) (lf 116559507521576)))) (node (node (node (node (lf 873787397950718084) (lf 13087719478) (lf 873787397950718084) (lf 873787397950718084)) (lf 12684992677) (lf 14295916691) (lf 2072701)) (node (lf 7674638256168252833928) (lf 1396149973036711974) (lf 8265136760400524181660) (lf 3162411)) (node (lf 8117414157133615939732) (lf 69823216672799) (lf 1892455) (lf 3309933)) (node (lf 30239724216359) (lf 1679555) (lf 17114718383) (lf 10603487262))) (node (node (node (lf 13221666949) (lf 15436636262) (lf 13221666949) (lf 13221666949)) (lf 11879702695) (lf 1098999269653250196) (lf 1720444884832075838)) (node (lf 12147925139) (lf 4228358203) (lf 17114603743) (lf 3408183)) (node (lf 2214846493) (lf 1597507) (lf 9076870068535266164902) (lf 3473785)) (node (lf 127005875364007) (lf 15906513101) (lf 1007667) (lf 11275624488))) (node (node (node (lf 891803995215036551) (lf 125359358771296) (lf 891803995215036551) (lf 891803995215036551)) (lf 97318524493969) (lf 14967070931) (lf 17249050849)) (node (lf 1252017190627065862) (lf 4094074909) (lf 12986944728738600452128) (lf 3211591)) (node (lf 1008894837821505680) (lf 14295801989) (lf 1925227) (lf 85771570872336)) (node (lf 128104447402149) (lf 14966972615) (lf 1859795) (lf 15436374118))) (node (node (node (lf 112710479093893) (lf 17046683755) (lf 112710479093893) (lf 112710479093893)) (lf 12550856883) (lf 139103322218715) (lf 3178773)) (node (lf 120409073885339) (lf 1135011022429913260) (lf 57731139264549) (lf 3211615)) (node (lf 55528894341157) (lf 127007486173319) (lf 15906676909) (lf 86871887822876)) (node (lf 1925293) (lf 1712333) (lf 2023607) (lf 11275165736))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4fc442c30d066d 0xaa42eb82b0910f 0xa442e7829a8553 0xa6e13c82ac8523) (w 0xc7c158c6050c81 0x1c2e3a6870a9113 0x18d631c85c90c69 0x18e62fb84cf0889)) (q (w 0x2222445c7570d79 0x1d343a5488d895e 0x145c2e5851c911f 0x20404380988a2f) (w 0x176c3264087875e 0xb14085451d8baa 0xa8208ec11d0242 0x10e2448c6410b7e))) (q (q (w 0xa8221cc43f0b9a 0x1844317443f84de 0x17dc22448938bd2 0x225e3ab8754912b) (w 0x226631386410e92 0x111e22385d50899 0x227625e889b86e2 0x35c44fc35f0879)) (q (w 0x216c2bd88529143 0x22962e8862e9147 0x149a453c15501dd 0x1d5c39b48a989ee) (w 0x34c21d48ab8eaa 0x22be3a686ca915b 0x1712458c7470dcd 0x1ad2396c6790e5a)))) (q (q (q (w 0xddc02f46b58e7a 0x17e419582ac9167 0x1bce3a686f2916b 0x144a45bc57b0a25) (w 0x19e435848b98ab6 0x22f61ba853c9177 0x1aca382c7070e09 0xcce19988bf915e)) (q (w 0x1122460c3750895 0x132c23248c38982 0x231e1ab8436918b 0x1132464c6110c61) (w 0x11362fb84d306ee 0x822456c5f11159 0x5ac0c2818b10da 0x23361bb84469197))) (q (q (w 0x2332467c30f0c81 0x1d5c36448d1897e 0x23562a2885e91a7 0x1b2246bc4090725) (w 0x34c3c748d99116 0x1a0406f48db8f0e 0x8e411a829e8d03 0x8e61ab8438846b)) (q (w 0x13d246ec6bd053d 0x9bc14548df8812 0x238e269844691c3 0xcea472c57b0c69) (w 0x34c42e48e791b2 0x1c0437648e99036 0x23ae0fb839b0d4a 0x1a9a476c377003d))))) (q (q (q (q (w 0x1ce2353c1f70ce6 0x10ea477c6b30e9a 0x17e415648f18836 0x23d62e0850a91e7) (w 0x225247bc3030675 0x53407448f989a6 0x32c066880c91f7 0x17a421d48db91b6)) (q (w 0x5343d148fd8932 0xe441dd839291ff 0x1a1633986849203 0x1aca481c2170411) (w 0xae441449058e9a 0x160431a49078ffe 0x1ae2485c49b1213 0x112a486c6f50e0e))) (q (q (w 0xbe414a490f86ee 0xc8e19182089223 0x1bd2469c8d30ea9 0xd2c47646f58e0e) (w 0x5640a687ae8e0f 0x5ac0b681ec91db 0x245639e873a9227 0x246630089178d9a)) (q (w 0x12dc466491b8676 0x247e0ac80e8923b 0x1c4a490c4c1088d 0x182c32047138eae) (w 0x24962bd85ae9247 0x249e2ea85e3055d 0x18ca494c61308c9 0x123c275492b891e)))) (q (q (q (w 0x24be2fc82ae925b 0x3a2352c6a503ed 0x131c2794931817a 0xf842d0493382aa) (w 0x116c1e083ae926b 0x24de27984f507be 0x109621280fd08c9 0x1eae3d087ab003d)) (q (w 0x1f1c49cc5ff055d 0x244249dc16d02de 0xcda488c2790bd6 0x1ad43a7493d91b2) (w 0x250639e874e927f 0x189a4a1c93f0c4d 0x125c11c494588e6 0x252603b80e8928f))) (q (q (w 0x189a4a5c88b0e91 0x1b243a4833709ba 0xc3c14f86bd0eae 0x252c14f494d8c0a) (w 0x252e302830f0c4e 0xa7a4a7c30d0669 0x1b2419b4951861e 0xc3c49e829e92a7)) (q (w 0x22be457874a927b 0xb844a64955866e 0x255e1ae8518929b 0x10e24acc61b0bc9) (w 0x250c143495b892e 0xe6c458872492bb 0x75a4b0c59312bf 0xc5419d496382e6)))))) (q (q (q (q (q (w 0x18443264965828a 0x1d6c39e86c092cf 0x25a6320829f0d83 0x1a8c4b5c7350cd1) (w 0xbdc104496d8016 0x25ac374496f85e2 0xa1a4b5c39b0016 0x16ec284497184de)) (q (w 0x19e633c88dc92e7 0x3e607c848708c9 0xa7a46ec5c1053d 0xbec104497584de) (w 0x5ec285497785e6 0x4d4163832e92f3 0x19cc338497b8272 0x19ce13e80aa8ce3))) (q (q (w 0xa54190821f0411 0x25f613c829b052e 0xe524bfc27f0bc9 0x1814311498180de) (w 0x261618789749307 0x17924c3c30f12d1 0x1d2431349898c26 0x263617082889317)) (q (w 0xcda4c7c9550c4d 0x264e1448991917e 0x8762db821d0b5d 0x8224cac5af0b16) (w 0x22bc31246198c32 0x19ac334800a932f 0x19ae21089588cd3 0x188a4acc6a70e51)))) (q (q (q (w 0x9e41494999876e 0x267613c88169337 0x1b0a34ec6770d39 0x19dc35d46c38cee) (w 0x1aee4b681f68cef 0x7da4b6c5710c45 0x16ec28346a38d46 0x1ba6374839a933f)) (q (w 0xbd617a82ef0411 0x8240e1861512fd 0x16dc10e823f03c2 0x87c14a497f82da) (w 0x268e13682989343 0x25444d2c5bf0c81 0x1994331800a934f 0x1996365833c8cc7))) (q (q (w 0x186234dc72b0d35 0x184432746198ade 0x26ae13782a29353 0x26b6302830f131d) (w 0x195a4d7c2e10c49 0x12a422449b18656 0x26d62df86269367 0x1acc3a589b78512)) (q (w 0x9b415646758cea 0x1d2e07b80aa8d67 0x26e620f8281018a 0x1ae63a886b9136d) (w 0x1af635e87570d2d 0x10ea3a8c0750139 0x53407549bb8932 0x26fe09e80ea937b))))) (q (q (q (q (w 0xa1a4e0c30d12e9 0xc5432049c39322 0x271e20d8448938b 0xb3616682cb0bc9) (w 0x1bfe1cd88b10dfd 0xcf2458c249011d 0x87c18049c984b6 0x1d461348750843f)) (q (w 0x13b24e5c605119d 0xd4421c49cd8982 0x27461ec84ec939f 0x16c24e9c41b0879) (w 0x24a4eac5b7077e 0x16ec32249d78492 0x22404e46458a4e 0x2766204838e8113))) (q (q (w 0x276e0fc81fd0661 0x277621084b70889 0x17fc4efc4230895 0x16d429885b893c3) (w 0x9ec0cb82928a63 0x17415749e383fa 0x163c2c888ea93cb 0x27a627c853893cf)) (q (w 0xab44f5c247038d 0x3ba4f6c5e3124e 0x27944f549ef80aa 0x27ae22582af055a) (w 0x33c0788033052d 0x27ce1fe84f493e3 0x1cf438649f5891e 0x1d5645d87548e1b)))) (q (q (q (w 0x13ca38cc72b0e31 0x130427948bb87ee 0x27ae49d89ea93ef 0x27e61fb84bd09e5) (w 0xaba486c90d085d 0x1c3a299c44b0a66 0xc4075470f8e56 0x119c21c49fb81de)) (q (w 0xa54161821e93fb 0x32c148421f852e 0x1cee4a0873a93ff 0xa424a0c36b0a55) (w 0x18c2500c0310066 0x18c443e4a038af6 0x240e1208902940b 0x10f2503c0570a79))) (q (q (w 0x17643274a0981a6 0x172c2f082929417 0x172c2f08296941b 0x17c420d8a08941f) (w 0x284e1df84f49423 0x2a50ac3cb0101 0x12dc22346718ce2 0x286625f8446942f)) (q (w 0xcc250dc1c1055d 0xca41914a1d8586 0x17bc0c882968647 0x193c12582aa943f) (w 0xaae2fc86110652 0x9e414d8247055d 0x288e27b85289443 0x2872512c5fd0535))))))) (q (q (q (q (q (q (w 0xa5a50ec29b1442 0x12fc44a49a19342 0x1b4636986d0944f 0x14aa514c3230535) (w 0x25f450e4a2b89ee 0x25f613c82951442 0x189a514c5f91451 0xaac4b74a2d8c0a)) (q (w 0xd740cb42ab84f2 0xe4a517c297087a 0x1c5a518c4090aa2 0xa7449d47178e7a) (w 0x28d6245843a9467 0xe3251bc4f90a6d 0xd421e4a3986a2 0x1a2636986889477))) (q (q (w 0x28c251ec6050c7d 0xb9c3c44a3f86f2 0x167c30c4a41905a 0x1e52521c6550ca2) (w 0x1942522c87705ce 0x9e445a4a478606 0x82419286509493 0x174432a43258c32)) (q (w 0x1644eb46538ca6 0x22c602c88b08cab 0x7120e4c16d0391 0x15bc30e41c582da) (w 0x16862b585a08c3b 0xda227dc34f09f5 0x5b40e143698692 0x72e0b681ca8387)))) (q (q (q (w 0x162a0e3c16d038d 0x5ac0cb458b8ad2 0x64e0b58192832f 0x66a0ccc16b0331) (w 0x5ac0ca419b82d6 0x24d62b58934832b 0x240a4ebc2b71491 0x15842bc490382d6)) (q (w 0x15de2b085768af3 0x6ba0d6c1650359 0xd1420c41af82ca 0xdbe1a1836e8833) (w 0xd522cac5630b29 0x158c2c943558682 0x60e0b181828b27 0x28224abc5ed12ad))) (q (q (w 0xd2449b4a098be2 0x278e10289e2926f 0x14ca4f6c5d513d9 0x158c4f345338bf6) (w 0x27ae14e89ea93cf 0x2a043c019010d 0x199c005466f8cde 0x2e336800a8ccf)) (q (w 0x7da028c67b00a1 0x1a840fb466d8d3e 0x8f6354823c83ef 0xb0233dc6c50581) (w 0x1b941cd42c18d8e 0x1a86373839a8d3f 0xe6a354c6eb0735 0x1bbc1cd46c58dda))))) (q (q (q (q (w 0x106637884188737 0x171222cc6fb08b1 0x1cc42e246c78e5e 0x171639985c48dcb) (w 0x116233dc7570cf5 0x1d3436344598e9a 0x8f6395823c8d8f 0x142372c73d0dc9)) (q (w 0x1b4c16040518da6 0x1b4e3a286dc8583 0x19b236ec7450e45 0x1d1434f466d8e8a) (w 0x199e3a386668d3f 0x1a820fbc74703ed 0x1cd434646a18e8e 0x1a4e39a86928d1b))) (q (q (w 0x2a36bc7350dad 0x1c9c354400b8e4e 0x1b6638086d88d53 0x1be2370c7010dc1) (w 0x1c0433746e78e02 0x1b1638086c48cdf 0x7a375c847003d 0xd3400f43a5874a)) (q (w 0xd261a4801e869b 0x7a376c7cb003d 0xcfc00f46ef908a 0xd2e1a5801e867f) (w 0x7a1a7c34f003d 0xeac00f439f873e 0x1bc63fa801e8757 0x7a37cc83b003d)))) (q (q (q (w 0x212c00f46fb9066 0x1c8e427801e8e03 0x7a393c81f003d 0x20dc00f472b907e) (w 0x1cc6405801e8e5f 0x7a399c76f003d 0x741d7401f8f1a 0x1cd63e783ae803b)) (q (w 0xeba009c013075d 0x1f9439a40198032 0x1bae3f286ea875f 0x1bb227dc17109f5) (w 0x1f8c37746ed82c2 0xcfe3e6833e8ddf 0x1bc21a7c171069d 0x1f6c37c46f18f7e))) (q (q (w 0x1bee3e986fa8df3 0x1c8a380c7e90e01 0x1f1c39347238fda 0x1cae3ef872a8e4f) (w 0x1cc2397c7d70e5d 0x1d9439947318f86 0x7e3c1801e8e67 0x21a39ac5ff13d5)) (q (w 0x17041454087801a 0x1d1648c833c8e7b 0x1d1e0bd88f5050d 0x28fa3a6c3151235) (w 0xb843cd475780d6 0x9c435d476585be 0xa34144817904e6 0x155c1ae83948edf)))))) (q (q (q (q (q (w 0x65a3e3c4090f1b 0x1f2e14b89a10066 0x1d1e482870b0e8d 0xe523e7c70b0a11) (w 0x1fd62ab840906c2 0x14f2405c0790f8d 0xc0240fc1b90bfa 0xa5c28a827b0afe)) (q (w 0x62c2f78a0f0522 0x23bc14448338ab2 0x23ca41bc26f0c02 0x245c19b483b8646) (w 0x211616f8744907f 0xc5441fc83f0c01 0x30406886f0908f 0x213e2ae83929097))) (q (q (w 0xedc47548f58812 0x14242858561041e 0x1944127832c9237 0x20ba4f5c61112ce) (w 0x221a51fc315061a 0xb9c3c34a499232 0x6dc1a64a4b85c2 0xfdc2754a4d924e)) (q (w 0x29462c6863e949f 0x9ec529c03d0525 0x1b541aa49e393c6 0x1054209896a94ab) (w 0x6840d386ba92d7 0x295e30886508343 0x278e13d89e30529 0x112a491c4ab1245)))) (q (q (q (w 0x6945114a598bb6 0x29761e0836894b7 0x297e0b2816303ad 0x184c265842101f1) (w 0x9f421180aa81f3 0x30e06180f714c3 0x1cfa531c3750a81 0x17dc52b4a658d36)) (q (w 0x29a630a863294cf 0x14aa535c3c50101 0x29be27b8a6d834a 0x29c618f84af0c85) (w 0x18e2539c0d50875 0x12544634a7586e2 0x29e62df829e94ef 0x220400980190e45))) (q (q (w 0x29f618c864094f7 0x58c0b485090fb1 0x224644b889094ff 0x15842b3862510f5) (w 0x2a0e26884469503 0xb6c542c6090c4d 0x2a1e2fb865685b7 0x18fa450c5f11141)) (q (w 0x15e2544c22d0462 0xecc545c69f0e3a 0x2a2a1d9c561041e 0x29e45444a8b8ac2) (w 0x111253cc22d0456 0x15e2546c5fb06ea 0x19c436d4579841e 0x1b6e1a0802b06aa))))) (q (q (q (q (w 0x295a547c65912cd 0x15942844a918656 0x2a5632c8a669527 0x76254bc5c10a55) (w 0x2a1254cc16502c6 0x1342954a8585aa 0x8c41158a22809b 0x2a76387873e9537)) (q (w 0x1ee2026c04b0099 0xa7a54fc88309a6 0x165c2db4aa18606 0x2a9627b85069547) (w 0x1c8207ac0f5025d 0x1c862b085790d4e 0x2a9e2b385630c79 0x2aa6184860d0c81))) (q (q (w 0x14da555c5f110b5 0x165c2a88aad86ea 0x2ac627b804c955f 0x1892549c5611525) (w 0xcda559c575041a 0x14043964ab58612 0x267c31245018c42 0x267e02083488c43)) (q (w 0x2ade16a8307066d 0x2aca07ac22f01e9 0x762117c57512e6 0x6437c49738052) (w 0x2aaa559c013003a 0x5ac4cf4aab8bd6 0x2ae62548446933f 0xc4419d4abb86d6)))) (q (q (q (w 0x2afe306863e957b 0x2b0621e83c10945 0x1cfa561c59d12cd 0x160c46447198e32) (w 0xd2a562c5eb05ee 0x1c7c2bb4ac7803a 0x1ca42c94ac98d8a 0x2ad616a8ab48e53)) (q (w 0x2b2e12982570d49 0x14da566c6d11569 0xdd42cb844f0bbe 0x1122567c5fb0aa2) (w 0x26845174ad18bfe 0x22842f8827d018e 0x2b4e2ff890e945f 0x2b5620d85f70895))) (q (q (w 0x196456283230ca1 0x1b4419b4ad78c22 0x2b6e55488ea95b3 0x190a56ec6cd066d) (w 0x224256fc33b11a6 0x225c32048919116 0x296c1ea852a95c3 0x2b8e0d284f70a8e)) (q (w 0x111a546c41b1519 0xdd41c94ae586d6 0x2502574c55115cf 0x25545164aeb8e26) (w 0x2bb630a863092ab 0x299c4b3824f0649 0x644cf4325958a 0x11cc173898e94cf)))))))) (q (q (q (q (q (q (q (w 0x265e4cb8336931f 0x12ae25684ab0d89 0x12b62cc83730a7d 0x29ea33cc6790d2d) (w 0x1eb253dc881003a 0x269a562c85d09a6 0x5ac14949a7912e 0x35c00f4aef82de)) (q (w 0xddc56340d581aa 0x222c1504ac786e2 0x31c1a54af18d92 0x2bd620d88a095e7) (w 0x111257bc375088d 0xe4257cc37109a2 0x35257dc90106d2 0x26241d740d5818e))) (q (q (w 0x2bf61a7834b02de 0xe4a448c30f1121 0x70a037c40d00de 0x2bfe29e85370496) (w 0x2c06033840d0725 0xe3227dc56d09f5 0xe32581c393006a 0x31c21e4b0586d2)) (q (w 0xa7449d89ec960f 0x294e52982949613 0xe3a585c4230699 0xfb426f4b0d86d2) (w 0x2c4603e8120961f 0x165212ac2551579 0xcea4acc1a912b2 0x2c4e1858abd9536)))) (q (q (q (w 0xa7a58ac04f06dd 0x14aa58bc30b0352 0x11121b6c36d0356 0x154429b4b198992) (w 0x17dc5574b1b8b2e 0x2c762c68528955f 0x128625383a10941 0x22ea253c35d032d)) (q (w 0x93404744c5898a 0x12ec45dc137026a 0x1b1c3ac4b1f874e 0xf2408d80809643) (w 0x25c04e821b006e 0xf2603586f08437 0x3c2591c37513c1 0x26a2592c073019e))) (q (q (w 0x12a432049a98bf2 0x2ca632f862e964f 0x286a595c57b0c5d 0xb140844a1b8bfa) (w 0x281e02a8a06965b 0x3b2597c57d0b71 0x71a598c2af00aa 0x14d602e824b0a6a)) (q (w 0xd32599c9270895 0x54c0774b3580d6 0x28040764b3780ca 0xd7c2534a01819e) (w 0x2ce64d08196894f 0x2cee05e80c90de1 0x112a59ec4f90a29 0xd7421b4b3f8836))))) (q (q (q (q (w 0x2d0e20485b89683 0x181423b82ed1131 0x2d1620484f29133 0x2d1e0b28167053d) (w 0x267a5a4c35f086d 0x2d2e148829504fa 0x2d3606880a7067d 0x10ea5a7c40909d5)) (q (w 0x2d4e2248b518b8e 0x17a45aac4511061 0x2d3421d4b579092 0x11742318b5516b3) (w 0x2a742834b5796ae 0x2d7632f8b4e96b7 0x18025afc45d08c2 0x102c2764b5b96b6))) (q (q (w 0x2d7c41a4b6182b6 0x2d625abc84916ae 0x1fd25acc45d08c6 0x1cb44a94b5f80e6) (w 0x19744268605061e 0xd1427684eb027a 0x2d8e170826f068e 0x207422e84610812)) (q (w 0xb9c5244b6596ae 0x56441e878b0a8a 0x111427687a906ea 0x17bc41c84091186) (w 0x118c2e38b651012 0x2d5c40e845d08c2 0x2d9e20484ec96cb 0x2da623084630891)))) (q (q (q (w 0x1e2c173847712a9 0x2d9c5b5c13d02b2 0x20c42fb884d061e 0x2da422e846116b2) (w 0x2d5e5ab881d16ca 0x2d645b2c5c70891 0x1144418846108c6 0x14da5abcb57106a)) (q (w 0x152c2854b5986e6 0x6443f9883916d3 0xa5414c82bb02e6 0xd0419f81090596) (w 0x165c3264b6d868e 0x106c47c4b6f8bea 0xd7c4ad801296e3 0x256e421833f020a))) (q (q (w 0xb8441c85451491 0x20242f6878b1092 0x10f441e8497092a 0xd5c1ba84391422) (w 0x1ea44ad801d0896 0x210c2fb8b7114ea 0x262a4adcb4d0836 0xd1413782e10e5a)) (q (w 0xe2c4ca498b868e 0x111c1f280e907b6 0x128c563801d0222 0x22841e0835d067e) (w 0x19844c588091412 0x210c3e6861f0c0a 0x256c4268b4d0836 0x834390411188ce)))))) (q (q (q (q (q (w 0xcdc19d8b130a0e 0x1c2c38988971552 0x1d0c39c87370da2 0xd043e485450c02) (w 0xe2e1878397068e 0x12a41c585fb1079 0x20e4563844b088e 0x1e2c1ae835f0292)) (q (w 0x17a424c8495087a 0x210c3e681111092 0x256c4268b4d0836 0x2b1c2254111906a) (w 0x10e42e3835f06ae 0x106c5a681110876 0x1f3441a84511062 0x4465ab881d1086))) (q (q (w 0x2d8c19f84bd0039 0x210c204835f06ae 0x10e440485e91092 0x106c5a688ad0876) (w 0xe5e25e89d08717 0x414009807f0239 0x41203fc843067e 0x4a08ec15902aa)) (q (w 0x130444e84ed07fa 0x12f41f984ec92b7 0x414064807e932b 0x2654421833f12b6) (w 0x256e2fd8aac80ff 0x163441c883d09f2 0x2b7c2a1854b0a92 0x96c3d481430e9a)))) (q (q (q (w 0x1fcc3b684a90982 0x1e403b84ed061e 0x289c07483fd109a 0x1fc05380a9003a) (w 0x242203fc843132a 0x197c27549d189c6 0x2dac1fe884913a2 0x289c44e884d003a)) (q (w 0x1ea405482c5061a 0x5640aa811d020e 0x210c1c5883100fe 0x3ac03c82bc80ff) (w 0x2d5c03f438b81d2 0x194a03fc111103a 0x112256fc59d0986 0x17dc279811d0152))) (q (q (w 0x4c19f4b13897e 0x2dd61fb8b73803a 0x2c4a5bbc843077a 0x7e40404b138cba) (w 0x74045897b0136 0x2cb45b6400f801e 0x944254800f165b 0x225c38683350562)) (q (w 0x1ea43b685f10da2 0x20243a987490e9e 0x189c09e813f028e 0x181417389551316) (w 0x122424688490f16 0xc3c23388430916 0x1fc5bb8b13109a 0x3e40e8b570222))))) (q (q (q (q (w 0xb7c386c90d0511 0xd041a2826f016a 0x171c2e688c28e93 0x1ce42a58600921b) (w 0x64438587f31072 0x243414c8b2d0312 0xb2c16287491012 0xcfc3c581050212)) (q (w 0x150c1b88b028597 0x164441e490d8c02 0xdc4039866d1462 0x18fc05c82e50cfe) (w 0x225c2178a850c4e 0x1ce439b86f3111e 0x4c302898b121a 0x43424984911092))) (q (q (w 0xd14421833f0596 0x2400288410f92 0x213418784670682 0x28b2002cb771626) (w 0x1244424878b05ce 0x223c44e801d091e 0x1db2004c4671086 0xb9c03b8955028e)) (q (w 0xf04424878b072a 0x227400e848f0922 0x2439c86010a86 0xc3c0078831000a) (w 0x210c5bb8b13109a 0x2074088807f08ce 0xd7421e400596ae 0x33c3a488088013)))) (q (q (q (w 0x2d3419f878b1062 0x119c00280a70226 0xa22002c81d00fe 0x2a74285400f816a) (w 0x2e62fd844a80ff 0xd1c1a0817b16d1 0xdd427c8afe8223 0x20f441c81138bf6)) (q (w 0x1fcc2a185490a96 0x243639c86008597 0x64a518c6050d8e 0x144c0398a9d8446) (w 0x17b41ae87c712ae 0x152c41e883909f2 0x2c4e3f985430a92 0x2302596c07901d9))) (q (q (w 0xd0c53648c18bf6 0x100c5ba4b4d868e 0x2da61ba839096af 0x2db62f484990c6d) (w 0x1604582cb031609 0x18025bacb430812 0x17a451a407f80fe 0x2de62c0862e96ef)) (q (w 0x2dee064806d01d1 0x2df61a3834112f1 0xd1c1a286030e59 0x48401780e896ff) (w 0x1cc074402f8192 0x2e0633b87108243 0x25225c1c3710895 0x1d40734b8582a6))))))) (q (q (q (q (q (q (w 0x2d43864b8782a6 0x10f2386c341068a 0x10ea5c4c43b0782 0x9a404f4ac19582) (w 0x2bc657883369717 0x26b244dc4d11135 0x96c19d4b8d9496 0x2e461ff8394971f)) (q (w 0x16342934b9386b6 0x2d5e4218b56972b 0x21343028b211395 0xd1c1a284a9097e) (w 0x180c5234b9784de 0x6441b08518948f 0x2e6e03580ee9733 0xcea1bec37d088d))) (q (q (w 0x14525cec30d028a 0x5642774b9f8af6 0x9bc18782a09743 0x2e9620180189747) (w 0x13bc27a846107b6 0x2ea61378288974f 0x225d5c2df0511 0x134400c40098bda)) (q (w 0x29de2f48a76975b 0x3344dd4baf8836 0x2ece20d8bb18bd2 0x111c2308bad0209) (w 0x2ec400a8377175e 0xddc4804bad8836 0x20f42a28838976b 0x34c0048838976f)))) (q (q (q (w 0x9bc30088090a8a 0x1d643ad86c7122a 0x17dc42686051396 0x112c424883d0952) (w 0xddc5d688c1088e 0x106c1a383451086 0x2eb640e800516aa 0x2ee6231845d0875)) (q (w 0x3a2595c5e71655 0x176c3194bbb80d6 0x11842608104977b 0x180438c8526820b) (w 0x2e9e32f8ba68e33 0x2e9a509ca130c69 0x1184082811d0926 0x20da5d3c0151086))) (q (q (w 0x2e9c4664bbf85be 0x2e9e5d68835000a 0x13ba5e0c26f0d8d 0x13044664bc38cba) (w 0x4140658808978b 0xddc0748447172e 0x5408e806b002a 0x4762a188d6820b)) (q (w 0x2e9c48e81051091 0x20740028bad106a 0x41620184ec800b 0x2e5e1fe8359071d) (w 0xcfc0f6805d11e9 0x20cc05f80cf01c2 0xaec0c585150af6 0xb2a419c1590bde))))) (q (q (q (q (w 0x2dac524884d11a2 0xc340ac878b05ce 0x2dae40e81550f52 0x25bc5a182450b5d) (w 0x212432f88e50af6 0x210c3e6840916d6 0x34c1ae8438974f 0x20cc5d38831175b)) (q (w 0x2e9e20d8b409067 0xfdc5abc01916ad 0x18bc27a86130806 0x2f1e421865f0af6) (w 0x100c1fb84b716ad 0x2f2642184f509de 0xb2a5e5c41b1159 0xe341ca805700f2))) (q (q (w 0x7400c833e979b 0x26545e6835906c2 0x272c3ad89150c02 0x102427684a9096e) (w 0x21245e4865d109a 0x20744218833178e 0x2fc05548338bde 0xe4a5e3c5df0bc2)) (q (w 0x2f2619f806b06ee 0x141b08bc7978e 0x2f1a5e7c4091066 0x10245e7839500e6) (w 0x20ce2ab8833000a 0x1c4c5e3c7370c01 0x1fcc5e8cb4d179f 0x2f4e2a8855d107a)))) (q (q (q (w 0x8fc1208a0b0a71 0x165c10e85b704d6 0x1d34426865d0bea 0x5743d4876d04b6) (w 0x282e3f9813d02aa 0x213439b88971395 0x197c32e86011092 0x282c27684f50952)) (q (w 0x2f463f98bd1107a 0x3b25eac40915d1 0x2fc5304bd781a6 0x7b413081ca94c3) (w 0x29844cf8bd983e2 0xe541c98bd506ee 0x2f445edc2bb00f2 0x1024002881d17a6))) (q (q (w 0x1fcc03c8bd497a3 0x2f442a2854b107a 0x62419c8331072 0x230248ec89d123a) (w 0x645b94bd18836 0x2bb62bd8aec96e7 0x2d5e1fb884316ad 0x27e45b9c84316e5)) (q (w 0x2f5422d8b4497ab 0x2f7612085b497ab 0x2d3441e85511415 0x1fcc2a584e7179e) (w 0x22745b94a0b9072 0xb9c3c5848117bf 0x1ce4302888f0c4e 0x19743008849109a)))))) (q (q (q (q (q (w 0x119c5058bd50cbe 0x282e41c87f30a96 0x28b4279865d1099 0x1ea45b5888f0982) (w 0xb9c3008a490e72 0x100c424878b1062 0x282c24784910912 0x119c40e87f30a96)) (q (w 0x2972505c8391066 0x1e415d8395164a 0x34c15d80f094bb 0x157452e8b2580f2) (w 0x1e447a4a5d8812 0x139c0028bda96d7 0x282c2ae883314ba 0x282e25e837c9067))) (q (q (w 0x155c5308b5f1791 0x20ce00288330812 0x247252ec3fd071d 0x2e5e0358377172e) (w 0x24725e4c41f0011 0xcfc035837714ba 0x247642180cf017e 0x280a52ec06101d1)) (q (w 0x12f45b94a038bce 0xc3c19a4bd5896e 0x2f862ae87f297b7 0x152441c880b0fe5) (w 0xdce1b9883d0a8a 0x20e42a580790fe5 0xdcc1c6839306ba 0x150c244847d16e6)))) (q (q (q (w 0xd1c1a28a3086e7 0x24cc52487a89017 0xdcc405884d0cba 0x1234424878b05da) (w 0x1e2a1b9c26f0916 0x28c60ac87498e92 0x213442486051315 0x1c324c5c65d0cbe)) (q (w 0x21243c5870d85da 0x2f8e233848f0922 0x2dcc25e898b09e5 0x2124386878b0902) (w 0x20c45f184671462 0x1d224c5c26f06e6 0xdcc418898b0926 0x11fc5ab437388ce))) (q (q (w 0x12045b94749877a 0x119c386878b07e6 0x1c363a48849077a 0x1c34418847d16ad) (w 0xdce1378373077a 0x2c4c1b880790725 0x1ea416f8a490a86 0x20240ac81550f16)) (q (w 0x20241b983f309da 0x2c84444470d897a 0x1d261a383450c0a 0x2dcc3a48baf1091) (w 0x12fc25b87a9109a 0x202413784a90982 0x262e40e88330e1a 0x24a65b9841d1251))))) (q (q (q (q (w 0xa2417680cd0f15 0x10ec39680ad0d62 0x107423285c90c06 0x2d8a589c347068a) (w 0x262c5898b730806 0x202413783730e1a 0x2c4e002881d1066 0x2c4c4248baf1251)) (q (w 0xdcc002870d1316 0x1c3640e88331012 0x108423285d10891 0x20cc4048373000a) (w 0x24a65ea8bdf103a 0x1c2c5be88f50fe5 0x20da4c5c5430e72 0x28c44e8842d059e))) (q (q (w 0x12fc42687491092 0x9bc25484c10f52 0x274432f84f493a3 0x13043d487491092) (w 0x12fc426826f0952 0x1c34418892907fa 0x2074419880906e6 0xd641ba8bb68e93)) (q (w 0x1d242a18bcd0726 0x2d323a4c92907fa 0x230439b883d0e26 0xcfc16584230c02) (w 0x1e403580730fe6 0x264a165c81d0e92 0x1ea43c5830d05be 0x28c40aa8159085a)))) (q (q (q (w 0xff416584ed027a 0xdcc38688311252 0x2074419880904de 0xdce21084488597) (w 0x20f2386c0c1067d 0x18a23a4c7f3169a 0xb84143483385c2 0x274621188c09253)) (q (w 0x1f2a386c0d10e19 0xbe44724a3180f2 0x184417c8a029627 0x2d5e32c83249643) (w 0xfd42ab835d0719 0x15443a44b6386e2 0xcda3a4c5430aba 0x2f4c40e4b7d8292))) (q (q (w 0xf6c1c74bb78a86 0xe945e6c44700d6 0xdc406880c1086a 0x2f8e03583a497a7) (w 0xf6c2eb83930156 0x2f961b884470896 0x2f4c21e8bb706be 0x120c24a8b730836)) (q (w 0x2ede00287cd0bd2 0x4f41288a4b0679 0x3b407481eb0576 0x1fcc5b98079090a) (w 0x2d340b98be5033a 0x1c4c28587491456 0x1ce439b86d10e16 0x20f42a286010e86))))))))) (q (q (q (q (q (q (q (q (w 0x2e2441c835f1182 0x1f341a18009087a 0x207400283470682 0x1d2620d8bb71092) (w 0xddc41b85430721 0xcfc3c582ed00d6 0x30406684351012 0x207405680d301a2)) (q (w 0xcfa5a6cbb71092 0x1422580ab06ee 0x149c0bf895897a7 0x1c4c28586091456) (w 0x1ce439b870b0d8e 0xd0c2a286011016 0x21043e483450732 0x207413783470682))) (q (q (w 0x20f42a88b688733 0x20245e980730732 0x171c2e785f10866 0x2d3400487491072) (w 0x2d545db88490836 0x20d2219c2cb106a 0x20c23a4c2cb08a2 0x1f2621987491796)) (q (w 0x10ec1af85cf17a5 0x202e20d84330872 0x344060890f067d 0x1144418841b1016) (w 0x20e2405c2cb106a 0x10dc41e835d0732 0x106c40585c70bf6 0x202422888310866)))) (q (q (q (w 0xb2c41a88490f92 0xd042a285068733 0x24f442647c9868e 0x18cc26482cf0296) (w 0x10842e5819d08ca 0x2dcc3b685370a7e 0xfd420685a50b4e 0x160403c837515d2)) (q (w 0x1fcc41e85430bf6 0x4443e485070c06 0xd041a2870b0d8e 0xb2c41a8005068e) (w 0x207413783990866 0x108446045cb8ae2 0x2ba41fa8b730f93 0x4443f9858100f2))) (q (q (w 0x177c460480b8732 0x150c1ba85371083 0x256639c86010bf6 0x29c421088c50f51) (w 0x165c2cc884d16e6 0x142c089590b1a 0x1d6421982cb106a 0x202c3848b7f0b96)) (q (w 0x1640e839904de 0x1441e85450c01 0x2d52002c5cb0e72 0xb2c41a86591126) (w 0x254a2e5c3990866 0x1e2c5bf82df0292 0x20d42f48bb30c6e 0x9bc1cc84330596))))) (q (q (q (q (w 0xb2c41a8b55103a 0x142e5884d061e 0x5244c9480b903a 0x2ecc21d878b015a) (w 0x1d2441885e90836 0x20d4187880b059e 0x9bc1cc84330596 0x142e5884d103a)) (q (w 0x172e2f488f0800b 0x2d543a4c0d311e1 0x20e400288090bd6 0xe6421982cb106a) (w 0x11445d38830800b 0x179c21982cb106a 0xe42002c399000a 0x2b1c5b989e117c6))) (q (q (w 0xb2e00288430f9a 0x230403c80e50e69 0xe6458783948733 0x50421786f30e06) (w 0x3043c5883108e2 0xa0405580ad017a 0x132c19f88350f52 0x2b4c254846117aa)) (q (w 0xd1416584210892 0xb2e00285ff0682 0xb2a219c3030565 0x50c3a642cb9722) (w 0x289c3d4884d08e3 0x96c22888351186 0x2441e88310a92 0xa0421183991182)))) (q (q (q (w 0x1ac3f9876d067e 0x17fc165807900ee 0x2f541b942cb800a 0x17fc1fe839996e6) (w 0x10343b646f3800a 0x1ea40a2874d04b6 0x152426484cb109a 0x142ff84210892)) (q (w 0x1c0c1ff8b728e07 0xdd441e82b90fe6 0xe441ec86f3106a 0x1c0e0028073072a) (w 0x1c0c07680d116a9 0xe441ec86f3106a 0xb2e1658073072a 0x177c28c8a9d0a25))) (q (q (w 0x10241ca47038b9a 0x207616f83369017 0x3aa449c0c11791 0x155c16548c582b2) (w 0x239632f88e48597 0x18ba478c5ff0565 0x179c308857b0cb2 0x2566385890c92a7)) (q (w 0x20243f9854b0222 0x2a7600282b70572 0x3b42e780790e69 0x2b4c460870d087a) (w 0x1422888310836 0x2c3e1658839153a 0xe525a6c079114d 0x1fcc2048b5580f2)))))) (q (q (q (q (q (w 0x20d416588390a96 0x96c0ee4b73961e 0x4440bd87110d3a 0x1e403b87f30eda) (w 0x776165883900c2 0x2dcc58788351016 0x2ede1ba8a1896ff 0x1e2c422825b17c1)) (q (w 0x4f40ae81590eda 0x2c3c41a81dd01de 0x24323b6cb7f0a86 0x1fcc170854b0e8e) (w 0x141a0876d0572 0x13aa3b6c2cb1072 0x17342ed862f077e 0x20d43b688490cbe))) (q (q (w 0x11042108bdf161e 0x2f7a5bfcb0f106a 0x21245878835091e 0x27ea5e4c4210eda) (w 0xae4526862f09c6 0x44428387f30ae2 0x1f3430087390e16 0x20d400283470682)) (q (w 0x21241658839161e 0xd062e685db0eda 0x111a283c54316e5 0x108c5e48b7f0682) (w 0xb7c42343418a0e 0x4f40ac878b0edb 0x3ba5b9cb0f106a 0x1fcc15c8b7303ba)))) (q (q (q (w 0x180439c870b0222 0x213428382cb1072 0xd0446187a9144e 0x142ff8b0f106a) (w 0xd060dc82ae83bb 0x141e06985f1052d 0x2c3c41a891d1659 0x140ee8809056e)) (q (w 0x2dce2e688c08f53 0x288407681c70f96 0x17fc48e8b31055e 0x9e458788350596) (w 0x140ee8809056e 0xe144f041dd8f52 0x2cc4076899f0597 0x276c0cb47a98bfe))) (q (q (w 0x2e5c4688bc5036e 0x1043d480bf133e 0xabc14d81dd1086 0x1ea600282790bfe) (w 0x2f142e68a1d0525 0x17fc13c8ad311a2 0xd401f80ec8f97 0x28761c280ec923b)) (q (w 0x247419f89e1017e 0x77400287a90f96 0xcfc50e89e08f53 0x1f2e00281dd123a) (w 0xcc427182c30c69 0x2264424838501de 0x1c3405e88310f16 0x2f541e083c30f96))))) (q (q (q (q (w 0xc0c123884d0952 0xabc51384491186 0xa0421189e1055a 0x17fc3d48809067e) (w 0x1e2e0ee8005123a 0x56406c843115a5 0x774002891d01de 0x15c5994431802a)) (q (w 0x3b23e5c5ff00aa 0x143c587cb0862 0x96c42244318f52 0x1416581dc8f17) (w 0x1ce438581108597 0xcfa088c6011072 0xb2e0ee80350596 0xcfe00285ff0731))) (q (q (w 0x227419f83590221 0x202415c87f303ba 0x4460028431056e 0x152408e83751079) (w 0xae43f982cb0222 0x1802088c0050862 0x4741c988391316 0x22741bb8b970de6)) (q (w 0xadc404806b1086 0x44608880050862 0xe143868a9d01d9 0xd742258ad31072) (w 0x114441885ff0836 0x7740028111106a 0x4761d084d68223 0xa5a0eec5ff138d)))) (q (q (q (w 0x3ba165c2790bde 0x28c4076433f80f2 0x10c625f864c8733 0x2aa379c4c31585) (w 0x17e44d840fd81fa 0x17e419582b28e1b 0xcda41cc5e30f53 0xf0c1b4483d85c2)) (q (w 0x1bea44cc38d1606 0x216400c8013003a 0x2fc06786fa9317 0x11241c08b0a9363) (w 0xa4a50ec5fb088e 0x14da149c18b04f6 0x11541cd4a318bea 0x17d429f4a9d8772))) (q (q (w 0x1040c94ac38b2e 0x14ac11b81ac9617 0x5143b04b0f8a4e 0x2dc3384b318296) (w 0xb1c0844b7f8162 0x2e961f98ba49793 0x8224d4c3231351 0x18bc1128bd38586)) (q (w 0x17b45d34bd58c66 0x17dc2108b18974f 0x181417689449633 0x2f7e06789a0928b) (w 0x18a2463c489118d 0x241417582870426 0x59c4944be1911e 0xb844c88be382c6))))))) (q (q (q (q (q (q (w 0x11443e849918f82 0x77c299873497cb 0x9e415785070836 0x1cd20efc2b70bfe) (w 0x2aec3204be78aba 0x1b1c38a87590a56 0x5943ee8be70822 0x10462a1816902ce)) (q (w 0x108c37680cf0731 0x14cc0e0854f0b9a 0xa6c15783030822 0x181415b82790bfe) (w 0xb9c09f883e8823 0x165436e867c8a67 0x14ac12d83d500c6 0x1c4c52f81d90a52))) (q (q (w 0x18043a187370d3a 0xc0b285510fba 0x7d40b48163000e 0x29fa031c4110a86) (w 0x15743de41f592b2 0x2f92031c0630823 0x150c30041df83be 0x1f7458e85b48cfb)) (q (w 0x1f6428485510ae2 0x5a40b181650aae 0x1c4c39c870b0a86 0x96c3b1840f0e6e) (w 0x1d0c34e8a5f04a2 0x1f9c2a1865f0cfa 0x10440ef87d500c6 0x77e09f884680c7)))) (q (q (q (w 0xa440f8821917a5 0x1f840b0818900e2 0x86403c81f08823 0x17ac17a82c30602) (w 0x1f840b082970522 0x9e414d8a2100c6 0x2aa363c2b50bfe 0x824163897d0b9a)) (q (w 0x1bb436381851452 0x18c3f081610822 0xabc0db829b1442 0x104615a85ff04f2) (w 0x1b1e05f80cf0dd9 0x17fc15781b70822 0xcda208c2b504f2 0x10242d946dd827e))) (q (q (w 0x27a60df89e88e2b 0x2252fc5ff1441 0xadc52f4a7f8836 0x2c765e887d094bf) (w 0x2725e9c7d508a2 0x2aba5f3c40f02ba 0x28ac3ee4be989f2 0x2fae0b2836b06ea)) (q (w 0xabc3768b23038d 0x9e415b807300d6 0x10462ff8a5f0822 0x34c06789e515f5) (w 0x9e415b80ed0d8e 0x18e20885ff00c6 0x1f4452fc4510fa9 0x3b436380d3172e))))) (q (q (q (q (w 0x104403187e1056e 0x104600986ec80c7 0x1fac0ea86bd12a1 0x1ef43b18a1904b6) (w 0x184034806500ae 0x7560b1816702ca 0x59c0b288e712a1 0xbc450189e28d7b)) (q (w 0x196c25f861113d6 0x96c35e87eb0bee 0x1e7c18685eb0f7a 0x232235ec0630f8a) (w 0xbc400c88c98b02 0x27ac4b3837307c2 0x17dc32d84bf1432 0x239e2f580630fc2))) (q (q (w 0x1d8c35e837711e9 0x3bc453813d02ba 0x75603187c503aa 0x18042a58b970fb1) (w 0x5944a8888b0e6e 0x18c3e287e102ce 0x12fc19288e68d7b 0x1af43f585f70cb6)) (q (w 0x5840ea82bb0f7a 0x108c20841d58fc2 0x1f8450c8a2707c2 0x93c5ea848f08fe) (w 0x12fc308896714ae 0x1f840b085f70cb6 0x11fc1f98012864b 0x1f8427984ef091e)))) (q (q (q (w 0x1af62fd8afe8823 0x152c3ee81130fb1 0x18042a181138a92 0x1fac4a8888b0e6e) (w 0x59415d87bd064a 0x17ac03187c502ce 0x44c3de432583aa 0x1b1c59641138a86)) (q (w 0x17ac24587488d8f 0x754363811291cf 0x295a089c063064a 0x1fac18185f7097e) (w 0x59c0b28951168e 0xc964458bc683ab 0x1f1432f811303aa 0x178c14b411380c6))) (q (q (w 0x6400e86ec83ab 0x278a57fc01313c7 0x2ebc57a848314ea 0x11443e887490836) (w 0x44c3ea85eb0fc2 0x44c5e947498fd6 0x59c0b289509647 0x1f642a2850a978f)) (q (w 0x106c508800906a2 0x1c2c22887d101a6 0x2c8c3ee8bc70d7e 0x1f140b481630e92) (w 0x44e08987d500c6 0x286235fc4f91559 0x254429587eb06d6 0x59c0b2888b0e26)))))) (q (q (q (q (q (w 0x176c227474982d2 0x134457f444f8cae 0x2e1a556c7e10996 0x18144c34b238576) (w 0x59425484bf0fd6 0x1f1408987e702ce 0x1d2439b411380c6 0x1d2603187c50c02)) (q (w 0xaec3f08b970d8d 0x15242a287bd0fb2 0x2ab40af46c78e92 0xbd407784471202) (w 0x8240e5829306ee 0x7c4132826904c2 0x62c03c85ef03da 0x15143de87d90576))) (q (q (w 0x1f840b085430a92 0xa4e3ee86c700c6 0x17dc3cf84d3089d 0xc0c186858d06d6) (w 0x2d1c294852b0fd6 0x1cdc3618713178e 0x1f7414986010e86 0x18c3e2816902ca)) (q (w 0x18a149cbd300c7 0x18e149811315ee 0x28ba089c3e50031 0x15cc1aa4293883e) (w 0x58c001850b0a12 0x2f8c3e0400382d2 0x30407646c780c6 0x1e0424986328e93)))) (q (q (q (w 0xa2c14380b5059e 0x18c3e0816302ce 0x273e05689ce930f 0x1802517c6770e35) (w 0x97c04448ef91de 0x97e03c80e88113 0x17a42458bbd1469 0x33416f8780946b)) (q (w 0x18c3e082cf146a 0x2d1e18a8336946b 0x2e1e06880c10dd9 0x27a2532ca650c01) (w 0x18c4c849e98bfa 0x2b44dd87809323 0x17342e787349377 0x271c269879e977b))) (q (q (w 0x12dc01789e2978f 0x278e3f0849302b2 0x112422583df14be 0xb3c2e685c71216) (w 0xa2c05a8781050e 0x17a43e8816302ce 0x2bfa5e9c0630f82 0x2fac51c4aff8fc2)) (q (w 0x2dcc3ee85450a16 0x1f540b481630812 0x1adc389870f08a2 0x179c3ec8bd30d62) (w 0xe4251cc5e90fa2 0x44a5b9c36100e6 0x230422389010842 0x2dcc4e886ed140e))))) (q (q (q (q (w 0x17ec27c83750a6e 0x284c4f141138fc2 0x11242498159097a 0x2d42e885db0f02) (w 0xa2c51a87d1130e 0x1f040b18287059e 0x16824c3c16700c6 0xf762d885b907ba)) (q (w 0x44e2a581130fb1 0x1f543c08bb317c9 0x59c143898705be 0x261e03187c102c6) (w 0x2ec43c082df16f9 0x1f0422887d10836 0x103c4fb49e380c6 0x51c09f87630f3e))) (q (q (w 0x1f0416f8337027a 0x56446f4a0780c6 0x281c3c08a358926 0x241436589e30faa) (w 0x2f924c3ca39130e 0x2bfc2c0862f092a 0x12fc26784c90faa 0x52433249e38c22)) (q (w 0x16e43c0890504a2 0xb3c1de849b050e 0x58c0b386310c5e 0x19962c080630f82) (w 0x8fc31a821904d5 0x25fc4ea83bd080e 0xacc15c805d0a6a 0x176c2ee844b055a)))) (q (q (q (w 0x1f542c086650bb2 0x1f142608aad0bfe 0x1fac18a830f0f3e 0xc0c51c87e113c6) (w 0x5542084407930e 0x17437684510faa 0x106c21182b30fa2 0x1f142ff84490bc6)) (q (w 0x1fac18a830f0f3e 0xc0c2038a95088e 0x160c31a4407930e 0x160420185b88823) (w 0x1bb62478a128ccb 0x1f860ae840f09e5 0x1c741ea86d306dd 0xedc2bc852b0a52))) (q (q (w 0x7d43ee81d70a16 0x155c2a887bd0fb2 0x1a7438587130aba 0x18043a187390e6e) (w 0x5a40b1800702ca 0x7d63f384070a86 0xcf42c682510b61 0x13742a185710c7a)) (q (w 0x28b4300862509b6 0x18c3e082e10c0a 0x1ce436586b1112e 0x1b1c33b8753120a) (w 0x9444ea440783ea 0x14bc19e85430b1a 0x2bfc1b581450a56 0x112c3cf87dd0992)))))))) (q (q (q (q (q (q (q (w 0x106c5e889c714ea 0x17dc22887d116e2 0x5a40b284070fd6 0x1c4c03187c105c2) (w 0x1b1c48286cb0d62 0x291c313440783ea 0x13ac09e84671322 0xb842fb84bf168a)) (q (w 0x19dc3a980630f82 0x1f5420481f50d8e 0x2e9c3e84407880e 0x28b439684670852) (w 0x1f6420387eb0c0a 0x5a40b386010a8a 0x1ac403187c105c2 0x19dc3a989050e72))) (q (q (w 0x2c7226dc1f50d8e 0x1814516872d0852 0x1f04170816902ce 0x19dc3a986b100c6) (w 0x136c3ee81f50d8e 0x5a420387ea82d3 0x7d625f844482d3 0xf541b786d30da9)) (q (w 0x15145118a2b0006 0x26ea001c00702ca 0xc3ee40078bd2 0x106c0048bd10fb2) (w 0x56412f40038fa2 0x1f4422887d5080f 0xb7c3f387811766 0x59c35882870d8e)))) (q (q (q (w 0x10a603187c102c6 0x25443e282b91659 0x59c0b284291116 0xcfa26dc0ad0853) (w 0x1f4422887d509c6 0x5a42248ad3170e 0x1f1415c84290bfe 0xa2c358888b12a2)) (q (w 0x5940b3816309b6 0x1e0226ec0630f82 0x324181813d103a 0x108c52682ad13f6) (w 0x10a415c84dd0bc6 0x1b2c4a887c50bfe 0xa2c35889051116 0x5840b3816509b6))) (q (q (w 0x10a603187c102c6 0x26443f3865b14bd 0x293418189fb027a 0x5a40b082b911e6) (w 0x108c2f184290fd6 0x2f9226dc41b0fa2 0xe7c03880ed01a2 0xaa457f8281036e)) (q (w 0x192426484cf11e6 0xae451388950faa 0x1fac0b4816109b6 0x19743ea41618852) (w 0x10a43f5816908a2 0xa2c16f800682d3 0x1f040b18167050e 0x5a43e8841b00c6))))) (q (q (q (q (w 0x222c4e08bc6800f 0x17dc0b280070d62 0x18c3e084290fd6 0x5a43e881610f8a) (w 0xc1bb8b86800f 0x1adc389870f0896 0x10a43f585f70d62 0x1f9c0b487d10836)) (q (w 0x1c3f386c7000e 0x152408987dc8007 0x1e00187bd0a86 0x96c3c081570ec5) (w 0x5940eb80e905be 0x1a7454c8061050e 0x1d0c33b828b015a 0x59c00187bd0c02))) (q (q (w 0x1c0b180630f82 0x1e06989b08007 0x288a031c5451455 0x151455841138a8a) (w 0x58e2f68b4082c3 0x2cfa0b2c5e715d9 0x196459041678bfe 0x10a62b08a9c82d3)) (q (w 0x2cca149c01b0525 0x50c12a44db8bfe 0x13762fc8ad684ab 0x8ba31ec149131d) (w 0x197c5ba422f8416 0x14ec2e9853e8d8f 0x14fe2a38a5a8a77 0x2bea369c5f716ad)))) (q (q (q (w 0x21aa36ac391007e 0x1dda387c5490a96 0x29323b1c7750a8a 0x27842ff844b1276) (w 0x1e7e27b89788f03 0x299a3dec4931625 0x13435d47c1803a 0xa1c11682bf0146)) (q (w 0x25d415181d70516 0x9bc361869d0cee 0xa1a15fc003034a 0x19dc15f81d7041a) (w 0xafe0d2826f0d3a 0x2a6c11d867903ad 0x19e629f81a50a8e 0xac02680a30cdd))) (q (q (w 0x222c145850b0546 0x1a6434b89050e16 0x13dc14e800504de 0xc0d2854702f6) (w 0xafc011828a8d2f 0xa74002826f0cee 0x181c20a85c4857f 0xedc2bc866f06aa)) (q (w 0x142c284891b004e 0x75c02482bf0e22 0x1b6438e869703b2 0xa7400286a50cda) (w 0x6942a3852b15c6 0x5ec137867909ee 0x9e001853f0ac6 0x105630784170b89)))))) (q (q (q (q (q (w 0x18241aa896b0b89 0xedc3748a8b0dae 0x104c52a44178006 0x183c20a85c50cc6) (w 0xedc1078027082e 0xafc388850b0a12 0x158c571829d000a 0x76402481d70a7e)) (q (w 0x13dc0d285470a56 0x60414540278006 0x105632d89668093 0x142a20bc40b09e9) (w 0x2a4229fc28b1702 0x237429445798bf2 0x1826118822d0b8b 0x18d2307c86d1565))) (q (q (w 0x1f8233cc58305ee 0x6dc0f64697897e 0x152c402469980d2 0x5400680d88d77) (w 0x35e06b8af28daf 0x4e409d814d0211 0x1f1605f80ea8277 0x34c2f88b390a0d)) (q (w 0x1f56137894c8fa3 0x64009801d0e65 0x124c31b47d98ef2 0x7d62fb81f48fbb) (w 0xa8414f804b01bd 0x1fae02e84468fcf 0x180240ec057088d 0x2226444891b9156)))) (q (q (q (w 0x24ee2fd837513b9 0x19e00680671619 0x253620283f90025 0x279a2bcc65b0af1) (w 0xc3b7496b8006 0x68600181a08edf 0x2a331c0030cc5 0xc333400b8006)) (q (w 0x19c600186708ccf 0x19ba334c0030cd1 0xc352466f8006 0x1a9e00186a68d4b) (w 0x19b2351c0030d45 0xc0fb466d8006 0x25e60018ada83ef 0x2b2a475c00311d5))) (q (q (w 0xc36d497f8006 0x1c8600187208db7 0x1e52001c00316fd 0x5144c949879766) (w 0x263e18a84af134a 0x148c3378695035d 0x261405180dd046e 0x1a5644584af1122)) (q (w 0x224615c85cb1041 0x26464128545104d 0x208420d800915d2 0x119c26f83ed0572) (w 0x20b21f6c4511122 0x1e41f648918572 0x180434a8b2d1122 0x12bc15886430222))))) (q (q (q (q (w 0x1b2401481cd015a 0x1b3c38286cd122a 0x51418a898f066e 0xfb435a828687db) (w 0x2b7418a84af134a 0x135a1f6c315028a 0x112c1ef86b588b6 0x17a44e3843b0d9f)) (q (w 0x1fc4448c5ff0836 0x180422886950fee 0x1364091863b1006 0x1afa34ac111015a) (w 0x114442a88530bfa 0x224626c88911363 0x26ee4108a7f1049 0x11444dd85431121))) (q (q (w 0x2244004886e9123 0x25d44dd89b10836 0x11442a1854903a2 0x1afa0e8c17b0c02) (w 0x155c4ab46bf8a9e 0x18ec0e886949123 0xac4321858d0246 0x222c0568315095e)) (q (w 0xa436689150d92 0xcdc3658905050e 0x12bc4d2814507da 0x1a920e8c98f062a) (w 0x2b643ae43ed8cde 0x7460a2831503a2 0x1a5611182170b65 0x1a3e0c1866f0d1d)))) (q (q (q (w 0x19a4352868701e9 0x1a4c0d640f58cde 0x6439741ad8d46 0x1a1e432801d0026) (w 0x1a4e2c083ff0b5d 0xcdc19e830512fd 0x26c62118ad0931f 0x28824ddc17b0515)) (q (w 0x118c08449d5856e 0x207407440a98152 0x1fac40e88b288c7 0x1a7c37e847a93bb) (w 0xa24014868e88f7 0xad44cd468f850e 0x1bf611885928d3f 0x241423b80b5136d))) (q (q (w 0xadc50f49b7911e 0x236444349e3819e 0x3a4f3c30d0542 0x17f41a0400f85be) (w 0xd7c06884388683 0x15ac20485ae940f 0x2b44704a138ad2 0x28862a68538943f)) (q (w 0x18c2511c0d301d5 0x28ae2b4856f0bd6 0x144a51cc1a512e9 0x15b42b4835d0bda) (w 0xac4258896a948f 0x6940ed4a558c7e 0x106c2ff85e494b7 0x17c413c856d0ade))))))) (q (q (q (q (q (q (w 0x299e2fa864e94bf 0x2a2e43e8b6d0f31 0x2a4628a8b0b0a25 0x2a662b6856903fe) (w 0x1baa54ec0ad106d 0x4ea556c0bf019e 0x422558c01500b6 0x256a559c0cb017e)) (q (w 0x2b2e2b6856b0aa2 0x25ea56bc13f0e99 0x5143db4ad980b6 0x29c1a54adb8676) (w 0x2f41a540a7807e 0x2b760ab80e90192 0x1f4613c82b70fa1 0x80c43688cb0a29))) (q (q (w 0x232e2b68569040e 0x1d0c39b86c3134d 0x21f43ee8798934f 0x2bb640b82e105be) (w 0x18c2579c9270891 0xb3c43e863709c2 0x15a42b783350562 0x1de257fc4a904a2)) (q (w 0x2c2e432814b04d2 0x2c3643e82e1102d 0x2a2a589c2b90551 0x15bc16782df05c2) (w 0x197c31a4a8b8ad2 0x195a58ec5690926 0x232a590c88109a6 0x1eda465c86d0bde)))) (q (q (q (w 0xc0c186830f1642 0x1422590c56b0ade 0x2202599c211042a 0x2c845ed8b398bee) (w 0x1f143754b4184a2 0xc3c59c4b5780d2 0x202c4324b219642 0x2f5c42c836908a2)) (q (w 0xaec0f681890746 0x232e46584fd00f2 0xc0c5a08b131055 0x21b2589c251066a) (w 0x2c4a523c545148e 0x291c30087430da2 0x205c56588751516 0x2c7443e4b399196))) (q (q (w 0xb3c16f82e10f32 0x1e640ac8930963b 0x220443e8a2d08ee 0x1fd432f83770696) (w 0x21b450988f50cba 0x223c48a86010a8a 0x2c7458986cb0d9a 0x2164228886500f2)) (q (w 0x1f9446588171672 0x10c2465cacb10ea 0x10c62b5856f0bee 0x10a245fc8bf0669) (w 0x28b40d5858f0006 0x18fc46782890c4a 0x225c482888f12ea 0xcd436486cb1116))))) (q (q (q (q (w 0xb84302830f04de 0x2c4e03b83929263 0x2c7613882730341 0x254259cc3150f6d) (w 0x1d0c36181a5152e 0x1eda54bc7370e26 0x77446184a9138a 0x1b8a4e2c41b0bfe)) (q (w 0xf54338c36f0ce2 0x18fc023802504ee 0x254454b81d7054a 0x18140d2830f14b6) (w 0x225c3a1869d0d86 0x2d062a486010e6e 0x1bc4f08b010691 0xcc4159406f871a))) (q (q (w 0x80c4d882810982 0x25a5b6c5ff040e 0x1edc049874d027a 0x2e1412883a90406) (w 0x103c1c2803f0076 0x152410181ff04d6 0x1bac56588751002 0x2db4375898106ee)) (q (w 0x18ec3f2806f06ee 0x197c43e8b411056 0x15a4135840f0b5e 0x219410181ff0ad6) (w 0x2b2c43a88cb1002 0x23c21c2c84304a2 0x26061818845133a 0x4f40a7833b0f32)))) (q (q (q (w 0x260419d414f84a2 0x1baa4c0c2510292 0x2f4064806f06ee 0x53c4c087991292) (w 0x1d0c54b86d11056 0x21d440085490fca 0x9ac20683851596 0x1be10181ff1196)) (q (w 0x1bc4c0c36b1625 0x1d0c36889650f6e 0x9ac128840d0c02 0x20042a4820303fe) (w 0xe1456588751196 0xe160bd886c80df 0x1a0613b86670d01 0x173c40b8a990709))) (q (q (w 0x200415482b3056e 0xc0c1958ada870b 0x19742d7486d84a2 0x26762b4856b081e) (w 0x205c3cc80cb1291 0xcec4ba813d0292 0xe1254cc2511642 0x2a6441585f910da)) (q (w 0x1b0c368825103ae 0x152430087430d3a 0x219456588751002 0x9ac0378881133a) (w 0x2a6610181ff1196 0xadc1368929102d 0x21b41c282a90566 0x2a640d2882b0bf2)))))) (q (q (q (q (w 0x1d0c43e86d10cee 0x10342d786010cb2 0x21d42b4856b0a92 0x267443288011596) (w 0x232c135806f1102 0x1932037c20303fe 0xcb42b5856f09a6 0x1b44101820710da)) (q (w 0x1bc2a186010e86 0x17dc32743858bee 0xe162b5856f070a 0xe12436c2e70f31) (w 0x1ba1c2c06f0b56 0xe1443284310b56 0xc3c154882a870b 0x114442c48cb8606))) (q (q (w 0x26762ae806e9253 0xdac54cca970c01 0x2b2c43a806f0a86 0x111c40083851102) (w 0x269c3004adb933a 0x69456d84a91683 0x1bc2a1899d1002 0x22041878acb10ea)) (q (w 0x18c4586499d870a 0x112457985cd056e 0xb3c2ff85690ade 0x112c1c48adc95b7) (w 0x21f431885cd15a6 0x1e6456d84a90562 0x15bc4fb88650292 0x20ac2ff85690fca)))) (q (q (q (w 0x9ac39b8897133a 0x80c0ff85ad0b56 0xb3c19d813d00de 0xe144408251066a) (w 0x2bfa1c4c7430da2 0x219456d82b30b9e 0xe243db833112ca 0x22041288207066a)) (q (w 0x267441585ff070a 0x1cdc44b87430da2 0xe2603782030b56 0x15bc16782e11409) (w 0x2b44a445ad8ad2 0x9e440b85ad0512 0x53c159826d0b9e 0xe2418183150f6e))) (w 0x80c0ff826b0b56 0xe14440806f0a86 0x1b444ce882b0bfe 0xa7c7430cee)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089819494550180372486),(2,1491011),(3,99515802632276),(4,125908377288852),(5,1805979735667294212),(7,1387155418031472669),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,702641815212294172),(19,59488956659663841706005026728650768388),(23,990895282853224581),(36,11363649242107861958661),(38,13208337187768711176199),(40,130868802688602808906743815),(49,1612345298226036774),(51,68916594074382001775976583),(55,129208186970278),(63,468429893160960036),(67,38884340957047103400135936313234882695),(68,62870599741582824055120008),(83,7342691439533838475398),(84,116010960257179),(92,15503868102),(97,99516473909395),(106,959366236432547868),(107,7859209291242790887558),(122,1753254225954763819422961832527388271059811970501207703556),(124,139102919057565),(126,8080619758073603588243),(130,1013431976714674336),(136,67),(137,1612349146651205670),(142,9371954918370355814558),(144,10738630789),(157,67103426624814251013980302),(167,1697986264014586022),(176,1612345298225651719),(177,125908847075538),(178,1153060608197230779),(179,14295810231),(180,1148557008569802909),(193,10773348923201055662084),(201,810742502202318980),(202,1026919682631073957),(203,1026915284316102788),(204,1026919682362613892),(205,1026919682631049348),(208,2150190453584585897409895756611588),(214,262460819745340580137078677510),(215,10847144907794660253702),(225,819750800968704134),(226,1035927981531660455),(227,1035923583082487942),(228,1035927981128999046),(229,1035927981531652230),(232,572010483016966175),(234,9002961468658854166676),(238,14899912887),(239,572014331307483165),(250,140202833756358),(251,1769972931565568044),(269,66800826099900788803485832),(270,1153052362061512877),(271,623995531322313148935049543828),(279,114861087508177387602190381),(282,1396146124410445839),(284,120960574922900),(286,128452426897000134244352014),(298,175925014814737),(303,11342708884),(328,846777897163456660),(329,959367887847751827),(333,1107989974287311029),(340,104465954168998),(341,5192928284428055190603983178080418),(344,1720444885033271358),(351,589428544610069734352581354115625377890313),(352,130870721258093759498174490),(357,8449437548707872800916),(358,9076897086833086128283),(365,1711436584052023325),(378,8633927506343123763357),(401,9408893424920318804130),(402,2547816),(409,1391646373744869408),(415,12349415584),(416,1040432681274720425),(420,887298196832829572),(421,896305396087570564),(422,950348591616016516),(423,124804368744580),(426,1459212463857246212),(436,1026937276964839556),(438,108202698242201285713911815),(439,179225630400518),(441,16510599387),(446,14899863687),(450,140203504574630),(453,100067639034004),(459,1013430876330582176),(460,9003038029852519579796),(461,15053020595190753755202),(463,923326993851793540),(466,932334193106534532),(469,986377388634980484),(471,119860593524899),(473,37480722203630075017445425),(484,756685010942066728),(494,77380624464302782478155950),(502,262463237744553761983627837444),(515,123706400809108),(520,1153060607593250989),(522,9408979023553500029150),(523,1153045214430232721),(524,1801489334609272850),(530,9224371956933029240979),(532,15053034108739421585474),(536,140754603040993),(537,1107986125593821247),(540,120960574849172),(543,1396149973036736534),(547,1818822),(550,17114062983),(551,9408947493956987961534),(556,126035018123768025208995866),(561,122056529313927),(568,572014330502176785),(573,2150173130585465956269840052797468),(592,1135030266232471708),(595,959375034069352613),(597,122408425186410819356295234),(598,1108013067185807526),(610,1153045213557817503),(621,108864000680102),(622,77078356106898277798420642),(637,15436906723),(640,1022576255403432186992226877477),(643,959367887847833764),(651,1062977070777794724),(654,1153061708313116883),(664,9445795942258902958247),(665,563007132186959901),(666,131404995559591),(669,1071984270166769830),(671,257522057164172478927826354196),(699,1639370194458083372),(700,9408979012007553851551),(709,1135037413527748780),(713,1648378493358686254),(714,1648386740299874350),(720,1144045712428351662),(738,886458763938104537795170590758),(741,139102986608788),(772,886458763716739078921877053478),(775,1026940575633997924),(780,1148555905367113890),(782,1144052860663316666),(784,940942028867007175288410374204),(794,1153060608667254972),(796,140201827098822),(798,563017030140674077),(802,7748766872050519959116362566647870),(809,1153061708313116862),(810,113260906135695),(817,1751936540138848260),(818,9445872504003465158832),(819,1769950938648330244),(820,1787965337157812228),(821,9076897086833690108082),(822,1751958533056086060),(823,1823994134176776196),(824,2878011867357325082628),(825,945855437886095507),(826,15385147558008749203476),(827,3547445),(828,1153060607593193645),(829,124826092160020613624643610),(830,3080425),(832,19949305395189564647194628),(834,3350807),(835,1008926177124515936),(836,3547423),(838,3252517),(839,51177306242105847302383458256748167174),(841,1153060608801571021),(842,1071984268623061157),(843,140754602958993),(844,8560118013149324804231),(845,3481897),(846,3547433),(847,9002857885317668872356),(848,14499618272979467206722),(849,1783483730447679532),(850,1819512527466643500),(851,1842030525603495980),(852,14794766178158820032578),(857,1107989974287310899),(858,9371954918371362455710),(860,15790975927630359339028),(861,1144006672785416293),(862,70126220951332925597876358),(863,135255904018661),(864,3137847),(865,3547447),(866,14942340130748496445506),(867,76473118406819920859414704),(871,76775866352542144603504798),(872,3547457),(873,77078356106898277664047263),(874,8560316187477793742984),(875,954862087519248519),(876,3318085),(877,3099395315889445421062),(878,1441185969645805597),(880,3318087),(882,1896082519909613618),(883,3318105),(884,14610298737421724516418),(885,129202415255684),(886,9445872500153832145056),(887,80273342496875),(888,756685010740740136),(889,9445881522749001441487),(890,3514709),(892,1026900988382969956),(893,954843394345042004),(894,1648378493358686257),(895,12950091770787864870978),(896,1134987379439861884),(897,70126147096801536703266948),(898,3514721),(899,109412279795844),(901,3416421),(902,9408965508355497320607),(903,126459138875433),(905,3383655),(906,1071986469257355440),(907,3449191),(908,495453140528414790),(912,37480722140567033904218156),(913,1143994578694602878),(915,819735405523927094),(916,1837529677708247086),(917,1035908187637710950),(918,1860053722890649650),(919,1008886589873487968),(920,810728206269186100),(921,657604719426961424),(922,8486448130995493683368),(925,3121529),(926,1387163114612752404),(930,57178631569440),(931,126034354072493372836585513),(932,117110337593480),(933,7748434239113395339411),(934,572014330502184991),(936,936841641964216462),(938,3137845),(939,15503990919),(945,1035953268285317136),(946,138548934582325),(950,4685941398222678515741),(951,51177427936563469212387987541813526534),(960,7305739416137075032118),(965,3837161480653973463057),(966,125908377272456),(975,107598235332395619655786537),(980,1148518522240155807),(981,711649014467035166),(990,9445872502354197520541),(992,8634058124478226407589),(994,101167217770643),(995,125909182619784),(996,1892571),(997,101167351799943),(999,15385071003414905503780),(1000,8412674664949647474820),(1002,4686035998005652791334),(1004,981897982155816976),(1006,76473782561670216627486877),(1008,140752589668497),(1011,93702007689092160372850706),(1013,14899536007),(1018,125909181988997),(1029,127558449922184),(1038,14899290247),(1039,8560329705973257527465),(1049,1711436585126035509),(1051,468407350286786580),(1052,1148533915738488991),(1053,77077654905422054654574754),(1054,1441220604396478496),(1055,57178765885472),(1056,1892579),(1058,468403501526155293),(1059,572014331307491359),(1061,959359089606967336),(1063,114362498228360),(1078,129203086270525),(1090,1441184869798641695),(1091,1441184869798633501),(1092,4686036001856560750623),(1093,3383607),(1094,14093884498192760234015),(1095,3416445),(1096,125909249728676),(1097,15369674899),(1098,17114579154),(1099,3383679),(1100,8744801651410431770822),(1101,1695903),(1102,1843407),(1103,1098995421160833157),(1104,117112082702469),(1105,1067469668241670228),(1106,9445872512251077689564),(1107,123707407458440),(1108,13208364209916567396422),(1109,3137913),(1110,120960574963893),(1111,3121473),(1112,113260906021007),(1113,91268995678343),(1114,1148519072331612319),(1115,9335151507164830122180),(1116,9003074083391570215081),(1117,67102983767833649421090950),(1118,1108013067185963174),(1119,169878707732528),(1120,1892562),(1121,135255031431327),(1122,123707407442068),(1123,1099002018432434381),(1124,9445881522748867059900),(1125,1058447078642933823),(1126,1818759),(1127,1720444884831944759),(1128,17114603655),(1129,3137857),(1130,1026943867390058592),(1131,127558449938568),(1132,2629943),(1133,81919253839900),(1134,1396170314471628838),(1135,140752589652128),(1136,1387138925356941332),(1137,17114382495),(1138,1139536614907412668),(1139,139103322153141),(1140,1143996227424780340),(1141,262470492037476332793191841836),(1142,88521222914078),(1143,2531432),(1144,104465887019174),(1145,1148522370933645490),(1146,123708347064456),(1147,175934678630432),(1148,17114480799),(1149,87421711712392),(1150,1139527817807241364),(1151,756693258620698654),(1152,127557107761288),(1153,1053947328648847525),(1154,3416373),(1155,101712006660136),(1156,1153060607593390268),(1157,1153060606586618013),(1158,3407976),(1159,16510500999),(1160,9334881264245931221140),(1161,1044936279962443912),(1162,3449209),(1163,3088705),(1164,2629736),(1165,3137640),(1166,13221953669),(1167,123705595429000),(1168,15101116575),(1169,1720444883154198590),(1170,9445872507302470000848),(1171,116010826260646),(1172,15772319841),(1173,77380587633871626576699580),(1174,9445872500154973159629),(1175,1148519072331612326),(1176,314474552710761668426156384304),(1177,1153061707440586911),(1178,1144045712428294318),(1179,77379886544987041975279776),(1180,101167352135846),(1181,15503991003),(1182,4685743240939793858592),(1183,3121461),(1184,13208765030283403345958),(1185,1391681012522254396),(1186,14020097521897922011165),(1187,117111746961556),(1188,10738630801),(1189,38388006873147058443141158),(1190,8634089656273022886021),(1191,1441184869798772767),(1192,1396185707164614694),(1193,140204712960220),(1194,4686035995257343541280),(1195,1044961022799683748),(1196,2924648),(1197,130857454854370),(1198,37783433282875301464260644),(1199,13540387581146570522690),(1200,274854729019115366590001463342),(1201,10921215642752396894246),(1203,9445881522749001547998),(1204,38387896201690914952200230),(1205,314470321470415540720478142508),(1206,1711498158918287452),(1207,9335106447525834768546),(1208,1387141674270367780),(1209,89464347758918367367462917),(1210,1396149973036736550),(1211,9335106447525364908189),(1212,63473212927221098099327446318045315116),(1213,76774980719648480066527374),(1214,5152341179579961596259676821143700),(1215,1819512527466668073),(1216,127557308653639),(1217,1711437685778645084),(1218,1396185707164639270),(1219,1139537163856953372),(1220,76473634987712128990462130),(1221,981901280825409620),(1222,1387177408264028180),(1223,122113314174699270299787296),(1224,1035953270835454006),(1225,2287666510258040471572),(1226,123709823770784),(1227,4612235516959716245536),(1228,14020088513049064480837),(1229,9002857885867559002276),(1230,129204495892535),(1231,108312969494662),(1232,9002839869819446468756),(1233,9002857884217016221747),(1234,1720444882952634419),(1235,13909417040410885677094),(1236,633902378470239620021729198242),(1237,1396146124611698710),(1238,4686035995257209282592),(1239,1711436586065690677),(1240,14899667091),(1241,16510500959),(1242,1711436584052031539),(1243,15385147554160458506269),(1244,959367336615452819),(1245,11363649242107862130708),(1246,101165741351060),(1247,12349243425),(1248,1396146124611698719),(1249,2287666510258040504352),(1250,115461086756338756102381690),(1251,16510599381),(1252,1441184868859117585),(1253,1720444885033271351),(1254,1013430876397371551),(1255,120960573808661),(1256,1892499),(1257,134154714382484),(1258,135252212621487),(1259,140200014946463),(1260,123708347285640),(1261,139650795937950),(1262,14899331207),(1263,16510402707),(1264,13289054355),(1265,1031424932129947781),(1266,9076694401758298259591),(1267,2213857014314522877974),(1268,8781695141208258961583),(1269,633902378470275642221879804062),(1270,69521019982603231002116230),(1271,101166278246535),(1272,9002839869819446362245),(1273,1153045214430601376),(1274,1153060607928934560),(1275,1153045213624926367),(1276,140752589545632),(1277,12349341829),(1278,117111142907997),(1279,846777897163456669),(1280,103366442524805),(1281,1153060609606852796),(1283,14765695109),(1284,117112082825397),(1285,15101190279),(1286,1022420481855627428),(1287,1022418282630906004),(1288,14295793845),(1289,140753260839137),(1290,1067447680156934276),(1291,15101288646),(1292,17114603718),(1293,1040432681274720391),(1294,127008492503172),(1295,1387190602537803812),(1296,9076870067985376362662),(1297,117110337872032),(1298,1040435979876753589),(1299,17114603730),(1300,77077654905422054855901346),(1301,1153060608599883957),(1302,1711437685778513980),(1303,2941237),(1304,9408911461862038323398),(1305,12349530275),(1306,140754468741277),(1307,9076870068535266418886),(1308,11437445230550093045801),(1309,9002970490149545255045),(1310,1720444885033402430),(1311,139650191056927),(1312,1135007172124975158),(1313,77380661402821425928437922),(1314,1135033560404377661),(1315,1058473470075936871),(1316,468407350286606365),(1317,98966516506685),(1318,63777626210742465494925444),(1319,1153045214564942031),(1320,1720506457818873918),(1321,9002857885867424759941),(1322,519972560685230346670207241320874834755615),(1323,9445881522749001416894),(1324,16846340294),(1325,89464348038150891925479432),(1326,10738630665),(1327,129206911951029),(1328,12147966099),(1329,1108016365720846502),(1330,2433128),(1331,9445881521099197178046),(1332,9445872510600199241915),(1333,887303695062114436),(1334,108202698242201285109932073),(1335,108202698242202934377373737),(1336,14093884489946423025695),(1337,9003002017000365400221),(1338,17114480847),(1339,139102516822221),(1340,14094708658021262041135),(1341,1144034165945630846),(1342,14093884496543291498527),(1343,15369674900),(1344,208924121587772),(1345,13893157023),(1346,208915598639163),(1347,1148555359906676926),(1348,1720444884831576111),(1349,129206910951477),(1350,15503966421),(1351,1148557009711120606),(1352,604186074354943536044875022504),(1353,1603340298196131876),(1354,140204712902846),(1355,113945944440104512735600681),(1356,4685941425713019543593),(1357,13208337187768912715823),(1358,671093523109830709),(1359,1135029710100594718),(1360,1396220891536703526),(1361,9445881511203122577584),(1362,13134568226422474448964),(1363,210015244607582),(1364,210015244501051),(1365,134702322122836),(1366,129204764188806),(1367,17114652898),(1368,67103426665348848495616135),(1369,981886985496125589),(1370,1441221708136013856),(1371,1441220604194979871),(1372,1622111),(1373,778311),(1374,886461786031288140784453672992),(1375,1720444884026376251),(1376,623995532539951397781544075412),(1377,1148545463832068262),(1378,1004419273592569886),(1379,8634058123378378948740),(1380,269902968788186869195566759980),(1381,1925351),(1382,1950128466028879904),(1383,17114652894),(1384,14899888311),(1385,14094360711),(1386,17114505414),(1387,572014330502176797),(1388,628940642682585683704784609415),(1390,7342533810797430243462),(1391,1153061707440578750),(1392,1860056473280430142),(1393,13208332683068297371689),(1394,1818695),(1395,127558852673672),(1396,15503851656),(1397,15237906878391454023718),(1398,619043772825608302240235683901),(1399,1098981675520925859),(1400,2287666511357552099350),(1401,1108007566473355430),(1402,14295670917),(1403,1892574),(1404,135254024773791),(1405,8560316187477793636484),(1406,42041825443638678169279933591151755396),(1408,127556637565063),(1409,127557309087877),(1410,8560316187478465282246),(1411,9002970490152766840979),(1412,8486452634595120971910),(1413,1058469069614030881),(1415,7261830578286269596025549368918022),(1416,66498484090639526938181777),(1417,127557309087889),(1418,179225630400551),(1419,1396172513025081391),(1420,17114554566),(1421,1148553160413692102),(1422,2150190453584401461496005454520324),(1423,68010157747890537750462598),(1424,15771099191),(1425,815244451958128785),(1426,117110136447136),(1427,1720497661725851710),(1428,9335178535360133865692),(1429,1153060609606852828),(1430,12349415572),(1431,9445777926760882086064),(1432,86871083065377),(1433,13134550210374361653293),(1434,950348591616041092),(1435,101165741252743),(1436,129203220504639),(1437,756691059061342248),(1438,9003074085041173471396),(1439,16510525638),(1440,4685941420764680347686),(1441,1153051262550024368),(1442,140752589668512),(1443,1441221703773716511),(1444,1098999269653364869),(1445,73751743860435318383739014),(1446,123707407540383),(1447,140752589668572),(1448,1112510068535476372),(1449,999920077851213972),(1450,127557309071529),(1451,71031181119423041154130052),(1452,9076870068535266394319),(1453,486445941139456068),(1454,139103322226908),(1455,15369773189),(1456,1013431976714281105),(1457,15369674959),(1458,16443490514),(1459,123709958095008),(1460,127558852575368),(1461,15101116585),(1463,1153061709118496990),(1464,17114505375),(1467,1139534415078768788),(1468,9445872513900345000141),(1469,87971467501701),(1470,1441205211233746973),(1473,16510501071),(1474,10671521937),(1476,1098995421161300116),(1477,7674606730970861240456),(1478,54407417838835188569137184),(1479,1441185968370745361),(1480,127557107744904),(1481,127557107253381),(1482,13208945174268498165830),(1483,128658230222983),(1484,9003056068993060610181),(1485,12349341831),(1486,1441205210763886623),(1487,9335151507164830122148),(1488,1153045214564941981),(1489,1396185707164639254),(1490,1053966022494265479),(1491,15369732309),(1492,1387141674270367764),(1493,1387137825643929620),(1494,125908847075509),(1495,16980287693),(1496,139102516822173),(1497,16980287645),(1498,127557107253383),(1499,17114652897),(1500,1098998719897100436),(1501,10738630791),(1502,1103508364892496040),(1503,468404601373302804),(1504,15385134050509878386741),(1505,1148541614937571488),(1506,15100797063),(1508,981889732597473426),(1509,14765695157),(1510,113812742635655),(1511,2941032),(1512,1892565),(1514,5192923331761572821935160869372066),(1515,117110337872008),(1516,574473698252265855907775185030),(1517,1441221703773904944),(1518,9445804952206936891567),(1519,9002839869819446468741),(1520,15385147558008279416877),(1523,1013406682913554568),(1524,17114652901)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2746862,get4 s2746862 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2746862 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x173c13c8aed1615 0xabc16785690ade 0x79c465833b066a 0x9443a186d1029e) (w 0x17fc1c2888100de 0x150c300899d1056 0x2a2c3a2406f80de 0x155c0b38066829f)) (q (w 0x9ac1d1840d1602 0x71c02e81c503fe 0x19e0378acb0406 0x4f45eb814f102d) (w 0x21d4523825101de 0x2474375414f9596 0xddc27181cb1362 0x219440588f51426))) (q (q (w 0x3bc0a7885908a2 0x19c0f281e303c2 0x19e0378acb0406 0x59a037c65d0861) (w 0x53e0e381c500ba 0x18a0b3c05d0895 0x2ce415841e1979e 0x18920f1c4a90982)) (q (w 0x27ec50e41e58c0a 0xd444fe41e782aa 0xe260bd8286870b 0x1c721d1c1610cdd) (w 0x68429544318cda 0x5f41a9850a8343 0x17ac17c87dc8b57 0x18da2d6c5690ade)))) (q (q (q (w 0x246c158471d8bce 0x6bc0fb86909197 0xc4c18486a4835f 0x2676458813892cb) (w 0x5544f889ef0dd5 0xabc14d84230662 0x80c2b785ff0bca 0x17ac31d856d040e)) (q (w 0x23a2b7c279056e 0x42456c80bf1292 0x13044bd8137088e 0x16b41d683a902aa) (w 0x80c103832f10fa 0xb3c32f8a2a93e3 0x1b444f887b7110e 0x15bc41586010e86))) (q (q (w 0x21f42d687990c76 0x39c06581088adf 0x5402c8055026a 0xeb41038203038e) (w 0x79c45389fb16ae 0xabc19881550982 0xadc13c85ff0536 0x18ec10382030fca)) (q (w 0x39c034808e80b3 0xaec1d482031646 0xeb44bd81371566 0x4261018207065e) (w 0x21d4074806d1439 0x2b6454b8aad011e 0x424223880106d6 0x80c3f2815512f6))))) (q (q (q (q (w 0x272c254863b0752 0x1cdc44b80591056 0x21d2084c56f0c02 0x111c1b58a9706ea) (w 0x16441589cb0952 0x15bc3008737112e 0x3bc4fd8b5680b3 0x16602c88010576)) (q (w 0x4f40ac886d168d 0x1b4408487b700b2 0x1662b786010e86 0x3bc4fd881d0dd5) (w 0x130455884468213 0x81c18183150f6e 0x10242da43a9875a 0x17ec53143ad8cbe))) (q (q (w 0xeb443e456f90ea 0x219403385690ad6 0x200412d8334875b 0x103c15c83a90ef2) (w 0x26c427681090dd6 0x1e640ac802f03c6 0x1b444e28859136e 0x181439b88970e86)) (q (w 0x7fc103861f05fe 0x223c1708a2d08ce 0x16440b86010e72 0x11ea017c3ad10ca) (w 0x10a4025810f0006 0x18fc19b83d708aa 0x26144e588370542 0xbc415826f061e)))) (q (q (q (w 0xb843128a2d0772 0x223c44b83ad0c0a 0x1ce439b86d10d86 0x210c2af86010e86) (w 0xe4328059102e 0x2194001806f1101 0x15a42b587148007 0xc2a1886500ce)) (q (w 0xcd40e789748007 0x1662e38630805f 0x19e119823b0a51 0x1be0018a5f1251) (w 0x227a084c0d101d9 0xa0414486eb015a 0x53a0f1c26d0b9e 0x78c15682b30572))) (q (q (w 0x2b4c30087430cee 0x114442c8bd10836 0x17fc00182030606 0x25220f1c06f102e) (w 0x5243bc8799019a 0xcd419b825b027a 0x216430087430da2 0x78c001880108a2)) (q (w 0x2b4c06886ea83c7 0x1e420d80ed0e92 0x78c15c845110b2 0x2c34141e38006) (w 0x3345c242038fce 0x52c3db87990ef2 0x1b4419b81450292 0x114442c86010e86)))))) (q (q (q (q (q (w 0xc0f1882b1642 0xc069892883c7 0x6740d2856e840f 0x268a11dc56d0ad6) (w 0x28442f8829f094e 0x7fc22888590476 0x2c8410388010006 0x1d0c361806f1056)) (q (w 0x180440b81e3059e 0xaec1038b2c80df 0x23aa037c81700de 0x2a2c49441ff87de) (w 0x1be0f1800300de 0x5ec27b82bf03b1 0x81e140874a83c7 0xa11dc14b171d))) (q (q (w 0x256c43a400388a2 0x150c0018859148e 0xe2b5856d00de 0x295a037c4c70af1) (w 0x15d431242bf8cb6 0xea632f87bc85ff 0xeb60bd82df0519 0xbfa1f7c9650c81)) (q (w 0x197c46f42ff85ca 0x11ee4eb87ae8853 0x1544253c4090719 0x15a62a8838c8abf) (w 0x16e22b5c06b0e01 0x24422b6c57b0aae 0x208a2b7c0cb056e 0xadc497447b88f6)))) (q (q (q (w 0x16b60e0853c8af3 0x20b2011c02312e5 0x9e42bc46eb856e 0x1c562a88ac28af3) (w 0x1d2e0aa815d0ec1 0x1de60ba82dd0519 0xe6a3ccc60d14f9 0x190c32083d50c16)) (q (w 0x165c27c8a3087ab 0x17e415947b78a9a 0x11d423586e88f7b 0x15ec2ab85168fcb) (w 0xc1c18886a28fcf 0x205e5f387689003 0x49609481250cf5 0xa32094c1550efd))) (q (q (w 0x1cb20bac17505d2 0x165c533467b84e2 0x13e42cb8a208e5b 0x694296482b8bea) (w 0x210e32f880e8a5b 0xb2c4d0816b1451 0x220c37585ef04f2 0xc40c886f105a)) (q (w 0x216632f88228597 0x64a432c54d0a25 0x13e443245898b12 0x826001820890cb) (w 0x24da043c003010d 0xc4bb486d8006 0xbd600182f490eb 0xc8a43ec0031205))))) (q (q (q (q (w 0xc4b743238006 0x240e001897c9103 0x28a2155c0030555 0xc41d49118006) (w 0x4e00180129077 0x7200cc0030031 0xc26e401d8006 0x1b4e00186d289bb)) (q (w 0x2e5a494c003158d 0xc5ea492f8006 0x256e00189a8926f 0x25324b2c0031749) (w 0xc3e0494d8006 0x1fb441587de8007 0x21a23e0c16d0fb6 0x1cc223dc80f08f6))) (q (q (w 0xc2c352496f8026 0x4c00e872692e7 0x25ee00e870092ef 0x4c00e80190e55) (w 0x1e42ae880a92fb 0x7400c896e9347 0x4c00e86f092df 0x271627b85089353)) (q (w 0x27c62eb827b13d5 0x1df24fec5bf050d 0x644bd4a058296 0x82c19a497b8026) (w 0x1a92347c2870d1e 0x1e12509c2d105ba 0x27f43134a2185ce 0x5bc0b5829693fb)))) (q (q (q (w 0x28ae27b850a9453 0x28c60ae840f1715 0x1e42523c58d0ca5 0x1e12094c8ed0252) (w 0x32439748ff91fe 0x9941044a57817a 0x1a2c0c14a5f84c2 0x17bc0c5869e8d17)) (q (w 0xc9c19082088d3f 0x298e2ae83908643 0x18c42dc82451101 0x17ac2c083ff0d26) (w 0x7400c801e8c63 0x2a6c19c4a678026 0x116630384588673 0x5fe16e817f050d))) (q (q (w 0x1d7a53ec2810681 0x26a2545c15902ba 0x2a6e4fa89a98032 0xcd24bbc01912ed) (w 0xcd237ec63f0dfa 0x5540754aad9512 0x2ace2cd85389563 0x2c7a561c65f082d)) (q (w 0x197c5954ac78202 0x27fe17c89fe9597 0x2b6606582f50521 0x2b6e24084910039) (w 0x145a576c7131151 0x25ba57fc57d06b2 0x2ab2585c47f091e 0x174c28c4aad8626))))))) (q (q (q (q (q (q (w 0x2c7e1b08b0d8b8e 0xd2a590c36b0da9 0x8fc0e54b2393ca 0x10c621885769673) (w 0xfb25abc3ff0b71 0xc144b943ed8356 0x2db64b5864492e7 0x1c2434e8713004d)) (q (w 0x13dc0bd85090e22 0x5d43b7470984de 0x14625b9c67702eb 0x16262f385130b12) (w 0x1f6c5bac5e7173d 0x5ac0b887bf0a96 0x1aec4384b7f8a86 0x244e03c89128d77))) (q (q (w 0x2e06408854b0fdd 0x2dfa2b6c4090ad9 0x3fc2324b7f839a 0x2d6207fc5cd0b92) (w 0x167c4ad45c98b32 0x271217dc87505f6 0x234c4d2495b8a8e 0xc3c49e8337138b)) (q (w 0x237c2628b0a96b3 0x85c28a48df82aa 0x121c31b4a919522 0x153459e4b878c26) (w 0x2e2e3378a12967b 0x2e5e2c3849b0c5d 0xbf25cfc15909e9 0x9bc00742fd8586)))) (q (q (q (w 0x3a401e8518974b 0x264a5e3c07306c2 0x118408549c5938a 0xc3c45f82888217) (w 0xec5354bcf84de 0x1afe2fd86be8077 0x2bfa4f1c27913c5 0xae434c4a6b8aae)) (q (w 0x1bce32d86f28d33 0x1a5a3cfc5470f3d 0x197c33246978cba 0x28d632f8a348ccb) (w 0x2d32518c0751461 0x17bc5cc4aff8572 0x15b632f856c9733 0x2e5a2e4c5510b91))) (q (q (w 0x134c3694b978bce 0x1c8610787208da7 0x2bca52dc54914b5 0x545634af38bfe) (w 0xbee32c82fa958f 0x79a3c0c29d0f01 0x9e44f841e78982 0x240e514890293e3)) (q (w 0x1822363c56d0d8d 0x151c38446098352 0x9e0bd80268e13 0x26da1a1c34307a9) (w 0x2a9c1a143d585da 0x26de0a680ee8687 0x13160aa84c51535 0x9e389869b004d))))) (q (q (q (q (w 0xe4a34dc557116d 0xfcc00948b780d6 0x271419b4bd387fa 0x90422d8652938b) (w 0x155c31885b1093e 0x167c0b48b2b0af6 0x19643088a031102 0x18c605a879482d3)) (q (w 0x1c3c3fd85450ff9 0x20142a488789657 0x22042cf85ae97ab 0x19640b48a030812) (w 0x11920b4c57b0c22 0x151443c41038206 0x15144094a0390e2 0x23544304bd79022))) (q (q (w 0x2f8e05b8b8a91ab 0x17ac4408a690411 0x1f6c2a287de94d3 0x2f9e00e87aa97cb) (w 0x2fae24184951351 0x316062841f11f9 0xa3247ec03d0871 0xc0c35941d383a6)) (q (w 0x196443446b38512 0x123c4c54bed8cbe 0x9041044bef88fe 0x122c249878e97e3) (w 0xd3c1a5881e97e7 0xb4c17186a4903f 0xb5c17486a497eb 0xba6138828885af)))) (q (q (q (w 0xb74146820b0679 0x2fe652f866497ef 0xebc00c801d0691 0x25fa1b1c36706c6) (w 0xd9e19e83370612 0x242a212c4250039 0x12544b74bfb85f6 0x19fc05d4bfd8906)) (q (w 0xd5205dc1110cc6 0x29f2331c3b70db2 0xfa402f467f8572 0x1cba02fc37f0a82) (w 0xa321bfc0c101a2 0x1ca24e7c747139e 0x179c59e47298d4e 0x22fe45f838894fb))) (q (q (w 0x1b6e14682730db5 0x17a4241841d086d 0x160c10c85b4967b 0x2ffe16f87888b07) (w 0x30060fc81fd0659 0x1a7433b80231375 0x5ec384895b0e22 0x1c260d2826f0a8e)) (q (w 0xe4a388c4b916dd 0x12543434c0387ea 0xff42754c058906 0x30261d7834c980f) (w 0x78a33cc67914d1 0x2a4c0f1c69d034a 0x2fd44c74a6982f6 0x2a4e129833a931f)))))) (q (q (q (q (q (w 0x2cd24c7c98f0616 0x281c21d80e9083e 0x256c0e781129817 0x2a4e1898a928227) (w 0x16d2606c07301d9 0x98c1044c0f84a2 0xc3c159882284c7 0x1dc1c74c118606)) (q (w 0x2bbe57787c29827 0x5ec1c486db0e8d 0xb8c12b833c8db7 0x1e42ad839485c7) (w 0x3443914c1586ba 0xefc1dd8512982f 0x306615d8b2c8777 0x1c0a60dc0130699))) (q (q (w 0xedc36d470381a2 0x5ec3cf82df12b6 0xb7c36e4c1d8e16 0xfd41ff80128dbb) (w 0x30861288bda983f 0xcd2611c2cf108d 0x28c05d4c258626 0x5240a5875e8147)) (q (w 0x201418787f0984f 0x30ae17089969853 0x215c2288bb710c5 0x21fc43988c10836) (w 0x4260398108985b 0x241c38cc5490e31 0x30c62b28563185f 0xdac2b285630e31)))) (q (q (q (w 0x1bba619c5ff0896 0x1e4596874901a2 0xdac6188c330ffe 0x215c20d8ad30896) (w 0x30b441485ff08a2 0x30ce36e87969863 0x1c6c40a81590da2 0x1bbc2978bdf13f6)) (q (w 0x27940ce87b50606 0x2bcc45a82ad1076 0x17fc2b285630fc6 0x12fc50c836b1362) (w 0x30bc51385e30b9a 0x15942b18a1906d6 0x1cec30048b59052 0x30c445a886297bf))) (q (q (w 0x26ba45acc2d10fe 0x1112616c5610ace 0x1f2c3774c2f8836 0x1e0401f83909863) (w 0x15243ff8b2d00f2 0x14bc294836b0a86 0x3ba297c5650ac6 0x21ca3c0c9fb1862)) (q (w 0x245430085491182 0x11242548aa70eb6 0x1e5c51a887a9863 0x1b4444786dd135e) (w 0x1ed43ae8759062a 0x158425484c1154e 0x1c644394aa78ace 0x2a9c223836b06ea))))) (q (q (q (q (w 0x106c42b845110c6 0xadc48388151862 0x20a42ff85650ac6 0x1b4461987b48acb) (w 0x218c3ae815502b2 0x215c18184510c7e 0x108c20d82ad0f02 0x158c2b38c310bc6)) (q (w 0x280437747818bfe 0xb1e16182c714c2 0x241e2288bd110ad 0x241c43181e70661) (w 0x14bc43981c1058e 0x67431f875b0e2e 0x275414d82af0606 0x158c2b387e304f2))) (q (q (w 0x18fa0e0c63b0bfe 0x1e5c18a86dd11a6 0x159c0aa81590f6a 0x1bba163c33f0ac6) (w 0x106c06080d115a6 0x218c2288857165a 0x20543c087ff058e 0x70641485650382)) (q (w 0x1112163c599146d 0x2c0c1a4452f8b9a 0x7060e088b48acb 0xe741ff85a10d29) (w 0xdd4409469583f2 0x1f9423680ba8ddf 0x1ba608886690dd2 0x1e0625d847d09d9)))) (q (q (q (w 0x1c0e21c8703086d 0x219c42d87c710dd 0x1ed623f8b4e8f2f 0x17923e3c1470f15) (w 0x20ba3f2c16f02e2 0xaca414c7bb110a 0xdc4222488580ba 0x241e25e8a4e916b)) (q (w 0xd3245ac4bd1169 0x22d446689b11606 0x12f42ff83f306e2 0xd24494855e9403) (w 0x6400e801312fa 0x293e2ff844a946f 0x1114553c5df0a81 0x17dc20a4c318bf6))) (q (q (w 0x22962e388a4882b 0x14ba619c4b70f69 0x174452c452f8b8e 0x112c22f84d694b3) (w 0x99c04f4c35888e 0xf9c0484c37881a 0x12fc15f41338266 0x1dc3b442bf8bee)) (q (w 0x1edc02e882a9873 0x180c59384488f6f 0x2aa593c5d10bb6 0x111261dc4230502) (w 0x111261ec5d70bc6 0x232a222c34b069a 0x24543004c3f8952 0x1d3c4ac86209883)))))))) (q (q (q (q (q (q (q (w 0x29243d549599882 0x96c3994c418e4e 0x5245bf87451292 0x7ec167801f0602) (w 0x1272621c349040a 0x17dc5b885e50842 0x28b431387230c06 0x12763808467069e)) (q (w 0x114437c8a7f0df5 0x1d3c48a86010a96 0xb3c62182f9093a 0x1f0224ec3c109b2) (w 0x2234300854b0a92 0x1c045bf86008f83 0x1b3444b89150f82 0xc340a283370d92))) (q (q (w 0x1d123e0c6f10692 0xc043998b7f04b6 0x127409e811902a6 0xd2410281fb059e) (w 0x2f2c22886fa893b 0xb3c3e087ab093a 0xa5224ec7270de2 0xa1416782e711b6)) (q (w 0x2b8657086c88f83 0x7425bfc2df03a1 0x1c440f4c4385c2 0xae40dc81ed0d32) (w 0x5c429e467f8cfe 0x17ec1ba869982da 0x133c264896e903f 0xe340b38564988b)))) (q (q (q (w 0x15961ba85fb13a2 0x75a623c481075d 0x1a740bb895b041e 0x5de39c870b0e86) (w 0x28ca53ec57b14f9 0xae45194c49856e 0x311e2488c469467 0x246e302891b0c7d)) (q (w 0x1f0c46d85f10531 0x5bc16782e105ce 0x6c00886fb02d6 0x1bfc25a4c4b802e) (w 0x105625f8414896b 0xc0c18782b30e4d 0x5c008816f0036 0xef41d746ff82da))) (q (q (w 0x57461984f309de 0x154440f4c4d8cb6 0x1e82627c7df103f 0x1c9c1868c5191c6) (w 0xc0c37f82b30e46 0x6c008816d02de 0x119c31446ff802e 0xaec28346298872)) (q (w 0x18a2629c16b02de 0x1aa2282c3510a0a 0x29420c800b06da 0x1f8c3e6850108ae) (w 0x1eaa052c71309ee 0x7ac5b88251129e 0x294516855d0e46 0x1efc4ac80790ae6))))) (q (q (q (q (w 0x25c40f181810a0a 0x1f8c0b6816b04de 0x19dc3688c4b0df6 0x1c4c39c888f0e86) (w 0x442a286010e6e 0x2c72052c0170036 0xe2411780630056 0x1bc419a836b0f3e)) (q (w 0xacc51983030896 0x5bc05287270bfe 0x106c3f187cd02da 0x19dc3688c4b0df6) (w 0x1ce4447870b0e86 0x151430087370e26 0x29600b801b0022 0x1c9c0bd8a330f7d))) (q (q (w 0x4400d8837051a 0x2b405241e3802e 0x18043a1867703c6 0x1e82052c5451896) (w 0xdc43f68b7f1506 0x120c3eb83af14ea 0x2ebc20d85cb16ee 0x6c00b8bb3003e)) (q (w 0x20dc393436d8022 0x5c008801b0bfe 0x6c1b88afc8833 0x112c22bc0170022) (w 0xb7c1b680ad0832 0x2ebc5d985e9003e 0x313c2a280a50fd2 0x6c00886fb0836)))) (q (q (q (w 0x22443ed40a5802e 0x1bec0b8816b014a 0x29600b80110036 0x1f5c245848d0601) (w 0x314c14c82b7093a 0x141c2f88bcb1412 0x106c05287c3000e 0x5ac0b781fb0df6)) (q (w 0x5c008801b040a 0xdb62a48a98814b 0xf840548c4d1175 0xdb4391841511f2) (w 0x13040aa844706d6 0x152439382051882 0x6c00b801f189e 0x11443eb44158022))) (q (q (w 0x7ec18084150833 0x2f0a0fdc2cf040a 0x1ce4447862708ce 0x1bfa180c5490c02) (w 0x16ec14f852b06d6 0x17dc25f83010b7e 0x1c4c3a186c3034a 0xc062a486010e6e)) (q (w 0x94c12b827511d5 0x246c1eb845508ea 0x272c5168bdb12a2 0x56418087ed061e) (w 0x223c44b84510fae 0x1ce439b86d10d86 0xbe43f486010e86 0x1bc42a481a503f6)))))) (q (q (q (q (q (w 0xa6414b82cf0576 0x1f8c3e6816b02de 0x1c9c3e180a5189e 0xc0600d80170022) (w 0x1c8c2dd894118a1 0x223c3898a2d0c4e 0x180452487390e6e 0x6c008847705ce)) (q (w 0xc0c46e4415802e 0x134c1b581370a56 0x106223ac7a118a2 0x11d4091832d057e) (w 0x81410087370e26 0x29439384150fd2 0x5c008801b189e 0x18443f280a90c02))) (q (q (w 0x10543f482050bee 0x313c0528727003e 0x2a600b80110036 0xdb43008abb134d) (w 0xdb60d2830f057f 0xdb439183250151 0x6940fd8aef01c6 0x4439380a5189e)) (q (w 0x1f0c065801b002e 0x11445a687d68153 0x2943938a490f42 0xb3c00b80110036) (w 0x2a43df82bb15de 0x5c3e180cb003e 0x244a054c0110036 0x150c2a487bf0576)))) (q (q (q (w 0x28b447c872283f7 0x292439c87a1111e 0x1fa423b82e70c02 0x2a400f85cd0bd6) (w 0x1f0c0fd80a50196 0x5c0088727189e 0x2d9c3eb40a98036 0x12a4233846f027a)) (q (w 0xc3c4e58a2d066e 0x3c403b8732882b 0xc3419b813d0286 0x105439188f90f56) (w 0xb3c00b80110036 0x1d0c368816b0522 0x1cdc44b8739111e 0x313c0fd87e90c02))) (q (q (w 0x18c1b5844a882b 0x105415d86f1034a 0x1be430087370e26 0x171c2e685eb0bde) (w 0x6c39380a90602 0x7ec05280170022 0x1f0c6248c4f0f86 0x155c4c0852a8153)) (q (w 0xa342e087db039e 0x1034056828903c6 0x4f412d87331292 0x19dc3898337066a) (w 0x18043a187370da2 0x17fc159830305c2 0x1bc42a4816f02da 0x6c00b80111466))))) (q (q (q (q (w 0xb7c05a817483c7 0x146a0bac7e30f9a 0x5c40b583590b0e 0x10841d741718bce) (w 0x5c42f3837108ae 0x133c268833083f7 0x111c21083af0603 0x8040b881fb0896)) (q (w 0xc042234171840a 0x7ee102820106e2 0x190c491817f12d5 0x19dc44b89a51552) (w 0x18043eb87430e6e 0x8043f683310982 0x12a418187cd040a 0xc0450c84188603))) (q (q (w 0x5c437c8549088e 0x313c05281e30fd2 0x17fc0b7816d0566 0x5c0088a330de2) (w 0x17345bc44158036 0x1f5c513848f0cb6 0x115e3f4861108a2 0xf3408a807d1175)) (q (w 0x1e0c24d814d0c6e 0x16041a881a702ea 0x1c4c3cf806307fe 0x1cdc2c886770e16) (w 0x176c2e687430e72 0xc0422486010e32 0xdac22b87ed0662 0x81410083b1082a)))) (q (q (q (w 0x13dc51986f10a92 0x78c3f481710df2 0xacc0fd8c4f014a 0x440b7816d0bfe) (w 0xcc208ac0170036 0xebc1b984c90996 0x81410081fb022a 0x5bc0b685ff0566)) (q (w 0x132426783ae822b 0x5c62c784b482df 0x1f6a0bac3251471 0x2614534872312a6) (w 0x1cdc361870b0e26 0x6c00887430e72 0x126c30081a5002e 0xb8416f87e90f06))) (q (q (w 0x5c00881150e4e 0x78e62785490036 0x1e0c4e089bd0f41 0x1d0c05680b50d86) (w 0x6942a48601106e 0x313c37882bd03c6 0x4543938285014a 0x78e00d80170022)) (q (w 0x1064082c4910209 0x4400d825f01b2 0x80a0fdc285084e 0x97e13780b1016e) (w 0x134c0f181fb0149 0x454102832d065e 0x10620fdc2010152 0x80419681fb02aa))))))) (q (q (q (q (q (q (w 0x2a408a80a5040a 0x5ac5358be483f7 0x248c5b643018a3e 0x1f5c18784ab0686) (w 0x242c32c865f0fda 0x1a9c1d887e30f9a 0x1fa43c18a13065f 0xb8416f82d105ba)) (q (w 0x1c4c3f18837059e 0x1b0c58b8737112e 0x9bc18086010e86 0x6c00b80110e4e) (w 0x284c19787e88687 0xb3c17082d105ba 0x584151432f8fc6 0x1a3433481830356))) (q (q (w 0x5863f187cd0d46 0x97c0b0860d0249 0x2f6c19b81ab0416 0x1f341878ba3130a) (w 0x25c436881e3039a 0x2dc0078783065e 0x9bc58b83430162 0x1b0c39b8713112e)) (q (w 0xc0430087430cee 0x45439380a5189e 0x6c00b80110152 0x50c357825c824b) (w 0x6ac12f8669079b 0x5841828975066e 0x78c0e687cd0416 0x1e0c19789710da2)))) (q (q (q (w 0xd0c05880b7001e 0x1c4c44b826f162e 0x1d0c33b86c30e6e 0x29462783010c02) (w 0x4405481150e4e 0x7aa20ac01b002e 0x23c2ac826900ea 0x5fc269813b0fb6)) (q (w 0xc1418681610f42 0x4943918415066a 0x2dc3c1832f12e2 0x2c5c1a1800f0162) (w 0x1b0c33b8713112e 0x18043a187370da2 0x78c0e681fb0602 0x5b40b5839d0742))) (q (q (w 0x29462782050402 0x4408a872704de 0x23e054801b002e 0x17dc1f183e9089d) (w 0x5861b983ae824b 0x17dc0b78139024a 0xc3409e87230f42 0xcd419e8bdb0606)) (q (w 0x78e00b801b0022 0x5860b785f702c1 0x5841d381250275 0xc0c187872302de) (w 0x81400b80110036 0x49609281388277 0x15243df807903d5 0xe2c05688370a86))))) (q (q (q (q (w 0x1e8409d8337027a 0x944142816d02d6 0x454393808f03c6 0x4400d8c4f0152) (w 0x156c15e413b802e 0xe3c08d836901e2 0x24c1f189951626 0x102c03b809f013a)) (q (w 0x1ccc10080170022 0x4f40a281430fae 0xc3444383370f06 0x78c128813b0246) (w 0x1c9c14280a5084e 0x6c00b8011022a 0x1f5a08dc08f0152 0x152422887bf080e))) (q (q (w 0x2ea43008783015a 0x1b344828915001e 0x294627811b0d96 0x4408a872704de) (w 0x46054801b002e 0x26541d7865f1865 0x1e0c20c849302b2 0x4417082df0fd2)) (q (w 0x4605280a9011e 0x111c45d83e30269 0x14a458a8526802f 0x2964478832811f) (w 0x9bc35880270d6d 0x122423e83ae804f 0x45626984448153 0x1ed208dc5f1086d)))) (q (q (q (w 0x34421e41358cb6 0x177c2e984488277 0x13dc033833882c3 0x1cdc38987430da2) (w 0x13dc0338abc82d7 0x5be44789fc80cf 0x241444789b50711 0x52e0a589c883c7)) (q (w 0xcf20b7c90502dd 0x29ea0fdc25b0286 0xb1a100c3f9080a 0x88c1ee420586f6) (w 0x26aa163c1f9042e 0x10447e4301834a 0xce62658372865f 0xe521a1c2e11385))) (q (q (w 0x132c53d4389983e 0x10f41b8852e8743 0x19f41c843dd897a 0x224c391806b06ee) (w 0x217453f803d06ba 0x1c8c569882e87d3 0x5cc474889311c2 0x29fc01e80ad0836)) (q (w 0xfa43a1867710ba 0xf841f2844687d3 0x125c242801287c3 0x122423e8012880f) (w 0x13dc03f4415865e 0x28441a888c110f2 0x21c420d81730332 0x1fe42e83e90d76)))))) (q (q (q (q (q (w 0x19841598531029d 0x135c1de8131057a 0x112422d83df14f6 0x171c2e785e90896) (w 0x3a4076832f087a 0xf402080330836 0x6540fc82170446 0x136403f80411422)) (q (w 0x105203fc85d07d2 0xf620d803d07ba 0x31c53d8a0b0e45 0x46c21e848908fa) (w 0x106c01e81990be2 0x12dc4638002807b 0x31c39188cd097a 0x1040cc85f10836))) (q (q (w 0xfa403f8869007a 0x2274001411b90ba 0x46c21d8b8908fa 0xf402081990be2) (w 0x217420d807f10d2 0x11f45a9400387d2 0x180201ec41b096e 0x1c8a020c8c11406)) (q (w 0x11241bb85d70156 0x1fe22d845d088e 0x142c38587390081 0x230443c8a0309ee) (w 0xd44438841b02e6 0x14fa020c3e910ba 0x2f44501411b89ee 0x6562f88b06829f)))) (q (q (q (w 0x6540cd8661058d 0xb5c3ce41958e46 0x119c24286d902de 0x62419783551036) (w 0xedc11b81950042 0x142c284852b1152 0x1ce439b870b0e26 0x13dc59e88830c02)) (q (w 0xddc1ff887914f6 0x202c1b5837106ea 0x157403c8391072a 0x21c420d817310fe) (w 0xfa40018041029e 0x88401d400390ba 0xb9c0a3833c8083 0x78c1c28746829f))) (q (q (w 0x21c435d86010e72 0x5ec08d4195900a 0x66625b83728237 0x4ea0cdc3750abd) (w 0xa04391813b86be 0x2b4c4608735177a 0x1d2460b42218836 0x2b4c1108079165a)) (q (w 0xfd41d042218836 0x33445b890102be 0xcfc59683770fd6 0x1e43a4855d0e46) (w 0xd7c5b48bd8858f 0x7c413482c7001a 0x8842ae807903da 0x1e741768194858f))))) (q (q (q (q (w 0x206c2f481171106 0x10f4004804301e2 0x34450388a100e6 0xffc53d411786be) (w 0x10dc1c7845b07ea 0xd7408d8870832b 0x112c2e3819506a2 0x23a41bb826f088e)) (q (w 0x1d240768723015a 0x230443c8221105e 0x7620cac85d0836 0x206c438817b14ca) (w 0x1ac39182931126 0x2f540d2819500c2 0x201408b88c110f2 0x106c110882f058e))) (q (q (w 0x114426c885d0006 0x29ec22d8160822f 0x177c21b8a6b16c6 0xd74001855712ae) (w 0x586228885d0bda 0x45a0cac4850875 0x73414e8285057a 0x1e745d8888283b3)) (q (w 0x1b6c60e82e10443 0x256c03183b7034e 0x19dc38587130f3e 0x18043a187390e6e) (w 0x21e422586bb06d6 0x76441785ff17a2 0x217420d81cd02f6 0x69e0b0887108a2)))) (q (q (q (w 0x1424509802b0cc5 0x7664b888e10a16 0x88617082df0441 0xd7c53d89291805) (w 0x17a42e5843d0906 0xb1e20d87ed175e 0x29ec225807f16a1 0xe4c480835f07ea)) (q (w 0x1d1216bc41b0722 0x16c41288269140a 0xb5c1b585270b1a 0x198428286210ae2) (w 0x20dc05682c71106 0x1c4c58b81d90442 0x1b0c33b870b111e 0x18043a187390e6e))) (q (q (w 0x20bc2a284f704de 0x2f4415c807910f2 0x106c08b84d910fe 0x584438845110ba) (w 0x69e0d388050aba 0x1eec16781451051 0x175c26886d10532 0x18045c184470e86)) (q (w 0x1fc2a38a7b1252 0x10d45e882b710f2 0x20145088bcb06ae 0x206c57a85f10576) (w 0x584438841b034e 0xc42e81170fda 0xf5c31f400388a2 0x12c44b86e91396))))))))) (q (q (q (q (q (q (q (q (w 0x11e43648029015e 0xcdc1a1899315e2 0x1814137893d135a 0x2e3a03fc2e7061e) (w 0x197455141178286 0x24a41b8801282c3 0xf6c1de896e834f 0x236c21d41d988b6)) (q (w 0x886213846708e6 0x482163c5e31185 0xc544aa41218192 0xcbe0ae841685af) (w 0x271c26581a70895 0x171219fc41b175e 0x25ba1c2c6c30e2e 0x30cc4fc8b0b13e6))) (q (q (w 0xfdc201896e8743 0x1d741c2875a876f 0xffc59743858c7e 0x292c0a3874487bb) (w 0xa0c05543df8f0e 0x8162fd82048507 0xe321f4c57d10c9 0x1056546837503b2)) (q (w 0x105e1c681d9088d 0x224c20cc0d10755 0x2d8c3e183ff12de 0x29fc5d3841706ee) (w 0x15243f78c1506ba 0xd745d384151026 0x23045eb44158a86 0x225220ac41b082a)))) (q (q (q (w 0x2f7c4c14417988a 0x113e20d813a888b 0x203422bc451101d 0x30ba23acbfd1616) (w 0xfd44b7449d8bf6 0x292c52444ab877a 0x10f40608418896b 0xddc1c189c70b8e)) (q (w 0x12ac20d81d90f86 0x764228880d088e 0x13942738b448833 0x7660ec8419101e) (w 0x18fa20cc51d0c71 0x2f7c51644ab861e 0x139e0d28b4089cb 0xb3c31985a70c6d))) (q (q (w 0xc7c46588471032 0x132c40787a50282 0xd5c20a896f096e 0x10dc40d880711b6) (w 0x171c2fb85ff0876 0x112c52c84a907b6 0x106c21381d9088e 0x140603c884f0283)) (q (w 0x2032282c55d16a9 0x2dac22b450788a2 0xdd45c08415101a 0x15b422b450997ae) (w 0x142420a880d0a63 0x132c268896e8abf 0x152427c88128b0f 0x169e2a187ef1522))))) (q (q (q (q (w 0x16c640788431865 0x123c3e181a716d5 0x185440785b11596 0x179c2bd85a714be) (w 0x11442af87c30a12 0x2c2a284c415101a 0x30522afcacb113a 0x203c2838ba703b2)) (q (w 0x1f0c52f86150abe 0x115e2af84568b4f 0x157e5d38b6317f9 0x169c54885d908ad) (w 0x20342ab857b0bce 0x163404744578abe 0x203422b85308b4f 0x5544e644578abe))) (q (q (w 0x157e4cf83908a63 0x111a306c0731669 0x30439846218b0e 0x18e650385cb0c53) (w 0x2a3a08ec39d0239 0x2c2c275465b8bee 0x198640788430812 0x18e622886391019)) (q (w 0x114431c8bfd1019 0x1984331c37706e2 0x203a354c3710d47 0x1aa426086af8cc6) (w 0x160461186348d53 0x2c2c27a81a7027a 0x203c42185b10812 0xdc428487c30cc6)))) (q (q (q (w 0x1aba331c6a90f4a 0x1a8c331881b097e 0x211c3d2466386e2 0x198431a84c1059e) (w 0x14241ce8581091e 0x203c42183a1027a 0x1b842d385b48c6b 0x211c56b8bf504a2)) (q (w 0x169e30087370e26 0x1a8e407884311bd 0xfac1a8809513b1 0x15c42d18769154a) (w 0x1e9418a85a7022e 0x1b443858a930d46 0x13dc30087430e72 0x15742a887ef1026))) (q (q (w 0x122c2498b050f0e 0x25bc1e784bd120e 0x204428488150c6a 0x10242d8866308ae) (w 0x203c42183a1027a 0x1bcc25f8660812b 0x203c04a881b0bee 0x11d42978936812b)) (q (w 0x2a5412786630f86 0x206c32c86110cb6 0x169e5d785068b47 0x25440d85a3188a) (w 0x169e2d380948b47 0x111a2d8c4510129 0x14043f746358996 0x201c409866189ce)))))) (q (q (q (q (q (w 0xc5431c8ad31182 0x203431a8ab90f4a 0x25bc21084750b62 0x168c33185090b4e) (w 0x198c2234475812a 0x11d42ff8b828b47 0x15742808b048b4f 0x142440984e70fde)) (q (w 0x12a41fa839d0cc6 0x115c2d38807063e 0x13443d284cf1036 0x12b222bc4750b46) (w 0x115c2fd85510aca 0x115e23a83f50f86 0x11d62ce84cf0cb5 0x25422b841b0a0d))) (q (q (w 0x8162a68204812b 0x12fc09a83b709d5 0x13ba09ac6591616 0x2e222bc4f303b2) (w 0xa0415740b98702 0x11840d344ad8bfe 0x1f0c22589c70156 0x173c2e3843906ae)) (q (w 0x232a275c41b0876 0xc7c3304501882a 0x150c40d85870f4a 0x22dc2fb84a906ae) (w 0x204c2258447071e 0x201c03588c10282 0x50620d8ad306ee 0x25440c8415187d)))) (q (q (q (w 0x25428088188a0f 0x11f40d3838e8a03 0x1f0c503835f03b2 0x111c01e81a683b3) (w 0x1f0c0ec87310182 0xf45b288c6807b 0x106c28084af101e 0x1fba01ec31f0a0e)) (q (w 0x204c01e807906da 0xc7c20a8507151a 0x76625a8786807b 0x13921b6c0d11475) (w 0xc5446545019496 0x18842e38b888a0f 0x1c4c295836b0896 0x1804408873709ee))) (q (q (w 0x204c44980c1034a 0x1cc46087ef0e62 0x106c3d2814100f2 0x2baa284c807082a) (w 0x2044225873709ee 0x224c0d285f70c02 0x1fbc39888131036 0x1e403988c1007a)) (q (w 0x105420d85090282 0x96c1ef403d900e 0x278422d81a7092e 0x304275803d03ba) (w 0x1cc39888190fde 0x50461c809500f2 0x7da01ec4150f86 0x189c3118215150a))))) (q (q (q (q (w 0x1c94350860708d2 0x85640a88090b2a 0xf4426f84670471 0xec4074813d042a) (w 0x1d043828739111e 0x3040a08730842b 0x206410a814181a2 0x22a40318237012a)) (q (w 0x18ec20b8415007a 0x22542548a27101e 0x106c2fb844b06d6 0x112c37787370e26) (w 0x10f210ac41b0bee 0x20442f683630282 0x13242fb8b83042a 0x1054300841b112a))) (q (q (w 0x85604a88188283 0xc7c39b88970562 0xf4640381411036 0x12a404a89cb1031) (w 0x180439b8897100e 0xf7e20a81411036 0xcd40a38251102d 0x18f4173880f107e)) (q (w 0x11a630087430da2 0x13ae3c388db11f5 0x128a02dc05b08d2 0x10ec5dc80f702aa) (w 0x30405580e91712 0x2e32234c5d70b8e 0x3a4233813d029a 0x11a439880d11692)))) (q (q (q (w 0x109c30f860500b6 0xf410a830f0b8e 0x10540a0881b100e 0x106c1ef8449088e) (w 0x11a6066891e80b7 0xb3c421848b0c65 0x1e1c0ec8a491032 0xf44257880f08d2)) (q (w 0x171c2e8805b0f4a 0x201c30083df0892 0x206c20a803d0836 0x1054283405b8282) (w 0x13921e8c81b0952 0x1e9427582e708e6 0x105401e842707a2 0x16c0ee80951032))) (q (q (w 0x77a1e8c1411036 0x11a43d287871496 0x20641e8880f1186 0x106c02d85ff012a) (w 0x50440d8415007a 0x16e18a87a4807b 0x29e21b80a708c9 0x50625b84bd12dd)) (q (w 0x194449b824f12cd 0x56c27643d18c22 0x1056187823a87bf 0x26404e81570101) (w 0x27441ba855e8103 0xb0c10c8bf0813b 0x20b427e87d08433 0xa1418a830d0596))))))) (q (q (q (q (q (q (w 0xc1c33642cb81a6 0xde42d644698622 0x93c15944eb8bfa 0xace2fe81bf13d2) (w 0x14541e185c90039 0x19cc512828f0a32 0x1794166861b0592 0x9e427c85fd0846)) (q (w 0xb9c3c742c98bde 0x89405f8298859b 0x6fc104818f0a2a 0x6c2f7827909f2) (w 0x15fc28a45078592 0xacc1578209051e 0xb2400d85ef04f2 0xa3e2fe84f90a0e))) (q (q (w 0x63c28a82250531 0x2acc10442258bde 0xb24283828f044a 0x9e427c85fd0036) (w 0xfc27583488037 0x13e40c782250a32 0x89600d85ef04f2 0xa3e28985a50719)) (q (w 0xd241b285990025 0x894104866b051e 0x14f429b8699037e 0x6c2f782790bfa) (w 0x6e1ba84f909d6 0x6a0dfc4211311 0xbdc14c401b8a9e 0x18da112c5ef031e)))) (q (q (q (w 0x20ec481428f892a 0x1eba159c2791342 0x1162164c7730286 0x19ea17bc41308d6) (w 0x1a840fb8345068e 0xee410785930e4a 0x2a041eb84550462 0x18fc19a8a2d135e)) (q (w 0x225c36587530c82 0x187c35889050cee 0x25821a2c2e10c0a 0x18fc11883d708aa) (w 0x1d0c36883350c82 0x187c5408737112e 0x28b430289af0772 0x8c639c888f05c2))) (q (q (w 0xd1e23e84891351 0x7bc1b2c27f10f9 0xae403c83410552 0x53a1a0c5550cfe) (w 0x15441c8414f84b6 0x2e42209c34b0692 0x6e41a0445986ae 0x16fc19289508683)) (q (w 0x1bf41dc895e864b 0x115430284e50c4a 0x1d0c36886050c4e 0x1cdc44b8739111e) (w 0x246c46583d70c02 0x2dbc120861889d7 0x6644a6450782c2 0xcd410786248a13))))) (q (q (q (q (w 0x22bc516420f85ca 0x14ae18782e7066a 0x14de137831f12d1 0x2fba099c24d0265) (w 0x122c602424d8916 0x153626081dc8a7b 0xa3a1eec55707b9 0x1354092428f8bd2)) (q (w 0x10662678418824b 0x5a226ac5630e51 0xebc51b41698aae 0x5b60b685648aab) (w 0x46a0bbc54702ed 0x28a4159411b8a8e 0x151e2f687028567 0x139a12fc11104bd))) (q (q (w 0x90c04944e78a92 0x1ec2049c09f012e 0x21ba121c7b30a8a 0x5822afc8770a8a) (w 0xd641f441618812 0x136409484ec87d3 0x197430b87108acb 0x164e0ac87848b0f)) (q (w 0x168e2fc83231485 0x200a191c0110645 0x14e22d2c86f0a96 0x17d42ec8619047e) (w 0xfae1fb83ea8a73 0x81449d83590aa9 0x24ca0cdc51f0336 0x293c39345558cba)))) (q (q (q (w 0x183a2d3c34b069a 0x22f22d6c40307ee 0x16c62fd84f90a9e 0x15c444b8a510b65) (w 0x20fc4cb86c90a86 0x2e3a310c605066e 0x124c5614623828e 0x241c4be463382b6)) (q (w 0x18e60ac86ec8c6b 0x196e18a8ae1168d 0x1ecc31c82cf0286 0x21e460384a90982) (w 0x1ddc24986030c22 0x2fe459546618c66 0x50c18a883f0a86 0x21e431c82cf05e6))) (q (q (w 0x1f7c26084bf0f66 0x19845cb86330eee 0x30cc31a84931742 0xd2a179c65f0926) (w 0x3f60d3837701fa 0x111c38685350f51 0x134c56885db0bc6 0x18d613789928c67)) (q (w 0x202a31cc2df027e 0x4140d3466190da 0x180448b823a8cc7 0x1b0c368802e8cd7) (w 0x33c05f8700805f 0x19fe1a980268cf7 0x19422b5c0730ad5 0x20fa266c617099a)))))) (q (q (q (q (q (w 0xdd45894617859e 0xd641ff838c8d33 0x1aa6228885a8d47 0x21dc0cd886717a2) (w 0x169640185a50a92 0x2522357c45110cd 0x188c3bd86b782ba 0x1694401830d1232)) (q (w 0x34c5c246bb8dd6 0xc3c48c86228d9b 0x155424688830f36 0x5543f484091816) (w 0x200c37586cd0ef6 0x17c406982bb0b4a 0x107423e88ac8d9b 0x122406982388db7))) (q (q (w 0xaec06986ba8dd3 0x9aa35dc6cd0f72 0x14342c546cd8482 0x10f436685b50b6e) (w 0x1f84329851d1802 0xfdc32e84c30b3a 0x123435d879a87ef 0xfda286c8671796)) (q (w 0x25ec2f880d3053a 0xfde09186db0dd2 0xfdc41685f90565 0x143443380d30be2) (w 0x219c0698ab087ef 0xfdc3dc458b8a1a 0x143451143f78b16 0x16de48c81168a1b)))) (q (q (q (w 0x14340ae877b062a 0x200c2d283f71106 0x30642c587b910ce 0x3dc56043f781a6) (w 0x17c420f86730202 0x136406980e90ad6 0x25243bd450d87ee 0x14343dc830d0cd6)) (q (w 0x200c51186eb0b4a 0x14361fb80d3164a 0x36c06e817d0cdd 0x1e6c1528a2b131e) (w 0x55c36886c30e16 0x18043bd87430e72 0xb2c41681a50cd6 0x21bc3e888771006))) (q (q (w 0x29fc5e88c1906a2 0x34c424887b1422 0x15aa0bec13d07ee 0x34c0768b2d0526) (w 0x2bd42d2817c8527 0x1ee428682930576 0xdb401981d482fb 0x2a620eac5f101a6)) (q (w 0xa4c15d88030b4a 0x17ec416836b10ee 0x116c19c81dd088e 0x106c5b88ac11106) (w 0x14340be814d1796 0xfdc26c85f101a6 0x33c05f8b2282fb 0x5f4354429384f2))))) (q (q (q (q (w 0x1aba1b6c8670597 0x1c041bb807911ea 0x5f442d80cf017e 0x9e449c43f79832) (w 0x162e54b88768a1b 0x21dc46085fb154d 0x190c0ce81a50b1a 0xddc22384a9134e)) (q (w 0xc3c3008737112e 0x16944018b9b0dd6 0x2a9a339c88307ee 0x1aee46085fb06ea) (w 0x6740d2858d10ee 0x1cdc44b89a70c86 0xdac1ba858a8d9b 0x180436684a9088e))) (q (q (w 0xc3c1fb88030b4a 0x1bac075458b9106 0x162e339867b0b16 0x3a2339c423144d) (w 0x19cc2b588d10cf6 0x22ca2b5c58b06da 0x87c048867b01c2 0x194429a83e1049e)) (q (w 0x28642ed85e30a3a 0x57425f8159144e 0xdb42fb83f70ad6 0x1dec0ae86ae8123) (w 0x4f4441874d04b6 0x1a744b140e18f72 0x14b4161871b0532 0x16342cf832d034a)))) (q (q (q (w 0x2dbc28e865110ee 0x178c1b5825b0cba 0x289c50c877b0bb6 0x3842fb815d097e) (w 0xfdc401856b0b4a 0x16da10fc17d10b6 0x38c048424f861a 0x173414e865d043e)) (q (w 0x219c0aa80e1144e 0x200c2b585a50596 0x2460be885b07ee 0x20b437582930565) (w 0x289c50c85cd0122 0x219c0aa80e10bee 0x5f442d87e90596 0xfdc2d2856b1006))) (q (q (w 0x151427b8b5a8123 0x38e01e880c81c3 0x7920bec4090aa9 0x223c38585751666) (w 0x38e22880e2843f 0xb2e0aa84c708ad 0x141a196c4bf101d 0x161c32983b7043a)) (q (w 0xdb632e87c30b2e 0xddc339834d082d 0x1fbc2828b6b06b2 0x10245eb854916be) (w 0x1f0c2a1836d1026 0xf86181883e86db 0x201c56885db0ca2 0x25440c8a4b096a)))))))) (q (q (q (q (q (q (q (w 0x4f42fb82cb0f4a 0x12fc22b81590f0e 0x19745a742cb8cba 0x105e071880e87ef) (w 0x14aa131c26704c5 0x11dc4d6426788ee 0xddc03b8adc896b 0x14163688414898f)) (q (w 0xddc0d38b930e61 0x111c1b984230c1a 0x1d72283c7c30892 0x14d64bc88eb159a) (w 0xac22aac30f16f9 0x16e25484c100b6 0x13922b5c19b101d 0x16c57b457588ce))) (q (q (w 0x2e043008737112e 0x203c04a88190ad6 0x1cc22b5c1cd1036 0x38c2b5458b817a) (w 0x1fbc3e1834081c7 0x210455740e381c6 0xb2a071c0e30683 0x131c52542cb86da)) (q (w 0x574276846709ca 0x1d0c36881170ed2 0x1f0c3f785490c02 0x24744d1456b862a) (w 0x1f0c2b582b9149a 0xb2c40d80e31026 0x6641db89b1088e 0xb2e10a85ff0892)))) (q (q (q (w 0x64a2b5c60b12d5 0xd645af86951346 0x232a2d2c55714d6 0x25440c85a517ae) (w 0x12fc0a0881b062a 0x105c07182cb0952 0x18cc2ae85068283 0x5043d2881b09a6)) (q (w 0x1f0c33142cb8bfe 0x14040aa89210332 0x197c276881908ce 0x6640aa8457076e) (w 0x17fc0a087a5082e 0x130420b42cb8596 0xb2e0a087a50596 0x15243f78aff082d))) (q (q (w 0x1e9407188130596 0x173c31b40e38282 0xb2e185866c8283 0x115a113c2271429) (w 0xede20b865d097e 0x76440c84750269 0xcb40ac87a506da 0x38c40383b702aa)) (q (w 0x12d209ac41709b2 0xf440682151496 0x4d440d80e3100e 0x105c0ac8787027a) (w 0xac42548b66807b 0xcdc23386c9112e 0x201c1878417135a 0x292c09a881b01c6))))) (q (q (q (q (w 0x1ec31480e883b3 0x21420b878112de 0x24d42d9407b8116 0x3a401b8ae9044e) (w 0x11dc27289210a86 0x2243a8807b101a 0x103c518807504d2 0x4fc0a387a50ed2)) (q (w 0x206c20b8a4b03b2 0xe8201bc787026a 0x162a03dc4170cbe 0x1e41bb80e90242) (w 0x206401b841716d6 0x2a5a01bc03d00f6 0xdac1ba88130a92 0x1cdc44b805b088e))) (q (q (w 0x206420b80e3100e 0x66c409403d812a 0xf430085491702 0x1fbc09a881b082e) (w 0x2b9454b4037806e 0x197c492403d8a92 0x2d41768ba880b7 0x2161e9852680f7)) (q (w 0x9bc16f83330511 0xed44cc4089816a 0x6941928384812b 0x22d400c40e3861e) (w 0x197c49641358332 0x175415b82b283b3 0x37405d42158b9a 0x2ee578802901b6)))) (q (q (q (w 0x3a407580750579 0xc962288852844f 0xbe33b802f12e1 0x9bc4dd867f0235) (w 0x72e12381ca8237 0x16440d486090479 0x8f2196c31d046a 0x8d42c881a914f2)) (q (w 0x8cc1f641a9863a 0x8ce137843f0546 0x17dc11ac4c906e5 0xbb423b8942847b) (w 0x8e203dc07b063b 0x2d2c4e942398912 0x12fc2d143338be2 0x15441ba8b0286db))) (q (q (w 0xe8651788a8870b 0xaa21dac5571685 0xd241c643b780aa 0x6640d38019003a) (w 0x621e9c5ff1402 0xfb62ff8199113a 0xbac0f282130519 0xbae01883a48427)) (q (w 0xd9a19fc5ff067d 0x13b21b3ca931426 0x273a20bc4c10a12 0x78a22bc17b120a) (w 0x4a280c45708ce 0x28b2283c4910902 0x10243304509927e 0x121c24d898a8b17)))))) (q (q (q (q (q (w 0xacc50d80d48937 0x9bc4c640d584f2 0x9f406382988b6f 0x17560018868818f) (w 0x3a45bd80650699 0x97e025825e8c17 0x19dc5d189850516 0x18a6137830f0d86)) (q (w 0x1d4c361825f1745 0xc3c3ea81d1145a 0x97c14f463385c2 0x2f8a12fc26f0542) (w 0x2e8c143828b01ba 0x1436186770c52 0x15da145c26f053a 0x1c7c0f98253117e))) (q (q (w 0xee41eb86c512c2 0x18944e5863f08aa 0x1d4c3ae8a2d1502 0xa740028605005e) (w 0xda0f9c2e104de 0x10740ca43338666 0x187c18781f2832b 0x105620a877083e7)) (q (w 0x11562838adb0695 0x306a283cbd31605 0xfce1fe83f312ca 0x200a2bbc0131811) (w 0x10141ef46259442 0x198636084aa87bf 0x6ba2bbc0190aed 0x19845d1466d85a2)))) (q (q (q (w 0x43c14446618c0a 0xb9c137807f145a 0x19ee1228934821f 0x19fe137830f1325) (w 0xe42165c3050595 0x212c357c37700d6 0x11443fb835d14fe 0x26a2360c5431656)) (q (w 0x13d427783fd096e 0x29c21d43fd93f2 0x29e30984830bd2 0x12dc277c4510ff1) (w 0x108426581028c27 0xd8e1b184368207 0x6061a981810a7d 0x19342da860312d9))) (q (q (w 0x193606689468a7f 0x281a362c4510fee 0x294c01b4407880e 0x1b6e1b88bcc8d9b) (w 0x151a374c93b0a0d 0x15440b0454786ba 0x1bae456803682c3 0x1802377cb2b0c01)) (q (w 0x2d8c1a387f90d82 0x26b21a3c6ef174e 0x11543c28625028e 0x1b0630f87bf08ce) (w 0x187c3c286250969 0x83c0418534896b 0x1a244478255025e 0x1d641d882f70da2))))) (q (q (q (q (w 0x272c4d480f30eba 0x12a430987a314c2 0x2f427689cd0716 0x1ffc3f984b502b2) (w 0x181444e830f053a 0x50c4e687a28107 0x22743608083027a 0x3bc05f82bc8107)) (q (w 0x3ce0ae80771292 0x200c2b6867b00b5 0x1d9c204863b0106 0x2d7c49786f101e6) (w 0x285c4d44083853a 0x1fe444e80830d46 0x1fdc300854308a2 0x2e6a041c6ef068e))) (q (q (w 0x27e454d40f3827a 0x76620181d8825f 0x9562cf8bdd0c9d 0x1844327858305f9) (w 0x111c02e8b0885ef 0xda17ecad115e6 0x13444d440cb8196 0x9f613e8036868f)) (q (w 0x12d653382e712f5 0x4c00e834b088d 0x61401b45358032 0xa5e14b8036830b) (w 0xda14dc29b006d 0x34c01b4295852a 0xa6614c803681a7 0x362148c291006d)))) (q (q (q (w 0x2fc01b40d9850a 0x33e0678036817f 0x17ca2c1c5eb006d 0x17c401b459f850a) (w 0x17be2f780368bd7 0xda15dc2bb006d 0xad401b41898312 0xade15b8036856b)) (q (w 0xda13cc279006d 0xbbc01b427b84f6 0xbc6178803685df 0xda0c5c18b006d) (w 0x64401b418f831e 0xaf614282bc8323 0xda0c9c2850325 0x266c01b42f985f2))) (q (q (w 0xbd617a80368be3 0xda2f9c9d7006d 0x284401b46139412 0x19ee4d080368c9f) (w 0xda351c881006d 0xaac01b46c19206 0x1bf648880368557 0xda37fca0d006d)) (q (w 0x30c01b4703941e 0x1c3655580368187 0xda26ec4dd006d 0x2eb401b46d38da6) (w 0x1c5e53080368e23 0xda38cc8e7006d 0xe6401b4007800e 0x1c6e57a80368733))))))) (q (q (q (q (w 0xda38fcbcb006d 0x1f1401b43a98752 0x35e06b80368e4f 0xda36bc2850dad) (w 0x278c01b472993aa 0x15be2b780368e63 0xda2bcc579006d 0x1a7c01b475193e2)) (q (w 0x1d9e56c80368d3f 0x16223b4c9ff006d 0x2e6401b4589850a 0x5a60b480368f03) (w 0xda33cc679006d 0xa141c547838f82 0xace15980368717 0xda112c225006d))) (q (q (w 0xa142d2401b8036 0x143628680368b4b 0xda048c091006d 0x75401b42938526) (w 0x35606a803683ab 0x89a10ac215006d 0x31c01b4227850a 0xde5398036818f)) (q (w 0xbda2a3c2850a8d 0x15244654285850a 0xc5c18d86a485ef 0x2c337868301be) (w 0x640098be68017 0x9ec1778298862f 0x41e22e810685df 0xd8a18dc4bf1689)))) (q (q (w 0x29d21b1c41b0bda 0xadc14d445d8836 0xfde25f83f68d07 0x169a3c3c011073d) (w 0xddc59f479f8022 0x304008834a8f43 0x3043c347a5940e 0x231c2e387a1140e)) (w 0x6211cc41b0472 0x1e1e1bb889d142e 0x106c09a87a5167d 0x7a18472))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,17046683745),(2,1491011),(3,81922609545268),(4,125908377288852),(5,2150098845114873734084242069045252),(7,1387155418031472669),(8,163),(9,119860593524869),(11,8191075032088930549894),(12,119860593524871),(13,127008962437172),(14,119860593524883),(15,702641815212294172),(17,10920940888539839766533),(19,93393320049403090404974596),(23,15975159623998408925225),(27,9003002017000365203508),(29,108313439338637),(30,13909844900520179195945),(32,108312969576589),(36,11363649242107861958661),(38,13208337187768711176199),(40,130868802688602808906743815),(44,9445872513900546457788),(45,9335124485567065891024),(47,74357461319989074437668999),(49,1612345298226036774),(51,108210667240147478122979360),(55,1148557008301383839),(61,4612235504314862706717),(63,38388006936194704312893469),(64,515044718053547153251739172996),(65,13872987463711378038824),(66,108202919607636519910367311),(67,4422080338314117699579800034803847),(68,25691961310803129731907613),(71,108210888628098510292271182),(72,16912449588),(73,515045321926098099812703469702),(74,1711436586065436741),(78,1044962118217040006),(81,3099179117818564100100),(82,1878069771338743861),(83,626464763342024317485643481222),(84,1013431426489106595),(92,15503868039),(93,13958151613706472358162651153004986389),(95,10000425012),(97,87421711704116),(98,139102516387987),(99,9002970478055991173172),(101,10537312308),(103,10000310324),(105,14295408692),(106,609140252326758717571820060700),(107,7859209280796557885492),(108,7822122130718134927413),(112,59380540940356),(113,4685968447862754172969),(121,12349136929),(122,1753254225954763819422961832527388271059811970501207703556),(124,139102919057565),(126,519996479059265932686594834564),(127,9039904516195933970589),(129,1126020867820052639),(130,1013431975707672733),(131,995397782834741403),(132,14295695493),(133,1004404982089474194),(135,940927521831035338323241902109),(136,67),(137,886472666585048120431806390313),(138,77078097528187435594334340),(139,1441185968370737169),(141,31133566480215799031472148),(142,1144037465621373086),(144,10738704517),(146,1148531717184946335),(148,88517128732700),(151,77380587521267338415702056),(153,122608365469839),(154,1108009217485799559),(157,134154714497157),(160,9335178530961013309619),(165,1441205211099373585),(167,1441220602986995729),(176,140203236532400),(177,125908847075538),(178,1153060608197230779),(179,135254024446087),(180,9408979014205905846324),(181,113945095885372422286073888),(182,1044962121237528743),(183,15385147558008749203492),(184,21103746043025966528323443806664409118),(186,3837386672181757780009),(187,13909308957866978517030),(190,17114603679),(191,1387164214124494893),(192,257522057164249040121491521541),(193,10773348923201055662084),(194,95119098552372),(196,92919806599220),(197,125905424130100),(199,125905692565556),(200,125905155432500),(201,774711505958502453),(202,1098998719897116820),(203,1026915284316102788),(204,16510623963),(205,15504023777),(208,3991977687542609296293890848450006720660520964),(211,119860459266210),(212,1052364497245899770231578312751),(214,262460819745340580137078677510),(215,262474118076930293647676858374),(223,9335160520960953245874),(224,876598),(225,819750800968704134),(226,1035927981531660455),(227,1035923583082487942),(228,1035927981128999046),(229,1035932929870848134),(232,572010483016966175),(233,93089501958333012635713545),(234,959367884894674996),(236,139103322226893),(238,14899912887),(239,572014331307483165),(240,468430992873930790),(241,126035128835757662777286697),(242,1711437685778645052),(243,1040455221330067615),(249,4686036000754431860777),(250,140202833756358),(251,1769972931565568044),(253,1441184868859109393),(255,17614238560735380151424580822902341649),(256,9371959419221404950654),(257,6287710403957583072691270092636164),(258,15504023759),(259,7748456757111532191891),(260,102266259734690),(263,14020966716627682312237),(265,114859316629765052390809620),(266,116010758864948),(268,105016045478050),(269,66800826099900788803485832),(270,1153052362061512877),(271,126035202730826948493983789),(272,73752334255292427660927028),(274,9335083923479846879284),(275,819743103044952117),(279,114861087508177387602190381),(280,113945944534679554886189109),(281,421967749342159459622661977496996930535428),(282,17114775771),(284,123709823819981),(285,1441205211233591313),(286,2089179),(289,1035953269224841246),(294,1139534415615606868),(295,468404600568012817),(298,77380661420849021664755887),(303,93694887245879708687253525),(305,102266460979345),(307,4686035991408582983709),(316,12282388532),(317,12550823988),(318,12013690932),(321,945858736420978835),(322,5192928284428498133151328490455093),(325,8782597827190822194166307588702226),(327,9335178530960543686844),(328,846777896022474804),(329,74356280539203978268942388),(330,9002857885867223187508),(331,9002839868169239298100),(332,9002857882567748780084),(333,1107989974287310900),(340,104465954168998),(341,633902378470018916152197267508),(344,1720444885033271358),(345,9076897063741529686068),(346,101717107875892),(347,12416639028),(349,12416524340),(350,101717040758837),(351,38387232159436658054602790),(352,130870721258093759498174490),(355,135255031177375),(356,1008893187614048289),(357,1751958533391704108),(358,954848891298807869),(363,4686035995257209094175),(365,1711436584052023325),(369,1441176622521909277),(372,1387141674538803220),(373,7637681711578803675270),(375,9002853371271070253108),(376,139100906020916),(377,1139537164662710374),(378,851275997957562420),(379,4686036001306804994089),(380,139100905775156),(381,9408978992213727133853),(382,1035949972435427496),(383,1711436586065633325),(384,11437445226701668032534),(395,981897982155931678),(397,140754602959008),(398,11400650854581838192669),(400,860288145685758111),(401,140200551833772),(402,125358553464929),(406,8620910540316525224013882622099503),(407,140752589652113),(409,7859159753295217606708),(412,16510574751),(415,1139527815995343007),(416,2089191),(417,4611965270744698748960),(418,11400659863431501299765),(419,8228229753754688413736),(420,887298196832829572),(421,896305396087570564),(422,950348591616016516),(423,124804368744580),(426,1459212463857246212),(433,1031445275578376398),(434,860288146155643045),(435,122113314269300151107788832),(436,1026937276964839556),(438,9445881507351610359970),(439,179225630400518),(441,16510599387),(446,14899863687),(447,1008923424519667808),(450,15503851653),(452,1044954973471834245),(453,100066296758325),(459,1013430876330582176),(460,9003038029852318007348),(461,15053020595190753755202),(463,923326993851793540),(464,11400583290693031338054),(465,1002839634482497711011386245124),(466,932334193106534532),(468,1139536614906896436),(469,986377388634980484),(470,11363649242107258052628),(471,119860593524899),(473,37480722203630075017445425),(474,1153051262348697776),(475,855785096552194183),(477,9003056068993060839629),(484,756685010942066728),(486,119685464129957286631448607),(488,633902378470275654318923940002),(489,70125999509342546392531076),(490,1878069769794920477),(494,140752857964720),(495,8302034753246612136081),(496,105010340266016),(500,134155922612429),(501,8781663611061588770958),(502,123708749832327),(503,122115601665574090742415404),(505,8302016733900568805522),(507,17114603740),(510,9445746396613003444264),(515,117111814070405),(520,1153060607593250989),(521,8523125425466923597956),(522,792345703524317254994677391401),(523,74357239932012753165885573),(524,1153061708312993990),(530,75566055071188231870718099),(532,139103322210464),(536,32947139744644019507281964),(537,1107986125593821247),(540,120960574849172),(543,1396149973036736534),(546,572025879401398364),(547,1818822),(550,17114062983),(551,16376307845),(554,68010231742054406217244806),(555,1032508491542867359161358131241),(556,127557644689544),(558,17114505423),(561,122056529313927),(564,1751958533391613983),(568,572014330502176785),(570,17114833103),(573,8264708851355110244382),(589,9335047913376740253780),(590,127008492921030),(592,1135030266232471708),(595,127558449938628),(597,1720444884832075831),(598,101167352037523),(602,9298140911131769929789),(610,77380587521267338415693864),(611,109412279885969),(614,9445881518898898518175),(618,4095636594410358423596),(621,108864000680102),(622,9408979010355668992052),(626,572025879132864572),(627,4685936917165052977193),(629,314474552821527721053281304636),(631,123156577296424),(637,15436906723),(640,1032506372676056076587421311017),(642,15975452378315153022993),(643,1044958823239434373),(644,1391682112235208764),(646,101167352037428),(651,1062977070777794724),(654,1153061708313116883),(661,4686035995256873680925),(662,108202919607636518030991401),(663,16443490502),(664,123709823778975),(665,563007132186959901),(666,999918977869775010),(667,38387896201687066527186975),(668,631425288912419899384035377314),(669,1071984270166769830),(670,1139532216055480416),(671,63143522728065816545659698316487663708),(675,8560320695476474413109),(678,123709353812127),(682,11806488217657130016797),(687,1135033565236396137),(690,8302034753246812422172),(692,127007553274052),(693,314473948543080836582510903340),(694,139103590686896),(695,139100503121972),(698,995365345026703420),(699,981900731069595794),(700,140200014823476),(705,16980549684),(707,140203236532443),(708,626467786025566774629265080373),(709,9445777924561254482056),(713,1013402285939949596),(714,1648386740299874350),(719,1135041811574325301),(720,1144045712428351662),(721,9445881505702342918306),(722,9371981943267929989173),(723,729663412976517174),(725,107598235323386772274356229),(726,1026944424730042468),(728,15504023718),(731,1387177408398270484),(738,886458763938104537795170590758),(740,135255434215631),(741,139102986608788),(746,17047486590),(757,16443416628),(759,16443547700),(760,9002857885867558862900),(761,140200014766132),(772,108210298305266000844955695),(773,63776814450413832835842193),(774,116009349562505),(775,1026940575633997924),(777,117112082825268),(779,103910828654624),(780,1148555905367113890),(782,1144052860663316666),(784,62870636445900539160920096),(785,1441185968370720785),(786,1134999475543580712),(788,130870905829114538841374750),(792,8486204891529061244949),(793,314474552489432275184393822229),(794,2287666511357753425940),(796,2287643992258628526100),(798,563017030140674077),(802,7748766872050519959116362566647870),(806,14295867549),(807,14295793716),(809,1153061708313116862),(810,113260906135695),(813,4686022485557838610463),(816,4686036005152478371862),(817,68010268689585749164818589),(818,1139538264174731440),(819,1769950938648330244),(820,1787965337157812228),(821,468427691721564177),(822,2150187976193165593699170983927814),(823,1823994134176776196),(824,2878011867357325082628),(825,17114603667),(826,15385147558008749203476),(827,3547445),(828,9445872497402972487732),(829,9002839868169843277876),(830,3080425),(831,4685743240939995136020),(832,19949305395189564647194628),(833,135252682399796),(834,3350807),(835,1008926177124515936),(836,3547423),(837,14315123785353289572356),(838,3252517),(839,435612606965043339685143058709363996901382),(841,1153060608801571021),(842,9371990951015598104741),(843,17114603665),(844,127558852673681),(845,1139544861513105604),(846,3547433),(847,1031427681043161140),(848,14499618272979467206722),(849,1139514621251829812),(850,1819512527466643500),(851,1842030525603495980),(852,138552693194849),(855,15570862215),(857,762645419926926561527671988244),(858,9371954918371362455710),(859,15100706961),(860,15790975927630359339028),(861,15973802150),(862,70126220951332925597876358),(863,15973802213),(864,76775866442592694123528244),(865,3547447),(866,923330293124571176),(867,9335097460119869898928),(870,9002857885867223064628),(871,76775866352542144603504798),(872,3547457),(873,1148557004073328692),(874,8560316187477793742984),(875,954848892909838389),(876,3318085),(877,13893140615),(878,1441185969176043549),(880,3318087),(882,1896082519909613618),(883,3318105),(884,1044962122244079749),(885,120960574963764),(886,9445872500153832145056),(887,206723622928552),(888,756685010740740136),(889,1148557009711014095),(890,3514709),(892,1026900988382969956),(893,954843394345042004),(894,9408668240540165488692),(895,1022420481855488052),(896,1134987379439861884),(897,1022418281489924148),(898,3514721),(899,109412279795844),(900,3984960646211910934569),(901,3416421),(902,134698496589876),(903,126459138875433),(904,125908847075380),(905,3383655),(906,140203236311206),(907,10335969332),(908,139103322153012),(909,14295277620),(910,9335178530961617551548),(911,14765695028),(912,4575283464424686755886),(913,1143994578694602878),(915,101165808377908),(916,135252212572212),(917,1035908187637710950),(918,1153061709118496958),(919,1008886589873487968),(920,125906363392052),(921,657604719426961424),(922,8486448130995493683368),(925,3121529),(926,1387163114612752404),(930,57178631569440),(931,126034354072493372836585513),(932,117110337593480),(933,123705862897680),(934,572014330502184991),(936,77380661434346622581719092),(938,3137845),(939,15503990919),(945,1035953268285317136),(946,138548934582325),(947,6789185535631103860788),(948,1139511871801630772),(950,4685941398222678515741),(951,51177427936563469212387987541813526534),(956,1387137825308483604),(960,1044961022799028276),(961,73751264200020963558400052),(963,15101165703),(965,3837161480653973463057),(966,125908377272456),(971,9297771570875368996948),(972,1720444882952609823),(975,80273342496822),(976,1108009218156961941),(980,1148518522240155807),(981,711649014467035166),(986,1153060607929073883),(987,140203236565127),(990,1148522370866495654),(995,468403501056368657),(996,1892571),(997,101167351799943),(999,15385071003414905503780),(1002,4686035998005652791334),(1004,981897982155816976),(1006,76473782561670216627486877),(1008,140752589668497),(1011,139103590449316),(1013,14899536007),(1018,125909181988997),(1024,1783483730783207455),(1029,127558449922184),(1038,14899290247),(1039,1892515),(1045,140203236565158),(1049,1711436585126035509),(1051,468407350286786580),(1052,1148533915738488991),(1054,1441220604396478496),(1055,57178765885472),(1058,468403501526155293),(1059,572014331307491359),(1061,959359089606967336),(1068,1157564204669730870),(1082,1139514621251829917),(1090,9076694405056833142919),(1091,1441184869798633501),(1092,4686036001856560750623),(1093,3383607),(1094,14093884498192760234015),(1095,3416445),(1097,15369674899),(1098,17114579154),(1099,3383679),(1100,8744801651410431770822),(1101,1695903),(1102,1843407),(1103,1098995421160833157),(1105,1067469668241670228),(1106,1153060609405583580),(1107,123707407458440),(1109,3137913),(1112,113260906021007),(1113,91268995678343),(1114,135255031431375),(1116,9003074083391570215081),(1117,67102983767833649421090950),(1120,1892562),(1121,135255031431327),(1122,123707407442068),(1124,9445881522748867059900),(1125,572025879132880958),(1126,1818759),(1127,1720444884831944759),(1128,17114603655),(1129,3137857),(1130,1035953273654026336),(1131,127558449938568),(1132,2629943),(1133,81919253839900),(1136,1387138925356941332),(1137,17114382495),(1138,1139536614907412668),(1141,262470492037476332793191841836),(1142,88521222914078),(1143,2531432),(1144,104465887019174),(1145,1148522370933645490),(1147,175934678630432),(1148,17114480799),(1151,756693250768879644),(1152,127557107761288),(1154,3416373),(1156,1153060607593390268),(1157,1153060606586618013),(1158,3407976),(1159,16510500999),(1162,3449209),(1164,2629736),(1165,572025879535616062),(1166,13221953669),(1168,15101116575),(1169,1720444883154198590),(1171,116010826260646),(1173,77380587633871626576699580),(1175,15369773191),(1176,314474552710761668426156384304),(1177,1153061707440586911),(1178,1144045712428294318),(1181,15503991003),(1182,4685743240939793858592),(1186,14020097521897922011165),(1188,10738630801),(1189,38388006873147058443141158),(1192,1396185707164614694),(1194,4686035995257343541280),(1197,13134568225872583925796),(1198,37783433282875301464260644),(1205,314470321470415540720478142508),(1208,1387141674270367780),(1209,1819512527802261548),(1210,1396149973036736550),(1211,981897982156128310),(1213,1135026966690889852),(1214,1035947774888738918),(1215,1819512527466668073),(1218,1396185707164639270),(1219,1139537163856953372),(1221,981901280825409620),(1223,122113314174696520581120029),(1224,1035953270835454006),(1226,123709823770784),(1227,4612235516959716245536),(1230,67102983902946036691493008),(1231,108312969494662),(1234,1720444882952634419),(1235,13909417040410885677094),(1236,981897982156013608),(1238,4686035995257209282592),(1239,1711436586065690677),(1240,14899667091),(1241,16510500959),(1243,101165741351048),(1244,959367336615452819),(1245,11363649242107862130708),(1247,12349243425),(1248,1396146124611698719),(1249,2287666510258040504352),(1250,38386863039906499495460884),(1253,1720444885033271351),(1254,1013430876397371551),(1256,1892499),(1257,134154714382484),(1260,123708347285640),(1261,139650795937950),(1262,14899331207),(1263,16510402707),(1264,13289054355),(1266,9076694401758298259591),(1267,2213857014314522877974),(1269,633902378470275642221879804062),(1270,69521019982603231002116230),(1271,101166278246535),(1274,1153060607928934560),(1275,1153045213624926367),(1276,140752589545632),(1277,12349341829),(1280,1044958822501114018),(1281,1144040764491153513),(1283,14765695109),(1285,15101190279),(1289,1819512527668027438),(1292,17114603718),(1294,127008492503172),(1295,1387190602537803812),(1299,17114603730),(1301,13134550211474074664996),(1302,1711437685778513980),(1306,16980385949),(1308,11437445230550093045801),(1310,1720444885033402430),(1311,139650191056927),(1312,1135007172124975158),(1314,1135033560404377661),(1315,1153061707239112815),(1316,468407350286606365),(1322,519972560685230346670207241320874834755615),(1323,1008892638194090080),(1324,2056390),(1325,10920936392637465042952),(1326,10738630665),(1329,108864805871752),(1330,2433128),(1331,981897982155915292),(1333,15369609380),(1334,108202698242201285109932073),(1335,108202698242202934377373737),(1336,14093884489946423025695),(1338,17114480847),(1339,139102516822221),(1340,14094708658021262041135),(1341,1144034165945630846),(1342,139103724937380),(1345,13893157023),(1346,208915598639163),(1347,1148555359906676926),(1348,1720444884831576111),(1349,123705862881296),(1350,15503966421),(1353,1441221702901375008),(1354,140204712902846),(1355,113945944440104512735600681),(1358,671093523109830709),(1359,1135029710100594718),(1360,1396220891536703526),(1362,13134568226422474448964),(1364,210015244501051),(1366,14094753694022032130095),(1367,17114652898),(1368,123707407458452),(1370,1441221708136013856),(1371,1441220604194979871),(1375,1720444884026376251),(1376,623995532539951397781544075412),(1377,1139534415548121233),(1378,1004419273592569886),(1379,8302021209459294101648),(1380,269902968788186869195566759980),(1383,17114652894),(1384,14899888311),(1385,14094360711),(1386,17114505414),(1389,1013431426018943123),(1391,1153061707440578750),(1392,1445725307562344510),(1393,13208332683068297371689),(1395,127558852673672),(1396,15503851656),(1398,15237506058024618074182),(1400,2287666511357552099350),(1403,1892574),(1404,135254024773791),(1405,8560316187477793636484),(1408,127556637565063),(1409,127557309087877),(1410,8560316187478465282246),(1414,1112516666678870180),(1415,7261830578286269596025549368918022),(1416,66498484090639526938181777),(1419,1396172513025081391),(1420,17114554566),(1421,1148553160413692102),(1423,1112516666678608005),(1424,8560316187474505302087),(1425,609126650177158998776142250116),(1427,210023566270526),(1428,9335178535360133865692),(1429,126459139391593),(1432,86871083065377),(1435,101165741252743),(1436,1035927981732978822),(1437,756691059061342248),(1439,16510525638),(1440,4685941420764680347686),(1441,1153051262550024368),(1442,140752589668512),(1443,1441221703773716511),(1447,140752589668572),(1451,1153051262549860528),(1452,4685896366076239069216),(1454,139103322226908),(1455,15369773189),(1456,1013431976714281105),(1463,1153061709118496990),(1464,17114505375),(1465,71946615370702779726509971208621162502),(1466,1139538264443338916),(1470,1441205211233746973),(1471,572010482547023901),(1473,16510501071),(1474,10671521937),(1475,9335151509363181977757),(1476,1098995421161300116),(1477,262463237855265752722788368388),(1480,127557107744904),(1481,127557107253381),(1482,13208945174268498165830),(1485,12349341831),(1486,1441205210763886623),(1487,1153045214430625949),(1489,1396185707164639254),(1490,1387155418165714973),(1492,1387141674270367764),(1493,1387137825643929620),(1495,16980287693),(1496,139102516822173),(1497,16980287645),(1498,127557107253383),(1499,17114652897),(1500,1098998719897100436),(1501,10738630791),(1503,468404601373302804),(1504,15385134050509878386741),(1506,15100797063),(1507,9003056068993060438149),(1508,981889732597473426),(1511,4685743240939995267092),(1512,1892565),(1517,1441221703773904944),(1520,15385147558008279416877),(1524,17114652901),(1525,9335047913926496157736),(1526,141304223744096),(1529,1139534415614607388),(1531,11807303344999421444116),(1533,77380661434337277001351325),(1535,819740898182479925),(1537,127557241979016),(1542,12349243525),(1543,1153052362329948209),(1544,74357202849376717784219711),(1545,114362498449553),(1551,14631444613),(1552,1441249196060934199),(1554,1441221703773847599),(1555,85771571437601),(1556,1144014372185038888),(1557,4612235516959716188192),(1558,208915598762037),(1560,1071983719806976166),(1561,140754468741339),(1562,9372053998111913722014),(1563,779210706197250184),(1565,100615649919123),(1566,14899790003),(1569,572025878662783007),(1571,1013431426018992285)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2746862 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x171c21b87870691 0x281c06080110f42 0xd223d0c2390836 0x10e41af87a58022) (w 0x1e8421d85c7026a 0x7209ac2390836 0x171c45a81350332 0x106c11c87a10876)) (q (w 0x8e63b28836826b 0xd7e30086750e71 0x295221cc36f14d9 0x199c37b47a18c0a) (w 0x11f444e801c8ccf 0xbaa3e0c1350912 0xbae21a838f103a 0x106c175889f0749))) (q (q (w 0xdf400883710a5e 0x10243e08135097a 0x223c25a862685d7 0x150c30286010e72) (w 0xd240fa838d14f6 0x2a4009897b0696 0x1f0420482eb0032 0x122c23e8489091a)) (q (w 0x2a620d813508ce 0x29ac58681990025 0x4d63fa83610066 0xbae23f848f034d) (w 0x246c465846d02e1 0x11e4272417189ca 0x29b20b8c2e702e2 0x1b0c389829f0b82)))) (q (q (q (w 0x147214fc7430e6e 0x2864513836b172a 0x2b4221ac65d097e 0x175c14b447d842a) (w 0x9e439a448b8b8e 0x69414f448d856e 0xc0c523852c853f 0x12d639b829f0e26)) (q (w 0x68e0d180dd0545 0xd642be85570a25 0x32405e839e8547 0x9bc16f8af08a27) (w 0x15f60d287d48a5f 0x27021c4c5570711 0xa2239ac88711b2 0x9bc17086330a12))) (q (q (w 0xb2c345446f88de 0x1426181829a8597 0x18ce17c80cb0529 0x3c2345c27d0529) (w 0x33400447c18196 0x44306878c8013 0x155c2a3478d9126 0xef41fa85768a8f)) (q (w 0x224c20e878d0f87 0xbb423986748f8b 0x151e3e285468ceb 0xe441df83d90aed) (w 0xd742f6855b1172 0x44306841d0bbe 0xf662a3878d1126 0x1e341ec87c30e21))))) (q (q (q (q (w 0xd2a1ecc893083a 0xe361ca838d00d6 0x151e1ae85570d5d 0xe4425180790b11) (w 0x151c1a583ab069e 0x155c1c683bd0812 0x184c00481630276 0x17b4008889307b2)) (q (w 0xb9c4d6400986ba 0x107c20e85768277 0xd7613688f282c7 0x2b7a1c6c0091655) (w 0x7fc12e43d98cba 0x60c254857309be 0x1fc434686ab03ba 0x221c188880108d2))) (q (q (w 0x1b443828b7d067a 0x1fcc3ff87430e82 0x2a43fc814908e6 0x140c00487fa8307) (w 0x2f8405981830c02 0x11cc170867502de 0xe320b7c0a90ff2 0x1ce40c1c60117a2)) (q (w 0x181c5b887a302de 0x20cc16d86270b7e 0x201405487f908e6 0x8d44d4416f85c2) (w 0x2a43fc8a750d8a 0x5bc3c285f70836 0x132c1a3416f900a 0x8d6257879883ff)))) (q (q (q (w 0x23fc0ff81dd0715 0x3343628c430f46 0x1fe40b789450f0a 0xadc06a416f8152) (w 0x17ac20d85ff091a 0x118c061899e81ab 0x233c44684a90f46 0xb3c39b8299112e)) (q (w 0x20143028a2d0106 0xb6e2eb85fb0bee 0x23fc04188ab1119 0x17ec2fb82db100a) (w 0x26a406a87f11706 0x884327810d032a 0x34c5c480a90ff2 0x3560b785eb0836))) (q (q (w 0x28b422d88951009 0x187c06a86251582 0x17ac11080d30e3e 0x106c05487f902de) (w 0x1d3c48a818281ab 0x226c5f540d581aa 0x137a0b7c0d51006 0x225c38289230766)) (q (w 0x38439b87410e9a 0x1ff43778b2b06a2 0xc542578bd10c9e 0x1fec0b787a316fe) (w 0x11740a488050012 0x12645f58785079e 0x2a43fc87f308ce 0x1c7a0b7c0d51006)))))) (q (q (q (q (q (w 0x5bc05487f916fe 0x69c26480a68307 0x29dc3df8ad506ee 0x29e20d80d51006) (w 0x200c0c18bb30f09 0x29e053880501aa 0x1e8c0ff88cd1095 0x29dc0b785cb014e)) (q (w 0x29e20d80d51006 0xba2027c04f0359 0x16941e940d585a2 0x20c21187f1091a) (w 0x24bc5af89150de2 0xac42a1875b0812 0x5be31d87bf1196 0x230c27689b107e5))) (q (q (w 0x1e8c0cc81550982 0x5bc61483150bfe 0x1fdc277863b0f7e 0x11443fb416f814e) (w 0x196c3d14183814e 0x180c09788c3027a 0x30cc45282cf0bb6 0x1fe432f88e51652)) (q (w 0x200c2f3857b0306 0x20120b7c51f02de 0x60c3fc816f07ee 0x656105897082df) (w 0x274449d85070de1 0x1fdc22887f9125e 0x1ff41ba854f014e 0x12cc1cd416f82de)))) (q (q (q (w 0x1b7c04741ad8962 0x2afc31f81f70b76 0x8860ac862483ff 0x8844aa84770b25) (w 0x102440184ed027a 0x12bc18a87f916ba 0x29c3fb816f0952 0x13bc20485308443)) (q (w 0x29c3fb82210f46 0xe541dd81a68443 0x173428c80330722 0x155c1b084210bbe) (w 0x23341a642db8f7e 0x12a43df842305b6 0x884402889502de 0x19fa0b7c16f0952))) (q (q (w 0x10fa110c0b505be 0x26a216dc9750096 0x1fe40b784910902 0x1cec04142e98306) (w 0x66c0b78467145a 0x2012041c1830ff2 0x200c3f880830cba 0xd1e0c187f90c4a)) (q (w 0xf545e387390cf9 0xadc2e685df069a 0x13a41a38ad11362 0x24bc0b787bf09c2) (w 0x1fe405387f70f0a 0x64a1a3c8030306 0x145c5a18135042e 0xf1c1e086010a86))))) (q (q (q (q (w 0x6641ea84a50e72 0x1fdc3c2816f056e 0x1fe444e8803014e 0x2d7c37841358306) (w 0x24bc04188050ce6 0x189440181830ff2 0x1fc42ff81348107 0x123209ac3470106)) (q (w 0x27b425f84a50b4a 0x1efc2ff82fd0332 0x24bc0cd816f014e 0x1fc210bc1830ff2) (w 0x20e09a82170106 0x11fc09ac89d1351 0x60c3fc816f091e 0x227417440838106))) (q (q (w 0x20e0c187f90106 0x4d624884810269 0x200c18a821f0f41 0x1cdc44b87990cbe) (w 0xec459586010e72 0x12a425b87a31352 0x1fcc1c384ed139a 0x1fec27b83fd132a)) (q (w 0x200a0b7c7fd0106 0xc7c59588cb0852 0x27843d184a90fe2 0x20140b78921088e) (w 0x3a437889d10ce6 0x5640418b3b0242 0xc54158416f826a 0x1cdc44b865f1006)))) (q (q (q (w 0x20142a184a90c02 0x234457d84470f46 0x341bb806b178a 0x56409a83fd02de) (w 0x2bea09ac083014e 0x20c05389df0792 0x242c12a887482df 0x23a0c1c3ff0b02)) (q (w 0x23e36f87250b2a 0x29c3fb813509dd 0x69c2ce8418826b 0x4be619812e842f) (w 0x170c2de831d001d 0x87e35c86f5085e 0x2274593892b1351 0xb3c2c188971866))) (q (q (w 0x1804423876d0e6e 0xc5409e81350f0a 0xba661984c50f46 0x17ec1ba838502dd) (w 0x5be04185431656 0x10240b782e9025d 0xba623b8a2c825f 0x223c09788030c4a)) (q (w 0x1fdc0b786010e72 0x102409a8785014e 0x1cdc3898434825f 0x1ff459584f70c02) (w 0x4bc40284bf159e 0x1fdc27780830ff6 0x10240b74083814e 0x1894402847709ca))))))) (q (q (q (q (q (q (w 0x1fdc32f865d1006 0x20c09a8785014e 0x20e05387f709de 0x1a3a053c48f1211) (w 0x4be14e800504de 0x4d60de832711e1 0x20a0b7c03113a5 0xc3c11842fd8d3e)) (q (w 0x9e0138970863b 0xc9e1ce83a7093d 0x20a10fc0b5043d 0x155c1b441f183e2) (w 0xe3a1a3c6db0726 0x20a1c3c3c3077e 0x178c14a418b8316 0x9f414b42958b9a))) (q (q (w 0x207c2094297817e 0xe6e05f868a871b 0x112a1d3c0cf1819 0xa560768057052a) (w 0x2092034c0690105 0x7b404143b38012 0xeee33b88e083db 0x298a1c6c9d10719)) (q (w 0x1aea1dfc3490696 0x240434343c98b36 0x177c22f860d0b92 0x1bf21e7c5510fae) (w 0x2b8c21c43d3856e 0x132c34343f389ee 0xf5c26a43f789a2 0x2694209c4ab07fb)))) (q (q (q (w 0xa405144198b7e 0x1cbc0a4801e8147 0x5240a2877e883b 0x10be06580ea883f) (w 0x2fc00f813f0f55 0x27bc286401f819e 0xadc09e89bf003e 0x3ce15b80f2803f)) (q (w 0xa7406780bf0f3d 0xadc00f80f31562 0xabc2e3867a803f 0x9e41db80550642) (w 0x10d615b89be81e7 0xb2200fc01f0196 0x51c3c842c99662 0x1ca43b38c270ee6))) (q (q (w 0x39c03680330916 0x4415b813d019e 0x81c3974033803e 0x32c073821501e6) (w 0x1072036c011056e 0x10d405f80f3966e 0x1b43c881470ee6 0x7c15b813d0f5e)) (q (w 0x3cc613406d8066 0xadc06580bf083e 0x1b44df8033003e 0x10bc3c84033856e) (w 0x7c019813f028a 0x16a00fc13d056e 0x29a019c4090aae 0x126424d405b8cbe))))) (q (q (q (q (w 0x29e03c83be80db 0x162079c5510d79 0x9c2258a59059e 0x1c2408d8571016e) (w 0x169c14e80f312fa 0xe941a6834b069e 0x1be40bd839f0756 0x23bc4dd40278106)) (q (w 0x169c21e826f015a 0xd3401386fb0bd2 0x20c37c854b0692 0x1dc1278732804f) (w 0xd2449089d9062e 0xa74079897d0a92 0xeac1d2834f0696 0x304a02cc083073e))) (q (q (w 0x1144397411b881a 0x193c37d8059062f 0x1d0a013c349004e 0x1804391872f0a0a) (w 0x152401386590cbe 0xd3c14e80f312fa 0x20c1cf83ab074a 0xd2c1a4811b0e66)) (q (w 0x1662f3869a804f 0x4405380270b4d 0xd3c3d2870100b2 0x29e2ae8082804f) (w 0x31a079c5f70229 0x186c08140c78bd6 0x456268837c8207 0xda1a4c4c107ed)))) (q (q (q (w 0x311c22a40378bd6 0xf7e24883de877f 0x5a21fbc5830c65 0xadc14941698012) (w 0xdb632e836c8527 0x10c21c4c3610711 0x2a4363441d8ac2 0x10c61708782885f)) (q (w 0x14d221ac5611591 0x2dc0c043af875e 0x10e609f876c8303 0x38a0b1c1630c25) (w 0x181455640e38a92 0x105e2ff8416887b 0xa1222ac1570c15 0x44400542858cb2))) (q (q (w 0x87e176821e8017 0x20a132c2650105 0x15640414185830a 0x117e2a9808285db) (w 0x20a134c2690105 0x1d4041426184c2 0x1e603c808280eb 0x20a038c0710105)) (q (w 0xae404141898312 0xad615a80828573 0x20a0d8c1b10105 0x6d404141b38366) (w 0x6ee0dd8082836b 0x20a0dcc1b90105 0x6340414187830e 0x6de0db8082831b)))))) (q (q (q (q (q (w 0x20a15dc2bb0105 0x7bc04141e983d2 0x20e0f5808283df 0x7120e4c1cd0391) (w 0x7340e141c5839a 0x71e0e681c68387 0x64a0cbc1cd032d 0x7341354193839a)) (q (w 0x7360e682bc83d7 0x1a1c22880090df5 0xe7c1a587a5094e 0x9ae2ab83a50756) (w 0x29c15ec0790721 0x122e2fa8b1a88d3 0x180439c82e10a01 0x184c2348545091b))) (q (q (w 0x114437d80090df2 0xd3c3d2848b0e56 0xd3e1a5834d004e 0x443d2834b08d1) (w 0x152c00486f88917 0x1be428087388937 0x44170826b0c02 0x9e245849b004e)) (q (w 0x58a24dc2470385 0x9c008839f074a 0x46c3ec40278f4a 0x24843d5879f049e) (w 0xeac1cf834b0f4a 0x122c2a58011074a 0x9e01386fb062e 0x44013826b0df1)))) (q (q (q (w 0x9d411b8418804f 0x12ac17f82a1054a 0x20a08dc605061e 0x57a0b1c265030e) (w 0x1024573423784d2 0x17fc15c82ae84d7 0xcac092899c84eb 0x12ec09b41258f52)) (q (w 0x6dc01343178202 0x99413082088697 0xeae0db84da873f 0x122e03c80a70725) (w 0x1eb224fc65917f5 0x14c04d44a38982 0xe428d4053813e 0x1a401340398796))) (q (q (w 0xf2e05e80268137 0x208c43389b31111 0x12ee03a80ee894f 0x3bc07587cb0795) (w 0xe141fa8c348797 0xdd42fd81230c76 0x23041e78a1c870b 0x17ec1ba89d1070a)) (q (w 0xfd41a343858fae 0x112c61a872f0c1a 0x13163eb89df167e 0xda45d984390f21) (w 0x222443384e708d2 0x12a41c2886111aa 0x13142ff8823063e 0x134631d8123023a))))) (q (q (q (q (w 0x5cc16782c91385 0x13562bd8b750c6e 0x2f0433b842b0b6d 0x14dc290875d0eb2) (w 0x219c30288890562 0x174c25486b509aa 0x13142238a590b8e 0x24041fa840d06c2)) (q (w 0x18ec03c848b08d2 0x155c1c288610246 0xc7c137800910a2 0xac42a481748563) (w 0x5d61c28861063e 0x112c61a860d1805 0x5d441185ff13c2 0x1f5c091863b0aae))) (q (q (w 0xac62a5848c82eb 0x12b44798329038d 0x1ac01389d10502 0xca6076807300f2) (w 0x16e207dc0fb0505 0x3ec1cf85b30c8e 0xf0c0138423112a 0xddc1ca851306b6)) (q (w 0x1e43eb890107fe 0x69c4ef4283814e 0x17dc3eb8027047a 0x69c60f848a88d3) (w 0xa0c3eb8469047a 0x122c1fa868688d3 0xa0c2348377047a 0x69c267844688d3)))) (q (q (q (w 0x76a246c7d70d0e 0x93c12d88ed14ba 0x144c0d2854914ca 0x1dcc1ba886106ee) (w 0x23e226ac7d7098e 0x96c3a282c91072 0x127c2bc886705c2 0x1dcc2a484d51046)) (q (w 0x1f5c1ba84c710c2 0x4cc0ab8c3689ab 0x32a099c8f10646 0x55c22a8b9b039a) (w 0xc8c12787728647 0x9c45981331046 0x15241c7835b078a 0x1ebc43085e30c1a))) (q (q (w 0x277c38a844b088e 0x12341ff84d511c6 0x17dc3eb8469047a 0xc8e12788228267) (w 0x1d1417080cb0429 0x127c43382c904b6 0x1ebc3eb87730646 0x8540ab8096842b)) (q (w 0xa8c1c788d5078a 0x17342ef860d079e 0x277c22584470caa 0xe742fb87d711c6) (w 0x49210ac28307fe 0x1d1409e82c909a6 0xa9c43382e104b6 0xca424f87290a92)))))))) (q (q (q (q (q (q (q (w 0x7240e388610ee6 0xddc1ba84c70a26 0x17dc3eb8283042a 0x226c2108686824b) (w 0xfd424541c991f2 0x1232141c1a7042b 0x4cc09282a7847a 0x4ce1588866824b)) (q (w 0x71a191c30d0c69 0x1c404d43cf8fd6 0x1a1c5d7813288ab 0x2442f845d047a) (w 0x117622e853c8267 0x117420d823d1581 0x4cc2f580d30e3e 0x19644644133824a))) (q (q (w 0x292416782df0b06 0x152405a8bbe88bb 0xe40c8804288d3 0xe40f0885e8073) (w 0xdac1ad8469019e 0x177c211860d01e6 0x113447181c90b9a 0x6942a487d711f2)) (q (w 0x117423a86868073 0x1ebc186853310ce 0x8f443085490072 0x219c15588c88073) (w 0x59c29986490b9a 0x19540e3830313ba 0x11ec2f987290536 0x18ec3eb82b70af2)))) (q (q (q (w 0xe742fb88610a92 0xeb2021c823054e 0xe3c42f836b0742 0x177c211860d00b2) (w 0x2bb442f40f38fae 0x178400780590d62 0xdac32588f104da 0x2b4c2258ad1038e)) (q (w 0xa141e0858d01e6 0x2d443088c90c5e 0xffc2c082550f22 0x3e2fb8611054e) (w 0xb7c4308549107d 0x71c47840f38f22 0x160400782550b9e 0xa9c2fb865907fe))) (q (q (w 0x173456941678c22 0xc0c32c800f02ce 0x3e430854901e6 0xb7c05a847706bd) (w 0x134c1958a9481e7 0x219c007813f0f5e 0x15243c8804301e6 0x1e4401c882310c2)) (q (w 0xd040998851024a 0x17045508a86801f 0x1c4c2968a6d0b1a 0x1c1a01cc1a51116) (w 0x108c30682a71726 0x29c3eb88f911c6 0x3b2021c7af001e 0x6ec29d413380f2))))) (q (q (q (q (w 0x1c1c59f416786f2 0x1f5c3a480ed01a2 0x292441141918bee 0x64415d82b905be) (w 0x2f4403c800911aa 0x494021800f0f22 0xae419188228323 0x19541e280988393)) (q (w 0x29c13481ef072a 0x57c04cc401073a 0x78603c82a701de 0x4940218123001e) (w 0x4fc00780b50392 0x214409287910086 0x4940f041918322 0x3c15d80430246))) (q (q (w 0x3a021c191001f 0x4943c8804305be 0xd2444487ae801f 0x1a540c940438952) (w 0x23040dc8926824b 0x152c46a81918572 0x9fc1cf419390be 0x72615c827503de)) (q (w 0x6dc031837f1641 0x218405381c9033a 0x1f5c15c80ed0322 0x64c30087370e26) (w 0x45c3b9406390be 0x1e440948157062a 0x3bc05683ad0323 0x786007886901da)))) (q (q (q (w 0xd4c254866f07dd 0x295c4288045119a 0x9cc3c8850b019a 0x26ec1d6873d0b7e) (w 0x218c41a80ad0ef2 0x1ce438587430cee 0x21a43008737112e 0x21a2139c17b001e)) (q (w 0xeb20c8c00f0322 0x1b9c2298191016a 0x9cc074813d06ce 0x19dc368886300c6) (w 0x217c0c986010e86 0x2eaa031c00f10d2 0x6dc13a419384da 0x9e406780bf0e5e))) (q (q (w 0x1312136c2b701da 0xa6c0988273823a 0x17fc28687eb13ca 0x3bc06780bf0e5e) (w 0x18c15b827901da 0x9cc3f54063801e 0x1ca407681c70526 0xadc398801b0a1a)) (q (w 0x17fc031800f0fae 0x1dcc26381748263 0x1e443a186d1022e 0x21842a484390c02) (w 0x1ebc18a87d7070a 0x18c098800f10d2 0x111c04c81a68263 0x57c4e284a906e6)))))) (q (q (q (q (q (w 0xc543eb810d05be 0x4f400788690f5e 0x9d638383aa84e7 0x1e4405e8a570192) (w 0x3b407780ad04e6 0x1f5c09882b904da 0xffc34341318bfe 0x1524430820515d2)) (q (w 0xd642ab8b90840b 0xce444d868704db 0x18e03185ff0262 0x4f409482df107d) (w 0x9ce5d587908263 0x4f4128809f1175 0xe0c020867f179e 0x1e4402c8b7505be))) (q (q (w 0x11940568a570942 0x1c1c08087170156 0x18c41188690fae 0x108446684470a86) (w 0xce42eb85d30ba2 0x9b41a4889b075e 0x2c7a020c009001e 0x21842a48041031a)) (q (w 0xebc223833906ea 0x9b42a1889b0692 0x181461582ba8083 0x15c42d4886703e2) (w 0x15240c685170fce 0x230420688610592 0xe241b08421072a 0x21a40318823061e)))) (q (q (q (w 0x2ae020800f0a86 0x11843028c2b0e2d 0x1f9c224857110ce 0x3c4348b0d0a2e) (w 0x2e1c3c842858842 0xb7c2f3857b0537 0xd0c4e18867059e 0xa140b9818b04de)) (q (w 0xe54383840d0592 0x208c18787d70722 0x3c2a1886900c6 0x21842a480ab0082) (w 0xa6a142c4211182 0x270c43382cf05be 0x131c3c8429b8686 0xa6c153c13f0592))) (q (q (w 0x143c288826f02ea 0xc3c3eb81730316 0xa6e3d7800f10d2 0xa9e3d787d7054d) (w 0x2dd443382e10c41 0x3f407d85e1073e 0x1084007886914ae 0x3f63eb870706ee)) (q (w 0xa9c07e82210f21 0x21a418781750706 0x214414d87af001e 0x7c4065823681fb) (w 0x3f415d80ed01de 0x21842a482850536 0x18c41184211182 0x104004826d0a86))))) (q (q (q (q (w 0x81410a40418156 0x9b40208687034e 0x69c60140418fae 0x2dd2055c7d70d0e) (w 0x269c43381a50536 0x12a402183490ba6 0xc3c22383910896 0x18c41180410c02)) (q (w 0x2304430800f10d2 0x155c13680ab0842 0x3f415d81f08087 0xdac14f83610536) (w 0x10844608861061e 0x18042ab826d0156 0x10c153874d04a2 0x3c43480631046))) (q (q (w 0x3f602080090f5e 0x108458687e7094d 0x18c2ab826d0156 0x1043d7800f10d2) (w 0x2c414540fd81fa 0x3f40b9818b11c2 0x1ebc153874d0c12 0x1d0c33b86c310c6)) (q (w 0xdac14f87370e26 0x2304430830f0086 0x155c13680ab0842 0x2442880410c02) (w 0x18c411800f10d2 0x5cc314818a81fb 0x4044d7871682eb 0x219c2b887070c0a)))) (q (q (q (w 0x2c345ba851506c2 0xce42e385d302ea 0xdac14f80fd0246 0x108446088610086) (w 0x1f5c2ab826d0156 0x1ce44478743061e 0x18c41180410c02 0x3c434800910a2)) (q (w 0xffc3e480aa8083 0x150c46a804395d2 0x154402140fd8082 0xa4409e86168087) (w 0x33c0c482bb01e2 0x2b452b82728203 0x81606d8b8a82eb 0x3a409e8131107e))) (q (q (w 0x2e8c16d832d02ea 0xc3c431883504de 0x1d0c33b86c30e7e 0x208c30087370e26) (w 0x856007886900c6 0x69401e84a9134d 0x218410a81010443 0xc3c00680210086)) (q (w 0x18c41180fd0c02 0x18da010c00f10d2 0x65c0fe8223020e 0x219c0a985830532) (w 0x188c17382cf0ee6 0x4f40c8883f021a 0x1c5c05f827d01d2 0x8459387430da2))))))) (q (q (q (q (q (q (w 0x180439b8897061e 0x104031882301fa 0x30d2021c00f10d2 0x25442ef819d00be) (w 0x10642fd80b90702 0x1dcc0a983f310c2 0x188c17182d30dc2 0x64441f898f1526)) (q (w 0x1b441878863027a 0x225c38987430d86 0x208c07e86010e6e 0x21a4020885f00c6) (w 0x218202fc045001e 0x12a44d381a50aa2 0x34c383844715f6 0x10c397805f01d2))) (q (q (w 0x3f4300830f0fae 0x21a402080631046 0x782021c021001e 0x19dc3688043039a) (w 0x18c07e86010e86 0x111a021c04110be 0x8402087af09a2 0x17e1bb800f10d2)) (q (w 0x40638380a715f5 0x2eac43387911766 0x4c407480ad0b6e 0x1f5c00a805f0246) (w 0x18043a18677061e 0x3c434804101fa 0x208c13780430042 0x2dc024401580c6)))) (q (q (q (w 0x6bc5d9821510a2 0xb4453c88670f22 0x20fc19d883d0872 0x5d4074813d0262) (w 0x261416d817f002a 0x1b44187886304de 0x225c3a186770d86 0x208c07e86010e6e)) (q (w 0x21a4020885f00c6 0x40200ac043001e 0xaec07680d3017e 0x1f5c0108043002a) (w 0x225c08d40158082 0x1ce439b86c3111e 0x9440f740218e86 0x32c0764041833a))) (q (q (w 0x33c0c482908087 0x6740b980828093 0x18e211870680bf 0x5201ac03502dd) (w 0x299452d40fd80d6 0x1dcc12d80610a92 0x2744430807900ee 0x3f400a80730e5e)) (q (w 0xadc16e856a8203 0x12b419a86450c82 0x2aa41d8819d1822 0x1c4c44b834903b6) (w 0x1cdc3d786d10d3a 0x152430084710e86 0x1dcc12d8061106a 0x2744430807900ee))))) (q (q (q (q (w 0xa042ff800f10d2 0xdac2118ad10952 0x1cbc080882313c2 0x3f607e801500e6) (w 0x7b200ac0790029 0x7ba080c1f11672 0x46e15482af06ca 0xb6016802b11c1)) (q (w 0x7b2098c12b107d 0x6dc034811b8236 0xc4c2c88a3c82df 0x1a8c1de825482eb) (w 0x18442c088c90c5e 0x3fc1e8417f8b06 0x132424380f913d6 0x165c0b340ff8bee))) (q (q (w 0x6140f84167814e 0x1560d980550412 0x2d5a0c2c0090abd 0x6942e24191814e) (w 0x1cdc38987430d86 0x6400e8026835f 0x123c23f80138026 0x6ce12d8a5a803b)) (q (w 0x2320f0c29308f9 0xdf44908c310492 0x12f41bd83eb0fc2 0x16bc13085a0811b) (w 0x168a0c8c0a70322 0x62c28b42158822 0x24bc013422385da 0xdcc252423796be)))) (q (q (q (w 0x1e4383880b06b6 0x17dc25f80a70916 0x9260ac86730812 0x7d212ac21d0a71) (w 0xdac2c681f58a3a 0x6be25f84b5035e 0x7d202ac05503d1 0x16d20fac4bf0b2e)) (q (w 0xdec00984030b0a 0xc7c51c41f583ea 0x220c43b882d0f72 0xa164fc801284e7) (w 0x1152145c071004d 0xc0c1ae42998502 0xa7e05f82b28537 0xacc2bc80cf0695))) (q (q (w 0xa9e15d85f9053e 0xaa615a81b70a19 0x4a153c5ef054d 0xa2c0f842ab82fe) (w 0x1d9c177826100aa 0x17bc14b82ed0196 0x81a145c18b0576 0xe8c11942078846)) (q (w 0x8ce18289730596 0x270418681ab025d 0xace15c80ee825f 0x1eb2164c2f30f29) (w 0x4a165c83f061a 0x133400941d983b2 0x20fa169c65d07b2 0x60c00942e3828e)))))) (q (q (q (q (q (w 0x184432c847501fe 0x32413a834e81ff 0x60e15c8329017a 0x85207fc5f701fd) (w 0xbec00984c9090e 0x85632c8475093e 0x7213ac451001d 0x92427942ef88ea)) (q (w 0x19745a782ef0812 0x9d40088249897e 0x2eac14d8b7c85df 0xca43c780ad05be) (w 0x1b4400882b90306 0x53416541838cee 0x20dc056838b027a 0x3fc3c7429b9042))) (q (q (w 0x4417082df10b6 0x2bc105823281ff 0x1e3c0a4884516fa 0x20dc4b8829b0052) (w 0x215c0c1882101fe 0x19dc36186d11062 0x180439b87130e86 0x8f414180128307)) (q (w 0x1514429807904da 0x215400888510306 0x60e008824905de 0x82e0ac80790565) (w 0x6fa015c02b06a9 0x13ec00984c90ea2 0x11d432c816902fe 0x6fe2fb86d30b06)))) (q (q (q (w 0xa9c19482930da9 0x8ce15a85f700f2 0x238c47c83a700c5 0x7860f08a1880c7) (w 0x56c1c984810cc5 0x44205807516c2 0x12fc2fb81e082b7 0x85c00941e18022)) (q (w 0x2d3c00884910902 0x1f0210bc4bf0cba 0x9840f8428382b2 0x1e415d80428527) (w 0x292441040438306 0xaec03182330f5a 0x29c021878f059a 0x60c3e981bf10b6))) (q (q (w 0x57c5cd429b85de 0x8cc0f8810104d2 0x29c03c82bb00c6 0x1514429818b0086) (w 0x60c3e988550536 0xbbc3e9824905de 0x1e415d82828087 0x7b402e810080c7)) (q (w 0xb6c106866c80bb 0xc345ce822b066e 0xe320c1c9c1028a 0x117c03c82bd06c2) (w 0x6ee2d881bb06ea 0x5b41c68b19183d 0x1aec0b3845f00f2 0x2abc2ef83750b2e))))) (q (q (q (q (w 0x5b6201801282cf 0x117c13081b503dd 0x197437982aa836b 0x10e0b3804283df) (w 0x111c2ed836b0071 0x211201cc5f70892 0x92c0e34167827e 0x71e44286570f7a)) (q (w 0xba106c1571621 0xc340cf843f040a 0x9bc36181a31382 0x7c47b88f2805f) (w 0x24a102c279056e 0x33c1a640939776 0x2b4419489b1119a 0x9f4085422b856e))) (q (q (w 0xe43ca410b84f6 0x2382119c30d0a66 0x36c00581790046 0x1a7451c8301034a) (w 0x1b0c13781a30cee 0x1e3c5f98b9e8017 0x19442ed8a268047 0x9d432e84bf0bee)) (q (w 0x154412a41a38606 0x19742cb872d02c2 0x1edc24d42498812 0x1a5c3bd424b9056) (w 0x1bcc3da81d884ab 0x76625f85f70cba 0x9ee17089190669 0xcec09e865d0635)))) (q (q (q (w 0x9d430087430da2 0x19cc11b41a38346 0x68c021870f0507 0x68e13a8bb704ea) (w 0x1a6214dc2e112b9 0x76412a42a7881a 0x68c021825b04ea 0x165c2c381f483b3)) (q (w 0x15fc1da41f58cba 0xaae34b876a84ab 0xdb412a86970ee9 0x197412880110556) (w 0x68c021825b04ea 0xb840f1890c857b 0x2d3c23382bd03b2 0x9d432e84bf0086))) (q (q (w 0x10c12d82ab03c2 0xdb20f0c2750346 0x2edc413886b04aa 0x440f085490a96) (w 0x19740d182510086 0x8cc3a541e184ea 0x76432e82170636 0x1cdc25f81a304b6)) (q (w 0x10c13a81e10c02 0x11dc54584f083c3 0x100c2da853f078e 0x91c2a0837b0026) (w 0x7d432985d90c32 0x7842cb858716de 0x443008739111e 0x96c0ec865d04a2))))))))) (q (q (q (q (q (q (q (q (w 0x12fc2fb81a30086 0x1a5c3bb41d984ea 0x9d40ec8549176e 0x68e0d1804304b6) (w 0x19c16882e10e41 0x1c4c4ad833b066e 0x5ec0a286d10e16 0x1eb43a187390e6e)) (q (w 0xcac1d8860110a6 0x71c0d382a30606 0x176c2e685e30bbe 0x4422484470456) (w 0x17dc0d188550086 0x1c840894067847a 0x1c2c38988530b1a 0x1cdc1ee85b5060e))) (q (q (w 0x944129883f0e72 0x1e3c0b382df0c02 0x196410a817f0b02 0x10c0d1801110b6) (w 0x44e1ff83b10bee 0x5ec3a3802b0519 0x1dc36c826d10a6 0x52c3a2877112fe)) (q (w 0x1ce41d8885705c2 0x18043a186770da2 0x19242c28c0e8057 0x1a0c1e982050c96) (w 0x1d0c3688ab70056 0x4c1ff81130c02 0x19c56284cf028a 0x4431d8821047a)))) (q (q (q (w 0x68c42a88510086 0xe439b402b8bee 0x10c0d188550c02 0x68c07f883e8073) (w 0x55c03e809280cf 0x1dc416688db00ee 0x216c335883f0a66 0x4c1ff8067037e)) (q (w 0x133c264830d028a 0xa7401c8ac509a6 0x10c008863b0056 0xae1a081a310a2) (w 0x17e40f784b909b9 0x83439482f48073 0x14ca033c4910196 0xadc033878f0a12))) (q (q (w 0x6ba033c7ad0022 0x96c0b34093861a 0x102419780230ee2 0xe437987ad049a) (w 0x68c021801100de 0x8e2fc802b0cba 0xb840fd86970ee1 0x1d0c368885b0056)) (q (w 0x68c02180230c02 0x5640a7878e8073 0x1be3f08b450ee2 0x19c3b88509022d) (w 0x1bc26184b90026 0x19740918039056e 0x1b4442d85f90056 0x10c01186010e86))))) (q (q (q (q (w 0x100c49940238346 0x8c3d6832b05a6 0x17e4015865d0346 0x1eb404986008047) (w 0xac32e804302fa 0xe60d180231042 0x7ac03b815d0b15 0x16bc10e824b1132)) (q (w 0x5842a882490482 0xe442a85970812 0x44015865d0046 0x214a011c1a30086) (w 0x15242a5885517d2 0x8e0d180430046 0x34c31582950665 0xb3c147402b8e3e))) (q (q (w 0x10dc05683c31752 0xe62f484951712 0x42422587490e0d 0x10e20d82b900f2) (w 0x7c2033c4830025 0x1d94524406f831a 0x24e41687b90f36 0x3fe011841b1129)) (q (w 0x9a084c2b10f25 0x34c5c440d181a2 0x5862f5841b0227 0x8c053807908b1) (w 0x3fc26784c90026 0x1ce439087ce82cf 0x1d143008311060e 0x230443b84f7107e)))) (q (q (q (w 0x21bc3b2854b02f6 0x19345d78009153e 0x4c1d8841b0c76 0x8c07f84cf0992) (w 0x1ce420e80a482fb 0x1804188830704ae 0xac43d8883f0e8a 0xec4269810908e6)) (q (w 0x4c32682e10012 0x8c07f84cf0992 0xdd42b440a582fa 0x24052870f07fe) (w 0x1324009802306ae 0x2960b380ff099e 0x8c052864d083d 0x133c264801309a6))) (q (q (w 0x17ac08940a581fe 0x4c011841b014a 0x3c07f84cf0992 0x1c8a007c0ff097e) (w 0x702052c0bd0192 0x3fe2b385630956 0x1152084c3fb0025 0x7c207bc13701ee)) (q (w 0x19dc5fb4113830e 0x13dc0c041378da2 0x5062ee814082fb 0xc8c18680bb0685) (w 0xab205dc2e104de 0x44190820904fe 0x606066879482ff 0x61e5dd8121004d)))))) (q (q (q (q (q (w 0x7120c6c1571291 0x6944c241a3847e 0x6fe004886e835f 0x3f20e3c2f310c1) (w 0x2b8419b41d98152 0xfe4202801283c3 0x7ae03c80ee83c7 0x28f20f7c4091399)) (q (w 0x57425d41f5912e 0x12dc25e836283f7 0x125c2428012840b 0x2be42038026841b) (w 0x106c2ff89b915a6 0x85e19c8012842b 0x87644e81990025 0x21d2104c0110411))) (q (q (w 0x44351422b8022 0x8f600883a48467 0x28720d3c011034d 0x4406b423f8022) (w 0x79e00881e681af 0x2802120c0110cf1 0x4430642478022 0x86600882188493)) (q (w 0x98a125c0111645 0x44263424d8022 0x95e008833e84ab 0x144a131c01105d5) (w 0x4438342758022 0xa2e008828a851f 0xe7a0e4c0110391 0x4402a42958022)))) (q (q (q (w 0x5a6008816880ab 0x10ba008c0110085 0x197c6198665034e 0xa8e1ba86e88087) (w 0x44a155c26f1375 0x2cc101411385da 0x16dc057c26f015e 0x1d4c0d586c30cee)) (q (w 0x1fc516894b027e 0x1fe13782df061e 0x16ca046c5990119 0x5fc2d0858504ca) (w 0x1e415c81c90362 0x2ce2ff889b014e 0x9b453580730249 0x177c2e441258aae))) (q (q (w 0xdd42fd88c1186a 0xfd41b8848a8393 0x37406d86688407 0x45608a823c84cb) (w 0x4a11ec54d0f61 0x77425e82050912 0xaf616f8554840b 0x217a12ac2550895)) (q (w 0x310c3d3423d847a 0x209c0f988768597 0x2154237887683e7 0xa6408d42d390f2) (w 0x3040684299855e 0xbae0a6838a81a3 0x87a07bc0f701d1 0x234c51e421f88ee))))) (q (q (q (q (w 0x2443542ef866a 0xbd621e876e85e7 0x1e6418c81270581 0x225c3a182d904e2) (w 0x14a2093c6050e6e 0x20ba027c527009e 0x3c43c4271801e 0xb6625b80128583)) (q (w 0x1eea17dc00f1105 0x3c4344301801e 0x1d0c10883ba860f 0x97a108c601106e) (w 0xc3c5d188cf0262 0x1cdc44b87430d86 0x6545ed41318c02 0x4c4051419585ba))) (q (q (w 0x43c2db897105b6 0xb84302830f1746 0x19e24a8066821f 0x4c643b81c70f29) (w 0x2d1216ec00f10e1 0x100408443118cbe 0x190c2dd80848213 0xc3c07f84ab03fe)) (q (w 0x2c3c2c7836e810b 0x1a4435286e1009e 0x2a442e404f83ee 0x1e720ffc00f10d2) (w 0x8c42e4313801e 0x2542b98aa48633 0xbd617082f4812b 0x241444782130869)))) (q (q (q (w 0xee4235842d0966 0x265c16b81e10d96 0x78618a8605168e 0x56c13684bd05b1) (w 0x2a0a03ac0a700ea 0x172c2418067034e 0x84e0ca808482b7 0xa6216bc315022d)) (q (w 0x150c0dc85fd0572 0x6e405488608373 0x1e541a8821e8533 0x215410580791016) (w 0x150c14c81b910c2 0x8742c081908417 0x17fc123865f0812 0x6e4011887710c2))) (q (q (w 0x64610585430532 0x10ac372874f03c9 0xa1c14484ff0a06 0x1814170830f068a) (w 0x9ac07e41b984de 0x2f3a0f2c0790a86 0x10c05a82df04a2 0x21540dc855f0262)) (q (w 0xb0443588270152 0x6442a181e510c2 0x10920f2c1bb0373 0x944021420b877e) (w 0x87c5e78877048f 0x82c3ca863105be 0xd4410e84b70ba2 0x215440583930026))))))) (q (q (q (q (q (q (w 0x24bc11b820304da 0x209c00480790812 0x6e40f288610582 0x9aa0c8c1910a86) (w 0x2eaa0dcc45f00f2 0x19dc0888439015e 0x1b0c18782db04de 0x30820f2c6010e86)) (q (w 0x9ae02d8665059e 0xc5415682c70f65 0xb8a14cc5ff0606 0xa64118813105be) (w 0x44415c81fb0eee 0x79409842318c02 0x223c1188827021e 0x1d0c39c86c30cee))) (q (q (w 0xb0443981910c02 0x8e2098c0fd0372 0x89a0c8c0ad019a 0x4c20dcc76b02a6) (w 0x28c14441838306 0x222c05740a3850e 0x24f433f86c90096 0xb7c5bf82bd0a5e)) (q (w 0xc3c13781110292 0x2be228885c8097 0x2c14113c7c9183d 0x6ec03c8afb1202) (w 0x8c65e8845f06ea 0x208210bc89b042d 0xc74413423988a2 0x114407e42878222)))) (q (q (q (w 0xa6c02f894a8533 0x17e170826f0c0a 0x6b4093820f0d4d 0x18140888315108e) (w 0x223c3a186d105c2 0x3c00141278e72 0x1e6a001c42703fe 0x7940c887b905d6)) (q (w 0x2b40dc41918006 0x13a09bc13704b2 0xbaa027c0d1008a 0x310c3c487a7019a) (w 0x19dc361810f128a 0x3fc39c888f0e86 0xc3008737112e 0x34426588cc835b))) (q (q (w 0x1dfc44d815b14ce 0x19dc0c88bb30072 0x2c9c0f281ad0836 0x225c001830f0e86) (w 0x1e4a01cc6010e6e 0x17a45d986370af6 0x119c1dc80e1037e 0x1ab412e83f109be)) (q (w 0x3d44b581f7005a 0x12bc53880db0352 0xe40a28183173a 0x28c59382cf05a2) (w 0x6545d182db1246 0x444137830f03ca 0x1a2436186d10e7e 0x1d0438287430cee))))) (q (q (q (q (w 0x1cdc44b80ff084e 0xe60d680030c02 0xc2409b804f02b5 0x2df40b5833d0f4e) (w 0x1e245ff814916fe 0xecc5d98a7709ee 0x6b401c8827105a 0x1c4c3a186d101fe)) (q (w 0x8c43008737112e 0x232a001c0030836 0x189c1dc8315024e 0x223c30289af05c2) (w 0xc0ec40398e72 0x214c451871c8007 0x20c03681731456 0xb3c0538203005a))) (q (q (w 0x216c3c7825101ea 0x5140e8823501b6 0x11440c18b9d095e 0x1ce438586890222) (w 0x6540f280ff00f2 0x248c16d86770da2 0x2e8c5938985033a 0x225c18787430d86)) (q (w 0x25aa016c6010e6e 0xb4444d898b0762 0x1e3c05187ad01f2 0x6a410984510222) (w 0x79413787130e7e 0x2e8c33b86d1032a 0x248c3a186c305b6 0x180439b8897061e)))) (q (q (q (w 0x20e2288854809f 0xc01686a9009e 0x2bc00182390462 0x2082016c003001e) (w 0x30b40578451021e 0x1d0c33b86c3005a 0x3c3008739111e 0x2f4147402d8006)) (q (w 0x10241c581210916 0x299a027c79b02b2 0x197c0538c330d26 0x2142c6804f146a) (w 0x6540f28897113a 0x9bc19686770da2 0x1d0c361873f0e26 0x4c4300873701fa))) (q (q (w 0x28d43c44085805a 0x21645a240af8872 0x2bc3d381550982 0xb4042882d1046) (w 0x27e40b684f4810b 0xb740be866e815f 0x29441b892f1426 0x21fc088838b015a)) (q (w 0x564138826f001e 0x2fb461980ae814b 0xb6c06d80a4815f 0x9bc58b830d0542) (w 0x2e9418986c30262 0x1d0c33b800310ba 0xc1c138800f0c02 0xc02052c085005a)))))) (q (q (q (q (q (w 0x124c0ac80a503de 0xbec1838ba50626 0x19dc042885d04e2 0xc00786010e86) (w 0x4a40f74085805a 0xe407984670f4e 0x5d4410882309ca 0x19dc361810f05c2)) (q (w 0x225c39c888f0e86 0xc09886010e6e 0x223c0428c2d005a 0xf32052c6010e72) (w 0x20f413d822f04ca 0x444186812f0542 0x1ce4447870b0da2 0x1b0c1378b1705c2))) (q (q (w 0x19dc2db80b70162 0x3da058c6010e86 0xc0412f84c10606 0xc4c05681590162) (w 0x9c41838ba50b6e 0x4c404280a510ba 0x1b0c33b8003005a 0xe00786010e86)) (q (w 0x6140048bb10f25 0x262a016c2310836 0x179c1368203170e 0x216c3c788531146) (w 0x2162a28079005a 0x21443b898710a9 0x8c40e882cf08a2 0x226c136898a810b)))) (q (q (q (w 0x216c3c7885301f2 0x1e401684510f5a 0xb602580850a8a 0x25f405e828f1201) (w 0x1e444d81210716 0x1ecc3ca814d01f2 0x12c042802d10ee 0xb600185430462)) (q (w 0x122a027c04f10cd 0x10241368c33034e 0x5451a87930cbe 0x4c42a28079009e) (w 0x114a042c02d0006 0x19fc05a80290cce 0x4fc4e181ab01b6 0x21416f873513ce))) (q (q (w 0x4c4187826f0222 0x3e40554029805a 0x23543c887af04da 0x98c0f740858a86) (w 0x21451a877f1242 0xc1188079009e 0x58c01d404f8252 0x2b1c12881cb013e)) (q (w 0x5540098bcf062e 0x1024101880b016a 0x1ee42d28237125e 0x8c4433855f0f2e) (w 0x4c42a28543001e 0xee03c82df021a 0x128c042c1550621 0x2f3a04fc0a90f5a))))) (q (q (q (q (w 0x5404f80b5048e 0x13c16f85430076 0xa6001802d0052 0xc4c880090471) (w 0x2164619402d8462 0x80c4bb802d1046 0x20b44c8807904da 0xa600182310052)) (q (w 0x198451e87550145 0x9bc17081ab0a46 0x604175402d861e 0xb416987b30f2a) (w 0x11bc3ea8c430096 0x187c0018231001e 0x1d43b8402d8052 0x2ec3c788530286))) (q (q (w 0x16943b1403b8152 0x110c0a18255043a 0x122c31084ed0882 0xb8400782310812) (w 0x12dc276404f82b2 0x9b40f08013027a 0x13c3c982030812 0x24c4128805f08ce)) (q (w 0x44403c80150076 0x151418782e10a86 0x148c0fa403b8262 0xec36e87350d92) (w 0xee098830f05c2 0x248444d83bf03dd 0x128c3d6878f119a 0x9b4009404f8152)))) (q (q (q (w 0x7bc2b28243096e 0x265403c82310812 0x24c4128805f08ce 0x150c0888129009e) (w 0x13e00a80790262 0x5540f7846700fd 0x13c03d87ad10ae 0x181408880150152)) (q (w 0xc016803b0262 0x82c3c440158052 0xd44224821f0ba2 0x102440584b70916) (w 0x10844118237125e 0x80c410897708a2 0x264403c800904da 0xc2a18231002a))) (q (q (w 0x745ae40158052 0x82c189821f05f6 0x122c1a884490ba2 0x24bc204880b096e) (w 0x10842288307046e 0x217413682030026 0x54501800900f2 0x3c11880030a86)) (q (w 0x56228878e8007 0x17fc008802996fe 0xffc059402d8006 0x1eb201dc5ff042e) (w 0x3c01d804f88a2 0xc2ff80110462 0xa3c1d5402d805a 0xa7405e80c90f3e)))))))) (q (q (q (q (q (q (w 0x17e15c807901da 0x87442382cf00b5 0x4f42ff87910f36 0x17c01680790566) (w 0x211a03ac4390006 0xacc09e807505c2 0x64a03ac00300f2 0xc0c3a182ad0cee)) (q (w 0x4a416f883f0c02 0x2b402f802d00ea 0x1e415980ed027a 0xb600185ff0572) (w 0x20fa037c2ed00dd 0x3b409e80ad0d66 0xc2ff82b90566 0x17e02f800280eb))) (q (q (w 0xc140845500e9 0xb7c30087430cee 0xc1c0fd877c80eb 0xc0c41f8b7d028e) (w 0xc4c16f8075055a 0x18043a186d100be 0x17fc15c800f005a 0x44c040402d8006)) (q (w 0x17c014406f80de 0x4600185ff0022 0x9a4206809900dd 0xec32a815f0486) (w 0x17c00782310406 0xae403c811b0566 0xc01685430bfe 0x26c2008c0fd0022)))) (q (q (q (w 0xf0c37c85af09c6 0x6c449a8359007e 0x46c0768901072a 0x8740b784090566) (w 0xae4007823100f2 0x151400185ff0a86 0x44001c4d90262 0xc2ea4011805a)) (q (w 0xe007802d0022 0x4627d859f0bc9 0xc3c481af0f29 0xa340bd83b28053) (w 0x33401482df106e 0x18043a186770d86 0x2082016c0ad0006 0x17e228803b882a))) (q (q (w 0xc0e680ef02ae 0x114415e882080df 0x1b44016806f0052 0x3b430087430d86) (w 0xc4a016c003039a 0x2c5d58301029a 0x21fc138826f0422 0x1d0c33b802d10f2)) (q (w 0x2b4077800f0c02 0x2e00181cd01da 0x17a016cbd100dd 0x36448e838f0212) (w 0xc0e680ed005a 0x10841ba89d117a2 0x29f417d402d9182 0x23842db82dd02e6))))) (q (q (q (q (w 0x2c01682710556 0x1b440e680ed015a 0xc30087430cee 0xa1c2be82ca8017) (w 0xc0a680c504e6 0x27443a186c3001e 0x1daa016c0c10716 0xc15e82df0296)) (q (w 0x1b0c368802d0052 0x1b4402f89d10e86 0x1dc00186010e86 0x2c039806b004e) (w 0x9c40d9877c805b 0x9c4e8802d10f2 0x18403b807300d6 0x18043a1869d0016))) (q (q (w 0x2e07e8003001e 0x11845038c3b051d 0xb60ee84d70d6a 0x52c3ba82b10ef5) (w 0x95c10a8b850eca 0x2456980d1005a 0x2e0c59f800f0006 0x1d0c36885ff0836)) (q (w 0x1dc2016c00b0c02 0xc18a8451022e 0x10e400a405f809e 0x17c0c68015809e) (w 0xb430087430da2 0x4741ed8346809f 0x1e7c2238c3500d6 0x3c05e80c9051e)))) (q (q (q (w 0xa742ff804f002a 0x1e7a00ac02d0016 0x5340908bbb040e 0x1e2c3c7404f853a) (w 0x309c22880030ee2 0x18da027cb85009e 0x114442d822b00da 0xbd42e685e3026a)) (q (w 0x1ac5698a59070e 0x32413a828f008a 0xa740e08111017a 0x1de42ff82171136) (w 0x214a02fc003015a 0x19dc3c783ad024a 0x114400186010e86 0x1644294061801e))) (q (q (w 0x1e3c4a283ad10b6 0x1ce444787430cee 0xfc22880030c02 0x2b402f806080b3) (w 0x17fc00a8217009e 0x1d0c33b86d10016 0xb43008737112e 0x18600781c8802b)) (q (w 0x2b402f805901b1 0x23042ef8061009e 0x1b44005801513a2 0x1cdc44b87430cee) (w 0x3092005c02d0c02 0x3f200ac00304a6 0x3c2ea400b8016 0x8b45b9400b8016)))))) (q (q (q (w 0x180441f87450e86 0xc08880d1008a 0xb7c056829d0382 0x18540de8330805b) (w 0x50431b82af055a 0x44400a876e809f 0xe2a02cc0030ef2 0x14202fc00b02b2)) (q (w 0x4b4095844706d6 0xcd432081cf0952 0x42028c315108e 0x28d4001861d024a) (w 0x2744140842301f6 0x87403581210f3e 0x3a40cc829d001e 0x17c2ff80a902b2))) (w 0x118016 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,434216),(2,1491011),(3,81922609545268),(4,1876181),(5,15033237557),(7,255),(8,86321595744309),(9,14631420108),(10,1441221703773888559),(11,8191075032088930549894),(12,119860593524871),(13,127008962437172),(14,139103322218702),(15,12281348129),(16,113945944534679557234941974),(17,2089172),(19,9798992004),(20,93700237342148570045128732),(21,9482765999846660177972),(22,64382052073903503888875549),(23,1072088112990577050584747335684),(25,139104194699489),(26,134154713899141),(27,990909030104014900),(28,933445177628112948916287553567),(29,792345704926346382283815682089),(30,13909844900520179195945),(32,8560117987302747471911),(33,139103792013488),(36,846777893941313576),(37,572010482681421853),(38,13208337187768711176199),(39,345768926617117125415492145347583265718407),(40,4828631340110231103619757591461373926841581575),(41,7674638256168252833927),(42,574460400068223070638363279400),(44,792374717116704111653525028870),(45,139103322087612),(46,574473698805677192465142054952),(49,123705594642472),(51,139103053717710),(52,9195020328),(56,9195003944),(60,1122344),(65,126458065109089),(66,139103322226847),(67,4422080338314117699579800034803847),(68,25691961310803129731907613),(70,140752992346319),(71,970653194309641582399529271342),(72,16912449588),(73,76169041962218979637133365),(74,940942028867070225683328049229),(77,80273543823400),(78,1044962118217040006),(83,1908776),(84,1843413),(87,9335065932170208985184),(92,15503868039),(95,10000425012),(97,87421711704116),(99,959370085729984564),(101,10537312308),(103,10000310324),(104,14295408774),(105,14295408692),(106,169328750534676),(107,959376132037197876),(108,7822122130718134927413),(113,572017632728244265),(121,563007133730643997),(126,1835104),(127,25636626539),(128,574473698252265853157117050920),(129,120960977428639),(130,1013431975707672733),(131,995397782834741403),(133,1004401133798776884),(135,7708083265303965843199796141547573),(136,67),(138,113810124980356),(139,1441185968370737169),(142,1144037465621373086),(146,9371981943266586566697),(153,12349243432),(157,4686035995256873549853),(167,1441220602986995729),(173,1139527817404604564),(176,14295867444),(178,1153060608197230779),(179,2089000),(180,140204712960052),(182,123709689569486),(184,21104029996760720141423190161957830685),(187,13909308957866978517030),(191,9076626847213527859359),(195,87971467526290),(196,90718635196456),(197,125905154768936),(198,10537304209),(199,125905692565556),(203,1026915284114505769),(204,16510623963),(205,15504023777),(208,3991977687542609296293890848450006720660520964),(209,1035927981732978729),(211,14631403719),(218,1040432680737505320),(219,100616522227752),(221,15504023592),(224,876598),(225,819750800901324841),(226,1035927981531652137),(227,1139537160098857056),(230,101717039816745),(233,93089501958333012635713545),(234,959367884894674996),(239,572014331307483165),(241,123709689569425),(242,572014330972119069),(243,127008694010015),(244,8560118009300832780328),(245,12349341736),(246,8560118003803140194344),(247,123709823385759),(248,8560118009300698333224),(249,76170812957720502415564841),(251,1769972931565568044),(256,9371959419221404950654),(257,1695784),(258,1031448024357445815),(260,12483674284),(262,121510330744989),(266,117110270582941),(267,16510451871),(268,12819341489),(269,66800826099900788803485832),(270,16510623948),(272,13909417045358688002089),(273,1062975419294580776),(274,9335083923479846879284),(275,15503859845),(280,1892392),(281,139100905914420),(283,15369773202),(284,116560447152182),(285,1441205211233591313),(286,8412674664944211066910),(287,15503966340),(288,1153060607593136180),(292,14161166473),(293,74356280539203979342659716),(294,12483698833),(295,468404600568012817),(299,139102516600991),(304,11879702568),(305,139103322218695),(307,4686035991408582983709),(309,96723400666630453376049207),(312,12214845494),(316,12282388532),(317,563007132187140144),(318,12013690932),(321,17114636513),(322,1153045214296375456),(325,125904617898024),(327,13355860100),(328,846777896022474804),(329,8560118008750942519336),(330,12483698728),(331,1098979475155214388),(332,1835093),(335,9076897063741529677876),(337,127558852812933),(339,15571148945),(340,100614374064168),(346,101717106917416),(347,12416639028),(348,12416639016),(349,12415565864),(351,38387232159436658054602790),(352,15436071014),(356,1139537164662259740),(358,954848891298807869),(363,1441221702498639889),(366,15301853284),(372,14020097521897116762141),(374,15638241320),(375,4686036005152948191280),(376,139100906020916),(377,126458132217956),(378,4259877945526861834522528969287551932489170950),(379,4686036001306804994089),(380,139100905775156),(381,16912466044),(382,1031427681042202664),(383,1711436586065633325),(384,10604232734),(387,15033417824),(393,10470015004),(396,14228111444),(402,125358553464929),(403,1008927826794635420),(407,140752589652113),(409,7859159753295217606708),(412,16510574751),(431,4612154443370196279316),(436,1026937276964839556),(439,179225630400518),(446,14899863687),(451,130305886830728),(454,127002720911492),(459,1013430876330582176),(460,9003038029852318007348),(461,1098981675520647220),(468,1139536614906896436),(470,11363649242107258052628),(475,855785096552194183),(484,15503581350),(485,828762947488817284),(487,1035949971764207657),(490,1878069769794920477),(495,1013431975707648145),(496,105010340266016),(500,134155922612429),(502,123708749832327),(507,1139511872741154868),(510,4095636603756207259692),(521,7748194942240917650448755074646060),(523,68010194744962026690453637),(527,86871888371745),(532,139103322210464),(536,9002839868166621528125),(537,1107986125593821247),(540,572014330837721117),(546,572025879401398364),(547,1818822),(551,16376307845),(555,1032508491542867359161358131241),(561,122056529313927),(590,127008492921030),(592,1135030266232471708),(626,572025879132864572),(629,314474552821527721053281304636),(646,101167352037428),(661,4686035995256873680925),(665,563007132186959901),(678,123709353812127),(694,139103590686896),(695,139100503121972),(698,995365345026703420),(705,16980549684),(722,9371981943267929989173),(725,107598235323386772274356229),(726,1026944424730042468),(746,17047486590),(757,16443416628),(759,16443547700),(760,9002857885867558862900),(775,1026940575633997924),(796,2287643992258628526100),(798,563017030140674077),(810,113260906135695),(813,4686022485557838610463),(824,2878011867357325082628),(827,3547445),(832,19949305395189564647194628),(833,135252682399796),(834,3350807),(846,3547433),(848,14499618272979467206722),(859,15100706961),(863,15973802213),(864,76775866442592694123528244),(865,3547447),(870,9002857885867223064628),(871,76775866352542144603504798),(872,3547457),(874,8560316187477793742984),(875,954848892909838389),(877,13893140615),(885,120960574963764),(886,9445872500153832145056),(895,1022420481855488052),(897,1022418281489924148),(901,3416421),(902,134698496589876),(903,126459138875433),(905,3383655),(907,10335969332),(908,139103322153012),(909,14295277620),(911,14765695028),(915,101165808377908),(916,135252212572212),(920,125906363392052),(930,57178631569440),(933,123705862897680),(934,572014330502184991),(939,15503990919),(946,138548934582325),(948,1139511871801630772),(956,1387137825308483604),(960,1044961022799028276),(963,15101165703),(976,63473212974265539158703144723340951583),(995,468403501056368657),(1006,76473782561670216627486877),(1055,57178765885472),(1091,1441184869798633501),(1092,4686036001856560750623),(1095,3416445),(1099,3383679),(1102,1843407),(1105,1067469668241670228),(1107,123707407458440),(1112,113260906021007),(1113,91268995678343),(1120,1892562),(1122,123707407442068),(1125,572025879132880958),(1131,127558449938568),(1141,262470492037476332793191841836),(1144,104465887019174),(1152,127557107761288),(1159,16510500999),(1165,572025879535616062),(1168,15101116575),(1175,15369773191),(1188,10738630801),(1192,1396185707164614694),(1234,1720444882952634419),(1238,4686035995257209282592),(1240,14899667091),(1243,101165741351048),(1245,11363649242107862130708),(1253,1720444885033271351),(1254,1013430876397371551),(1256,1892499),(1261,139650795937950),(1263,16510402707),(1271,101166278246535),(1274,1153060607928934560),(1275,1153045213624926367),(1276,140752589545632),(1277,12349341829),(1285,15101190279),(1295,1387190602537803812),(1302,1711437685778513980),(1306,16980385949),(1311,139650191056927),(1312,1135007172124975158),(1314,1135033560404377661),(1316,468407350286606365),(1324,2056390),(1333,15369609380),(1335,108202698242202934377373737),(1342,139103724937380),(1346,208915598639163),(1348,1720444884831576111),(1349,123705862881296),(1350,15503966421),(1353,1441221702901375008),(1355,113945944440104512735600681),(1358,671093523109830709),(1370,1441221708136013856),(1376,623995532539951397781544075412),(1377,1139534415548121233),(1384,14899888311),(1385,14094360711),(1389,1013431426018943123),(1392,1445725307562344510),(1393,13208332683068297371689),(1403,1892574),(1405,8560316187477793636484),(1408,127556637565063),(1409,127557309087877),(1439,16510525638),(1440,4685941420764680347686),(1452,4685896366076239069216),(1454,139103322226908),(1466,1139538264443338916),(1473,16510501071),(1485,12349341831),(1493,1387137825643929620),(1495,16980287693),(1496,139102516822173),(1498,127557107253383),(1500,1098998719897100436),(1501,10738630791),(1506,15100797063),(1508,981889732597473426),(1512,1892565),(1560,1071983719806976166),(1561,140754468741339),(1562,9372053998111913722014),(1566,14899790003)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2746862 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xa3439b889700a1 0xa740e086d100b2 0x1d0c33b82890b7e 0x13b2028c0030c02) (w 0x1304490839702da 0xc544d289ba80bf 0x17343ee87b910de 0x29641c38ad30952)) (q (w 0x24bc3c381cd088e 0xc0358b9b051e 0x164167802702b2 0x225c3bc80ff05ea) (w 0x1d0c39b86d10cee 0x2b400181110c02 0x324013800b008a 0x1df2022c011017a))) (q (q (w 0x9c4077824f00ca 0x5640078003039a 0x2f406480270016 0x18602283010022) (w 0xc12d81430e89 0x9ec13f843280cb 0x14c32a8251049a 0x1df4100807d012e)) (q (w 0x3c17d82e100ca 0xf2c07280450602 0x17fc0cc801902b2 0x9c0058a0b00c2) (w 0x2bc00880bd0192 0x17fc0cc80190922 0x56426c804500c2 0x324013800b1416)))) (q (q (q (w 0x9c5e28011017a 0x2c00880bd0192 0x43c01c87a68023 0x223c33b86c30126) (w 0x1cdc44b80ff0e72 0x1d0c3688765002a 0xe43cd40198c02 0x1b443b280150872)) (q (w 0x81200ac6010e86 0x119c22b823d0332 0x1ee41ea84e50f5a 0x642ff80150efe) (w 0x4400584d90eca 0x1cdc44b80ff0e72 0x3aa00ac0030c02 0xbc5458179143e))) (q (q (w 0x10e418a8789022e 0x1d0c33b86d10222 0x1e9a00cc0030c02 0x73400c877f03ca) (w 0x180439b889701fe 0x16c10e40198006 0x74c028402f8bfe 0x2b401782cf066a)) (q (w 0x45c545875f1292 0x19dc3688439062a 0x5400186010e86 0x5600580110032) (w 0x872017c7c70005 0xa343d8817314d6 0x1d844a480ad075a 0x1dfc16f802f0e96))))) (q (q (q (q (w 0x19dc00c85ff002a 0x2c00186010e86 0xb7c03240158022 0x3cc42e40198626) (w 0x643be86b7005a 0xb7c524882f027e 0x6600783010626 0x57410e865f13e9)) (q (w 0xb7c524882f0bfe 0x1943be800f0602 0xc4c16f801905f6 0x2c00780150602) (w 0x3cc41040158022 0x15c0f280d1105a 0x79c45380eb0052 0x5544908011039a))) (q (q (w 0x1d0c361800b002a 0x169200cc0030c02 0x2d41d6886f06ea 0x1294516879b10b6) (w 0x15340cc805f08ce 0x3c3b280190bfe 0x540aa89210022 0x223c3a186770016)) (q (w 0x6600186010e72 0x28400085c10341 0x3543bc8bab104e 0xb7c0f2802700b2) (w 0x27ec0148057015a 0x7340f388a701d6 0xdac0aa80110222 0x1b4400580151242)))) (q (q (q (w 0x1c4c3a186770d86 0x180439b889701fe 0x92407440018006 0x130456889b102aa) (w 0x23c41f188b08053 0x26c400b8bc90272 0x86c045801c802f 0xc400b841703c6)) (q (w 0x178c01486d701b2 0x15344d88ad10332 0x4400c80010bfe 0x5426081551242) (w 0x2a7407540018016 0x6600181cd04e2 0x22c00e835f05f5 0x105c100821b08ce))) (q (q (w 0x1b5c06c80170062 0xa40cc85e3015a 0x17fc2a689b115a2 0x418982df0032) (w 0x5449081550982 0x6005800f0022 0x2e43082f30105 0xe4c1ed8c350bf6)) (q (w 0x150c0078377088e 0x1ac00185490a96 0x106c05c82f28023 0x5600185490a96) (w 0x1b5c0ac814d0021 0x1ac07780ed002a 0x15240f98878802b 0x89c1c940178006)))))) (q (q (q (q (q (w 0x150c007801706ea 0x20c43040198002 0xd84192885e8053 0x150c01483750722) (w 0xb600185490a96 0x6401685e9089d 0x73407640198002 0x2744005402d8006)) (q (w 0x15242a58073004e 0x224164402f8006 0x5c09e831504b6 0x21e4413877710aa) (w 0x9c4e880eb0f66 0x3c054807700e6 0x5401780030a92 0x400181cd005a))) (q (q (w 0x209c0258794805b 0xe6007886110f2 0x11603989d1004d 0x3ac0aa814d0072) (w 0x542a4802d01da 0xb60008003039a 0xbc01480190719 0x5401680d10a92)) (q (w 0x660008003039a 0x18e2014c2a30719 0x5c0e38795062a 0x15243d98879104e) (w 0x114014404b8006 0x6426c804b0053 0x73400a8543001e 0xb405680010006)))) (q (q (q (w 0xdd448082168033 0x150c4db80390bf6 0xe2025c0030a92 0xc40228027017a) (w 0x5400185490096 0x5c1318428802b 0x540aa892103ce 0x4007802d0032)) (q (w 0x2a00ac003039a 0x2e00185490a96 0x2bdc1c983db1869 0x44017800b06ea) (w 0x2ed2005c543001e 0x1c3a008c54300d6 0x440148017824a 0xc2a1800f043a))) (q (q (w 0x5c00140198bfe 0x1141ba89008007 0x2c10b80110006 0x17fc2a1800f0032) (w 0xda2000c0150002 0x4741f286db0d7e 0x345e8823f186a 0xa2001c3750bf6)) (q (w 0x2ebc0ad400b8eae 0x46254803c801b 0x2e41bd89df004d 0xbc40b240158bf6) (w 0x104c4e540178002 0x663028a93156a 0x1bac014ca410ae9 0xb6000861f04e2))))) (q (q (q (q (w 0x7a40f68219076d 0xbe00081b7056a 0x832018c4af0cb5 0x106c01b80c3022a) (w 0x415d40378002 0x15405f80268073 0x8cc178803f04c2 0x2dd411186ff0e06)) (q (w 0x4176818b0af6 0x27bc081815e807b 0x4040098b01052a 0x29ac02e81f103da) (w 0x62c10181bb00f2 0x1364000828b05da 0x9c0388100807f 0xa2c250803e808b))) (q (q (w 0xf400084d90012 0x44465403d8072 0x4618785490c02 0x1e0410b8003004d) (w 0x13e42fd83e913a2 0xfe00085570bde 0xc3c2a481a5057d 0x14642e88550097)) (q (w 0x142029c30f0441 0x136401f800908a2 0x1b8a01fc0090472 0x1341b780df0d0a) (w 0xa942c7852504ee 0x6940718a9712a2 0xc3c38987430d86 0xfc01e404d8e6e)))) (q (q (q (w 0x8ca01ec0090046 0x11437f80690526 0xa5c1768a7d16ea 0xfe000818b0bde) (w 0xea414580110121 0x15600080090632 0x11e435086f708a5 0xbbc295858f08da)) (q (w 0x1a416681f104a2 0xfc14b80450122 0x17bc0c582ed0576 0xc3c28f8857000a) (w 0x214402a878f0632 0xfe0008009007a 0x1524187853302e1 0x15c019809080af))) (q (q (w 0x1e3c01f80e30b1a 0x215c002831900aa 0x4004803d10a2 0x140cd8854800b) (w 0x1601e800910a2 0x2fa01fc0010521 0x406740558002 0x166000827c80af)) (q (w 0x17aa02fc0010b05 0x42f740618002 0x1b6000827880cb 0x63a037c00105e1) (w 0x417c40718002 0x1d600085f080e7 0x30a03dc0010465 0x4386407d8002))))))) (q (q (q (q (q (q (w 0x20600086cc80ff 0xe62041c0010e2d 0x438d40898002 0x24e000871e8117) (w 0x35a04bc0010e4d 0x439440998002 0x2860008730813f 0x1b02051c0010add)) (q (w 0x43b440a58002 0x2b600082408157 0x34a057c0010449 0x400d40b18002) (w 0x2ce000850c8037 0x752048c0010121 0x419940b58002 0x2ee00080c6816f))) (q (q (w 0x1a05ec0010e31 0x415b40078002 0x30600080ca817f 0x62a061c00107ed) (w 0x41cd40c58002 0x3260008188818f 0xa5a00fc001003d 0x417e40cb8002)) (q (w 0x1260008048819b 0xa7a031c00100c5 0x415440cf8002 0x34e000816881a3) (w 0x582015c0010055 0x434140d58002 0x6000810a81af 0x16402a80af0411)))) (q (q (q (w 0xcc11b8017048a 0x3f400bc65f0ada 0x1660488033807a 0x1a402e88d701f9) (w 0x19401c80cb008a 0xbb4062851f007a 0x17601e80fc808b 0x634180824f0ef9)) (q (w 0x2522034c05500fa 0x53c524877d0e96 0x12c034879d05ce 0x18043a186d100aa) (w 0x17414182370a92 0x9a022c059008a 0x1665cd89fb012e 0x5c048406982aa))) (q (q (w 0xe40658236812f 0xff2057c065018a 0x232c48d82d505ca 0x2b8408b40d989d6) (w 0x1ecc27687770952 0x56403e8adb031a 0x1dda06fc89d00aa 0x26b412d813d1292)) (q (w 0x1e54522847704ce 0x102411b805501be 0xc3c302861f0336 0x11402e8097015e) (w 0x66c1604005800a 0x1602e8045000a 0x9c24081a71605 0x10245e281ef020a))))) (q (q (q (q (w 0x54403e84c10aae 0xf40578822808b 0xb5c3b5405d800a 0x154022818d0f4e) (w 0x18043a186d1046e 0x1740cd88270a92 0x116002803d1046 0xcc0488a4105d1)) (q (w 0x1ce444780450f12 0x66c41385490c02 0x208c02e80091042 0x20ba019c03d000a) (w 0x2400280330046 0xce1678a48800b 0xba01ec0c11189 0x32c013402f85da))) (q (q (w 0xae406280650142 0x334062802f000a 0xc9c61a402f800a 0x1d4038817f009e) (w 0x27c013824b00f6 0x28405f80a3019e 0x142ff806d00ca 0x228c00b80d30012)) (q (w 0x5e004885b09fa 0x2fc06b843107c1 0x17fc00f806d00ca 0x21540178549002e) (w 0xa64002801b0012 0x8dc05f80ce8013 0x2400285ff00ca 0x68c0fc8086800b)))) (q (q (q (w 0x1ac459815f038a 0x65c05d40099776 0x20c08381fd058a 0x2200bc0050126) (w 0x5c013837d07ce 0x354058808b07ea 0x24c24180670013 0x24c1018066802f)) (q (w 0x12bc17b4017802e 0x1e9a00dc63b147e 0x222200dc01b0022 0x209c3d9854b095e) (w 0x6e002801b10d6 0x24400d85fb1705 0xe420d8499041a 0x22c00a402f8126))) (q (q (w 0x120c01c841b0012 0x2a32004c09300ce 0x244560801b08b6 0x24c01c802f0012) (w 0x2620d80610162 0x832017c11901e1 0x10c2022c0930406 0xc4045828f187a)) (q (w 0x1dfa027c60500c2 0x119c02787a70276 0x2ee422d80830126 0x106c030841f1582) (w 0xba027c0930162 0x2e400a80b7016a 0x106c10680450036 0x24402780930162)))))) (q (q (q (q (q (w 0x16d4126815e8037 0x1bc31680f107b6 0xac05b80b5093a 0x2e400a859906f6) (w 0x2ec403380170bf6 0x106c05880930036 0xe32004c0fd0012 0x1e442a80490006)) (q (w 0x152c2a282cf0072 0x18ec30288cb0062 0x1eb4257814510a6 0xa9a00ac00510a2) (w 0x93c02887710aa2 0x5e00288530a96 0xc3c3a680411681 0x27403d803e8037))) (q (q (w 0x215400181b5000e 0x1e4053801b0a8a 0x5442d80170072 0x1eb41878145095e) (w 0x2442988511042 0x1e52001c0050c76 0x106c04588c1006e 0x181431e80390022)) (q (w 0x32004c30f0122 0x26004800d8162 0x35410b85d70111 0x5e00280610162) (w 0xd407440098012 0x244016814d006e 0x5c01c854b001a 0x106c00488250162)))) (q (q (q (w 0x2402004c00500c2 0x85c1ba855100ee 0x1b4442a803b0bf6 0x152c3008743009a) (w 0x1441088530246 0x1b541bb8006801b 0xe403c80a701da 0x26c0734007800a)) (q (w 0x1f4060814d0192 0x1a00bc0390156 0x4ca004c009001a 0x24001400d8162) (w 0x1b3c4d8400381fa 0x2b4c05880270876 0x18ec03085ff0116 0x2040cb40098836))) (q (q (w 0x54003807f00ea 0x2fc3d6831500da 0x35c04f82090586 0x35c4ed80050bfe) (w 0x2600485ff0c76 0x85448780991581 0x17fc19c8b3f04ae 0x16200ac41b00c2)) (q (w 0x1b4411d877102a6 0x1c2a586010e86 0x17fc05f80d70606 0x2400a800510a6) (w 0x2bea001c0fd0006 0xe402480c7051e 0x1e053800500f2 0x2603e80c1030d))))) (q (q (q (q (w 0x15402b828f0da9 0x14053807901da 0xe14c8002802b 0x9a004c14d0011) (w 0x1e4076805500ae 0x2ca00dc0d10572 0x2fc04f8af7079e 0xe4006402b8bfe)) (q (w 0x1b44135860e801b 0x18043a18203014e 0xc32f8c330096 0x98403d402d800a) (w 0x150c3878043000e 0x17c00180bd005a 0x2d62003c0050a3e 0x4f41e482cf033a))) (q (q (w 0x13d4056805b0952 0x23400e860f16ba 0xc32f8c330b5a 0x14003886b000a) (w 0x16c1f68026800f 0x27c052807b00ae 0x17c31d80bf019e 0x2094016c5ff0006)) (q (w 0x1e002886f000e 0x5601c80a90029 0xbe00180070022 0x21ac005c5510015) (w 0x14001802f0063 0xac25482f6805f 0x17fc06b83030036 0x209400380030062)))) (q (q (q (w 0x252003c005005e 0x408f402f8a8a 0x30c060815916ba 0xe4249801700e6) (w 0x4c50580268003 0x17c02d8049018e 0x5e32f8c330072 0x27e43af801d1585)) (q (w 0x221c41f813d0286 0x1b4432f8017059e 0x9e00086010e86 0x7aa00ac0150005) (w 0xa12018c03902aa 0x10a01ac65f1866 0x150c00b807b04c2 0xb3c3768034806f))) (q (q (w 0xb243bb8a4902ba 0xcc3af403b8cbe 0x74009832f00b6 0x30cc08b803b011a) (w 0x27da00eca350cbe 0x102400587b302aa 0x1d0c368865f003a 0xc3c00180530c02)) (q (w 0x54003854b0c02 0xb3c0ef401d8122 0x5c01b87890f4e 0xc0188001005a) (w 0x57402d80348003 0x4fc41f876b059e 0x1d0c3688315022e 0x28d401687890c02)))))))) (q (q (q (q (q (w 0x130404240178006 0xc01680170f4e 0x7400080070a96 0xbc47540018122) (w 0x2a241eb84b101b2 0xc543a6891b1196 0x2ad439b88970e16 0x223c17f87430da2)) (q (w 0x1c30286010e72 0x940238680802f 0x4ac0ed81d712a2 0x640108253033e) (w 0xc3c00889cb01b2 0x1a7436186d10222 0x1ce444782ff0e86 0x225c07f80010c0a))) (q (q (w 0x1c2a586010e6e 0xdec0e18c308023 0x1e8447588270452 0x111454280130ae6) (w 0x118c27684670902 0x1dac060840f07be 0x163425483d70962 0x232c545801f0f12)) (q (w 0x45c00b85331236 0x225c3a186d1062a 0x1ce444782ff0e6e 0x1c302854b0c02) (w 0x2401440138006 0x55430f8409139a 0xf3a001c7a70006 0x232c06c84a90a3e)))) (q (q (q (w 0x35c04f82af0606 0x7c2ff80bf1526 0x18043a186d100da 0xa004c0070a96) (w 0x44400880090026 0x1cdc44b80ff0002 0x1c00a854b0c02 0x400282dc8003)) (q (w 0x24401382988007 0x9c418680030a8a 0x1e000800d0632 0x1c3dd80310531) (w 0x400683190046 0x26000808e800f 0x400684510631 0x29240348300801b))) (q (q (w 0xe4031831305ce 0x9c400683070002 0x400180070a8a 0x1e0fb80088007) (w 0x21e2001c01b0005 0x59c00080030462 0x3c00085d48007 0x3600083188013)) (q (w 0x1e1858305000d 0x34007c0a90011 0x36c06e8670801b 0x1c49082a50f76) (w 0x29bc2d5817706d6 0x21e427b8ae3034a 0x21c4426887f0016 0x1ce438587430d86))))) (q (q (w 0xc00087370e26 0x18041388005001a 0xc00088710a96 0x14cc4414007800a) (w 0x4438854b00b6 0xcc416180050006 0xac10e84c10f76 0x17fc06b8303013e)) (q (w 0x405f803d0626 0x8c00480070006 0x1e 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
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
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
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
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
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
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2746862 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4029,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1065 85),(R u100 Z2050 100),(R (R u60 (R (R (R Z3074 u28 28) u58 58) u59 59) 60) u64 64)⟩,⟨⟨(R Z298 u69 69),Z4161,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u121 Z1277 121),Z2359,Z3424⟩,⟨Z657,(R Z1550 u96 96),Z2548,Z3756⟩,⟨Z903,(R u107 Z1811 107),(R u120 Z2793 120),Z3941⟩⟩,⟨⟨⟨Z35,Z4054,Z35,Z35⟩,(R u85 Z1108 85),(R u121 (R u107 Z2102 107) 121),Z3166⟩,⟨Z406,(R (R Z1364 u28 28) u59 59),Z2378,Z3519⟩,⟨Z723,Z1591,Z2598,Z3817⟩,⟨Z943,(R u101 Z1891 101),Z2858,Z3962⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4091,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1157 85),(R u107 Z2207 107),(R (R Z3234 u59 59) u64 64)⟩,⟨(R u76 Z489 76),Z1470,(R u107 Z2415 107),Z3575⟩,⟨Z781,(R u37 (R u1 Z1666 1) 37),Z2646,Z3863⟩,⟨Z982,(R u101 Z1936 101),(R u57 Z2927 57),Z3983⟩⟩,⟨⟨⟨Z141,Z4134,Z141,Z141⟩,(R u120 Z1215 120),(R u101 Z2317 101),(R (R Z3313 u96 96) u124 124)⟩,⟨(R u76 Z602 76),(R u32 Z1513 32),Z2464,Z3649⟩,⟨Z830,(R u100 Z1754 100),(R u37 (R u21 Z2710 21) 37),Z3897⟩,⟨Z1020,(R u101 Z1996 101),(R u121 Z2943 121),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4036,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u120 (R u100 Z2054 100) 120),(R u57 Z3112 57)⟩,⟨Z334,(R (R Z1311 u28 28) u58 58),Z2366,Z3467⟩,⟨(R Z669 u69 69),(R u32 Z1557 32),(R Z2563 u58 58),Z3775⟩,⟨Z923,(R u100 Z1854 100),Z2797,Z3945⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4059,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1129,(R u44 Z2118 44),(R (R Z3184 u58 58) u64 64)⟩,⟨(R u65 Z450 65),(R Z1388 u75 75),Z2382,Z3540⟩,⟨Z730,Z1597,(R Z2616 u59 59),Z3825⟩,⟨Z954,(R u101 Z1896 101),(R u120 Z2901 120),Z3967⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4099,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1167 85),(R (R u107 (R Z2219 u75 75) 107) u108 108),Z3247⟩,⟨(R u76 Z496 76),(R u85 Z1488 85),(R u107 Z2420 107),Z3614⟩,⟨(R u32 Z793 32),(R u101 (R u65 Z1692 65) 101),(R u60 Z2656 60),Z3873⟩,⟨Z986,(R u101 Z1940 101),(R u121 Z2931 121),Z3989⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4140,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u120 Z1227 120),Z2332,Z3321⟩,⟨(R (R u76 (R Z613 u75 75) 76) u108 108),Z1517,Z2477,Z3665⟩,⟨(R u21 (R u1 Z849 1) 21),Z1763,(R u101 (R u85 Z2736 85) 101),Z3901⟩,⟨Z1037,(R u101 Z2000 101),(R u121 Z2978 121),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4042,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1081 21),Z2064,(R u121 Z3132 121)⟩,⟨(R Z350 u69 69),Z1335,Z2370,Z3500⟩,⟨Z701,(R u32 Z1561 32),Z2587,Z3783⟩,⟨Z929,(R (R u100 Z1868 100) u108 108),Z2824,Z3952⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4081,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1133 21),Z2152,Z3206⟩,⟨Z469,(R Z1392 u75 75),Z2398,Z3563⟩,⟨Z760,(R Z1603 u96 96),Z2627,Z3837⟩,⟨Z967,Z1905,(R u120 Z2907 120),Z3973⟩⟩,⟨⟨⟨Z113,Z4115,Z113,Z113⟩,Z1182,(R u60 (R u44 Z2235 44) 60),Z3260⟩,⟨(R u76 Z500 76),(R u32 Z1501 32),(R u107 Z2426 107),Z3619⟩,⟨Z807,Z1712,(R u120 (R u100 Z2679 100) 120),Z3878⟩,⟨Z993,(R u37 Z1961 37),(R u121 Z2935 121),Z3995⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4147,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u57 Z1242 57),Z2342,Z3327⟩,⟨(R (R u76 Z617 76) u108 108),Z1533,Z2485,Z3703⟩,⟨(R u85 (R u65 Z875 65) 85),(R u107 (R u100 Z1796 100) 107),Z2753,Z3907⟩,⟨Z1041,Z2026,(R u121 Z2982 121),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4048,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1104 85),(R Z2086 u43 43),(R u121 Z3144 121)⟩,⟨Z402,Z1339,Z2374,Z3509⟩,⟨Z713,Z1569,Z2591,Z3789⟩,⟨Z933,(R u37 Z1878 37),(R u120 Z2838 120),Z3956⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4087,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1143 21),(R Z2165 u108 108),Z3210⟩,⟨(R Z480 u12 12),(R u76 Z1428 76),Z2411,Z3569⟩,⟨(R Z775 u75 75),(R (R u32 Z1630 32) u64 64),Z2642,Z3859⟩,⟨Z971,(R u37 Z1913 37),(R u120 Z2911 120),Z3979⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4119,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u32 Z1196 32),Z2299,(R u120 Z3292 120)⟩,⟨Z510,Z1507,Z2435,Z3639⟩,⟨(R u76 Z816 76),(R u100 Z1750 100),(R u120 Z2686 120),Z3882⟩,⟨(R Z1013 u28 28),(R u101 Z1985 101),(R u121 Z2939 121),Z4001⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),Z4153,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,(R u121 Z1265 121),Z2349,Z3341⟩,⟨Z648,Z1545,(R u121 Z2516 121),Z3730⟩,⟨Z897,(R u100 Z1801 100),(R Z2777 u56 56),Z3913⟩,⟨(R u85 Z1060 85),Z2046,(R u121 Z3038 121),Z4025⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4032,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1068 85),(R u120 Z2051 120),Z3105⟩,⟨⟨Z309,Z4167,Z309,Z309⟩,(R u121 Z1280 121),Z2361,Z3427⟩,⟨Z660,Z1553,Z2554,Z3759⟩,⟨Z906,(R u100 Z1845 100),(R u120 Z2794 120),Z3942⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4056,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1109 85),(R u121 (R u107 Z2106 107) 121),(R (R Z3179 u58 58) u64 64)⟩,⟨(R u1 Z408 1),(R (R Z1365 u28 28) u59 59),Z2379,Z3521⟩,⟨Z724,Z1592,Z2601,Z3818⟩,⟨Z944,(R u101 Z1892 101),(R u120 Z2886 120),Z3963⟩⟩,⟨⟨⟨Z87,Z4092,Z87,Z87⟩,(R u85 Z1158 85),(R u107 Z2213 107),(R (R Z3236 u59 59) u64 64)⟩,⟨Z491,(R u85 Z1475 85),Z2416,Z3579⟩,⟨(R u32 Z785 32),(R u37 (R u1 Z1672 1) 37),Z2647,Z3864⟩,⟨Z983,(R u101 Z1937 101),(R u57 Z2928 57),Z3984⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4135,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R u120 Z1218 120),(R u101 Z2320 101),Z3317⟩,⟨(R u76 Z603 76),(R u32 Z1514 32),Z2471,Z3651⟩,⟨(R u21 (R u1 Z836 1) 21),Z1755,(R u37 (R u21 Z2716 21) 37),Z3898⟩,⟨Z1021,(R u101 Z1997 101),(R u121 Z2944 121),Z4007⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4037,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1077 21),(R u100 Z2055 100),(R u57 Z3117 57)⟩,⟨Z335,(R (R Z1312 u28 28) u58 58),Z2367,Z3488⟩,⟨(R Z670 u69 69),(R u32 Z1558 32),(R Z2565 u58 58),Z3776⟩,⟨Z924,(R u100 Z1860 100),Z2804,Z3947⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4060,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1130 21),(R u44 Z2121 44),Z3200⟩,⟨(R Z455 u75 75),Z1389,Z2385,Z3545⟩,⟨Z731,Z1598,(R Z2618 u59 59),Z3830⟩,⟨Z956,(R u101 Z1898 101),(R u120 Z2903 120),Z3968⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4100,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1168 85),(R (R u107 (R Z2220 u75 75) 107) u108 108),Z3257⟩,⟨(R u76 Z497 76),(R u85 Z1490 85),(R u107 Z2421 107),Z3615⟩,⟨(R u32 Z797 32),(R u101 (R u65 Z1698 65) 101),(R u60 Z2662 60),Z3874⟩,⟨Z988,(R u101 Z1941 101),(R u121 Z2932 121),Z3990⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z4141,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,(R Z1229 u96 96),Z2335,Z3322⟩,⟨(R (R u76 (R Z614 u75 75) 76) u108 108),Z1518,(R Z2482 u108 108),Z3666⟩,⟨(R u85 (R u65 Z862 65) 85),Z1765,(R u101 (R u85 Z2742 85) 101),Z3902⟩,⟨Z1038,Z2009,(R u121 Z2979 121),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4043,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1083 21),(R u57 Z2070 57),(R u121 Z3137 121)⟩,⟨(R Z352 u69 69),Z1336,Z2371,Z3501⟩,⟨Z704,(R u32 Z1562 32),Z2588,Z3784⟩,⟨Z930,(R (R u100 Z1869 100) u108 108),(R Z2829 u56 56),Z3953⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4082,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1140 21),Z2160,Z3207⟩,⟨Z476,(R Z1393 u75 75),Z2402,Z3564⟩,⟨Z770,(R u32 (R Z1627 u28 28) 32),Z2630,Z3841⟩,⟨Z968,(R u37 Z1908 37),(R u120 Z2908 120),Z3974⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4116,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u32 Z1187 32),(R u44 (R (R (R Z2245 u12 12) u36 36) u43 43) 44),Z3261⟩,⟨(R u76 Z501 76),(R u32 Z1503 32),(R u107 Z2427 107),Z3620⟩,⟨(R u76 Z808 76),Z1732,(R u120 Z2680 120),Z3879⟩,⟨Z1001,(R u37 Z1969 37),(R u121 Z2936 121),Z3996⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z4148,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,(R u57 Z1245 57),Z2345,Z3328⟩,⟨Z618,Z1536,(R Z2486 u108 108),Z3708⟩,⟨Z883,(R u100 Z1797 100),Z2770,Z3909⟩,⟨(R u21 Z1044 21),(R u100 Z2042 100),(R Z2998 u124 124),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4049,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1105 85),(R u121 (R u107 Z2093 107) 121),(R u121 Z3150 121)⟩,⟨Z403,Z1340,Z2375,Z3512⟩,⟨Z715,Z1570,Z2592,Z3792⟩,⟨Z934,(R u37 (R Z1888 u5 5) 37),(R u120 Z2839 120),Z3959⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4088,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1144 21),(R Z2166 u108 108),Z3211⟩,⟨(R Z481 u12 12),(R u76 Z1434 76),Z2412,Z3570⟩,⟨(R Z776 u75 75),(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2643,Z3860⟩,⟨Z972,(R u101 Z1932 101),(R u57 Z2923 57),Z3980⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4122,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u32 Z1199 32),(R u101 Z2304 101),Z3293⟩,⟨Z524,Z1510,(R u44 Z2436 44),Z3641⟩,⟨Z818,(R u100 Z1751 100),(R u100 Z2689 100),Z3883⟩,⟨(R Z1014 u28 28),(R u101 Z1986 101),(R u121 Z2940 121),Z4002⟩⟩,⟨⟨⟨Z286,Z4158,Z286,Z286⟩,(R u121 Z1268 121),Z2351,Z3349⟩,⟨Z650,Z1546,Z2537,Z3735⟩,⟨Z898,(R u107 Z1808 107),(R u120 Z2790 120),Z3916⟩,⟨(R u85 Z1061 85),(R u120 Z2047 120),(R u121 (R u107 Z3039 107) 121),Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4033,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1069 85),Z2052,(R u57 Z3106 57)⟩,⟨Z331,Z1288,Z2362,Z3430⟩,⟨(R Z666 u69 69),(R u32 Z1554 32),Z2560,Z3762⟩,⟨Z920,(R u100 Z1848 100),(R u120 Z2795 120),Z3943⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4057,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1111 85),(R u121 Z2109 121),(R (R Z3180 u58 58) u64 64)⟩,⟨(R u1 Z415 1),(R (R Z1366 u28 28) u59 59),Z2380,Z3524⟩,⟨Z725,Z1595,Z2606,Z3820⟩,⟨Z945,(R u101 Z1894 101),(R u120 Z2888 120),Z3964⟩⟩,⟨⟨⟨Z88,Z4093,Z88,Z88⟩,(R u85 Z1159 85),(R (R u107 Z2217 107) u108 108),(R Z3237 u59 59)⟩,⟨Z492,(R u85 Z1481 85),Z2417,Z3589⟩,⟨(R u32 Z787 32),(R u37 (R u1 Z1677 1) 37),(R u60 Z2649 60),Z3866⟩,⟨Z984,(R u101 Z1938 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3985⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4136,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u120 Z1221 120),Z2325,Z3318⟩,⟨(R u76 Z605 76),(R u32 Z1515 32),Z2475,Z3661⟩,⟨(R u21 (R u1 Z842 1) 21),Z1757,(R u37 (R u21 Z2719 21) 37),Z3899⟩,⟨Z1022,(R u101 Z1998 101),(R u121 Z2945 121),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4039,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1078 21),(R u120 (R u100 Z2056 100) 120),(R u57 Z3118 57)⟩,⟨(R Z347 u69 69),(R (R Z1314 u28 28) u58 58),Z2368,Z3491⟩,⟨Z671,(R u32 Z1559 32),Z2579,Z3778⟩,⟨Z925,(R (R u100 Z1865 100) u108 108),Z2806,Z3948⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4063,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1131 21),(R u44 Z2130 44),Z3204⟩,⟨Z459,(R Z1390 u75 75),Z2390,Z3546⟩,⟨Z733,(R Z1600 u96 96),(R Z2619 u59 59),Z3833⟩,⟨Z957,(R u101 Z1901 101),(R u120 Z2904 120),Z3970⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4101,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1169 85),(R (R u107 (R Z2221 u75 75) 107) u108 108),Z3258⟩,⟨(R u76 Z498 76),(R u85 Z1493 85),Z2424,Z3616⟩,⟨(R u76 Z804 76),(R u101 (R u65 Z1703 65) 101),(R u120 Z2674 120),Z3875⟩,⟨Z989,Z1957,(R u121 Z2933 121),Z3991⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4143,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1235,Z2339,Z3323⟩,⟨(R (R u76 (R Z615 u75 75) 76) u108 108),Z1519,(R Z2483 u108 108),Z3668⟩,⟨(R u85 (R u65 Z868 65) 85),Z1784,(R u101 (R u85 Z2745 85) 101),Z3904⟩,⟨Z1039,Z2011,(R u121 Z2980 121),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4044,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1085 21),(R u57 Z2074 57),(R u121 Z3138 121)⟩,⟨Z384,Z1337,Z2372,Z3505⟩,⟨Z705,(R u32 Z1563 32),Z2589,Z3786⟩,⟨Z931,(R (R u100 Z1870 100) u108 108),(R Z2830 u56 56),Z3954⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4085,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1141 21),Z2161,Z3208⟩,⟨Z478,Z1422,(R Z2404 u43 43),Z3566⟩,⟨(R Z772 u75 75),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2639,Z3854⟩,⟨Z969,(R u37 Z1910 37),(R u120 Z2909 120),Z3975⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4117,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u32 Z1190 32),(R u37 Z2278 37),Z3262⟩,⟨Z504,(R u32 Z1504 32),Z2428,Z3632⟩,⟨(R u76 Z810 76),(R Z1734 u36 36),(R u100 Z2683 100),Z3880⟩,⟨(R Z1010 u28 28),(R u37 Z1970 37),(R u121 Z2937 121),Z3999⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4149,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u57 Z1248 57),Z2346,Z3331⟩,⟨(R Z643 u5 5),Z1543,(R Z2487 u108 108),Z3713⟩,⟨Z894,(R u107 (R u100 Z1799 100) 107),Z2771,Z3910⟩,⟨(R u21 Z1049 21),(R u120 (R u100 Z2043 100) 120),(R u121 Z3036 121),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4051,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1106 85),(R u121 Z2096 121),Z3155⟩,⟨Z404,Z1341,Z2376,Z3515⟩,⟨Z719,Z1571,Z2593,Z3810⟩,⟨Z936,(R u101 Z1889 101),(R u120 Z2840 120),Z3960⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4089,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1154,(R Z2167 u108 108),(R (R Z3232 u59 59) u64 64)⟩,⟨(R u76 Z486 76),(R (R Z1442 u96 96) u124 124),(R u107 Z2413 107),Z3572⟩,⟨Z777,(R (R u32 (R Z1632 u28 28) 32) u64 64),Z2644,Z3861⟩,⟨Z979,(R u101 Z1933 101),(R u57 Z2924 57),Z3981⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4123,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1205 u56 56),(R u101 Z2311 101),(R u120 Z3298 120)⟩,⟨Z529,(R u32 Z1511 32),(R u44 Z2448 44),Z3642⟩,⟨(R u76 Z821 76),(R u100 Z1752 100),(R u120 (R u100 Z2692 100) 120),Z3886⟩,⟨(R Z1015 u28 28),(R u101 Z1987 101),(R u121 Z2941 121),Z4003⟩⟩,⟨⟨⟨Z288,Z4159,Z288,Z288⟩,(R u121 Z1271 121),Z2356,Z3351⟩,⟨Z651,(R Z1547 u96 96),Z2541,Z3742⟩,⟨Z899,(R u107 Z1809 107),(R u120 Z2791 120),Z3917⟩,⟨(R u85 Z1062 85),(R u100 Z2048 100),(R u121 Z3040 121),Z4027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4034,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1073 85),(R u120 Z2053 120),(R u57 Z3111 57)⟩,⟨Z333,(R (R Z1310 u28 28) u58 58),Z2365,Z3445⟩,⟨(R Z668 u69 69),(R u32 Z1556 32),(R Z2562 u58 58),Z3763⟩,⟨Z922,(R u100 Z1851 100),Z2796,Z3944⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4058,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1112 85),Z2117,(R (R Z3181 u58 58) u64 64)⟩,⟨(R u65 Z437 65),Z1369,Z2381,Z3525⟩,⟨Z728,Z1596,(R Z2615 u59 59),Z3823⟩,⟨Z946,(R u101 Z1895 101),(R u120 Z2899 120),Z3965⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4094,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1166 85),(R (R u107 (R Z2218 u75 75) 107) u108 108),Z3245⟩,⟨Z495,(R u85 Z1487 85),Z2418,Z3596⟩,⟨(R u32 Z791 32),(R u37 (R u1 Z1678 1) 37),Z2651,Z3868⟩,⟨Z985,(R u101 Z1939 101),(R u121 Z2930 121),Z3986⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4139,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u120 Z1224 120),Z2329,Z3319⟩,⟨(R u76 (R Z612 u75 75) 76),(R u32 Z1516 32),Z2476,Z3663⟩,⟨(R u21 (R u1 Z847 1) 21),Z1758,(R u37 (R u21 Z2720 21) 37),Z3900⟩,⟨Z1033,(R u101 Z1999 101),(R u121 Z2977 121),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4041,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1080 21),(R u120 Z2057 120),(R u57 Z3124 57)⟩,⟨(R Z349 u69 69),Z1328,Z2369,Z3495⟩,⟨Z684,(R u32 Z1560 32),Z2586,Z3780⟩,⟨Z927,(R (R u100 Z1866 100) u108 108),Z2823,Z3950⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4064,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1132 21),(R Z2142 u58 58),Z3205⟩,⟨Z465,(R Z1391 u75 75),Z2392,Z3547⟩,⟨Z748,(R Z1601 u96 96),(R Z2620 u59 59),Z3835⟩,⟨Z959,(R u101 (R Z1904 u69 69) 101),(R u120 Z2906 120),Z3972⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4102,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1170 85),(R u107 (R Z2222 u75 75) 107),Z3259⟩,⟨(R u76 Z499 76),Z1500,(R u107 Z2425 107),Z3618⟩,⟨Z805,(R u101 (R u65 Z1704 65) 101),(R u100 Z2676 100),Z3876⟩,⟨Z990,Z1958,(R u121 Z2934 121),Z3992⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4146,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u57 Z1239 57),Z2341,Z3325⟩,⟨(R (R u76 (R Z616 u75 75) 76) u108 108),Z1532,(R Z2484 u108 108),Z3670⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R Z1787 u36 36) u43 43),(R u101 (R u85 Z2746 85) 101),Z3905⟩,⟨Z1040,Z2020,(R u121 Z2981 121),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4045,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1103 85),(R u57 Z2083 57),(R u121 Z3143 121)⟩,⟨Z401,Z1338,Z2373,Z3508⟩,⟨Z712,Z1565,Z2590,Z3787⟩,⟨Z932,(R u37 Z1874 37),(R u120 Z2837 120),Z3955⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4086,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1142 21),(R Z2164 u108 108),Z3209⟩,⟨Z479,(R u76 Z1423 76),(R u107 Z2409 107),Z3568⟩,⟨(R Z773 u75 75),(R (R u32 (R Z1629 u28 28) 32) u64 64),Z2641,Z3858⟩,⟨Z970,(R u37 Z1911 37),(R u120 Z2910 120),Z3976⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4118,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u32 Z1193 32),(R u37 Z2281 37),Z3263⟩,⟨Z505,Z1506,Z2432,Z3635⟩,⟨(R u76 Z814 76),(R u100 Z1749 100),(R u120 (R u100 Z2685 100) 120),Z3881⟩,⟨(R Z1011 u28 28),(R u37 Z1972 37),(R u121 Z2938 121),Z4000⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z4152,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,(R u57 Z1251 57),Z2348,Z3339⟩,⟨Z645,Z1544,(R u57 Z2490 57),Z3726⟩,⟨Z896,(R u107 (R u100 Z1800 100) 107),(R Z2776 u56 56),Z3911⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u120 Z2045 120),(R u121 (R u107 Z3037 107) 121),Z4023⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4052,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1107 85),(R u121 Z2100 121),Z3158⟩,⟨Z405,(R (R Z1363 u28 28) u59 59),Z2377,Z3517⟩,⟨Z720,Z1572,Z2594,Z3816⟩,⟨Z941,(R u101 Z1890 101),(R u120 Z2841 120),Z3961⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4090,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1156 85),(R Z2169 u108 108),(R (R Z3233 u59 59) u64 64)⟩,⟨(R u76 Z488 76),(R u21 Z1449 21),(R u107 Z2414 107),Z3574⟩,⟨(R u32 Z780 32),Z1659,Z2645,Z3862⟩,⟨Z980,(R u101 Z1934 101),(R u57 Z2925 57),Z3982⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4133,(R Z139 u75 75),(R Z139 u75 75)⟩,Z1214,(R u101 Z2313 101),(R u120 Z3304 120)⟩,⟨(R (R Z534 u12 12) u43 43),(R u32 Z1512 32),(R Z2459 u64 64),Z3644⟩,⟨(R Z827 u96 96),(R u100 Z1753 100),Z2700,Z3896⟩,⟨Z1019,(R u101 Z1995 101),(R u121 Z2942 121),Z4004⟩⟩,⟨⟨⟨Z291,Z4160,Z291,Z291⟩,(R u121 Z1274 121),Z2358,Z3412⟩,⟨Z654,(R Z1548 u96 96),Z2545,Z3752⟩,⟨Z901,Z1810,(R u120 Z2792 120),Z3940⟩,⟨(R u85 Z1064 85),(R u120 (R u100 Z2049 100) 120),(R u121 (R u107 Z3041 107) 121),Z4028⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
