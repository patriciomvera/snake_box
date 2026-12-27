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
private def s2746862 : Store4 := (node (node (node (node (node (lf 1106053) (lf 139103322218653) (lf 1106053) (lf 1106053)) (node (lf 1008894837821505680) (lf 16040960209) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 104465887019174) (lf 123155772080156) (lf 104465887019174) (lf 104465887019174)) (lf 1053962173398220994)) (node (node (lf 1122439) (lf 123710025212065) (lf 1122439) (lf 1122439)) (node (lf 8486285992611741450374) (lf 16980549861) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1135011022429847708) (lf 14362673192) (lf 1135011022429847708) (lf 1135011022429847708)) (lf 123709085573265)) (node (node (lf 1220629) (lf 1071984270166999238) (lf 1220629) (lf 1220629)) (node (lf 12819243183) (lf 9445872513900345131196) (lf 12819243183) (lf 12819243183)) (node (lf 1859779) (lf 2080963) (lf 1859779) (lf 1859779)) (lf 14698569875)) (node (node (lf 102814874558611) (lf 1941613) (lf 102814874558611) (lf 102814874558611)) (node (lf 12550856883) (lf 3522869) (lf 12550856883) (lf 12550856883)) (node (lf 15503777927) (lf 15436906596) (lf 15503777927) (lf 15503777927)) (lf 14967087323))) (node (node (node (lf 1335443) (lf 9298154428528259072156) (lf 1335443) (lf 1335443)) (node (lf 1859747) (lf 1153052362329948336) (lf 1859747) (lf 1859747)) (node (lf 12819341499) (lf 14362591262) (lf 12819341499) (lf 12819341499)) (lf 14832738501)) (node (node (lf 1384585) (lf 9445746397716005126304) (lf 1384585) (lf 1384585)) (node (lf 8560118009301034123400) (lf 16443547829) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 140200551866527) (lf 14362771508) (lf 140200551866527) (lf 140200551866527)) (lf 15101206733)) (node (node (lf 14295408787) (lf 1071983720075411622) (lf 14295408787) (lf 14295408787)) (node (lf 12819226767) (lf 1153061709118554334) (lf 12819226767) (lf 12819226767)) (node (lf 13758931077) (lf 17047388244) (lf 13758931077) (lf 13758931077)) (lf 121510330671253)) (node (node (lf 999887088878043278) (lf 16980484301) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 169328817643556) (lf 3449251) (lf 169328817643556) (lf 169328817643556)) (node (lf 15637995717) (lf 2080998) (lf 15637995717) (lf 15637995717)) (lf 1810525))) (node (node (node (lf 13221568645) (lf 140202833862871) (lf 13221568645) (lf 13221568645)) (node (lf 125906229436549) (lf 2007267) (lf 125906229436549) (lf 125906229436549)) (node (lf 16845856923) (lf 1491107) (lf 16845856923) (lf 16845856923)) (lf 14027448519)) (node (node (lf 1187857) (lf 8634112179769926238370) (lf 1187857) (lf 1187857)) (node (lf 1053944579064430754) (lf 16980599003) (lf 1053944579064430754) (lf 1053944579064430754)) (node (lf 1144019321196232862) (lf 1753270) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 15101206673)) (node (node (lf 14295408773) (lf 15638257833) (lf 14295408773) (lf 14295408773)) (node (lf 11879702673) (lf 17249067261) (lf 11879702673) (lf 11879702673)) (node (lf 125908377247941) (lf 1925334) (lf 125908377247941) (lf 125908377247941)) (lf 1098995421161226388)) (node (node (lf 2214846493) (lf 9298226494919463764140) (lf 2214846493) (lf 2214846493)) (node (lf 9002857885867424759956) (lf 3539325) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 127556637982856) (lf 123709890977949))) (node (node (node (lf 13355786375) (lf 140202699612375) (lf 13355786375) (lf 13355786375)) (node (lf 127004935774343) (lf 2056403) (lf 127004935774343) (lf 127004935774343)) (node (lf 8389107765) (lf 1884323) (lf 8389107765) (lf 8389107765)) (lf 8781650092566125265038)) (node (node (lf 7674638256168252833928) (lf 8707908163813707907236) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12684992677) (lf 9372081034554964132026) (lf 12684992677) (lf 12684992677)) (node (lf 175925887369248) (lf 2080950) (lf 175925887369248) (lf 175925887369248)) (lf 14698586323)) (node (node (lf 10738630792) (lf 1941739) (lf 10738630792) (lf 10738630792)) (node (lf 797232803100295312) (lf 3547567) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14430101703) (lf 15436873824) (lf 14430101703) (lf 14430101703)) (lf 14430126278)) (node (node (lf 15100813471) (lf 17114718415) (lf 15100813471) (lf 15100813471)) (node (lf 855785096552530086) (lf 125353990062096) (lf 855785096552530086) (lf 855785096552530086)) (lf 1679555) (lf 139103322218709)))) (node (node (node (node (lf 1597573) (lf 139103053717709) (lf 1597573) (lf 1597573)) (node (lf 1351843) (lf 1153052362330144976) (lf 1351843) (lf 1351843)) (node (lf 12416639157) (lf 15436316700) (lf 12416639157) (lf 12416639157)) (lf 14027432133)) (node (node (lf 11342520453) (lf 123710025113761) (lf 11342520453) (lf 11342520453)) (node (lf 1384489) (lf 16980549845) (lf 1384489) (lf 1384489)) (node (lf 1564735) (lf 123156577386536) (lf 1564735) (lf 1564735)) (lf 15101206733)) (node (node (lf 46732801187861) (lf 1071984270166999206) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702671) (lf 9445872513900345000124) (lf 11879702671) (lf 11879702671)) (node (lf 1613893) (lf 14363033684) (lf 1613893) (lf 1613893)) (lf 8043744303020015894674)) (node (node (lf 120407060603027) (lf 16980484325) (lf 120407060603027) (lf 120407060603027)) (node (lf 12282388627) (lf 3408193) (lf 12282388627) (lf 12282388627)) (node (lf 127008023109831) (lf 17047519332) (lf 127008023109831) (lf 127008023109831)) (lf 14967070931))) (node (node (node (lf 1597587) (lf 123710025195735) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 1153052362061512880) (lf 1351717) (lf 1351717)) (node (lf 12819325083) (lf 123155906297886) (lf 12819325083) (lf 12819325083)) (lf 15906480325)) (node (node (lf 112710479126669) (lf 1153045214564843680) (lf 112710479126669) (lf 112710479126669)) (node (lf 1433773) (lf 16443416757) (lf 1433773) (lf 1433773)) (node (lf 140200551833775) (lf 15436513332) (lf 140200551833775) (lf 140200551833775)) (lf 123709085556881)) (node (node (lf 10537312389) (lf 15638257893) (lf 10537312389) (lf 10537312389)) (node (lf 16040583343) (lf 1153061709118554302) (lf 16040583343) (lf 16040583343)) (node (lf 15369674949) (lf 15034138720) (lf 15369674949) (lf 15369674949)) (lf 1098999269653364932)) (node (node (lf 999903581619609754) (lf 16980484269) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 169328817643540) (lf 3391869) (lf 169328817643540) (lf 169328817643540)) (node (lf 127557309087940) (lf 2081003) (lf 127557309087940) (lf 127557309087940)) (lf 68725987057693))) (node (node (node (lf 13221666949) (lf 123710025162911) (lf 13221666949) (lf 13221666949)) (node (lf 6641602578041397330052) (lf 2007251) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 9224227824150620029082) (lf 1597603) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 14966972615)) (node (node (lf 7674566190327676371080) (lf 195719848296484) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 11879686309) (lf 17114816731) (lf 11879686309) (lf 11879686309)) (node (lf 175926021685296) (lf 15033876576) (lf 175926021685296) (lf 175926021685296)) (lf 1712273)) (node (node (lf 14295670933) (lf 1908965) (lf 14295670933) (lf 14295670933)) (node (lf 11879686313) (lf 141304359002337) (lf 11879686313) (lf 11879686313)) (node (lf 125907840311429) (lf 16913186940) (lf 125907840311429) (lf 125907840311429)) (lf 1098999269653250196)) (node (node (lf 2214846481) (lf 17114718439) (lf 2214846481) (lf 2214846481)) (node (lf 9002839869819446395028) (lf 12214992912) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 127557309087880) (lf 139103053766869))) (node (node (node (lf 11208351879) (lf 140202699579599) (lf 11208351879) (lf 11208351879)) (node (lf 127005875364007) (lf 1859795) (lf 127005875364007) (lf 127005875364007)) (node (lf 8389107741) (lf 1925283) (lf 8389107741) (lf 8389107741)) (lf 15101206735)) (node (node (lf 14161191059) (lf 9003056068993060733092) (lf 14161191059) (lf 14161191059)) (node (lf 15906218149) (lf 208915598770236) (lf 15906218149) (lf 15906218149)) (node (lf 1614019) (lf 1753283) (lf 1614019) (lf 1614019)) (lf 14295916691)) (node (node (lf 12349341844) (lf 1958123) (lf 12349341844) (lf 12349341844)) (node (lf 12282405043) (lf 3424553) (lf 12282405043) (lf 12282405043)) (node (lf 15503843527) (lf 15772418144) (lf 15503843527) (lf 15503843527)) (lf 14899929286)) (node (node (lf 10805813393) (lf 17114718383) (lf 10805813393) (lf 10805813393)) (node (lf 104465954169010) (lf 138548129792016) (lf 104465954169010) (lf 104465954169010)) (lf 1695939) (lf 123709890928797)))) (node (node (node (node (lf 1204359) (lf 121510330736797) (lf 1204359) (lf 1204359)) (node (lf 1368227) (lf 1153052362330144944) (lf 1368227) (lf 1368227)) (node (lf 12416639145) (lf 138548935098396) (lf 12416639145) (lf 12416639145)) (lf 14832771277)) (node (node (lf 1122437) (lf 1153045214564942032) (lf 1122437) (lf 1122437)) (node (lf 1333091880732508196) (lf 16980549813) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 105015911309471) (lf 15436415016) (lf 105015911309471) (lf 105015911309471)) (lf 1712333)) (node (node (lf 10537312403) (lf 1044962122311188646) (lf 10537312403) (lf 10537312403)) (node (lf 12819226791) (lf 9445872513899808129212) (lf 12819226791) (lf 12819226791)) (node (lf 14295867589) (lf 15436775508) (lf 14295867589) (lf 14295867589)) (lf 1744981)) (node (node (lf 981886983818403986) (lf 15906676941) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12550824083) (lf 3440961) (lf 12550824083) (lf 12550824083)) (node (lf 118211393151111) (lf 1925350) (lf 118211393151111) (lf 118211393151111)) (lf 14698569883))) (node (node (node (lf 873787397950718084) (lf 140202833862875) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528894308389) (lf 1153051262549885104) (lf 55528894308389) (lf 55528894308389)) (node (lf 16845889723) (lf 138549069316126) (lf 16845889723) (lf 16845889723)) (lf 13758931085)) (node (node (lf 927837190414786694) (lf 1153045214430625952) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1532077) (lf 1135041811574325428) (lf 1532077) (lf 1532077)) (node (lf 140200551833759) (lf 17047126068) (lf 140200551833759) (lf 140200551833759)) (lf 14027432081)) (node (node (lf 14295474325) (lf 15638257893) (lf 14295474325) (lf 14295474325)) (node (lf 1450033) (lf 1153061709118423230) (lf 1450033) (lf 1450033)) (node (lf 14295801989) (lf 15302574180) (lf 14295801989) (lf 14295801989)) (lf 990909030104334484)) (node (node (lf 999903581619609742) (lf 15906480301) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 103916265447589) (lf 3416479) (lf 103916265447589) (lf 103916265447589)) (node (lf 114362498449544) (lf 17047715964) (lf 114362498449544) (lf 114362498449544)) (lf 123709890978005))) (node (node (node (lf 9597689991) (lf 140202833862863) (lf 9597689991) (lf 9597689991)) (node (lf 1368103) (lf 2007219) (lf 1368103) (lf 1368103)) (node (lf 1548349) (lf 1753251) (lf 1548349) (lf 1548349)) (lf 16040714439)) (node (node (lf 7674638247921714299016) (lf 9003074085041039229124) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 12685025453) (lf 17114816699) (lf 12685025453) (lf 12685025453)) (node (lf 175926021685280) (lf 1884342) (lf 175926021685280) (lf 175926021685280)) (lf 15101206673)) (node (node (lf 7822230220957683957892) (lf 15638241449) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879686289) (lf 17249067233) (lf 11879686289) (lf 11879686289)) (node (lf 125908377182341) (lf 2080982) (lf 125908377182341) (lf 125908377182341)) (lf 122060220809414)) (node (node (lf 2214830097) (lf 16040911055) (lf 2214830097) (lf 2214830097)) (node (lf 9002857884217955877012) (lf 14362476560) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 127557309071496) (lf 121510733455517))) (node (node (node (lf 13356032135) (lf 140202699579551) (lf 13356032135) (lf 13356032135)) (node (lf 127005875298439) (lf 1728691) (lf 127005875298439) (lf 127005875298439)) (node (lf 68723570810909) (lf 2080931) (lf 68723570810909) (lf 68723570810909)) (lf 1712335)) (node (node (lf 14161240211) (lf 9003074085041038983332) (lf 14161240211) (lf 14161240211)) (node (lf 15906349229) (lf 208915598639164) (lf 15906349229) (lf 15906349229)) (node (lf 1630403) (lf 15033983072) (lf 1630403) (lf 1630403)) (lf 14698602707)) (node (node (lf 12349243528) (lf 1925347) (lf 12349243528) (lf 12349243528)) (node (lf 12550840499) (lf 3391797) (lf 12550840499) (lf 12550840499)) (node (lf 15503909063) (lf 138553498501216) (lf 15503909063) (lf 15503909063)) (lf 122060220809414)) (node (node (lf 15100813469) (lf 140203773452495) (lf 15100813469) (lf 15100813469)) (node (lf 101167352135846) (lf 17046831120) (lf 101167352135846) (lf 101167352135846)) (lf 1925327) (lf 139103322218701)))) (node (node (node (node (lf 1597575) (lf 9298167940976811278492) (lf 1597575) (lf 1597575)) (node (lf 1466531) (lf 1071986469257216176) (lf 1466531) (lf 1466531)) (node (lf 101717040857256) (lf 17046929436) (lf 101717040857256) (lf 101717040857256)) (lf 15906513101)) (node (node (lf 1187977) (lf 1013431976714698912) (lf 1187977) (lf 1187977)) (node (lf 8560118005452542083208) (lf 16443547861) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 140200551866551) (lf 17047027752) (lf 140200551866551) (lf 140200551866551)) (lf 14027432081)) (node (node (lf 12147925139) (lf 1071984270166769830) (lf 12147925139) (lf 12147925139)) (node (lf 11745419407) (lf 9445872510601273245884) (lf 11745419407) (lf 11745419407)) (node (lf 15369609413) (lf 15772319828) (lf 15369609413) (lf 15369609413)) (lf 6241820693)) (node (node (lf 1302559) (lf 15906676909) (lf 1302559) (lf 1302559)) (node (lf 1482805) (lf 3539301) (lf 1482805) (lf 1482805)) (node (lf 127008023044231) (lf 16913318012) (lf 127008023044231) (lf 127008023044231)) (lf 9224371956933029675162))) (node (node (node (lf 10000343173) (lf 123710025162959) (lf 10000343173) (lf 10000343173)) (node (lf 125906229502117) (lf 2056437) (lf 125906229502117) (lf 125906229502117)) (node (lf 12550824091) (lf 17046945822) (lf 12550824091) (lf 12550824091)) (lf 14832738445)) (node (node (lf 927837191354310790) (lf 15504023779) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1532079) (lf 17114833147) (lf 1532079) (lf 1532079)) (node (lf 860289795624386718) (lf 1597622) (lf 860289795624386718) (lf 860289795624386718)) (lf 1843409)) (node (node (lf 12147925125) (lf 1908967) (lf 12147925125) (lf 12147925125)) (node (lf 3288670225) (lf 1153061708313116862) (lf 3288670225) (lf 3288670225)) (node (lf 15369543813) (lf 1884374) (lf 15369543813) (lf 15369543813)) (lf 1098999269653364884)) (node (node (lf 1318945) (lf 139104127590573) (lf 1318945) (lf 1318945)) (node (lf 101716973625493) (lf 3441021) (lf 101716973625493) (lf 101716973625493)) (lf 1044949476048404616) (lf 139103322218715))) (node (node (node (lf 11208302727) (lf 140202833862815) (lf 11208302727) (lf 11208302727)) (node (lf 127005875314855) (lf 2056419) (lf 127005875314855) (lf 127005875314855)) (node (lf 4094074909) (lf 15033720928) (lf 4094074909) (lf 4094074909)) (lf 13893165199)) (node (node (lf 7674638256168252850316) (lf 9003074085041039229092) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 15906250925) (lf 16846119099) (lf 15906250925) (lf 15906250925)) (node (lf 175926021586976) (lf 16912924796) (lf 175926021586976) (lf 175926021586976)) (lf 14430150867)) (node (node (lf 12416360585) (lf 1908905) (lf 12416360585) (lf 12416360585)) (node (lf 11879653521) (lf 17249050849) (lf 11879653521) (lf 11879653521)) (node (lf 8412670172895966150788) (lf 125359358771296) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 14899929298)) (node (node (lf 6509830161) (lf 16040911023) (lf 6509830161) (lf 6509830161)) (node (lf 105015777091751) (lf 123154966773776) (lf 105015777091751) (lf 105015777091751)) (lf 1695949) (lf 123709890928845))) (node (node (node (lf 11342520455) (lf 1843297) (lf 11342520455) (lf 11342520455)) (node (lf 6715398561535624495238) (lf 1126034062429536434) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 139100905971885) (lf 116559507521576) (lf 139100905971885) (lf 139100905971885)) (lf 15101206735)) (node (node (lf 945853788618653843) (lf 128108608413863) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 11879702695) (lf 9445872513900345131228) (lf 11879702695) (lf 11879702695)) (node (lf 1728707) (lf 1884355) (lf 1728707) (lf 1728707)) (lf 14430134419)) (node (node (lf 12349341832) (lf 2056427) (lf 12349341832) (lf 12349341832)) (node (lf 12148170899) (lf 3424565) (lf 12148170899) (lf 12148170899)) (node (lf 14430036103) (lf 17047486560) (lf 14430036103) (lf 14430036103)) (lf 794709)) (node (node (lf 15100813457) (lf 9372022478413690945710) (lf 15100813457) (lf 15100813457)) (node (lf 104465954168998) (lf 14362574876) (lf 104465954168998) (lf 104465954168998)) (lf 1794243) (lf 123709890863261)))))
set_option maxRecDepth 65536 in
private def p2746862 : Prog := (q (q (q (q (q (q (q (q (w 0xd0c1b7c1df0695 0xdce06d80fa86e3 0xa3e163828f0589 0xbaa162c21b03a9) (w 0xa4411e42c785da 0xa6416442398472 0x74c14981cc847b 0xafc14c81ce839b)) (q (w 0x5640ed41d38546 0x5340e84291841e 0xdd602981ce85d7 0xb7a1bbc2ed05c5) (w 0x95411a42df85d2 0xdee0ae824486f3 0x7621bbc37705b9 0x5140e5437d82ba))) (q (q (w 0xb0615782c086ff 0x76a1bac2ab06e9 0x5140e6438182be 0xe160d7822c8707) (w 0x321c3c21d03b5 0x8740eb438982be 0x5c40c181728717 0xe3605980b08307)) (q (w 0xa3a16ec2ed05b9 0x57c0ec42ed84d2 0x49e09380b0871f 0xe021c4c13d0711) (w 0x84c0ed43918416 0xe5614e80fc8727 0x892158c2b103cd 0x85c115439783fa)))) (q (q (q (w 0x6240c0421780f2 0x8ac116819303c2 0x70403181e68327 0xaf416f82ee80c7) (w 0x79e102838283c3 0x8ea16fc02700b1 0xadc14f42ef8296 0x7860f080e88733)) (q (w 0xb221cdc11d03d6 0xba416d439d855e 0x37e06f803e85b7 0x3c409280b90161) (w 0x49606d837301e6 0x4d2174c0e1053d 0x2dc141437786ee 0xa0c13880b78516))) (q (q (w 0xe8615a80b0873f 0xb821d1c1bd0731 0x2e407842d985b2 0xe8612f83a085c3) (w 0xaea1d2c2af0595 0xddc07442bb8232 0xe9e0db81d686ef 0x43e088810f053d)) (q (w 0x4e2088c0c70059 0x2e409043a9819e 0xbe063802e8173 0x31e0de820b03a9) (w 0x3f21d5c1bf03b1 0x8bc12143ad803a 0xec60d1822c875f 0x67c11543b383fa))))) (q (q (q (q (w 0x67c107822a876b 0x3c408480b8876f 0x3041c640b981e6 0xee602981d0871b) (w 0x4c21ddc21103b5 0x4ac09341318212 0x2be0578120824f 0x36c1b980c501f9)) (q (w 0x4ae1b981310243 0x75a098c2e101e5 0x49409542e18422 0x48606d80f10242) (w 0x8d2092c1f9039d 0x902095c265028e 0x9ec1d043bd845e 0xb321dfc2cf059a))) (q (q (w 0x4a61d080b10252 0x442017c01b005d 0x97c15c401b8036 0x9fe12d827e8223) (w 0x70a118c1410461 0x4ec0ab41c3827e 0x27e042809e82af 0x9c2050c0850141)) (q (w 0x20c049427184b2 0xae6041838c8127 0xee2177c2a705dd 0x4ec0c9438d8556) (w 0x5ee0bd800c8327 0x3209fc13f0019 0x4f4006413b8276 0x5060a0800c827b)))) (q (q (q (w 0x320bcc1790019 0xd04006417f82fe 0xcee19d800c8683 0x32197c32f0019) (w 0xcf4006433f867e 0x2e0058180801b 0x602189c3130301 0x1c0c040038006)) (q (w 0x60618d8312800f 0x502118c0890461 0xc741a041418112 0xc6e18a833a8627) (w 0xcfa188c311065d 0xc5c006431d8632 0x1c001813e801b 0x6ec11e8279065f))) (q (q (w 0xcf604680e88677 0x9a419d8215065d 0x74c0dd81b904b2 0x74e15181f9039e) (w 0x966129814b02e9 0x5d2197c2dd0679 0xcee12981af029e 0x4ba07dc12701f5)) (q (w 0xabc1ce82cd0196 0xd0615782cc867f 0x22e04580950149 0xdfa04ac1590589) (w 0x1c18940a58406 0xc0a189c36b0006 0xb441ce430382ba 0xa2e139828a86ff)))))) (q (q (q (q (q (w 0x9cc127815d0481 0x4b6096830c8773 0x93c0ae81b302dd 0x81a0b7c36905fa) (w 0xe720d9c1d10312 0x9ac160430d84f2 0x4f208fc2a5023e 0x1c18d43c18016)) (q (w 0xf0e1a8800b0006 0x9cc0ee829b0481 0x7620eec24f02ba 0x49c16643c5836e) (w 0xf1e15782d1023e 0xf26127815d02e5 0xd041ce80cb0251 0x2c189411f823e))) (q (q (w 0x59c0ec412986d6 0x5640af83c08627 0x60c0ab81708783 0x8c612e82308797) (w 0x460b9801102d5 0xe7a12ec15702d5 0x8640ea439f84f2 0x1a4064802c879b)) (q (w 0x5c02e402d80d6 0xe540ec406b81fa 0xe56010813e8193 0x72a1e7c2ab01e1) (w 0x6bc14643d18296 0xf4e0d7822a851b 0xcea112c1af0449 0x56c120433b804a)))) (q (q (q (w 0xf5613982c882b7 0x41a1c5c1b70715 0x41e02c805b0052 0xb3e13c8215059d) (w 0x3aa1ebc14b03a1 0x2ec04943d98086 0x976008825c87b7 0x162092c2a30249)) (q (w 0xb6417343dd804a 0x73c0c481d085cf 0x6ce0d981ce8313 0x4da0b1c1630589) (w 0x6940ba4137819e 0x2440a7823a87bf 0x5960b281da8123 0x2921ebc2a707ad))) (q (q (w 0x5c2052c1b70546 0x84c1c043e182c2 0x68c0a3816c8703 0x14c0a581cc87c7) (w 0xf9e0db837487cb 0xe461488391000d 0x5921f4c1b706f9 0xf8c1c843eb841e)) (q (w 0xf5a1c8c02102be 0x82c15843e38376 0xfb616e80ea8563 0xdf21f7c1bd03ad) (w 0xb4408f43f1837e 0xfce0de837c823f 0x4021fac29b06f9 0xf6c11a43f78246))))) (q (q (q (q (w 0xf6e149829b0476 0xf8a1fcc1af02e9 0xb4415f43e38092 0x98e15082af04c6) (w 0x3221fdc15d0775 0xb2200bc0170032 0x85418640c98422 0x440c58156861b)) (q (w 0x67c1cf415782d6 0xac20cfc2d502ee 0x192158c1ef037a 0x42405840658216) (w 0xafe16182bf017a 0xeba0dec1bd0799 0x9cc1d242c38136 0xebe024805c873f))) (q (q (w 0x806100807d0709 0xf3603f81b50455 0xe7a092c1b70249 0xa9c1e8439f85a2) (w 0x5f60be819e87a3 0xe720cfc2d503a5 0x6c411641d385a6 0x8ce17382328363)) (q (w 0x152173c2110799 0x76a000c0050002 0x57406340058032 0x2ec05982868033) (w 0xc003800c8167 0x75a05dc35b0016 0x45c1ec40c7837e 0x53402881cc87b3)))) (q (q (q (w 0xffe125824287fb 0xb5412d825f0191 0x96e00e81d88193 0xd6c1b580c906a1) (w 0xd1c1f483648193 0x3261a880c903be 0xd0212fc04d05bd 0xb5c1c242df85a6)) (q (w 0x93c0d7816a8683 0xd46127816a868f 0xef204ec09d0489 0xb2a125c24b04e6) (w 0x9cc1ff435b84e6 0x9bc0494365845e 0x2c606480b084df 0xae20c9c0c90325))) (q (q (w 0x32409342b98192 0x4860648120824f 0xa07dc0c901f5 0x32400340038192) (w 0x2e064800a800f 0x47a1b5c0c9078d 0x3241e0411f8192 0xe460648390870b)) (q (w 0xc42064c0c9057d 0xc7215fc0030016 0xc46001800b000e 0x3ca18ec0dd067d) (w 0xafa041c0870106 0x9dc1214087800e 0x9de13e81d281e7 0x8e613281470471))))))) (q (q (q (q (q (q (w 0x3ae07581c70579 0x21a0e3c3ad0279 0xc1a043c1ef03fa 0x9ac09340438086) (w 0x9bc11d4265873e 0x56a137c2a1046a 0x7940e1415b84ea 0x3841748113007a)) (q (w 0x44e1298238807b 0xb9a0e1c2d30619 0xb5c10041e585aa 0x24615480908403) (w 0x47a0adc24f02b5 0x36c18e411f843a 0x4860418120843b 0x21e0e1808704c5))) (q (q (w 0x66e0d1819b0005 0xd7a0d1c2150769 0xbba11cc2d705a2 0x2c2131c22f049a) (w 0x2c09d427d8182 0x5540a88181000e 0x124028800c82a3 0x2ac056812e801b)) (q (w 0x4be10683d4815b 0x5560f982030175 0x9da0f9c181027d 0x2dc0934203842a) (w 0x34606880b084ef 0xa150c05107b5 0x75215ec19d034a 0x4409d42bf8526)))) (q (q (q (w 0x69413f80b285cf 0x72a059c0ab02ee 0x89213fc1cd0542 0x5640ea42a183de) (w 0xe141a341d5841e 0x2c00183110276 0xa6c12442e9800e 0xbbe10582a08493)) (q (w 0xd9216fc21105bd 0x62200ec24b003a 0x912125c295053a 0x574044c0850112) (w 0x96c1734295862a 0x96e0ae83f102d6 0xa520e9c21103a5 0xb9e18c8295849e))) (q (q (w 0x76c016819700d1 0x1a60fb83b0805b 0x742186c1fb0399 0x14c1e741d180a2) (w 0x1de03b83a88623 0xc6606780730271 0x4a60d081ab0251 0xda20d0c11906ed)) (q (w 0x6ae1a481b706fa 0x81610281f50005 0x4e20d5c1ab06a9 0xfba03ac11b00ea) (w 0x5340e8411b8416 0xc760ef81aa83a3 0x89a186c04d0619 0x1cc09b41fb83f6))))) (q (q (q (q (w 0x4de16a828a80e7 0x89e1c281590005 0x6c2145c04b07b9 0x39401f41b180fe) (w 0x39611e82c4807f 0xdfa162c0250729 0xe3a1a3c2790436 0x32c1ce4377836e)) (q (w 0x32615782cd0192 0x2d608480b504f9 0xe6213ec1610139 0x32c080437f8382) (w 0x2a065c09b0586 0x8bc12281950256 0x3c2095c1c10552 0x3c606d810901ee))) (q (q (w 0x8dc0c5815b0015 0xdcc07680f78476 0xa64154822f007a 0xf60e081bf0376) (w 0xf4078812b0485 0xee154822f0076 0x37c1b980ef01ed 0xa7c08782b7021a)) (q (w 0xaa406d822f0076 0x2f402380f48077 0x26c058808f046e 0x2415480db045e) (w 0x99c11b403d8076 0x32c07e80b101de 0xec00482a901b6 0x3d2065c22f007a)))) (q (q (q (w 0xaa40478237017a 0x2f407980b0817b 0x2401d803d0196 0x9f2004c0db045e) (w 0x9f409d403b845e 0x23c05e823b0026 0x2415480db045e 0x2401d831a807b)) (q (w 0x5aa01dc22f0122 0x272047c2350502 0x9d4001409182ce 0xe8c047813b02a6) (w 0x22404d803d0162 0xaa406d82450482 0x8bc01d80910012 0x26126803b02ba))) (q (q (w 0x36c09880fb0241 0xf607082b88077 0x5c203ac0cf00e9 0x22609e813b049e) (w 0x552047c14507bd 0x84c1d3409b83f2 0x2f610d80e4813b 0x96a065c18105d1)) (q (w 0x20c01d4085810a 0x20e153827e8077 0x4ba06fc1af026d 0xefa072c2d50566) (w 0x2fc12140ed824e 0x2ba05fc2970742 0xb5410b40ab8156 0x4f409f81d8815f)))))) (q (q (q (q (q (w 0x8bc126837a81df 0x3ce0c7803881e3 0xdd207ac19307f1 0xe0a07bc1b903da) (w 0x71a07dc1f700a6 0x13e06d804f008e 0x4261be815d0491 0xd3a086c1bf05c1)) (q (w 0x6bc057410f8012 0x98c0458242815f 0x342045c24d045e 0xfd41dc40d181aa) (w 0xcac194832d01ab 0x43e08783308243 0x9a414780b50511 0xf541e182230442))) (q (q (w 0xe7c07282730406 0xf0a072c2af062a 0xf0a095c1ef03fa 0x1a097c20d042a) (w 0xe5a098c11b03aa 0x40c01d413785ae 0x18c1c4413f8526 0xfba031c2b30432)) (q (w 0x7dc1c141538432 0x3b610880ec82ab 0x5ea0b3c2530519 0xdfc0054181801e) (w 0x3d60d780f48317 0x420c7c31d06bd 0xc0f940118336 0x62e0c58193800e)))) (q (q (q (w 0x3a416c82f10575 0x77c19140e98232 0x5460a881ca832b 0xff20cdc04d03cd) (w 0x6400841bb840a 0x660a580828023 0xc92041c24f01bd 0x6a409b40df86fa)) (q (w 0x14e0298120826f 0x48202ac0e700a9 0xa940904047808e 0x71e07382ac8383) (w 0x4820e5c2ab0241 0x40c09041f38552 0x36e06d81208207 0x24a06ec0dd0241))) (q (q (w 0xe34090409381ce 0x2e605c812083f3 0x482101c36b0241 0xf94090411f823e) (w 0x85e1f38120840b 0x482000c0e70001 0x39c137421d843a 0x41e07381068443)) (q (w 0x482111c3110241 0x24090403b8076 0x3de07b81208013 0x482027c04f0241) (w 0x4fc090410f821e 0x3ee07d8120827f 0xa7a00cc0e70031 0xf4a06ec2b501ba))))) (q (q (q (q (w 0xa9c0a840e78422 0x6dc04a4121836e 0x5461738178812b 0x4f2077c2e701dd) (w 0x5e61fe804905ce 0xddc1fe804902a1 0x5e41e2404982aa 0x54602481b70262)) (q (w 0x7340a682e70275 0x1240db81510262 0x4c408d800a8263 0x1260db804903aa) (w 0x7dc0f682910015 0x140c041318092 0x5ea002c1c902da 0xafc0db800505d6))) (q (q (w 0x83c0b282e702b2 0x32c0d781310092 0x1602481ed03ee 0xa12024c13f03ad) (w 0xf5a05ac3a5016a 0xb1412c40cb809a 0x62098c3e305ce 0x6740c9401984a6)) (q (w 0x6e4098813b830a 0x64a00cc01907c6 0xde40b881870322 0xa6c0a582a704aa) (w 0xf8c17382c50372 0x81200cc0190262 0x6e409880190276 0x9341f0401987c6)))) (q (q (q (w 0x5ac010813c8263 0x57c1a7413b82ea 0x94c010813102e2 0xa411041318296) (w 0x5fc0a08171040e 0x6140d78131027a 0xf440e882530276 0xf8c00c81f90196)) (q (w 0x660a582a705ce 0xb3a065c1270595 0x6dc06f413185aa 0x9e405e40df8642) (w 0x77419240bd844e 0x4ee19083270422 0x3741d181fd0315 0x9cc19f80c90462))) (q (q (w 0x80c08f81c1043a 0x32610881c303a6 0x37c18f813b0329 0x37e0fe82ec81bb) (w 0xd3a08fc3ed05c5 0xb5c095834101ca 0x222072c3550386 0x7c06e4089852a)) (q (w 0x29e05380dc803f 0x2ea044c3f10111 0x78c162815b0306 0x4ae12783170536) (w 0xc6a06fc2d701bd 0x95c06e413b81de 0x4be108812e827b 0x3b2027c103009d)))))))) (q (q (q (q (q (q (q (w 0xb4405a40ed85aa 0x32616980c8816b 0x372069c0d301b9 0x35c06e413f84a2) (w 0xa601480dc81af 0x372011c02301b9 0x26406e4105820a 0x25e04b80dc8133)) (q (w 0x27a054c0a901b9 0x28c050409f8146 0x24e05180928143 0x5c2051c0a301b1) (w 0x31404f40d98052 0x36c0818222813f 0x3760d68286818b 0x506014813d02e5))) (q (q (w 0x5601c8015006d 0x4ea00fc01f0275 0x17c02d8017008a 0x6f40fa8062802f) (w 0x2ea01bc0950376 0xd2c18b8037012a 0xfa01bc04d03ce 0x86c0ed403980c2)) (q (w 0xfe18b80bb044e 0xd6202dc15d06b1 0xeac0ec81db0256 0x54c01f405b80b6) (w 0xdc02d8370807f 0x7e011801e806f 0x98417b80cd01b9 0x3a413980750272)))) (q (q (q (w 0xd5c046832f05c6 0x54c05d81b3054e 0x340b1811706ba 0xc0403881b70626) (w 0x2ea011c38b0616 0x2540a98023014a 0x8e01b83590696 0xd5c091808d0341)) (q (w 0x8fc12582a70202 0x54c1e280bb0366 0xc4c038800d0666 0xc041ae835902c6) (w 0xc2c0db8023006e 0xddc00640238716 0xa8c04a809b039e 0x361a581b70046))) (q (q (w 0x2e405580a101f1 0x40c06d80c500d6 0x26a011c1cb00a6 0x54c0d9405b812a) (w 0x14c10b805b036e 0xdc006834b0396 0x16e06a8370801b 0x91a006c359001a)) (q (w 0xe1a030c1610132 0xd2a031c37102ba 0xc2c1ac80630716 0x1441c483c480c7) (w 0x14618b83af00ba 0x14402ec1050665 0x146006834b0052 0x5d4017818d0069))))) (q (q (q (q (w 0x5dc09e80d70152 0xfc02f8081034e 0x18c033800d0052 0xdc4006805d006e) (w 0x2cc049400d80a2 0x51c12983de806b 0xfe006835e806f 0x3fc07e803d0151)) (q (w 0x9cc030403d814e 0x2c09d4051827a 0x7bc001c003000e 0x13c024400b83fa) (w 0xcec1c8813a8093 0x5241f78208809f 0x504014838907f2 0x4340d78211027a))) (q (q (w 0x30c051405d80fa 0x18605b80be80bf 0x18e0f6820d0451 0x19e0d4826d0511) (w 0x7a035c2150005 0x11c01d401f81c6 0x1c609b8002808f 0xd1c135800b051d)) (q (w 0x42c158408185aa 0x20413d80030162 0xb7c0e9834701be 0xcdc04380c88103) (w 0x77c006408785ce 0x2e1a3800a8127 0x2c0d7805d0455 0xb9c10882d5044a)))) (q (q (q (w 0x2e1a783450126 0xb9c10880490775 0x7c405e80028093 0xb5411282e703fe) (w 0x53c044405d8422 0x57409f802901b2 0xb0204ac0f10132 0x9cc1688265016a)) (q (w 0x2240de82bc8133 0x14409f8029010a 0xa6c0ae82730212 0x6a400140518772) (w 0x4bc0698066810b 0x90c14b82c90196 0xb5409f8273012e 0x2c04983fb0662))) (q (q (w 0x1441b8406785ce 0xfec1a140518016 0x2e033800b00a2 0x844166829903ad) (w 0x19e091805185aa 0x3941a940898126 0x20c12780608137 0x6bc16a827306b6)) (q (w 0x224050c34f00c3 0x226049812305ce 0xcda050c2e70141 0x7404f40a7825a) (w 0x79417d401d86ca 0x45404080a700e6 0xa8403840738266 0x1c610882d50386)))))) (q (q (q (q (q (w 0xf64038805d0609 0x14403982e305ba 0x2c049808905ce 0x144024808680a3) (w 0x146049809b0126 0xb8c16e82c701d5 0xcd202ec1190266 0x174108804903ba)) (q (w 0x146044809300a2 0x6bc139824f016d 0xcc4050834f024e 0x24c16a82e700a2) (w 0x1ce08c81e080a3 0x20c049807106cd 0x26c0288093019a 0x99c0b340718126))) (q (q (w 0x21e0f282f28103 0x3b404081e505f1 0xb5406682e7010e 0x14400580cf0126) (w 0xb8c03381348103 0x2040388119065e 0xb5400580e700de 0x33c04380490126)) (q (w 0x12604980510016 0x1fc1e680f3025d 0xb5406680270362 0x33c02482f5036a) (w 0x12604980510016 0x16e02d8051868a 0x6bc127827700c1 0xb54173805104e6)))) (q (q (q (w 0x1fc07a405180b6 0x740ab80a3004e 0x1840608283016e 0x9cc0d78083049e) (w 0x16c16a8051068a 0x2e024800b05ce 0x14c0c4401d874e 0x4f4014808e8093)) (q (w 0x86c10c80030016 0xdf41b34051803a 0x86400181b7014a 0x16e005801d0436) (w 0x18604682330679 0xc0c1b0808d0735 0x66c00c81b703b2 0x7410d82190006))) (q (q (w 0xd4202dc05b0016 0x5140d2805b02ba 0x7410d82190006 0x122028c0510016) (w 0x2c0db80510396 0x7410d82190006 0x3600e8211001a 0x76105820f0241)) (q (w 0x126148811b0005 0xb12028c2e7033d 0xb9c068405b85ce 0x1be173809880cf) (w 0xd2008c15d0021 0x94c01b8113004a 0x740fb8002804b 0xf200ec3a7041e))))) (q (q (q (q (w 0xd2200fc0fd003e 0x3419c4035824a 0x341a940378662 0x34187403d86da) (w 0x24409d40718612 0xd8c006834c8103 0x1be127806e8107 0x21e183800d05fd)) (q (w 0x7a044c00b0691 0xfa00fc097020a 0x341b4408f8136 0x4fc00f83308123) (w 0xdc2049c3e9003f 0xfcc15e4097843e 0xa41e5818304ba 0x7c09f815d012a))) (q (q (w 0xa61a7801f8126 0xc72049c1df007d 0x2141164095801a 0x21611c82ef076e) (w 0x7e00f80910051 0xa611881c7053d 0x246006809506bd 0x256048807d020d)) (q (w 0x7c08880250051 0x38c0df80390402 0x8414580ef07e2 0x16408d800d0092) (w 0x24404a800500fa 0x7c08f8318800b 0x17407083f68043 0x5401780cd00ce)))) (q (q (q (w 0xbf4094802b0066 0x10401e81190042 0x1c4026800d0692 0x1c03e801700ae) (w 0x2441f580370236 0x14022804b0276 0x46c00381ff010a 0x2441f5807d043e)) (q (w 0x14022804b0276 0x114025813b0702 0x20a002c091000a 0xb741a4833d003a) (w 0x1d401082e30086 0x21c08b811b003e 0x9c1e44007801a 0x1c17e812906d2))) (q (q (w 0x1e00680710236 0x3402080430069 0x12416b83b2802b 0x5401082fd00fe) (w 0x21c08b8007007a 0x14048800d00e2 0x1e402d8058800f 0x5610981d7018e)) (q (w 0x1b408081970035 0x5e063802d00ca 0x3c009803102dd 0xa740008055002e) (w 0x31c0eb80150236 0x1e41098037013a 0x3400280070726 0x1619880018122))))))) (q (q (q (q (w 0x23a003c0190699 0x1bc1a7400f8002 0x141aa80010546 0x16000834306a6) (w 0x12007c21f001d 0x16007800106de 0xcf4139808b0699 0xd541a782dd05b6)) (q (w 0x33c03b82e305ca 0x1408c8001003e 0xbd403d825e801f 0x25c00082ff001e) (w 0x7a007c03f0002 0x50c003811900c2 0x3c17f8005061a 0x2c1aa40078002))) (q (q (w 0x1e0008007001f 0x641a6808d00e5 0x14000801f03d6 0x6c417a4013800e) (w 0x1cc16a807503d2 0x234197835505c6 0x47400f8019069a 0x4c01f8005000e)) (q (w 0x6000800f0002 0x68c03480630005 0x1603f81b505aa 0x72a003c001021d) (w 0x40f940138002 0x5e00081f8802b 0x14a00dc0010075 0x4004401d8002)))) (q (q (q (w 0x8600080fa8013 0x40a012c00101ed 0x402340278002 0x600080228053) (w 0x8e00c800b0671 0x8c00480190689 0x9c01440098126 0x240118015009e)) (q (w 0xa6c0404007800e 0x440ae837d0756 0x341984009849e 0x9c00d400d831e) (w 0x340448013003a 0x6bc03581fa801b 0x4603e80250042 0x5a4144805f0331))) (q (q (w 0x8f4056801704e2 0x2bc098827902fa 0x8540d782d5000a 0x7c01280210006) (w 0x1600e8051000e 0x5f4002824f0001 0x44010800300a2 0x6ac006801d004a)) (q (w 0x60448007003e 0x24c0004003838a 0xce400483688003 0x2c0018001001e) (w 0x6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2746862 : (runProg 5 (evenMask 217) (s2746862,get4 s2746862 0) p2746862).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h44 h58 h59 h60 h64 h75 h76 h100 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u65 := Z2
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u60 (R u59 (R u57 Z3000 57) 59) 60)
  have u51 := (R u60 (R u59 (R u57 Z3001 57) 59) 60)
  have u43 := (R u60 (R u59 (R u57 Z3002 57) 59) 60)
  have u27 := (R u60 (R u59 (R u57 Z3003 57) 59) 60)
  have u124 := (R u60 Z3052 60)
  have u52 := (R u60 (R u59 (R u44 Z3060 44) 59) 60)
  have u69 := Z3894
  have good : Claims4 f s2746862 := ⟨⟨⟨⟨⟨(R u65 Z19 65),Z2371,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z827 u96 96),(R u120 Z2888 120),(R Z827 u96 96),(R Z827 u96 96)⟩,⟨(R (R Z1393 u75 75) u123 123),Z3952,(R (R Z1393 u75 75) u123 123),(R (R Z1393 u75 75) u123 123)⟩,(R u101 (R Z1904 u69 69) 101)⟩,⟨⟨(R u100 (R u76 Z176 76) 100),Z2465,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,⟨Z985,(R u121 Z2977 121),Z985,Z985⟩,⟨(R Z1550 u96 96),(R Z4024 u43 43),(R Z1550 u96 96),(R Z1550 u96 96)⟩,Z2046⟩,⟨⟨Z459,(R Z2641 u123 123),Z459,Z459⟩,⟨(R u85 Z1157 85),Z3206,(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z4102 u63 63),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u121 Z2109 121)⟩,⟨⟨Z650,Z2753,Z650,Z650⟩,⟨(R u121 Z1274 121),Z3570,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u100 Z1801 100),(R Z4141 u51 51),(R u100 Z1801 100),(R u100 Z1801 100)⟩,(R u101 Z2304 101)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2380,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u120 Z2909 120),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u85 Z1475 85),(R Z3971 u43 43),(R u85 Z1475 85),(R u85 Z1475 85)⟩,(R u101 Z1936 101)⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z2485,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,⟨Z1040,(R u121 Z2981 121),Z1040,Z1040⟩,⟨Z1595,(R Z4040 u43 43),Z1595,Z1595⟩,(R u120 Z2051 120)⟩,⟨⟨(R u76 Z489 76),(R Z2646 u123 123),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u85 Z1169 85),(R Z3258 u123 123),(R u85 Z1169 85),(R u85 Z1169 85)⟩,⟨(R u100 Z1751 100),(R Z4123 u63 63),(R u100 Z1751 100),(R u100 Z1751 100)⟩,Z2161⟩,⟨⟨(R Z772 u75 75),(R u120 Z2793 120),(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R (R (R Z1310 u25 25) u28 28) u58 58),Z3861,(R (R (R Z1310 u25 25) u28 28) u58 58),(R (R (R Z1310 u25 25) u28 28) u58 58)⟩,⟨(R u100 Z1847 100),(R (R Z4153 u51 51) u63 63),(R u100 Z1847 100),(R u100 Z1847 100)⟩,Z2329⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2414,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z929,(R u121 Z2932 121),Z929,Z929⟩,⟨(R u85 Z1493 85),(R Z3986 u27 27),(R u85 Z1493 85),(R u85 Z1493 85)⟩,(R u101 Z1985 101)⟩,⟨⟨Z353,Z2537,Z353,Z353⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u121 Z3137 121),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R Z1603 u96 96),(R (R Z4055 u27 27) u43 43),(R Z1603 u96 96),(R Z1603 u96 96)⟩,(R u100 Z2055 100)⟩,⟨⟨(R u76 Z500 76),(R u120 Z2680 120),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u120 Z1218 120),(R u120 Z3292 120),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z1755,(R Z4128 u43 43),Z1755,Z1755⟩,(R Z2167 u108 108)⟩,⟨⟨(R u32 Z780 32),Z2804,(R u32 Z780 32),(R u32 Z780 32)⟩,⟨Z1337,Z3879,Z1337,Z1337⟩,(R (R u100 Z1868 100) u108 108),Z2359⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2420,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z972,(R u121 Z2940 121),Z972,Z972⟩,⟨(R u32 Z1513 32),(R Z4004 u51 51),(R u32 Z1513 32),(R u32 Z1513 32)⟩,Z2009⟩,⟨⟨Z405,Z2590,Z405,Z405⟩,⟨(R u85 Z1107 85),Z3155,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R (R u32 (R Z1632 u28 28) 32) u64 64),(R (R Z4064 u27 27) u63 63),(R (R u32 (R Z1632 u28 28) 32) u64 64),(R (R u32 (R Z1632 u28 28) 32) u64 64)⟩,(R u121 Z2096 121)⟩,⟨⟨(R (R u76 (R Z613 u75 75) 76) u108 108),(R u101 (R u85 Z2736 85) 101),(R (R u76 (R Z613 u75 75) 76) u108 108),(R (R u76 (R Z613 u75 75) 76) u108 108)⟩,⟨(R Z1229 u96 96),Z3339,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u100 Z1796 100),(R Z4134 u51 51),(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R (R (R Z2220 u75 75) u108 108) u123 123)⟩,⟨⟨(R u76 Z810 76),(R u120 Z2840 120),(R u76 Z810 76),(R u76 Z810 76)⟩,⟨(R Z1389 u123 123),Z3910,(R Z1389 u123 123),(R Z1389 u123 123)⟩,(R u101 Z1890 101),Z2367⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2372,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u120 Z2906 120),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u76 Z1423 76),(R Z3954 u51 51),(R u76 Z1423 76),(R u76 Z1423 76)⟩,(R u101 Z1932 101)⟩,⟨⟨(R u76 Z181 76),Z2470,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z989,(R u121 Z2978 121),Z989,Z989⟩,⟨Z1553,Z4025,Z1553,Z1553⟩,(R u100 Z2048 100)⟩,⟨⟨Z478,(R Z2642 u123 123),Z478,Z478⟩,⟨(R u85 Z1158 85),Z3207,(R u85 Z1158 85),(R u85 Z1158 85)⟩,⟨Z1712,(R Z4114 u43 43),Z1712,Z1712⟩,Z2112⟩,⟨⟨Z651,(R u120 Z2790 120),Z651,Z651⟩,⟨(R u121 Z1277 121),Z3615,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1808,(R Z4147 u63 63),Z1808,Z1808⟩,(R u101 Z2313 101)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2409,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z883,(R u120 Z2910 120),Z883,Z883⟩,⟨(R u85 Z1487 85),Z3972,(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R u101 Z1937 101)⟩,⟨⟨Z288,(R Z2486 u108 108),Z288,Z288⟩,⟨(R u85 Z1060 85),(R u121 Z2982 121),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1597,(R Z4043 u51 51),Z1597,Z1597⟩,Z2052⟩,⟨⟨(R u76 Z496 76),(R u120 Z2674 120),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u85 Z1170 85),(R Z3259 u123 123),(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨(R u100 Z1752 100),(R Z4124 u43 43),(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R Z2164 u108 108)⟩,⟨⟨(R Z773 u75 75),(R u120 Z2794 120),(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R (R (R Z1311 u25 25) u28 28) u58 58),Z3874,(R (R (R Z1311 u25 25) u28 28) u58 58),(R (R (R Z1311 u25 25) u28 28) u58 58)⟩,⟨(R (R u100 Z1865 100) u108 108),(R Z4161 u63 63),(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,Z2345⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2415,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z930,(R u121 Z2933 121),Z930,Z930⟩,⟨Z1496,Z3992,Z1496,Z1496⟩,(R u101 Z1995 101)⟩,⟨⟨Z401,(R (R (R Z2565 u49 49) u52 52) u58 58),Z401,Z401⟩,⟨(R u85 Z1103 85),(R u121 Z3143 121),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R (R u32 (R Z1628 u28 28) 32) u64 64),(R Z4056 u27 27),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R u32 (R Z1628 u28 28) 32) u64 64)⟩,(R u120 (R u100 Z2056 100) 120)⟩,⟨⟨(R u76 Z501 76),(R u120 (R u100 Z2685 100) 120),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u120 Z1221 120),Z3293,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z1757,(R Z4131 u43 43),Z1757,Z1757⟩,(R Z2169 u108 108)⟩,⟨⟨(R u32 Z785 32),(R u120 Z2837 120),(R u32 Z785 32),(R u32 Z785 32)⟩,⟨Z1338,(R Z3902 u27 27),Z1338,Z1338⟩,(R (R u100 Z1869 100) u108 108),Z2361⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2425,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z980,(R u121 Z2942 121),Z980,Z980⟩,⟨(R u32 Z1516 32),Z4008,(R u32 Z1516 32),(R u32 Z1516 32)⟩,(R u100 Z2042 100)⟩,⟨⟨(R u65 Z441 65),Z2591,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u85 Z1109 85),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z4084 u43 43),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u121 Z2100 121)⟩,⟨⟨(R (R u76 (R Z614 u75 75) 76) u108 108),(R u101 (R u85 Z2742 85) 101),(R (R u76 (R Z614 u75 75) 76) u108 108),(R (R u76 (R Z614 u75 75) 76) u108 108)⟩,⟨(R u121 Z1265 121),Z3510,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u100 Z1797 100),Z4136,(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R (R (R Z2221 u75 75) u108 108) u123 123)⟩,⟨⟨(R u76 Z814 76),(R u120 Z2841 120),(R u76 Z814 76),(R u76 Z814 76)⟩,⟨(R (R Z1390 u75 75) u123 123),Z3916,(R (R Z1390 u75 75) u123 123),(R (R Z1390 u75 75) u123 123)⟩,(R u101 Z1894 101),Z2368⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2373,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u120 Z2907 120),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u76 Z1428 76),Z3959,(R u76 Z1428 76),(R u76 Z1428 76)⟩,(R u101 Z1933 101)⟩,⟨⟨(R u100 (R u76 Z182 76) 100),(R Z2482 u108 108),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R (R Z1011 u28 28) u52 52),(R u121 Z2979 121),(R (R Z1011 u28 28) u52 52),(R (R Z1011 u28 28) u52 52)⟩,⟨Z1591,(R Z4027 u51 51),Z1591,Z1591⟩,(R u120 (R u100 Z2049 100) 120)⟩,⟨⟨(R u76 Z486 76),(R Z2644 u123 123),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u85 Z1166 85),Z3208,(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨(R u100 Z1749 100),(R Z4117 u51 51),(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2117⟩,⟨⟨(R Z669 u69 69),(R u120 Z2791 120),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u121 Z1280 121),Z3616,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z1809,(R Z4149 u51 51),Z1809,Z1809⟩,(R u101 Z2320 101)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2411,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z898,(R u120 Z2911 120),Z898,Z898⟩,⟨(R u85 Z1488 85),Z3979,(R u85 Z1488 85),(R u85 Z1488 85)⟩,(R u101 Z1938 101)⟩,⟨⟨(R Z349 u69 69),(R Z2487 u108 108),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u85 Z1062 85),(R Z2998 u124 124),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨Z1598,(R Z4049 u63 63),Z1598,Z1598⟩,(R u120 Z2053 120)⟩,⟨⟨(R u76 Z498 76),(R u100 Z2676 100),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1182,(R Z3260 u123 123),Z1182,Z1182⟩,⟨(R u100 Z1753 100),(R Z4125 u43 43),(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R Z2165 u108 108)⟩,⟨⟨(R Z775 u75 75),(R u120 Z2795 120),(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1325,Z3875,Z1325,Z1325⟩,⟨(R (R u100 Z1866 100) u108 108),(R Z4167 u63 63),(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,Z2356⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2416,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z936,(R u121 Z2934 121),Z936,Z936⟩,⟨Z1500,(R Z3998 u43 43),Z1500,Z1500⟩,(R u101 Z1996 101)⟩,⟨⟨Z402,Z2588,Z402,Z402⟩,⟨(R u85 Z1104 85),(R u121 Z3144 121),(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨(R (R u32 (R Z1629 u28 28) 32) u64 64),(R (R Z4058 u27 27) u51 51),(R (R u32 (R Z1629 u28 28) 32) u64 64),(R (R u32 (R Z1629 u28 28) 32) u64 64)⟩,(R u120 Z2057 120)⟩,⟨⟨Z510,(R u100 Z2689 100),Z510,Z510⟩,⟨(R u120 Z1224 120),(R u120 Z3298 120),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z1758,(R (R Z4132 u43 43) u63 63),Z1758,Z1758⟩,(R (R Z2217 u108 108) u123 123)⟩,⟨⟨(R u32 Z791 32),(R u120 Z2838 120),(R u32 Z791 32),(R u32 Z791 32)⟩,⟨Z1339,(R Z3908 u43 43),Z1339,Z1339⟩,(R (R u100 Z1870 100) u108 108),Z2362⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2427,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z982,(R u121 Z2944 121),Z982,Z982⟩,⟨Z1519,(R Z4016 u63 63),Z1519,Z1519⟩,(R u120 (R u100 Z2043 100) 120)⟩,⟨⟨(R u65 Z450 65),Z2593,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u85 Z1111 85),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z4086,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u121 Z2102 121)⟩,⟨⟨(R (R u76 (R Z615 u75 75) 76) u108 108),(R u101 (R u85 Z2745 85) 101),(R (R u76 (R Z615 u75 75) 76) u108 108),(R (R u76 (R Z615 u75 75) 76) u108 108)⟩,⟨(R u121 Z1268 121),Z3564,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u100 Z1799 100),Z4139,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R (R Z2222 u75 75) u123 123)⟩,⟨⟨(R u76 Z816 76),Z2849,(R u76 Z816 76),(R u76 Z816 76)⟩,⟨(R (R Z1391 u75 75) u123 123),(R Z3917 u63 63),(R (R Z1391 u75 75) u123 123),(R (R Z1391 u75 75) u123 123)⟩,(R u101 Z1896 101),Z2369⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2379,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u120 Z2908 120),(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z3960 u63 63),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,(R u101 Z1934 101)⟩,⟨⟨(R u100 (R u76 Z185 76) 100),(R Z2483 u108 108),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1039,(R u121 Z2980 121),Z1039,Z1039⟩,⟨Z1592,(R Z4033 u63 63),Z1592,Z1592⟩,(R u100 Z2050 100)⟩,⟨⟨(R u76 Z488 76),(R Z2645 u123 123),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u85 Z1167 85),Z3210,(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨(R u100 Z1750 100),Z4119,(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R u44 Z2130 44)⟩,⟨⟨Z724,(R u120 Z2792 120),Z724,Z724⟩,⟨Z1288,Z3783,Z1288,Z1288⟩,⟨Z1811,(R Z4152 u51 51),Z1811,Z1811⟩,Z2325⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2413,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z927,(R u121 Z2931 121),Z927,Z927⟩,⟨(R u85 Z1490 85),(R Z3980 u63 63),(R u85 Z1490 85),(R u85 Z1490 85)⟩,(R u101 Z1940 101)⟩,⟨⟨(R Z352 u69 69),(R u121 Z2516 121),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 Z1066 85),(R u121 Z3132 121),(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨(R Z1600 u96 96),(R Z4052 u27 27),(R Z1600 u96 96),(R Z1600 u96 96)⟩,(R u120 (R u100 Z2054 100) 120)⟩,⟨⟨(R u76 Z499 76),(R u120 (R u100 Z2679 100) 120),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u32 Z1199 32),(R Z3262 u123 123),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R u100 Z1754 100),(R (R Z4126 u43 43) u51 51),(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R Z2166 u108 108)⟩,⟨⟨Z777,Z2797,Z777,Z777⟩,⟨Z1328,Z3876,Z1328,Z1328⟩,(R u100 Z1867 100),Z2358⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2418,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z971,(R u121 Z2939 121),Z971,Z971⟩,⟨(R u32 Z1512 32),Z4000,(R u32 Z1512 32),(R u32 Z1512 32)⟩,(R u101 Z1997 101)⟩,⟨⟨Z403,Z2589,Z403,Z403⟩,⟨(R u85 Z1106 85),(R u121 Z3150 121),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),(R Z4063 u27 27),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,(R u121 Z2093 121)⟩,⟨⟨(R u76 Z605 76),(R u120 (R u100 Z2692 100) 120),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u120 Z1227 120),(R u120 Z3304 120),(R u120 Z1227 120),(R u120 Z1227 120)⟩,⟨Z1763,Z4133,Z1763,Z1763⟩,(R (R (R Z2219 u75 75) u108 108) u123 123)⟩,⟨⟨(R u32 Z797 32),(R u120 Z2839 120),(R u32 Z797 32),(R u32 Z797 32)⟩,⟨Z1372,Z3909,Z1372,Z1372⟩,(R u101 Z1889 101),Z2366⟩⟩,⟨⟨⟨(R u76 Z175 76),Z2435,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z983,(R (R u121 Z2945 121) u123 123),Z983,Z983⟩,⟨Z1544,Z4023,Z1544,Z1544⟩,(R u120 Z2045 120)⟩,⟨⟨(R Z455 u75 75),Z2630,(R Z455 u75 75),(R Z455 u75 75)⟩,⟨(R u85 Z1156 85),Z3205,(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z4090 u51 51),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u121 Z2106 121)⟩,⟨⟨(R (R u76 (R Z616 u75 75) 76) u108 108),(R u101 (R u85 Z2746 85) 101),(R (R u76 (R Z616 u75 75) 76) u108 108),(R (R u76 (R Z616 u75 75) 76) u108 108)⟩,⟨(R u121 Z1271 121),Z3566,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u100 Z1800 100),(R Z4140 u63 63),(R u100 Z1800 100),(R u100 Z1800 100)⟩,(R u60 (R u44 Z2235 44) 60)⟩,⟨⟨(R u76 Z821 76),Z2858,(R u76 Z821 76),(R u76 Z821 76)⟩,⟨(R (R Z1392 u75 75) u123 123),(R Z3951 u43 43),(R (R Z1392 u75 75) u123 123),(R (R Z1392 u75 75) u123 123)⟩,(R u101 Z1898 101),Z2370⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2746862 ok2746862)
