import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2743052 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342667) (lf 57349) (lf 57349)) (node (lf 1044931881915957384) (lf 139654620758136) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 14027432133) (lf 1925227)) (node (node (lf 17043571204103) (lf 3441021) (lf 17043571204103) (lf 17043571204103)) (lf 132503030833321) (lf 1728595) (lf 13577312605488510992464)) (node (node (lf 1761415) (lf 98966650126366) (lf 1761415) (lf 1761415)) (lf 16980091061) (lf 69825364451415) (lf 17114833147)) (node (node (lf 88521357631633) (lf 15435874371) (lf 88521357631633) (lf 88521357631633)) (lf 1630279) (lf 1062977070778040484) (lf 3375365))) (node (node (node (lf 78582687194285503361908741) (lf 3342685) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 7315234853) (lf 7449862223) (lf 68726792429645)) (node (node (lf 82209907429036952849072136) (lf 13087408144) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 4094074931) (lf 12618104422856248672326) (lf 9445818463007429755056)) (node (node (lf 102815008792731) (lf 548899) (lf 102815008792731) (lf 102815008792731)) (lf 1564847) (lf 140202699579599) (lf 141304224653501)) (node (node (lf 303139) (lf 126457259802696) (lf 303139) (lf 303139)) (lf 127008023044231) (lf 1071984270166769830) (lf 3522841))) (node (node (node (lf 13745036271621) (lf 3359079) (lf 13745036271621) (lf 13745036271621)) (lf 3288719375) (lf 62128917192783) (lf 9298226494919463764140)) (node (node (lf 1220629) (lf 10201096216) (lf 1220629) (lf 1220629)) (lf 3557105689) (lf 68725987057755) (lf 2056403)) (node (node (lf 85837127663781805736280084) (lf 109962437656616) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 17248542897) (lf 1585320401457250336) (lf 1153061709118554302)) (node (node (lf 125356406571173) (lf 125359358771296) (lf 125356406571173) (lf 125356406571173)) (lf 128106595147973) (lf 66527500738633) (lf 3309867))) (node (node (node (lf 110512261111943) (lf 3506545) (lf 110512261111943) (lf 110512261111943)) (lf 16040452239) (lf 132505178595473) (lf 140203907735727)) (node (node (lf 810733705035423890) (lf 98966515908636) (lf 810733705035423890) (lf 810733705035423890)) (lf 33539064504349) (lf 15101304989) (lf 8523800663)) (node (node (lf 10551960982613844549658) (lf 125356405981236) (lf 10551960982613844549658) (lf 10551960982613844549658)) (lf 811075) (lf 6913040483) (lf 141304224686305)) (node (node (lf 3288670247) (lf 15772467302) (lf 3288670247) (lf 3288670247)) (lf 1925325) (lf 128108608430249) (lf 3227973)))) (node (node (node (node (lf 286727) (lf 3178833) (lf 286727) (lf 286727)) (lf 1433773) (lf 15906480325) (lf 1007723)) (node (node (lf 9961593105864873598982) (lf 3359103) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 11879653521) (lf 1794259) (lf 141303419363565)) (node (node (lf 1677893641) (lf 117658348077086) (lf 1677893641) (lf 1677893641)) (lf 103915996946589) (lf 69825364418591) (lf 17114816699)) (node (node (lf 10805829777) (lf 1925315) (lf 10805829777) (lf 10805829777)) (lf 47833655336967) (lf 1892455) (lf 3383707))) (node (node (node (lf 4764852231) (lf 3440993) (lf 4764852231) (lf 4764852231)) (lf 11879686285) (lf 14966989007) (lf 110016824881924623630434348)) (node (node (lf 7674638247921714299016) (lf 125353990062096) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 93091568025196665124454420) (lf 1540295950055694406) (lf 1007735)) (node (node (lf 837756402579759250) (lf 15033172003) (lf 837756402579759250) (lf 837756402579759250)) (lf 17114325167) (lf 8265145767599913156766) (lf 1153060609606910140)) (node (node (lf 1351717) (lf 136352864600136) (lf 1351717) (lf 1351717)) (lf 8486466157489704943750) (lf 66527500755045) (lf 3440927))) (node (node (node (lf 40133852209157) (lf 3506535) (lf 40133852209157) (lf 40133852209157)) (lf 7449468967) (lf 62128917192781) (lf 62129856897071)) (node (node (lf 29139004497941) (lf 123155503644696) (lf 29139004497941) (lf 29139004497941)) (lf 171527303921688) (lf 53332555702301) (lf 1728691)) (node (node (lf 121506840682651) (lf 126455112319016) (lf 121506840682651) (lf 121506840682651)) (lf 17248526497) (lf 123710025212065) (lf 141304359002361)) (node (node (lf 11745435815) (lf 131956428636256) (lf 11745435815) (lf 11745435815)) (lf 128107132035269) (lf 66528037642281) (lf 3326257))) (node (node (node (lf 110512261243017) (lf 3375481) (lf 110512261243017) (lf 110512261243017)) (lf 62125695688721) (lf 132506252353741) (lf 131407143362735)) (node (node (lf 10671562887) (lf 117658213859356) (lf 10671562887) (lf 10671562887)) (lf 68723570810925) (lf 16980353181) (lf 1693419988264583272)) (node (node (lf 8191210140627843104910) (lf 131953475846196) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 1859779) (lf 1876069) (lf 17249018097)) (node (node (lf 7046832169) (lf 139653412798566) (lf 7046832169) (lf 7046832169)) (lf 1794243) (lf 136904835899593) (lf 3227975)))) (node (node (node (node (lf 1597587) (lf 3473751) (lf 1597587) (lf 1597587)) (lf 1925295) (lf 1695823) (lf 2056427)) (node (node (lf 96217938927759) (lf 3473791) (lf 96217938927759) (lf 96217938927759)) (lf 8855234388183685070992) (lf 14832672917) (lf 141303419347153)) (node (node (lf 10805780617) (lf 10604077086) (lf 10805780617) (lf 10805780617)) (lf 9298010295745849426076) (lf 123710025195679) (lf 14020088513050675347548)) (node (node (lf 10805813401) (lf 16644595832) (lf 10805813401) (lf 10805813401)) (lf 98531217785703672605851654) (lf 108203214755541699262988326) (lf 3522833))) (node (node (node (lf 11208302727) (lf 3539297) (lf 11208302727) (lf 11208302727)) (lf 15906218149) (lf 16040714439) (lf 139104396091597)) (node (node (lf 1204243) (lf 136349106503696) (lf 1204243) (lf 1204243)) (lf 103366241173668) (lf 6241869907) (lf 1007715)) (node (node (lf 1286173) (lf 1925155) (lf 1286173) (lf 1286173)) (lf 12819226783) (lf 9371950412022486253726) (lf 2089087)) (node (node (lf 55528894275589) (lf 125358687682646) (lf 55528894275589) (lf 55528894275589)) (lf 57729796874311) (lf 62129454243913) (lf 3227943))) (node (node (node (lf 40134926016521) (lf 3285391) (lf 40134926016521) (lf 40134926016521)) (lf 11879702695) (lf 62127843385361) (lf 69826438291503)) (node (node (lf 99516071190675) (lf 15771828248) (lf 99516071190675) (lf 99516071190675)) (lf 4094124083) (lf 12839492372788972978204) (lf 8121131061)) (node (node (lf 8117288054694580748428) (lf 136350717116456) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 140750240579744) (lf 123709890896033) (lf 141304358969585)) (node (node (lf 15503532199) (lf 126459138850916) (lf 15503532199) (lf 15503532199)) (lf 1044945627757707400) (lf 136904835916005) (lf 3326265))) (node (node (node (lf 1155085) (lf 3473785) (lf 1155085) (lf 1155085)) (lf 11215841098488869093392) (lf 132505178546321) (lf 9372026984762365821102)) (node (node (lf 14429659271) (lf 10469859356) (lf 14429659271) (lf 14429659271)) (lf 12685107381) (lf 53332690034775) (lf 2040040)) (node (node (lf 53328528793629) (lf 13422362691) (lf 53328528793629) (lf 53328528793629)) (lf 55530505150469) (lf 107598382910851810972958756) (lf 3162371)) (node (node (lf 128104447402149) (lf 16644923512) (lf 128104447402149) (lf 128104447402149)) (lf 6241787981) (lf 136905372803241) (lf 3424585)))) (node (node (node (node (lf 2483134469) (lf 3391835) (lf 2483134469) (lf 2483134469)) (lf 3288703013) (lf 5436465167) (lf 62129722662957)) (node (node (lf 927837190414786694) (lf 85771570872336) (lf 927837190414786694) (lf 927837190414786694)) (lf 12148170899) (lf 120960373522580) (lf 9445818464107210014896)) (node (node (lf 32437673631771) (lf 138549069316126) (lf 32437673631771) (lf 32437673631771)) (lf 1432179320012783646) (lf 123710025097375) (lf 114852565098911132447113276)) (node (node (lf 123705863905425) (lf 17047249022) (lf 123705863905425) (lf 123705863905425)) (lf 127008023060679) (lf 128108608413863) (lf 3408153))) (node (node (node (lf 1630343) (lf 3424613) (lf 1630343) (lf 1630343)) (lf 8707709976289488437388) (lf 8781650092566125265038) (lf 139104127590573)) (node (node (lf 14161191059) (lf 86871619387416) (lf 14161191059) (lf 14161191059)) (lf 103366241058964) (lf 16846135515) (lf 811059)) (node (node (lf 51129505521685) (lf 17046683683) (lf 51129505521685) (lf 51129505521685)) (lf 12819341489) (lf 1585320401457348688) (lf 14093884496544365527102)) (node (node (lf 125906229469349) (lf 131955757547606) (lf 125906229469349) (lf 125906229469349)) (lf 12101424440460528091144) (lf 57731273269289) (lf 3522857))) (node (node (node (lf 92918464454791) (lf 3408241) (lf 92918464454791) (lf 92918464454791)) (lf 11745419407) (lf 132505178595529) (lf 140203907735783)) (node (node (lf 99516339658901) (lf 139648178307096) (lf 99516339658901) (lf 99516339658901)) (lf 16845873339) (lf 14832853149) (lf 8523817079)) (node (node (lf 8117414157133615890572) (lf 13087703092) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1597507) (lf 1153045214564941984) (lf 17249067233)) (node (node (lf 15503515783) (lf 136354743648356) (lf 15503515783) (lf 15503515783)) (lf 12175328519692063703106) (lf 132506789404873) (lf 3309887))) (node (node (node (lf 112710479126669) (lf 3219847) (lf 112710479126669) (lf 112710479126669)) (lf 11879702673) (lf 8855378520966094717072) (lf 62129856946257)) (node (node (lf 1761427) (lf 138548935098396) (lf 1761427) (lf 1761427)) (lf 139100906021045) (lf 53332690001951) (lf 8389615707)) (node (node (lf 18143888220177) (lf 15033172035) (lf 18143888220177) (lf 18143888220177)) (lf 125907840344261) (lf 130307766132901) (lf 3260675)) (node (node (lf 128104447385737) (lf 136355548954736) (lf 128104447385737) (lf 128104447385737)) (lf 7315497029) (lf 9150666052579048063144) (lf 3195211))))) (node (node (node (node (node (lf 155653) (lf 3391821) (lf 155653) (lf 155653)) (node (lf 1044931881915941000) (lf 139654889193596) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 14832771277) (lf 893035)) (node (node (lf 25840603766799) (lf 3473789) (lf 25840603766799) (lf 25840603766799)) (lf 11879686289) (lf 6107619411) (lf 13577312605488510992432)) (node (node (lf 963857191877623942) (lf 10603749406) (lf 963857191877623942) (lf 963857191877623942)) (lf 12684992669) (lf 52232909938719) (lf 16980599003)) (node (node (lf 10805829789) (lf 15436636262) (lf 10805829789) (lf 10805829789)) (lf 47834058006599) (lf 1044961022799544484) (lf 3391749))) (node (node (node (lf 1105927) (lf 3318163) (lf 1105927) (lf 1105927)) (lf 7315365933) (lf 7449731087) (lf 68726792429613)) (node (node (lf 114909770817673) (lf 109960827043856) (lf 114909770817673) (lf 114909770817673)) (lf 33538661834789) (lf 1540282755446358086) (lf 974965)) (node (node (lf 102814874558611) (lf 1597475) (lf 102814874558611) (lf 102814874558611)) (lf 1564831) (lf 140202699579551) (lf 141304224522429)) (node (node (lf 319523) (lf 13422649416) (lf 319523) (lf 319523)) (lf 7896134315035445444742) (lf 1071983720075411622) (lf 3326235))) (node (node (node (lf 22541129293829) (lf 3408231) (lf 22541129293829) (lf 22541129293829)) (lf 7449485359) (lf 53331750412305) (lf 1957999)) (node (node (lf 15944596496403) (lf 13087473688) (lf 15944596496403) (lf 15944596496403)) (lf 8120606761) (lf 53332555816989) (lf 2056371)) (node (node (lf 85837127663781805736230924) (lf 117659019165736) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 17248542881) (lf 1585320401323032608) (lf 1153061709118423230)) (node (node (lf 1368103) (lf 126458870415456) (lf 1368103) (lf 1368103)) (lf 110514274869385) (lf 66527500738601) (lf 3326251))) (node (node (node (lf 92919001391241) (lf 3359091) (lf 92919001391241) (lf 92919001391241)) (lf 8781505959783715618958) (lf 123709085556937) (lf 132507191861423)) (node (node (lf 10671562899) (lf 10469531676) (lf 10671562899) (lf 10671562899)) (lf 68723570860085) (lf 139103322218701) (lf 7986798679)) (node (node (lf 10551960982613844549646) (lf 126455917625396) (lf 10551960982613844549646) (lf 10551960982613844549646)) (lf 1614019) (lf 106993846205060452603936802) (lf 17249050865)) (node (node (lf 2751782921) (lf 131956831289446) (lf 2751782921) (lf 2751782921)) (lf 1695939) (lf 136905372803301) (lf 3293509)))) (node (node (node (node (lf 9518817198302440767492) (lf 3359063) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1532077) (lf 15906611405) (lf 1941739)) (node (node (lf 87420906365063) (lf 3383707) (lf 87420906365063) (lf 87420906365063)) (lf 16174686377) (lf 1728659) (lf 132507192107217)) (node (node (lf 2214797321) (lf 123155906297886) (lf 2214797321) (lf 2214797321)) (lf 139100905971885) (lf 69825364353055) (lf 9372081034554964132026)) (node (node (lf 123705863954577) (lf 16107044931) (lf 123705863954577) (lf 123705863954577)) (lf 56630687948871) (lf 61029942616135) (lf 3178761))) (node (node (node (lf 4765048839) (lf 3473761) (lf 4765048839) (lf 4765048839)) (lf 15906250925) (lf 16040730831) (lf 139104396091621)) (node (node (lf 7674638256168252850316) (lf 126453501706256) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 103915996995749) (lf 14967038151) (lf 974947)) (node (node (lf 981871590655615122) (lf 15301640227) (lf 981871590655615122) (lf 981871590655615122)) (lf 17114325151) (lf 9371954918371161194654) (lf 1153060609606779068)) (node (node (lf 55528357437477) (lf 138551887888456) (lf 55528357437477) (lf 55528357437477)) (lf 1646665) (lf 57731273498697) (lf 3522847))) (node (node (node (lf 40134925950981) (lf 3178861) (lf 40134925950981) (lf 40134925950981)) (lf 4228243471) (lf 53331750395921) (lf 69826572574799)) (node (node (lf 29138736029701) (lf 125354526933016) (lf 29138736029701) (lf 29138736029701)) (lf 171531867422760) (lf 68725987057693) (lf 137454121795762)) (node (node (lf 121506840682645) (lf 11275165736) (lf 121506840682645) (lf 121506840682645)) (lf 17248428193) (lf 123710025113761) (lf 141304359002353)) (node (node (lf 96218610196615) (lf 136354475212896) (lf 96218610196615) (lf 96218610196615)) (lf 1044949476249747652) (lf 62129453998121) (lf 3391797))) (node (node (node (lf 756688309946753158) (lf 3408249) (lf 756688309946753158) (lf 756688309946753158)) (lf 62125695672361) (lf 123709085556881) (lf 140203773255855)) (node (node (lf 1302681) (lf 123155772080156) (lf 1302681) (lf 1302681)) (lf 68723570810909) (lf 139103053652125) (lf 17181909224)) (node (node (lf 1318945) (lf 136351522422836) (lf 1318945) (lf 1318945)) (lf 1613893) (lf 59930162274341) (lf 17249018081)) (node (node (lf 89464347790445215167578120) (lf 16107044971) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 1925339) (lf 136904835899561) (lf 3342663)))) (node (node (node (node (lf 13020315782) (lf 3490135) (lf 13020315782) (lf 13020315782)) (lf 1925307) (lf 5436465223) (lf 1941613)) (node (node (lf 113810124972175) (lf 3506559) (lf 113810124972175) (lf 113810124972175)) (lf 1466419) (lf 14765670596) (lf 141303419347121)) (node (node (lf 87971199090824) (lf 15771877406) (lf 87971199090824) (lf 87971199090824)) (lf 1564735) (lf 123710025162959) (lf 14020088513050675347516)) (node (node (lf 10805813393) (lf 16912449603) (lf 10805813393) (lf 10805813393)) (lf 118211393167559) (lf 108203214782563847118569510) (lf 3227925))) (node (node (node (lf 13355786375) (lf 3309923) (lf 13355786375) (lf 13355786375)) (lf 12684992653) (lf 13893165199) (lf 139104396091565)) (node (node (lf 1220755) (lf 138548129792016) (lf 1220755) (lf 1220755)) (lf 103366241173652) (lf 104576584825608357357961242) (lf 1007699)) (node (node (lf 33537319477275) (lf 16107044899) (lf 33537319477275) (lf 33537319477275)) (lf 17114325167) (lf 1843297) (lf 14093884496544902529118)) (node (node (lf 88253503491431971867082756) (lf 126458199326806) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 44535120453641) (lf 62129454243881) (lf 3309863))) (node (node (node (lf 40134926082057) (lf 3309935) (lf 40134926082057) (lf 40134926082057)) (lf 12819243183) (lf 62128917192721) (lf 110620845065368920025317422)) (node (node (lf 10268876947) (lf 131951596797976) (lf 10268876947) (lf 10268876947)) (lf 12819341499) (lf 15101305051) (lf 8389566565)) (node (node (lf 8117414157133615939732) (lf 138549740404776) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1153025970829394080) (lf 141302345474209) (lf 141304358969569)) (node (node (lf 127004935774343) (lf 15301697636) (lf 127004935774343) (lf 127004935774343)) (lf 1044949476249747592) (lf 128108608659657) (lf 3178813))) (node (node (node (lf 15944059559941) (lf 3506553) (lf 15944059559941) (lf 15944059559941)) (lf 11216124826914795126824) (lf 132506252353681) (lf 9372022478413690945710)) (node (node (lf 1761433) (lf 15771861020) (lf 1761433) (lf 1761433)) (lf 12685107357) (lf 69825498701915) (lf 17181909224)) (node (node (lf 18144022437905) (lf 13423370312) (lf 18144022437905) (lf 18144022437905)) (lf 11953832472922519257092) (lf 107598678058756990325784612) (lf 3187075)) (node (node (lf 128104984289447) (lf 16913358972) (lf 128104984289447) (lf 128104984289447)) (lf 7315529805) (lf 132506789159081) (lf 3457353)))) (node (node (node (node (lf 2483200005) (lf 3440987) (lf 2483200005) (lf 2483200005)) (lf 4094042157) (lf 6375989319) (lf 68727060930637)) (node (node (lf 927837191354310790) (lf 86871082516496) (lf 927837191354310790) (lf 927837191354310790)) (lf 1532083) (lf 14765555860) (lf 8892402629997261095088)) (node (node (lf 50029859676187) (lf 139648580960286) (lf 50029859676187) (lf 50029859676187)) (lf 1564859) (lf 140202833862815) (lf 14020088509751603462204)) (node (node (lf 15100813465) (lf 117661166649416) (lf 15100813465) (lf 15100813465)) (lf 118210990497927) (lf 1071984270166999238) (lf 3424537))) (node (node (node (lf 13356032135) (lf 3457381) (lf 13356032135) (lf 13356032135)) (lf 1433647) (lf 1712209) (lf 130307497500845)) (node (node (lf 1269907) (lf 10200834072) (lf 1269907) (lf 1269907)) (lf 1564851) (lf 16846151899) (lf 679987)) (node (node (lf 51131384602653) (lf 98967321215016) (lf 51131384602653) (lf 51131384602653)) (lf 12819341473) (lf 12986944728738600452128) (lf 14093884494345342271550)) (node (node (lf 125906229502117) (lf 136353804124246) (lf 125906229502117) (lf 125906229502117)) (lf 12101532526851584983048) (lf 66528037642341) (lf 3162411))) (node (node (node (lf 110510650499207) (lf 3441009) (lf 110510650499207) (lf 110510650499207)) (lf 16040452263) (lf 114912858284177) (lf 132507192058063)) (node (node (lf 10537345173) (lf 86871887822876) (lf 10537345173) (lf 10537345173)) (lf 12819325083) (lf 139103053766813) (lf 8121147495)) (node (node (lf 1302559) (lf 109963242962996) (lf 1302559) (lf 1302559)) (lf 565315) (lf 1153045214564843680) (lf 141304224751857)) (node (node (lf 1035923583082487942) (lf 138553766936676) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 1695949) (lf 132506789404841) (lf 3350935))) (node (node (node (lf 112161729937549) (lf 3375485) (lf 112161729937549) (lf 112161729937549)) (lf 16174686383) (lf 8855446076609906966672) (lf 62129722695761)) (node (node (lf 1302663) (lf 139648446742556) (lf 1302663) (lf 1302663)) (lf 139100906021021) (lf 69825498701903) (lf 8389615675)) (node (node (lf 53328528777241) (lf 15033983072) (lf 53328528777241) (lf 53328528777241)) (lf 15369576645) (lf 128108474179749) (lf 3293443)) (node (node (lf 792726454291169416) (lf 138554572243056) (lf 792726454291169416) (lf 792726454291169416)) (lf 7315628109) (lf 8855486620552901755048) (lf 3244363))))) (node (node (node (node (node (lf 286725) (lf 3490125) (lf 286725) (lf 286725)) (lf 368675) (lf 15906513101) (lf 909419)) (node (node (lf 43432789811215) (lf 3506557) (lf 43432789811215) (lf 43432789811215)) (lf 16174686381) (lf 5839151123) (lf 13577312605488242360368)) (node (node (lf 1253401) (lf 13087522846) (lf 1253401) (lf 1253401)) (lf 16980091053) (lf 69825364451359) (lf 16980598971)) (node (node (lf 10805829785) (lf 1925187) (lf 10805829785) (lf 10805829785)) (lf 56630151028807) (lf 1062975421309026468) (lf 3416479))) (node (node (node (lf 4764803079) (lf 3375457) (lf 4764803079) (lf 4764803079)) (lf 11879686309) (lf 100949364644900102929432590) (lf 68726792233005)) (node (node (lf 6493974569610265067656) (lf 117657408552976) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4094074917) (lf 1540295950055694418) (lf 1007733)) (node (node (lf 120407060603027) (lf 13422362659) (lf 120407060603027) (lf 120407060603027)) (lf 2089151) (lf 140202699514015) (lf 139104127525053)) (node (node (lf 417827) (lf 15772221512) (lf 417827) (lf 417827)) (lf 8486430125394151096454) (lf 1908841) (lf 3391773))) (node (node (node (lf 40133315338245) (lf 3424615) (lf 40133315338245) (lf 40133315338245)) (lf 4228243495) (lf 53331750395977) (lf 69826572574823)) (node (node (lf 29138736029715) (lf 109961363914776) (lf 29138736029715) (lf 29138736029715)) (lf 8120606745) (lf 68725718605853) (lf 1859795)) (node (node (lf 88521223397525) (lf 123156577386536) (lf 88521223397525) (lf 88521223397525)) (lf 12685025441) (lf 123710025212113) (lf 1153061708313116862)) (node (node (lf 10846892702916925472774) (lf 15033262176) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 114912455614601) (lf 57731139051561) (lf 3178801))) (node (node (node (lf 110511187435657) (lf 3391859) (lf 110511187435657) (lf 110511187435657)) (lf 1450033) (lf 132505178579145) (lf 140203773452495)) (node (node (lf 1253523) (lf 13087506460) (lf 1253523) (lf 1253523)) (lf 68723570860061) (lf 16980353229) (lf 2039929)) (node (node (lf 10805829787) (lf 12080472116) (lf 10805829787) (lf 10805829787)) (lf 1630403) (lf 15504023779) (lf 17249050849)) (node (node (lf 3288670245) (lf 136354877866086) (lf 3288670245) (lf 3288670245)) (lf 1794255) (lf 132506789388489) (lf 3342661)))) (node (node (node (node (lf 1204359) (lf 3408215) (lf 1204359) (lf 1204359)) (lf 1925293) (lf 14832738445) (lf 1958123)) (node (node (lf 96216999387271) (lf 3408255) (lf 96216999387271) (lf 96216999387271)) (lf 132503030800529) (lf 14698602707) (lf 132507192107185)) (node (node (lf 1261025489527668744) (lf 125354929586206) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 139100905971869) (lf 123710025195735) (lf 2072701)) (node (node (lf 15100813471) (lf 16107724912) (lf 15100813471) (lf 15100813471)) (lf 56630687883271) (lf 108203214782563847118798918) (lf 3227913))) (node (node (node (lf 9597689991) (lf 3490145) (lf 9597689991) (lf 9597689991)) (lf 12684992677) (lf 14027448463) (lf 132507057823949)) (node (node (lf 7674638256168252850312) (lf 15771762704) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 99517816152213) (lf 122060220809414) (lf 974931)) (node (node (lf 981886983818403986) (lf 15435874339) (lf 981886983818403986) (lf 981886983818403986)) (lf 17114325179) (lf 9371954918371161129118) (lf 1139548160517701820)) (node (node (lf 55528894308389) (lf 139651399532616) (lf 55528894308389) (lf 55528894308389)) (lf 44535120453701) (lf 57731273498665) (lf 3227941))) (node (node (node (lf 22541666230281) (lf 3309933) (lf 22541666230281) (lf 22541666230281)) (lf 7449600047) (lf 62128917192777) (lf 69826572574767)) (node (node (lf 29139004465157) (lf 126454038577176) (lf 29139004465157) (lf 29139004465157)) (lf 1531963) (lf 68725718491165) (lf 8389599349)) (node (node (lf 121506572181645) (lf 15771959336) (lf 121506572181645) (lf 121506572181645)) (lf 104466222547104) (lf 141302345490593) (lf 141304359002337)) (node (node (lf 127005338443943) (lf 138553498501216) (lf 127005338443943) (lf 127005338443943)) (lf 936859236700815496) (lf 66527500509225) (lf 3522869))) (node (node (node (lf 900803498022609030) (lf 3424633) (lf 900803498022609030) (lf 900803498022609030)) (lf 62125695672337) (lf 132506252353737) (lf 9372026984762366017710)) (node (node (lf 14429708441) (lf 125354795368476) (lf 14429708441) (lf 14429708441)) (lf 68723570745373) (lf 9298167940976811278492) (lf 17181909224)) (node (node (lf 18144022470681) (lf 138550545711156) (lf 18144022470681) (lf 18144022470681)) (lf 55530505183301) (lf 107598678076773038304280644) (lf 17248952545)) (node (node (lf 97318121824421) (lf 16108052592) (lf 97318121824421) (lf 97318121824421)) (lf 1053962173398220994) (lf 128108474212521) (lf 3375433)))) (node (node (node (node (lf 1409359877) (lf 3539287) (lf 1409359877) (lf 1409359877)) (lf 128655344124076) (lf 6376005711) (lf 68727060930661)) (node (node (lf 113811198697607) (lf 3539327) (lf 113811198697607) (lf 113811198697607)) (lf 1482931) (lf 14765670548) (lf 141303419314353)) (node (node (lf 1269787) (lf 131951999451166) (lf 1269787) (lf 1269787)) (lf 69823216705567) (lf 140202833862871) (lf 14020088513050675216444)) (node (node (lf 15100813469) (lf 16913031292) (lf 15100813469) (lf 15100813469)) (lf 127007486189767) (lf 108203214782563297027211302) (lf 3277077))) (node (node (node (lf 1171591) (lf 3375461) (lf 1171591) (lf 1171591)) (lf 15906349229) (lf 16040845519) (lf 132507057627309)) (node (node (lf 10403094675) (lf 139647641436176) (lf 10403094675) (lf 10403094675)) (lf 99517749035156) (lf 14967087323) (lf 1007667)) (node (node (lf 15944730714125) (lf 16643981347) (lf 15944730714125) (lf 15944730714125)) (lf 17114325151) (lf 53332690051153) (lf 14093884496544902529086)) (node (node (lf 99517413531813) (lf 14362173526) (lf 99517413531813) (lf 99517413531813)) (lf 57729796874249) (lf 66527500755017) (lf 3326247))) (node (node (node (lf 79791760605864921497911300) (lf 3342703) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 16040468655) (lf 101553901283135817486237712) (lf 110621361578709332567638062)) (node (node (lf 10537312403) (lf 136349643374616) (lf 10537312403) (lf 10537312403)) (lf 12685107379) (lf 139103322218715) (lf 8389566517)) (node (node (lf 8117414157133615939724) (lf 139649252048936) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 140750240481440) (lf 1153045214564942032) (lf 17249067257)) (node (node (lf 11745419399) (lf 15772450916) (lf 11745419399) (lf 11745419399)) (lf 1044949476249731208) (lf 128108608659625) (lf 3211583))) (node (node (node (lf 42333143932933) (lf 3539321) (lf 42333143932933) (lf 42333143932933)) (lf 11879702697) (lf 8855446076609906966728) (lf 1974385)) (node (node (lf 1302675) (lf 131951865233436) (lf 1302675) (lf 1302675)) (lf 16980091067) (lf 53332690001999) (lf 2056315)) (node (node (lf 53328528793625) (lf 14362001475) (lf 53328528793625) (lf 53328528793625)) (lf 11953940561512599404548) (lf 107598678076773038304034852) (lf 3227907)) (node (node (lf 97318121808009) (lf 17046683755) (lf 97318121808009) (lf 97318121808009)) (lf 5436448781) (lf 136904835670185) (lf 3490121)))) (node (node (node (node (lf 4630683653) (lf 3178845) (lf 4630683653) (lf 4630683653)) (lf 7315267629) (lf 7449731143) (lf 68727060930605)) (node (node (lf 1187857) (lf 92368640737296) (lf 1187857) (lf 1187857)) (lf 1466515) (lf 1761367) (lf 9445818464107209818288)) (node (node (lf 10404369013426366930962) (lf 11274616867) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 12819325087) (lf 140202699612375) (lf 141304224768221)) (node (node (lf 15100813457) (lf 123158724870216) (lf 15100813457) (lf 15100813457)) (lf 127007083520135) (lf 1071984270166999206) (lf 3473689))) (node (node (node (lf 1122313) (lf 3506533) (lf 1122313) (lf 1122313)) (lf 3288719399) (lf 53331750412361) (lf 8855504637150434525356)) (node (node (lf 1466515) (lf 92369177608216) (lf 1466515) (lf 1466515)) (lf 1564839) (lf 9224371956933029675162) (lf 111830139851395718072385586)) (node (node (lf 85835946946058649289785356) (lf 11274838056) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 17248542909) (lf 1585320401457348640) (lf 115457101795695841518534718)) (node (node (lf 98967590600869) (lf 138552827412566) (lf 98967590600869) (lf 98967590600869)) (lf 12101532530700077023240) (lf 62129454227529) (lf 3195179))) (node (node (node (lf 92919001325703) (lf 3457393) (lf 92919001325703) (lf 92919001325703)) (lf 12819226767) (lf 132506252353743) (lf 132507192058031)) (node (node (lf 12147957909) (lf 10469269532) (lf 12147957909) (lf 12147957909)) (lf 9224227824150620029082) (lf 15101305037) (lf 8121147479)) (node (node (lf 34636696870927) (lf 117659824472116) (lf 34636696870927) (lf 34636696870927)) (lf 581699) (lf 1153045214430625952) (lf 141304224751841)) (node (node (lf 1384489) (lf 139653278580836) (lf 1384489) (lf 1384489)) (lf 1679555) (lf 136904835915977) (lf 3547567))) (node (node (node (lf 112161730035853) (lf 3391869) (lf 112161730035853) (lf 112161730035853)) (lf 11879686313) (lf 8855446076609906933904) (lf 62129722695729)) (node (node (lf 14429708423) (lf 10603487262) (lf 14429708423) (lf 14429708423)) (lf 12685058221) (lf 53332689936415) (lf 8523833435)) (node (node (lf 53328528777233) (lf 15301640259) (lf 53328528777233) (lf 53328528777233)) (lf 15369609413) (lf 130307497435301) (lf 3326211)) (node (node (lf 1044931881915957412) (lf 139654083887216) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 7315496973) (lf 9150634525732254580904) (lf 3260747))))) (node (node (node (node (node (lf 155655) (lf 3359055) (lf 155655) (lf 155655)) (lf 10994736881380318609442) (lf 14832738501) (lf 876643)) (node (node (lf 9961593105863934074886) (lf 3539325) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 132503030833297) (lf 1761491) (lf 13577312604388730732592)) (node (node (lf 2214797333) (lf 109961766567966) (lf 2214797333) (lf 2214797333)) (lf 16980091037) (lf 69825364418639) (lf 17114816731)) (node (node (lf 123705863954585) (lf 1597547) (lf 123705863954585) (lf 123705863954585)) (lf 56630687899719) (lf 1062977070777794724) (lf 3547567))) (node (node (node (lf 2617368583) (lf 3408225) (lf 2617368583) (lf 2617368583)) (lf 12685025453) (lf 14027448519) (lf 110016382146554406048989228)) (node (node (lf 7674566190327676371080) (lf 123154966773776) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3557072917) (lf 1540295949585891398) (lf 958547)) (node (node (lf 102815008776339) (lf 14362001443) (lf 102815008776339) (lf 102815008776339)) (lf 12819226783) (lf 9371954918371161194702) (lf 1153060609606910172)) (node (node (lf 811043) (lf 131954818023496) (lf 811043) (lf 811043)) (lf 8486466154191170060422) (lf 62129454243941) (lf 3522845))) (node (node (node (lf 22541666164741) (lf 3457383) (lf 22541666164741) (lf 22541666164741)) (lf 3154436111) (lf 62127843418185) (lf 62129856897103)) (node (node (lf 15944596496389) (lf 117657945423896) (lf 15944596496389) (lf 15944596496389)) (lf 8120508441) (lf 68725987057741) (lf 1859763)) (node (node (lf 103914654638235) (lf 125355600674856) (lf 103914654638235) (lf 103914654638235)) (lf 17248526513) (lf 141302345490653) (lf 1148555359906676926)) (node (node (lf 10847144907794593103878) (lf 15772418144) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 128106595147913) (lf 66528037642313) (lf 3211569))) (node (node (node (lf 110512261177481) (lf 3252619) (lf 110512261177481) (lf 110512261177481)) (lf 62125695688745) (lf 114912724066449) (lf 140203773452463)) (node (node (lf 14429659283) (lf 109961632350236) (lf 14429659283) (lf 14429659283)) (lf 33538661785629) (lf 14832738461) (lf 8121131113)) (node (node (lf 14966595743) (lf 15772057652) (lf 14966595743) (lf 14966595743)) (lf 1728707) (lf 1053968771944571074) (lf 141303956250849)) (node (node (lf 3288670217) (lf 138553901154406) (lf 3288670217) (lf 3288670217)) (lf 1925327) (lf 132506789388457) (lf 3162439)))) (node (node (node (node (lf 1597575) (lf 3424599) (lf 1597575) (lf 1597575)) (lf 1532079) (lf 15906480269) (lf 1925347)) (node (node (lf 113809185431687) (lf 3441023) (lf 113809185431687) (lf 113809185431687)) (lf 16174686353) (lf 14698569875) (lf 132507191877809)) (node (node (lf 10805780629) (lf 126454441230366) (lf 10805780629) (lf 10805780629)) (lf 139100905906333) (lf 140202833862875) (lf 68727732019261)) (node (node (lf 88521223381137) (lf 16643981379) (lf 88521223381137) (lf 88521223381137)) (lf 98530627489893313900199942) (lf 108203214782563847118798886) (lf 3293455))) (node (node (node (lf 1122439) (lf 3514795) (lf 1122439) (lf 1122439)) (lf 11611185293) (lf 14966972615) (lf 132507057823917)) (node (node (lf 7674638256168252833928) (lf 131951059927056) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 103915996881045) (lf 6376104027) (lf 974899)) (node (node (lf 981886983952621714) (lf 876579) (lf 981886983952621714) (lf 981886983952621714)) (lf 140200551866527) (lf 9371954918370892693662) (lf 1153060608667254972)) (node (node (lf 55528894341157) (lf 123159664394326) (lf 55528894341157) (lf 55528894341157)) (lf 40136939708425) (lf 66528037642343) (lf 3211559))) (node (node (node (lf 40133852274697) (lf 3211631) (lf 40133852274697) (lf 40133852274697)) (lf 7449468943) (lf 53331750363153) (lf 69826438291535)) (node (node (lf 10182836931262867980292) (lf 10201423896) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 4228358203) (lf 12839366271999406604316) (lf 8121131109)) (node (node (lf 6936696433977169445004) (lf 131952670539816) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 140750240579760) (lf 141302345474257) (lf 17249067261)) (node (node (lf 11342766215) (lf 139653010145376) (lf 11342766215) (lf 11342766215)) (lf 8560226109437932765320) (lf 132506789404901) (lf 3211577))) (node (node (node (lf 900812294115631238) (lf 3449251) (lf 900812294115631238) (lf 900812294115631238)) (lf 62125695639569) (lf 123709085524113) (lf 8855513644349823500462)) (node (node (lf 1253511) (lf 126454307012636) (lf 1253511) (lf 1253511)) (lf 11658617006051033448476) (lf 1826911) (lf 2097401)) (node (node (lf 18144022470673) (lf 139650057355316) (lf 18144022470673) (lf 18144022470673)) (lf 55530236715013) (lf 107598678076773038304280612) (lf 9482770506747171700960)) (node (node (lf 92919941079177) (lf 16643981419) (lf 92919941079177) (lf 92919941079177)) (lf 5436448837) (lf 136905372803273) (lf 3408201)))) (node (node (node (node (lf 4630585349) (lf 3359067) (lf 4630585349) (lf 4630585349)) (lf 1417261) (lf 7449747535) (lf 62129722662989)) (node (node (lf 927828394321764486) (lf 83572547584016) (lf 927828394321764486) (lf 927828394321764486)) (lf 12550840499) (lf 14094467220) (lf 9445818464107210014928)) (node (node (lf 17044376608787) (lf 136350046027806) (lf 17044376608787) (lf 17044376608787)) (lf 69823216607263) (lf 140202833862863) (lf 14020088513050138345532)) (node (node (lf 10805780625) (lf 17046683715) (lf 10805780625) (lf 10805780625)) (lf 113812943986823) (lf 131407277777063) (lf 3375385))) (node (node (node (lf 1368199) (lf 3391845) (lf 1368199) (lf 1368199)) (lf 15906218125) (lf 16040714383) (lf 139104127590605)) (node (node (lf 12013707411) (lf 85772107743256) (lf 12013707411) (lf 12013707411)) (lf 846776247694688404) (lf 14832853203) (lf 811091)) (node (node (lf 51131384569883) (lf 16912449571) (lf 51131384569883) (lf 51131384569883)) (lf 140200551768223) (lf 53332555735073) (lf 14093884496544902398014)) (node (node (lf 125905692598437) (lf 15772336214) (lf 125905692598437) (lf 125905692598437)) (lf 12101532530700077023300) (lf 66527500754985) (lf 3506473))) (node (node (node (lf 84122371432583) (lf 3375473) (lf 84122371432583) (lf 84122371432583)) (lf 12819226791) (lf 123709085573321) (lf 110621361574202983892762670)) (node (node (lf 12147925139) (lf 138548666662936) (lf 12147925139) (lf 12147925139)) (lf 12685107355) (lf 16980353243) (lf 7852564533)) (node (node (lf 8117414155484147122316) (lf 12080144436) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 140750106263712) (lf 1013431976714698912) (lf 17249067249)) (node (node (lf 15503581351) (lf 131956697071716) (lf 15503581351) (lf 15503581351)) (lf 647245) (lf 136905372803303) (lf 3244351))) (node (node (node (lf 95118293082253) (lf 3187075) (lf 95118293082253) (lf 95118293082253)) (lf 132503030849705) (lf 8265082710607389065360) (lf 62129856946281)) (node (node (lf 14429708435) (lf 136349911810076) (lf 14429708435) (lf 14429708435)) (lf 103916399665309) (lf 69825498701911) (lf 8523849851)) (node (node (lf 53328528793617) (lf 14362894422) (lf 53328528793617) (lf 53328528793617)) (lf 13758963909) (lf 130307766132933) (lf 3252619)) (node (node (lf 128104984289445) (lf 17047576702) (lf 128104984289445) (lf 128104984289445)) (lf 6241755205) (lf 9150666052579048063176) (lf 3162443)))) (node (node (node (node (lf 4630814725) (lf 3277149) (lf 4630814725) (lf 4630814725)) (lf 4094009381) (lf 5302181903) (lf 62129722466349)) (node (node (lf 82209907429036952849072140) (lf 98965710602256) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1482805) (lf 52232641470535) (lf 9445818464106941382832)) (node (node (lf 87421711769747) (lf 12080021539) (lf 87421711769747) (lf 87421711769747)) (lf 17114325179) (lf 140202699612319) (lf 141304224768189)) (node (node (lf 8264866511433774596240) (lf 125357748158536) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 127008023109831) (lf 1044962122311188646) (lf 3490073))) (node (node (node (lf 40133852209159) (lf 3539301) (lf 40133852209159) (lf 40133852209159)) (lf 4228259887) (lf 62127843434569) (lf 9298240007368015970476)) (node (node (lf 1728659) (lf 98966247473176) (lf 1728659) (lf 1728659)) (lf 12752142502) (lf 1810525) (lf 2056419)) (node (node (lf 85837127537679366701088780) (lf 13087604776) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 12819243169) (lf 12986944728738600452128) (lf 1153061709118554334)) (node (node (lf 125355869667493) (lf 139652339056726) (lf 125355869667493) (lf 125355869667493)) (lf 12101532530700077006856) (lf 62129454227497) (lf 3244331))) (node (node (node (lf 110511187370119) (lf 3482023) (lf 110511187370119) (lf 110511187370119)) (lf 16040583343) (lf 123709085573265) (lf 140203907735759)) (node (node (lf 12147990677) (lf 92369446043676) (lf 12147990677) (lf 12147990677)) (lf 1548349) (lf 16980386013) (lf 8523800679)) (node (node (lf 10551960966121102983182) (lf 123157382692916) (lf 10551960966121102983182) (lf 10551960966121102983182)) (lf 680003) (lf 1859683) (lf 17249050873)) (node (node (lf 26940786663461) (lf 15435915366) (lf 26940786663461) (lf 26940786663461)) (lf 1794253) (lf 136904835915945) (lf 3178821))) (node (node (node (lf 1171471) (lf 3416479) (lf 1171471) (lf 1171471)) (lf 97318390276241) (lf 8855446076609772716176) (lf 62129722499121)) (node (node (lf 1761439) (lf 92369580261406) (lf 1761439) (lf 1761439)) (lf 12685058205) (lf 69825498701855) (lf 8523833403)) (node (node (lf 53328528744465) (lf 15302418532) (lf 53328528744465) (lf 53328528744465)) (lf 1026932878649893058) (lf 1062977070778040516) (lf 3350935)) (node (node (lf 1044928033423917192) (lf 138555109113976) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 100344827939109294114897932) (lf 9150666052578913616040) (lf 3293515))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1282502c3870941 0x20a2503c38b09ea 0x1cda504c79b10de 0x8bc0a74a0b8dee) (w 0xca410a4a0d845a 0x1acc39b431f863e 0x1d642ae4a0f8d5a 0x20de43f88369423)) (q (w 0x1ab42514a1390b2 0x12a627c84a38952 0x12b250ac2ff0565 0x222c4054a178a42) (w 0x128c50dc7ed1433 0x28761c385b90776 0x209c50fc87f10f9 0x14f4511c7111443))) (q (q (w 0x289e31084c7144b 0x1cd2514c6c70b39 0x23c0544a2b8c8a 0x1cfa516c3ed00fa) (w 0x18ac1bf4a2f8d82 0x122438187270926 0x28ce05a81289463 0xb5c0974145828a)) (q (w 0x1e5a0a8c15102b2 0x1aec2524a359432 0x143c1f646bb8d5e 0x1b0424a4a378a2e) (w 0x1c043934a398e4e 0x28f644588889477 0x1c5439b8a3f90f6 0x290637b86e10a12)))) (q (q (q (w 0x1c44521ca1f10b1 0x1d2451d4a458d02 0x291e4b5896d12de 0x29263af876b1399) (w 0x272c4ff87650e4d 0xc7419382149497 0x29362b0858c864f 0x1e96413887f0f49)) (q (w 0x293e444888b10d1 0x2946380874f0e55 0x245a529c0dd0929 0x280a52ac9cb031a) (w 0x1fe252bc7550ebe 0x6144854a5990f2 0x1c043954a5b8336 0x297e1808a5094bb))) (q (q (w 0x2224530c88b1049 0x1af2532c54114c7 0x1bc23c4c78910c6 0x21e43de48638bba) (w 0x29a62d7868494cf 0x295c4ff874f1401 0x211c42f881094d7 0x29be2fa86f294db)) (q (w 0x231446585e911a9 0x2986530880a94e3 0x7442cf4a738942 0x20b6417882c94eb) (w 0x128453bc6b30e65 0x29ee1bb849294f3 0x85253ec7010e51 0x29fe0da81b913aa))))) (q (q (q (q (w 0x270252ec74d14b9 0x222c43d4a818b52 0x2a162f786f29507 0x852543c0dd11c1) (w 0xddc24d4a8984fa 0x2a3614583569517 0x215a547c46d0ab9 0x17d43784a919116)) (q (w 0x2a56315872e9527 0x25a254bc0dd12dd 0x208c3ff4a9981ba 0x2a6e10383d90f82) (w 0x2a7606b82990565 0x29e254fc0d70025 0xd3a211c41f0846 0xe6c0094a798516))) (q (q (w 0x2a8e180872a9543 0x2a960c2832b06a9 0x1f0e103877f0f85 0x1caa553c4870929) (w 0x1b845004aa9861a 0x2ab638282149557 0x1252543c0db150d 0xa541594aaf89d2)) (q (w 0x2ace11282149563 0x4a3e5c87f0f95 0x18c43974ab59322 0x35424d4ab789d6) (w 0x2aee1bb84e71573 0x2af646985bb1195 0x2afe06f830d0565 0xfb2550c3651541)))) (q (q (q (w 0x15343954ac188ae 0x2b0e437886c8a9b 0x1cda562c88b1081 0x1f041034ac78dfa) (w 0x2b2625f855c8f83 0x802548ca911111 0xfb2565c5e103a6 0x10bc566c4b5080e)) (q (w 0x12f2567c55b0aba 0x80a092c48f024a 0xd52247c27d036a 0xa043504ad18516) (w 0x283c2524ad38c66 0x2416482801295ab 0x2b5e07780e50025 0x2b662f9828b0401))) (q (q (w 0xd5a56dc99915ad 0x220256ec191060e 0x16643784adf90de 0x2b8e265871495c3) (w 0x1252572c4e71515 0x1c4a566c497159a 0x1c743654ae7947e 0x95c128834c8e3b)) (q (w 0x2bae204863e95d3 0x213a576c37b0b05 0x296632983d914b2 0x203a577c4bf0925) (w 0x2bce4478af190de 0x21bc3f84af58942 0xef457cc82915ef 0x1cfa57ec54115f7)))))) (q (q (q (q (q (w 0x14444b4aff8e02 0x1efc43387749603 0x8c431f4b038016 0x80a582c57f0b06) (w 0x18fe31f822b0462 0x852583c70b0d95 0x12fc24c4b098616 0xbe617c8b089617)) (q (w 0x14e2584c82d0a81 0x21f438a4a239446 0x288438a47858f0a 0x1fea586c54310fb) (w 0x1ac42b74b0f90ce 0x2c4e14a82b49623 0x2c5637084f70941 0x85258bc6370afd))) (q (q (w 0x1cda17dc2fb061e 0x1dfc3be430f94c6 0x8ac3498aea8efb 0x6e42c082030b06) (w 0x1dfe50c887a8d27 0x1cda409c82f1025 0x22e2575c3130dea 0x11342a04b1981ea)) (q (w 0x2c7651085429637 0x14f258fc31b06a1 0x11342a14b2194e6 0x109c31a83ec9647) (w 0x2c961b2869f0d32 0x14f243ec87d0a79 0x1c2410a4b2794c2 0x1fd641787f49653)))) (q (q (q (w 0xc9a3d0c7870f41 0x60c1ab83550606 0x2cb622985409657 0x1dd63bb87750015) (w 0x1dde12b8251069d 0x1902597c4770d2d 0x2cc634c869f080a 0xac2599c3f90e21)) (q (w 0xa544b34b35852a 0x1ee63c387b8966f 0x25a259cc1cd0429 0x2cee4b086150ed2) (w 0x251c3b48615129d 0x11342e583bc967b 0x1f325a0c053167f 0x2c0c10347878f0e))) (q (q (w 0x2c0e0dd8b348f9b 0x81a5a1caf90a85 0x1acc38847bf8f7e 0x2d1e0e88940968b) (w 0x275a5a4c6b10ad9 0x1fec1ec4b4b8b8a 0x2d3617882148ff7 0xbde18482f70429)) (q (w 0x20ac184c85f10b9 0x2d3e277874690bb 0xaca3f7c8370fdd 0x217c3f94b51845a) (w 0x228a5a9c79d0fe7 0x16025aac44d08a6 0x1ad439b4b578c72 0x1dcc3b8800a96b3))))) (q (q (q (q (w 0x1dce191834c8ee3 0x1d025adc17b0a79 0x18445944b5d864a 0x2d7e37a8b4e9653) (w 0xb725b0c1890699 0x1c043a04b638536 0x2d9e412853c96cb 0x2da624a848b0025)) (q (w 0x132c5b34b6b953e 0x47c0a94b6782f6 0x2db601e80ac823f 0x2dbe2518a610a81) (w 0x2dc64a184f712a9 0x122c5b9c29d0d95 0x2dde197874696eb 0x294056807908e9))) (q (q (w 0x1da44fe4b79831e 0xbac0b8887c96f7 0x18543884b7d8daa 0x1874174871296ff) (w 0x2e0e53085389703 0x29ce29e86a914e5 0x44a5bbc70916ed 0x1acc2504b8580d2)) (q (w 0x2d3617e8b4c970f 0x2a443414b898566 0x19341338b8b8e66 0x2e3e1bd8b04971b) (w 0x20d25c8c36b0935 0x101434c4b939116 0x1dac3774b958d3e 0xe1c28484a2972f)))) (q (q (q (w 0x2e6e35b858c9733 0x9e45a64b9d894e 0xac25cfc35506a2 0x8ac39486c3044a) (w 0x2e6451a810c9743 0x2e8e22883bc946b 0x125c3cb80c10219 0x2874405836b1116)) (q (w 0x14c0b685091732 0x2e9619182be943b 0x19143994ba7852a 0x22c423780a89753) (w 0x14c026807f1352 0x1ea40868163007a 0x203c445886f0f2e 0x11b434e407f9016))) (q (q (w 0x22c423783cc9017 0x15cc01e804d06d6 0x222c3cb8835021a 0x26a43538a0f1112) (w 0x1b8c03f8b99094a 0x203e2d685610a12 0x19144fc876d1015 0x46c54d480b8c86)) (q (w 0x2e4c4444bab8232 0x215c3414b938ae6 0x27e444486151116 0x1d943b6873b13fe) (w 0x2ebe5488684975b 0x6ec117880f13b1 0xc9410a8a01044a 0x27c4189831b0642))))))) (q (q (q (q (q (q (w 0x30459a81a913ca 0xacc06f88f702da 0xb1c160896b052a 0x13742698ac0901f) (w 0x2b061bd8493079a 0x245c14a880f057d 0xb1c160896b174e 0xbc54f8496974f)) (q (w 0x1cca5d8cac106f6 0xc8415f4bb3975e 0xa544f88ba7169a 0xb1c5cb82c112d6) (w 0x2ed607c8ab4974f 0x2ee64dd8bb78202 0x2e9e1638b97174e 0x15525ddc86f111d))) (q (q (w 0x115c21a83cd0922 0x16942ec8bad0ce2 0x2eb63218a0113e2 0xf4c22b846d0ce1) (w 0x2eb64ec89f1175a 0x292c3698b931415 0x14cc1e6836b0922 0x124a525c5090dc2)) (q (w 0x118c1e483ed09a6 0x1b142af8a4b08ae 0x16842d185a50d7e 0x2cc081802f175a) (w 0x6a43708991020a 0x245c2848b350462 0x28045db89bb0646 0x8545a68313064a)))) (q (q (q (w 0xafc18d89f10642 0x1eba525c9d9052a 0x93c0e3820714ce 0x58439e81eb0232) (w 0x1ea444787b702c6 0x1294437882f0d66 0x43403f879b0f3e 0x1b8449a89ef02da)) (q (w 0x37c47b424f8a12 0x8c02985c5049e 0x292c4ec81031352 0xacc0dd80c10166) (w 0x2cd40d48225045e 0x280410b8bb71376 0xc9448b8b4d042a 0xc4c191831b0642))) (q (q (w 0x27c44b58295057e 0x1bb2127c589020a 0x15942cf47af8ece 0x292e33382148f6f) (w 0xa423a9c7530ddd 0xd541a88255044e 0x2e4e56f883894cf 0x93a5d6c5130959)) (q (w 0xb1c1608ba7172e 0x2e9e01b8bb4849f 0x2ed619285150e85 0xb1c5cb8ba71375) (w 0x76454f4bbd849e 0x245c1598991101e 0x95c5a682950646 0xb1c4f882c112d6))))) (q (q (q (q (w 0x1d1428b8acc901f 0x2b044d48a1d1402 0x40c03581bf0916 0xd240c68a55033a) (w 0x127408281dd0a66 0x2b06116899113e2 0x26a25dfc48b1569 0x3d45d88917143a)) (q (w 0x77455a81bf0916 0x23dc4f882b5045a 0x264454f82b305fe 0xd543ac8a01052a) (w 0x9440eb89e51582 0xbfc5a688f704b6 0xdc54f82b50566 0x287614a899113e2))) (q (q (w 0xb1c160896b101e 0x228a127cbbd049e 0x2d32026c053009a 0x852407c30113e6) (w 0x1d0a560c2f30606 0x2a0c4204bb18a36 0x158430a858f0e26 0x2a0e2f486f09083)) (q (w 0x2ef62c98a6d094d 0x2a7a420c6d31081 0x2e5c1274bc1806e 0xa5c0df82b0849f) (w 0x2e5c4b5420b8416 0xef45a9810c9787 0x2f1654f82b296a7 0xc8401c8bc7969a)))) (q (q (q (w 0x2f2614a8365057e 0xec5e3c1d7178d 0x27c414a83651792 0x2e9c5e44bcb972e) (w 0xd945e583a713e2 0x2e9e1d58039172e 0xa5415980b31569 0x2f2e21886709793)) (q (w 0x2a6a5d3c2c7174d 0x2f22328c64f0ca2 0x27c415f8321169a 0xb1c5cb82950072) (w 0x2a7c0df82b4979b 0x7740ed820903ba 0x2f1a5e7c569052a 0xa5401c89f106ca))) (q (q (w 0xdec5df8496978f 0x1adc2c84bbf953e 0x2f3c5df89d897a3 0x26a401c8365178e) (w 0x2f341638b97174e 0xd9454f424f849e 0xad45df81be974f 0xb041278bc2977f)) (q (w 0x15942ce424f858e 0x216e437885a9787 0x18542c788450d06 0x1bdc3228840978f) (w 0x15843228bc6979b 0x2f3e13d8354978f 0xd541ab83211581 0x8545608b1e97a7)))))) (q (q (q (q (q (w 0x2f565e9828504f6 0xad25ebc6b10b19 0x118c2ae4bd981ba 0x20e25eec4e317b7) (w 0x2e4c2b7483990de 0x1b4c31181ab0e32 0x2eee5dd88448357 0x1bdc5d94bdf8e7a)) (q (w 0xd5c14283269767 0x217c4234be186a2 0x6ae17681aa908f 0x2f8e22e85130ab5) (w 0x1f325f2c0831755 0x46408b80810106 0x2060b7816102c6 0x168a08cc6150e25))) (q (q (w 0xafa3e6c6430702 0x2f9e19287410b2e 0x1bc241dc85f1075 0x374159485f8ba2) (w 0x1fc642d87f097d3 0xc9c42dc25106a9 0xc9a5f5c2fd169a 0x2fb61a883570506)) (q (w 0x9e45f7c09104c5 0xbf45a68beb064e 0xa0c1ab4beb97da 0x2e7c194831f169a) (w 0x1b0c1594bf1833a 0xc84142821497e7 0x2fd61a883570636 0x21b25fbc1d7057d)))) (q (q (q (w 0x21b6374871515be 0x21a256fc6cd0dee 0x1ba42518bf99432 0x1b6456f4bfb870e) (w 0x2da45fec4bf15bf 0x2da646b88c3153e 0x75c0ea88cd0b6e 0xc8416f8295057e)) (q (w 0x22fc18088d1169a 0x2b325ffc8d50586 0x146c28a81030166 0x1d043a286c10a2e) (w 0x1d6415f825b03aa 0x2d341908bff11b2 0x22fc14a88d11186 0x1ba228dc8d50586))) (q (q (w 0x154c5b54a4f949e 0x230c0ea877715d2 0x1292566c2c3117e 0xafa574c6e917f2) (w 0x22fc14a8321159a 0xc6c10a4acd8586 0x2fe609082dc96d7 0x1d945ffc4df0e5d)) (q (w 0xdc40104c0191ae 0x2045d5804300e6 0x58c44b80850106 0x23040b5819d02c2) (w 0x1c4a021c8bb119e 0x18540b08711026e 0x1db444b88d302de 0x22dc0218357014a))))) (q (q (q (q (w 0x21ec3c087ab01be 0x222444a888b0fba 0x142436c86f71416 0x3004021c6cf0182) (w 0x894118822f1196 0x2cd415981a90376 0x22e410a88c7042e 0xc6c0808035005e)) (q (w 0x234415f83130646 0x2b3416188bf052a 0x20e19282be80e7 0x1e0636c8a4f1415) (w 0x1cc14a88c31789 0x22fc14a808311b2 0xdac2b940738586 0x2b363ac8bb49113))) (q (q (w 0xacc01b80b30025 0x22fc14a851b00e6 0x93c46188d50586 0xa545f44073972e) (w 0xda41f48b06849f 0x16dc4d0451b86ce 0x146c56b4b078b9a 0x2b5a5dac2950422)) (q (w 0x2ed45a68bc59312 0x1d025dac2f10602 0x9445a68b290c1a 0x66c5da875906aa) (w 0x1ca25dac24f05fa 0x1ca44f94c018c56 0x89410a86110c16 0x300e4078b3506ae)))) (q (q (q (w 0x30164dc8387134d 0x2aca5dac2bd1769 0xcc2cf4ab384a6 0xae414b8ab2980f) (w 0x300a604c3570566 0xc8418d870d0eca 0x2b5c4c4851a9807 0xa54041831b1806)) (q (w 0x37424b451b8336 0xa5428d82be9807 0x1c4452186868a37 0x302e36382b09487) (w 0x300a606c451077d 0xa6415a4c0f890e 0x1794236869e9823 0x3056207807c9827))) (q (q (w 0x290a3bec77d0015 0x1441df4a438dee 0x30661898350982f 0xafa60dc27b1699) (w 0x146a42dc32110b6 0x170c4eb451b976a 0xc845a64bb58b92 0x22d260ec35706aa)) (q (w 0x245a60fc9fd04de 0x11bc0564c219482 0x308e1c3859288df 0x76a612c08b0159) (w 0x1d0415f86610cb2 0x30a612d82be984f 0x30ae38083330e82 0x191434287f10779)))))))) (q (q (q (q (q (q (q (w 0x15842c747f188a2 0x1a7431681be985b 0x2d465a882b4985f 0x1d1a618c6450d05) (w 0xc4c15f4c338c86 0x30de2b08590986b 0x1bd43964c39870e 0x1b8c61c4c3b8c26)) (q (w 0x30f6118872e9873 0xc6c190821509be 0x1d94180834f0562 0xdc5b44c3f852a) (w 0x234461f8295057e 0xacc16f8b4d0642 0x28da5b4c8d1052a 0x1d1415a854b185e))) (q (q (w 0x2d34137825b11a6 0x30741a7889705fa 0x1d64192808317e2 0x9940ee8b6911b2) (w 0x28de14a88d11186 0x2d341908bc1057d 0x2da646882951186 0x8bc0dd80431195)) (q (w 0xc6c1908215042e 0xafc45c88c70626 0x3ec0808035005e 0x2da41588013006e) (w 0x30fc46b82951186 0x1d12021c0b311a2 0x2d34081825b0a2a 0x30741a78037031a)))) (q (q (q (w 0x23643ac83250106 0x99451b80b30086 0x234a021c29511a2 0x10a51bc89704de) (w 0x1cc0f481e5058e 0x2ca43a040438a36 0x2f065cb88d496d3 0x28741d38a9f177d)) (q (w 0xa540ee803703ae 0xe9e1908991093a 0x27c45a68321057e 0x28765e082fd052a) (w 0x26ec08080f90025 0x10c5cb8991143a 0x2f7c6164a1d8a36 0x17641e9480b9016))) (q (q (w 0x6742374a9f88da 0x2a7c4fc826f1162 0x11be132880b13ca 0x15bc12086211755) (w 0x1ea441e816302c2 0x21bc41783830d6e 0x1e6c3cf84a3094a 0x11bc4d4810d00fe)) (q (w 0x8c40dd89d90da6 0x142410a8217045e 0x5b4189831b0642 0xbc47b82bf122e) (w 0xdc07d80350072 0xac45e480c101be 0x235414a86e10566 0x1bdc49a898f13de))))) (q (q (q (q (w 0x9944f88c3f13fe 0x26ec0808bc880ff 0x79c50e8b9700fe 0x1cc0f081e903ca) (w 0x26ea03fc0430a36 0x96c1d387450a2a 0x20c1a782fd169a 0x27c45008759064a)) (q (w 0x1fc5cb829511aa 0x10c28d807304ca 0x1ce3b386ee8087 0x211203fc037057d) (w 0x137c24a41e190de 0x7a64ac8ad683cb 0x2ca2120c0430586 0x13bc2ac43a784aa))) (q (q (w 0xc1417a821488df 0x1e6e079895c8a37 0x24023c0c6cd0f01 0x83c188479f8a12) (w 0x9545b247a98412 0x1b0c3a0480b8a36 0xc6c11a8214908b 0x28762b2859a90df)) (q (w 0x9044c8c99115ad 0x2a7e50d83bc8483 0x282a3d5c7dd0f55 0x2e5c1204ad795ce) (w 0x2b9e2bb87268483 0x2eae45f82c712d5 0x2efe16182c111a9 0x9045cb8bab9756)))) (q (q (q (w 0x1b7455540438086 0x1d0c3308b288483 0x2c3c3f04aab8e8a 0x17244d34b0f87b2) (w 0x306c5fa4bc18b9a 0xa141ab4bc9983a 0xcbc3a14bf185fa 0x1ca2197cb29042a)) (q (w 0xacc60486c30c16 0x282a604c30106a2 0x8bc0df4c1b8a12 0x1c2e308870a983b) (w 0xea2339c60d0ce5 0x183433743a986ca 0x19b6306866c8cdf 0x159a1d2c3650749))) (q (q (w 0xd941d1456786d2 0xdfe1b1837e8747 0x18f2338c60d0ce1 0x182c320463d8c16) (w 0x2f2e3068bca8c83 0x28523b3c7671509 0x180c31440d981b2 0x189e30186268c53)) (q (w 0x71a0e2c1a30389 0xd6c1ba41c78346 0xe3e1ae838e86eb 0x6ca1c8c35d0721) (w 0x181432a41b38342 0xdce1ad83728cab 0x194a32bc6050cad 0x181c2b146538c0a)))))) (q (q (q (q (q (w 0x28560308aca8ac7 0x2812565c5ab1871 0x1b8c5034a058dc6 0x2e861858ba0940f) (w 0x2b3a60dc6e11835 0x8345924acf86c6 0x18fe305863e964b 0x2f1a5f6c18917d9)) (q (w 0x169c5e64bc78b4e 0x28c61f48a30979b 0x108a513c6d3144d 0x132c5be44238a0e) (w 0x2ef63718bbc96fb 0x202a5fdc6e317f5 0x1814328480b868e 0x2fae0c48bea8ca3))) (q (q (w 0x1fc2420c5a71081 0x3c51647f18b62 0x1dee3bd800a945b 0x82005c7790015) (w 0x1eec10340218f06 0x81e3de82068ef3 0xf623c1c7f707b1 0x1ff41ec47bb8ff2)) (q (w 0x1fde3ff83d88f7b 0xffa1ecc80107b1 0x20141ff47f99006 0x1096403842487ff) (w 0x12ca3fec8170965 0x206c25947ff9032 0x158e41985628967 0x109235ec8650d79)))) (q (q (q (w 0x222c3fe44259116 0x8643f80208ffb 0x1ffa3fcc87f0ff1 0x21fc35e47ff90fe) (w 0xffe41783fe8d7b 0x1e423d3c7dd0f4d 0x21dc3f347918fba 0x1de643b87788fbb)) (q (w 0x81a3c1c8770f05 0x21e43dd420790f2 0x1e36433878c8f77 0x1eb23c9c8670f25) (w 0x219c3d847ad90ce 0x1f8643387e08f63 0x2a3f3c8670fd1 0x21443de400b90a2))) (q (q (w 0x1e3e411878e8f7b 0x1dea3f1c8230fc5 0x208c3fb477b9046 0x1e8e3ed87a28fd3) (w 0x1f223dac7db0f69 0x1f6c3e847c98fb6 0x1f6e4c480128fa3 0x4a1f1c3e30025)) (q (w 0xd8c009436786ce 0x1fde491801286c7 0x4a400c9870025 0xd94009435986b2) (w 0xda61b4801286cb 0x4a1eec3dd0025 0x24fc00943e987d2 0x20164bf80129007))))) (q (q (q (q (w 0x4a403c9730025 0x26640094817932a 0x206e4c680129033 0x4a411c9770025) (w 0x230c009482f9306 0x21464bd80129067 0x4a432c9590025 0x239400948679142)) (q (w 0x4600883ec8027 0x158a007c00f07d9 0x1b7c5e343ed834e 0x21de36f8bcc8ac7) (w 0x108a43cc3df1461 0x16d45fd44238dc2 0x202e19c880a90ff 0x15d2349c5eb0d25))) (q (q (w 0x170c4cf488b835a 0xdec1ea48a18b9a 0x6fa461c46d0bca 0x248e15a88e596a2) (w 0x27c400780111569 0x3bc0728362927f 0x466369811892b3 0x25ce2878517001d)) (q (w 0x18f44bbc2350e55 0x126c20486c112f7 0x25fe26f8a39092a 0x28540ff82250381) (w 0x30424c1c1d30bc2 0xdac24b49878372 0x11b42f983d29313 0x256c1c38962931b)))) (q (q (q (w 0x12141c48774932b 0x258a4ccc4a50946 0xf42518c9690c8a 0x394077895906ca) (w 0x25a42dd8960978f 0x16ec2e3899e979b 0x16a42dd89e297f7 0x25ee4bd87269823)) (q (w 0x30be36686cf13b5 0x126c529848b06c5 0x1b3c36889609873 0x124c204897a987f) (w 0x256c2e089609883 0xafc1968ab29887 0x176c514820103fe 0x58a196c1d10cb2))) (q (q (w 0x58c042816117ca 0x3bc0728802810b 0x31160e8859c97cb 0xd521d3c227074d) (w 0x202e28d880b0652 0xd4413c828316d5 0xc841aa4c4786ae 0x311c28d82791893)) (q (w 0x31361b584989897 0x852405c80b06a1 0xd445d082530416 0x1ac43884c4f86ae) (w 0x1b4c41b8a1f0ade 0x314e22683be98a3 0x18f25a1cb43077d 0x8ac5564c558462))))))) (q (q (q (q (q (q (w 0x1d0a556c72f0e56 0xc046274c578e02 0xac411881be989f 0x3166397872b0d86) (w 0x316e14182790429 0xf62563c4f3158d 0x1a0262ec4410892 0x82c62d4c5f8c2e)) (q (w 0x318e531853c98c3 0x246a632c4f30a79 0x1caa633c323064a 0x2c3ca4c698e0a) (w 0x1e562618c648017 0x24fa632c0df0929 0x29f4395840b09ae 0x139453d4c6b8e02))) (q (q (w 0x30ee61d873298db 0x31be4fb800f1031 0x3092638c74f18ad 0x19142c64c2580b6) (w 0xc5439b4c738ac2 0x69c2b7892a98eb 0x28f43cb4c778342 0x31ee30a856c98f3)) (q (w 0xd6c1b0897d1326 0x31fe37b811898fb 0x3172640c7d305dd 0xc943b74c838f86) (w 0x1d1a642c357069a 0x1bec38a4c87864a 0x309455a4c8985ca 0x3dc07e8ab4984b)))) (q (q (q (w 0x8fc121873481fb 0x32363a78a7c9917 0x180c3c1884b0c51 0x11543c188088c53) (w 0x20261cc84ac88ab 0x741b9877d0fc9 0xcc45f74c8f86b6 0x324619a8c5697df)) (q (w 0x2aaa649c6070add 0x1d5c192834f05fa 0x40407c8816992b 0x1f263e483d8992f) (w 0x30b2005c00b019d 0x21c264cc243047a 0x10842c64c9b9076 0xc045584c9d8836))) (q (q (w 0x32861f78372993f 0x15b2651c6590d3d 0xc0459a4ca58ac2 0x32a6192834e994f) (w 0x32ae15b86c30e55 0x182630486050e65 0x32b63a7876313f9 0x32b44fd87571405)) (q (w 0x32be2438498995b 0xef261bc6db186d 0x105c3994cb180a6 0x324a659c4fb0a82) (w 0x86c3894c938c06 0x121c6324cb58c46 0x2d265a4871298cb 0x32d265bc43d0779))))) (q (q (q (q (w 0x201265cc6231622 0x30b265dc011001e 0x13bc3c04cbd8db6 0x121c06f8498997f) (w 0x330e0d485749983 0x331624b840709d9 0x29f2663c84710e1 0xd92664c30b0c66)) (q (w 0xa141a94ccb8022 0x1d5c19581831556 0x333e42a8652999b 0x334632e81d70b39) (w 0xc9464a82851555 0x3c4114c958eae 0xd3a669c9b70022 0xc8c1a74cd58642))) (q (q (w 0x150457c83be99af 0x6060c08c2495f3 0x1d1a612c0ff122d 0x2bec2a14cd98d7e) (w 0x1cec354873895f7 0x2aaa39dcbbb0e73 0x2da266dc757063e 0x1d5c142827b063e)) (q (w 0x3376360849296d3 0x2ac266fc36f0775 0x24fa670c2ff01be 0x2e4c2b64ce389ca) (w 0x1b4c31083ef0e22 0x2026243880899cb 0xd3a673c6430e65 0x33ae16f8ce98626)))) (q (q (q (w 0x33b622c8465127d 0xdfa677c2d90415 0x33c624a8497080e 0x1c143944cf381ae) (w 0x318e6318a0a99eb 0x2cd267bc10103b5 0x18cc3944cf9837e 0x21f267dc21505f2)) (q (w 0x33fe27f8cfd8dee 0x1fea680c00f06c5 0x31ba681c4fb09e6 0x2d2a637c9f70022) (w 0x109c23a4b4b8b96 0x2e7c12f8b4c9a0b 0x2e7e0c48bed17d6 0x8525f5c4cb0a79))) (q (q (w 0xc7a142c28504f6 0x1da43774cc99992 0x342606f80129a0f 0x332e1c9839b1995) (w 0x27b4008800f1035 0x34361f7856c9a17 0xf4a687c6f90e21 0x35c6844d1180b6)) (q (w 0x159e30785669a13 0x19ba689c0d7092d 0x20b429e4d1584be 0x346601783cc9a2f) (w 0x1a0a68dc4b90e15 0xc242b78c2d03be 0x14f453187329a3b 0x347e32286df14c7)))))) (q (q (q (q (q (w 0x28ea690c6f70e65 0x1d02691c63109ca 0x2fda692c661066e 0xbdc15943318662) (w 0x1d4437542f781be 0x34a621586709a4f 0x15b2695cc6511bd 0x34b6369836d0c42)) (q (w 0x1502697c40906fd 0xac1c74c9d993a 0x1f8e3f1884c9a63 0x213620b84130b19) (w 0x213c32a4c9d993a 0xd6c1db89709a67 0x13f42a04d3586ba 0x34de0e482be89fb))) (q (q (w 0x163a69cc51d0959 0x1bd435887470c86 0x21a450f8ac50e2a 0x34ee36d86e910d6) (w 0x21b635686b310d9 0x1aa469ecac30dd1 0x34fe29e887d1052 0x2b862cd8ae10b39)) (q (w 0xe421784ab0745 0x350627c887c8957 0x21ca6a1c4f911fd 0xdec0df4d45905a) (w 0x35261bd84969a8f 0x352e0bd84cb1449 0x35362f787690de5 0x353e0bf844f0a81)))) (q (q (q (w 0x354628c84570ab5 0x354e32286f71489 0x1b7c32286f71715 0x35563ae86ee9717) (w 0x15326abc42f0751 0x16d4374454d8a92 0x356e31587269ab3 0x3122405c3251015)) (q (w 0x2fd417a851b050a 0x357e3648c029abb 0x1fc25b4c65916d1 0xc460347f1870e) (w 0x35863aa86ee980f 0x1bc26b1c565180d 0xe1c2514d658b4a 0x14fa6b4ca191acf))) (q (q (w 0x1acc252453f9442 0x298653084a49ad7 0x1d7c3774d6d8a7a 0x12926b8c9531adf) (w 0xbac69f4d739432 0x15026bac6d10996 0x253a6bbc6e91a8a 0x32326bcc9470b76)) (q (w 0x198428d834f0d1a 0x1bdc5be468d96ca 0x1e144464d7b89fe 0x132c1758a0b0dee) (w 0x350e6a189429afb 0x2d926bfc74f1015 0x171c3744d818e9e 0x36163b18d5c9b07))))) (q (q (q (q (w 0x361e2e3844d1aed 0x1bba6c4c5d70de1 0x114c3434d8b8eb6 0x191c1c2858c9b1b) (w 0x2fc418f8350870b 0x1c4435486e89b1f 0x209c4148a1f1586 0x25042da89489b23)) (q (w 0x36562bd81be9b27 0xd246cbc02f0225 0x366e3598d6c9b33 0x2c7438d4d9d90fa) (w 0x367e219809a963b 0x107432686ff1535 0x28f425087390e6e 0x351429c4da19432))) (q (q (w 0x368e36e84f90dd2 0x21fa5e8cbd11409 0x6ec2c04da58d9a 0x1a9c43e4da78c5e) (w 0x189c1eb86529b53 0x36ae2b2858087af 0x15fa6d6c5e30dd9 0x282a6d7c5d10aca)) (q (w 0x132c6954db18dc2 0x97c6144d2b897e 0x1a9c3598d409853 0x23fc3718d419ada) (w 0x36ce07c80f51286 0x200a6a3cd470935 0xa5403f4db581ae 0x8ac62d82909b6f)))) (q (q (q (w 0x25346c0834f04aa 0xb14670893a9b73 0x20a6ddcbe5117a 0x75c3338845908a) (w 0x36fe01b81da9b7b 0x36426e0c7550dd9 0x364630a86d30b76 0x370e1798c5b1655)) (q (w 0x37162658dbb11bd 0x200c0eb8db31291 0x2ac40bd82df169a 0x25346dd8db511be) (w 0x2f9445e82c51276 0xa540418dc5006e 0x35844a882c51276 0x29426d9cbe5117a))) (q (q (w 0x4aa6e3c30709d2 0xb74059814b096a 0x315c3468db902ce 0xa544058c9f191a) (w 0x24ec1808a5f064a 0x1c046b08951058a 0x25346d989530e9e 0x200a6d9cbe5117a)) (q (w 0x36e615f80b3006e 0x1bd46e4c30f0a79 0x8c43978729097e 0xc6c47f821502ea) (w 0x253418983230642 0x36cc4aa86d91b72 0x24ec14a8ca7193e 0x372e5f288bd058a))))))))) (q (q (q (q (q (q (q (q (w 0x320a6e6c2951b71 0x1cdc2a0864d0dfe 0x28f44168739158e 0x16ec374886910e6) (w 0x85c0dd89470d9e 0xc6c47f821502ea 0x373418983230642 0x329c6e58763129e)) (q (w 0x24f448e894d193e 0x36cc4aa86d91296 0x2f9445e82c51276 0x224c0ba8d169907) (w 0xc4c1918a0b11fe 0x2274147894e9b97 0x5ac0bf867b069a 0x1c44374853d0a72))) (q (q (w 0x224c50f8ac3105a 0x1b3437b888d111e 0x320c4a98dc51b96 0x22f46d989550db2) (w 0xa3c3b74dcd97ca 0x5fc1a8834d113a 0x37146e5853302d6 0x254436c8c8312a6)) (q (w 0x2f9445e8db312aa 0x189c2d486529b9f 0x110e33b844b0886 0x4fa225c5690415) (w 0x2ac404f80c102ba 0x110c225862707fa 0x25341478285113a 0x2f9445e82c51276)))) (q (q (q (w 0x27e33b894f049a 0x25042e085b507ad 0xd3434d819f08e2 0x4c44a78273013e) (w 0xbbc2d2867702b6 0x1f4c42586e90632 0x2b0c3e387d5109e 0x81c3bc87a70f22)) (q (w 0x88c16788311052 0x289443e853d0c26 0x1ccc12686431b9e 0x37146e58dcd1416) (w 0x320c4a986f70d9a 0xb14299894b123a 0x25446d989550db2 0x21f204fcbe5117a))) (q (q (w 0x1bdc3668dc502f6 0xc0417f895311be 0xb1449d809f05be 0x25545f288bd12a2) (w 0x1594570409f9b66 0x13c086413f8ba2 0x9ce42f894882bb 0x2cf43b4894f0c8a)) (q (w 0x1bdc5318a250dde 0xbbe6d98955013e 0x2524377885f1679 0x27c51282ef0dbe) (w 0xbbe6d989550dee 0x19141ebcd07129d 0x251c321813f1292 0xbbc35186d314c6))))) (q (q (q (q (w 0x27c6d989550dee 0xff62e886ec85df 0xbbe04f82ef1ae1 0x12c42b683fb0ff5) (w 0x26641c186a70d6e 0x24ea221c6e1094a 0x4646958575054a 0x254c37b86d30c2a)) (q (w 0x36cc4aa86ef0ebe 0x192c399444b813e 0x110c22589428cef 0x287c50c8af7076e) (w 0x20944148049106e 0x11342a08af9104e 0x22f44a5893d123a 0xbbc6d9895517ca))) (q (q (w 0xf5e04f85a507ae 0x27a221c30118b1 0x26643fd46a38dde 0x108e21184248fa7) (w 0x28f450c864b0706 0x1b8450c87d3084b 0x121c2a08943104a 0x253c24984c1089a)) (q (w 0x1a8c3af876912a6 0xf5c1b583f706de 0x25544a5893d123a 0xbbc25f809f1b66) (w 0x212e536858c87af 0xf5c3784c838946 0x1b7c5d443d7813e 0x174451e89491753)))) (q (q (q (w 0x11342a086f1104a 0x1da44a9894f0dee 0xf5c4a386ef0ebe 0xf5e6d98955013e) (w 0x34ae0c98c5b06ad 0x31ee2b086d318f5 0xa940d987ad0ff5 0x46465a8c9d003e)) (q (w 0x784416856f0ada 0x223c4498837143e 0x1b7c3228733111a 0x252436985611716) (w 0x17a42ee8947167a 0x130426386f10b4a 0x1da44a9894f0dee 0xf5c4a086a30ebe))) (q (q (w 0x25544a5893d05de 0x25220d9c09f1b66 0x21ec51e8ba910c6 0xbbe37b85370e22) (w 0x19145d48a910d01 0x16942ee894907af 0xbbe37b82ef0de2 0x192c32687c904e1)) (q (w 0x46434086870436 0x22344488a1f0612 0xaa449d45378dee 0xd343c386b905fe) (w 0x86419388870ade 0x9c410b8cb50436 0x20ec184868704ca 0xd3210dc6d3129a)))))) (q (q (q (q (q (w 0xba4193893b18c2 0x1a8e16f894d042e 0x1a8c54d82e30595 0x1f3c10d88830232) (w 0x192c32687bb0f8e 0x251c37b889d123a 0x124a10dc93d1296 0x121c22582cb86d6)) (q (w 0x21644a18837143e 0x86c39986810dc2 0x12fc26084c70a6e 0x250422685bd1446) (w 0x251c59e86d305de 0x5ac372894b127a 0x5d447f810702fe 0x22f40d9817b11be))) (q (q (w 0x1bdc3b4894f17ca 0x255404f875f12a6 0x121c249421b9b66 0xe1c1b5894305df) (w 0x17a44a083bd077e 0x14e425f8d650de2 0x223c4498af7105a 0x6cc08582731752)) (q (w 0x254c37b8be5117a 0x1da44a7821b0ebe 0x42e6d98955013e 0x42c2268a831281) (w 0x86c04f8769129e 0x27c6e18bec813f 0x5fc44e817b11be 0x22f40d9817511fe)))) (q (q (q (w 0x2ca204fc94d17ca 0xc7c3a287431852 0x6ce2cb81da8217 0x86e0c48c5b0699) (w 0x9ce27f80ff11fd 0x23fa225c7550e85 0xc94191895509fe 0x40407d8d428a6f)) (q (w 0x30a40d980828d47 0x1bb43a187450d86 0x9cc5b841b38eaa 0x1a8c0d9827392aa) (w 0x6ce04f84ef0a6e 0x1b346e285af1a75 0xc040eb89531292 0x14dc4a682df169a))) (q (q (w 0x70c2778c95129e 0xa5404f82730106 0x6cc4a882c51276 0x2ac2351cbe5117a) (w 0x1a8c35cc2951b72 0x2544162893b0a6e 0x2f9445e809f0366 0x1b040598494813f)) (q (w 0x152428a87410206 0x42c61481d5031a 0x25143ac808310b6 0xc8414a82fd013e) (w 0x6ce4a68b4d17ca 0x253c4a38c131281 0x25242d785a90b6a 0x30a415f81d704a2))))) (q (q (q (q (w 0x2b7c29bc09f128a 0xa54180895305be 0x25544a68b4d0642 0xdec24946a38366) (w 0x1f1e02787f08f5b 0x25045cc8aa71285 0x21a415a8a191a8e 0x1ba46da894911fe)) (q (w 0x14dc0ea81d7031a 0x1a8c25f82bf10b6 0x1b3417e809f128a 0x25345a68321052a) (w 0x255436c830112a6 0x122c40145378366 0xafa351cdb5092a 0x13c60647c983aa))) (q (q (w 0x12fc3e486a28f9f 0xa544a085c715be 0x36e46a382b48d47 0x15945c747c9852a) (w 0x16bc2dd8949128e 0x12fc26e8adf0b4a 0x27c4a2894d0f92 0x253c351894f12a6)) (q (w 0x27c4a285370eda 0xc044a982fd05be 0x25544a68b4d0642 0x2b145ce41b38366) (w 0x2e5c4a845379432 0x27c4a281b30d47 0x6cc19286b88367 0x1fc618d8ab28f93)))) (q (q (q (w 0x2cd2443c25103b5 0xd441ab87f18fe2 0xef244ec1b3129a 0x11b4350493d8fda) (w 0x17044a789411297 0x12b2548c5a50b76 0x2dc62438b3d8072 0x2e3e27785091286)) (q (w 0x2ffc4a98a910f02 0x8c44a38b9712a2 0xc6c6da82150376 0xcfc59a8ab10642) (w 0x25540d9894d0626 0x22740c688ff0f92 0x6cc35c809f128a 0x4de09b8160913b))) (q (q (w 0x1eac50f8c510e26 0x225444685bb0c2a 0x2e3c0dd8a0b128e 0xc6c47f821502da) (w 0x1ae418983210646 0x2cd455881a91b6a 0x1b3436c8dbb11be 0x254c4a8894f0dee)) (q (w 0x22743b2876b0eda 0x25340d987c912aa 0x27c4a28be5117a 0x1ae65798ba88367) (w 0x1a8a3e4c19d1895 0x22f40d9893b058a 0x27e04f894517ca 0x6ce2b085a70add))))))) (q (q (q (q (q (q (w 0x13c4351c4831ad9 0x288438d489d8982 0x2a46263861b1646 0x31f45c7cc9b0dd1) (w 0x2daa5cec97d0b76 0x1b2a5b5c34f19aa 0x5ec2a14be58aca 0xacc14c83629827)) (q (w 0x3186321813e9897 0x2cb264dc6610e89 0xe542cd4cb582ee 0x350e2b286651a77) (w 0x1cfa6a3c1b90571 0x7b42ce4d718cb2 0x36d628b87449b67 0x36e616b82ff0259))) (q (q (w 0x4ae0c881850255 0x1cba6ddc2310379 0x2ec0954dc3860e 0x372e33285a29b8b) (w 0x1d126e6c3070e55 0x1cb26e7c65f0a4a 0xc143944dd189d2 0x125a6e9c6390e02)) (q (w 0x12526eac495080e 0x13842ac4cc5998a 0x376624384ac9baf 0x376e2b68a130d01) (w 0x31f26eec5dd0dd5 0x25f42de83b70fde 0x1d0a63ec35b06ba 0x15fa68ac73f1a2a)))) (q (q (q (w 0x1c8c1594ddf86f6 0x3786601849b0d92 0x2cb26f1c48718d9 0x36c5574de582fe) (w 0x37a6193834c9bcf 0x14f26f5c45907a9 0x14f26f6c4bf02d6 0x66c2ac4def82ea)) (q (w 0x118c2ab4df18eca 0x37d614586a09be7 0x3746fbc37b0935 0x37ee24584949bf3) (w 0x95e0fe825706a9 0x352267ac62b19e9 0x15942c14dfd8916 0x38063b28aa29bff))) (q (q (w 0x380e214842b0e89 0x1c9a702cb3d06c9 0x10142498e078d82 0x61c2984e098802) (w 0x382e2018e08830f 0x28142d88a1b1a69 0x286e1af8971089a 0x1ce269ac5df0de1)) (q (w 0x36c5534e0d94ca 0x384622c869e9c1f 0x384e350842b0d31 0x14f270ac6630d31) (w 0xe942564e1789f2 0xbbe1bd82ee9c33 0x261a70dc6c50afd 0x36ec2bf4e1d81a2))))) (q (q (q (q (w 0x1b1470fc5831b77 0x388e23683d49c43 0xd62712c1b917b1 0x7fa713c0ef01ca) (w 0x34c6fe4e2983a2 0x38b63b08a949c57 0x1bba717c2490ca9 0x1a456c4e318e92)) (q (w 0x1d463a886ee9c67 0x1ba271ac75b0dd9 0x1da42fd4cc7998e 0x38e626f84929c6f) (w 0x38ee26f874d1475 0xd7c1ae84f90941 0x38fe2f886f09c7b 0x1bc2720c1711ae9))) (q (q (w 0x28642504e438bc6 0x389614a8e249c8b 0x38d2723c0dd193d 0x12fc3964e358bae) (w 0x16560e185949c93 0x2c4a093c12705b9 0xa5c1584e4b8372 0x9d45444e4d8372)) (q (w 0x10c401983a89513 0xf62727c3cb07aa 0x6f2728c3fb095e 0x1afc2c08e53845a) (w 0x9240e24e558e4e 0x29d272bc58d0b22 0x2e3c2b64e598aca 0xad25c7c6cf0c2a)))) (q (q (q (w 0x298a72dc29501be 0x16c41c24e5d8dee 0xc1c3b1872e870b 0x3c00888329cbf) (w 0x118c0074e6191a2 0x171c4f14e6388ae 0xc7c5b24e658b6a 0x1cac43787269ccf)) (q (w 0xd4075809690df 0x34e62468d38812f 0x2b8e37b82eb15c5 0x39a622781770a81) (w 0x396231dc63b0b09 0xc1c3944e598baa 0x137453d4e6b8d7e 0x98421b866e94f7))) (q (q (w 0x39be361885a9cdb 0x14e2738c4130721 0x29b42514e73904a 0x1fda536c3871596) (w 0x24b273ac2b30166 0x1424495892514da 0x249c2f585f50bbe 0x68c01781010402)) (q (w 0x3bc07287f69cef 0xc7c73b89389cf3 0x36dc49881b503ee 0x39de07d88fd006e) (w 0x13fc49380ff11f9 0x1b7c3228a6309ee 0x1da449c89330dee 0x113457d4e7b8eaa)))))) (q (q (q (q (q (w 0x132c73d86ee9cfb 0x24dc021892902f6 0x24b417f88dd1ade 0x39d44988b4d03ae) (w 0x2faa73ac295006e 0x37c44988dd105a 0x2fae28481751b62 0x249c5f58b971251)) (q (w 0xacc05987f70202 0xc8c49c8b4d11fa 0xafc04183130642 0x24dc14a89311cea) (w 0x1fc41004beb9ade 0x36dc01780371cee 0xacc15880b30fee 0x34da73ac2951262))) (q (q (w 0x39d45a68e778642 0xa544988beb123a 0x1b8c1c3859097d7 0x15ba73ac1a70346) (w 0x3ac47e4e7b8c2a 0x3a06021891c9cff 0x22445d484ff1cfd 0x68c322858f108e)) (q (w 0x1bba73fc6df034e 0x17c42f185ef1c6e 0x22ec2d28e7f1266 0x35bc49b86f717d6) (w 0x24e44968b971252 0x1c4271bc6f11ac2 0x36444188dd0996 0x1b4c30a8c771076)))) (q (q (q (w 0x175c2e889331256 0x24a471b86f10b4a 0x358449c86f7172e 0x35bc49b8beb1176) (w 0x2e4c38840d9852a 0x2fae495861518ee 0x24b471bc6450b1d 0x2ff424c4e7f9266)) (q (w 0x2ff606e82b305be 0x24742ea85e71cfd 0x16940d381a3058e 0x39fe4348ac50db2) (w 0x193c3c18483071d 0x1f74496858f0b22 0xdcc49987df0bb2 0x31dc2b986210c2a))) (q (q (w 0x20dc35e8ac51256 0x68c43588691cfe 0x6840048005034a 0x16944978921034e) (w 0xeac37b86d90d9a 0x3e408087f68013 0x24374438f924e 0x24d436c86cd0b4a)) (q (w 0x2606c8e791176 0x176c4968e75071d 0x31dc30a891d1266 0x20dc562892b058e) (w 0x1ba443588691cfe 0x39e445d8009124a 0x24d436685a50db2 0xc7c15f400981b2))))) (q (q (q (q (w 0x24c415a8b5103e2 0x73c041438f852a 0xa541c780d70fee 0x22ea1c7c0091272) (w 0x24d406e87dd858e 0xc7c03f4e7f81b2 0xa544988e7f16a2 0x1fdc07287dc9cff)) (q (w 0x24e406c89351cfe 0x261c7891d0012 0x185c2208b0f1941 0x31dc2b987950a82) (w 0x13fc41b882d1b0e 0x1ba447e886b10e6 0x22ec3fb817b01f6 0x2afc72380d711ba))) (q (q (w 0x24840d381a1000a 0x1b3c64f85a5125e 0x24e436c81b91256 0x24dc65381f10106) (w 0x36449a82950012 0x24cc3b18b6a800b 0x329c0da81f7000a 0x2449b89310602)) (q (w 0x247238936800b 0x1448e82c71176 0x2daa002c0d9126a 0xc0449881b503ee) (w 0x329c00289290eca 0x24a47408009126e 0xa545ec4005800a 0x80415787f08013)))) (q (q (q (w 0xaf43fb802f03fe 0x1605980051262 0x1415f80370fed 0x7f2002c2950166) (w 0x2ec081438f84a6 0x24c45c44795839e 0xa5473b8005052a 0x1f7627784a4800b)) (q (w 0xb1c497ce791175 0x36449a8005123a 0x3660eb8bc2800b 0xafa55fca770949) (w 0x3746044b6b99ee 0x24942f789329713 0x68c2c78e750c8a 0x1c9a5e1c5a5034e))) (q (q (w 0x331c73a4ca189be 0x138c31e872899ef 0x24b473a89249cff 0xd42740c5d70bde) (w 0x121c6a44e83830a 0x3a1e32c8b649d0b 0x3a2639684bf0a71 0x163a745c1b503f9)) (q (w 0x13bc3a2473b8e76 0x17ac3784e8d8c86 0x24ac3698bea9d1f 0x1bdc27b8ba897d7) (w 0x3a4e3aa89389d23 0x38de0d381a31c6d 0x3a5637b84f70e65 0x31da74bc17b11b9)))))))) (q (q (q (q (q (q (q (w 0x37a274cc92b0c2a 0xbc47264de9830a 0x2d3418f8bce9d37 0x23725e7cd8f17e2) (w 0x30406d82a905d6 0x247c36a81a1034a 0xc945684bf1800a 0x167421883a29b1f)) (q (w 0x33de2da8cf69d3b 0x24ca74fc6430d01 0x17c44958c770c2a 0x247c36a85a50bd6) (w 0x24743788ea1800a 0x20dc002891f0582 0x247c36a8e989d47 0xdec24c4e99800a))) (q (q (w 0x3a7674e8a749d4b 0x247c75182c51269 0x39e673c88bb000a 0x384270bc1751c2d) (w 0x1bc449a4e118cbe 0x3a9e6b089389d47 0x247c754c2c5125d 0x16947404eab800a)) (q (w 0x10142bf4d279a4e 0x24b45e18e929d03 0x120424a4e938bba 0x1bdc5f58789097e) (w 0x1e1c3aa8bf11272 0x174474c883f106a 0x3a4c4928e75125a 0x69c0d286ef0de2)))) (q (q (q (w 0x210c002891f0daa 0x69675589351cf2 0x36244968bc30de1 0x6944998d271272) (w 0x3aac49a8e791086 0x39d46c4892c834b 0x39e44218d4d124a 0x3a8a41fceab126a)) (q (w 0xb0448e4bc39d56 0x247c73a892d0bbe 0x38dc7534beb800a 0x2fac49285dd125a) (w 0x22ec41f89331786 0x24d473c8843034a 0xb0448f41a59d56 0x16945e1483f800a))) (q (q (w 0xa6c15f41a5834a 0x2fae14482009787 0x2b740c88b1f1511 0xb0c48e83071262) (w 0x18f258fc005123e 0xd3a5f8c40f046e 0x1d7c3764d2785be 0x39e636084989ceb)) (q (w 0x24da5c8c0c11721 0xd52749c1a51ade 0x10a42ae4e99832e 0x1c0c3d6897a9d47) (w 0x10a423c85310912 0x15744058d5d1c12 0x66c3e48df101d6 0x1342405c4df1262))))) (q (q (q (q (w 0x16ec63b4d5d87e2 0x1448f86d11256 0x109c07783a89c13 0x17b4753c3d107aa) (w 0x33dc492806906f6 0x2474368849d0b12 0x24d416288bb0586 0x33de002891f1d26)) (q (w 0x1fde715839d0fed 0x1fdc755c0390745 0x7442ea859d0862 0x24b23fbce590aca) (w 0x247424e87f719ee 0x24d416288bb0586 0x1fde002891f1d26 0x3602405c7651015))) (q (q (w 0x190c49c8cf7864a 0x69c0d1858f1c6e 0x32346de851a9c6f 0x3ab6498874f064a) (w 0x1b1c25187cd157d 0x3a223e6c4f7057e 0x1ce428d86f50cf2 0x1f3418983210e6e)) (q (w 0x744756893909ee 0x38243098e37125a 0x28645628a3d105a 0x21ac4348873106e) (w 0x1fdc49585bb0dd2 0xb0c48e86d11262 0xb1445d880b1252 0x69449b8005123e)))) (q (q (q (w 0x38267498935093a 0x4460e881110401 0x18a271bc28b0bb6 0x327429e83f90986) (w 0x2b144168c770ae6 0x21ac4348873106e 0x38dc49685a90dd2 0x1fdc47e892b09f2)) (q (w 0x2c7c0b5818511ba 0x382449987631b0a 0x247445d880b1252 0x24d436882c3058a) (w 0x24c40d289371d26 0x248410281a70342 0x69624e8005123e 0x24d2102c22b0c79))) (q (q (w 0x1b8449c86dd1ac2 0x3a5c59141a5834a 0x38e425f84e91252 0x15cc49b836b0926) (w 0x212441b882d1d42 0x191436f858f1086 0x24b436b8d611272 0x17d42ef892b124a)) (q (w 0x24746b286f10bd6 0x69c0d081a3107e 0x341c4998005123e 0x24bc0d28927090e) (w 0x68e1838ab68343 0x247c0d08ea91269 0x2eec5d44005800a 0x69671388c08343)))))) (q (q (q (q (q (w 0x374a0d3c36107d9 0x1d2c74343ed8e9e 0x68e3b181a28c53 0x32f23fbc5a9186d) (w 0x180c728480b8b52 0x21e626b8878907f 0x222a45dc5a718e5 0x1b54571488b8dae)) (q (w 0x237606e8c389183 0x21b247ec3f119c9 0x1d5c5e7486d8d4e 0x247e3ab8cc8923b) (w 0x95a490cc2f1739 0x1d943e4425784ea 0x14de37185368f93 0x2d22492c5bb171d))) (q (q (w 0x86465c49278da6 0x109628384248433 0x34fa494c6e1157d 0x1d3c346492b8d9a) (w 0x1f3636e87cc8d1b 0x11f623f83db08f9 0x11fe29583e50a5d 0x33ca295c6df1175)) (q (w 0x1b8474a452f8916 0x24b603089829177 0x862199c3331b79 0x1b546be42198da6) (w 0x109621f8424925f 0x24c64a880671161 0x24ce4a880611569 0x1cea49ac1b5194d)))) (q (q (q (w 0x1b5c2b9473b8dbe 0x340249bc561035a 0x2fcc55449398022 0x260e27480df061a) (w 0x2312554cb071b25 0x562026c04d1602 0x1f841b94ab797e2 0xa1c3504abf8ff6)) (q (w 0x10243974ae38c66 0xe1c24284a69603 0x15ec1bf4b078dc6 0x113430a8b1c963f) (w 0x1b7437189e49693 0x2e761c3858c971f 0x12046264bbb8ac2 0x21a450c84a1076e))) (q (q (w 0x232a5e7c8730fea 0x34a25f8c2c71c8e 0x275465d4c2f84aa 0x30e638086ca986f) (w 0x31ce319830b0e5d 0x11b427081950ab9 0x73c0ff4c778eda 0x31444134c9d80ba)) (q (w 0x32ee30a8b231973 0x32f607880e71031 0x150a664c5c312a9 0x129a672c6e91a8a) (w 0x15b2679c6e3070e 0x1adc353836d0c2e 0x2e9e5d384949a03 0x239606e88e517b1))))) (q (q (q (q (w 0x3392694c19b0225 0x13b424c4d3f889e 0x35f61ee83e906c6 0x26fa6c9c1711b0d) (w 0x246a6dec4ff09f2 0x36f66de890909ee 0x269a6e9c6b70949 0x2fee5fd89d70b82)) (q (w 0x22ca5a4c6d31691 0x462704c8990996 0xd9c6be4b119622 0x389e30a8d529afb) (w 0xbfc07780e51af9 0x35f606e824f0602 0x394644d817d11b5 0x39440b881771131))) (q (q (w 0x168c3068a4a9ca3 0x269462d88a29497 0x269a743c44d08a6 0x219a744c453089e) (w 0x3a4e456800f0022 0x2bfa74acea30ab1 0x9243424aff8e92 0x1ab433b423d847a)) (q (w 0xcac5d846778d66 0x2ec60e880828d5b 0x14ba532ca651751 0x1ce24c3c0d7130e) (w 0x14043994baf975e 0x14244944e978dfa 0x3a8e28184a49d43 0x2a6a3f5c7eb0721)))) (q (q (q (w 0x3aa600285010a0e 0x14f2756c6c50931 0x202757c54107e2 0x143284081800a) (w 0x1dc600287708ca3 0x1dd23bec0050ef9 0x143bd4775800a 0x1f0600287c08ef7)) (q (w 0x1f0a042c0050109 0x143df47c3800a 0x1de600287788f7f 0x2662103c005040d) (w 0x1454d4999800a 0x323e0028c8e9537 0x3682005c0050015 0x143e94da1800a))) (q (q (w 0x1f4e25a8528800b 0x802357c6af16b1 0xdb42b64b59839e 0x1ef440f4eb19536) (w 0x167240fcd5d0f7b 0x35762b281d10baa 0x3ace11882250d35 0x158432285a70e75)) (q (w 0x1543b8878a8e77 0x1efc3d881c48ee3 0x3ad627b87388f17 0x271c008800f10a1) (w 0x3ae63be83d89d6f 0x315c25a84351cc1 0x297c205874f1b02 0x3aee1928301191a))))))) (q (q (q (q (q (q (w 0x20ca203c4071601 0x2eac04f4a15942a 0x1b6436d89e89603 0x3af659c85a09757) (w 0x3afe3c1881d099d 0x192c39984150d01 0x21c41848869147a 0x74c1d0859e9d83)) (q (w 0x13d427887fa9d87 0x3b1e3708ac69d8b 0x3b2635f86c705b9 0x3b2e37085090949) (w 0x168a766c3410ddd 0xa2c4a64ecf83a2 0x16ec2e18ed193da 0x182c30887289da7))) (q (q (w 0x3b5e14589ec9dab 0x183c30585d31bbd 0x3b6e27f87809db3 0xc9419189f71226) (w 0xf841f38eb70626 0x27cc76689f107d6 0x3b761a083391daa 0x287c38a82eb11e5)) (q (w 0x156444684bf09c2 0x244c29886f71836 0xf9c192832313ee 0x3b7e4db831307d6) (w 0x3b7a770c0330745 0x1b2a76fc6d1093a 0x3b7c66984870576 0xfac1f383e10c22)))) (q (q (q (w 0x27c419f8edd0c1e 0xce476a89f31d9a 0x171c76b42bb8682 0x3b642c089a5037a) (w 0xaec2d28ed313aa 0x27c4307860b041a 0x253215dc29f1d9a 0x18346224ed38586)) (q (w 0xd0476a4c458c1e 0x173c2ce4ed78672 0xb1c12788d09db3 0x312c6af4edd93e2) (w 0x357e06e8d970566 0x183c30681f71b65 0x167401d859a83ef 0x125c1b181f71b2a))) (q (q (w 0xae415986c90532 0x7de307860d041a 0x1f6c0ec80390b45 0x183c30681f701ae) (w 0x7de15d89670672 0xacc36580b90fb5 0xe4205cc60f0c22 0x44a15dc7fb0fce)) (q (w 0x14243c043918166 0x18341478b2e9b67 0x2cbe30583e707c2 0x3b462d785b71da1) (w 0x398476fc2c71299 0xf841f383eb178a 0x28ae37b8a2a9dc7 0x28ac4f6828b1dc5))))) (q (q (q (q (w 0x7dc4f086db0626 0x1b2a771c32513ee 0x293c7714ee5852a 0x7dc4f086db0d9a) (w 0x377a76bced713e6 0x3b5a6efc60f0c16 0x7de0fb89e11da2 0x7de0fb8ecd13e1)) (q (w 0x2cba766c5eb0dd9 0x2cbe4a68ddf0086 0x23cc265817d19c9 0x84476e8ce1101e) (w 0x27c422782c312ce 0x27cc40787289daf 0xb0c4b38ed70d9a 0xf8410886111d6e))) (q (q (w 0x1b6c30583eb07ce 0xc043944ee393e2 0x1b3436889f312ce 0x3b8a773c60b0c22) (w 0x2cbc2f289a50086 0xf9c1478e93129a 0x27c476883e107d6 0x3b5c4d24b2f9c86)) (q (w 0x27cc2bf86cd06f6 0x1db43b186951d6e 0x2534307860b165e 0xfac1f3828f1d26) (w 0x27c476886db07c2 0x3c43ed46959c86 0x377c4d24b2f8722 0x2dc42438e189daf)))) (q (q (q (w 0x13bc27b8cd31c33 0x84c1328e871766 0x16241f583e707c2 0x1b7c3af89f30b66) (w 0x3a1e3aa89f70c8a 0x3a1e74385e91bbd 0x27c41618edd12cd 0xd1c0218eb71d0e)) (q (w 0x25341f583e707c2 0x3a1e4ea869513da 0x13fc1a881891225 0x1bdc56f873305be) (w 0x1d0276ec6db0c8a 0x259a771c60d0c22 0x253476a83010586 0x1a1429a8edc9dd3))) (q (q (w 0x21c451e83090e66 0x191436d85b310d2 0x10c4a645358dee 0x3adc29a86e89dbb) (w 0x27dc77489f31dba 0x27c436d8ee71dc6 0xfac1f383e104ca 0x844106829103ee)) (q (w 0x275434a89ed0b66 0x2a6a29ace87129a 0x3a1c37746958c3a 0x182c65045358a6a) (w 0x1d543a04ca18c22 0x18340fb87409d0f 0x76c15f4edd8c22 0x14a414a80fb1dd3)))))) (q (q (q (q (q (w 0x1d1c2c48211093a 0x259c1f583e70eb2 0x21ac41b81b3035a 0x25342d686db0dd2) (w 0x1b3c3a789f30c2a 0x18340fb8e8713e2 0x1d5c4f685350c22 0xa545b54eeb9dba)) (q (w 0x6b44b38eeb19a6 0x1ba443588370366 0x1b3c36d85ad0422 0x1d3c4f986150b12) (w 0xf841f3875713da 0x3a1c4f88edd07d6 0x14d4308860d03ee 0x36fc15f4b6b929a))) (q (q (w 0xb0407988d09b7f 0xa547744edd929a 0x3b744b38ee99b6e 0xf9c1f0821119a6) (w 0x3b762c481f707d6 0x8444f9880f1da9 0x7dc1088ee89dd7 0x3b4c4b34eed8b12)) (q (w 0x13dc5c54ed39dda 0x1dac4f68eb70c2a 0xfac1f383e10ed2 0x35bc37789f31ddb) (w 0x16b41328ed313e2 0x253476e8b6b13ee 0x1a459745358a6a 0x1d3c76a4b2f934a)))) (q (q (q (w 0x2dae10889f3101e 0x377e4d285ed1bbd 0x244c0bb8d87165d 0x18443a384ef0a46) (w 0x3ac2944b2f8c1a 0x1b3436d8b2f0e8e 0x18443068e8713e2 0x3a4c77187591d6e)) (q (w 0x2cbe1f083eb07ce 0x21cc4168b4f0a81 0x2cbc730817f0dd2 0xd2c3ac8eb708a6) (w 0xa2474986cd1dc6 0x27b41f083eb07ce 0x3b4436d85350516 0x18340fb8e8713e2))) (q (q (w 0x36044f94b2f8c22 0x2cbe0fb860d165e 0x203c5a7c2c512cd 0x182c10886110e52) (w 0x39242a14ed193e6 0x5fc5348861105a 0xd1c3b28eb708a6 0x3a4c305861104ca)) (q (w 0xf841f583e70512 0x14d414589ed0c8a 0x27cc7688b2f13ee 0x21845e288d090c3) (w 0x21846b789f090c3 0x3b5c4ea486193e6 0x39262d285a70b62 0x87c16784af1535))))) (q (q (q (q (w 0xe1412287110ade 0x158c30a8d2d0232 0x1b7c4c286010ac2 0xeda2b1c5b10dee) (w 0x1b4c2b14ed1870e 0x28f439a8e8f186e 0x215c41b8a1f158a 0x11445d9868510b2)) (q (w 0xfac1f383e10b62 0x158e37b86450dbe 0x183c30884870d95 0x2a4c4d24ed3852a) (w 0x377c4ea45638ac6 0x30c4534861508a2 0x1b3437488710612 0x1b7c724856313e2))) (q (q (w 0x21844fb89ed0c8a 0xa241458e93165e 0xf9c1f082650a6a 0x12fc5c8453587d6) (w 0x218659b82be8ac7 0x259c67c83470ddd 0x25342e8820d0582 0x2b8429a89e10bbe)) (q (w 0x14d44f0860f0c1a 0x1fae3be87ea868f 0x31fa534c6f70e21 0xe042514b2f85be) (w 0x21825c8c5a3166f 0xb1c4a681d1058a 0x39841a389f110c3 0x7dc1f583e707c2)))) (q (q (q (w 0x126a0fbc53513c2 0x132c47980db06fe 0x185437b8a23097e 0xf841f58c370da6) (w 0x31144f0434787ce 0x1940cb81128a6b 0x7de5e281f69bbf 0x26da724c043013d)) (q (w 0xa544724e9381e6 0x275453f858091cb 0x183c30582130422 0x3b5e2438e389dab) (w 0x183e307860d1d9d 0x1d1a444c8890931 0x3b3e30686110a2a 0x15ba76ec295057d))) (q (q (w 0x2a6a10fc21f0446 0xe1c5e84ee3849a 0x21525e8ca19158a 0x7b42c34eef8f86) (w 0x192454d4ef183e6 0x3bd637b87129de7 0x2e7277bc4f7136d 0x299441286b1158a)) (q (w 0x1b7c22685b10a82 0x1eca77cc4f70c8a 0x194277dce570ef6 0xdbc1df4efd8982) (w 0x28642128af7000a 0x2614300887b1102 0x13dc1a34eff8dc2 0xd1e4d2844d0ad2)))))))))) (q (q (w 0x3c0615986c90929 0x1fb45a04f0381be 0xb8c54d84250706 0xb7c781896705d2) (w 0x131c4798eff0232 0x288c25f84c10996 0x180437084f7171a 0x1b4c37885a5130a)) (w 0x14c37b844d0c2a 0xc03 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,465525886210949823445525536671426889138180),(4,12148048025),(5,19949194611137382822494212),(7,1053962173398220935),(8,1053962173398220947),(9,85771705958428),(16,126033025614159698469126149),(33,1843241),(38,900803498021822473),(57,16712081633),(63,12752142471),(64,47522051017481406482645614444041871364),(65,17114218662),(66,389300641935232441916208542080817074249745),(75,113259966496911),(79,1376296),(92,1058449278673240198),(108,1071984270167023791),(126,136353871552632),(133,9445881512302029979820),(136,8560329678483520495769),(140,14020088513050473963580),(143,66497856775239681491239059),(146,9224371956933029240979),(147,75564874335441879278280851),(149,981873239855931538),(155,708130115659372115452030607389),(159,136905171460325),(162,837758051981418645),(168,544759509646406076895413289100),(174,10330505461644010881041),(192,5030552625516973389041000359534712),(195,628941550262556261794629034137),(208,13245334269153927553118),(209,139104395829405),(210,548888),(211,222108194734179),(213,2535603289261842429467073706270749),(217,107598678099293235598630948),(226,1324083581899038726),(227,1324114368627269638),(240,3449191),(242,139103322128532),(244,12080848948),(251,1925297),(258,1080994217999302833),(259,1769972931565568044),(261,1026924081684324520),(268,114861087508177387602190381),(269,8633932013791847112849),(271,107598678058756990325727277),(286,13577312602188096593959),(288,139654620700759),(295,12617949337),(299,9445777897071450554528),(313,1144006670839177256),(322,132506856145073),(349,2150187984958800258232302042628102),(357,14765670469),(375,125908847091913),(379,1053941830553813149),(380,1139539361270243502),(381,1139539361270186141),(388,3481969),(391,13023973340269748404286),(399,140203437580460),(403,128655679651999),(406,9408924973760431595656),(407,77380661348778229326250143),(408,127005539819679),(409,140754603008175),(419,4766861479119955338003934467596375),(428,9798991939),(433,13221642374),(434,13355860102),(435,14161166470),(436,15234908294),(441,1459208065542299652),(442,1459221259950268420),(447,125358017413317),(450,108203214796074095909396553),(455,8560149533948669903012),(456,87971199082632),(465,963883583378350214),(466,1035941177416278150),(467,1148555909729329329),(468,1035945575865442438),(491,314473646385435442613838397520),(492,15053020595190753755202),(494,13758513286),(497,13892731014),(500,14698037382),(502,140204712960173),(510,140754200355045),(511,129661279064764051601522700),(515,1153060606586691772),(529,68629144009654251201440942259461283910),(530,15237582624165011775561),(545,9445872501804106162344),(549,1148555360644874430),(554,2271892346101135253292025345753104),(567,1153045214430232671),(574,1080987069898621072),(575,1144037465621446814),(583,1044934630963486856),(593,188022797295686),(596,1540284404713701407),(597,14966915271),(601,126941712488478997090025498),(638,12986944721041146249247),(653,139103925936302),(661,13208440776058035019846),(663,125357748822163),(666,129208186904678),(667,15237506058024617959494),(671,14056855885013754445856),(678,9335178524913900683425),(689,6241689621),(691,15436906723),(714,108205022599515166208704582),(768,338960286101806430342752230557623593017369),(772,1720444884563615838),(775,129208120033449),(787,13429734148748914294828),(788,1148557009375518910),(797,8449626711987856973988),(798,1080994217999302828),(799,76171182140357687318487176),(800,1135037413527748780),(808,314470321470415540720478142508),(809,13503521126143398363182),(810,13503584177088541343790),(811,13503584176538181550126),(822,1144046262788341934),(823,1080995317645164718),(824,1144046262788145326),(825,1144045712428351662),(827,14093884491595489370191),(838,1148557009375543486),(841,5213203265182545509298726564601992),(842,20771479616327491572077834781940203566),(849,35666890770370808922169376),(854,1153061709118447775),(855,1720444882952634419),(860,12655038458795221901406),(861,188022797295667),(862,126035018231867610875183154),(901,1144052860663316666),(910,9482765988852080984242),(924,1720444884026638398),(925,38387564200851427920691238),(936,17114800369),(937,17114800353),(947,136905372737737),(952,178283314408939000453610389508),(953,103365905481887),(954,1787965337157812228),(955,140750106255527),(956,1751958533056086060),(957,1823994134176776196),(958,1842008532686258180),(959,3121495),(960,4686036011203080994878),(961,14352044320389790793794),(962,15385147574505182036028),(963,3547445),(964,124826092412252981700476978),(965,32038674249289998237229062),(966,3252489),(967,3318031),(968,3547409),(969,3252501),(970,7895967663704539095192),(973,98966314860596),(975,6641539505101927538740),(976,3547417),(977,3350811),(978,2892061),(979,3547421),(980,1135011022027219100),(981,3547423),(982,125908847050953),(983,136905372795105),(984,3252519),(986,3350823),(987,1044962122512515238),(988,3547433),(989,14499618272979467206722),(990,12876304794493026664514),(991,1783483730447679532),(992,1819512527466643500),(993,1842030525603495980),(995,314470925933311835585707712529),(996,139103926231185),(997,3416373),(998,7748727289404285895216090713956439),(999,99136086640974748669124625),(1000,3350841),(1001,8265145769249180598430),(1005,15771779206),(1006,1540353676026765394),(1008,3252549),(1009,2990405),(1011,3252551),(1012,14942340130748496445506),(1013,252563344724350999821138575364),(1015,2924873),(1016,1053947328783098033),(1017,3481929),(1018,3514697),(1019,13208413748962578186278),(1020,126034501605920164077404172),(1021,14610298737421724516418),(1022,124826092304153396034289690),(1023,126035018123768025208995866),(1024,9798991979),(1025,92368775725096),(1026,125354124558436),(1027,109960961769544),(1028,127008492937417),(1029,13208413752811003355174),(1031,103915996954748),(1033,3514711),(1035,138548264091772),(1036,139647775719550),(1037,131951194325104),(1039,2515281262251981717995589676318748),(1041,117657543163990),(1046,3514721),(1047,126453636186214),(1049,83572682702872),(1051,3416421),(1052,3449189),(1053,3481957),(1055,15053034108739421585474),(1056,2535603293493525574025291447631910),(1058,1153061708312854694),(1059,3481959),(1061,103669742959008987713650758),(1062,108203214755541699263078479),(1064,123155101302880),(1069,140749435166880),(1070,3023201),(1071,16711999717),(1072,1058472918776750105),(1073,16711999689),(1074,98965845491764),(1075,80274013601808),(1078,4612231011163079073852),(1079,77380587633866128682901678),(1083,38388006967746293205008422),(1084,1153060609002791112),(1086,309521886338924840862301519904),(1087,4464634540025644245065),(1091,1035925232349929606),(1092,7221082575991346526734764930252836),(1093,107598382910851808959569961),(1102,4612217496515839189024),(1104,1026930674324283433),(1117,14093884498193632993367),(1120,14020097521897922011165),(1121,1085493419378811016),(1134,120958427013254),(1138,125356473647257),(1150,37783433336941040001228877),(1154,86871217586206),(1166,1148550411835580576),(1167,9408979020804452245685),(1168,9298185900393027739715),(1169,1026920232789541012),(1170,37783396506509884636545092),(1171,940942028867007175288410374204),(1172,14094852773213029253207),(1173,309521583664748079435978604576),(1174,8523422693281852891271),(1175,314474553264218049226603929629),(1176,9150490359409638965264),(1177,9150490364358582796328),(1178,139100369035433),(1179,107598235332395619655786537),(1180,1053962173398220997),(1182,15200585535083281694728),(1183,1117012568181407864),(1189,77380144848956865694474416),(1196,1613977),(1209,9408893443614701092999),(1211,9445872513899875238061),(1213,77380587633869427754893516),(1215,9445872508401713160340),(1217,140754468380829),(1219,109963310866579),(1220,14094073925),(1222,8892344063958369771656),(1224,16644251768),(1226,8486403092793753395252),(1228,983027758704023976658424315908),(1282,12618036868861838114889),(1283,12618036870511105556559),(1284,2892057),(1285,14093884498194169839678),(1286,6383316631413488566420),(1287,1720444882952806462),(1288,1148541614803255456),(1289,3023205),(1290,69822882466588919430529048),(1291,1148536116574019782),(1292,3383639),(1293,60450460408816211336028227),(1294,1071984270167023814),(1295,3416445),(1296,3121505),(1297,309521886338974382107604516944),(1298,309521886338974382107604516896),(1299,37783433323428041827393568),(1300,1071984270166614182),(1301,115457101809206640602046526),(1302,38884340957047103400135936313234882695),(1303,1153061708313116883),(1304,8855473082259450224692),(1305,837756402579759253),(1306,2576121061608684877563108461281288),(1307,8855121781692070961176),(1308,1153060608667254932),(1309,1153061709319864540),(1310,3383679),(1311,3137917),(1312,314474553190408551085338230815),(1313,2576175539736601708340870654853168),(1314,2535603292889062664220725840937040),(1315,71334740735372763992096820),(1316,141303955292256),(1317,77077544414117043620905126),(1318,108203214782563847118823494),(1319,1724945185656176744),(1320,140204712886460),(1321,120960373399705),(1322,1116981226327769118),(1323,141303955308668),(1324,2271904730338006202848682145497134),(1325,88520954478622),(1326,1148557008301686972),(1327,140204712886453),(1328,1589835545956769874),(1329,314473646569911886701293961248),(1330,314473646385412920766806753312),(1331,77380107968956423587758224),(1332,14020097521899197530204),(1333,141295700902008),(1334,3800484194429417627686),(1335,140754200109225),(1336,8596867351469420511256),(1337,304562569583731467240044281888),(1338,1044962122311188649),(1339,14093884494345342271571),(1340,1153054008510218409),(1341,123709152665801),(1342,1153061709319864508),(1343,6863004042621361627236),(1344,8412724170455587283040),(1345,16711983305),(1346,140754200436937),(1347,84122639171612),(1348,128655344148649),(1349,120960038019220),(1350,1153054008375845024),(1351,9445818456959310438560),(1352,309520072839514945129158246432),(1353,16711753897),(1354,9445872508951536042172),(1355,1143998427991883828),(1356,1080948033208582196),(1357,262470492037476332793191841836),(1358,12617949331),(1359,12654934852911363571720),(1360,118210990497938),(1361,1153060609606779061),(1362,1153061704151851161),(1363,14765711508),(1364,1035937876733272169),(1365,9445881516150320775340),(1366,77380587561800835915980974),(1367,139102315061396),(1368,12617949332),(1369,1053947328648847525),(1370,136349240836216),(1371,594282856124500891624589729940),(1372,120959433678995),(1373,112713432014995),(1374,8855464059666629992472),(1375,262470492037476336092465086468),(1376,128655545450653),(1377,3449209),(1378,3383655),(1379,14093884494344469831742),(1380,1153045213624926301),(1381,13208332683068834390054),(1382,140204511600855),(1383,77379886544987041975279776),(1384,1153054008510062752),(1385,77380587593332631719485609),(1386,115465033918165533688782910),(1387,2576175541550174941234547688718396),(1388,1085478022457639048),(1389,17046904958),(1390,1153060604640207001),(1391,4686036011203080978492),(1392,1121527164670107874),(1393,77380587593332631719485585),(1394,112713432014996),(1395,77380587633865579531305157),(1396,36574359997418665677611090),(1397,14094442980832451674206),(1398,1044961022799585444),(1399,14094467165),(1400,3449175),(1401,3137879),(1402,14130737436900431904838),(1403,3449161),(1404,257520848090832965900827885576),(1405,257520848017045989606123896840),(1406,257520848090832965900962103304),(1407,1148557009912447198),(1408,136351522816152),(1409,125906699329709),(1410,623994323983129723818510745796),(1411,1540287703248609299),(1412,1932097572764778528),(1413,115461875466333),(1414,309521886338924839761984585760),(1415,11990861078954968186946),(1416,63145550647122476797166260155119534116),(1417,12148048020),(1418,12618144956902162448454),(1419,9335097462319832735940),(1420,83572748959768),(1421,12987016787982039982112),(1422,309520072655047512638869700640),(1423,1049450876786745509),(1424,292183169190877664491053039648),(1425,12987016787981905764384),(1426,633898146676441616215547707565),(1427,1544788004811014176),(1428,140204578291884),(1429,1153050159279759517),(1430,12987016787982039646225),(1431,14020376746176210149477),(1432,5192920853161189796119410466226348),(1433,114852565098911131373248581),(1434,12617949348),(1435,188029843783767),(1436,8634116660276118233255),(1437,77682671415708311308050484),(1438,122060220809351),(1439,99136086609449551411879944),(1441,257520848017045989605989679112),(1442,14020088509751603462227),(1443,1040441476293132328),(1444,309519165702428384634585186336),(1445,1080989261941514281),(1446,128655545508014),(1447,129204696850457),(1448,99517749108884),(1449,257515709381291294091886362632),(1450,900799097895395409),(1451,9335097462319832473764),(1452,1044931881915711623),(1453,12986944728738600034329),(1454,140754603163886),(1455,1148548759614873695),(1456,855787295105867921),(1457,1126004373065261210),(1458,1153061709319880894),(1459,15200680120022714261529),(1460,1148550411835990193),(1461,140203504607356),(1462,7674638256168252850185),(1463,3579091736498750930976),(1464,14899929223),(1465,137454121795731),(1466,16779067539),(1467,1148548761762881695),(1468,39881383643390443131807643919503704200),(1469,1157564758922084464),(1470,37783433305411991298629661),(1471,114852565098911132782731356),(1472,114852565098911132782338093),(1473,1544788004811014224),(1474,905316444572688532),(1475,12618126954048994861126),(1476,1153060604975775897),(1477,314474553079800153585719427120),(1478,2576168112700828905866535981408297),(1479,136354877857879),(1480,103371939267685650061312087),(1481,3121509),(1482,9445818464106941358256),(1483,2040033),(1484,12618144960200697258015),(1485,108203214782563847118676038),(1486,886400735498763035597200875593),(1487,1153050159615303825),(1488,1153060604975915181),(1489,99136086640974748803276808),(1490,11946737823),(1491,990907380098572422),(1492,14093884496544566927454),(1493,139653412757623),(1494,1013428127752904902),(1495,314470926191642825358326612016),(1496,140203236147369),(1497,2576175540341064627155384631164976),(1498,1080989263015518249),(1499,16644759672),(1500,16643981398),(1501,886400735498763035597402202185),(1502,33249297426088229769625638),(1503,136349642825769),(1504,1080973869852729385),(1505,12752216230),(1506,1925273),(1507,127556838957192),(1508,1153054011462951072),(1509,1144046262788087982),(1510,8855464075059792781364),(1511,62644331797942882655582522572473442374),(1512,1022574139598789428403421913126),(1513,1153050159279767709),(1514,1153054011462779037),(1515,108203399286036679835312198),(1516,99517749035161),(1517,9445746396615486808224),(1518,9445872500153832251552),(1519,108505778332911723763974206),(1520,9445818461904964944031),(1521,9445818456958974943392),(1522,1126026915805282482),(1523,9445881521098861633714),(1524,103366241173657),(1525,1044928033423761544),(1526,1153050160085065873),(1527,8781442908838572581009),(1528,9335079421525996896297),(1529,138001327235220),(1530,1153054011463008416),(1531,127006345150639),(1532,75564874335441879278280861),(1533,1080989268317249641),(1534,4259791343972711725669464348237928),(1535,1153060608667295932),(1536,9445872513900143747260),(1537,115461875736729),(1538,8855401035659521876039),(1539,1044962122310688903),(1540,1153060604975775892),(1541,124807187701924),(1542,99136086640974748669059080),(1543,118210654806169),(1544,1080990362527146085),(1545,12986944727638283100185),(1546,130303671894157),(1547,99135754491495030840434705),(1548,140750106132543),(1549,14093884498192089202719),(1550,125355601207437),(1551,9372026932528314458153),(1552,41209272804524322362035595350922215484),(1553,886400735498763035596462563366),(1554,136353871233054),(1555,633902378359572642188762611846),(1556,16040476847),(1557,1153061709319389359),(1558,108203214782563847118823462),(1559,1144046262788169905),(1560,111225861386506744800010288),(1561,1148555358832672879),(1562,11946737727),(1563,1026940575633997924),(1564,1148557008368713906),(1565,7748506932752673130965299593322590),(1566,9445872497403912102053),(1567,125356406153333),(1568,633901773896658357116427010258),(1569,8412616116501197168692),(1570,129208187412649),(1571,1153050160085074065),(1572,140749300949152),(1573,887312492832915590),(1574,120960373129285),(1575,77380587561805233492656288),(1576,126035128867289459990429732),(1577,99136086640987943144554504),(1578,1080994217999302821),(1579,1153061709319749822),(1580,77380587534779238151790760),(1581,128655344148625),(1582,123314603042287727034376258),(1583,111225344864159682825683021),(1584,136904701681775),(1585,314474553264218049228617269280),(1586,120960708944029),(1587,12818825246),(1588,1153060607593251003),(1589,77380661434360918045065336),(1590,139102315454665),(1591,1144034165945630846),(1592,140204712902846),(1593,9445872508950931742893),(1594,115457101795695840444506143),(1595,132506252288157),(1596,3137817),(1597,107599010140684363347304516),(1598,76170738873498934113280067),(1599,14020097521898996146236),(1600,14314948152665208881180),(1601,292187098568775839154082340934),(1602,76171477301769266433228960),(1603,140204511707358),(1604,14020088509750529450013),(1605,14093884496544902029359),(1606,140204713017532),(1607,2804229396311583113222),(1608,1153061709319749791),(1609,13134604256868827963428),(1610,140203907596469),(1611,16913195132),(1612,108203214755541699464142895),(1613,9445881516150320775343),(1614,1044928033289609351),(1615,16980025492),(1616,140754468823265),(1617,77380661380308928101482672),(1618,107598678076773038438522948),(1619,16980025508),(1620,140754602655920),(1621,77380587498732848476881044),(1622,141295700902000),(1623,120960709066900),(1624,99135754491495030974652441),(1625,945892580172179116144766607392),(1626,12987016787982039638033),(1627,99135754568059523376398344),(1628,106692315753455393195130916),(1629,2535581006341135288118527773671456),(1630,139652406386814),(1631,8227819882754733834302),(1632,990910128676315293),(1633,107600485893723258083909700),(1634,9298167939327006572692),(1635,1616858794599284840),(1636,9371702663459204046949),(1637,8634058129426028765383),(1638,9408924967160476065949),(1639,15053047628335000698926),(1640,1085495069049110703),(1641,981902380337037398),(1642,140750106263727),(1643,140750106263711),(1644,1148548762098712766),(1645,1148550411835916460),(1646,16846127300),(1647,99135754586070623149162501),(1648,1482909),(1649,9335169515515287289976),(1650,299617157098853710880593018912),(1651,14094388902452215595102),(1652,140750106263615),(1653,140749300031549),(1654,9150670547930928717944),(1655,1130528863346401448),(1656,125358420066452),(1657,1540287703248683081),(1658,9445872508951535780027),(1659,17114833134),(1660,1026924081281597608),(1661,633901773896662859063968047278),(1662,314474553190431072933779046432),(1663,314474553190431071832119705631),(1664,107598567378292547061915721),(1665,119688342092277903713206338),(1666,8855446076609772716231),(1667,2040049),(1668,99515802632220),(1669,1080983771162443888),(1670,881448370804924729788667142221),(1671,14020088509751603462235),(1672,8560226109437932347527),(1673,115461875736723),(1674,77380661420845722727334094),(1675,1932097572764876832),(1676,936859236700815495),(1677,1144052860663341242),(1678,38825129559574344707721234465485113576522139844649),(1679,314473646385412920766806851616),(1680,14093884498194169970782),(1681,1153061709319905485),(1682,9445881521099398045855),(1683,140750240481341),(1684,123705326993544),(1685,9445786911418671669393),(1686,107599010100150317097787465),(1687,130307430351045),(1688,12027664488512367419431),(1689,14462814868921438027822),(1690,16711999657),(1691,104465551450281),(1692,140202431144134),(1693,8781695141208057831625),(1694,1896081971496255592),(1695,2454463750953809599533817541165073),(1696,2535593383625649680657895987085343),(1697,9408884439714383913161),(1698,3088737),(1699,1031427680908943508),(1700,125908175888532),(1701,309521886338974382107604000793),(1702,16712081609),(1703,12986944728737324933137),(1704,9445746389468392456351),(1705,2576175539736601708340871393149008),(1706,16980582625),(1707,1035950524204638342),(1708,13872496543863466156105),(1709,9445872513900143747292),(1710,130857387729065),(1711,103366241026201),(1712,2089209),(1713,1044962122512015495),(1714,2039913),(1715,1540287703718486089),(1716,1860043277261791305),(1717,1540298700445433943),(1718,35666890770370808653692960),(1719,2072825),(1720,9445881521099398504670),(1721,1860051523598999634),(1722,309521583664748079433361129501),(1723,299617157098853710880727236640),(1724,8855464068462723014696),(1725,4686035998005518393373),(1726,15033868441),(1727,140204713001120),(1728,140204713033918),(1729,13872496543863466238025),(1730,139104396066976),(1731,299617157098894243277373513760),(1732,16712081639),(1733,16980582641),(1734,111225344855152483302244369),(1735,1153061708514009248),(1736,13023964332520402362460),(1737,2454463750954141640928243824713757),(1738,1049447026616762533),(1739,87971199090823),(1740,1157529018351911047),(1741,37178822821652089652568096),(1742,2535593389368158013301776670228512),(1743,896311993962717318),(1744,37726427271556092952993696872520710163372324667436),(1745,299616552193190517850470219807),(1746,4612231010613457510473),(1747,8892375604550803300525),(1748,309521885637935054162340839456),(1749,1062977070912282788),(1750,140754200436965),(1751,1121526065091354820),(1752,14093884498192559169598),(1753,38388007003775639040278559),(1754,9445881514501254799550),(1755,12752167047),(1756,981888634763567250),(1757,70126147164355531113824421),(1758,1144031963700273247),(1759,1035932379846656168),(1760,17114800360),(1761,1153060608667254941),(1762,119857573224601),(1763,17114833053),(1764,314473646569853338256736239648),(1765,9408879933364501004454),(1766,1153060609606779037),(1767,9445881516149314142367),(1768,1139548160517439645),(1769,1540295950391296087),(1770,14094540948),(1771,1153045214564450461),(1772,14899929286),(1773,2353039321721917269672125079879748),(1774,140754200355017),(1775,110511187460241),(1776,9482765972356721746068),(1777,139102650998985),(1778,12987016787982039588881),(1779,139102315061401),(1780,8633922999994583081113),(1781,8892375592454497796232),(1782,1585388575674605662),(1783,12986944728738600050713),(1784,1139534415682830489),(1785,8302034753246612496544),(1786,9445818463007429755049),(1787,125908846977172),(1788,1031445274437263513),(1789,14765162643),(1790,125907571474579),(1791,1044962122512498852),(1792,1139548159779504309),(1793,1153061706366836926),(1794,999917328870727826),(1795,1153060608667254995),(1796,9297861653862831333392),(1797,140754468610253),(1798,38387453493361538668937248),(1799,120960708747417),(1800,77380661380308926490812592),(1801,9445818463007429746864),(1802,77380144848956864486310063),(1803,12986944727638752878617),(1804,1035949974515990728),(1805,1062977070777917636),(1806,1031423831812808851),(1807,8560320698773868544168),(1808,8560320690527531335848),(1809,8892375602350102446216),(1810,125906229469337),(1811,2576175539736601690325922993635408),(1812,1044962118485704840),(1813,125907571515539),(1814,9335137994716412084412),(1815,13503584177088541343783),(1816,17114833145),(1817,1085478022457639065),(1818,139104932995303),(1819,1085494515132014745),(1820,139103322128580),(1821,140204713017569),(1822,12618104424505515991071),(1823,16712081577),(1824,309521583664748079433361121309),(1825,16712081637),(1826,15237542081323005001798),(1827,16980025497),(1828,1843368),(1829,125906229469332),(1830,1031427681311695017),(1831,72241878047169870420320452),(1832,711654512695975969),(1833,103915929796773),(1834,5192923327529889708908191457640616),(1835,7261830582517546880698291272876038),(1836,127008962560169),(1837,12148048029),(1838,314474553264276597673174990880),(1839,1139543212715376797),(1840,981897982155882520),(1841,8634089656273023344775),(1842,1080990362527146057),(1843,9445881522748464644268),(1844,12986944728737324982289),(1845,1153060608667312285),(1846,131957436235919),(1847,140754334113952),(1848,12027736547755672788998),(1849,1855536379099578448),(1850,16980582632),(1851,11946811561),(1852,138003474841748),(1853,881451091183207301929778298916),(1854,279805884528888644087987830792),(1855,5192923331761425220963724221186220),(1856,8560320698774741164228),(1857,1153025970829254809),(1858,125908511432852),(1859,1148555360645005502),(1860,1080973868241920017),(1861,8560104498502420471974),(1862,1153061705090981983),(1863,16711983273),(1864,115457101809203891151839319),(1865,15771836502),(1866,1153045214430617760),(1867,14093884494345342246999),(1868,1153025970023899281),(1869,125906632220841),(1870,574474002033391393987513073798),(1871,13577880060690827116624),(1872,14094852773213029195807),(1873,12618104421206981230623),(1874,1031445275041407124),(1875,70126184003803232857170056),(1876,2576128491667288936085707345477676),(1877,117661570236615),(1878,124809335308436),(1879,1585320401457225760),(1880,266401423530833523479219857332663364526229284976967724),(1881,8892402627796626940069),(1882,14093884489946423287870),(1883,1008926177124515936),(1884,262470492037476332790507159556),(1885,1148557005348339736),(1886,589330189420618157237992784041),(1887,262472305979671133941301526556),(1888,933445177517486532621052477519),(1889,8560329705974398263431),(1890,119687567288493311217205314),(1891,14093884482799195054142),(1892,1022421581635739802),(1893,1540300897388216351),(1894,140754200338601),(1895,1148547112696996030),(1896,99135754595085519656919108),(1897,15772344501),(1898,1058473467928977508),(1899,139103322169540),(1900,8892402627248280846502),(1901,38388007003775639711367199),(1902,12752167078),(1903,129203891544089),(1904,963883583378350217),(1905,2251609936497372893390938420232236),(1906,137454121795765),(1907,140753259929717),(1908,1035932380047982760),(1909,140753260421244),(1910,42706500266451938154026307776223567920),(1911,1652879341253935148),(1912,8707894634869595381927),(1913,18777597050402363529304283675741339692),(1914,14020097521899197530172),(1915,1058463568699859039),(1916,38387564200849228427763744),(1917,487303957653347351237809703411875531767812),(1918,21104030009139818081447655068085469228),(1920,120958897004692)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743052,get4 s2743052 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743052 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x163c2fa81df1299 0x20dc0f089a50366 0x2616446888f089a 0x163a5a0c2ff11e5) (w 0x20dc0f081b303be 0x17d4446888f129a 0x169477683471176 0x1b7c2b086d30de2)) (q (w 0x1da44f686450c2a 0x386277fc75513ee 0x269422683d709de 0x278437885a507ce) (w 0x3472781c6150dee 0x22044418ac51072 0x23ca68ec56110f6 0x1c4425f84cb1c1e))) (q (q (w 0x3c0c2fa894d1a3a 0x1b4c2d28eff136e 0x185436f86f70de2 0x27dc3b489ed0c8a) (w 0xf5a707c9e10eaa 0x3bb427b88bb130a 0x158436986f10b4a 0x191430a86df0dee)) (q (w 0x1d544fb876913da 0x5ec5a08356930b 0x2e725a0c1f702d6 0x2bc40f08a050d6e) (w 0x1b7c27b88bb111e 0x13fc0ba8a649ddb 0x3c166b089f69dff 0x3a4a783c4cb11e5)))) (q (q (q (w 0x177c72489c7068e 0x1d7c4f98f050bba 0x27b42e889d50dde 0x26da1a3c6f10bae) (w 0x18044b38e939da6 0x27cc1a388d10582 0x271c78286ef0ebe 0x39244ea89a513da)) (q (w 0x17442ee85d7129a 0x27b21a3c6f10bbe 0x26144db46019a0e 0x17ac2fa89d51e06) (w 0x1d544fb86f113c2 0x1d7c4f9876b138e 0xf9c076852c930b 0x269477689b707d6))) (q (q (w 0x271c70789d50bd2 0x1d544fb86450ed6 0x27cc1a389e10c02 0x1bc42d286ef0ebe) (w 0x269477689b71c32 0xf9c70789d50bd2 0x1dac4e386f10b4a 0x27dc322875f13e6)) (q (w 0x180437789e10eaa 0x113477f43eb868e 0x33e448985e9134a 0x259c774833d0646) (w 0x25341f588d10582 0x271c4f986f7130a 0x1d543b5875f13ee 0xd1c4f086010dde))))) (q (q (q (q (w 0x8363788211041a 0x11341a3c4f70a71 0x15b43f783b687d7 0x125c06d84ec8c03) (w 0x2bd45d447ef8926 0x111c34349858dbe 0x1adc0f08b9c95eb 0x1b7c5d48985111e)) (q (w 0x39ea707c3870c8a 0x386636a8561035a 0x3c0e10682c513e1 0x23cc0c982ff06ad) (w 0x11dc5a08ce50996 0x7dc1f383e1138e 0x8344f8843b1dce 0x18343088b5c87c3))) (q (q (w 0x3baa5aec7571683 0x176c76f43e187c2 0x1a6410689f111a2 0x7dc30589ed0c1a) (w 0x3c262f98ede9e0b 0x7dc305860d0d32 0x259a785c20d13e2 0x169478583e11e06)) (q (w 0x8344f886d90d32 0x183434e8b5d13ee 0xf864f681f70c16 0x1fd41de83871d25) (w 0x27dc36c86e910e6 0x1a642d28ee716ba 0x13c10689f10876 0x11b44d28473115a)))) (q (q (q (w 0x7dc305860d0d3a 0x27841f08b4f13da 0x8344f888d11e0a 0x23cc63289b687c3) (w 0x150425f84cb09ee 0x11c4456817f19ca 0x8344f886cd0db2 0x311476f48ad8876)) (q (w 0x22b2632c20d13e2 0x1b3436c86e91a8a 0x2532456c20d13e2 0x22b42db85a91daa) (w 0x7dc34d820d13e2 0x27845a7860b0c1a 0x22b610689f118ca 0x2d3a6a2c4f71b49))) (q (q (w 0x35144db8b4f9da6 0x8344f88c6513c2 0x83416389f098cb 0x31944d2494d929a) (w 0x27cc5ae89f7115a 0x27b43b689c70ec6 0x27c46a28e92915b 0x3c1c56f4c65841a)) (q (w 0x8344f882df05fe 0x3c0c63289669b4b 0x1d8c4f985db13c2 0x1db44e38b5d13ee) (w 0x27c44f688ad1dbe 0x3c244d24b5d841a 0x27c41f088ad16ba 0xf864f688d1041a)))))) (q (q (q (q (q (w 0x5ec47983071ba1 0x1c4a456c60b0c22 0x23424d2c6fb05c6 0x16bc29a494d929a) (w 0x1d9465045358b4a 0x27c24f6c9f3138e 0x25341f0820d0a6a 0x2d7632687be8a6b)) (q (w 0x311430785e11d55 0x1bdc5d443e787ce 0x27dc3ac8b408c1f 0x28f41f389e10c1e) (w 0x253429a86e910d2 0xf844f686cd138e 0x8344f886dd093a 0x2ea443089e087cf))) (q (q (w 0x23443748869147a 0x1b6429a83e10d9a 0x27dc37b820d13e2 0x26dc4e383131d9e) (w 0x27da430c9ed07ce 0x271c3088781159a 0x26dc10689f113da 0xf9e430853507ce)) (q (w 0x14f2430c74f1681 0x1ba4439882d115a 0x29fc36c84bf0d9e 0x329c40789f70e5a) (w 0x14d4162896710c2 0x84c108861113e6 0x27c41f3894d0c16 0x2d6a109c8d1041a)))) (q (q (q (w 0x3384479860b8996 0x1b743748873105a 0x3a4c10689f10d9a 0x84c29a82c512ce) (w 0x234410689f107ce 0xa5408080b88427 0x2e477b89c68173 0x2dac407876513ee)) (q (w 0x84416289671dd6 0x84c468820d13e2 0xfc434040b993e6 0x21ac50f861b0e22) (w 0xd52108c8710612 0x184464343e78646 0x35c3ed460d8c1a 0xb7c08c89d51c96))) (q (q (w 0x3ec0c68a1f069a 0x1424374891310d6 0xf84366894d03ee 0x1b6416289670a6a) (w 0x234430689f70dee 0x84c277820d13e2 0x2d3c46846118172 0x244a3edc20d13e2)) (q (w 0x26dc28486110646 0x13bc30689f70fb6 0x335c48946118426 0x271c3b784ff1b4a) (w 0x14d430689f70c22 0x2e438682c512ce 0xf8433a821309de 0x8344f881f711a2))))) (q (q (q (q (w 0xf1c1e185868173 0x2e65e280b883ef 0x163a106c4730d39 0x19145d482138d62) (w 0xf1e0b885408787 0x163a1f0c5e10401 0x14e2122c245049a 0xe342534535889a)) (q (w 0x1074690460d8efa 0xea2308c5070942 0xf3c05684330116 0x218631187128fb7) (w 0x22b6180876518b1 0x1c4a468c32b18e1 0x1a044f548f38df6 0x60c0ca890a9227))) (q (q (w 0x259e1328352929b 0x2aaa4dbcc9f13b5 0x30b24e3cccd0606 0x11b41e549d583be) (w 0x1d941ab49e18bb2 0x3aec46c49ed8602 0x1a1a4f8c8bf11ae 0x7642cf49f3946e)) (q (w 0x1cac575835093ef 0x32ac3098cc294ff 0x1bfc63a4aab8e5e 0x2d0632e85a295d7) (w 0x22fa5a7c32306a1 0xb3c39b4b5b993e 0x196450e4b6b8dfe 0x1fa40d34bc58b9e)))) (q (q (q (w 0x2d920d3c383070e 0x99c3df4c45864a 0x17942c34c6584d6 0x297c4e64c758c56) (w 0x25ba643c9cf12be 0x32ae5018ca1993e 0x31c2637c70318dd 0x1d944e74cc3864a)) (q (w 0x196476c4ccd8e9e 0xc943a14da58aca 0x2734653895e9d27 0x39407788169d9f) (w 0x25bc3808e929da7 0x3b6635f857e9dab 0x3b564b7874f1da9 0x302276fc5cf0afd))) (q (q (w 0x333446c89cf0336 0x3b9e31c81bc9813 0x3b7a604cc0912dd 0x2e418f4edf8aca) (w 0x85605c8214863f 0x2b3a516c0b91459 0x2e41934acf8172 0x2cae05c8b2a864f)) (q (w 0x2cc2349c0b90d25 0x2e417d4b318172 0x2c1605c8b0485f7 0x2b025a6c0b91699) (w 0x2e45e94ac18172 0x2f8605c8be097a7 0x2aca5e4c0b91791 0x2e45fa4ab38172))))))) (q (q (q (q (q (q (w 0x2fb605c8bec97eb 0xbe228dc0b90a35 0x2e419742f98172 0xcb605c832c865f) (w 0x311a627c0b9189d 0x2e45564c478172 0x316e05c8c5a955b 0x42007c0b9001d)) (q (w 0x2e44b940118172 0x33ee05c8cfa92e7 0xbda66dc0b919b5 0x2e434642f78172) (w 0x2e7e05c8b9e8d1b 0x2472142c0b90509 0x2e448f491d8172 0x2da605c8b68923f))) (q (q (w 0x35fa6c2c0b91b09 0x2e45ea4d7f8172 0x332e05c8cca97ab 0x86a085c0b90215) (w 0x2e43e4421b8172 0x1fc605c87f08f93 0x21ba695c0b91a55 0x2e4733486f8172)) (q (w 0x2a2605c8a889ccf 0x37a2731c0b91cc5 0x2e449c4de98172 0x3af605c8ebc9273) (w 0x25ba05cc0b91671 0x22e2468c90111a2 0x2ce652d88c9031a 0x23aa775c2ff1561)))) (q (q (q (w 0x23aa77bc1910336 0x1db45e44eeb9dd6 0x3c1632c859a9e07 0x25b2640c7791901) (w 0xa545d84f079daa 0x6240c188989e13 0x3c362f083ca9e17 0x2722787c28b07cd)) (q (w 0xc7a788c7590eae 0x3c4e1aa835705fa 0x9f45a6831f06a1 0x388a789cf1304ea) (w 0x236a711c0690be6 0x3c564a688eb031a 0x2d3278bc2ff11f5 0x3c4324f198392))) (q (q (w 0x9f418f4f1b8022 0x160278ec35106ae 0x3c7e2f381b70c5e 0x179c0db862f0b0d) (w 0xc9c544834c9e43 0x3c9617a8a889e47 0x24040c28aa51e3a 0x247c53c4aa58e9e)) (q (w 0xc7c5448354923f 0x3c7418282f51e4f 0x1d3c48f4f298e9e 0xfe4340491f8602) (w 0x37a40db82029e57 0x3a6c3828e7e9bd3 0x9d45d08a89155a 0x27b618089ed151a))))) (q (q (q (q (w 0xd5c1a8831b1511 0x146c5448c489cff 0x326a624ce7f05ea 0x15842b74c9b866e) (w 0xafc0b287949e5b 0x1e5610a829b05ba 0x26326ffc5d51bfd 0x190c3a2498d80d2)) (q (w 0x3cc62f9894a9e5f 0xa3614685f30401 0x37fa799c6150ae9 0x1d647894dff8372) (w 0x3cd618f8d369e27 0x3c7417983031e4d 0x39644ca42f38eb2 0xa0410a4f1d8702))) (q (q (w 0x6e459a427784ee 0x3cde2b08e569e4f 0x3ce60ca83071cfd 0x1e521f3cf2507cd) (w 0xc941a7827504fa 0x2d9421a85288f2b 0x3c0094f3b98ae 0x392c4e04f3d8022)) (q (w 0x17841d44f3f92be 0x152c1e683d50072 0x10141e7454b8a2e 0x1ffe37c87fe9e83) (w 0x25827a1c29d10c9 0x17cc34f4f458bda 0x146c1a74f4788da 0x3d2e18d82149e93)))) (q (q (q (w 0x15ba7a6cb5b11ad 0x74415f4f4f8c26 0x3c8e0908f229ea3 0x54a7a9c6c7057d) (w 0x2cc4324f559e46 0x1034144807a9eaf 0xc9c7aa814f069a 0x1d944f6407b9e46)) (q (w 0x17cc7278f46881b 0xf9c73f49ed8516 0xc045f98aa29e47 0xf40b5810c97e7) (w 0x3d6616e82149eab 0x3c8a79cc7651e71 0x80a791c765031a 0x6e474d85ed1512))) (q (q (w 0xd5c13e83269eb7 0x73c56c4e839d06 0x3d2e1908f4a9ebb 0x3d7e0e5805d03f5) (w 0x7ec10085e70381 0x3d407d88509ec3 0x3d9632687349ec7 0x3d9e72c8bcb1ab9)) (q (w 0x3da628885191e35 0x1a0a5eac76d17a9 0x18ac76c4f6b8c9a 0x233276ccd5b0bce) (w 0x3db60e181d11016 0x15027b7c1c103f9 0x11643394f718876 0x3dd61f883b69ee7)))))) (q (q (q (q (q (w 0x39fc5e982751581 0x3ec07a8ab49cff 0x3de65e5859c9eef 0x32027bdc85d0d09) (w 0x3df61268c818446 0x2ca27bfce771699 0x306a7c0c6cb0392 0x3dfa7c1c2bf0626)) (q (w 0x224c1e14f7f852a 0x3e164088813108e 0x1bb27c3c61512c1 0x31844b14f898bbe) (w 0x2d5a630cba90e66 0x19c1464f8b836e 0x3e3632e859c851b 0x24fa7c7c4730ab9))) (q (q (w 0x198c34e45198a32 0x3e4e05688b09f23 0x24f27cac9311351 0x2f5a49ec4250706) (w 0x179c2c04bd78c8a 0x18e410a4f978c56 0x2d5e5ab82149f33 0x2d5a206c19b0819)) (q (w 0x94417c8e4d1816 0xd32128c1ff0406 0x61c2aa4b578326 0xf6c1ef84050aba) (w 0x9420c3c97b0e4e 0x185430042518372 0x322c7b54c0b889a 0x11041c58b6e9c9b)))) (q (q (q (w 0x1d544f44f6b89ea 0x3e760ba8d6c9f37 0x219234ac61b0d29 0xcac2254f9f81c6) (w 0x3e7627c8f9c9f43 0x39fa7d1c30711c1 0x1741b44e7f832a 0x38742f382511f2e)) (q (w 0x145c49f42518372 0x19845984e1d8a1e 0x3c6a598cac10606 0xea2271c4d509c6) (w 0x3e5e1e883d5084e 0x320a7d2c3870a55 0x3e9e37085070716 0x3ae27d4c6650745))) (q (q (w 0x38c40c4fab8712 0x1aa443e40e381d2 0x3ebe0d481b29f5b 0x205a7d8c03906c9) (w 0xafa7d9c0f501f6 0x38a27dac1d11452 0xa7455a4fb78baa 0x11345c18a049f73)) (q (w 0x2814358884a9707 0x13dc425ce0f070e 0x114c2a14fbb8c8a 0xd045e14fbd82fe) (w 0x2b3c7114fbf9512 0x3b824c6c46d131a 0x11a42ae4acf8862 0xe4407788049c47))))) (q (q (q (q (w 0x39407788069dc3 0xbce0ca82f29f83 0xaa27e1c45d0ce5 0xe2c75c4fc58352) (w 0x13dc4e54fc7871a 0x3f263868a6b0eca 0x245c7e5c2890ee5 0x5ac0bf81751162)) (q (w 0x199c19b8b649f9b 0x6141f38e82866f 0xc1c13a8aac87cf 0x4ec09b4add95ba) (w 0x13dc6488a00826f 0x330c5004e8389de 0x3f4627785091f9f 0x3a0e27c8e83122d))) (q (q (w 0x18cc7e9cf4b069d 0x1c043ca4fd58516 0x215c34047959892 0x19144254fd7884a) (w 0xbec395484b8dc2 0x1a0442e85409fb3 0x3f6e1298aac90bb 0x305a7eec6e11ae5)) (q (w 0x46c3fe4c17889e 0x3f7e1f6831e8ffb 0xc1c5284fe18e86 0x3f965ee863c9fc7) (w 0x315a7f3c051167d 0x315e3808741086a 0x316a7f4c2c1013d 0x624623835505ea)))) (q (q (q (w 0x1ddc6df4feb8646 0x1b8c5ce4777857e 0x36fe32d85a0973b 0x1aba7f6c633063d) (w 0xc9a357c293186a 0x3fbe394834f0c66 0x3fc63148fed14f9 0x2d3a7f9c65b0d3d)) (q (w 0x3b9c2c14b4f830a 0x16f44fc4ee78afe 0x9d41a74ff593b2 0x24e422c86a09fef) (w 0x15fc381828506f2 0x25142e189c09ff3 0x3ff6161809e9ff7 0x8025dacbb51af1))) (q (q (w 0x1afc7fc4d799512 0x3fe63158c0119ea 0x3602664ccc913b9 0x199c2ce4fff8cce) (w 0x400e2e188caa003 0x40164b085c31275 0x401e4b485c91275 0x3e2c54480b903f9)) (q (w 0x40262b28e9b0372 0xf0e5628a3d0785 0x167a805c25501b1 0xc8c48b4f799ef2) (w 0x403e7a582bea01b 0xa540e89011926a 0xc1418f8ffea027 0x17947fc4fff8a36)))))))) (q (q (q (q (q (q (q (w 0xc946158ee89ff3 0x24d47a54c2b852a 0x405e017806ca02b 0x4066008800f100d) (w 0x406e4e08f231219 0x24027b7c1c91edd 0x16bc4e8501d9e46 0x33d4142501f93ae)) (q (w 0x36fe1ca8dbea043 0x9dc16a82d3057d 0x85405c900084ef 0x2c5e1bc8b16a003) (w 0x8527f9c4591fe5 0x334439790238c66 0x409639586bf0e0a 0x175e2eb85d91351))) (q (q (w 0x399a69dc65b1a75 0x16b47964e678cc2 0x1c0c26d872c9e5b 0x36ae2e78daa89b7) (w 0x342a813c66f16c9 0x342e648851f0a4a 0x1c9a7ccc7051f31 0x3da2275c63709d6)) (q (w 0x3544271855917ba 0x190c09f896089c7 0x3546202897a97bb 0xbec3958f990e5d) (w 0x3e6662b90269ed3 0x16126a8cd510e4d 0x199c06c5027845a 0x3bce3238ef2a053)))) (q (q (q (w 0x323a6dfc5d91b7d 0x16b449b4c8f87ee 0x3a5e3708e96926f 0x1ab2680c5bd1a01) (w 0x1b6469046ad8eb2 0x29a63668a68a057 0x1fc269dc5d91a75 0x120c75143398672)) (q (w 0x2eee3718bba8fe3 0x360a618c5af1861 0x1b7c5154d838d9a 0x3a8e36e84a09457) (w 0x2e023f5c35d0fd5 0x169c70c4b818daa 0x40b63678b7e9c33 0x2f52799c6d31e65))) (q (q (w 0x1d5c6c74bd5832a 0x2dfe3698b7e9b1f 0x2f42817c4ff1969 0xd7415d4bd18dc6) (w 0x69e1b081a68577 0x3f1a34ac6030d29 0x1d8c7ea4fc786ba 0x40262ea90089fab)) (q (w 0xf0a7c2c6df1f09 0x181477943c38dbe 0x320e3718c829de7 0x271a574c6dd15d1) (w 0x16c470749c78656 0x40c636886e89c1f 0x212a7ddc6e31f75 0x10fc49e484b8b62))))) (q (q (q (q (w 0x1e563a78794927b 0x347265dc5bd1975 0x1b8c3064d1d8b66 0x1ee0c1807a8c1b) (w 0x212598c7571661 0x1b846d0408582de 0x37c2748f0082df 0x16ac5dd430d861a)) (q (w 0x69e30381a69777 0x40c2303c757138d 0xc1c59849c78db2 0x172c2dc89e29663) (w 0x1cbc38290229b43 0xbee17d8f018e56 0x408e22c86630d3d 0x40c64b18e3512d1))) (q (q (w 0x40ce38184d5030d 0x816394820506ad 0x3aaa288c5110a31 0x14666ae8e590862) (w 0x161232bceef0cad 0x18e439486bf12b2 0xd4418d8f4b1566 0x1abc7e24ab386ae)) (q (w 0x17443328ae08d5f 0x22844a04eef8aca 0x23fc2e1890c9f8b 0x22f42db88cca06b) (w 0x400e80188bca06f 0x22847e285c1128d 0x25542db89e89143 0x36ae7298daa9f8b)))) (q (q (q (w 0x258a729c39d06c9 0x270a81cc9610b52 0x13dc6b94a819502 0x40f607d8818a077) (w 0x40fe46585a91199 0x31a617c8c690429 0x41062e085a91341 0x41044cf85b513a1)) (q (w 0x3c0088368a083 0x3046608901ea087 0x400280fc6bf0e55 0xc7c15f86c70536) (w 0x97c7b3500183a2 0x25a42d78962a08b 0x3e7e0748f9ea08f 0x31a40e4838f057d))) (q (q (w 0x6e42c387210e4a 0xe3e793830b052a 0x2682390c05d06c5 0x1baa824c9a70b5e) (w 0x1c0c4bd46eb8eba 0x3dee7bd8540a097 0x413606a848b155d 0x2342827c32518ad)) (q (w 0x234627784f709f2 0x13bc27b8cc311b1 0xc1c0be88b6a0a3 0xc8c7f58351112e) (w 0xc1c623505382d6 0x5c40bb88b7112e 0x414e0b590531172 0x71c044878f0f65)))))) (q (q (q (q (q (w 0x7ac0138247083e 0x13451b80a11fce 0x172c45c8feb112e 0x9e82988d3089a) (w 0x2942026c4e91b85 0x197434f40899ffe 0x1764812851b068a 0x1d9426f846d151e)) (q (w 0xd4c13c8aac8143 0x7ae6b78b00838f 0x91e38089771475 0x104c65986b31629) (w 0x25de20e8ee2883f 0x398251bc1d70429 0x370e82784d709ca 0x3b8e3b0874b139d))) (q (q (w 0x3f9e2b285d315d9 0x3f6e1a88fdb06ad 0x41560fe82310381 0x852671c4d719c5) (w 0x190c494425384a6 0x20942d08a19147a 0x13dc5b785410702 0x1c0c636893ea0af)) (q (w 0x74474e50598d82 0xa747298a749d3b 0x1d7c7c4505b8d8e 0xa2c7ea86a0a0bb) (w 0x22c44988beaa0bf 0x27e422684531352 0x280482b843b20be 0x7440ee849d0f2a)))) (q (q (q (w 0x159474e4beba0ba 0x3dbc033805920c3 0x146c1a2819f1af2 0x2fac183830505ea) (w 0x3ddc4e581d11892 0x3e525f5c49d20ba 0x415c100844d08a6 0x1d8c5358fbf13f2)) (q (w 0x7440ee870d17d6 0x125f5d05d1396 0x15cc30b86ab0fe2 0xa240fd81a90aea) (w 0x13c02483af1162 0x20dc50c810d007a 0x209c41283830f42 0x1b5c2a08b6f1062))) (q (q (w 0x27e44d489d9089a 0x16942ed85e10baa 0x245c27c817517d6 0x27bc0e889cb1eee) (w 0x3e5682e896b131e 0x14641828f6f0a35 0x137c05090250516 0x30a45e550638eca)) (q (w 0x407c361859d14ea 0x3ee2832c1d10e56 0xcec6bc82bf005e 0x744831906505ea) (w 0x1d9462484df0112 0xdbc0024fb9a0ba 0x1fc42528c0d1a02 0x1e7441b8a190fe6))))) (q (q (q (q (w 0x43449e87990f2e 0x27e44d489d9009e 0x16942ed85e10baa 0x5b450082411f72) (w 0x245c04488b11fa2 0x3c8c26f87c911ee 0x27bc4c78f951e72 0x1e760f5849d20ba)) (q (w 0x1ccc3218b370b41 0x286427b903b0d66 0xd9453a4b37947a 0x41146ae4c0d86d2) (w 0x120c37e84b29e73 0xb9c3e044b38a02 0x34043fd42e185c2 0xb9e25289990906))) (q (q (w 0x3e5650c84f7084a 0x1f327dcc40106fd 0x3ca4480896f0646 0x40ee6c3816b02ea) (w 0x312444f816b02b9 0x40ea0aec7650f92 0x256c0ae895f11a2 0x286451e82c512d2)) (q (w 0x1ba443a88690f42 0x176c2f085d5187e 0x5760e886dd0b4a 0x35e415f802f1e85) (w 0x22483282f50676 0x312416284df20c6 0x40ee0e8849d0eca 0x2b62822cfff0f29)))) (q (q (q (w 0x2f346218d851eaa 0xafc01c8f429eab 0x159472c8f8b1e96 0x7447aa4f4383a2) (w 0x3d5461f86e89eab 0x2cdc3cb88691e86 0x4114162895f12de 0x12740e8815d2076)) (q (w 0x5763ce86dd03d6 0xafa3cec0170ae5 0x4194624905b0676 0x286050876509be) (w 0x190c1898f530b45 0x128c4948a0f0702 0x3d5650c8a3d094a 0x16942e3906311a5))) (q (q (w 0x14247aa88690dd2 0x1b740e88f231172 0x411446c88bf0da2 0x1464465503b893a) (w 0x3d5443489c70b82 0xeac81d88c920a2 0x236436e81d1117e 0x28281dc49d208a)) (q (w 0x20ca050c5e103a2 0x3d9c1ce8c29053a 0x416e55e8e591aba 0x10ec15f8ad31e95) (w 0x414c50a9057053a 0x271c82d87630516 0x2844648b3710d2 0x22fc81d88c50bc2))))))) (q (q (q (q (q (q (w 0x411446c86dd03a2 0x7ac0ae903b893a 0x411469a88d4a08b 0x3820aec1eb02ba) (w 0x126c360848b1b9a 0xdec3b284df0f5a 0x411606a886483d7 0x21a08fc0d5023d)) (q (w 0x13a47ec40878f1e 0x1bd46738b908f1f 0x286451e86e10d7e 0x190c53b8ea29723) (w 0x1b8472c8d5d0702 0xdf61be893894ef 0x24e637081d1166d 0x3ab453a4ce78bb6))) (q (q (w 0xefc1de836b0702 0xef41b68faa9d47 0x6547ed4ead877e 0x1cac3608aae9f57) (w 0xb1447b830709d2 0x3f660ae80c90182 0x26a23efc7df06e9 0x3d542f088251636)) (q (w 0x1b840e88fcd17d6 0x27e41838fe91396 0x1d8c16288f71f92 0x5740648fd90eca) (w 0x142480e895e9637 0x175461f48d191a2 0x171c22886e91d46 0x2843e4895b113e)))) (q (q (q (w 0x19c1f040a189be 0x113444f895b0512 0x2844af8541165a 0x3d543f6882510d2) (w 0x1b8439880c10212 0x2c0408388d103a2 0x2c6c4b4896b02ba 0x1a844128f708143)) (q (w 0x5ac4af905519ce 0x234462490631e86 0x12740e885db0516 0x2c6c0508b010ec6) (w 0xc1c3b28faa8143 0x42682e80a0820f 0xf863ae83fd12fd 0x267a084c1091fd1))) (q (q (w 0xff65a589a70b7e 0x11461ae835f1629 0x12541ce848b06c9 0xd9a3aec5dd07a6) (w 0x1254362848b180e 0x2b523aec5dd0eba 0x38d41f048d18dc2 0x25842de8c5287c3)) (q (w 0x2c630801d002a 0x12941c486b3090a 0x28644ab86e116de 0x20a457b8825147a) (w 0x2e27b844d0a82 0xddc570842b1e35 0x17743ae86c50912 0x13a44ad8aaf0936))))) (q (q (q (q (w 0x1d7c1838fda802b 0x13a400a800b02d6 0x3041f0895f11c2 0x3e545ee89288017) (w 0x13dc4ab89650dc2 0x209441b8a3d1432 0x13dc2268541104e 0x257c005817b018e)) (q (w 0x256a005c0c107c2 0x1624818800b10c6 0x2e084815d0142 0x1d3426f8df712fd) (w 0x1c0419b878e802b 0x2c1628a008143 0x32416288f68213 0x4260ae81091b8e))) (q (q (w 0x3fa23a6c4bf1c2d 0x2bfa084c10920ba 0x14a23aec6650a4a 0x2223c7c3db07be) (w 0x315c28f8f1b09ca 0x2c4b783351922 0x2c4b7874f0212 0x139478d4aaf8212)) (q (w 0x21bc28f852515ab 0x1d2c3148d711a4a 0x137c0444ae18e02 0x2bfe084800b12de) (w 0x424005808912dd 0x16946a18bcc962b 0x2b0c6c386e912b6 0x3e7478d88290d4e)))) (q (q (q (w 0x12fc26b84e51c2e 0x2c4b78969162a 0x13e40ba896b0dba 0x2abc4808aff12be) (w 0x17043f54b1b8212 0x12a437489610052 0x28645618bc502c6 0x31c208842f0f56)) (q (w 0x209441486a7090a 0x3e7447085291062 0x12fc27484d71c2e 0x18a46b88313162a) (w 0x5d427c8b1b0e96 0x2abc4808aff12be 0x162424e896b0dba 0x4244b7870102ba))) (q (q (w 0x16f434046298016 0x20ac31b830912c2 0x147c32185411e36 0x184c1978b6509de) (w 0x1c34523824710de 0xcbe226896f0e02 0xcbc3f5c4d715a9 0x2844b488e102f6)) (q (w 0x1b943ae8ae1066e 0x25bc3a48ddd12b6 0xebc30b87f88143 0x46c2de8ead0ff6) (w 0x1dd40b08961026a 0x30c06383131dde 0x13944708f3b1e36 0x22425f84e909ae)))))) (q (q (q (q (q (w 0x209c41487ab15ee 0x15041c483831062 0x259424e844d16de 0x1d246ee895b12ae) (w 0x240427c817512de 0xf844af800b0142 0x4240ae80c10c52 0x162408486292062)) (q (w 0x28624184a48017 0x187c5ae41358a02 0x319422386870d0a 0x1d944bf432f8ff6) (w 0xe262f08938866f 0x2c46a903b1601 0x184c0c989f2875f 0x13a4183804d14fe))) (q (q (w 0x130c3fe461f91a6 0xcbc314c4830dfa 0x2bac45b80cd1332 0x2bdc18480270c3e) (w 0x1e4450c8a3d084a 0x2094414882b0f72 0x1d7c82985411062 0xa9c69a88bd0b96)) (q (w 0x233c45f81a50b12 0xeac46c84f70dc2 0xebc1f088c9089a 0x2c469815d0182) (w 0x9c43188c4804f 0xebc71a800b075e 0x1d3c6e18088804f 0x37c20aec00b004e)))) (q (q (q (w 0x34c42843af89de 0x43c3b28c4887c3 0xafc79c83368c3f 0x74430f81e50d92) (w 0x214219bc15d1c92 0xcdc30fc0e501de 0x22c053433782ba 0x1bf63b28fda8117)) (q (w 0x21e4234800f1819 0x137c4c6855d1d2a 0x1d7607285db0ec2 0x1d7481282770221) (w 0x1d8426f85db03a2 0xd9c1b18e3884ef 0x21e4234800f0022 0x137c547855d1d2a))) (q (q (w 0x5743aec19b0ec2 0x1f0c6674761866e 0xa2c0888d848f23 0x1d844e58ffd0bb6) (w 0x3922088c33702ba 0xcdc088895f04ee 0x1a32088cd6f02ba 0x408c6714277864a)) (q (w 0x18ac72a8ff88d1b 0xbd4142851b0d1a 0x3e42346c5e51ff2 0x1d8628d8725068a) (w 0xd3c35086331e95 0xa6c6e282dc8f73 0x3614142833f0e0a 0x179470d8d488ff3))))) (q (q (q (q (w 0x25ea3fec62b06f6 0xc943c78f3b09ae 0x31aa437c7011986 0x124a45ecfff209e) (w 0x330a4f9c4d70912 0x3fc2523cc4902ce 0x3fb41a74aaf9ffe 0x2b861458ad5991a)) (q (w 0x2bfe1828e670a35 0x2c567fe8ae195c2 0x122425e8a330929 0x34c3904a338e06) (w 0x1c8624984951ec2 0x3d844d4803d1469 0x23540cf80c9051a 0x264447b8917053e))) (q (q (w 0x27942998c490392 0xbd414283050a36 0x245c18388f702e2 0x2c6e14f8b00946b) (w 0x2eea51aca351322 0x26a44ec888f03c2 0x190c2f985e70e7a 0x128a5a5c69d15a6)) (q (w 0x35a44124b5d9432 0x10ec22c853b1352 0x1bd41898f4b1696 0x5ac1a784bf19c6) (w 0x3f54624872f0e52 0x10e25a5c4f70516 0x198c04a839719da 0x124c49f83631a5e)))) (q (q (q (w 0x1cac54a86c10e06 0x68c72f904d05f6 0x135c556409589d2 0x24da0d1c27b0ff2) (w 0x20dc042808106e2 0x1cf444a888d0f56 0x33b44ec869d0c86 0x27bc4c7829f0d1a)) (q (w 0x2a7c251437192a2 0xe1c2dc8051089e 0x254427b83711352 0x1cbc39484d70dea) (w 0xc4c7a582170c66 0x65c45881a3069e 0x25447b8b1b1b0a 0x11fc48b8a351696))) (q (q (w 0x28041208533093a 0x6146c241a393ca 0x109c519893e86e3 0x1a7c75e8b950e4a) (w 0x168a346c5db0d32 0x65c36380970866 0x75c6c282bf04c6 0x11fc3468b1b1e96)) (q (w 0xc1c1828533093a 0x146c32e82f5050a 0x10ce3158daa812f 0x80204bcf77012d) (w 0x312482f819f0146 0x176c145853303a2 0x28c71b83568147 0x127423f80950516))))))))) (q (q (q (q (q (q (q (q (w 0x202051c0970a66 0x1eac57b8c1706de 0x14ec4ec88311052 0x26a421d85a50b9e) (w 0x196c69d869d0d32 0x1ca425f8ce30d7e 0x3d2c10b86330e5e 0x13dc0b8834f0626)) (q (w 0xb72040c98f13de 0x1c1414d84d70256 0xa1419f80e5155a 0x65c458808104f6) (w 0x28c4a88b1b1b0a 0x11fc48b809511ee 0x25c5008533093a 0x25636482be8103))) (q (q (w 0x25e2f9845920bd 0x2e434c862b20a9 0x113c4d040a38bb6 0x1adc444412b9156) (w 0xc9479d465d8902 0x127457f8a5109ae 0x2d04634468d8a66 0x1c961808c73203e)) (q (w 0x3c6c10a851f1935 0x373c180830505ea 0x247c615451f8656 0x147c52884d71e36) (w 0xcac6918aaf1b9e 0x297c2728d0a8a3f 0xac228fc51f12d2 0xc9c36187f9836a)))) (q (q (q (w 0xc041458a791fde 0x2e8481081be9113 0x22c402789a8923f 0x2a402d85fc926f) (w 0x338c230808f0f72 0x3d2c63981bb045e 0x67c55a828f069e 0x327c6538bc901ae)) (q (w 0x23e18089830b12 0x18cc230865b0d39 0xd3c3928f4b19c6 0x2ad414781d90072) (w 0x327c5e480d7033e 0x14cc723808f13ca 0x28b2047c3011306 0x6145c4472580b2))) (q (q (w 0x329c48f8cd68f73 0x126248fc3011112 0x44007836701c2 0x29b2516c63706fa) (w 0x373251ac2bf0386 0x1c0c1be4a9f89d2 0x1ca2557cd5b1db2 0x2bfe15c86c318aa)) (q (w 0x2d064af8ffd1395 0x3e425a5c1bd0b09 0x2e2617a851b050a 0x23225d0c1bf194d) (w 0x1b0c5f48bdd858e 0x2aaa5f5c3011802 0x2a8c3608301189a 0x1976353865c9557))))) (q (q (q (q (w 0x15842b68d731069 0x198c05189c31502 0x184c318836b1d6e 0x28e424d8a330902) (w 0x270436786dd092a 0x83c1048add0516 0x273c284849d08fe 0x28e1f3890b04ee)) (q (w 0x3d7a519c51b1e01 0xa2c05183e10382 0x2322051ca330412 0x257c0518a39858a) (w 0x1c9442840a39396 0x18c406b8eb708c2 0x1cbc5f98703033e 0x35f44448aa3151a))) (q (q (w 0x82405189830602 0x1d82051c28b1466 0x3d2c53c8263085a 0x8241458c490392) (w 0x139426b8eb70cc6 0x2a047f9899c8c63 0x1c964e085a50b82 0x1fb41c38989076d)) (q (w 0x2f7c5dd47619ad2 0x1d8421d869d0c86 0x267408785090dba 0x270c36086f5012e) (w 0x242c7ea8e370e52 0x273c53c831307ce 0x146c145835715aa 0x3adc39289c10c62)))) (q (q (q (w 0x18c614584e509ae 0x1c9626b84e51d6d 0x385428d4761955e 0xca46da49898516) (w 0x23345dd88c49503 0x17cc80b8f60951b 0xa2c3e48f6f0392 0x2f7e5198ad58412)) (q (w 0x1c345f9cffd190d 0xf9c51c4c179396 0xf7c18f8c171e76 0x1c344bd8c87048e) (w 0x272c4e78701093a 0x1c343928bf2982f 0x12525f9c9cf209e 0x27cc2be8f5f07c2))) (q (q (w 0x9d424482c51192 0x294431b851b1d6e 0x1c343928c871476 0x14da1f0cbf3139e) (w 0x413c4e74bf39d1a 0x31360cd8a109857 0xdf400883671c71 0x137c6f8850f12e6)) (q (w 0x124a4b9ce3b0c6e 0x382c0078c5586c6 0x157481986c101a6 0x137c0cd818712fe) (w 0x3196637897a830f 0x2a02635c19b1d29 0x25cc6a8466b8cd6 0x25ce38084df189a)))))) (q (q (q (q (q (w 0x17dc2a5802f0205 0x152e7918f6f16ea 0x2c1c1c284831d71 0x152c66145f799e6) (w 0x102452f82471892 0x146c71d870112f6 0x159c52e82f51512 0x22624e84df0112)) (q (w 0x4122123c2c51da9 0x143c661454b9cca 0x297c4b98089145a 0x159e26f8e3b1b8e) (w 0x405406b807f07b9 0x31944b78cab052a 0x1b0c158407f8e1a 0x2a061808aa30372))) (q (q (w 0x137c52e866b0a35 0x297622b85548cd7 0x61a626c0b301c1 0x2ffa0c3c4df18d6) (w 0x1b0c18087f90c7a 0x1552632c4df12f6 0x72428d4c6f88c6 0x32461448354990f)) (q (w 0x38e264dc75d1199 0x19cc34e4ccf8d82 0x1c0c57389f299cf 0x1cac2bb8cce95cf) (w 0x38e22bbc4df17fe 0x137c1be8a2d1c0e 0x342e0078366999f 0x38e482686c109d6)))) (q (q (q (w 0x1baa275c37d199e 0x16cc4d045778aee 0x2522375cda1134e 0x1bac4a789410b62) (w 0x333e41b8fae9293 0x1a324c6c19b1319 0x65c6c2451f8a3e 0x34960cb88b48d1b)) (q (w 0x31cc48d874d13e1 0x20b45d0891f1c8e 0x33244b786e910e6 0x313a3a6c6dd0e1a) (w 0x3745558c739bda 0x23bc0bd88cc9557 0x385c0b888b69993 0x5ac6274d2f8a7a))) (q (q (w 0x391c5ee4d3b8a7a 0x1114264854297bb 0x35ce75782ba9a87 0x19d47fe851f0e99) (w 0x19d428f474d8d9e 0x36860b58d848a3f 0x7a26d5c17b11b5 0x110c5804aab9556)) (q (w 0x368429e84bf1556 0x20b43a684f71ffa 0x1ba44358873106e 0x1b94367809f0b86) (w 0x2fc44b044438dba 0x110e22189471ffa 0x3ff44648e4712bd 0x110c3a6c945058e))))) (q (q (q (q (w 0x3cb40ef880a8887 0x1b7420f41df8d9e 0x33540dd8214883f 0xc0467a9021194e) (w 0xc045c48f1a9017 0x2d2c4ac8b00928f 0x2a5435f83050602 0x2bea555c62b1ab6)) (q (w 0x16dc4ad899500a2 0x258c22c816b113e 0x10cc78d8d850d1a 0x251c180843b1602) (w 0x27c7fe862b0dca 0x202e405896e8867 0xc3e29e8313061d 0x3614142816b069e))) (q (q (w 0x29f437a880b09ee 0x1b742198c0119ea 0x139426b84bf0c56 0x110c3728ffd1556) (w 0x1b945f58b408867 0x10ce21989450886 0x77a221c1890155 0x21ac41b8c310c8a)) (q (w 0x21c41848869158a 0x202e075886e83bf 0x1c344f8830112de 0x227c62d8e98928f) (w 0x3ac4168901205e 0xbd418288731e96 0x30fc58089690dd2 0xc047fe8bb50dca)))) (q (q (q (w 0x3ff404f82c7128e 0x251e21986dd093a 0x25ba555c197038d 0x2d065288ffd18b2) (w 0x8160b587010409 0x5c445a8bed1235 0x8144fe88fb08a6 0x3c1a102c53d0a72)) (q (w 0x20b410284ef1ffa 0x1c3461f86e910e6 0x139427484bf0dba 0x26da102cbb51682) (w 0xb1c36789f101ba 0x32825c4c29f0dd2 0x27c463380dd18e2 0x31cc27784f9058e))) (q (q (w 0xa7c5c48873105a 0x1b743868b41040a 0x227a102c09f176a 0x28c459680271556) (w 0x20b43988ffd12d2 0x1cdc189873310e6 0x30fc3748869147a 0x1bd427b86dd176a)) (q (w 0x5ac53f4aab8e56 0x1ba44348a3d1556 0x13dc5da86dd187e 0x10cc4a3820518b2) (w 0xfbc0b7896894ff 0x283c2b7856d035a 0x11240b74aab947a 0x18f410b8aab13ae))))))) (q (q (q (q (q (q (w 0x1bd435887290c26 0x114439b8ac7141e 0x13dc51e86091432 0x14f429c816b1832) (w 0x21a44398837105a 0x1b7461f86e910d6 0x374465463d89ee 0x1ba416386cf136e)) (q (w 0x22dc0be8896936f 0x21cc4168d3a9557 0x12fc272863d136e 0x2ed436e870d14fe) (w 0x251c10284f7013e 0xd7c25042058866 0xc047d1435f86ba 0x251e18081e88c7b))) (q (q (w 0x27c253fca971955 0x1c347fe82c7128e 0x61479d4947813e 0xb1c4f88fdf06a2) (w 0x1cac26b849d0e1a 0x251c04f8ffd0e02 0x363445a4185840a 0x27c245ac9fd183e)) (q (w 0x1c347fe82c714fe 0x24120c2c185013e 0x241c45c8e2b01de 0x2b1e13c8e98928f) (w 0x28f451881d70f99 0x9bc4128f7b1432 0x2b1c44f8b2d08a6 0x25a48038f4b0a36)))) (q (q (q (w 0x13dc3728ffd1602 0x2d061808305013e 0x5f428d8ac7113d 0x3ff4580863d1e96) (w 0x1b9418283011682 0x3f725a0c433030a 0x12925c4cba90d66 0x1acc4254beb8902)) (q (w 0x20b4596484b9c1e 0x25a472388d297db 0x15043538a6097e3 0x298636e844d1b0e) (w 0x184c2bf4c1989ee 0x28c434385650ba6 0x9bc4158f7b0612 0x65c44f8b2d08a6))) (q (q (w 0x30644ad837b1566 0xb1c5f885c909ee 0x76415f4ab39c8e 0x6ec7a587771833) (w 0x35c65382951066 0xb1c5598b011e9a 0x1b943868ffd013e 0x2d040c282050866)) (q (w 0x2d3c2748e50830b 0x8160b58fdb188e 0x414a219ccdd0e55 0x61404f82c7040a) (w 0x37424c41859682 0x37457f8be89567 0x6160c2874c95ff 0x379a3a6ca3d1711))))) (q (q (q (q (w 0x64455b8dd10d82 0x2ade18384e901b6 0x1252268c7bd09a1 0xdbc62947bd97d6) (w 0x2adc47d404b8096 0x132429c4b418e9e 0x107c2a044c98892 0x20b44348a3d1432)) (q (w 0x30ec0ef441f90e6 0xc3401388cd0c8a 0x1b7445b84e9060e 0x77e3a78869147a) (w 0x194e399824d0ca5 0x126a618c6b3141e 0x26641974c3b81b6 0x36c3de432f95d6))) (q (q (w 0x31c60ec85a08f7b 0x31ce29987630309 0x5c4650c0eb1201 0x391c7fe81e89957) (w 0x3b1c507816e99bb 0x23342648c190626 0x20cc51e874d105a 0x35c4348873042e)) (q (w 0x26dc5d081df055a 0x233c7a688d3194e 0x337458088cb13e2 0x61436e86e50e1a) (w 0xb1c0d28ffd0a66 0x29fa0b7cc73013e 0x1c3427b89f10e9e 0xab607d88b883bf)))) (q (q (q (w 0x20cc0dd8f4b1b6d 0x2c047a680d7194e 0x1b94386816f19ba 0x3ff404f82c703be) (w 0x2fc20b7c533030a 0xb1c639816f0b92 0x2c520b7cffd013e 0x130c62e41858ec6)) (q (w 0x3a5a0efc5410a7a 0x3a400944c98c8a 0x26de43789fc8b93 0x114c624886f1a49) (w 0x26de29983e7136e 0x146a39cc3170e71 0x2b41ab835504ba 0x9761448063032e))) (q (q (w 0x245253fc16b1891 0x23d40b88b1581d6 0xe243a6890e98bb 0x31ce0b880eb120e) (w 0x23723dec7bd11b5 0x126a46ec96901de 0xe0c173495992b2 0x33763b18df485cf)) (q (w 0x37a410081cd0a35 0x33d679489fc839b 0x23d465684e915b9 0x47c40d4d258e1a) (w 0x2454274830701d2 0x36363b18a7e9a77 0x36862998d7d1941 0x29dc4f18d6910d1)))))) (q (q (q (q (q (w 0x29dc4774d259a4a 0x370e6bf88fb1096 0xa2403b8f4b0699 0x5ac0bb8e591156) (w 0x3964075890e9157 0x1a42f683d49b8b 0x38ac2e44dcd86f6 0x47c40345c991ce)) (q (w 0x36c1838df701d2 0x3732074c7bd0b92 0x13a429c88e70876 0x116c79e411f897e) (w 0xdec6e6846713e6 0x3f022e4c8e71132 0x251a3dec43b1b9a 0x251e0b8810501d6))) (q (q (w 0x172406d8df71f81 0x251c08f80e902ee 0x1d8c1f340e982d6 0x47e6be890112d2) (w 0x4aa2e4cd7d187d 0x31243468e371ad2 0x1282095c3ab0ec6 0x1c461880210766)) (q (w 0x359c1b781b1019a 0x213c4cc80af195a 0x18c0cb828904ba 0x27ac45787bb0ff6) (w 0x35f409589d712d2 0x4140d285330e1a 0x10f421d8a3d1432 0x21a443584c3089e)))) (q (q (q (w 0x14cc0b785c90dd2 0x2adc47a40218dba 0x172437488690256 0x8436e853302de) (w 0x20b42a0853d1d5e 0x17243748d8710e6 0x2382010c5330dba 0x5ba038cd7d156e)) (q (w 0x3d52066c0211b1a 0x2d0442588ef03a2 0x5c455b88f514fe 0x1ba44348021019a) (w 0x1b74299816f0b92 0x74435781fa8257 0x18c144884b121e 0x368412ec89b1236))) (q (q (w 0x5ac62e8d7f01d6 0x21a451e88750f0e 0x14cc0b785c90dd2 0x4c4066812b0dba) (w 0x8409d813902fa 0x840988c5d0a6a 0x17243748873105a 0x8606686dd0a66)) (q (w 0x8455b80eb11b5 0x3c6a010c12b019a 0x135c2728ce50da2 0x10ec2158aaf097e) (w 0x1d8c1458cdd0d32 0x944066c62b0bce 0x4ae010816f0dba 0x33d453b8d6913c5))))) (q (q (q (q (w 0x20b473488af032e 0x21a44398a19147a 0x1b744b486d10dd2 0x209478e8e4484a3) (w 0x113435386d10a82 0x1b746be82511b0e 0x841d5816f0a66 0x2a6472542518256)) (q (w 0x361c58a43b392d2 0x35f478e46af8dba 0x15044128a190942 0x1a9c36883b3089a) (w 0x14cc36e812b0d5e 0x94401083ab02de 0xd41f28b788257 0x2ec16d8865025e))) (q (q (w 0x18c1448763069a 0x227c2748add02a6 0x2a1c31e8d4711c2 0x14cc0ad817102ee) (w 0xa240e6425182d6 0x23820e6c5d500c6 0x5f4543863d00f6 0x17547c581cd113e)) (q (w 0x25bc42589630aca 0x94408f8901154a 0x4aa03dc5330756 0x349208fc16f1b1a) (w 0x21a451e8a1902e2 0x4ac12886d10dd2 0x1b740b783ab0042 0x22ac0ac411f823e)))) (q (q (q (w 0x2f3c1c08387060e 0x11346e184e901b6 0x21a450c8a3d023e 0x5c412886d10dd2) (w 0x5ac1d5816f0dba 0x317208fc0210256 0x7360b58d8d1a76 0x4e46bf80eb04b9)) (q (w 0x28f40b5817d0276 0x371209cc44d0a72 0x36c5e78381070e 0x14e425f81391b86) (w 0x28f441681cd089a 0x21a443987871432 0x1b7436886e910ea 0x84095816b02de))) (q (q (w 0x389403d411f823e 0x84095816f023e 0x1ee6be895a8043 0xa2c0e48beb0e41) (w 0x47e3b18a330412 0x256406980ef1035 0x283c18987cc8257 0x1d344d084a5168e)) (q (w 0x228c0cb8f29135a 0x28f450c81dd0dba 0x26dc3a78ada8273 0x3bc3a6882e8277) (w 0x2564069813b0712 0x47c09584530272 0xa7c010816f093a 0x12fc2a088691432)))))))) (q (q (q (q (q (q (q (w 0x1ba4439882d0a7a 0x1c2095c6dd0da2 0x47c4b288dd03be 0x4140d285331afa) (w 0x2864416853d097e 0x1724374886910e6 0xb243e885330dba 0x1c6082816f03ba)) (q (w 0x10ec1e8838116dd 0x1c46e6837b0bda 0x5bc299807b00d2 0x1ef409580718042) (w 0x1ba4439882d0a82 0x5bc36e80710da2 0x31cc47340718042 0x3ca455b8c5d135a))) (q (q (w 0x241208fc16b1b1a 0x3ac077801302e2 0x1a45c2839101b6 0x20b4074412b82d6) (w 0x21a44398a19023e 0x4ac03d86d10dd2 0x14cc36e802100e2 0x2eec4ef402182de)) (q (w 0x181448940718c0a 0x924699407b8c06 0x1c45dd8acb0f76 0xedc00b837480e3) (w 0x3ac6de40e9877a 0x13bc24e8cc3023f 0x1d3c1f340218042 0x4e63628b168257)))) (q (q (q (w 0x4ee06580c50ef9 0x3a920e6c7631111 0xa74462825181c2 0x21bc2448c291b0e) (w 0x1f4c28d86d111a6 0x6145238f3b16ca 0x413c3ca89f102d6 0x1d3c6e38ebb064a)) (q (w 0x1c343988cc31afe 0x5bc29986dd093a 0x2b4c7b7425da0a2 0x1d8c14585f31466) (w 0x2e2446942c9819a 0x35a446282c905b7 0x150429e843b097e 0x21cc4668a3d105a))) (q (q (w 0xa7c4e3802710d2 0x97446c90510dba 0x2fc21c4c02102de 0x21fc3a688c515b2) (w 0x1b3c374802f10d2 0x3c9c41988cb039e 0x404c18080d7119a 0x414436e88bf16b6)) (q (w 0x840b7825d11b2 0x28f46c282da8767 0x9c434816b119a 0xecc14f89c70712) (w 0x84828825d11b2 0x17b41bd83ce804f 0xc2c79a82f884bb 0x1b3c37442db852a))))) (q (q (q (q (w 0x1adc24f858c8713 0xede16280268767 0x298414e825112b5 0x1f4c4378c290912) (w 0x291c7cc8f3b12d2 0xc948278ae11b02 0xedc76a874f1b8e 0x5bc299849d0e62)) (q (w 0x256a128c02102ba 0x10ec25f8d690592 0x21cc41685410a7a 0x33461f86e910d2) (w 0x972066c16f0dba 0x30fc03389850702 0x10ec44f86a50d4e 0x21a42a08b2d0dd2))) (q (q (w 0x3be44ad874d104a 0xedc4b780cd12d2 0x3360b786dd04a2 0x840ae83b712c5) (w 0x18440d40cd819a 0x13bc123802684a3 0x30ca066c0cd09ee 0x240c19a858d0e02)) (q (w 0x91e1ae8361132e 0x1274164c3010f29 0xd76066802102de 0xc0480a876314f1) (w 0xede0b780cd06c3 0x405406b8db71035 0x3340b783b7193e 0x943ce8770876f)))) (q (q (q (w 0x1d3408684a313ba 0x12143d088371432 0x21d443588690d6e 0x113436e86e915d2) (w 0x1ae44ee402588a6 0x1a9435386cf094a 0x3040d486dd004a 0xc0464f8ca71e4e)) (q (w 0x3341ae802703ba 0x961db854102de 0xc043678f2713b9 0x20a43a68ac30dd2) (w 0x1b741db8025104a 0x961ae80cd02de 0x327c07d80d71031 0xd762778cc31b7a))) (q (q (w 0xd721f3c5ed15d9 0x334012835d89ee 0x3d481e4025893a 0x1abe0dc8ca68b93) (w 0x1ae637486cf12fa 0x38f422884ef048d 0x21a450c8ac506be 0x5bc36e80250d72)) (q (w 0x1fc46b94025819a 0x107c50c882d0946 0x361c487886910e6 0x1b3c01180fb0dd2) (w 0x3c9c06b89d1105e 0x277c4f48301193e 0x9416483b70dba 0x12740b78021019a)))))) (q (q (q (q (q (w 0xd74066816f2026 0x21a2010c0cd093a 0xb1431e40258e9a 0x24047e5889e819b) (w 0x5ac0b780cd058a 0x840bf817502f6 0x3ec68440cd804e 0xc041868ab111b6)) (q (w 0x840bd8175019a 0x61428f4021804e 0x394c1e840278e9e 0x3360348e2b06f6) (w 0x15fa0c2c2c5208d 0x2342123c4050802 0xc4c4128a19147a 0x23342d788d28593))) (q (q (w 0x3c09c8c6c86bb 0x27cc1e884270752 0x4e61bd80691b9a 0x1694608854b06ba) (w 0x25c3398698876f 0x9c0e4851b1faa 0x1a456c828b0ec6 0x5bc01085a52082)) (q (w 0x2abc2728476804f 0x337434686990856 0x25e315828b0ec6 0x14cc24e80270272) (w 0x9e01085a502de 0x40fc1b082c52071 0x9e013802102de 0xdf400783690afd)))) (q (q (q (w 0x21e4705842b0022 0xa2c3b18cdd0d32 0x3fe2200c5a50c56 0x1d8c7a582bf190e) (w 0xdec790857f0d8e 0x5bc013862b0802 0x3032013c0210b4a 0x100607285a501de)) (q (w 0x107e24580d70929 0x84200836102b9 0x256a013c16f004e 0x2312200c9630b6a) (w 0x612228c8cd0b6a 0x152c1db837b071e 0x16940b7849d1822 0x2f0a0c2c0270042))) (q (q (w 0x1a41c7cd790636 0x2fec0e885a5157a 0x414809800a88ef 0x6140b784770017) (w 0x572013c0270042 0x3aac7f380cd0372 0x9c6ae8e590862 0x5bc01085a5030a)) (q (w 0x409c5a54021893a 0x2514161895e804f 0x844a28bdd0042 0x382c3e4847882df) (w 0x137c0cd8c6b0aba 0x11de724816e830b 0x3a84480818d09c5 0xf2a271c96f1462))))) (q (q (q (q (w 0x2362019c3d50066 0x18c4051451f952e 0x28e01086e50ec6 0x1b2428d833b1a6d) (w 0x2324010861e8c63 0x137c5ef463d8042 0x1d74346c76306c2 0x61a35cc63d08ee)) (q (w 0x137c3b28c6b12e6 0x1ae431e849d030f 0x1b746638a8c8e43 0x41c62647718d9e) (w 0x1d944bf84df053e 0xc041bb8432820f 0x41c45f879598ca 0x22446c86450ee2))) (q (q (w 0x1c8446588d30eca 0x18f426f86b91822 0x257a083c4770dca 0x41c23b8361058a) (w 0xd8456a463d8042 0x11dc0838a33020a 0x18f63b1863d09be 0x273c60b904f0e49)) (q (w 0x21a4562852b199a 0x267436783870dd2 0x1b7437289c11392 0x3e944b446b98042) (w 0xf6c632472192b6 0x1d9426f896f00fe 0x35c6db83dc80ff 0x1c8464f901518ca)))) (q (q (q (w 0x21a456282c500fe 0x22436e86cf0dd2 0x1b9408286b90eca 0x212c284901a80ff) (w 0x1fc4eb899f13ba 0x1b9435c87650112 0x21ba03fc1050042 0xa5480846b9948e)) (q (w 0x30b40e182c512be 0x127435c89cf0c8a 0x21a456289c908ee 0x844e086cf0dd2) (w 0x1b7431e8c11020e 0x1c867b1890a8d73 0x1ae466686451d42 0x1ba44348a19147a))) (q (q (w 0x1b744e089c90d9e 0x1ae631e8c110042 0x1c963b284df0f29 0x286451e82c509c5) (w 0x1c9461f86e910d2 0x1fc35c87650112 0x41423b86dd0dca 0x1fe31e8c11020e)) (q (w 0x128a044c04919bd 0x12142524107871a 0xe1c5838efa89c7 0x1ae61c685368c7b) (w 0x137c7168989155d 0x3232392c62b0bce 0x1c944e787611312 0x1d86771862b0bce))))))) (q (q (q (q (w 0x846668c2b07c1 0x159e335856687c3 0x3c941aa466b8dca 0x19ac46c819b0dfa) (w 0x33343b083e109be 0x3f7c4e743e18042 0x95c2be87268ee3 0x146c3818ae713e6)) (q (w 0x31ac6f886fd0a62 0x19ac46c8f230336 0x33341f0877109be 0x95e0108761093a) (w 0x1fa1f0c5ed0271 0x25a37ec47704ae 0x191429b40978bce 0xe1c04b89c90ec3))) (q (q (w 0x1ba44348021133a 0x1b7424e88c907c2 0x1b4403f84770042 0x1d8c39240978dfa) (w 0x1d940cd8c488ee3 0x94374479588ee 0x22e428480258dba 0x1b443ca88d31e46)) (q (w 0x1fc04b87710dfa 0x4e4464409788ee 0xedc2da8771133a 0x37479f41398b4a) (w 0x25c2b488c912be 0x8423b807f0272 0x147c60443b7893a 0x1dc40108ccd0cd6)))) (q (w 0x19ae20689688a3f 0x212a206c40d12b5 0x147c335840d075e 0x137c0108139012e) (w 0x1fc1f083b70ee2 0x2a021d7c49d08ee 0x1b141f3440d8eca 0x51f8f5a))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,465525886210949823445525536671426889138180),(4,12148048025),(5,1139537710659854361),(7,119860593524871),(8,119860593524883),(9,85771705958428),(10,9408979020254092533908),(16,139096341880919),(18,314473344264683521396938883159),(19,71335072983970160892608680),(25,1044949476249731207),(33,1843241),(37,812122821762991257833175326725),(38,140754468831389),(56,3992146471252161624255490651304732565120294978),(57,16712081633),(61,1657456611449176144),(63,9335088454563774914647),(64,348491351847970878495122198937479011819573),(65,17114218662),(66,47522051017484428944849675546907615249),(67,14942214005765513011206),(68,99135754586070623149301765),(69,62870046294216368882516103),(71,5192923331156998992944034256715873),(74,14161526950),(75,626467177577610757106148220952),(79,1376296),(80,1540295950055727191),(81,626470506071758397353820627031),(92,1040433780048076967),(102,8560329707622726181017),(108,1071984270167023791),(113,139648648290430),(116,812186592599971416576866459718),(126,136353871552632),(131,1540287703718486023),(132,76473081297118850762317849),(133,1153061707239014572),(136,9372085527155850346583),(140,14020088513050473963580),(143,1144031963364728927),(146,9224371956933029240979),(147,75564874335441879278280851),(149,1148557004543090841),(154,1540300899468664919),(155,86441664509200697687007261),(156,42041500887948026124378444913821089816),(157,15089733919008555704326),(159,136905171460325),(162,837758051981418645),(168,544759509646406076895413289100),(174,1139537711398584407),(183,1139533862302326871),(192,5030552625516973389041000359534712),(194,9445872508401511628953),(195,9335133490567028850841),(208,13245334269153927553118),(209,348491351847970878495085305449331592716341),(210,548888),(211,30226798351064124178899015),(213,2535603289261842429467073706270749),(217,107598678099293235598630948),(226,1324083581899038726),(227,77380587498733948458238097),(230,1139543209023971487),(239,8276094662233603991441753449431069),(240,3449191),(242,139103322128532),(244,12080848948),(245,9335083949320249442456),(251,8707894637619850805385),(258,9445872479809376624673),(259,1769972931565568044),(261,1026924081684324520),(262,77380144857966263972266129),(264,933444573054567718107344601165),(265,108203399286036679835312166),(266,12483674284),(268,114861087508177387602190381),(269,855787295776956561),(271,107598678058756990325727277),(286,13577312602188096593959),(288,139654620700759),(290,108203214755541699262930991),(291,1044961022799651021),(295,12617949337),(296,8855342471824217809008),(297,105015844151468),(299,76473007460588668653854744),(302,8449545644995675234440),(313,1144006670839177256),(315,17114833137),(322,16174760113),(326,1085478022457639057),(342,83571943653400),(349,262474119257666047147497807878),(356,1589875680345833559),(357,14765670469),(365,1148557005885448361),(368,14905446626656480772125),(371,3969998171224803875597914686909062012700475396),(375,125908847091913),(377,140202833420445),(379,99517749117085),(380,139100905971886),(381,9445872508950931685533),(388,3481969),(390,16980025501),(391,472931482903325061561545621536),(399,17114325164),(403,12819202207),(406,1148550411634155656),(407,157164167108233098780804764079992353292108858806501344079333548036),(408,127005539819679),(409,140754603008175),(411,76776124679021165869269079),(412,12819275953),(419,12987079838376689066064),(428,9798991939),(430,8855473066865884733464),(431,1540295950055694403),(432,139104395632809),(433,13221642374),(434,13355860102),(435,14161166470),(436,15234908294),(440,139104395452569),(441,1459208065542299652),(442,1459221259950268420),(446,125908712800453),(447,125358017413317),(450,108203214796074095909396553),(452,1693419988264484965),(455,127554691580040),(456,87971199082632),(465,963883583378350214),(466,1035941177416278150),(467,1148555909729329329),(468,1035945575865442438),(471,76473044282016472048001048),(473,886400735498763035596999549011),(475,76473044601772045591306264),(481,124826276857169123925016614),(483,12986944728737794744349),(491,314473646385435442613838397520),(492,15053020595190753755202),(494,13758513286),(496,76473044624341177596190873),(497,13892731014),(499,1031448572972048548),(500,14698037382),(501,106390158108042179981795401),(502,140204712960173),(510,1080989268317118505),(511,129661279064764051601522700),(512,8486403092796035375156),(515,1153060606586691772),(518,9335083949321524519081),(527,14765432979),(529,68629144009654251201440942259461283910),(530,15237582624165011775561),(537,1153060607593316540),(545,7674638255618497036428),(549,1148555360644874430),(552,8486403077402872586264),(554,2271892346101135253292025345753104),(567,1153045214430232671),(571,139099496194135),(574,1080987069898621072),(575,1144037465621446814),(583,1044934630963486856),(593,188022797295686),(596,1540284404713701407),(597,14966915271),(601,15495837029652341907482),(612,14093884491596093415511),(616,307041169708493860410606764060),(621,1139540462795194525),(625,1540295950055694355),(629,633901773121827541579378098328),(638,12986944721041146249247),(648,9150598493085333971064),(652,1040457422366900393),(653,16980091054),(655,1031445274437165220),(661,13208440776058035019846),(663,125357748822163),(666,12987016787982040137801),(667,15237506058024617959494),(671,14056855885013754445856),(677,1080990367828877417),(678,9335178524913900683425),(689,6241689621),(691,633902378470284659319356334167),(699,9445872513349582594236),(714,108205022599515166208704582),(740,17046954110),(747,1085495618804056136),(763,32704912723339956213678530688331546033126450970628),(768,2353026940507877404997256078737476),(771,1148550411030093981),(772,1720444884563615838),(773,12987070831177568067609),(774,1012738319093439253098075930628),(775,14093884498193834369118),(776,945889557857643590370040889423),(783,15033639008),(787,13429734148748914294828),(788,1022576859423588610241217159197),(792,1139526716886425761),(797,8449626711987856973988),(798,3992298916423151949624470351753430950580633604),(799,76171182140357687318487176),(800,1135037413527748780),(808,314470321470415540720478142508),(809,63478060475118316012452848471684792383),(810,13503584177088541343790),(811,311994441502579288907440308268),(814,107602515179684354985713700),(822,1144046262788341934),(823,1080995317645164718),(824,1144046262788145326),(825,1144045712428351662),(827,14093884491595489370191),(838,9335137994166655852696),(841,636377351706831180215142916232),(842,309519165997544756919495245870),(849,35666890770370808922169376),(854,140204511600799),(855,139103590326441),(860,15237506058024617959431),(861,188022797295667),(862,126035018231867610875183154),(885,1080990367828746281),(901,1144052860663316666),(910,9482765988852080984242),(912,15033171998),(914,9445872508951536083113),(924,14093884489946221633567),(925,38387564200851427920691238),(934,15237582624166085640279),(936,17114800369),(937,17114800353),(942,139104395993241),(944,124826276857169123924959302),(947,136905372737737),(952,1139543212245655721),(953,103365905481887),(954,1787965337157812228),(955,9445768898119808204968),(956,1751958533056086060),(957,1823994134176776196),(958,1842008532686258180),(959,3121495),(960,4686036011203080994878),(961,14352044320389790793794),(962,15385147574505182036028),(963,3547445),(964,124826092412252981700476978),(965,32038674249289998237229062),(966,3252489),(967,1008928926440464542),(968,277332120402588641210264829996),(969,3252501),(973,98966314860596),(975,6641539505101927538740),(976,3547417),(977,3350811),(978,2892061),(979,3547421),(980,1135011022027219100),(981,3547423),(982,125908847050953),(983,136905372795105),(984,3252519),(986,3350823),(987,1044962122512515238),(988,1153060604975767705),(989,14499618272979467206722),(991,1783483730447679532),(992,1819512527466643500),(993,1842030525603495980),(995,314470925933311835585707712529),(997,3416373),(998,7748727289404285895216090713956439),(999,99136086640974748669124625),(1001,8265145769249180598430),(1005,315820256148460409418912161102249963167880),(1006,1540353676026765394),(1007,1747451636101980164),(1008,3252549),(1009,2990405),(1011,3252551),(1012,14942340130748496445506),(1013,1139532215585505332),(1015,76170591758966841065111705),(1016,1540295949854367775),(1017,3481929),(1018,3514697),(1019,13208413748962578186278),(1020,846776247694762153),(1021,14610298737421724516418),(1022,1139543212245459092),(1023,126035128804232467466305562),(1024,9798991979),(1025,92368775725096),(1026,125354124558436),(1027,109960961769544),(1028,127008492937417),(1029,633902378470248623925200863385),(1031,103915996954748),(1033,3514711),(1035,138548264091772),(1036,139647775719550),(1037,131951194325104),(1039,2515281262251981717995589676318748),(1041,117657543163990),(1046,3514721),(1047,126453636186214),(1049,83572682702872),(1051,3416421),(1052,3449189),(1053,3481957),(1055,15053034108739421585474),(1056,2535603293493525574025291447631910),(1058,1153061708312854694),(1059,3481959),(1061,4685981958111276752969),(1062,108203214755541699263078479),(1064,123155101302880),(1069,140749435166880),(1070,279807698323500492044639010848),(1071,16711999717),(1072,114852565098911131977089069),(1073,16711999689),(1074,98965845491764),(1075,80274013601808),(1078,4612231011163079073852),(1079,633902378470248623925200863390),(1083,38388006967746293205008422),(1084,1153060609002791112),(1086,309521886338924840862301519904),(1087,4464634540025644245065),(1091,1035925232349929606),(1093,107598382910851808959569961),(1102,4612217496515839189024),(1104,1026930677478531177),(1110,9335079445721897148584),(1114,7464555680224634095876149718294569),(1117,14093884498193632993367),(1118,9445881522749135708280),(1120,14020097521897922011165),(1121,1085493419378811016),(1138,125356473647257),(1145,14020088509751603200059),(1150,37783433336941040001228877),(1154,86871217586206),(1166,140203907260576),(1167,1153060609002479775),(1168,9298185900393027739715),(1169,1026920232789541012),(1170,37783396506509884636545092),(1171,940942028867007175288410374204),(1172,14094852773213029253207),(1173,309521583664748079435978604576),(1174,8523422693281852891271),(1175,314474553264218049226603929629),(1176,9150490359409638965264),(1177,9150490364358582796328),(1178,139100369035433),(1179,9150485859658302169097),(1180,124830151204885094699114583),(1182,38387564205347329960124424),(1183,1117012568181407864),(1188,1080990367829262441),(1189,77380144848956865694474416),(1190,88521222914078),(1203,1153025970829262897),(1211,2251609936497299083896645445173292),(1213,77380587633869427754893516),(1215,9445872508401713160340),(1217,140754468380829),(1219,109963310866579),(1222,9445818456958035107993),(1224,16644251768),(1226,8486403092793753395252),(1228,983027758704023976658424315908),(1234,14020088509751603191861),(1251,1693423287000694837),(1258,7261394825205866787613916289900581),(1264,8892371098750475092164),(1270,5192893615155299808382027507990697),(1273,16980336836),(1275,1044962122311188615),(1282,12618036868861838114889),(1283,12618036870511105556559),(1284,2892057),(1285,14093884498194169839678),(1286,6383316631413488566420),(1288,1148541614803255456),(1289,3023205),(1290,69822882466588919430529048),(1291,1148536116574019782),(1292,3383639),(1293,60450460408816211336028227),(1294,1071984270167023814),(1295,3416445),(1296,3121505),(1297,309521886338974382107604516944),(1298,309521886338974382107604516896),(1299,37783433323428041827393568),(1300,1071984270166614182),(1301,14093884498193834369086),(1302,5132036482521614609736889760186520),(1303,1153061708313116883),(1304,8855473082259450224692),(1305,1153060609002799278),(1306,57430543936511419664228425),(1307,127006076666023),(1308,1008889887535661109),(1309,1153061709319864540),(1310,3383679),(1311,3137917),(1312,314474553190408551085338230815),(1313,2576175539736601708340870654853168),(1314,2535603292889062664220725840937040),(1316,141303955292256),(1317,77077544414117043620905126),(1318,108203214782563847118823494),(1319,1724945185656176744),(1320,140204712886460),(1321,120960373399705),(1322,1116981226327769118),(1323,141303955308668),(1324,2271904730338006202848682145497134),(1325,88520954478622),(1326,9445746397716005118153),(1327,140204712886453),(1329,314473646569911886701293961248),(1330,314473646385412920766806753312),(1331,77380107968956423587758224),(1332,14020097521899533074524),(1333,141295700902008),(1334,3800484194429417627686),(1335,140754200109225),(1336,8596867351469420511256),(1337,304562569583731467240044281888),(1338,1044962122311188649),(1340,1153054008510218409),(1341,123709152665801),(1342,1153061709319864508),(1344,9445872502353861976233),(1345,16711983305),(1346,140754200436937),(1347,84122639171612),(1348,12483698857),(1349,120960038019220),(1351,9445818456959310438560),(1352,309520072839514945129158246432),(1353,16711753897),(1354,9445872508951536042172),(1355,1143998427991883828),(1357,262470492037476332793191841836),(1358,12617949331),(1359,140754468946077),(1360,118210990497938),(1361,1153060609606779061),(1363,14765711508),(1364,1035937876733272169),(1365,5756068777312087449624),(1366,9445872497403912134830),(1368,12617949332),(1369,990907379897245849),(1370,136349240836216),(1371,1139542662422175897),(1372,120959433678995),(1373,112713432014995),(1374,8855464059666629992472),(1375,262470492037476336092465086468),(1376,12685000861),(1377,3449209),(1378,3383655),(1379,1153025969956790417),(1380,1153045213624926301),(1381,13208332683068834390054),(1382,140204511600855),(1383,1076477972109123721),(1384,1153054008510062752),(1387,2576175541550174941234547688718396),(1388,1085478022457639048),(1389,17046904958),(1391,4686036011203080978492),(1393,77380587593332631719485585),(1394,112713432014996),(1396,4464634540575400058962),(1397,14093884494344268242975),(1399,14094467165),(1400,3449175),(1401,3137879),(1402,111225344855152481960271920),(1403,3449161),(1404,257520848090832965900827885576),(1405,257520848017045989606123896840),(1406,257520848090832965900962103304),(1407,633901773527669414302080999577),(1408,136351522816152),(1409,125906699329709),(1410,76171182117838041390874820),(1411,1540287703248609299),(1412,1932097572764778528),(1413,115461875466333),(1414,309521886338924839761984585760),(1415,11990861078954968186946),(1416,63145550647122476797166260155119534116),(1417,12148048020),(1419,9335097462319832735945),(1420,83572748959768),(1421,136350717378613),(1422,309520072655047512638869700640),(1423,1049450876786745509),(1424,292183169190877664491053039648),(1425,12987016787981905764384),(1426,633898146676441616215547707565),(1427,1544788004811014176),(1428,140204578291884),(1429,140749300818077),(1431,14020376746176210149477),(1432,77077913376036608451936413),(1433,114852565098911131373248581),(1434,12617949348),(1435,1022608598670405184977673920599),(1436,88517128732696),(1437,77682671415708311308050484),(1438,122060220809351),(1439,99136086609449551411879944),(1441,257520848017045989605989679112),(1442,14020088509751603462227),(1443,1040441476293132328),(1444,309519165702428384634585186336),(1446,12685058222),(1447,140750106124441),(1448,99517749108884),(1449,257515709381291294091886362632),(1450,900799097895395409),(1451,855787295105851537),(1452,1044931881915711623),(1454,227055460081734),(1455,1148548759614873695),(1456,855787295105867921),(1457,1126004373065261210),(1459,15200680120022714261529),(1460,140203907670193),(1461,14093884494344268259387),(1462,7674638256168252850185),(1463,3579091736498750930976),(1464,14899929223),(1465,137454121795731),(1466,16779067539),(1467,1148548761762881695),(1469,1157564758922084464),(1470,37783433305411991298629661),(1471,14020088513050473963612),(1472,14020088513050473570349),(1473,279805582297442758076450619465),(1475,12618126954048994861126),(1477,314474553079800153585719427120),(1478,2576168112700828905866535981408297),(1479,136354877857879),(1480,124830852181158246394609751),(1481,3121509),(1482,9445818464106941358256),(1483,2040033),(1484,12618144960200697258015),(1485,108203214782563847118676038),(1486,108202919607636519910301769),(1487,140749636362385),(1488,1139536062198415528),(1489,99136086640974748803276808),(1490,11946737823),(1491,990907380098572422),(1492,14093884496544566927454),(1493,139653412757623),(1494,1013428127752904902),(1495,314470926191642825358326612016),(1496,140203236147369),(1497,2576175540341064627155384631164976),(1498,1080989266169765993),(1499,16644759672),(1500,16643981398),(1501,13208364209366677250121),(1502,33249297426088229769625638),(1503,136349642825769),(1504,1080973869852729385),(1505,12752216230),(1506,1148550411634647238),(1507,127556838957192),(1508,140753663074464),(1509,1144046262788087982),(1510,8855464075059792781364),(1511,62644331797942882655582522572473442374),(1512,124825428261900238379884582),(1513,140749300826269),(1514,16175079581),(1515,886403456061535570322036416582),(1516,99517749035161),(1517,9445746396615486808224),(1520,1153054008375771295),(1521,9445818456958974943392),(1522,1126026915805282482),(1523,9445881521098861633714),(1524,103366241173657),(1525,1540347078957056087),(1526,15827815375333310595089),(1527,8781442908838572581009),(1529,8377269068684285231402575121276998),(1530,140753663131808),(1531,127006345150639),(1532,75564874335441879278280861),(1533,1080989268317249641),(1534,4259791343972711725669464348237928),(1535,1153060608667295932),(1536,9445872513900143747260),(1537,115461875736729),(1538,8855401035659521876039),(1539,1044962122310688903),(1541,20771540473459218784380794667799199812),(1542,1044962118485557382),(1543,118210654806169),(1544,1080990369707925609),(1545,12986944727638283100185),(1546,130303671894157),(1548,127006345150599),(1549,14093884498192089202719),(1550,125355601207437),(1551,9372026932528314458153),(1552,41209272804524322362035595350922215484),(1553,886400735498763035596462563366),(1554,136353871233054),(1555,633902378359572642188762611846),(1556,16040476847),(1558,108203214782563847118823462),(1559,1144046262788169905),(1562,11946737727),(1563,1026940575633997924),(1564,1148557008368713906),(1565,120959433679001),(1566,9445872497403912102053),(1567,125356406153333),(1568,633901773896658357116427010258),(1569,8412616116501197168692),(1570,140754603188462),(1571,140750106132625),(1572,140754468282528),(1573,887312492832915590),(1574,98966516727957),(1575,9445872501801488810144),(1576,126035128867289459990429732),(1577,99136086640987943144554504),(1578,120960373112966),(1579,1153061709319626942),(1580,77380587534779238151790760),(1581,12483698833),(1583,111225344864159682825683021),(1584,63475687685751986537701672966152765492),(1585,314474553264218049228617269280),(1586,633901773527669425848026833065),(1587,12818825246),(1588,9445872497403442348204),(1591,9445746397716005101769),(1592,1071984270166769799),(1594,9335137994714801275044),(1595,132506252288157),(1596,3137817),(1597,107599010140684363347304516),(1598,76170738873498934113280067),(1599,14020097521898996146236),(1600,32947139568993738032529436),(1601,33249297426094277889024070),(1602,76171477301769266433228960),(1604,14020088509750529450013),(1605,14093884496544902029359),(1607,3431418694817707868166),(1608,1153025969554194577),(1609,13134604256868827963428),(1610,140203907596469),(1611,16913195132),(1612,108203214755541699464142895),(1613,9335137995266166931480),(1614,1044928033289609351),(1615,16980025492),(1616,98966314582046),(1617,77380661380308928101482672),(1618,107598678076773038438522948),(1619,16980025508),(1620,140754602655920),(1621,6641516970608230146077),(1623,120960709066900),(1624,99135754491495030974652441),(1625,945892580172179116144766607392),(1626,12987016787982039638033),(1627,99135754568059523376398344),(1628,106692315753455393195130916),(1629,309519165702428384634584989728),(1630,139652406386814),(1631,8227819882754733834302),(1632,990910128676315293),(1633,17114833118),(1634,9298167939327006572692),(1636,8486204919017993150497),(1637,981902929958609095),(1638,141304223744096),(1639,126036604642849102045700197),(1640,1085495069049110703),(1641,981902380337037398),(1642,140750106263727),(1643,140750106263711),(1644,1148548762098712766),(1645,140203907596460),(1648,1482909),(1649,1139547059999326328),(1650,299617157098853710880593018912),(1651,5192925804921273132636621099106478),(1652,140750106263615),(1653,140749300031549),(1654,9150670547930928717944),(1655,1130528863346401448),(1656,125358420066452),(1657,1540287703248683081),(1659,17114833134),(1660,1026924081281597608),(1661,77380587633869974691815598),(1662,314474553190431072933779046432),(1663,314474553190431071832119705631),(1664,13134590742770001485897),(1665,119688342092277903713206338),(1666,8855446076609772716231),(1667,2040049),(1668,99515802632220),(1669,981900731069595794),(1670,881448370804924729788667142221),(1671,14020088509751603462235),(1672,8560226109437932347527),(1673,115461875736723),(1674,77380661420845722727334094),(1675,1932097572764876832),(1676,936859236700815495),(1677,1144052860663341242),(1678,7727890247903576009709022910128169),(1679,314473646385412920766806851616),(1680,14093884498194169970782),(1681,1153061709319905485),(1683,140750240481341),(1684,123705326993544),(1685,1153024871183392913),(1686,107599010100150317097787465),(1687,871556941372119783321576857631),(1688,12027664488512367419431),(1690,16711999657),(1692,140202431144134),(1694,1896081971496255592),(1695,2454463750953809599533817541165073),(1696,2535593383625649680657895987085343),(1697,12986944719391476154397),(1698,38388007003775089955758153),(1700,125908175888532),(1701,309521886338974382107604000793),(1702,16712081609),(1703,12986944728737324933137),(1704,77380587633869427754893521),(1705,2576175539736601708340871393149008),(1706,16980582625),(1707,1035950524204638342),(1708,13872496543863466156105),(1709,9445872513900143747292),(1710,130857387729065),(1711,103366241026201),(1712,2089209),(1713,1044962122512015495),(1714,2039913),(1715,1540287703718486089),(1716,1860043277261791305),(1717,1540298700445433943),(1718,35666890770370808653692960),(1719,2072825),(1720,9445881521099398504670),(1722,309521583664748079433361129501),(1723,299617157098853710880727236640),(1724,1044937379474096264),(1725,4686035998005518393373),(1726,15033868441),(1727,17114833056),(1729,13872514559911377379401),(1730,16980517024),(1731,299617157098894243277373513760),(1732,16712081639),(1733,16980582641),(1735,140203907162272),(1736,13023964332520402362460),(1737,2454463750954141640928243824713757),(1738,1049447026616762533),(1739,87971199090823),(1740,1157529018351911047),(1741,37178822821652089652568096),(1742,2535593389368158013301776670228512),(1743,896311993962717318),(1745,299616552193190517850470219807),(1746,1148550411634647206),(1747,8892375604550803300525),(1748,309521885637935054162340839456),(1749,5829873742162616893465),(1750,140754200436965),(1751,1121526065091354820),(1752,14093884498192559169598),(1753,38388007003775639040278559),(1754,9445881514501254799550),(1755,12752167047),(1756,981888634763567250),(1757,70126147164355531113824421),(1758,1144031963700273247),(1759,1085494517682479270),(1760,17114800360),(1763,17114833053),(1764,314473646569853338256736239648),(1765,9408879933364501004454),(1766,1031438677367398553),(1769,1540295950391296087),(1770,14094540948),(1771,1153045214564450461),(1772,14899929286),(1773,2353039321721917269672125079879748),(1775,110511187460241),(1776,9482765972356721746068),(1777,139102650998985),(1778,12987016787982039588881),(1781,8892375592454497796232),(1783,12986944728738600050713),(1785,8302034753246612496544),(1787,125908846977172),(1788,1031445274437263513),(1789,14765162643),(1790,125907571474579),(1791,1040457421158785193),(1792,1139548159779504309),(1793,1153061706366836926),(1794,999917328870727826),(1796,9297861653862831333392),(1798,38387453493361538668937248),(1800,77380661380308926490812592),(1801,9445818463007429746864),(1803,12986944727638752878617),(1804,107599010140683813456879657),(1806,9408956494009484279928),(1807,8560320698773868544168),(1808,8560320690527531335848),(1809,9445818456959310471328),(1811,2576175539736601690325922993635408),(1812,1044962118485704840),(1813,125907571515539),(1814,9335137994716412084412),(1815,13503584177088541343783),(1816,17114833145),(1817,1085478022457639065),(1820,139103322128580),(1823,16712081577),(1824,309521583664748079433361121309),(1825,16712081637),(1827,16980025497),(1828,1843368),(1829,125906229469332),(1830,7748791630851748451635522859499567),(1831,72241878047169870420320452),(1832,711654512695975969),(1835,7261830582517546880698291272876038),(1836,127008962560169),(1837,12148048029),(1838,314474553264276597673174990880),(1840,981897982155882520),(1841,1013429776953188487),(1844,12986944728737324982289),(1845,1153060608667312285),(1846,131957436235919),(1847,140754334113952),(1848,12027736547755672788998),(1849,1855536379099578448),(1850,16980582632),(1851,11946811561),(1852,138003474841748),(1853,881451091183207301929778298916),(1854,279805884528888644087987830792),(1855,140752589234333),(1856,8560320698774741164228),(1857,77380587624796249010200663),(1858,125908511432852),(1859,1148555360645005502),(1860,1080973868241920017),(1861,8560104498502420471974),(1862,1153061705090981983),(1863,16711983273),(1864,115457101809203891151839319),(1865,140754603163870),(1866,1153045214430617760),(1867,1720444884026613847),(1869,125906632220841),(1870,70126220951341722898866310),(1871,13577880060690827116624),(1872,14094852773213029195807),(1874,1031445275041407124),(1875,70126184003803232857170056),(1876,2576128491667288936085707345477676),(1877,117661570236615),(1878,29961965646353279914391515904291907012083186728964),(1879,1585320401457225760),(1880,266401423530833523479219857332663364526229284976967724),(1881,8892402627796626940069),(1882,14093884489946423287870),(1883,1008926177124515936),(1884,262470492037476332790507159556),(1887,262472305979671133941301526556),(1888,933445177517486532621052477519),(1889,8560329705974398263431),(1890,119687567288493311217205314),(1892,1022421581635739802),(1893,1540300897388216351),(1894,140754200338601),(1895,1008896484806754356),(1896,99135754595085519656919108),(1897,16912687228),(1899,139103322169540),(1901,38388007003775639711367199),(1902,12752167078),(1903,1085497268072390852),(1904,1026908686239465572),(1906,137454121795765),(1907,76473118411324069168709800),(1908,1035932380047982760),(1909,1008905832266203164),(1910,314474552969101674194794111049),(1912,8707894634869595381927),(1913,279808000370424893023302664236),(1914,14020097521899197530172),(1915,88520954478620),(1916,38387564200849228427763744),(1918,21104030009139818081447655068085469228),(1919,314473646385412920765866827801),(1921,132506252124320),(1922,9408924972660920434886),(1924,140203236171945),(1925,88521356574736),(1926,8523332621290513662121),(1927,1153054007100702879),(1928,141304357847136),(1929,1148541612185690272),(1930,88517128732700),(1931,1144018221348667420),(1932,103915996913831),(1933,981897982156111924),(1935,1085493419445690537),(1936,1085493417432424617),(1937,139103321792671),(1939,125906699329705),(1941,111225344864159681416372293),(1943,1153061707239112815),(1944,77380144848953015792959657),(1945,107599010140684363212816420),(1947,7261830582517546880699940540317702),(1948,9372026980363983642793),(1950,981897982155915292),(1952,71637415024765417651994760),(1954,8597088060841141239860),(1955,77380144857960215047700649),(1956,1153060605579886766),(1957,1564844),(1959,107603142224867673034735652),(1960,127006345150633),(1961,15235268774),(1962,124830114018639881152741463),(1963,98966046818356),(1964,75564874335436931207626906),(1965,1031434827734524040),(1966,1085478022457393287),(1969,15033688160),(1970,115457101795695841719599151),(1971,9372026980363983503529),(1972,9445872502353861918877),(1973,4169428084752130891808),(1974,886416151406108129200591118360),(1975,70126110063690805383889065),(1977,76775681952659249403863214),(1978,99135754550044025355288644),(1979,16644300920),(1980,76775645027646455489609894),(1981,279807698175895012607363776544),(1982,274855635860932423614562992156),(1983,12685058217),(1984,77077359874607716431634599),(1985,115458983561754692306001951),(1986,103670075013913113367658534),(1987,8412526014271543156788),(1988,140754200354985),(1990,8892375605650314879142),(1991,9445818456959310102673),(1993,614081130122143145027645145104),(1994,4605588466690957132324357187595762033691738116),(1995,70126184003803232857030790),(1996,77380661434356521609183406),(1997,1157562008867946598),(1998,35666890761360860283920409),(1999,98966718062644),(2000,1148555360644874399),(2002,108203546837467422882717769),(2003,38387453524891685071020111),(2004,77077839584549018143350918),(2006,309520979644560129890420490272),(2007,107600485893726007131431013),(2008,1630354),(2009,16912736380),(2010,1071984270166704297),(2011,1040457419346706568),(2012,125358352957637),(2013,314470925970277394523921989705),(2014,12987016787981905371153),(2015,141299123822758),(2016,13423026248),(2017,76775681952659250477670574),(2018,9371981909726180876393),(2019,262474421489161483201370275844),(2020,9482766000939929952343),(2023,1139547060065779832),(2024,9335169459981694722079),(2025,140750106263724),(2027,2576145827362085644327847054663753),(2029,1153060607593250976),(2031,140204712960191),(2032,9445881522749269909726),(2033,140204712886429),(2034,5192923328738999991462707684802720),(2035,127008962584740),(2036,11274723353),(2037,140754468200593),(2042,9150666049822886010953),(2043,1153025970829385897),(2044,9445872508951535886524),(2045,8412724196295184293984),(2046,11275280437),(2048,1148545463831855273),(2049,8412471985919958523928),(2050,8412526037911579992116),(2052,1139537714687156393),(2053,1044962122512343215),(2054,136352260620318),(2055,11946786982),(2057,139103724544169),(2058,139101040189609),(2059,109961364504713),(2060,981897982156275784),(2064,9445872508951535780017),(2068,1148545463832322223),(2069,14093884498194371297374),(2070,114852565098913881561800796),(2071,12987079847173117173777),(2074,8412471989218493407262),(2075,8486258962214796730392),(2076,8486529193585601749044),(2079,8486529178192438960152),(2080,1035953272043544681),(2081,124809201172684),(2082,810734254589788212),(2083,8855473082259047522356),(2085,77380587588826833874542796),(2087,140754603188431),(2089,9445872460014408704024),(2090,71637415128336662732808358),(2091,574473999819390235344433184800),(2092,9335183041156771029112),(2095,77380587593332631719608489),(2096,70126220964852521780977798)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743052 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x236442585090559 0x3c9c06b82db1066 0x6e428f88c51c96 0x1dc41d788d3117e) (w 0x4e404b83b709be 0x1fc23b8021093a 0x257c0dc8ece812f 0x4e6010870d058a)) (q (w 0x1b942b3840d12dd 0x84666877109be 0x1fc04b82c50272 0x3c8c3cf42ad88ee) (w 0x137c20689691096 0xb6e16281390ee2 0xb6c20681eb12b5 0x137c08282c5055a))) (q (q (w 0x11dc03f80970272 0x1d941f0818480ff 0x11dc24e8c9b030e 0x1fc46680211386) (w 0x2a2466a8214812f 0x4e636187050ff2 0xb144b183011c02 0x270c26f84770eca)) (q (w 0x1fe04b807f0042 0x273c666812b10dd 0x840b780a3093a 0x4ae18d8b62812f) (w 0x35f404b8731066d 0x8403f88c90146 0xa245b0409782de 0x5bc00580968147)))) (q (q (q (w 0xb9c251400b80fe 0x616724800a812f 0x57424e875d030d 0x31a2005c00b00fe) (w 0x1fa0c3c2f9187a 0x2e0c2800b2026 0x95a0c2c1d11db9 0x57408881050e62)) (q (w 0x84005807f2012 0x1d3c2b3416f82de 0x1fc01086e50222 0x5bc00584770ee2) (w 0x8426f840c8043 0x2e005816f08ee 0x212a010c6f31351 0x26a44f289f91f92))) (q (q (w 0x1d7c3b1870d14d6 0x9dc1b881a280ff 0x202c50041118016 0x3a0c08889f91096) (w 0x1bcc4e589e512d6 0x2c24e807f0042 0x44625f8d168043 0x842fe8d8b0bf5)) (q (w 0x5be27b884a8043 0x2c04005807f0ddd 0x2b1431e40218042 0x12441281a39432) (w 0x1b8c57e8541007e 0x1de43e24257870e 0x867248020855b 0x235400587b9011d))))) (q (q (q (q (w 0x362c00580211396 0x22c45718ba085b7 0x3a0c57e843b089e 0x23dc2d6805302f6) (w 0x272c4ec89510bfa 0x844c183870016 0x316216dcd8b05b6 0xb9e1808aff09ca)) (q (w 0x14c0bd8e8315f9 0x23dc22682e711aa 0x2c4e5895113f2 0x17ec3768983070e) (w 0x1fc01082db1292 0x362c4f240218016 0x17ec376407f8016 0x2c4f2807f05b7))) (q (q (w 0x17ec378407f8042 0x279403f82e78eb6 0x26a2010c00b0042 0x26a416d800b1b16) (w 0x26a417380210016 0x86724800b0042 0x25ac1b888bd0101 0x1fe005802102ba)) (q (w 0x2c03f891f011d 0x7645c88a0080ff 0x2ad453e8729104a 0x329c0b582310a82) (w 0x313c2978e831742 0x1134010815d0602 0x26a44e5807f13f2 0x18a419740818016)))) (q (q (q (w 0x109457b83090096 0x20a44158a19147a 0x81448b8541104a 0x17144f7898f169e) (w 0x23e0058e83089a 0x3ac5638e5120ad 0xc1428d8f4b03ae 0x22f45008241011e)) (q (w 0x840408ab711ee 0x11342ff895113b2 0x26a44e5807f13f2 0x1c34535407f8016) (w 0x20dc7ca40818016 0x15041b78827104a 0x2354029817b15f2 0x13dc18688f71c8e))) (q (q (w 0x27bc4c780810dc2 0x11344a889d90b8a 0x20600589cb13f2 0x20dc57b804b1f29) (w 0x263c41388251052 0x23e37085c513de 0x15040b880eb122d 0x23dc27b844d011e)) (q (w 0x5744fc89cb156e 0x204535800b13b2 0x26a44a880210e1a 0x126a040c07f0016) (w 0x1d8c040408f8e46 0x37541bf407f80fe 0x37415986c91806 0x1b246ca8bd88103)))))) (q (q (q (q (q (w 0xc2c3918a530936 0x81637880dd0102 0x1fc377875f00fd 0x2c9410a407f9c92) (w 0x1c1c3848cd10b36 0x19645b487410d7e 0xd3a16dc3250eae 0x113403d42e79582)) (q (w 0x177c7f4407b93d6 0x40440042f98de2 0x3762186c9b501f2 0x196c50e432f884e) (w 0xdc60f6834e866f 0x21f21bfc0f906c5 0x5ec26583af85d6 0x72414582e6876f))) (q (q (w 0xf861fc862685cf 0x213420a86b70941 0x10363b68f0e87f3 0x6cc5dd81af1de5) (w 0x20344088837108e 0x23cc35986f9094e 0x1b8c30a86d30e26 0x21ec41a8d2d070e)) (q (w 0x147e3498ecc88ef 0x2ec16b81470251 0x21e423c412982ca 0x35420a3c3df07ca) (w 0x1c0c0a3846d0f5a 0x62c2aa848909aa 0x5120a3c4d50ab2 0x12240f284bd05ae)))) (q (q (q (w 0x1c0c39584d50e06 0x5160a384d50ab2 0x51e31983050e5d 0x5163b2850d0289) (w 0x1c0c3b281290e55 0x18c4395412989aa 0x231c16289ba82cb 0x5942a684bc8317)) (q (w 0x135438187651c92 0x15e40e041298252 0x405c0b2c20103f6 0xd1428d81c90e4e) (w 0x13545518129060a 0x66c0ce87650e06 0x18408141299c92 0x72415f829d02ca))) (q (q (w 0xc1419d83450a36 0x4a4551872b0e4e 0x1d9438184d51c92 0x4a60cd818d028a) (w 0x39220a2c50f1d25 0x4a609487651892 0x3f9225ecc49189d 0x1cac3938a8f060a)) (q (w 0x5743b284df0042 0x13563b28c49097a 0xc040dd8f4b06a1 0x3a54516454d994e) (w 0x153426f8a9f0e4e 0x13563b2812909aa 0x1d94361885b0a35 0x22c413287c68acf))))) (q (q (q (q (w 0x27e47a581c706a6 0x23544f28a011352 0x1cbc2bb8e2d0c72 0x2c26f87ad0ace) (w 0x15340ae87010d82 0x41620e3c4d50eca 0x137c0108d551d2a 0x71c25e815d0016)) (q (w 0x863b28c4909aa 0x27e40ae884b13c9 0x2c3b287251502 0x10ca0e3ce4909be) (w 0x329c1808bff0afa 0x26a21a9c4df0eca 0x413c50081eb038e 0x4a43b2835309d6))) (q (q (w 0x25fa0e3c00b1aaa 0x1d94724868d189a 0x29547e881c7032a 0x355400580210a66) (w 0x22b4180813883d7 0x3f440e381eb1c02 0x2c26f8d5514aa 0x8601087650a66)) (q (w 0x4e624380e103c9 0x144c6ec80f91c09 0x25720e3c48709d6 0x71c46386af058a) (w 0x4a43b286af1772 0x71e6aa8e490042 0x62a0f2c2c5118d 0x844ae8d550042)))) (q (q (q (w 0x40547fb8c688043 0x1d940108301126a 0x3192010c4df1c92 0x1d941808361080e) (w 0x39fc07c813883d7 0x71c0108ed703d6 0x802010ce490eca 0x28dc2d1413980da)) (q (w 0xc5c7b241c78aca 0x3ac079853083d7 0x4a43b285591d2a 0x137c010819b1afe) (w 0x1be03781128043 0x4a625686c50b45 0xd4e213800f0749 0x1c6a1d2c3631dad))) (q (q (w 0x161a203c7170d4a 0x3b42219c37b0bda 0xe7c2cd44bd8b62 0x4041bf44d58cca) (w 0x11c414380ae86ff 0x7844ea856e850f 0x2e2c446888f106e 0x1b4c2b0860f0c8a)) (q (w 0x12dc27644df8c2a 0x49a25bc49b092e 0x3692093c70505ea 0x3752275cbc50076) (w 0xd9c256454d8d92 0x3304009456786ca 0x317a2bbc4bf0996 0xb545f345798892))))))) (q (q (q (q (q (q (w 0xd4411382151652 0xb56192833306aa 0x1a522bec29b0509 0x1a022c3c6fb0df2) (w 0x158423b45fd9de6 0x2b041a844778b56 0x2cc0814627832a 0x18c66968a9a8c53)) (q (w 0x19ae24185011409 0x3032206c18d0819 0x3a9a346c0e5193a 0x1a42f6837b019a) (w 0x1a4e005895c819b 0x2dba357c5e31c3d 0x3dd2379c387089a 0x19fc07446fd87ee))) (q (q (w 0x12fc203467f8c2a 0x1c9620d8a9a8e2f 0x2f6a394c2eb0025 0x16b426f475d89ba) (w 0x1d96527902a8b5b 0x9c23b8ce9f0b45 0x358438542ad855a 0x1e7607988228f2b)) (q (w 0x298c41486a51a79 0x16323cfc6d90a7a 0x21923dcc58f1a62 0x130468747bd9ffa) (w 0x1f4616288648f93 0x202e724876b14dd 0x382426c4e10935 0xb1c419485b89c2)))) (q (q (q (w 0x1434269855890df 0x1d861c3876090f3 0x66c444c2c51065 0x3982455c7590aba) (w 0xa5461c48ad81e6 0x14b62968566917b 0x15b2468c5df1819 0xe1454d456d875a)) (q (w 0x166c12d867091bb 0xb1c55a46718b3e 0xa545a682b29207 0x247e1628ab49227) (w 0xd8c6ec85470925 0x2cd22a3c36706ca 0xa547bf82bf06e2 0xc4c724854706e3))) (q (q (w 0x24d607f852c8a8f 0xfa41f185470e62 0x1ee63f387b88a8f 0x151c43280f31111) (w 0xf8c5cb89348a8f 0x24fc49ac73107d2 0xfa41ee83e30a8e 0x251e27785668a8f)) (q (w 0x1c5443d8a3d1416 0x1b3437b86d90a8e 0x205c5778935156a 0xd9c1b182df0602) (w 0x16ec5828c369293 0x12b24acc6750b4a 0xd9c1b2878109de 0x2ad44ac88170a8e))))) (q (q (q (q (w 0xd8c1f183dd126a 0xe961d2836907d2 0xda439b86f51dc9 0x2ad436c854706ce) (w 0x3fc4824547926a 0xe9475b854709fe 0xe961f483dd07c6 0x16942d78671105d)) (q (w 0xf8c1b283690cea 0xb1c79388028a8f 0xe2461b8c0f1066 0x252436c87310a8e) (w 0xf8c1ee8935156a 0x223c56183e906c6 0xb1445643a5874a 0x24d455a83a510ca))) (q (q (w 0xe961ee83e307d2 0x3e022a3cf7f1e4d 0xa547bf80830ff2 0xb1c162880310ca) (w 0xd9c1b48d61156a 0xe9440c80f31066 0xd541d38350874b 0x17a458243a78e8a)) (q (w 0x25262708492915b 0x13b406d82c11065 0x10c1ee83e90e1a 0xd8c1b38493092e) (w 0x25cc6b7881692e7 0x25cc1618ab492e7 0x25fe1b38c5492e7 0xf2c1e8806708f5)))) (q (q (q (w 0x13b406d88889307 0x260c2fa8ab50016 0x334c1b283630cea 0xf8c1f49019074a) (w 0x25fc4b9880307ba 0x1a041928f2e9113 0x354c44188190612 0x17b44028615080e)) (q (w 0x10ec2a2854f0b4a 0xbac03483cd07a2 0x205c00980e10daa 0x125c4448e3909c2) (w 0x40641b3836506c6 0x12fc4b98803053e 0xfa41ee83e312fe 0x22262f68b048a8b))) (q (q (w 0x260c24b806910b5 0x151441785e107a2 0xd941b1867512fe 0xf8c1f4901906ce) (w 0x25cc401829f07ba 0x260c2a784928a8b 0xd8c33a8a6f0796 0x40642fa836706ca)) (q (w 0x216e1ee83e307d2 0x12fc2658d090931 0x6a416f8b3492e7 0x287c30a8c51080e) (w 0x260c4448c369307 0x124c25f86e910d6 0x2c4ac88170d9a 0x19d442d8ab50dba)))))) (q (q (q (q (q (w 0x334c1b3836306d2 0xf8c1f49019074a 0x216e2a2886507ba 0xd9c1b18c0310dd) (w 0x216c2a288651006 0x22b467787949113 0x1b2c42d867506c6 0x40642a28865052a)) (q (w 0xd9c1ee83e307d2 0xfa4444893f06d2 0x1e5638683dd07c6 0x124c14a871d0ddd) (w 0x1e5440b800b127e 0x334c1b3836306d2 0xf741f183e9074a 0x200a2a2c54510ca))) (q (q (w 0x172c4178c371bfe 0xd8c1f485b10b7a 0x1c762a283dd07c6 0x1b8c50c8ac50bed) (w 0x1e562f58b048bef 0xf44c1851f186d 0x11345918afb104e 0x5ec6708f3c8a3f)) (q (w 0x205c4b9851f10b7 0xda40b788191872 0x20cc468882f070e 0xd8c1b3871d1806) (w 0xf8c1d28cd30a8a 0x147e14a83e907ba 0xf8c28f8b971d6d 0x200a28fc3e907ba)))) (q (q (q (w 0x6fa444c51f0086 0x2d441078c29038e 0x3cf46848e5b05ee 0x174433842f7852a) (w 0x432456c07f117a 0x2c8c06088310f42 0x205c27689730932 0xbdc098817b115a)) (q (w 0xeac1b283690cea 0x20cc28f880300a6 0x15141b183671806 0x222475b83a519a6) (w 0xbde1f483dd07c6 0x205c4b9885b1645 0x20643f98e311056 0x20bc1c3816f077a))) (q (q (w 0x222475b844d05ee 0xd8c601883300a6 0xf8c1d28cd306ce 0x1c742a283e907ba) (w 0x30da17bc51f1006 0x147e30986151b5e 0x1af40d982a30e25 0x3e944218837143e)) (q (w 0x1b8c30a86d50dee 0x358440c42a38ac2 0xe94669882f0546 0x21942a283e907c6) (w 0x1c343ca880505ee 0x19d41b4836307ba 0x3e243aa86708547 0xf8c1b282a30bbe))))) (q (q (q (q (w 0x2e0a151c67506d2 0x3b34277897b097e 0x206438087491a2a 0x19d46aa8eb71f76) (w 0x334c69a882f0b62 0xfa41ee83e3074a 0xa8e15188170a8a 0x1ca238ece391d6d)) (q (w 0x2b1475b84771292 0xd643228fa51dda 0xe94669836706c6 0x21941f483dd07c6) (w 0x11de2a285bd05ee 0x2bdc756803f0bed 0x21ec44086471066 0x13b43888a4501b6))) (q (q (w 0x20042498497097e 0x1acc1b3836306b2 0xdbc1b68483090a 0xe1c75b844d0c02) (w 0xf741f183a519a6 0x1a9c40b861507d2 0x1d4c2a286b70b7a 0x1e5440284771032)) (q (w 0xa8c40b867506d2 0x20ba151c3dd06c6 0x2062151c2a311a2 0x34d4417816f1c62) (w 0xf8c1d28cd30546 0x1c742a283e907ba 0xf8c1b183e90546 0x3924151c36707ba)))) (q (q (q (w 0x147c5778a2288ef 0x1fc36b88170dee 0x20bc33885d1100a 0x19d440c816f09ee) (w 0xd9c1b2836306d2 0xa8c17b88650756 0x3adc22683a519a6 0xfa41ee83e308ee)) (q (w 0x1f42151cd610a8a 0x124c24b84ed01be 0x334c005836706c6 0xfa41ee83e3074a) (w 0xbde41982a3156a 0x11de41982a3123d 0x19145d483b319e5 0x28f45628a190b8e))) (q (q (w 0x151436e8d8310d2 0x2ad400588170dee 0xf8c1d28cd30546 0x2a6a1d9c3e907ba) (w 0xb94176851f9c9a 0x34242e8c4cd098a 0x185408c84bf0932 0x20bc6ff8805205a)) (q (w 0x200437b84250766 0x171c1b3836306b2 0x21a451e886b143e 0x205c6c188710612) (w 0xe9466986dd0016 0x2ad41f483dd07c6 0x40a1d9c5450546 0xecc40c8f13031a)))))))) (q (q (q (q (q (q (q (w 0xe94401847710ca 0xa8c55a82c705ee 0x7442ff42f79066 0x3cf21d9c5a30b36) (w 0x11de25f84c51876 0x300c270872910c9 0x13c429c45f78926 0x17dc75b85ff889a)) (q (w 0xd8c37c84770e2a 0x21ac50f86cd06ce 0x205c6c18873105a 0xe9466986dd0016) (w 0x2ad41f483dd07c6 0x11de17b85450546 0x8ec10a81bb0f79 0xb4436586950e12))) (q (q (w 0x20bc3c485d50526 0x3a41c3849f034e 0x3b1458285850fc2 0x184c30d881909ea) (w 0x1c441f58539186e 0xda433a902d0e2a 0xd9c1b183591002 0x287c43485c70d9a)) (q (w 0x21cc41687f510d6 0x1b7400588171b06 0xf741f183a519a6 0x11dc1518ab507d2) (w 0x12620d3c545089a 0x12fc2658f3d01b6 0x205c1b38363034e 0xf8c1d28cd30016)))) (q (q (q (w 0xa8c55a83e907ba 0x1ca438a41a785ee 0x21944bf84bf09c2 0xd8c0d38eb71806) (w 0x21ac50f86cd06ce 0x1b7400588171b06 0xf741f183a519a6 0x15141518ab507d2)) (q (w 0x34a427641a785ee 0x3ff406081f90932 0x2c142c281a90552 0x101c3098615186e) (w 0xda433a801305d6 0x1e1c366836706c6 0x360c4358a1f10ea 0x334c36e800b102e))) (q (q (w 0xfa41ee83e3074a 0xbdc2a282a3156a 0x20ba149c1a70d6a 0x3a41c38ffd0baa) (w 0x30dc7628b050fc2 0x19d420386150c36 0xd8c1ac880106d2 0x1fd44358a1f0b8e)) (q (w 0x21cc416844d0a72 0x1b7400588171b06 0xe9466982a3156a 0x15141f483dd07c6) (w 0x994195834c85a3 0xb4416f870f0d0e 0x14e40b584f9120a 0x20b42e3844d0a86))))) (q (q (q (q (w 0x360c438830910e6 0x1bdc40c85450dba 0x2ad40058817034e 0xf8c1d28cd30546) (w 0x3ada168c3e907ba 0xa4c06d82d1109a 0xfa41ee83e306c6 0x300c432429385ee)) (q (w 0xbdc1b383630526 0xd8c1b38b0b0527 0x1d64648847885a3 0xc9475b819b1156) (w 0x36c0098ffd0996 0x12fc559886505a2 0x69c37b88190526 0x2ad4005881705ee))) (q (q (w 0x334c2a283ab0546 0xf8c1ee8367074a 0x69e33a83e906c6 0x2cf2149c5131679) (w 0x1acc25342a38a1a 0x119c1e742d18d52 0xf2c7408b0485ef 0x1a541768712874b)) (q (w 0xdc04144778f86 0x39343e14479852a 0x46224fc2e505da 0x1bdc5348ec10ba2) (w 0x28f44358a1f0c2a 0x144e438830910d2 0x151607280ef1045 0x22d2045c05b0115)))) (q (q (q (w 0x125a2c2cd4d1bbe 0xae42e8cdd5163e 0x19c62e186e88bef 0x1c3e361871f0565) (w 0x6e454983010101 0xd423f84388e3b 0x3c3368cbd01c6 0x218c1e483c109ae)) (q (w 0x8143968c4b0a9a 0x824185823116a2 0x1bc46f08d950af6 0x1c74377870f0eb6) (w 0x284c2c240e39aaa 0x273c4ee86151e66 0x154c1b5857b13fa 0x300c2fb85a50bde))) (q (q (w 0x2fa436486f114a6 0x38c50181a91abe 0x2062071c6ef12aa 0x1bc2102c48b1b32) (w 0x81460183c19b2a 0x38e071822d0dde 0x20408983490ddd 0x6e437885f503f2)) (q (w 0x2064b78a9701c6 0x1fd4071c0890c79 0x20d441e8a19158a 0x7e61c386e30ac2) (w 0x1b4c1b5808f1405 0x295a047c56f0ae2 0x26fc0fc808f0c2a 0x265c36484870566)))))) (q (q (q (q (q (w 0x8c67886ef0ac2 0x27f44d689871032 0x7742d285f10bea 0x1bc469a89e913ba) (w 0x1b8c1c380e2811f 0x7744cb8101137e 0x2b143fa80230ac2 0x15bc41a883d1432)) (q (w 0x26b452b86d30c2a 0x1bc42f885f513fa 0x34d44f485610352 0x35c40c86ef1aca) (w 0x6e44ee81a9011e 0xfc37181a2811f 0x132c47d40e38092 0x2dec53582ff1976))) (q (q (w 0x23c4b741a39402 0x23e500808111b2 0x244a0d1c1a90345 0x68c4ee813f1852) (w 0xabc43189ad0556 0x273a0d1ca010dde 0x25540d181f98086 0x8160bd8f168347)) (q (w 0x8141e4cb97139d 0x68e46c8a010346 0xafa102c04312a9 0xf6c293816904b2) (w 0xd2417f8db9096e 0x3e7448d8b4d067a 0x12fc39189bf0dc6 0x1204243848b0912)))) (q (q (q (w 0x273c46c84970936 0xabc15582050782 0x28040d189e9045a 0xcda0d1ca010dde) (w 0x32e470b4205873e 0x29ac63386150996 0x4040dd89bf13ba 0x23ec2d28db71e96)) (q (w 0x3384378881913fa 0x6a454e86ef1a0e 0x20404781a311b2 0x25540fc8a0112de) (w 0xdec7104081811e 0x2bc21680a4811f 0x2b020fcc1930347 0x3fa446c422d84f2))) (q (q (w 0x23e0478d4884b3 0x1bca12ccadb04b1 0x10f45b7427989f2 0x60c3b942ab89ea) (w 0xcde01c83d0855f 0x1341188ecd0381 0xa7c500870d14d6 0x16f473d434984b2)) (q (w 0x396453a89dd0abe 0x177c4138381106e 0x9e44f4854116de 0x23640ba86d509f2) (w 0x2c2441e43c1889a 0x18545b881b309de 0x27a406a89dd1032 0x1bc469a85d10bd6))))) (q (q (q (q (w 0x11341e089bf090e 0x27f40ba8a93135a 0x1bbc3b58769139e 0x1b5448d88d90352) (w 0x96450083491406 0x3a3c4ee434995b6 0x1da426589fd1976 0x1bbc46c816d14ae)) (q (w 0x23ec1e48a93135a 0x2b6c2e4891b0692 0x6a4500808104b2 0x166c21a84ac8103) (w 0xd261cf8bac84b3 0x176c0e9802f0401 0xf2626e8e228783 0x10d672b87b5107d))) (q (q (w 0xafc54e81cf1031 0x6d47a582951efe 0xb1c162895512de 0x35e414d8f508873) (w 0x2ec0a744ad83a2 0x10e4040414f8166 0x10e62458d128103 0x12de36684cb1a7d)) (q (w 0x2060408adb11b1 0xdd225bc17d096d 0xa2c0fe437587de 0x15c626c849487df) (w 0xd922c2c0db1099 0x34d472440b7816e 0x17be52486ee8b93 0x121c53d45f78a66)))) (q (q (q (w 0xf6c1f284ec8c7b 0x1c3e27b8cfc8cdb 0x12d421484031e35 0x1c7e2698f1a8e3b) (w 0x1c8e235845f1e35 0x2572130c2610135 0x299c3a047299bb2 0x1e5626e8f1a8e93)) (q (w 0x21920ccc1991f1d 0x852073c0f101ce 0x35bc4b640f184be 0x1ef607f89008f6b) (w 0x1f4622e84691e35 0x40441ec0f910c9 0x157428687d0907f 0x2f8c3ca450d8ab2))) (q (q (w 0x143628684d30a1a 0x1f44269846f0f01 0x11be24e869312da 0x1a8434f823501e1) (w 0x100423740f185a6 0xd5c18980f108da 0x2e5c4b5828b06aa 0x293c51540f19c92)) (q (w 0x1b344b186df08df 0x213624e869312da 0x5a401a842d0131 0x2ecc27785091202) (w 0x9d41448a8905ae 0x10ec1aa835104ca 0x287c56487148133 0x156c277902b111a))))))) (q (q (q (q (q (q (w 0xc4c1a8809905be 0x25a45189047109a 0x1bdc4b186df01e2 0x1274349896d0d9a) (w 0x2667248b9712d6 0x258c4b490470049 0x1274349896d0d9a 0x33a409b40f18a12)) (q (w 0x287c389871105be 0x40ac44a888d0f56 0x3cc47a386130c86 0x21fc4ad80f10516) (w 0x63447089010a12 0x258c7248099032a 0x1a4c4b686cd0dee 0x2665cb896b093a))) (q (q (w 0x26542af837b0749 0x7142c9858f0702 0x155c21d86851916 0x13bc51886f70dbe) (w 0x25a44b689630c1e 0x46456f8961097e 0xc24562886b143e 0x141c3fd87b110e2)) (q (w 0x28f474b89650c1e 0x1ba4108895710d2 0x28c44b489630dbe 0x25b437b86cd208e) (w 0x15fa078c49d0d26 0x2584122837b0abe 0x184c30a869512b6 0x99444f86830f8e)))) (q (q (q (w 0xb7c167834d0146 0x3ac45f86b901e2 0x14242838901031a 0x3a5c39a860f0626) (w 0x21c45628a3d0612 0x255c0ee86e910d2 0x1b3437b89630dbe 0x25a424e869312da)) (q (w 0x2643b690471462 0x2667248b9712d6 0x2b1441c856d1499 0x3c62b0887b1102) (w 0x24045b880f71269 0x13bc27b84ff12ba 0x3de4b58b9712be 0x28f45bf8c6112c1))) (q (q (w 0xfac4138825143e 0xb5e37087b50dee 0xdbc02485bd077d 0x2bdc630800512c2) (w 0x20a450c8a3d084a 0x1bdc4b28957104a 0x130426386e1089a 0xf5a002c7b505ae)) (q (w 0x17ac4b189610c2a 0x3dc37885a50bbe 0x25a422687b50dee 0x25ac5cb895f1c7e) (w 0xe966b0896e81ef 0x2fba07bc96b01ee 0x316c10d8ac103ae 0x1cdc3218319059a))))) (q (q (q (q (w 0xc8c37086f71176 0x2bdc0258096859b 0x2234447883715e2 0x258459d8b8d059a) (w 0x172c37b896512ae 0x23840b789630dc2 0x1da44b482d70996 0x9a166c9010f6a)) (q (w 0x1a041a6836b0c26 0x2bdc184826518a6 0x190c44788911766 0xb3409f8c610aca) (w 0x5d43ea89010646 0x15043dd889f02d6 0x14c002893d1a9e 0x1bdc4b28957117e))) (q (q (w 0x1b84226893b0b96 0x1304263816f12c6 0x1bbc3b4896905ae 0x2e5c4af8d6112de) (w 0x1ef2002c1e90f6a 0x113437b89631dfe 0x40449a402792d2 0x132c55388e101aa)) (q (w 0x2cec3698a23097e 0x22fc013885f12c2 0x1bdc002895d01ce 0x11343da8d6112de) (w 0x257c377876912d2 0x3fc4ae4005972e 0x9e27f890109ee 0x3dc6b0896f000a)))) (q (q (q (w 0x164b58b9712be 0x2a1a07bc6df09bd 0x169c652413f9956 0x25a407b893a859b) (w 0x353454989630b4a 0x25843da88630de2 0x25ac002895b1506 0x256c405895f004e)) (q (w 0x25ac1d2896b000a 0x1c6c2c38714800b 0x9e16f8ac10476 0x1c3a07bc57d069d) (w 0x9ec56042d785be 0xe96595818317c2 0x9ae2e5826b0d0d 0x8b65e9822d188d))) (q (q (w 0x137e13d851b2041 0x2cc24a84b916e5 0x3b7a2b6c565090e 0x3c6c1be857d8c5a) (w 0x3b0c432856d040a 0x171c2b2893b12d2 0x16944ad84010b9a 0xe6438e83ca840b)) (q (w 0x1847ab45879012 0xe6c41e45cb87a2 0x24ec1bd8e850b96 0xbbc2c389630b6e) (w 0x8162d2820506f6 0xe661cc837f1e19 0x3c6c49680f907d1 0x20241cc84650852)))))) (q (q (q (q (q (w 0x310c5e69039200a 0x4044324205840a 0x39c07043998ada 0x34c16388be8737) (w 0x15fc2ea893b0736 0x375424984e70816 0x121c1cc8f1b06fa 0x39c58043998aca)) (q (w 0xe641cf82590baa 0x9662b284870dca 0x3b7c2c1862f0379 0x9821ccc5cf0aca) (w 0xfc3ba4261886e 0x171c4b4439b8092 0x3b4480439f92b6 0x1c74197869281db))) (q (q (w 0x13ac1d144378fd6 0x11d42008c43178a 0x1f4422b839e89d7 0xe7e20184d31e36) (w 0x100c78d842b1ab9 0x10044ad85cd1276 0x24e4412456d9886 0x13ac4b784f70a72)) (q (w 0x173449d856d07ca 0x12fc21d895b0802 0xe7c4af85a50806 0x2c12275c20512ba) (w 0x16945e6837b0aca 0x24e416d896e8adb 0x5f42a188250b4a 0x100c2b68471113e)))) (q (q (q (w 0x12fc26c88e109d6 0xe7c4af84370876 0xe622c3c20512ba 0x15b42c3900506f6) (w 0xe6627584370806 0x13dc45d858b16dd 0x24ec7908cdb12de 0x150c4128a3d0b6e)) (q (w 0x8144ae895f06f6 0x411c238889f02fa 0x23841cc89632072 0x1c7425f843b09b2) (w 0xe7c4af843712da 0x15b4823439989d6 0x13ac1cc8f1b08b2 0x22fa1ccc4370806))) (q (q (w 0x5fc1cfc9011f3e 0x257c44f8ce51b46 0x10ec78d845708b6 0x25b43668403097e) (w 0x257436e8399086e 0x3e1a275c71d1012 0x190c09f86811a92 0x13dc4b7832b0e8e)) (q (w 0x22fc41683090a72 0x5ec480887310e2 0x23846728da30dd2 0x134c26c84b912be) (w 0x257436e84eb0912 0x1c7425f843b1012 0x10dc4b683990d9a 0x34146ec413f92d2))))) (q (q (q (q (w 0x4fc201871d09d7 0x121c1a4871e8adb 0x2c021a4c4030ada 0x25bc28989610baa) (w 0x255c3628a2f0b36 0x25a437486e512ca 0x43406084970d9a 0x5e402787cf06d6)) (q (w 0x1c8c2158427113e 0x138426988e11e36 0x1e84201871d0a9e 0x1ba443987f510ea) (w 0xe641a4895d0dba 0x10dc4b686cd12d2 0x15b609f895b117e 0x9c1958b770435))) (q (q (w 0x1044215866d12de 0x257c23a847d07d6 0x21cc50f882d0ada 0x257436e86e910d6) (w 0x1c7425f89570692 0x25a41cc86cd0806 0x4fc4ad843712da 0x364412c89608693)) (q (w 0x5d46d1854312ba 0x1b3425f843b12be 0x10dc4b689690732 0x9661a48901117e) (w 0x1b9409481d11601 0x30c75689608253 0x4343f88d5d018e 0x23843d08a190fea)))) (q (q (q (w 0x21d443488731c92 0x257436e86e909c2 0x227c02781730252 0x1044215842708be) (w 0x1c7421d896512ae 0x10dc4b683990d9a 0x240409f895b117e 0x96438f82590692)) (q (w 0x100c38f40c38806 0x9a41368630818f 0x1a1c35886f90df6 0x287c41b8615205a) (w 0x4a6438830910d6 0x255c0948d5d12c1 0x10ac208843b12ca 0x1e6a094c45f113e))) (q (q (w 0x392409486e90dba 0xe6436684bf018e 0x256c21b896d12d2 0x3282063c0c3027e) (w 0x257c25f843b1b46 0x1b341cc80c3018e 0x3414394843712da 0x4fc201871d018e)) (q (w 0x31e26987d08187 0x1d5c6b841298186 0x5ec07988be827f 0x3c6a0b9c4d911c2) (w 0x1b646728173065e 0x100c38e84bf0876 0x4a44af83990d9a 0xcba0b9c43712da))))))))) (q (q (q (q (q (q (q (q (w 0x12e409f42598e3a 0x25bc12c8f1b04db 0x30c201871d02e6 0x9b430384ec82e7) (w 0x20b429c84f712de 0x368c374890110e6 0x10ec0b9895d0dba 0x1b34201871d097e)) (q (w 0x4a44af80c30732 0x3c6a061c43712da 0x238422d812989b2 0x33947de817b113e) (w 0x22fc20184bf0876 0x1ba4439882d01ce 0x25b4366839912d2 0x30c4b186db086e))) (q (q (w 0x257c22b871e82e7 0x33920b9c40302e6 0x11b444f895f02fe 0x39c45f817308e2) (w 0x25b436684bf0876 0x258c36d8399086e 0x118409440e78186 0x5ec0bf88e1113e)) (q (w 0x258c36d8ce50806 0x25b436683990186 0x4a625f843b086e 0x1364470817101d9) (w 0x339420184611e36 0xe6406189630db6 0x10ec21b896d0d9a 0x5ce09488bf097e)))) (q (q (q (w 0x5cc44f817701d9 0x10ec6728129117e 0x10dc4b686cd097e 0x30c4b186db0732) (w 0x153c2a8850c81db 0x285a076c0ed12be 0xc4c4b34129945e 0x28c451582df0d0a)) (q (w 0x10ac094896f15be 0x15442698f1b06a6 0x1c7425f843b0a9e 0x21a451e83990806) (w 0x25a46c188710612 0x1b6c073895b01da 0x10dc4b680c312c6 0x3b4201871d09d6))) (q (q (w 0x86c44f40e781ce 0x48407588bf02fe 0x2404013832b02d2 0x368c208842d02d6) (w 0x13644af8f1b19ca 0x12fc21d895709c2 0x39c4ae84030e3a 0xe64374886b143e)) (q (w 0x1b6c21b896d0d9a 0xe7a013c0c312c6 0x12fc6728da302f6 0x25b44b186db0d9a) (w 0x380c78d40ed91c2 0x3b44af854f09a6 0x10dc201843b064a 0xe64073895d0186))))) (q (q (q (q (w 0x1a3c1aa4027804e 0x240419587570e8a 0x257c6728da302d6 0x10ec0138969018e) (w 0x25b4366871d097e 0x30c4b186db086e 0x9e1cc80e712ba 0x186c34282691d51)) (q (w 0x28c4644889f1752 0x31c470872312d2 0xd1c4af84e109a6 0x20b41848a690446) (w 0x21cc4388a1f147a 0x2b7c374886b10d2 0x2574013896f0dee 0x30c4b186db01ce))) (q (q (w 0x10dc4b686cd0732 0x12fc21d896512ae 0x8041129000804f 0x24e40e88e2912de) (w 0x31e01380048187 0x315a073c76309bd 0x5c43cf40ed9fbe 0x1d3c7f0412989fe)) (q (w 0x86e2f68e4882e7 0x1502076c74f01d9 0x69a111c4ff02ea 0x1a4a12cc10101f2) (w 0x1c343da896b107e 0x9b6329873684d3 0x40aa195c74b1a45 0x287c51e87111efa)))) (q (q (q (w 0x2b7c4358869059e 0x1b6437b86e90f02 0x190c1898fb4865f 0x209451e902b1416) (w 0x175476143498db2 0x31c2ac43538aca 0x1d8c51940c78ab6 0x3a942b989608733)) (q (w 0x354647801b073f 0x3f1c0208865021a 0x73c0e88963020e 0x256c25f84a312ca) (w 0x33c00e839e8037 0x6a4432810d01aa 0x2b640fe803d00c2 0x1fec2f987930036))) (q (q (w 0x39a420984bf12b6 0x128c2a0853d1d5e 0x1e8441b8a19105a 0x21cc24086b7090a) (w 0x2ba443a886b10d2 0xa2c4b289570dd2 0x257c09880050dba 0xd0c350401b97aa)) (q (w 0x3a9481c90551ea2 0x219414e848b01aa 0x10ec25f895b00c2 0x142a0853d1cd2) (w 0x24045ea895f02d6 0x169414582010306 0x24e4192896e803b 0x35475290391ea2)))))) (q (q (q (q (q (w 0x25742d2829d0916 0x310a067c865040a 0x1694067840120c2 0x358c06140cf840a) (w 0x411c0308ad88187 0x25742d280c30802 0x24b4621439f840a 0x33c1cf8427a072)) (q (w 0x1841cb825c819f 0x109c0618401073f 0x30e102895d0b4a 0x1a6c750865f12dd) (w 0x411c309858b0516 0x1acc3db8a2512c6 0x12a427c8f9d0702 0x5ac36681831202))) (q (q (w 0x1002213c6dd0b4a 0x109c45f8dcd20c2 0x816102895d0b4a 0x40e45e68dbf1885) (w 0x136478d80c3040a 0x33c25f802709ce 0x385c4128a19147a 0x30e1bd8ab8804f)) (q (w 0x3e44ae8027097e 0x9e134896d10ca 0x25bc27f83490039 0x240481c8bcd05b6) (w 0x16940ca895f0306 0xcfc2569046803b 0x9c030820115b2 0x24040ca895f003a)))) (q (q (q (w 0x9a44b685a50306 0x12fc3098a24803b 0x2cc1bd8ea50afe 0x25bc36086f509fe) (w 0x48c3ab82dd1d92 0x3d2c10a829d05ce 0x9a44b681b710ca 0x9e0e48ac1039e)) (q (w 0x52435f8f4b1eb1 0x35475283e71e42 0xa74560837b0916 0x40e4823802710ca) (w 0x740e781c903a2 0x257c0c1890102d6 0x4e200ec5a5032a 0x25a4145851906a6))) (q (q (w 0x100462185c703a2 0x1694373801d12b6 0x22fc3728b01013a 0x21cc5f68968804f) (w 0x1b3444e86e90036 0x1a4c36e84f912da 0x1db410640cf92ba 0x13fc6c94123851e)) (q (w 0x1b9400241498db2 0x8160bd832e800b 0x14f2106c4ff1bdd 0x1ba4439882d040a) (w 0xc62102c6d90d9a 0x1cdc690824d16d6 0x9a63f487d90dee 0x38216ec4cb0409))))) (q (q (q (q (w 0x2b041a642e7801a 0xd4e3668ef4867f 0x54603c80f902a1 0x1e521f3c39b0ff5) (w 0x1b541d7442789a6 0x249a1d7c6f70996 0x1a0442c8837143e 0xafa215c6150b7a)) (q (w 0xfe2216c7470d86 0x89c12943f98826 0x1b74374425385a6 0x22e233808a8827) (w 0x15ac1f087e306e9 0x1c2110c01f0442 0x170437440718b12 0xf8636987c886eb))) (q (q (w 0x27da1b9c01706e5 0xb6454e4437873a 0xa542b2848b0d96 0x8d406b82b688c3) (w 0x75c10a81bb0b02 0x119e23082950aca 0x6ec2c08235056d 0x2c5c3818010856f)) (q (w 0x11f468d8ba688fb 0x3e405f83a30d96 0x2cc15b82152052 0x119c2cf859d0862) (w 0xa542b2800d08c2 0x2fe32d8eaa801b 0x21ba15bc3630b05 0x205c55a85cd17fa)))) (q (q (q (w 0xd8c31586890dda 0x200c40386590102 0x76415b83671cb2 0xa5400680bf0b3e) (w 0x7641b1857f0aca 0x342b280bf0b3e 0x166c0ec8364817f 0xe8e00685650b3a)) (q (w 0x167a230c1a71035 0x159423081d90072 0x1a2c1e54467801a 0x10dc1bd83650afe) (w 0x15941d18467017e 0x1bb448140bf801a 0x15fc2cd88330d12 0xd8c4018365181e))) (q (q (w 0x3415b84610372 0x27da006c565017e 0x2fc00682b78742 0xc8c081400d8aca) (w 0x2fe14a82bf0072 0x234a1d1c0e51f61 0xc845a64467858e 0xa5405f8a9d057e)) (q (w 0x2fe00685990746 0xe841d1c0f906c9 0x30a40e340bf817e 0x2a745a882d9042a) (w 0x2dd406b80bf052a 0x6ec31d41c78aca 0x119e23389f88743 0x11f67a58b4d1605))))))) (q (q (q (q (q (q (w 0x76460c85a304be 0x173c14a856508c2 0x360e380bf001a 0x15fa05fc31f1785) (w 0xe423041c786fa 0x124c26c82e684bf 0x1c2a26fc489092e 0x20ca275cbcb041e)) (q (w 0x11941ea450d81ae 0xb3c640454f86ee 0x25a4492896c8aa3 0xf7c293456b92c2) (w 0xa640d3452787b6 0xeb43b8456d8566 0x1adc2af84a70702 0x21ac41b85750ade))) (q (q (w 0x21c418488691432 0x1fdc7178a4c875b 0x3448744a78db6 0x286475484a28aeb) (w 0x36c41268d208b03 0x134c26e893e8b0f 0x48609081688b33 0x15122e5c74f209d)) (q (w 0x37c82245cf81e6 0x143606e850c8bbf 0x31ba303c2fd0ff1 0x1db44c6463189ba) (w 0x51638381448c77 0x49a329c6d51349 0x12341514127863a 0xc76190847c8547)))) (q (q (q (w 0x239223ec7631ff1 0x16ec1c4448d9bf2 0x196e36786708713 0x1e422a8c6030aa1) (w 0x193c7d346038c0a 0x19c61048f6e8cbf 0xfe2025c5c50095 0xe0c15543f98dc6)) (q (w 0x1a0e1af89988557 0x34ba344c76320bd 0xfc440f468b89f2 0xede36a83b68d1f) (w 0x2cda078c5ab01e1 0x16ec28946e78dc2 0x38e02980e28a27 0x19fa385c6e11ea9))) (q (q (w 0xd7c04b467d8cfa 0x9a63048268812f 0xd7e48785a91219 0xc6c7a58a891d15) (w 0x2402304c1d1030a 0xa747a8467f9d42 0xa2c82a86a08e37 0x310c5e6846d0eda)) (q (w 0x348238ece490b4a 0x2e41f7471f8c96 0x15946d381b91d36 0x1c8e7a58f508173) (w 0x252a2bec3790af9 0x2452140c62f0502 0x29a23a5c9070b8e 0x1b3434a8477099e))))) (q (q (q (q (w 0x1e0c40e83d90dee 0x1be4257871488ef 0x1e4637b8b7e8ee3 0x93433c84170c05) (w 0x1e0481585390ca2 0x1e603c808a8cf3 0x40aa045c0d51bf5 0x40aa20dc41b083a)) (q (w 0x85220ac417082a 0x105e363829b1e3e 0x19603280dd0225 0x114c0bb84f91aed) (w 0x13c45941138dba 0x122426987ac8f27 0x3a6c54481fc8f2b 0x3ce4256479b8372))) (q (q (w 0xbde1bc82f6895b 0x89c3a48e6f0521 0x89e192835506a2 0xa464f3816f1355) (w 0x254a3a4c7571945 0x36ea3cfc8d7058e 0x1ed62b28fe706f6 0x1ef61bc8f410afd)) (q (w 0x372a3e3c80f1669 0x13dc5ae47c98702 0x36f429e47d9870e 0xe3e0e8838e8fc7) (w 0xd4a3f5c5f31c91 0x287c41b8623043e 0x2b7c099832e8fef 0x2b0c26084b30a7a)))) (q (q (q (w 0x4ce27b8873105a 0xd52259c4f70b0d 0x1b6c37447f98312 0x33ca401c963208e) (w 0x20266ac88691432 0x190c518839d18e1 0x140f48b009017 0x18463708610901f)) (q (w 0x1b0428b8a7b1e35 0x1d640a287410e8a 0x20fc4ae481b864a 0x207e1c18cb6903b) (w 0x2bf23c2c6b30f09 0x2c8241ec43d0706 0x2092426c4f10906 0x1b4c605485b81c6))) (q (q (w 0x222607d886490df 0x39c2455c90101ea 0x9b40af844d0052 0x1e8c3f38853023a) (w 0x88c1ec87fb0fd2 0x20b427184a91966 0x21cc3d58a19147a 0x47627b887510d2)) (q (w 0x1b1c14e8c070205 0x2c042d28f51071e 0x56c18a811d0dd2 0x1b642c483131156) (w 0x25ac37b86cd093a 0x13044b28957000a 0x5744b684cb098e 0xec415d411d820a)))))) (q (q (q (q (q (w 0x58c25484190052 0x2bc441685411156 0x225444788930f56 0x131c08e87370f02) (w 0x1bdc36c85890982 0x4140ae896d09ee 0xa64b2800512d6 0x14f42d283491601)) (q (w 0x25b44b28029040a 0x144b5810502ba 0x1c6c580402989ee 0x47619180051112) (w 0x1b3453485510e29 0x47448041638dee 0x25bc082802902ea 0x1db40c68a8e8053))) (q (q (w 0x1c8c7c68416823b 0xfbc38e81b70aca 0x25ac36686d90dd2 0xaee0e885db000a) (w 0x190c750840d1201 0x28640e885db1452 0x25b415d8869147a 0x24021a4c10502ba)) (q (w 0x28f41a4840d1f06 0x25b40e882bb10d2 0x39244b4810502ba 0x301c74e42bb92be) (w 0xd262b285d5095a 0xc4c1918c1b1201 0x65473f8fbf069a 0x46428982df11c2)))) (q (q (q (w 0x255c4b2834912c2 0x25ac37b849d0db2 0x287c33a896f000a 0x7444348a3d10d6) (w 0x1b646c183ab12be 0xaec082815d12da 0x144b5896f0052 0xd26014895f1c92)) (q (w 0x10dc2758b7510c9 0x15946ae8e590f2a 0x202c33f43b18bc2 0x28f450c85e101f6) (w 0xec45e686e910d2 0x257c1a4895b101e 0x1b3401482bb0cea 0x4140ae896d0db2))) (q (q (w 0x1066002896b12de 0x24042b585091ba5 0x219424d80f506d6 0x238427084190bbe) (w 0x1ba443485131432 0x203c1d88961179a 0xaec33a834912b6 0x25b4366802912be)) (q (w 0x1b644ab896502ba 0x414002896b12de 0x7a445f4029903a 0x6dc34640298052) (w 0x7dc03642bb8baa 0x7f47db827f0456 0xe480081b70576 0x1b60e88e590baa))))) (q (q (q (q (w 0x7de0e8827d03f5 0x9fe432829d0105 0x7440fb82bb805e 0x18544b641f78052) (w 0x257434986dd075a 0x2574209800512d6 0x2ec414e88650202 0x6a415d832d12d2)) (q (w 0x30fc4b081d103ee 0xa40368c4312b6 0x1d1a0fbc00512d6 0x85452586670956) (w 0x3d4436186c70536 0x74401481f7063e 0x7dc496827e83ef 0xa60e8802900da))) (q (q (w 0x304a036c7590289 0xa458041f78996 0x102c5824029800a 0x7a4014427f8afe) (w 0xaee21e85408053 0xcb61c089950e51 0x1c421a4c6db1011 0xeb6263853907e6)) (q (w 0x73c0e484110135 0x19c1468455015a 0x26e33a843b013a 0x177c081848b1d49) (w 0x2b040e48ad9005e 0xdec7908f4b069a 0x26c44f801b2072 0x56c4ab89650516)))) (q (q (q (w 0x258c45f887f12b6 0x1a4c4b686cd0052 0x6e002896b093a 0x97416f811912c1) (w 0xa240338381190a 0x227c3598a1f16ba 0x44c574886b10d2 0x6c4b490471006)) (q (w 0x22747578b010a66 0x150421d84bf0db6 0x258c43f895b02ea 0x238436684f90052) (w 0x7a445f8e170996 0x25ac24e869312da 0x74067401b800a 0x238400d8193113e))) (q (q (w 0x385c43f84cb12b6 0x7a445f8b0102ea 0x1b3427c802912c6 0x25ac24e869312da) (w 0x9c0cf401b800a 0x7644f800512d6 0x24ec81c849d0199 0x25ac01489630b6e)) (q (w 0x19c12e4027800a 0x363c4b7409b88e2 0x162c04d88bb003a 0x24ec01384a90702) (w 0x1ba44ad85b72072 0x28f456188031ab2 0x6c41288291432 0x1274349896d0d9a)))))))) (q (q (q (q (q (w 0x14cc01489630db6 0x20740ad800512d6 0x37f4081401b9156 0xafc41f8c4d006e) (w 0x1ea420b840d0c76 0x10041408f4b069e 0x1db473f828b0b4a 0x16dc49d90390042)) (q (w 0x144b5802912c6 0x1fdc18a8580803b 0x20dc6968a3d1836 0x15845ce824910d6) (w 0x35644348ac51596 0x2112013c6cd0db6 0x9c4b7809b864a 0x2e7456586430386))) (q (q (w 0x35642b08869158a 0x179c4ad899512c2 0x1b6c4ab89650be6 0x25b4366802912c6) (w 0x25ac00e876d0042 0x257c2068901000a 0x1acc3ee40278036 0x184c11a871319b6)) (q (w 0xb7c50f8a190d42 0x32a443588690fa2 0x2644b786e9028a 0x258c36d828b004e) (w 0x844b686cd0052 0x257c00e876d12d6 0x257c72480050036 0x20a00ec81d0036)))) (q (q (q (w 0x190c36185930386 0xc943a28e93065a 0x411c3748869158a 0xa44b186db003a) (w 0x257c010896d0d9a 0x9e002896b0036 0x28c44ae89950a6d 0x411c3748869107e)) (q (w 0xa44b186db003a 0x257c010896d0d9a 0x276002896b0036 0x14544ae89950945) (w 0x1d6401340cd89de 0x286404e896f019a 0x258c36d86e910d2 0x257c010896d0d9a))) (q (q (w 0xa400e90470036 0x89a013c00512d6 0x2763ac82f3045a 0x3c6c21384631421) (w 0x31e3ac80c70a2e 0x33678d84271be5 0x25ac36d82cb1249 0xa44b18561000a)) (q (w 0x1eb44b0802112da 0x25a400d895f004e 0x3c5406640cf803a 0x9428984ef0a12) (w 0x2642f689610dd2 0x39dc337881b12de 0x258c36d895712ca 0x25a4010896d0d9a))))) (q (q (q (q (w 0x25ac014801d208e 0x20fc4ae8027000a 0x109c06784890d92 0x96407801b12be) (w 0x155c4b784ef0c1d 0x25b40148963018e 0xf9400e89690042 0x257c013802508ae)) (q (w 0x1d644b740cd8036 0x129427785090aaa 0x1204066818d1202 0x9c0128457019e) (w 0x1ba44348a3d1432 0x74823883f12ba 0x1b3401489630db6 0x6c4af802112da))) (q (q (w 0x349a066c00512d6 0x1bd438487151512 0x183a067c3251d26 0x2404067896f0a12) (w 0x25a40c685490aa6 0x21a451e886b143e 0x411c41f895d0dd2 0xa44b186db003a)) (q (w 0x257c010896d0d9a 0x12fc002896b0036 0x144c7a240cf819a 0x33c063896f0132) (w 0x1ba406684e111c2 0x258c36d895712ca 0x257c010896d0d9a 0x7482389690036)))) (w 0x9c002896b0052 0x941f2883f12ba 0x1600d895f1c92 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1474612),(4,12148048025),(5,16979533911),(6,15504023733),(7,119860593524871),(8,119860593524883),(9,85771705958428),(10,9408979020254092533908),(16,2072801),(25,1044949476249731207),(33,1843241),(37,99136086627477144262221829),(38,140754468831389),(50,905323041642455185),(54,17114603739),(55,60452489807400288096747654),(56,487305287043602413890328299680920874065986),(57,16712081633),(60,61964864567030738534408327),(61,13577884560991651110985),(63,1139536063473451095),(64,17047003262),(65,17114218662),(66,47522051017484428944849675546907615249),(67,14942214005765513011206),(68,99135754586070623149301765),(69,14765236371),(71,8560320685028899356820),(74,14161526950),(75,59157582688701210552422921164468854788),(77,140754603065510),(78,1148549861475614877),(79,1376296),(80,1540295950055727191),(81,855787294636105873),(91,109413420671110),(92,8892375605650516254889),(95,140200283308198),(97,1031445274437066899),(108,1071984270167023791),(113,8376892688969767052955846304800777),(115,139104396026033),(116,812186592599971416576866459718),(118,140204712960207),(120,7727890247903465320234632484626505),(123,1153054008510218419),(126,136353871552632),(131,1540287703718486023),(132,76473081297118850762317849),(133,1153061707239014572),(136,1932165742687141920),(137,299616552525263439123412410385),(140,14020088513050473963580),(142,1085491220020011167),(143,1144031963364728927),(144,67102393593621030745907342),(145,1085498367919530129),(146,9224371956933029240979),(147,1139513522008613011),(148,314473344043282056266748518429),(149,137451571470490),(153,513166913346809105450977067959686571679796),(154,1540300899468664919),(155,86441664509200697687007261),(156,574464631013412292564383563910),(157,15089733919008555704326),(159,1148555360108077278),(163,1153060609002799277),(164,314473344264683517546634403869),(167,846764701413171340),(168,4462669919647822609087602692882577),(174,1139537711398584407),(177,7707630123941009637078583111696412),(178,71635496432761417799876744),(183,4685981958111478079561),(185,1148557009979482334),(192,5030552625516973389041000359534712),(194,127006345175209),(195,9445872497403442348197),(197,1117010365533306933),(204,9445818456959310045329),(208,13245334269153927553118),(209,7637744768020833730696),(210,548888),(211,9798991985),(213,2535603289261842429467073706270749),(217,107598678099293235598630948),(226,1324083581899038726),(227,8707908163813708087502),(230,1139543209023971487),(239,8276094662233603991441753449431069),(240,3449191),(242,963853891261874229),(245,115457101795695841719476255),(251,12987070831176628543513),(252,7637744766371566289032),(258,21104030033899525819792412865741619225),(259,1769972931565568044),(261,1026924081684324520),(262,12987079838376688607257),(264,933444573054567718107344601165),(265,108203399286036679835312166),(266,12483674284),(268,114861087508177387602190381),(269,128108474409161),(271,107598678058756990325727277),(272,504463087085592613),(273,12987079838375883300889),(278,140748227059857),(286,13577312602188096593959),(288,139654620700759),(290,108203214755541699262930991),(291,1044961022799651021),(295,12617949337),(296,8855342471824217809008),(297,12819341489),(299,1159778962943774404862602389654696777102917657),(300,1761393),(302,8449545644995675234440),(303,16107757714),(304,131402243891334),(308,519972560685220440430326427030716512968734),(309,111225344855139287552073769),(310,7748786679091591310113873104453710),(313,1144006670839177256),(315,17114833137),(316,34155954870289455863037983),(319,76171182117838041391014084),(322,16174760113),(323,72845197002109745213046920),(328,623991300413729154540505931863),(329,1013428127752904839),(337,123709756727431),(341,436896997912944672),(342,32038674262801896899411984),(343,103365905473693),(347,1044962122311327879),(349,12986944728737727979552),(356,1589875680345833559),(358,107598678099293235598630980),(360,188024743452742),(362,1153061707977646240),(363,467979722856854997704817434656),(365,140203907678439),(366,21104030033899525819792412863057076249),(368,14905446626656480772125),(371,810733705035423879),(375,125908847091913),(379,70126147069782688925884552),(380,136904700239897),(381,9445872508950931685533),(388,3481969),(390,876630),(391,472931482903325061561545621536),(398,15369494709),(399,17114325164),(403,12819202207),(405,140204713058509),(407,21104030033902548208159950930908184604),(408,127005539819679),(409,140754603008175),(411,1044945627622998151),(412,12819275953),(415,855780697901891741),(419,12987079838376689066064),(420,4464634540025174442057),(425,14020097521899533074492),(428,9798991939),(430,8855473066865884733464),(431,8486529181490973843486),(432,139104395632809),(433,13221642374),(434,13355860102),(435,14161166470),(436,15234908294),(440,140750240522409),(441,1459208065542299657),(442,13872496543863466139721),(446,125908712800453),(447,1761477),(450,108203214796074095909396553),(452,1693419988264558693),(455,127558852354184),(456,87971199082632),(460,139104395952302),(461,14647043593583743614985),(463,8449545648294411444359),(464,8449626711987857039533),(465,14430036102),(466,140753662894237),(467,9445881521647878914208),(468,1035945575865442438),(470,940940819941250617650820399181),(471,38388006895683748143300637),(473,614090803816416130059610947782),(475,37783433305411991298613273),(480,1085494515601842311),(481,124826276857169123925016614),(483,12986944728737794744349),(484,1153054010859167904),(491,314473646385435442613838397520),(492,15053020595190753755202),(494,13758513286),(496,14020088505353087230043),(497,13892731014),(499,2150158270771006149771421596925961),(500,14698037382),(501,106390158108042179981795401),(502,140204712960173),(503,1085495064887869604),(508,108211478896886720404004943),(510,1080989268317118505),(511,129661279064764051601522700),(515,1711436585126035516),(518,132506252026015),(521,1693419988130267223),(522,14093884498194371059791),(525,14093884498194371043399),(527,14765432979),(529,68629144009654251201440942259461283910),(530,15237582624165011775561),(533,309519166034487785762796896316),(534,1148548761762906278),(537,1062975419631083684),(538,32702415027626060132378026855025646915023186231302),(539,1044962122311213191),(540,13154820243),(545,7674638255618497036428),(549,1148555360644874430),(552,8486403077402872586264),(560,16107323526),(563,1117024659184681001),(567,2576175541247943486333639845535806),(571,34712080154090341327987238397894703216697601900590),(572,17114243207),(574,1139543212245459132),(575,1144037465621446814),(582,990902431088181401),(583,1044934630963486856),(591,37363895547520873333259524109595395623388837290013),(593,188022797295686),(595,60819442221795472521859221434713882694),(596,1540284404713701407),(597,14966915271),(601,115457101809206639528173615),(603,309521584181288440345229762577),(606,99136086636478846428848196),(612,14093884491596093415511),(616,307041169708493860410606764060),(618,9408884439714182652111),(621,1139540462795194525),(623,986396082614501511),(625,1540295950055694355),(638,12986944721041146249247),(646,99515802632216),(648,9150598493085333971064),(649,62642445476905408454064726708182335517),(652,1040457422366900393),(653,16980091054),(655,2341928568337607267378997527106624151769555512739267821612),(659,1144037465621446861),(661,13208440776058035019846),(662,628941247846620402200089870470),(663,125357748822163),(666,12987016787982040137801),(667,15237506058024617959494),(671,14056855885013754445856),(674,14362550358),(675,15369412777),(677,1080990367828877417),(678,13758783636),(679,1085495067304075400),(680,4021673968383801278492),(689,6241689621),(691,122060220285062),(694,846776245681176689),(696,120410617389204),(698,1031423831074193438),(699,532373460936253588940306260061),(700,111225344864159682825822285),(702,1085494519158907081),(706,123708212748441),(707,115457101809206639326847023),(714,108205022599515166208704582),(716,1117016417478754424),(726,314474553264290111771061764137),(740,16711999713),(741,17114833103),(743,1253462),(744,1049454175321366676),(747,1085495618804056136),(759,16711123040),(763,16711950460),(766,500914421643819640010504582637496452988972),(767,106389641527147773230243913),(768,2353026940507877404997256078737476),(769,33854018585804027250196524),(771,99517749108905),(772,127558852452521),(773,12987070831177568067609),(774,1012738319093439253098075930628),(775,14093884498193834369118),(776,115465033918169381509677135),(783,15033639008),(787,1153045212417081501),(788,963857191877648518),(792,1153045214564819145),(797,1085491218744680601),(798,123709488210121),(799,76171182140357687318487176),(800,1135037413527748780),(808,314470321470415540720478142508),(809,1711436585125765173),(810,13503584177088541343790),(811,311994441502579288907440308268),(813,1693419988264460329),(814,107602515179684354985713700),(815,4685941425714898853967),(821,12618144960200965808201),(822,1135030266232430748),(823,1080995317645164718),(824,8560316169884131516585),(825,1144045712428351662),(827,14093884491595489370191),(828,2341916595716227707822813106356631589625984291713453604908),(830,6653432572926306143524798847303729),(833,119998505701174801838186500),(836,9335137996364538413225),(837,106391228194838840603238431),(839,307041169708493862060008423452),(842,309519165997544756919495245870),(849,35666890770370808922169376),(854,140204511600799),(855,75264524633102766765932712),(860,15237506058024617959431),(861,188022797295667),(862,126035018231867610875183154),(883,124830151204883445431672919),(885,1080990367828746281),(889,34155954870293305093595168),(894,12101532537847171063878),(901,15238051027666000920663),(903,314474553190431071833931874336),(907,1711489362825150524),(911,115457101809206640601972815),(912,15033171998),(913,127005539795113),(914,2150170653798176453410861072367660),(924,14093884489946221633567),(925,38387564200851427920691238),(932,9408924972660920287408),(933,8855337962175598501918),(934,15237582624166085640279),(936,17114800369),(937,17114800353),(942,1153045213423935648),(944,124826276857169123924959305),(946,314474553374993101358885568606),(947,136905372737737),(952,14020088509750731038780),(953,103365905481887),(954,1787965337157812228),(955,9445768898119808204968),(956,1751958533056086060),(957,1823994134176776196),(958,1842008532686258180),(959,3121495),(960,4686036011203080994878),(961,14352044320389790793794),(962,15385147571205036466236),(963,3547445),(964,124826092412252981700476978),(965,32038674249289998237229062),(966,3252489),(967,1008928926440464542),(968,14020097521898996146268),(969,9297807599670575439881),(970,125909182669001),(973,1044961019779424422),(974,84122438516822),(975,1134999475275661433),(976,3547417),(978,2892061),(979,3547421),(980,1135011022027219100),(981,3547423),(982,125908847050953),(983,136905372795105),(984,3252519),(986,8560329707622726271144),(987,1044962122512515238),(988,65970200685651656059639037635917889608),(989,14499618272979467206722),(990,70126147164360480325681288),(991,1783483730447679532),(992,1819512527466643500),(993,1842030525603495980),(995,99517480599676),(996,9408879933364500742215),(997,3416373),(998,7748727289404285895216090713956439),(999,99136086640974748669124625),(1001,8265145769249180598430),(1004,15237582618668124790857),(1005,315820256148460409418912161102249963167880),(1007,1747451636101980164),(1008,3252549),(1009,106394844035934000012558368),(1012,14942340130748496445506),(1013,132506789355721),(1015,76170591758966841065111705),(1016,1540295949854367775),(1017,3481929),(1018,3514697),(1019,8458079279276121550873565743300653),(1020,1153025970023948433),(1021,14610298737421724516418),(1022,1139543212245459092),(1023,126035128804232467466305562),(1024,9798991979),(1026,125354124558436),(1027,109960961769544),(1033,3514711),(1035,138548264091772),(1036,139647775719550),(1039,99135754568063921825587208),(1041,117657543163990),(1046,3514721),(1047,126453636186214),(1049,83572682702872),(1051,3416421),(1052,3449189),(1053,3481957),(1054,257520848090864494397089906696),(1056,2535603293493525574025291447631910),(1058,1153061708312854694),(1059,3481959),(1061,4685981958111276752969),(1062,35666890761363059643039776),(1064,123155101302880),(1069,7159948112750666827519011227639817),(1070,279807698323500492044639010848),(1071,16711999717),(1072,114852565098911131977089069),(1073,16711999689),(1075,80274013601808),(1078,4612231011163079073852),(1079,2535581006341135292624876180389956),(1083,38388006967746293205008422),(1084,1153045214363574432),(1086,309521886338924840862301519904),(1087,4464634540025644245065),(1091,1035925232349929606),(1093,107598382910851808959569961),(1102,4612217496515839189024),(1104,1026930677478531177),(1117,14093884498193632993367),(1120,14020097521897922011165),(1121,1085493419378811016),(1134,32702415033070910310111986987623380248706257633324),(1138,125356473647257),(1145,14020088509751603200059),(1150,37783433336941040001228877),(1154,86871217586206),(1161,12148129940),(1166,140203907260576),(1167,1116972980929732633),(1168,9298185900393027739715),(1169,1026920232789541012),(1172,14094852773213029253207),(1173,309521583664748079435978604576),(1175,314474553264218049226603929629),(1176,9150490359409638965264),(1177,9150490364358582796328),(1179,9150485859658302169097),(1183,1117012568181407864),(1187,118207298977887),(1189,77380144848956865694474416),(1190,88521222914078),(1209,63475837468670134038831197),(1211,2251609936497299083896645445173292),(1213,77380587633869427754893516),(1224,16644251768),(1251,1693423287000694837),(1264,8892371098750475092164),(1270,5192893615155299808382027507990697),(1273,16980336836),(1283,12618036870511105556559),(1284,2892057),(1285,14093884498194169839678),(1286,6383316631413488566420),(1290,69822882466588919430529048),(1292,3383639),(1293,60450460408816211336028227),(1295,3416445),(1296,3121505),(1297,309521886338974382107604516944),(1298,309521886338974382107604516896),(1299,37783433323428041827393568),(1300,1071984270166614182),(1301,14093884498193834369086),(1306,57430543936511419664228425),(1308,1008889887535661109),(1309,1153061709319864540),(1310,3383679),(1311,3137917),(1312,314474553190408551085338230815),(1313,2576175539736601708340870654853168),(1316,141303955292256),(1318,108203214782563847118823494),(1320,140204712886460),(1322,1116981226327769118),(1323,141303955308668),(1324,2271904730338006202848682145497134),(1325,88520954478622),(1326,9445746397716005118153),(1327,140204712886453),(1329,314473646569911886701293961248),(1330,314473646385412920766806753312),(1332,14020097521899533074524),(1333,141295700902008),(1334,3800484194429417627686),(1336,8596867351469420511256),(1337,304562569583731467240044281888),(1340,1153054008510218409),(1345,16711983305),(1346,140754200436937),(1348,12483698857),(1349,120960038019220),(1352,309520072839514945129158246432),(1353,16711753897),(1354,9445872508951536042172),(1357,262470492037476332793191841836),(1358,12617949331),(1359,140754468946077),(1360,118210990497938),(1364,1035937876733272169),(1365,5756068777312087449624),(1366,9445872497403912134830),(1368,12617949332),(1370,136349240836216),(1373,112713432014995),(1374,8855464059666629992472),(1375,262470492037476336092465086468),(1376,12685000861),(1377,3449209),(1378,3383655),(1381,13208332683068834390054),(1382,140204511600855),(1383,1076477972109123721),(1384,1153054008510062752),(1387,2576175541550174941234547688718396),(1388,1085478022457639048),(1391,4686036011203080978492),(1393,77380587593332631719485585),(1394,112713432014996),(1397,14093884494344268242975),(1400,3449175),(1401,3137879),(1402,111225344855152481960271920),(1403,3449161),(1404,257520848090832965900827885576),(1405,257520848017045989606123896840),(1406,257520848090832965900962103304),(1410,76171182117838041390874820),(1411,1540287703248609299),(1414,309521886338924839761984585760),(1415,11990861078954968186946),(1416,63145550647122476797166260155119534116),(1417,12148048020),(1420,83572748959768),(1421,136350717378613),(1422,309520072655047512638869700640),(1425,12987016787981905764384),(1427,1544788004811014176),(1428,140204578291884),(1429,140749300818077),(1431,14020376746176210149477),(1432,77077913376036608451936413),(1433,114852565098911131373248581),(1434,12617949348),(1436,88517128732696),(1438,122060220809351),(1439,99136086609449551411879944),(1441,257520848017045989605989679112),(1442,14020088509751603462227),(1443,1040441476293132328),(1444,309519165702428384634585186336),(1446,12685058222),(1448,99517749108884),(1449,257515709381291294091886362632),(1450,900799097895395409),(1451,855787295105851537),(1452,1044931881915711623),(1455,1148548759614873695),(1456,855787295105867921),(1459,15200680120022714261529),(1460,140203907670193),(1461,14093884494344268259387),(1462,7674638256168252850185),(1463,3579091736498750930976),(1466,16779067539),(1470,37783433305411991298629661),(1471,14020088513050473963612),(1472,14020088513050473570349),(1473,279805582297442758076450619465),(1475,12618126954048994861126),(1477,314474553079800153585719427120),(1478,2576168112700828905866535981408297),(1479,136354877857879),(1481,3121509),(1482,9445818464106941358256),(1483,2040033),(1484,12618144960200697258015),(1485,108203214782563847118676038),(1487,140749636362385),(1489,99136086640974748803276808),(1490,11946737823),(1492,14093884496544566927454),(1493,139653412757623),(1495,314470926191642825358326612016),(1497,2576175540341064627155384631164976),(1498,1080989266169765993),(1499,16644759672),(1500,16643981398),(1501,13208364209366677250121),(1502,33249297426088229769625638),(1503,136349642825769),(1504,1080973869852729385),(1507,127556838957192),(1508,140753663074464),(1511,62644331797942882655582522572473442374),(1512,124825428261900238379884582),(1513,140749300826269),(1514,16175079581),(1515,886403456061535570322036416582),(1521,9445818456958974943392),(1522,1126026915805282482),(1524,103366241173657),(1525,1540347078957056087),(1529,8377269068684285231402575121276998),(1530,140753663131808),(1531,127006345150639),(1532,75564874335441879278280861),(1533,1080989268317249641),(1536,9445872513900143747260),(1537,115461875736729),(1538,8855401035659521876039),(1543,118210654806169),(1544,1080990369707925609),(1546,130303671894157),(1548,127006345150599),(1549,14093884498192089202719),(1550,125355601207437),(1551,9372026932528314458153),(1552,41209272804524322362035595350922215484),(1553,886400735498763035596462563366),(1554,136353871233054),(1555,633902378359572642188762611846),(1556,16040476847),(1558,108203214782563847118823462),(1559,1144046262788169905),(1562,11946737727),(1568,633901773896658357116427010258),(1570,140754603188462),(1571,140750106132625),(1572,140754468282528),(1574,98966516727957),(1576,126035128867289459990429732),(1580,77380587534779238151790760),(1581,12483698833),(1585,314474553264218049228617269280),(1594,9335137994714801275044),(1595,132506252288157),(1596,3137817),(1597,107599010140684363347304516),(1598,76170738873498934113280067),(1599,14020097521898996146236),(1601,33249297426094277889024070),(1602,76171477301769266433228960),(1604,14020088509750529450013),(1605,14093884496544902029359),(1609,13134604256868827963428),(1610,140203907596469),(1611,16913195132),(1612,108203214755541699464142895),(1615,16980025492),(1618,107598678076773038438522948),(1619,16980025508),(1620,140754602655920),(1623,120960709066900),(1624,99135754491495030974652441),(1626,12987016787982039638033),(1631,8227819882754733834302),(1633,17114833118),(1634,9298167939327006572692),(1636,8486204919017993150497),(1637,981902929958609095),(1639,126036604642849102045700197),(1640,1085495069049110703),(1641,981902380337037398),(1642,140750106263727),(1643,140750106263711),(1644,1148548762098712766),(1645,140203907596460),(1648,1482909),(1649,1139547059999326328),(1650,299617157098853710880593018912),(1651,5192925804921273132636621099106478),(1653,140749300031549),(1654,9150670547930928717944),(1655,1130528863346401448),(1656,125358420066452),(1657,1540287703248683081),(1659,17114833134),(1660,1026924081281597608),(1661,77380587633869974691815598),(1663,314474553190431071832119705631),(1664,13134590742770001485897),(1665,119688342092277903713206338),(1667,2040049),(1668,99515802632220),(1669,981900731069595794),(1670,881448370804924729788667142221),(1672,8560226109437932347527),(1676,936859236700815495),(1678,7727890247903576009709022910128169),(1679,314473646385412920766806851616),(1680,14093884498194169970782),(1685,1153024871183392913),(1686,107599010100150317097787465),(1690,16711999657),(1692,140202431144134),(1696,2535593383625649680657895987085343),(1697,12986944719391476154397),(1698,38388007003775089955758153),(1700,125908175888532),(1701,309521886338974382107604000793),(1702,16712081609),(1704,77380587633869427754893521),(1705,2576175539736601708340871393149008),(1707,1035950524204638342),(1709,9445872513900143747292),(1712,2089209),(1715,1540287703718486089),(1716,1860043277261791305),(1717,1540298700445433943),(1718,35666890770370808653692960),(1719,2072825),(1722,309521583664748079433361129501),(1724,1044937379474096264),(1725,4686035998005518393373),(1726,15033868441),(1729,13872514559911377379401),(1730,16980517024),(1731,299617157098894243277373513760),(1732,16712081639),(1735,140203907162272),(1739,87971199090823),(1741,37178822821652089652568096),(1742,2535593389368158013301776670228512),(1743,896311993962717318),(1748,309521885637935054162340839456),(1749,5829873742162616893465),(1750,140754200436965),(1752,14093884498192559169598),(1753,38388007003775639040278559),(1754,9445881514501254799550),(1755,12752167047),(1758,1144031963700273247),(1759,1085494517682479270),(1760,17114800360),(1763,17114833053),(1764,314473646569853338256736239648),(1770,14094540948),(1771,1153045214564450461),(1773,2353039321721917269672125079879748),(1777,139102650998985),(1778,12987016787982039588881),(1781,8892375592454497796232),(1787,125908846977172),(1790,125907571474579),(1793,1153061706366836926),(1796,9297861653862831333392),(1798,38387453493361538668937248),(1800,77380661380308926490812592),(1801,9445818463007429746864),(1804,107599010140683813456879657),(1806,9408956494009484279928),(1808,8560320690527531335848),(1811,2576175539736601690325922993635408),(1813,125907571515539),(1816,17114833145),(1817,1085478022457639065),(1824,309521583664748079433361121309),(1825,16712081637),(1827,16980025497),(1828,1843368),(1830,7748791630851748451635522859499567),(1831,72241878047169870420320452),(1832,711654512695975969),(1837,12148048029),(1838,314474553264276597673174990880),(1840,981897982155882520),(1841,1013429776953188487),(1844,12986944728737324982289),(1845,1153060608667312285),(1846,131957436235919),(1849,1855536379099578448),(1850,16980582632),(1851,11946811561),(1852,138003474841748),(1854,279805884528888644087987830792),(1855,140752589234333),(1858,125908511432852),(1859,1148555360645005502),(1860,1080973868241920017),(1862,1153061705090981983),(1863,16711983273),(1864,115457101809203891151839319),(1865,140754603163870),(1872,14094852773213029195807),(1874,1031445275041407124),(1877,117661570236615),(1878,29961965646353279914391515904291907012083186728964),(1879,1585320401457225760),(1880,266401423530833523479219857332663364526229284976967724),(1881,8892402627796626940069),(1882,14093884489946423287870),(1883,1008926177124515936),(1884,262470492037476332790507159556),(1887,262472305979671133941301526556),(1888,933445177517486532621052477519),(1892,1022421581635739802),(1893,1540300897388216351),(1897,16912687228),(1901,38388007003775639711367199),(1904,1026908686239465572),(1907,76473118411324069168709800),(1908,1035932380047982760),(1909,1008905832266203164),(1910,314474552969101674194794111049),(1912,8707894634869595381927),(1913,279808000370424893023302664236),(1915,88520954478620),(1916,38387564200849228427763744),(1918,21104030009139818081447655068085469228),(1921,132506252124320),(1922,9408924972660920434886),(1924,140203236171945),(1925,88521356574736),(1928,141304357847136),(1932,103915996913831),(1935,1085493419445690537),(1939,125906699329705),(1941,111225344864159681416372293),(1944,77380144848953015792959657),(1945,107599010140684363212816420),(1947,7261830582517546880699940540317702),(1955,77380144857960215047700649),(1956,1153060605579886766),(1957,1564844),(1959,107603142224867673034735652),(1961,15235268774),(1965,1031434827734524040),(1966,1085478022457393287),(1969,15033688160),(1971,9372026980363983503529),(1972,9445872502353861918877),(1973,4169428084752130891808),(1974,886416151406108129200591118360),(1977,76775681952659249403863214),(1979,16644300920),(1980,76775645027646455489609894),(1981,279807698175895012607363776544),(1983,12685058217),(1986,103670075013913113367658534),(1993,614081130122143145027645145104),(1995,70126184003803232857030790),(1996,77380661434356521609183406),(1997,1157562008867946598),(1998,35666890761360860283920409),(2000,1148555360644874399),(2002,108203546837467422882717769),(2004,77077839584549018143350918),(2006,309520979644560129890420490272),(2007,107600485893726007131431013),(2008,1630354),(2009,16912736380),(2012,125358352957637),(2014,12987016787981905371153),(2016,13423026248),(2017,76775681952659250477670574),(2018,9371981909726180876393),(2019,262474421489161483201370275844),(2023,1139547060065779832),(2025,140750106263724),(2027,2576145827362085644327847054663753),(2029,1153060607593250976),(2031,140204712960191),(2033,140204712886429),(2035,127008962584740),(2036,11274723353),(2037,140754468200593),(2042,9150666049822886010953),(2045,8412724196295184293984),(2046,11275280437),(2049,8412471985919958523928),(2053,1044962122512343215),(2054,136352260620318),(2055,11946786982),(2059,109961364504713),(2060,981897982156275784),(2068,1148545463832322223),(2071,12987079847173117173777),(2074,8412471989218493407262),(2075,8486258962214796730392),(2079,8486529178192438960152),(2080,1035953272043544681),(2081,124809201172684),(2085,77380587588826833874542796),(2089,9445872460014408704024),(2090,71637415128336662732808358)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743052 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ed200dc61d04d5 0x8dc60a401d8ba6 0x1a1410e82ac804b 0x82c14240278d02) (w 0xa6145830101ce 0x392204cca9518b1 0x2d3400240c795a2 0x33e23689ec819b)) (q (w 0x2cca0a2c3010009 0x117466941e987ee 0xf242ac855b09a6 0x2d3454e88168417) (w 0xa54303900e843b 0xa543038722844f 0x7240e7821c846f 0x1f4a113c00b044e))) (q (q (w 0x35c40b42498cda 0xa06769879e84d7 0x42c24c878f09d9 0x3a1c3aa857b0e0e) (w 0xad42fb8ce11b82 0x2a0c4d5428d852a 0x27ec1468a031df2 0x40c491848b1c86)) (q (w 0x27340bd849d052a 0x23e476988d70bee 0x279c7d9826b19c2 0xc845fb8c2903aa) (w 0xa364ff82950412 0x26ac6a6873b13f5 0x279c27b89db14da 0x7645018313063a)))) (q (q (q (w 0x244c13584791b6e 0x17dc4e681c3051a 0x114c706428d93fe 0x27ec05286451166) (w 0x17dc4e687690686 0x235c0bd86ef0626 0x17dc4e684f711f2 0x43438587968597)) (q (w 0x279c43189ab00a6 0x307401a802f0596 0x13dc3e380c104d6 0x8245a8831d0672) (w 0x20c80782bf1406 0x17dc4e6817b051a 0x235c4a9828113fe 0x338447c82951da6))) (q (q (w 0x9ac64b89bc84d7 0xa8c149800e84d7 0xa3638387428503 0x316c14183270241) (w 0xa4e5eb8ba88243 0x1182151cd07134d 0x3534165c0ef01ca 0x34423042a38546)) (q (w 0x36f418740d19246 0x132c0808db701f6 0x37c47a846102f6 0x35c179c9fd0dee) (w 0x27f44f186df11a6 0x17a42ee85f51246 0x1bc44fd89a71392 0x35846b78d07172e))))) (q (q (q (q (w 0xd5a187c2950546 0x12196c3010052 0x3fa4469430f861e 0xf9606a84608763) (w 0x2a4c18782a30761 0x1bdc56b430f934e 0x3f0c34c43b18daa 0x341c18743f38d42)) (q (w 0x1a847b98698861f 0x102e3538d6c8803 0x13dc6b686b31b91 0x105e5498fe88823) (w 0x1c1c28e81251541 0x10660ca8dd6824b 0xf2a213c4dd1515 0x119c4a74397872e))) (q (q (w 0x117678c879a88ab 0x115622a8f270bda 0x1182256cf7f1539 0x40423044eb853a) (w 0xc3c16289f88aa7 0x160616588d28ad7 0x1824608456b8ad6 0x1a2a2c5c5a5176a)) (q (w 0x327c4dc89fb0996 0x338447a80d701f2 0x13e430589fa8bbb 0x154c4dc45df8016) (w 0x23d446985dd0bbe 0x3c244a7455399c2 0x1b6c23389fd13c6 0x119e4fc86e90db2)))) (q (q (q (w 0x119c439882d0aa5 0x11544eb86cf0b16 0xb2c4d3830f13f2 0x11564e4856b000a) (w 0x122a9c00b13f5 0x3d4230456b858a 0x11542eec91501f6 0xec01883cc88ab)) (q (w 0x40407c84608063 0x177e2f0838e8077 0x188447e807507fd 0xf643bd84cd03d2) (w 0x1f0c3e087f109c6 0xc5c50f87f71432 0x21a4439865f062a 0x119c2b0878110d6))) (q (q (w 0x275c60886f70a12 0x11e47ad891513fa 0x1184128802301f6 0x27ec366898b13d6) (w 0x12b44f189f90dba 0x8411b8ce111ea 0xec4dc40758596 0xb140028075046f)) (q (w 0x115416588d31c92 0x1d618789f9134e 0xd4a07bc0f70eed 0x22da128c8d9143e) (w 0xe544f043ff85d6 0x119e5e4800488ab 0x1824320837b019d 0x17cc01082950c0e)))))) (q (q (q (q (q (w 0x12b63b6828b1e62 0xf2c72783951cc1 0x210a32fc37b0f2a 0x8d47b68ca904a2) (w 0x197c32090551196 0xb1446b88b705d6 0x11b401084ad000a 0x190c2f98e7f0c76)) (q (w 0xa2c79886131e8e 0x94603a876d1c92 0x3e41bf83650795 0x94423687eb0202) (w 0x18d4673425180ea 0xc6c7a58321050a 0x3e41ee437f87b6 0x14c423c8102895b))) (q (q (w 0x4740cd80b3189a 0x18c426e875d084e 0xf7c1ed876d18ee 0x14c664a8004823b) (w 0x1d4128863d0239 0x94616288c4823b 0xdc2206c40d1c91 0x15ac14a86071e96)) (q (w 0x18c6462876d1c92 0x18c403a46358336 0x2144514631823a 0x12fc26687ab0332) (w 0x14245058a41112a 0xc9410b8907135a 0x25c41898f4b0646 0x844d586cd1346)))) (q (q (q (w 0xb7c5ea88e70dba 0x18c4063876d17ea 0x1d43b6899b0c6a 0x21e480c4085823a) (w 0x201a063cbe30792 0x666243828101f2 0xdfc1a78f7f0ad5 0x74409c42818516)) (q (w 0xa2c14083c10bb6 0x13742aa85151c92 0x674462819908d2 0x1db404280c70336) (w 0xd52042c11d00ea 0x2a6a063c3250eae 0x3384002411d8ca6 0x132c47382c50273))) (q (q (w 0x5d418986f71b92 0x1b64191890709fe 0x120ccc325135a 0x372416286f519f6) (w 0x18cc182872f097e 0x1b640cc89ab0ec6 0x241c4d6817509fe 0x3d2c19183250642)) (q (w 0x120ccc3130636 0xb1c162894106c2 0xc0404c4281918a 0x334204cc76306c2) (w 0x169455488a10aca 0x7540468262860b 0x9467e08250811b 0x3dfc5a683051255))))) (q (q (q (q (w 0x67c147834f05be 0x247464a84ef02ce 0x3c9c82042638eae 0x1c3c27b82df040a) (w 0xb72182c0050d9a 0x151c483904109fe 0x614182899b01fe 0x98c4d682c71282)) (q (w 0x3384473817b0996 0xa044d58251000a 0x26747e088c50332 0x61604280751346) (w 0xd3434d8471033d 0xc6404f815b0516 0x81c2d287d5058e 0x184c189824d040a))) (q (q (w 0x181416f82ed05ca 0x21f45128dc90c86 0x1b3408286d914c6 0x56e0bd81310dee) (w 0x1ee20ccc45d1e4d 0x19446818251958a 0x23f417682e510d2 0x16a46728adf0dd2)) (q (w 0x25d44d989b10ac2 0x13dc37b86cd0db2 0x2412131c4fb09e6 0x40407f828181f2) (w 0x17cc304819904c6 0x13dc18684ff02f6 0x9ce163827284c7 0x21403a815b04c6)))) (q (q (q (w 0x56e3988005030a 0x23a2131c73104e5 0x9ce07f877305fe 0xa066de81010501) (w 0x3fc139818311d1 0x13dc131828b0502 0x98e398807509fe 0x812139c2ff055d)) (q (w 0x23bc47888ed0b52 0x372412685508503 0x5d467f8a63144a 0x244419742af8dee) (w 0x664140827306be 0x1414585f30c12 0xc1636c86cd055e 0x81481a85b70ae9))) (q (q (w 0xc3600288ff1222 0xc8c139827b1dd1 0x16dc478832e86bf 0x341af88ef11be) (w 0xa02197c6cd000a 0xc34197800506be 0xa0636c86cd055e 0x9cc1428cef17f1)) (q (w 0x812139c323052a 0x23c446f88ed0b86 0xa041988b4d04e6 0xabc182830d065e) (w 0x61403a815b04c6 0x1b3436c8005052a 0xc5418b8a9a82b7 0x125420f836684c7))))))) (q (q (q (q (q (q (w 0xa06245810284e7 0x12fc2658d0904e5 0x237c0308f5c84e7 0x132c6708273058e) (w 0x140c2807502b6 0x26f4113826a82b7 0x40473b821c844f 0x56c1358227052a)) (q (w 0x3b4c46b415b800a 0x400c304903e843b 0x3fc45c42738b4a 0x338445b42af918e) (w 0x13dc1574305800a 0xeb433c42af89fe 0x287c51e882d14d2 0x21ac43488730266))) (q (q (w 0x2b7c37482ed05ca 0x132c37b86cd0db2 0x40407c88328267 0x4cc197c8c7061b) (w 0x340cc903706bf 0xc1446781a50bca 0xd7a0ccc005055e 0xc14157819904e6)) (q (w 0x6660d28005119e 0x9ce2f98069178d 0x1b3438784bf0919 0x93c2a282af85be) (w 0x3942127c0f302d6 0xbfc41182af00ca 0x2fa407580e501de 0x6640798273049e)))) (q (q (q (w 0x61403a815b043a 0x2512032c005052a 0x214454e8f7f058e 0x232414a900f006e) (w 0x66607c885082b7 0x18415c80b310a1 0xbf42f9848f036a 0xc747fd8780849f)) (q (w 0x26bc15f85090626 0x242c4288101006e 0x93c54e82951ec6 0x187c002815b05fa) (w 0x21403a8065139a 0x2da44434037830a 0x1e3a032c34f14f2 0x1a742f286410332))) (q (q (w 0x33120adc4710d3e 0x56c0cf810f821e 0x198461386c10976 0xbf45a68f7f068a) (w 0x20c0b3806505fe 0x3c4448e8c9508f2 0x56e14a89cf064a 0x179432084ad0f1d)) (q (w 0x67c238869f0d3a 0x59c36084bb021e 0x1d5c48e8c95184e 0xbf47a582ff052a) (w 0x7540e482f1050a 0x81a087cb4d04b6 0x195442787bb0c4a 0x1be42c78591083a))))) (q (q (q (q (w 0x101c38a8c890d62 0x21ac4348a1f158a 0x2eac36686e90996 0x3f1450188fb13d2) (w 0x72408789f5132e 0x2d347a5823b17ee 0xb7c0ad82950386 0xbf480782fd05fe)) (q (w 0x20459a410f852a 0x2140c2810f02b7 0x194041419980ea 0x664192875708f2) (w 0x21403a8037021e 0xde0028295030a 0x176402d83e30ce5 0x11c434e8ae3079a))) (q (q (w 0x391c54e819f1f62 0x12440df83250c66 0xd3c66a8cd70296 0xcb4014809908fa) (w 0xd841808ca7193e 0x1d400280370ec6 0x3ff401bc185010a 0x167c735819e80cb)) (q (w 0xe3c0e88069078a 0x3124344840108e2 0xa1431980650be6 0x1d8c0c280851e96) (w 0xc84191831b00ea 0x192087c3210a36 0x1d43b1810f14f2 0x52e00589b2821f)))) (q (q (q (w 0x1ff20ccc00b1361 0x7243388e33189a 0x146c13d80650be6 0xa7c0c2810f060e) (w 0x3bf2032c075006e 0x1f5418c410f898e 0x3fa40024185840e 0x81e2fb89cc83ab)) (q (w 0x128a127c50f0519 0x29cc5124273964e 0xabe04581a6851b 0x34204ec1950139) (w 0x346469829501de 0x244c3a281670c51 0xccc04182d50b2e 0x1d546e08479064a))) (q (q (w 0x8dc082849d052a 0xc845fb42b981a2 0x35c17989fa85ab 0xb541d5891300fe) (w 0x34414a89c900ea 0xae44fe82370dc2 0x8de431807e81a3 0x34d42e480d103a9)) (q (w 0x2312068c58110be 0x3940d341d59f82 0x36c0c782b99b2e 0x1fa43258fd6831f) (w 0x288c3e084c70982 0x113437086f7171a 0xbce0ec81a685e3 0x217c69a807f0439)))))) (q (q (q (q (q (w 0x79c40f8a9a843b 0x131c00d868704ce 0xc2464983e10ca6 0x20dc50f8c5115ee) (w 0x113441388291056 0x99e30a86d7035a 0xe042af82f30b45 0x3ab459f856f0162)) (q (w 0x1fcc41d804b103e 0x63c60f40b1889a 0x220c32982f111f6 0x1a040f386430162) (w 0x6b403d801b0d0e 0x130426586150dae 0x6e22682670a72 0x2e0406d82f111f5))) (q (q (w 0x194c1b586b10936 0x287c6498f330ade 0x132c00d8859106e 0x6b42268539097e) (w 0x47c13386150dae 0x8740d283fd1ac2 0x217c068803b03aa 0x3ee4056401b85f2)) (q (w 0xbc01a849318b6 0x76460c80950536 0x85c17182f080f7 0x13dc1898f4b0762) (w 0x5dc45c40b18dc2 0x69c03d80fb112e 0x22dc04580b102d6 0xd1c2a084bf0996)))) (q (q (q (w 0x6946b088d909ee 0x22da03dc8cf089a 0x13e426588b90306 0x2c60b585410a86) (w 0x1854133801b00f5 0x7540d283fd043a 0x217c06882f90dae 0x1ee2e788c68037)) (q (w 0x1ea08fcd6f1379 0x6e01d82f90036 0x125a0f3c17d075d 0xdac06d8a1917d6) (w 0x13dc2a08af9104a 0x3ac48642178dc2 0x79c476821702ee 0x13dc465844d00a2))) (q (q (w 0x3b8402b81a683cf 0x22a40cb82b901a6 0x15e4d888cb03ce 0x276c02b8d6113b9) (w 0x75400d89b100fe 0x34d442f83fd05f2 0x27c431803b01a2 0x12c04b401b9a6a)) (q (w 0x2bc447688e711e2 0x223c26587ed106a 0xc4c5058dc90e16 0x1b8437b81d91b6e) (w 0x35c0ad81a709ee 0x33841358923169a 0x218c03f829505aa 0x1dcc0528e508097))))) (q (q (q (q (w 0x3074112802f006a 0x35c67c8b35034e 0xb546708923169a 0x12c02bc16b052a) (w 0x2824111404b813e 0x69c07d8909021a 0x231c06080d700a6 0x113402b88e51246)) (q (w 0x218c025899b137e 0x3584002809f052a 0x34d442f803b0036 0x287c588401b81a2) (w 0x12e30a86d3106e 0x69a02bc8631339 0xdbc04b40a581ae 0x223c41b8af11e66))) (q (q (w 0x242c60d8509111a 0x2946db80fb0626 0x244c37089c51382 0xb545a68b350352) (w 0x35844e78057052a 0x26bc4a289c10b7e 0x15c11b89cc80af 0x1ba02bc03b135e)) (q (w 0x3bdc0c780db1b2e 0x142404b406f91d6 0x3ccc1b780eb1216 0x31fc40688811072) (w 0x1b8403782eb0096 0x1fc1038755139e 0x271407986ef135e 0x144a281ad0b7e)))) (q (q (q (w 0x218c4ce89c100ae 0x172442f8d3501a2 0x3fa4464404b8036 0x34d402b80050096) (w 0x172442f801b01a2 0x1074301401b9b12 0x15e11a86408097 0x12037c4f10141)) (q (w 0x2e0408e407f9cb6 0x2963328db48143 0x15c2068c21f1d61 0xacc00240d38912) (w 0x37606e8004823b 0x1f20adce6306cd 0x1f605680a70452 0x29e008800f08c1))) (q (q (w 0x12056ce89115d 0x130c35140df81be 0x1394053418f89e2 0x132c47441ad89ae) (w 0x79e23180a683ab 0x31fa10bc7830fbd 0x87e307821d947e 0x22a114ca931189)) (q (w 0xa9408c423789c2 0x9ae17f800484cf 0x3a2159c3df2095 0xac215cc6150c36) (w 0x31ea0ddc1bb05fa 0x25cc00242f18b4e 0xbe6360849685e7 0x213217fcb0707cd)))))))) (q (q (q (q (q (q (q (w 0x13d415d43018982 0xa6614c80048577 0xc163268c8b0d09 0xefa0a3c763028d) (w 0x12196c1e9088e 0xac400241b5836a 0xad615a80048563 0x38217ec2fd0009)) (q (w 0x35c00240e1853e 0xa5614a800481af 0x12188c29f0621 0x6e40024297852e) (w 0x6f614f81bc8373 0x120e0c29f0381 0x2cd4002430b8616 0xd7e58980048667))) (q (q (w 0x121b0cc030009 0x2d44002437f981e 0xec614f87a8871f 0x121dfcc9f0009) (w 0x2ac400243c1994e 0xf7e29780048793 0x121f3ca5f0009 0x36dc00243fd973e)) (q (w 0xce619c80048803 0x1220ec29f1c41 0x3d6c002445d9afa 0x11a6793800488c7) (w 0x1223ecf030009 0xa7c773448d9dd6 0x42614f8108891f 0x4152248c6070009)))) (q (q (q (w 0x73400244ad853e 0x61e0c38004839b 0x59225dc5770009 0xa7c3574165853e) (w 0x57614f815c89af 0x12270c29f1899 0xdc4002441f883e 0x13c6489800486e3)) (q (w 0x1221cc4390009 0x11e400244f3953a 0x36006800488f3 0x1218ec31d0009) (w 0xe8400240b98172 0x137e14f84de8743 0xb9a27dc50d0009 0x15b400242e7853e))) (q (q (w 0x7614f801c8a1b 0x12004c0090009 0x162c0024227844e 0xa601480048a5f) (w 0x23a04cc0990009 0x6ec002408f853e 0x142c2828262800b 0x3ec07a88228377)) (q (w 0xc4c65f89be84c7 0x66c1aa8d8f0416 0x1b94724818b0516 0x26e401089bd0eda) (w 0x250c28c89b08317 0x16d42e685c11366 0x62e042818b0756 0x250c2488f4b06e1))))) (q (q (q (q (w 0x11f40cd88c7058e 0x26e43b6818b052a 0x136427380a68317 0xa7e36c87648417) (w 0xdc62f081d11ef1 0x562fb801513fd 0x2c12282c05b1569 0xdec6a486c50436)) (q (w 0x142e21380150e1a 0x166449f84890929 0xbac1e44519884e 0x20ec441871905be) (w 0x29437a89e5059a 0x18541b583251d26 0x146452e84bf11ee 0x387420c89d90da6))) (q (q (w 0x3a4a166c759084e 0x1d644fc82cd05f2 0x142c00a84271c3a 0x115c0f340158ea6) (w 0x10ec2298f9283cf 0x84e3548212859b 0xbe625a8403127d 0xf26265853f1181)) (q (w 0x56c1e582e706c9 0x1eb41bd8df70916 0x69c042415b8f2a 0x2ad220cc1010756) (w 0x3e40808419172e 0x109e36783748833 0x115e383851d0e7d 0x15fa0f5c6d903d5)))) (q (q (q (w 0xde61bc862d0bca 0x26ea10ec21d1455 0x9bc5d744b5972e 0x142e2d9864508a6) (w 0x352207bca7901ed 0xe41d4451981b6 0x151620184ec8a7f 0xd9a2a3c5e91321)) (q (w 0x70c61a455181de 0x154671585508aab 0x3ff42b5c5ed066d 0x38ac230805f06c2) (w 0x15aa2b6c37b0aa2 0x38ac12f456b80be 0x15c42a383d08ae3 0x38ac230856d00be))) (q (q (w 0x17c1b2454786f6 0x135a2b6c3d50796 0x2ad41b483d100d2 0xdec1b08e2b06ca) (w 0x135e2a385e50aa2 0x179426b805f066d 0x15aa02fc54706f6 0xd8402f8ffd06f6)) (q (w 0x123a02fc37b0aa2 0xda41e884ed00d2 0x11b402f836507d2 0x151c2f2856d0806) (w 0x15441b085190f5a 0x71a02fc37b1c56 0xcde27690430c56 0xcdc24484e11a91)))))) (q (q (q (q (q (w 0xf2c201846d08b2 0x123e2f2805f06f6 0x12e46a480b717c9 0x15f427680b78912) (w 0x1274005866d0752 0x138225cc533091e 0x79426bce8500be 0x28e20f2c05f0972)) (q (w 0x33a25cc1e500be 0x67403540cf8eda 0xdec6ab80cf0ab6 0x1db4461846d00be) (w 0xd94008845500d7 0xdec25c879509ba 0x7d40de40cf891e 0x33c20c8a38837b))) (q (q (w 0x123a067c05f03ca 0x15f41d441e58746 0x1ac33641f587b6 0x794247806b8752) (w 0x166405b83368747 0x7d42f283a3072a 0x2de0f280cf091e 0x3e5c75981bd0d35)) (q (w 0x338c0848ced0862 0xdec05b89f30c56 0x17c46a848f0bca 0x2de0f280cf1376) (w 0x2dc7f38c7500d5 0x1ae0f2848f06f6 0x19b4315875b0d2d 0xea41e284310ece)))) (q (q (q (w 0x794035801b1f2e 0x1ae2f2837b091e 0x1841bc88c309d9 0x35243fe808f0d8a) (w 0xdec03582e709be 0x382035c5e500be 0x1ac249849b0916 0x3a035c05f06f6)) (q (w 0xd9c1bc80611bd6 0x22c3628489083a 0x1ac2f2837b0926 0xd9c22c839e8117) (w 0xdec2458d0b083a 0x11641cb408f8bca 0x2a1448f40b7801e 0xda41e5857f0d22))) (q (q (w 0x352406a83651066 0x136405b805f011e 0x1794035808b09ce 0x2dc1f1406b86f6) (w 0x2b946a480d31a16 0x1ac21c85e501be 0x11b419b408b86f6 0xf8c1b383cb0926)) (q (w 0x10e42f2836507ba 0x22e045837b00d6 0x22c05b84650065 0x27a045c5e506f6) (w 0x10e47d8408f858e 0xf4205bc37b00d6 0x22c1f480b7005e 0xdec2f2806b0872))))) (q (q (q (q (w 0x122c2448d0a80d7 0x2de77882be8117 0xad2067c6cd0e21 0xc7c3a040d381ae) (w 0x79605d8ec8837b 0x77455a893316b1 0xca18fc0c303eb 0xdec11b8ab50436)) (q (w 0x1ac4e5879503ce 0xe84018900e8437 0x17c1bd80e1156a 0x1444035879503ce) (w 0x155c36486c50916 0x5ac1bd84930936 0x1ac4e5879503ce 0x86c47b816d122e))) (q (q (w 0x37f2018c05f11aa 0x16c23080b38166 0x13742cc809300fa 0x5e448b88b10062) (w 0x79c10d88f702da 0x235403589cb0f2a 0x37f2018c16b00be 0x14141e6405b81aa)) (q (w 0x24c0c08121085e 0x1e4045407d88b6 0x1f41058493055e 0x1ac4fc837b00b6) (w 0x245c0bf88b102d6 0xc40bd88f702ea 0x24a2018c05f11aa 0x2ad202dca19147a)))) (q (q (q (w 0x350203cc0b3005e 0xefc16f89ff0996 0x1f627c8295023a 0x11c7c284e30ef9) (w 0x209408681df03c6 0x2804322805b0f2e 0x35c55a802308f2 0x2e3c27c807d0182)) (q (w 0x4e447b89ef131e 0x245a023c9e50b66 0x272c023807d9eee 0x26ec00689511c92) (w 0x235403589f90076 0x1e4231803100be 0x15942e9827e808f 0x191472e408b93ca))) (q (q (w 0x17b458d409389ee 0x272c3ca81e707aa 0x1e402f806b06f6 0x135c02340e1808e) (w 0x336473b866e8243 0x100c17c8b050d8e 0x14fc12e4181864a 0x17b42ef81210302)) (q (w 0xdec098866d1636 0x11c03c805f00d6 0x852090c0e10a66 0x6dc0fa8ac103ca) (w 0x1b1c21980b71cee 0x17b4582863f064a 0x17c035837b1636 0x139c05bc04700f2))))))) (q (q (q (q (q (q (w 0x22c2090c12111ee 0x606132826f03f2 0x2eca049c6df0125 0x3f421d891709fe) (w 0xe4c0a683cd0302 0x191404989bb1d0a 0x744f285b30dbe 0xc44fc837b12a2)) (q (w 0x27fc070804700f2 0x82c0908a01097e 0xe4c1e8401d80d6 0x15944f280931376) (w 0xc44fc837b160a 0x12fc4ff80e100f2 0x1ac10581211402 0x17b400e40fd89ce))) (q (q (w 0x13fc612401d81fa 0x22c049860f1376 0x23dc460887b147a 0x12fc0908a01003a) (w 0xc403589f906f6 0x764ff80e1008e 0x22e51286b30519 0x1bd42b28b7504bd)) (q (w 0x2bc1448b1a81fb 0x20b47de88b10312 0x245c07e8711110a 0x1b544fc808b09f2) (w 0x22e1c088d513fe 0x132c47b80c308c1 0x184c1ce808b01fb 0x15fc3de840f080a)))) (q (q (q (w 0xdec2b285d3160a 0x27fc03580790062 0x7417789bb008e 0x1282045c05f01c2) (w 0xe2c50c8ac51736 0x3e72090c4f50c8e 0x536263861b168a 0x43465a878d00a9)) (q (w 0x131c3d088250ff6 0x138c6b688151432 0xc0038485018a 0x532001c89d09f2) (w 0x1e27c8eaf1442 0xedc17b80b711ed 0xe043598a011162 0x12a4252860f0082))) (q (q (w 0x1e8450c8a3d021a 0x1e40188831104a 0x279403589f913fe 0x13e446a808b171e) (w 0x26ec0708f77122e 0x2c6c2f6801d05de 0xc7a05bc04700be 0x182c45888f70512)) (q (w 0x27e44ff80b7196a 0x3ddc48b84f900d6 0x7417789bb01c2 0x23540238b1b0bda) (w 0x8c07e40b780be 0x13e47e3877504e6 0x1fec1d582c10006 0x263c02386d5000e))))) (q (q (q (q (w 0x22744f28f6b13de 0x27e44ff8f77122e 0x17c46a80e100d6 0xbbc4dd808b171e) (w 0x2da001c031003a 0x17c46a80030196 0xa240fa4003808e 0x2dbc229801d9162)) (q (w 0x3f8c5328a008117 0x209450c84a50d66 0xe0412e843b0a82 0x38403c80310116) (w 0x2e3c4f2806b13f2 0x17c46a80470212 0x17b400184e90186 0x22e02f80471636))) (q (q (w 0xa2405bc32316c1 0x7246bc40c585be 0x85207ec2f50a36 0x35e410181c9036e) (w 0x1e940a0414d9512 0x1a9415441818a7a 0x4f45d480190d6a 0x20943c387a7147a)) (q (w 0x73c6cf40199062 0x974054c2010152 0x22c421d82890146 0x9400c8de50a82) (w 0x12fc528872d1402 0xc6c10780cb0302 0x534382812b022a 0x23dc58d85ed01fa)))) (q (q (q (w 0x38408489e50116 0xc03589f90062 0x17c46a804700f2 0x97401280a88033) (w 0x10ec39680c50512 0x37942a084bf1162 0x17c46a80310a7a 0x3f403589f901c2)) (q (w 0x17b40a68705041e 0x1182012c00300f2 0x2a614d80fb024e 0x92c020808705c1) (w 0x57c0b08f6b021a 0x1e843d580a9122e 0x45400c80251062 0x3f40a687050256))) (q (q (w 0x22c47b8b1b0bda 0x403c803113de 0x1ac4fc80e10196 0xc023810913ca) (w 0x3f3a000c05f11aa 0x38400084f709de 0x13a427040018006 0x26ec00cce8505de)) (q (w 0xc023805f0002 0x11c02f80188003 0x379400e40198006 0x13dc322805b104a) (w 0x1c140958a010176 0x17b407e814d1986 0x27e407080791636 0x26ec08489e500d6)))))) (q (q (q (q (q (w 0x235400180470032 0x28c23d401d80be 0x16cc1e789510852 0x8ec122851b0b4a) (w 0xc4c25083190702 0x3ad435886b30dfe 0x11fc3228ea11752 0x26ec2998a010a4e)) (q (w 0x2b1450c84ef13f2 0x59458d4025947a 0x3e6451d825b04aa 0x3f7c2e58c45035a) (w 0x1f5c012874f07da 0x286408384e30eea 0x403c898f06f6 0x2e3c4f2806b01c2))) (q (q (w 0x235400180470212 0x13bc00c89bb00be 0x17b40a64001803a 0x1e452882f51636) (w 0x14f425f8003008e 0x13bc02f8001104a 0x9601880e1003a 0x6242f682890fb5)) (q (w 0x42403c837b1636 0x37944588003008e 0x441285410876 0x27e44dd805f11aa) (w 0x11fc277803100d6 0x14cc00c801d004a 0x13dc099400181c2 0x7627f8aea8033)))) (q (q (q (w 0x84a012c02b0f15 0x1b7c182802b847a 0x21a451e8ac50c8a 0x2372018c8710612) (w 0x359c4dd405b848a 0x62c4dd40799352 0x22e31b80a6810f 0x3cda051c1a10a55)) (q (w 0x141c21140a98f66 0x28f450c84150c9e 0x1b440a488c4818b 0x1d7c36088d51d4a) (w 0xe64397872d11a6 0x3a1446240e18a36 0x1b440058149118e 0x4266b788d481fb))) (q (q (w 0x3f601088c901fa 0x235437a86d91b91 0x234c3b18e431802 0x5c407084bf01fa) (w 0x8446484ff0a36 0x4bc1a1815281c3 0x22dc27484db1ed2 0x236418d831301c2)) (q (w 0x146c19188b9064a 0x3d2c31c831d0642 0x361c0bb889681fb 0x56436c86d100ee) (w 0xd0c46288d311aa 0x13475283990ebe 0x3f445b848b09d2 0xc8428d831301c2))))) (q (q (q (q (w 0x236401088c909fe 0xc7419188b9064a 0x231a070cf4b0c72 0x35400588330202) (w 0x134070875f11aa 0x3842708f4b0c72 0xec463404d863a 0x235407ec00b01c3)) (q (w 0x51a08ac75f0ec6 0xdd407e88730222 0x35bc46a86d90d9e 0x232c01088c909fe) (w 0x19433a80fc8223 0x236482981110212 0x13408a80211192 0xc8c45c8f4b064a))) (q (q (w 0x19614a8490809b 0x39240328e7f07fd 0x2b0c21380850232 0x306c446888f143e) (w 0x3d2c189830d118e 0x232c37b83231172 0x235c19288d90db2 0x12b435040fd809a)) (q (w 0x2af481f843b03a2 0x20b43c080b10b4a 0x22dc5e98a0b1126 0x19419786d9125e) (w 0x13fc7a5831b1512 0xc8c45c80fd1192 0x236402688d70626 0x196c04f4109864a)))) (q (q (q (w 0x282c4478ac30212 0x1b6407e88c909fe 0xc9446c831311aa 0x13446b83231172) (w 0x53a07ec6ef1196 0x22dc50a83ef045e 0x400c81f892f03a2 0x1dbc37480370b4a)) (q (w 0x235c36985330712 0x1b8446a8427118a 0xdc2084c8cb11b2 0x6cc2b788cd0abe) (w 0x4647248065054a 0x1db40428abd0c2a 0x109c46281091192 0x232c36986f711aa))) (q (q (w 0x19646c86e111ae 0x16b47d28229013d 0x6c3b488cd11a6 0x287c56181e100ca) (w 0x306c446888f106e 0x235c46c86e10a12 0xd041a1832f1196 0xc4c1908f4b067a)) (q (w 0xc8c45c804d01fa 0x173476d4065864a 0x1ac78f88c5013e 0x3f600d88d50aca) (w 0x6c07e8f671635 0x3d9c72440fd91b2 0x42478f8e488213 0x3f62b280fd1192))))))))) (q (q (q (q (q (q (q (q (w 0x18bc72485e707e5 0x11ba084c76d050a 0x235408488d306ba 0x233436f86d5172e) (w 0x235c032831d01fa 0x3d2c19188b9009a 0x236418983210636 0xd7476d4109864a)) (q (w 0x44646c88d71192 0x4460888e8f11a9 0x38208aca831189 0x2334642811502de) (w 0x316c0c988d31192 0x44404f850b112e 0x13fc49788b711a6 0x233436f88d71192))) (q (q (w 0x16d476d411191b2 0x390c03588d5118a 0x24bc45b8ac10222 0x1b7c08488c909fe) (w 0x19418e80fd119a 0x3d2c18d83210626 0xc8c45c832511b2 0x27a026c04d11ae)) (q (w 0x194c3e0406588d2 0x16747d4859e81fb 0x4460be8b1c8213 0x18a208acc5b0ff1) (w 0x49e200846101ea 0x2012095c203013d 0x1704417809f0172 0x11842d285b50b9a)))) (q (q (q (w 0x4be0dc809e8173 0x12da056cb550159 0x4c40388670172 0x4f627b87808267) (w 0x11820a3ce8f013d 0x2e4403414d9b2e 0x54e00089d8829f 0x28f42838415179d)) (q (w 0x3940a6415f90d2 0x66c23e82ca829b 0x17404f416188ba 0x1d541d3844a80bb) (w 0x5c672189c082cb 0x5f63b58755139d 0x3b4a0c0cc410e4d 0x19d4165418b9ade))) (q (q (w 0x23d405683c88343 0x5840b58191032e 0x1bdc5be8160832f 0x684683891509fe) (w 0x36c0a641b98316 0x13fc0cb81b911ea 0xa8c1d58d07122a 0x3ae075818b0342)) (q (w 0x341c0a6cb971391 0x27f2075c1a101d6 0x3ae6b080eb1a0e 0x62e17584cb080d) (w 0x27a075c1a101d5 0x2b6404f419783fe 0x135435f813e8343 0xb54066413f8a42))))) (q (q (q (q (w 0x1d043618ffd069e 0x380c75b41b996d2 0x1c1c5b48b950e92 0x1d5c32c83250e82) (w 0x196419281b883bf 0x176c00d89cb0eae 0x5ec58641b983be 0x16c51541df8996)) (q (w 0x2b1451e86531702 0x130442c8857143e 0x15846a98681098e 0x113437b86d50c2a) (w 0x16e2d886450dbe 0x27920f1c01b1365 0x27a0f2c5b10b8e 0x9dc23041f59526))) (q (q (w 0x73404741f9902e 0xf8c23082c50a5a 0x208c0fc802107d2 0x24fa047c8170016) (w 0xfa41f1808f1ade 0x1e72047c81707ba 0x39840758ab50016 0xf741f483e3011e)) (q (w 0x17cc04f408f902e 0x79e23681e6839b 0x98a0fcc01b1f35 0x1b7421341ff81fe) (w 0x83e36f85ac8407 0x5ca109c1930459 0x1b842c341738e02 0x8a614a900e8437)))) (q (q (q (w 0x195a116c6e10965 0x1b3414f42378c0a 0x92e1b184ba8477 0x1fda12ec01b0765) (w 0x181452c425f8d9e 0x9961ad8abe84c7 0x482137c4f51079 0x1b6428941218dc6)) (q (w 0x9fe16282dc84ef 0x21ba146c5a9094d 0x1b84208429f8b7a 0xa4e36f82928547) (w 0x312003c175000d 0x186c33e40c58716 0xa062438280855f 0x27a165c5f1013d))) (q (q (w 0x6d404f427d84fa 0x9d613a809e836b 0x27a144c289013d 0x17ac04f428b8516) (w 0xb862fa809e85bb 0x27a177c5e7013d 0x17b404f42f58baa 0xbe62ed809e85ef)) (q (w 0x27a182c5e1013d 0x7cc04f41ed83da 0x18e031809e83e7 0x27a033c067013d) (w 0x16404f406980d2 0x186030809e80b3 0x27a0e4c1c9013d 0x74c04f41cb8396)))))) (q (q (q (q (q (w 0x7460e8809e83a7 0x27a0dbc1b7013d 0x7c404f41ef83de 0x73e0e7809e83e3) (w 0x27a0fec1fd013d 0x80404f41fb83f6 0x76e0ee81da813f 0x17ea0dfc1dd037d)) (q (w 0x7742fc420183ba 0x57e36e815e83bb 0xbbc16380f31065 0xc6623085e3156a) (w 0x27a18dc12f0b05 0xb1418d431f8516 0xc641b18369058e 0x1bc455a43379066))) (q (q (w 0x7442cf43198632 0xc64079833686b7 0xcde03483d08633 0xdc60d382c5006d) (w 0x201c0e683371066 0xcde1b2846106c6 0x1a603481cd07a1 0xcfa1bac2ef0b05)) (q (w 0x6460c883799e96 0x2b2c56288690405 0x1a407988071046 0xd94402836308c2) (w 0x74441743938386 0x6f21cac1b70726 0x20432187571652 0x287c56283530b26)))) (q (q (q (w 0x104c36d886b10d2 0x184c0c8801305d6 0x208c0e3831b070e 0x20bc07983930b6a) (w 0x1b341ca81d10392 0xfa41b48461011e 0x201c0f681c307c6 0xd940f781f107a2)) (q (w 0x1ebc3f7419186c6 0xd8c2308191156a 0xf741b3808f0e1a 0x1bc20c8c1f107d2) (w 0x7b655a81c78596 0x398410285c106e1 0x200440c84f702c2 0xf8c1f483dd011e))) (q (q (w 0x11820f7cab510a2 0x53c10241f18eae 0x5844028e6100d6 0x7c440c81ef09ee) (w 0xfa41ee84611002 0x21441798ab507c6 0x53e1b1808f06ce 0xd340c181890265)) (q (w 0x13fc16f8905064e 0x1b641028adf0516 0x23c23088011032 0x17043ab8ab510a2) (w 0xb1c0da83370756 0xc641bf88051cc2 0x1184179814f1046 0xfa41ee836706c6))))) (q (q (q (q (w 0x23c55a885107c6 0xd8416180688267 0xd941b3836308c2 0x3de19280f6829f) (w 0x190c0e187570135 0x3cc4118bbb1596 0x1ba44348ac508c2 0x23c36d86cd0b6a)) (q (w 0xc4204dc14f100e 0x1db41ab835505a6 0x4420a7c5850336 0x125a088c2eb0996) (w 0x113c088801301b6 0x18c433814f10a2 0x184c1b3828b013e 0x201c2bf8191036e))) (q (q (w 0x118403582ef06ea 0x1b34386836906c6 0x3c144174063811e 0xd941b484610136) (w 0x1ccc4a388228223 0xda42cd86431176 0x53e04786f706ca 0x26c40c8d450f39)) (q (w 0x18c402808f105e 0x21a451e814e8137 0x44440c86d9084e 0x2014230809b05f2) (w 0xa2c230409b80c6 0xc946d988188223 0x24120a7c313011e 0xd543ce814f0646)))) (q (q (q (w 0x2144088819b0eda 0x1a440385c10136 0x1184031880506ca 0x18e0b082c306c6) (w 0x1eba034c2ef0635 0x3ac55a409b8596 0xd942cd406380c6 0x20641b484610cb2)) (q (w 0x53e0e48ac08223 0x44623082f90221 0x7b20c8c28b06a9 0x20cc23082c50582) (w 0xb3c32841ed80c6 0x1c3c1808a2718c6 0xe1c37184f71dda 0x59c08141ef8da6))) (q (q (w 0x6ac0f788190a62 0x5ec26586cb0dea 0x4e4009836708ce 0xb2c40388050ac2) (w 0x1bb45428dad0b4a 0x20bc1b4808f06b2 0x214414a849d0036 0x20cc23081ed00e6)) (q (w 0x341c230401380c6 0x152423e4073956a 0x118424384930ace 0x3f4a0b3c1ed06c6) (w 0x1b9415881b50266 0xa54230828b00e6 0x13bc298413383da 0xb7c67f892b1032))))))) (q (q (q (q (q (q (w 0xdc416380b90266 0x118407f890502ea 0x23c0f6824b0d9a 0x20cc039816710a2) (w 0xd941ad40b980c6 0x4ce23082f906d2 0xa34241860d10a9 0x2c1c1c38ac500e2)) (q (w 0x103448241679432 0x59c6a28b9910a2 0x34b41de808907f2 0x286456280e30fea) (w 0x21ac4348873106e 0x118404781a706b2 0xe1c40285610b82 0xdc41638133105e))) (q (q (w 0x208c03980631066 0x20141b882030172 0x208c03980631066 0xb1c034408f8172) (w 0xd8c1b481ed011e 0x1cc031883308c2 0x1a60ba827880c7 0x1a6a047c0f90171)) (q (w 0x3ac46640b985de 0x212414941338036 0x74404141679126 0x6ae755835a834f) (w 0x26a445889371745 0x1f9421f80e883df 0xfc1cd877d0ff6 0xb405540e98092)))) (q (q (q (w 0x186c57a402d815e 0x20843e284cf04e2 0x18a0f8c7c30ef2 0x92e1c8820581de) (w 0xde2138c29d00c5 0x7ec05781c900ee 0x2b3c04f42798512 0x2fec3db900b01b2)) (q (w 0x3660eb85a51782 0x23340ebc1d10e15 0x2c46b428d90d2 0x212c14684128527) (w 0x22e446285090b8e 0x1b443728bbf058a 0xbac02281f0851b 0xd4c38883ad065a))) (q (q (w 0xb0c36886951536 0x11637b8b810b8e 0x7c620981d710d1 0x142416186d10b8e) (w 0x3642b28f788597 0x18a06cc5a517f6 0x17612580e500ba 0x3640f8419b8336)) (q (w 0x1b4428482cb168e 0xb0c24e86750e62 0x36f452d805c81b3 0xb0c06c874b03e2) (w 0x127433a87310da2 0x4d4022405d851a 0xc545c087bf0d06 0x1fd44168309062e))))) (q (q (q (q (w 0x1e0450f8a19084a 0x21a443988710dee 0x104c4f3850910d6 0x52c48789a113be) (w 0x1b64368805d0a96 0x4140d2849d0cea 0x2c4d54045851a 0x16bc322823b1096)) (q (w 0x366021819a80bb 0xe1c209853710d1 0x1b4402e8509120e 0x11602285af0c8a) (w 0x17669c84d90249 0x41624580ef00e5 0x4961ce81d30b41 0x28e4072c0e50409))) (q (q (w 0x393418a80248297 0x22342c6858f1456 0x1b7c322884310b2 0x96401b419b8dee) (w 0x81607988c883e3 0x27c0cb827d0381 0x17420cbc30503a2 0x1bc406e8009020a)) (q (w 0x1ce0808072820b 0xd7a125c12f0011 0xbe404f4259825e 0x1bf4067428d83a2) (w 0x35c03140cf8c36 0xafc12981fc8597 0x3484122872485a7 0x15843288735149a)))) (q (q (q (w 0x15ba122c6f70dbe 0x6be36a8623035e 0x722083c4f7020d 0xbf40668229058e) (w 0x52e30f88c90296 0x52e0a581b901ed 0xbf406681c90451 0x7340e7831e8373)) (q (w 0x72442242f380c2 0x22c51d42fd8cc2 0x3b40b981ad0a3a 0x29412780a68117) (w 0x40c173854c814b 0x1b0c14e86ad159a 0x29406c81a7013a 0x3c03140a5864a))) (q (q (w 0x6d47a5400f8022 0xa2c0dc834f0666 0x156426981e68023 0x143c00740a78ab6) (w 0x29e3ae80a70a2e 0x36611582310255 0x3b618581b50665 0xc9407b82fd1581)) (q (w 0x235a0b9c757116e 0x6e407b41ad8042 0x7a417f422b8eae 0x113409084bd077a) (w 0x13f2127ca19070e 0x94c0fd42fd8882 0xa245ab4253857a 0xaf40a7809e857b)))))) (q (q (q (q (q (w 0x189a0a7c28900ce 0xbfe0ca835504ea 0x68c11c840508e9 0x2322057c077015e) (w 0xadc04741a38c3e 0xd6a11cc2f50aca 0x42215bc1a70d8e 0x74415b81098072)) (q (w 0x3a15bc1a70d8e 0x19643ab8457027e 0x234c2e388c4827f 0x44603081108617) (w 0x196417c8b95027d 0x1eda09fc28b0eae 0x7442b282f50212 0x52e3ab814a8213))) (q (q (w 0x1182188c1611195 0x132c591405980b2 0x2a8455d8cca862f 0x67c063405d80ba) (w 0x2cf407c81ec8633 0x7b601d8531090e 0x13943a7808b0301 0x3c24387010656)) (q (w 0x22e0f685210a3a 0xb1404580f311ad 0x6061be8cae8117 0x8ae01d813f0455) (w 0x14540a5408b8116 0x99c2b7414b83da 0x1aac4138837143e 0x1b346c385410d52)))) (q (q (q (w 0x225a133c615089a 0x22e40b5817702a2 0xf940c088cb04ce 0x3c29184ef0416) (w 0x4040f685210a3a 0x22c079830b11a6 0x390445b41518756 0x3cc45c830b02a2)) (q (w 0xeac0f6852309de 0x7b428a82050116 0x11446ba4151858a 0x52c0b582c502e6) (w 0xa2c09f80f3018e 0xeac0f684ef02a2 0x3746ea408b8116 0x22c11540dd890e))) (q (q (w 0x375209fc2c30117 0x3c243847909f6 0x7b409f85210a3a 0xc62045c08b058e) (w 0x153c1e5806700ba 0x23140e6837708ca 0x145401d828b01e6 0x148428e800f0a46)) (q (w 0x176161808b03da 0x13ec55085451a31 0x375421c849301be 0x3744628de306ee) (w 0x3c28a848700ba 0x22c0f685210a3a 0x17604581f1058a 0x22e32887391535))))) (q (q (q (q (w 0x13fc00e871f1535 0x198c123800e81bb 0x3ce35086990d7e 0x7942d381531351) (w 0xb74376413f93ca 0x117c235800e8297 0x54e270849482a3 0x3ce6ad862b01e5)) (q (w 0x961e1802502cd 0x1640aa80b502b1 0x3d2c0db80af00ee 0x1660c98289057a) (w 0x23a03bc27519a9 0x1c0c07940af8202 0xe641458d5b05de 0x8fc01240b58ec6))) (q (q (w 0x209441686ff0c32 0x299442e8f7b1c1a 0x962d386450a82 0x3d2a079c64304b9) (w 0x920aacbd304fa 0xf842fe402589fe 0x1bdc27f8d1e82b3 0x18ac7098ce282e7)) (q (w 0x1d8c14580b505de 0x7247a58f48816b 0x11c4033831f15c6 0x3a033c28b039a) (w 0x48a0c0c4e709b2 0x8d401680ab04c2 0xd541918f4b0466 0x1db4239819d188e)))) (q (q (q (w 0x9f419383508157 0x77a091cb2b0306 0x52a0efc6d505d6 0x34b40ac41e58eaa) (w 0xba441b8a1f0612 0x2d24413882b05c6 0x18542b0844d1646 0x1b7c0788d5282b3)) (q (w 0x3c630a87910c8a 0x5560ca815505fd 0x1d20f6c5a71c4d 0x33ac63141f18756) (w 0x8160ba84ff19fe 0x75c45888251bc9 0x1dbc26588f70426 0x13dc4f2815d13fe))) (q (q (w 0x28044fc853302de 0x235405789a91376 0x167433481aa8457 0x159417a81d11ef2) (w 0x8ce284807c8357 0x6ac4f282359096 0x280405789a91376 0x3934068423f93f2)) (q (w 0x215c44881190ca6 0x141c423887b106a 0x3e942b08761095e 0x185437b86d51096) (w 0x24dc0bc810c81a3 0xe040f742479162 0xc4c32182bd04ba 0x204c4498db11a42)))))))) (q (q (q (q (q (q (w 0x15bc1b7855f012e 0xbac15288f71e66 0x1fb441a811905be 0x245c28481d710f6) (w 0x26ec12089ef1eee 0x1bdc36a88d5015e 0x18544d48ff51402 0x844ff89f913b2)) (q (w 0x3fd406889e5012f 0x844ff823f13b2 0x27bc4c7822b1396 0x26ec1208a0113f2) (w 0x272a068c0af1352 0x57401089e502de 0x34208cc0af1376 0xfdc6ed40d1977e))) (q (q (w 0x8ae268868f07f6 0x59c3598813140d 0x8fe27b838b0146 0xb341a680910a35) (w 0x844e583230312 0x1540d885728123 0x320c086838d06e6 0x5ec064878d0fc2)) (q (w 0x27bc4c7822b0ff6 0x1e5c11f85610dae 0x191442b8579106a 0x13dc3a688251bca) (w 0x26ec4ff80211396 0x1fc48064055815e 0x223c1838af1057a 0x15426184c911ee)))) (q (q (q (w 0x1d344128de51162 0x44ec83ab0482 0x27fc01089cb09ee 0x2efc50080af1376) (w 0x27fc0ae89e5027e 0x15605789bb11aa 0x65c4128de51261 0x280400084f703ae)) (q (w 0x163a115c0af1376 0x21ec56286b9038a 0x7163fd87b10142 0x376a11fc70d0005) (w 0x28a130c3f707e2 0x99e37b838b0a0e 0x18a405d8a0d03f9 0xafc1918f4b0682))) (q (q (w 0x65c499829d00c2 0xc1405781d102aa 0x78464c4155832a 0x22ec0e28b8b111e) (w 0x185432286f709ee 0x71613385610b4e 0x70c189809502a5 0x4c41758877043a)) (q (w 0x12fc4f7898f1d7e 0x98405789bb04ce 0x191430a85a70ac2 0x27bc4c781c50daa) (w 0x98405789bb0482 0x191430a85a70ac2 0x1af204ac6d51402 0x132410f888d0542))))) (q (q (q (q (w 0x158404a85010962 0x26ec120823f13b2 0x280437b86d5015e 0xc842758bf6812b) (w 0xc142b284371ef2 0x122c0a9413183a2 0x4c40aa81971266 0x2544f2822b1396)) (q (w 0x34402a84bf11aa 0x98202acbbf13f2 0xa24048409587f6 0xd1c4588931122e) (w 0x1d344128fbd041a 0x272c4d484f7177e 0x15446a80210232 0x26ec4ff815d13ca))) (q (q (w 0x24650089f9015e 0x1fd442b8f2b0979 0x3462238849158a 0x59c0518813170d) (w 0x276402181aa8233 0x54e4e589e5015e 0x54c2b48043012d 0x20b41f589cb13ca)) (q (w 0x1bdc36a8715110a 0x27e402a8a010122 0x25e05789bb1352 0x27640a9cbbf0355) (w 0x8364f280af02cf 0x28f421283090a3d 0x18545bf887b1106 0x27bc4c7820d0b7a)))) (q (q (q (w 0x27e402a89bb0482 0x2bc4d48a010dee 0x24404b82e905c6 0x27940578152841b) (w 0x1f3c44582ac82a7 0x3fd41b68a431c9a 0x20e4184815313b2 0x22044418a3d15ee)) (q (w 0x186c223871110f6 0x26ec12089ef041a 0x1bdc4fc86d500aa 0x235405789a91402) (w 0x24404b82e905c6 0x55411589ca812f 0xc4c1918c2082a7 0x65c499829d057e))) (q (q (w 0x1b5405789bb03a2 0x2efc38680031402 0x2efc0a988d482ab 0xc0aa82eb11ee) (w 0x2444fc80550e1a 0x4d204bc09713ca 0x2bc4dd887b1432 0x36c410d8184826b)) (q (w 0x140450c8a3d0fe2 0x4d43c8816682a7 0x2444fc80550482 0x26ec04b8a0113ca) (w 0x4d45bf4155815e 0x1bdc386800313b2 0x26ec120809702aa 0x28040488055015e)))))) (q (q (q (q (w 0x8d44dd409793f2 0x99209ac9a9015e 0xbc40d988fd003e 0x276430a856103da) (w 0x1c344f78003027e 0x141c1d585890dee 0x220451e88390c1e 0x1b5405789bb10f6)) (q (w 0x1e4400189d8803f 0x4d4386801f02ab 0x280402a8091012e 0x287c0aa401f93f2) (w 0x4d400f84c9111a 0x15405789bb012e 0x27e450080910e1a 0x13bc321885c803f))) (q (q (w 0x28ec3098cc319ee 0x371c47b817b097e 0x26a401089cb089a 0x12a47f5891680ab) (w 0x2bec41289371432 0x5ec22680551646 0x4fc47b89cb070e 0x5746e3802113ca)) (q (w 0x27e44dd89ff14d6 0x2bc4d4801f0e62 0x13e403e405591aa 0x25e05789bb0123) (w 0xdac215803901e5 0x125424989d907ca 0xadc36386c905ea 0x2efc4d489f9034e)))) (q (q (w 0x2bc22684cb11ee 0x7c25f89a913f2 0x1d645df80a48073 0xe409ac9cb01e7) (w 0x2be201cc01f00aa 0x22c449b836b02fe 0x1b242d282bd0926 0xc944d481a7056e)) (q (w 0x113404b8bbf02ab 0x2bc4d4801f13f2 0x23dc16f84bf11aa 0x2744e5416785d6) (w 0xe417588f702ce 0xe600f89e500aa 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,136354811420792),(1,1135043460908785784),(2,125906028175412),(3,2535593389368748322620184807596057),(4,11007107124),(5,16979533911),(6,15504023604),(7,14631420108),(8,140753662017576),(9,1153058403603497047),(10,9408920465210988462200),(12,21104030033899525819792409015706091549),(13,2040039),(14,14093884494344469569567),(15,9372063014103636967477),(16,2072801),(18,21103786607845174016140734137542901791),(19,61146779990770191806619566153929130000),(20,139104395599924),(21,7464813136390581461053062255345711),(22,7674638256168252833927),(24,113945944480637461352546351),(25,1044949476249731207),(27,66527970263092),(28,614090802414107736705172480053),(29,1966295),(33,1843241),(34,60452120723882431667167285),(35,1117018615159128116),(37,33854018585800178959499308),(38,12819038232),(42,74962256154065886096850997),(43,1135037413527748797),(44,4868345349122356972548200198185000),(45,21104030014092485154350856366438498357),(46,17114521721),(47,15369576601),(48,110510113611816),(49,1196166),(50,125906698272808),(51,9445872508949656379432),(52,34155954870289455863029785),(53,16175112393),(54,17114603739),(55,1540295950257053783),(56,487305287043602413890328299680920874065986),(57,14429601912),(58,16107044936),(59,140750106255400),(60,103372308125991633848950878),(61,14362001432),(62,16643981342),(63,11007139892),(64,17047003262),(65,17114218662),(66,123703179214920),(67,1117016417008222294),(68,99135754586070623149301765),(69,4259615213976105121872004117032728697103548447),(70,8781505959783715446919),(71,1761414),(72,1116958684795887703),(73,314474553079777631738553622560),(74,287236245327364463160044789837),(75,136347495702623),(76,139104395952180),(77,136905372737576),(78,140203840512157),(79,1044931881714384936),(80,4237311749177297981555786200275051154778791982),(81,38387896287281850947977286),(82,77380661375804778314375208),(83,1153061707440529568),(84,8194979880610552248876701187375110),(85,132506252083345),(86,1080973871396167761),(87,215),(88,871558452529520404046543454232),(89,15369576595),(90,9335169526511141060648),(91,103365905473681),(92,72846562344935913623519272),(95,140200283308198),(97,1031445274437066899),(98,124826276911221665302241359),(99,140203907219616),(102,12685000756),(103,63144982739655388234294234751724757062),(104,888875104420059277859792461897),(105,97867541930036),(107,10000425012),(108,1067480666646577192),(110,34894767858756205732264279960763345557466126843935),(111,10537312308),(112,131951596584984),(113,8376892688969767052955846304800777),(114,153),(115,139104396026033),(116,29962043701684232370269960798107313023407433596937),(117,2039961),(118,139099831173160),(120,2576175539736601690325922993635401),(121,77078171666484089087787061),(123,1153061708514508988),(126,1000370404307623117354906796076),(130,1121506268646670388),(131,12618144960201368461319),(132,9408879935014238224424),(133,1153061707239014572),(135,2576175538225075449395465035399212),(136,8523301065852458090536),(137,299616552525263439123412410385),(138,1153025970695037073),(140,2576158207669025284393076144136262),(142,103366039601204),(143,136903559970902),(144,124825760307802113252712527),(145,1153024869371453480),(146,8781695141206379520040),(147,8855401030164648468532),(148,314473344043282056266748518429),(149,1044931881580167208),(151,125905154768936),(152,9372026980363983724584),(153,16710942744),(154,631424382291837617672830058549),(155,86441664509200697687007261),(156,1286196),(157,15089733919008555704326),(158,38388007003775639711572030),(159,1117019159479066729),(162,16980090932),(163,16711983144),(164,314473344264683517546634403869),(165,140754200338472),(166,136905304703072),(167,8560194578190475337768),(168,123709689569425),(169,8376949640861404143670190441709612),(170,190836309621336868469988482249707715218473336229396505),(172,170159960915535338625214610408742555394080),(173,574473397533615120672154124341),(174,1139537709519003701),(175,513182366088770383983095915480476465832006),(176,1253428),(177,7707630123941009637078583111696412),(178,1148554809076859040),(183,4685981958111478079561),(184,1121528813399605344),(185,314474553079777631738553171999),(190,141303955308640),(192,14832746653),(195,9445872497402972512308),(197,14020088505352818434077),(199,4353868500592926916637),(200,1153054008509988904),(203,8523422693278899150888),(204,1139536064412590180),(205,4638727885508245064030480805139944911340371999),(208,1085478022256066600),(209,15033171992),(210,548888),(211,140203236147240),(213,76775645023141755545518120),(214,123705259687960),(215,107599010100150317097590829),(217,107598678099293235598630948),(218,95118829191208),(219,125905692565544),(220,12684001320),(221,314468810017930061362114166815),(222,1153061709118554284),(223,125355869642793),(224,125355869642805),(226,95044101763244070989840180818911152047379531610628136),(227,16712081448),(228,11745419304),(229,96218475716648),(230,132506789158952),(231,11208286248),(232,15503515688),(233,127004801294376),(234,7895909093815544946774),(235,15238051006223309529128),(237,1035923583015108649),(238,9150666052579048063017),(239,37783433305404294717218841),(240,3449191),(241,136903559790678),(242,140204444524584),(243,123709689569481),(244,14020088513050675093573),(245,115457101795697490986917919),(247,6653244428708837631189820144926745),(248,16107774064),(249,128104984272936),(250,16711753768),(251,12987070831176628543513),(252,141303955308646),(253,792724804889280552),(254,1044931881714614312),(255,1302614),(256,8855486620552901754921),(257,1693419987123494985),(258,42538865883682103891220059916001861657),(259,138555176222816),(261,131956228079773),(263,38388006967746293205286953),(264,933444573054567718107344601165),(265,17181155473),(266,12483674284),(267,262473514794756239832709087236),(268,114861087508177387602190381),(269,14093884498192559169583),(271,38388006967746293205286972),(272,504463087085592613),(273,12987079838375883300889),(275,1135024762164027444),(276,11544084532),(278,14093884498192760496175),(281,1116962534630088791),(283,38085258954455229361668140),(284,127008962699304),(285,4686036011203483730014),(286,13577312602188096593959),(288,139654620700759),(290,34897343597550057887119129673395410492580658888748),(291,693321382779975274755147374612),(292,76170591781490887186694300),(293,125904349462568),(295,20741873772389867703625679998376841146869776590512146065408025),(296,68629447691196030220593185699278733384),(297,860291443683557416),(299,1159778962943774404862602389654696777102917657),(300,125904013918248),(302,72544330867513709645332678),(303,1032480380771010924905849700397),(305,277332120254960645426268094510),(306,32039854985043498058162180),(307,38388006967746293205229647),(308,519972560685220440430326427030716512968734),(309,12684861492),(310,7748786679091591310113873104453710),(311,31435650370187261385113608),(312,1466502),(313,3579091739247999762464),(314,11879702568),(315,7646782895130054720405976321114141),(316,62870193872679155591610408),(318,11879686184),(319,2576175541247500710423878523133977),(320,116009081176198),(322,16174760113),(323,72845197002109745213046920),(324,11879456808),(325,16174686248),(326,1085494515601571880),(328,623991300413729154540505931863),(329,684615321202122776),(330,1466420),(331,12550823988),(332,12013690932),(335,309519165702432890982991708228),(337,4685909894469454905376),(341,436896997912944672),(343,812186593374793230410540695601),(344,103366039732276),(345,9445872508401713119451),(346,97867541938228),(347,9408884439713377222696),(348,6653432572926306143540192479879238),(349,12986944724889437282336),(350,855787293830684712),(356,1589875680345833559),(357,10000318516),(358,5030473384961714991453310915715153),(360,188024743452742),(361,8560140528398481260584),(362,15503605935),(363,467979722856854997704817434656),(365,140203907678439),(366,136904835899432),(368,136904835670056),(371,702645114753835061),(376,13134644792563942072388),(377,132504641134632),(379,128108474212392),(380,132506789404712),(381,9445872508950931685533),(382,12987016787981033013279),(384,37783285731457754636795936),(386,128108608430120),(388,3481969),(389,8855337958877063618584),(390,14429650968),(391,16711024712),(392,125351036878872),(395,106390084321065883868069917),(398,15369494580),(407,10201251864),(408,127005539819679),(409,12617809972),(412,12819243060),(415,855780697901891741),(420,4464634540025174442057),(429,1044962122311188520),(430,8855473066865884733464),(431,11007066164),(441,1459208065542299657),(450,108203214796074095909396553),(452,1693419988264558693),(455,97868145918004),(466,140753662894237),(468,1035945575865442438),(470,940940819941250617650820399181),(471,38388006895683748143300637),(472,1135011021691519029),(475,37783433305411991298613273),(480,16979886132),(483,12986944728737794744349),(491,314473646385435442613838397520),(492,15053020595190753755202),(495,125357748543540),(496,14020088505353087230043),(499,140204712886324),(510,140748159852596),(512,12751790132),(515,1711436585126035516),(517,35667628653645655765082144),(521,1693419988130267223),(523,136902686973977),(525,14093884498194371043399),(527,14765154356),(531,1693419988264460361),(534,1148548761762906278),(538,32702415027626060132378026855025646915023186231302),(539,1044962122311213191),(545,7674638255618497036428),(552,8486403077402872586264),(563,140753662902324),(571,34712080154090341327987238397894703216697601900590),(572,17113866292),(582,1008887686834323484),(591,37363895547520873333259524109595395623388837290013),(593,188022797295686),(596,1540284404713701407),(597,14966915271),(602,123709420404822),(603,309521584181288440345229762577),(606,99136086636478846428848196),(625,1540295950055694355),(632,11678154804),(633,12617670708),(637,81922609283096),(646,846758102799622196),(653,16980091054),(663,1080989263015518260),(666,12987016787982040137801),(667,15237506058024617959494),(681,1080932088410931287),(682,11945893927),(689,6241689621),(714,108205022599515166208704582),(716,1117016417478754424),(741,17114833103),(743,1253462),(744,1049454175321366676),(747,1085495618804056136),(750,16107044894),(759,16711123040),(763,16711950460),(767,106389641527147773230243913),(768,2353026940507877404997256078737476),(769,33854018585804027250196524),(773,12987070831177568067609),(774,1012738319093439253098075930628),(775,14093884498193834369118),(776,115465033918169381509677135),(788,963857191877648518),(800,1135037413527748780),(808,314470321470415540720478142508),(809,1711436585125765173),(814,107602515179684354985713700),(821,12618144960200965808201),(822,1135030266232430748),(823,1080995317645164718),(827,14093884491595489370191),(833,119998505701174801838186500),(837,106391228194838840603238431),(842,309519165997544756919495245870),(861,188022797295667),(883,124830151204883445431672919),(885,1080990367828746281),(889,34155954870293305093595168),(901,15238051027666000920663),(903,314474553190431071833931874336),(907,1711489362825150524),(912,15033171998),(934,15237582624166085640279),(936,17114800369),(944,124826276857169123924959305),(952,14020088509750731038780),(958,1842008532686258180),(959,3121495),(960,4686036011203080994878),(962,15385147571205036466236),(964,124826092412252981700476978),(967,1008928926440464542),(968,14020097521898996146268),(969,9297807599670575439881),(970,125909182669001),(976,3547417),(979,3547421),(981,3547423),(996,9408879933364500742215),(997,3416373),(998,7748727289404285895216090713956439),(1001,8265145769249180598430),(1004,15237582618668124790857),(1008,3252549),(1009,106394844035934000012558368),(1012,14942340130748496445506),(1016,1540295949854367775),(1017,3481929),(1018,3514697),(1021,14610298737421724516418),(1023,126035128804232467466305562),(1033,3514711),(1046,3514721),(1049,83572682702872),(1051,3416421),(1053,3481957),(1056,2535603293493525574025291447631910),(1059,3481959),(1061,4685981958111276752969),(1062,35666890761363059643039776),(1069,7159948112750666827519011227639817),(1070,279807698323500492044639010848),(1072,114852565098911131977089069),(1078,4612231011163079073852),(1087,4464634540025644245065),(1102,4612217496515839189024),(1117,14093884498193632993367),(1120,14020097521897922011165),(1145,14020088509751603200059),(1168,9298185900393027739715),(1176,9150490359409638965264),(1177,9150490364358582796328),(1179,9150485859658302169097),(1183,1117012568181407864),(1189,77380144848956865694474416),(1190,88521222914078),(1211,2251609936497299083896645445173292),(1213,77380587633869427754893516),(1224,16644251768),(1251,1693423287000694837),(1285,14093884498194169839678),(1292,3383639),(1293,60450460408816211336028227),(1295,3416445),(1296,3121505),(1298,309521886338974382107604516896),(1299,37783433323428041827393568),(1300,1071984270166614182),(1301,14093884498193834369086),(1306,57430543936511419664228425),(1309,1153061709319864540),(1310,3383679),(1316,141303955292256),(1322,1116981226327769118),(1323,141303955308668),(1326,9445746397716005118153),(1329,314473646569911886701293961248),(1330,314473646385412920766806753312),(1332,14020097521899533074524),(1333,141295700902008),(1336,8596867351469420511256),(1345,16711983305),(1352,309520072839514945129158246432),(1357,262470492037476332793191841836),(1359,140754468946077),(1365,5756068777312087449624),(1366,9445872497403912134830),(1370,136349240836216),(1374,8855464059666629992472),(1376,12685000861),(1378,3383655),(1381,13208332683068834390054),(1383,1076477972109123721),(1391,4686036011203080978492),(1397,14093884494344268242975),(1400,3449175),(1401,3137879),(1403,3449161),(1405,257520848017045989606123896840),(1406,257520848090832965900962103304),(1410,76171182117838041390874820),(1411,1540287703248609299),(1414,309521886338924839761984585760),(1415,11990861078954968186946),(1420,83572748959768),(1422,309520072655047512638869700640),(1429,140749300818077),(1431,14020376746176210149477),(1432,77077913376036608451936413),(1436,88517128732696),(1441,257520848017045989605989679112),(1444,309519165702428384634585186336),(1449,257515709381291294091886362632),(1455,1148548759614873695),(1459,15200680120022714261529),(1461,14093884494344268259387),(1462,7674638256168252850185),(1463,3579091736498750930976),(1472,14020088513050473570349),(1473,279805582297442758076450619465),(1479,136354877857879),(1481,3121509),(1483,2040033),(1484,12618144960200697258015),(1490,11946737823),(1492,14093884496544566927454),(1499,16644759672),(1500,16643981398),(1502,33249297426088229769625638),(1503,136349642825769),(1512,124825428261900238379884582),(1514,16175079581),(1529,8377269068684285231402575121276998),(1538,8855401035659521876039),(1544,1080990369707925609),(1548,127006345150599),(1549,14093884498192089202719),(1553,886400735498763035596462563366),(1556,16040476847),(1558,108203214782563847118823462),(1559,1144046262788169905),(1571,140750106132625),(1581,12483698833),(1585,314474553264218049228617269280),(1596,3137817),(1598,76170738873498934113280067),(1599,14020097521898996146236),(1601,33249297426094277889024070),(1604,14020088509750529450013),(1612,108203214755541699464142895),(1618,107598678076773038438522948),(1624,99135754491495030974652441),(1633,17114833118),(1636,8486204919017993150497),(1639,126036604642849102045700197),(1645,140203907596460),(1649,1139547059999326328),(1656,125358420066452),(1657,1540287703248683081),(1659,17114833134),(1664,13134590742770001485897),(1667,2040049),(1670,881448370804924729788667142221),(1672,8560226109437932347527),(1678,7727890247903576009709022910128169),(1680,14093884498194169970782),(1685,1153024871183392913),(1697,12986944719391476154397),(1698,38388007003775089955758153),(1701,309521886338974382107604000793),(1702,16712081609),(1704,77380587633869427754893521),(1712,2089209),(1716,1860043277261791305),(1717,1540298700445433943),(1719,2072825),(1725,4686035998005518393373),(1729,13872514559911377379401),(1730,16980517024),(1741,37178822821652089652568096),(1742,2535593389368158013301776670228512),(1748,309521885637935054162340839456),(1749,5829873742162616893465),(1758,1144031963700273247),(1759,1085494517682479270),(1760,17114800360),(1763,17114833053),(1778,12987016787982039588881),(1790,125907571474579),(1796,9297861653862831333392),(1800,77380661380308926490812592),(1804,107599010140683813456879657),(1816,17114833145),(1825,16712081637),(1831,72241878047169870420320452),(1844,12986944728737324982289),(1846,131957436235919),(1849,1855536379099578448),(1850,16980582632),(1852,138003474841748),(1854,279805884528888644087987830792),(1859,1148555360645005502),(1862,1153061705090981983),(1864,115457101809203891151839319),(1865,140754603163870),(1872,14094852773213029195807),(1879,1585320401457225760),(1884,262470492037476332790507159556),(1887,262472305979671133941301526556),(1888,933445177517486532621052477519),(1893,1540300897388216351),(1910,314474552969101674194794111049),(1913,279808000370424893023302664236),(1925,88521356574736),(1957,1564844),(1959,107603142224867673034735652),(1961,15235268774),(1969,15033688160),(1973,4169428084752130891808),(1979,16644300920),(1996,77380661434356521609183406),(1998,35666890761360860283920409),(2000,1148555360644874399),(2002,108203546837467422882717769),(2006,309520979644560129890420490272),(2007,107600485893726007131431013),(2009,16912736380),(2019,262474421489161483201370275844),(2029,1153060607593250976),(2035,127008962584740),(2042,9150666049822886010953),(2055,11946786982),(2059,109961364504713),(2068,1148545463832322223),(2071,12987079847173117173777),(2079,8486529178192438960152)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2743052 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2bc4dd80911395 0x24600f89e501e6 0x286438a86a91ad5 0x14e44138825143e) (w 0x27e405789bb089a 0x7c4d481350daa 0x82c3e481ee81e7 0x55436385a5057a)) (q (w 0xc940e881a7056e 0x2efc4fc89a9089a 0x113429c882915ee 0x26a400f89f91396) (w 0x23dc16f88d5015e 0x23dc04e80f305d6 0x279404880f305d6 0x2efc0844091803e))) (q (q (w 0xe4048805481e7 0x3ddc03489168073 0x235405789bb1396 0x4b202ac9a913f2) (w 0x245c52a816901ea 0x1d0c384806d0a66 0x2db2034c759064a 0x4340ce815118b6)) (q (w 0x5b429b8797048e 0xe1c47b80c900d2 0x1b44d480af1376 0x1d1432187430e12) (w 0x39b404e83250eb2 0x16c42c488d50e8a 0x1d6419289a913f2 0x1a600f803900aa)))) (q (q (q (w 0x7bc0ce81510ab9 0x166403c88110fe6 0x1b403484ef0a2e 0xe1c46a80550eb2) (w 0xe42d880af1376 0xe600f89a913f2 0x69c14e8111032d 0xc5df80558e62)) (q (w 0x27940ae8039003e 0x2892034c0af1376 0x110c45840919b36 0x14a40bd885d08a6) (w 0x39b412a8613081e 0x23dc4e584ef0c86 0x4fc159897b1aa2 0x172c7cc8a3b0002))) (q (q (w 0x371c0108cc319ee 0x27e44ff8a6b0e02 0xbc2084c3250e62 0x1e8441b810d06e6) (w 0x702088c831104e 0x64c15e82790606 0x150445889310876 0xa9c0d9412d9bca)) (q (w 0x4b44138111106e 0x3dac3fd87e1177e 0x3ddc48b817509f2 0x130426384cb11ee) (w 0xeac4dd89ef131e 0x276430a86d5064a 0x4244fc870d0006 0xe40348589097e))))) (q (q (q (q (w 0xe05788d5003e 0x654096c2e70c51 0x1d640538015031a 0xe400180159396) (w 0x338a001c0af003e 0x4264ff81090b96 0x25c048817500f9 0x1b5c00189bb0dc6)) (q (w 0x1a42c481090c2a 0x27e405788d5003e 0x5401c800113b2 0x600f8039015e) (w 0x120c3b8877f19e5 0xbe47a9835a8007 0x3ec031401583a2 0x60c19f401f81ea))) (q (q (w 0x1fa41da80a88073 0xaac5b7818f13b2 0x27bc4c780b51a86 0x10f475c4069870e) (w 0x14ec08d811707ea 0xbac26581410286 0xfc024806913fe 0x27bc4c780c9021a)) (q (w 0x13e446a81750002 0x2bc4dd801f122e 0x13a403b82fa807f 0xee2024c763060e) (w 0x113c086853b0ac6 0x1a64d488b1126e 0x184c31180b913b1 0x43c21d82e90e26)))) (q (q (q (w 0x2dbc37b801d0c86 0x31c50087e31a42 0x1244ff86d50326 0x263c145803f11ee) (w 0x13e446a81750002 0x26ec1c3801f122e 0x224c0348bbf015e 0x287c3f98847104a)) (q (w 0x286440987a10f4e 0x1e440a880d1022 0x5d44f28b8f070e 0x7c48b84f911aa) (w 0xfe05789a91376 0x214c3418af304d9 0x4343f487fb0196 0x21ec3cb8825075a))) (q (q (w 0x1bdc37382ab113a 0xa345008241007a 0xa2c17c81d1056e 0x433a89ef131e) (w 0x245c27c88d502ea 0x1b542c489a9003e 0x26ec01f815d13fe 0x67a01fcbbf015e)) (q (w 0x1d8c0248d8500ce 0xc94500404993fe 0xaa445d82df069e 0x3f1c34f81b10c86) (w 0x27bc2a08eaf0876 0x19e36a80af1376 0xaa400e82e90115 0x263c03387571402)))))) (q (q (q (q (q (w 0x3f1c0d8838b0daa 0x26ec4f784f91d5e 0x3abc7e380cb015e 0x12a435d87f109c6) (w 0x1f2c50c8a3d1062 0x27bc3cc87970f42 0x245c27c88d502ea 0x2e3c4f2828b039a)) (q (w 0x14cc01f80491376 0x27640578001003e 0x23541db88f680cf 0x1244dd891709f2) (w 0xfc057801f0a66 0x8bc14340698002 0x4ac45881c10326 0x32c086803d0082))) (q (q (w 0x1acc0348a271f8e 0x12a43f884e3094a 0x13e446a817513de 0x279414581cd122e) (w 0x14cc02489bb171e 0x19c4ec80af003e 0x106000803f00d6 0x13e446a860b11ed)) (q (w 0xfc02489bb122e 0x2bc000801f0a66 0x1944174886080cf 0x1b5437b88bb003a) (w 0x1d5c59880f680d3 0x227475780691402 0x287c412889300ce 0x1044068a191026)))) (q (q (q (w 0x5d44c7806b13b2 0x73448b84f911aa 0x26ec5c789e50516 0x7c299803f0092) (w 0x55a020c0af0002 0x2b047a580bb045e 0xb5415f80d50302 0x24cc6bd829d11ee)) (q (w 0xa346df81fd1402 0x5744ff81d105b6 0x40e6828b0082 0x7c48b80af1376) (w 0x20a01fcbbf007e 0x1d1436186430b2a 0x1adc27783251d26 0x2e6467980791402))) (q (q (w 0x91c3cb8a19158a 0x2f5405588f70192 0x245c4f28b8f070e 0x235405789bb003e) (w 0x26a401f89cb0eda 0x405a020c0010516 0xa2c020828d0156 0x2efc01f89cb0002)) (q (w 0x43463c873c8083 0x3641a7803d0626 0x393c1bb864100ae 0x27fc37b850900d6) (w 0x2bc4dd8b8f0042 0x73434f86431296 0xa2c3b6804108da 0x2f5447b816d0192))))) (q (q (q (q (w 0x245c01f89cb0002 0xf2a024c8d5003e 0x38441d4893f0812 0x252c0248a0100da) (w 0x2bc0e6828b05e6 0x272c020846d0eda 0x1265df8001007e 0x1ac0fe82310381)) (q (w 0x175c145894b03a2 0x1db402083ab0092 0x2efc000803f1396 0xd1455640019322) (w 0x14d201fc34b04ea 0x10626588c11442 0x2cac09182751581 0x15e13e82148093))) (q (q (w 0x1a1415c8647161d 0x3eb46ce40678d0e 0x2e0c3c2882680ef 0x2bf203cc44d0a72) (w 0x2f4203ec3870b72 0x113c03e408b8b72 0x1d64053405180a2 0xf4c617809e8123)) (q (w 0x140c08d87fe812f 0x2a601089fe814f 0x1b5417584cb1619 0x23ec0b788e68157) (w 0x266a05ac8f511de 0x26e44df88e90082 0x27f403c89ac8083 0xbac26583af13d2)))) (q (q (q (w 0x6c0578041016a 0x2aa05cc6d50002 0x26e4474899b089a 0x205dc4f70dee) (w 0x2ec02040cb9ade 0x27ea020c9bf137a 0x6c27b80b90522 0x2e605780410002)) (q (w 0x39f44ee8053028d 0xe1c2d884cb02b2 0x265c4fe89ad1406 0x2d405c88d913d2) (w 0x400d80af0082 0x2ee6de86f28173 0x23a4463817b0081 0x39f4358885a8083))) (q (q (w 0x2e606580b881ab 0x234c462816f11b1 0x2d405c817b1992 0x400d80af0082) (w 0x142439040418196 0x270c4d780b99096 0x1044e4899d139e 0x106000801b015e)) (q (w 0x10602080eb0001 0x32e0208e310001 0x36603c84ef02c9 0x5ec0fb80d503bd) (w 0x132c2d88387089a 0x1a54779802a81ab 0x18745628309070a 0x1aa435886f90df6))))))) (q (q (q (q (q (q (w 0x2c7454888251056 0xbac26585430156 0x11342d8817b0daa 0x25d44d988c7137a) (w 0x6c05789b90b9e 0x7e40a5402b8002 0x132c5a489d10582 0x6c46689e705d6)) (q (w 0x6243c98b528213 0x13bc27c81651232 0x264c4ed856104ae 0x43e0f28325070e) (w 0x43c36a8c7d01a9 0x3242d8844d03ca 0x3a1c3218c8281ab 0x352087ca350d86))) (q (q (w 0x8f42c740d58582 0x1a547798ac50612 0x186c412882b09ea 0x1e435886fb0c3a) (w 0x2ac1808b1d0a86 0x235c36a82eb0996 0xe1c2d880d5034a 0x113439881090dc6)) (q (w 0x132c19280d880f3 0x332446b86d505d6 0x6c03c816b02f6 0x2bec42d81f680f3) (w 0x245206ac17b0996 0x21240c488130952 0x10f4144807106aa 0x158406a80ad088a)))) (q (q (q (w 0x262c39881e513ae 0x6c4f186e3109a 0x16943aa817b0996 0x30143aa83250dda) (w 0xb04469801b13c6 0x27ec4698001015e 0xac000804100f2 0xae00080eb0196)) (q (w 0x39e402780c116a5 0x59474988db1e16 0x95c1b584ef09f2 0x18542b084bf0c02) (w 0x238c0f288ed02b2 0x23bc2d88387089a 0xc943aa86d50036 0x405788e90582))) (q (q (w 0xb6433781bc809f 0x4541d885250506 0x1c6623816506aa 0x1d5419288db1132) (w 0x13c0b5817502fe 0x23e447a80010036 0x13c07588b6809f 0x32c02080010056)) (q (w 0x62405680aa8057 0xcd47d081650dea 0x5ec27784f9120e 0x4462817b00ee) (w 0xbac36a80af1336 0x26ac47380eb0996 0x32c02080010056 0x121406880e88057))))) (q (q (q (q (w 0x2ef44208c23021a 0x14dc0e187970fda 0x1bd432180030106 0xc9474987450d86) (w 0xe1c37180c90eaa 0x13bc17586d50b62 0x6c4e189c512f2 0x23ac06582071392)) (q (w 0x2bc0d1899d135e 0xe01580010082 0xc941c38561021d 0x270416081e4809f) (w 0x6c4e185b1009e 0x26744d780031392 0x402080af0346 0xc9403840038056))) (q (q (w 0x5b4453890b0eaa 0x23ac001816b02f2 0x104065802b0346 0x2362001c0010036) (w 0x3ac46b402b81d6 0x1c607588ca8083 0x10203cc4170001 0x403c80ab9ade)) (q (w 0x2e4c0c540798006 0x2a0c03886151c32 0xeac03a813303ea 0x1e40018001082e) (w 0x3266b788f880f3 0x23ec47684f7041d 0x6c4778d611506 0x447a81f50192)))) (q (q (q (w 0x1e405788e90006 0x1e420b81a280f3 0x2001c0010006 0x2001c003172e) (w 0x3ac46940798bee 0x88c164834e8193 0x3f6c27b890f007e 0x371c3af89e90092)) (q (w 0x4cc226830709d2 0x6c4e189a113ce 0x14244a6403f823e 0xc1c2748fdb1096) (w 0x47c0b782071492 0x1bd40568a648197 0x3f6c395816b0326 0x13dc18384e90ebe))) (q (q (w 0x47c065899d1356 0x1240b580ba8197 0x26b418384e91fb6 0x32c4e78a0314ae) (w 0xc6b0803f023e 0x40fa80af0002 0xfe00080ab0582 0x34ac0b580ad16dd)) (q (w 0x13dc3af83071fb6 0x2a7c6e3870513fa 0xeac1c384e90ebe 0x278c03a89c913f6) (w 0x47c001801b007e 0xfe03c80af0002 0xfc02d81471361 0x6c4d989b512ea)))))) (q (q (q (q (q (w 0xd3a02dc0af0002 0x30a40418ac103e6 0xc9474987450d86 0x3a1c37a80a080f3) (w 0x190c3238649143e 0x13bc734885d104e 0x56426384c100f2 0x2424452861502ea)) (q (w 0x12410986ed1362 0x26fc3aa81e5064a 0x266c2d8844d00b6 0x26cc4da89750006) (w 0x4057803f0036 0x405789af03ea 0x2e0410d80dc80b7 0x209c4128a1f147a))) (q (q (w 0x5d40038223113a 0x13dc37b86e10daa 0x20c00f890e8107 0x277c4e189a1089a) (w 0x16c000801b1302 0xf404f4083807e 0x267c0e1810d05ba 0xf640e2858f0276)) (q (w 0x1bc0ba82fd0d6e 0x286c3708907094a 0x287c1d6810703c2 0x20b427b86f7111a) (w 0x1e844478af11126 0x268c32288bb112a 0x16201ec6d502de 0x19ec4cf871305be)))) (q (q (q (w 0x5cc11185a7097e 0x7c483803d02ea 0x20b46f288a30512 0x22ec4468893143e) (w 0x1bdc36a84f702de 0x2e44ce403d8c8a 0xc0008083007a 0x40fa803f00b6)) (q (w 0x90c10c8236807b 0x287c18486530d0e 0xaac413882b106e 0x5d4226854110ba) (w 0x16944d0861509f2 0x1bb40fa89d1121e 0x27a40fc81e50092 0x2b0202cc01b1386))) (q (q (w 0x1d54024406f8652 0x20e4d689070093 0x36f43aa80790dd9 0x400180af003e) (w 0x1d5410940a189de 0x5fc00f891b1136 0x16405086f302ea 0xc01f805b007a)) (q (w 0x1f8408840b98002 0xf643fd838d0276 0x15045b78f6b113a 0x7940ba8007133e) (w 0x2e44d689a30106 0x28450d86e30daa 0xfc02d803d00b2 0xd52003c0010006))))) (q (q (q (q (w 0xa243aa835700de 0x113405689ad0326 0xf40018001000e 0x1be0308062800f) (w 0x1e00081f5000d 0x267402784ef00f1 0x1bb40fa89c10b4a 0x1c4e7817d03ca)) (q (w 0xc02d803d00b2 0x27f2003c001007e 0x13e427b89150092 0x23413882be807b) (w 0xc4c15e8ac10392 0x224c6908a0b0c86 0x128c05688130512 0x13a024c6e316de))) (q (q (w 0x79437689d70b4a 0x16600d89e30eaa 0x278c02c804913f9 0xf601e89a70036) (w 0x301401e81750bb9 0x6c4f1803f0006 0x272405789b90002 0x1e00381f1000e)) (q (w 0xf6191818302c9 0x22e2003c2c1000d 0xac075803d807a 0x68c27c84f70002) (w 0x1c27780af00f6 0x13c03840498006 0x23340b788d903ca 0x12045c1404f8036)))) (q (q (q (w 0xdac24d8497097e 0x51c0388561053e 0xe1c2d8804f01b6 0x3ac462404f8266) (w 0xc000804f00b3 0x1c0d1803f00f6 0x40fa8049015e 0x13bc27c803c8093)) (q (w 0x3d407d8012807b 0x23340b788d90eaa 0x5dc02840138036 0x6c4668213112e) (w 0x13c00988b8809f 0x5bc46c8755007a 0xc462801b119a 0x2bc00381a300f6))) (q (q (w 0x407580010092 0x13dc6b0802a8007 0x1bc41078a708027 0x4cc1d58d610056) (w 0x1ec000801301d6 0x2bc00381a3007e 0x1c06480030092 0xe0008b970002)) (q (w 0xa003c0eb1171 0xb04009c001038e 0xfe5cb8170807b 0x4545558051112d) (w 0x390c0388a350536 0xc3b483a5009a 0x1ec27b80010266 0xac07580af007a)))))))) (q (q (q (q (q (q (q (w 0x40a024c03d0002 0xe1c6418643011a 0x146c54f819f0ac2 0xa7436185b90a66) (w 0xd541a784f7146a 0x13c45b4051809a 0xa1402880411af6 0x390c0388a350536)) (q (w 0x13dc0018769009a 0x1c057807b0266 0x1240758001007a 0x4c01e80010056) (w 0x1c3a88002800f 0x1ac46540078002 0x353402c4013918a 0xf400380030002))) (q (q (w 0x68c04d8002800f 0x68c0218001007a 0x6aa000c03d000e 0xb1400040038472) (w 0x1343e680e0800f 0x21a451e8a191192 0x23641d5830b138e 0x233400381d10002)) (q (w 0x74013403d800e 0x233c07f88b9205e 0xc44638645147a 0x20b4184803d02de) (w 0x1b64434887310e2 0x232446c89c7089a 0xeac003830b11a6 0x7600082c30002)))) (q (q (q (w 0x43688bf310fd 0x12ac2164027870e 0x1854340864304ba 0x7440d388cb0d8e) (w 0x113437280f3009a 0xc2414988c911a6 0x174463841310e2 0xeac18586d1003a)) (q (w 0xc600388cd0002 0xc201ec4c10bfd 0x3f2018c0010586 0x1f8464c82af0432) (w 0x1fec3f48067042e 0x33a00bc3bd002e 0xe1c25e801705a2 0xc2401e80310242))) (q (q (w 0x286456287f5105a 0x21cc4388837143e 0xa4c209886b10d2 0x2324463844d0dba) (w 0x69418588d3119e 0x1b4400e805d000e 0x26f200bc3ab0002 0x1d64052401d8042)) (q (w 0xa6c13a80568063 0xf619182bf069a 0x232a020c00701c1 0x744001803d165e) (w 0x287c0208045031a 0x1cc436c8d8310d6 0x233446980010756 0xe0038017035a))))) (q (q (q (q (w 0x2334001803111b1 0x6ea001c007002e 0x28ac10888b91702 0x6b407f860f0dee) (w 0x231c02e88d90c8a 0x233c46981a5002e 0x21a451e886b143e 0x1b4400186db0dd2)) (q (w 0x41d580070616 0x1ba43b088688063 0xeac18586d10db6 0x4003800311a6) (w 0x1d64013403d8062 0x1b6c3748869002e 0x1341d5830b0da2 0x236401880010006))) (q (q (w 0x41618007007a 0x243c27b81d68007 0x2c4e640179216 0xf6003832e8063) (w 0xafc00a8acf1451 0xbe40e8804d051a 0x1c466849d0516 0x5601e83ab0006)) (q (w 0x232459c876d0321 0x35a402687d90a12 0xf420988690006 0x400a85b50da2) (w 0x1340134041800e 0xc02088d90eae 0x1b4401e841310d2 0x1c00080150b6a)))) (q (q (q (w 0x308c746808a8007 0xb0c0014015958a 0x744d740038002 0x185c6868680803b) (w 0x21ac41b80010da2 0x18a013c8710612 0x40a410a40418186 0x7441828055017e)) (q (w 0x126005801c808b 0xe403781c9013d 0x3f9a01cc32301ea 0x21c4d7404f836e) (w 0x141c33b861080a3 0x16e0e886e680af 0x22dc35086130315 0x3dc0588b310876))) (q (q (w 0xcc020815a80bb 0x1e5458281e709ba 0xf4005856506f6 0x1c46283050002) (w 0x190c5af40338006 0x112401381e90a72 0xf840d88265098e 0x158430a82f10ade)) (q (w 0x20dc46780030da2 0x21cc416886b143e 0x9e0038001009a 0x44c020c01f1171) (w 0x2af2033c14f112e 0x21433a835d0066 0x1c600080070006 0x74403780bd057d)))))) (q (q (q (q (q (w 0x23140198079832e 0xc0428675009a 0x1c5a019c001000e 0x20ec28b8a5d1106) (w 0xdac1bb8ca5001e 0x126a007c0010da2 0x27420384bf025a 0x3c048818d0cea)) (q (w 0x21430a806d0eb2 0x12740388033119a 0x2314000803d0526 0x22e2007c003000e) (w 0x20dc00f88d90336 0xba445b856f013a 0x233c36882eb054a 0x23342b080710cea))) (q (q (w 0xc04286150066 0x4003803d0526 0x31fc00788d88067 0xcc374886b143e) (w 0xc04286dd0da2 0x1c4000803d0526 0x1ba007c0071192 0x1e540f383d50166)) (q (w 0x3c46582f706f6 0x1c00188c51192 0x231403c903e801f 0x4003804d0006) (w 0x1c00188c500d6 0x15402d88d88067 0x1b443748869039a 0xcc035800f0dba)))) (q (q (q (w 0x1c462803d0002 0xe445c40558006 0xeb445b84c100d2 0x13dc37b88c115be) (w 0xa2c46281cd034a 0x287c00180130526 0x20b44348a3d10d6 0x1b4401986e910e6)) (q (w 0xf4000800f0dba 0xe60038055119a 0x7343ab805d018d 0x231403582930516) (w 0x21ac50f8003000e 0xcc3748873105a 0x400786dd0da2 0x91202dc055007a))) (q (q (w 0xa8417187890906 0x13dc37b8039075a 0x15840d7805b11b2 0x28f44168055119a) (w 0x4c41b8a1f158a 0x1ba4435886910e6 0x69400186d10066 0x1c14986dd119e)) (q (w 0x4e01e8001001e 0x2af4098804f0089 0x1c00188c506ba 0x18a019c0130002) (w 0xafc363829d086e 0xc462830503a2 0x10201cc007009a 0x20b445b84cb0d16))))) (q (q (q (q (w 0x1b44374829310e6 0x4019800f0dba 0x19a020c007007a 0x9c46582f7009a) (w 0x48451e8e9111b2 0xa4c01c88cd10d2 0x3c36e86d10dd2 0x4019801311a6)) (q (w 0xc00388c5007a 0x600082c30082 0x2001c0ef011d 0xe0c0af400181ca) (w 0x1e25f84c104c6 0x412007c0010495 0xcca009c00100be 0x9e163812f0372))) (q (q (w 0xce00080e511ae 0x408082cb04b1 0x4bc17b82d28073 0xf60008065052a) (w 0xd3a020c4ff078d 0x1343b180e7028a 0xc741a740458002 0x394022803a809f)) (q (w 0xb1c01c40458066 0x4bc1e04045808a 0x2c02288c7058e 0xce00080e50066) (w 0x2eda022c0f900e5 0x39c02740558066 0x5bc4fc8763028a 0x26ec02389a913fe)))) (q (q (q (w 0x13e000803300aa 0x27fc02780211395 0x400640218066 0x172c67183e6809f) (w 0x27940108a010002 0x8601989ff009e 0xa046fe85d10de1 0x49c7d9810306be)) (q (w 0x390c18e84010076 0x35bc000802101ca 0x37c00340218042 0x22ec1d688b702c6) (w 0x13dc09e8019045a 0x287c36688cf0dee 0x20b44348a3d10d6 0x29a003c00110e6))) (q (q (w 0x34a019c483098a 0x403f403b8532 0xee000803a809f 0x186c02ac4cd14d1) (w 0xb44353824e80b7 0x287c50c8af719e6 0xc5c41388251052 0xf202ec387031e)) (q (w 0x96446284fb039e 0x26000812f0012 0x8b42608d6904c5 0x22ec1d6853d0576) (w 0x21ac50f86cd09ee 0x21cc4168869147a 0x10d4389403d8dee 0xb4435b886d0842))))))) (q (q (q (q (q (q (w 0xe1c1a480230a6e 0x114416f84fb10fe 0x340328259119a 0x287c50c8ac5001e) (w 0x84366886b10d2 0x241d586dd034a 0x17e000803900f6 0x104c007800d08a1)) (q (w 0x1ec00483ab00be 0x401086cd0072 0x1ec001830c8013 0x1a2c58c88328007) (w 0x21cc46c882d08f2 0x22dc37484cb0032 0x233c46681390b6e 0x10c00681a301ca))) (q (q (w 0x69400480030dba 0x2600080210d9a 0x11da007c0af11d1 0x306c01981eb062a) (w 0xce50f805b0dee 0x334017827503f5 0x40e78065025e 0x401380088073)) (q (w 0x240b088d48013 0x245db40278002 0xe401d8ab480b7 0xe60008009025e) (w 0x5ec1c384f704e5 0x1f4c66d405f8996 0x17420f89f90cda 0x280423c8f77156a)))) (q (q (q (w 0x10c4e5817b00be 0x1447b80390b72 0x16c4dd8b8f0272 0x3414a89e5004e) (w 0x27bc4c780471352 0x4010870d0012 0x22006ca830013 0x1144cd4027828e)) (q (w 0x1bd46d440398dca 0x241c74384f91f3a 0x24c16f80f5135a 0x143403181db04b6) (w 0x49c15f817b0996 0x4e418e88e70802 0x1644d080750dc6 0x9c14a801b0042))) (q (q (w 0x1b94009800d093a 0x39ca023c0010012 0x132c0e1801509de 0x22dc15f87550216) (w 0x4e402680050056 0x324371816f089a 0x1bac14a80210266 0x4c006801b004e)) (q (w 0x402380090dca 0xae3728044802b 0x240018e430029 0x42c12484988007) (w 0x2d0c4df836b0eaa 0x2424029848b02e6 0x132c01c844d00c6 0x100409381ff02f6))))) (q (q (q (q (w 0x3c00686eb1372 0x4e4721831d000a 0x6c010870d1366 0xac02186e50026) (w 0xc0048027052a 0x390c004400f8002 0x1c1c2768e78802b 0x42c743857b0f1e)) (q (w 0x1166e087550073 0xd7c12d89fd01ea 0xafc02f806303b6 0x1447a8401024e) (w 0x1c344f18139063a 0x10c37280130042 0x2400d82950056 0x9c0078015008e))) (q (q (w 0x1da023c0010006 0x1b840bd84cb0816 0x11404080b51b7a 0xd7c12d80f505be) (w 0xafc03181db0a1a 0xc740028401024e 0x5400680470272 0x843868003001e)) (q (w 0x10c37280130036 0x2401382950056 0x142442540038002 0x5f401c8dc0801f) (w 0x96c485800f139e 0x3d8c4ce81db06be 0x27242008127057e 0xfc18e8005001a)))) (q (q (q (w 0xc4e189af0272 0x4c01380430056 0x2400d86e5052a 0x42b480210e1a) (w 0x1600082b08007 0x472004c0010569 0x406f400d8002 0x4e00080d6801f)) (q (w 0xa5a00ac0010529 0x40a240218002 0xe60008332804f 0x33201fc00106bd) (w 0x423340458002 0x166000838e808f 0xf7a02dc0010781 0x4200405d8002))) (q (q (w 0x19e000833880cb 0x61a034c0010919 0x420f406b8002 0x1be00084f080db) (w 0x11e2038c00109e5 0x411440738002 0x1fe000822680f3 0xda041c0010a5d)) (q (w 0x401440378002 0x21600080988053 0x4e200cc0010031 0x41fe40878002) (w 0x236000826a8117 0x3b2047c0010369 0x400840918002 0x24e00081b88023)))))) (q (q (q (q (q (w 0xf4a000c0010621 0x234006409980c2 0x2760f189ba801b 0x27e16f81a90071) (w 0x18a038c07100c5 0x1d8c1a740138026 0x682050c0270516 0x1c2052c0610396)) (q (w 0x2b608080a78126 0xe22006c00f0019 0xb7c05b40b184ee 0x9fc56f88a51b7a) (w 0xdc14585c1096e 0x26c436c87311372 0x132c03d82c7136a 0x25d436c80b10006))) (q (q (w 0x2c600189b51362 0x21a426182510ff5 0x52409484410892 0x158432280250dd2) (w 0x26cc60889b91212 0x3d2c60c80a101f6 0x26f4013809100e2 0x21c474817b0162)) (q (w 0x1b3c4da89750db2 0x5403d82c71362 0x9605789af0006 0x23c01080a50429) (w 0x13c046800d00e2 0x960128bb88043 0x2b401281c71371 0x2360fa899a80f7)))) (q (q (q (w 0x23a441b8faf009d 0x3c434084cb10b2 0x191430a808d089a 0x26bc369807b0b4e) (w 0x2b408f809d1362 0x13e00180250dca 0x9203dc28f0409 0x1ec0cf402b8056)) (q (w 0x1b7c4d886d31212 0x26e43b48047013a 0x231c04388e90996 0x47c4d786e50b9e) (w 0x1ee00180250056 0x1c422782df1619 0xc8c0458065114a 0x5ac47484cb00f6))) (q (q (w 0xc3c3b48047010e 0x47c36986f71372 0xac4d780251362 0x7543c8407b8006) (w 0x18543228d1d010e 0x26bc36986df00f6 0xac08f809d1362 0xc01286e5009e)) (q (w 0x1b8401e8426804b 0x73c28d80708057 0x1640df403d8392 0x16614988d4809f) (w 0x27e203dc07f13fd 0xc4c151407f8aa6 0xa40b584bf069e 0x9c3b18d85010a))))) (q (q (q (q (w 0x9424e807f00f6 0xb3c17689768053 0x289c6318a6304e6 0x5ec265818f00ee) (w 0x1b4c37b84f70dc2 0x2163648cf080ef 0x35142e08007084d 0x69446a8001006e)) (q (w 0x1e00180e50dc2 0x1c2045c3ab006d 0xbcc0bd84cb05ae 0x22c4ec88f70da6) (w 0x1c1d580750042 0x21400640218006 0xaa006c003001e 0xae00188ed11c6))) (q (q (w 0x5c301841b0951 0xb3c1768a19147a 0x1c3c5318825049a 0xac265860b18c6) (w 0x1b3437b84f70dc2 0x5e01b80251a8a 0x3ec00b81751b55 0x1dc47b401780c6)) (q (w 0x263c4f789d90057 0x8402e800d002e 0xc0148025000e 0x940148007058e) (w 0x2764043802a801b 0x1c006898f13de 0x1e00180250052 0x400a804d1469)))) (q (q (q (w 0xc3c07284f70266 0x24403c400d8006 0x71c4fd8017807a 0x27ec1008e748043) (w 0xeac00d80211a0e 0x860038003061e 0x28d401c808f1e95 0x275c4f180150126)) (q (w 0xc3c00d84f7038e 0x17c47640298006 0xae00189d1010e 0x10ec01c82310d39) (w 0x190c033833b1e96 0x13dc7768a3500fa 0x11c0b580150b8a 0xb940a9403d8ed2))) (q (q (w 0x2094126826305da 0x182c6318a630e1e 0x26044ef88ef0996 0x5ac513826f007a) (w 0x1b843b48047010e 0x171402986f709ee 0x34014802b0da6 0x23d2014c01b061e)) (q (w 0xa44f1808700be 0x84006830f0036 0x276a003c025000e 0x3600189d90332) (w 0x9a412f86b71d95 0xf845b583ad1536 0x20b4126860518fe 0x8ec50f8a19147a))))))))) (q (q (q (q (q (q (w 0x21a44398ec10f02 0x24841c485bb10d6 0x1bdc38684f70dc2 0x8600186150da6) (w 0x27440fa816f133d 0x462014c0030036 0x4a015c5a70dc2 0x5c03d403d80ca)) (q (w 0x26aa026c025093a 0x279a02fc01703ea 0x6c02f816f002e 0x5e0038025009a) (w 0x1504458843b1a21 0x7741c088251bca 0x13dc2c4802b0e9a 0xb32015c0030cea))) (q (q (w 0x12fc020806b0686 0x1c2c1518917104a 0xc4c191802f006a 0x5427b8c1903b2) (w 0xac4d4403580b6 0x89401a89e502de 0x23dc0df817b0412 0x9c005805b00e2)) (q (w 0x164006808700f6 0x3940038025093a 0xb2005c003002e 0x3d2c1a18039045e) (w 0x18c0328067067a 0x382421d84bf00da 0x5ec6f285410a7a 0x1d3437788f9104a)))) (q (q (q (w 0x6c27b89e7010e 0x940058d6f0156 0x21c45b400b800e 0x446785bb0032) (w 0xc07281a511aa 0x21c00c88ec801b 0x25f44e989d90106 0x352c47b40178006)) (q (w 0x1b4c30a8021010e 0x9427b800d002e 0x2c37b80070cea 0xb8404c8070801b) (w 0x231416f83810876 0x87c2d380a307ae 0x4cc30a816f041e 0xc37b84f70002))) (q (q (w 0x21c0fa80b48003 0xa436986151a96 0x1bdc33a84f70e62 0x5e07280010036) (w 0x21c3a68b6711d9 0x6600184f713a2 0x83c6a5808711dd 0x5c00c86d30c2a)) (q (w 0x1bdc006801b0002 0x1c01284f70016 0x17bc4e5400181ca 0x1e00080250062) (w 0x14245cc870b1385 0x18c0e780fb1216 0x2e50c8001004a 0xcc460c804500e1))))) (q (q (q (q (w 0x174163800a801b 0xdc1d5820310d2 0x270401281a31396 0x2e92005c0030002) (w 0x2e64565890b0386 0x44e08a19158a 0x5e0018015004a 0x30a40d48f4f0d39)) (q (w 0x304037803f04f6 0x20d4658843b021a 0x14c00b87970fda 0x5402381c702d6) (w 0x270c2b083870b56 0x2c00d830f0ed2 0x1b4c01281a31392 0xc00089c1000e))) (q (q (w 0x23ac00780688017 0x1b842dd86e904ee 0x1b4c4e28979004a 0x44e080070016) (w 0x1554515400f8006 0x1b845628a3d185a 0x169c3228007004a 0x2c4e0801b1386)) (q (w 0x400789cb002a 0x27c0d940178006 0x5c43d883518fe 0x3c4e5801b1386) (w 0x1c369800b0c2a 0x600180011382 0x42003c0430159 0x2e00080430eda)))) (q (q (q (w 0x2007c00313ae 0x14cc0288007800e 0x4021809b0002 0x4400389b88023) (w 0x14cc024807a8023 0x86c0254017893a 0x142475084a315d6 0x97a00cc0110dc2)) (q (w 0x6676580190d6e 0x91200dc62100a9 0x3a010c56104be 0x2200cc0110032) (w 0x1972012c003009e 0x88425f80230026 0x23cc644860d0efa 0xef401083d905ca))) (q (q (w 0x19ac58380890776 0x15841c380e3018a 0x286441b85c10da6 0x1fd44348a3d158a) (w 0x21ac50f801b10e6 0x6e00780110406 0x21ac2e08b990031 0x80c4348a3d1432)) (q (w 0x278a007c00f0022 0xc8c47a801b001a 0x3c48a8015010e 0x1fc03a80e511a6) (w 0x27ac4c5801113f2 0x14cc0a6400d8016 0x2e005800d0002 0x21c47482770dd1)))))) (q (q (q (q (w 0x26d436c86d312ea 0x744d8800b0b76 0xc0008533000e 0x1e0008007096a) (w 0x1b9400380170001 0xcc00f890c801b 0x21a450c8a3d00ae 0x23c807400f90d6)) (q (w 0x540388005039e 0x23b400786e88023 0x25f44e98083010e 0x1b8400586750a66) (w 0x400686cd000e 0xb7c008400f8006 0x1ba44358a1f18fe 0x1b84005800f0b76))) (q (q (w 0x10c00686cd000e 0x25c092400d8002 0x1cc418281d3073a 0x3e030800b0cea) (w 0x4600680a90001 0xb7c4468ccf0071 0x1b4c37b821f1752 0x276400580110c2a)) (q (w 0x29a00bc003001a 0x8cc00b400f801e 0x34003800f13ca 0x3afc24f8c7e801f) (w 0x287c42b889107b2 0x2b1442380950a02 0x3e9407880171086 0x14cc32282670ac2)))) (q (q (q (w 0x27bc00386e10002 0x185436986f7131e 0x19d47fa89d90022 0x5e001800d0016) (w 0x4dc1c18d011d7d 0x1e442518ecb0fe2 0x20dc50f8af118fe 0x2254446888f0f56)) (q (w 0xc4c48b8c1b0a12 0x27940e882bf1eee 0x14cc00789a9002e 0x5400386e10002) (w 0x344ec898f13de 0x10c001800b0022 0x2e5c00040038002 0xbc12940018006))) (q (q (w 0x5401d800500c6 0x4040803f007a 0xc03980a68007 0x1cc00980248007) (w 0x192001c003002a 0x2402280130642 0x404080150072 0x6)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h64 h66 h75 h81 h91 h96 h106 h108 h122 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743052 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3670,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1040 u92 92),Z4166,(R Z1040 u92 92),(R Z1040 u92 92)⟩,(R u101 Z1932 101),Z2700⟩,⟨⟨Z305,Z3876,Z305,Z305⟩,Z1221,Z2064,(R Z2880 u64 64)⟩,⟨⟨(R u91 (R u75 Z558 75) 91),Z3964,(R u91 (R u75 Z558 75) 91),(R u91 (R u75 Z558 75) 91)⟩,(R u96 Z1539 96),Z2394,(R u121 Z3132 121)⟩,⟨⟨Z805,Z4089,Z805,Z805⟩,Z1765,(R Z2589 u122 122),Z3329⟩⟩,⟨⟨⟨Z61,Z3749,Z61,Z61⟩,(R u21 Z1083 21),(R u37 Z1972 37),Z2770⟩,⟨⟨Z378,Z3905,Z378,Z378⟩,(R u28 Z1289 28),(R Z2191 u44 44),Z2911⟩,⟨⟨Z647,Z3989,Z647,Z647⟩,(R u96 (R u91 Z1584 91) 96),Z2425,Z3199⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4107,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1811,(R Z2645 u123 123),Z3439⟩⟩,⟨⟨⟨Z152,Z3784,Z152,Z152⟩,(R u21 Z1132 21),Z2019,Z2804⟩,⟨⟨Z459,Z3926,Z459,Z459⟩,(R u28 Z1408 28),Z2332,(R u121 Z2940 121)⟩,⟨⟨Z694,Z4022,Z694,Z694⟩,(R u96 Z1641 96),(R (R Z2460 u44 44) u64 64),(R Z3259 u123 123)⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z4133,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,Z1847,Z2661,Z3524⟩⟩,⟨⟨⟨Z177,Z3831,Z177,Z177⟩,(R u85 Z1171 85),Z2047,Z2841⟩,⟨⟨(R Z506 u66 66),Z3944,(R Z506 u66 66),(R Z506 u66 66)⟩,Z1506,(R u106 Z2368 106),(R u57 Z3011 57)⟩,⟨⟨(R Z747 u11 11),Z4042,(R Z747 u11 11),(R Z747 u11 11)⟩,(R u37 (R u1 Z1678 1) 37),(R u57 Z2490 57),Z3304⟩,⟨⟨(R u28 Z994 28),Z4149,(R u28 Z994 28),(R u28 Z994 28)⟩,(R u101 Z1892 101),Z2683,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3689,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1060 85),(R u101 Z1937 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R Z326 u5 5),Z3880,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u96 Z1225 96),(R u121 (R u106 Z2096 106) 121),Z2887⟩,⟨⟨(R u28 Z579 28),Z3971,(R u28 Z579 28),(R u28 Z579 28)⟩,Z1543,Z2401,(R u121 Z3144 121)⟩,⟨⟨(R u96 Z811 96),Z4094,(R u96 Z811 96),(R u96 Z811 96)⟩,Z1774,Z2594,Z3341⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3760,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1105 85),(R u101 Z1986 101),Z2777⟩,⟨⟨Z402,Z3910,Z402,Z402⟩,Z1313,(R (R Z2195 u11 11) u44 44),(R u57 Z2919 57)⟩,⟨⟨(R Z665 u69 69),Z3999,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u96 Z1588 96),Z2430,(R Z3206 u122 122)⟩,⟨⟨Z883,Z4111,Z883,Z883⟩,Z1817,Z2649,Z3463⟩⟩,⟨⟨⟨Z156,Z3791,Z156,Z156⟩,(R u21 Z1142 21),Z2025,Z2813⟩,⟨⟨Z471,Z3931,Z471,Z471⟩,(R (R u28 (R Z1415 u27 27) 28) u32 32),Z2344,(R u121 Z2944 121)⟩,⟨⟨Z701,Z4027,Z701,Z701⟩,(R u96 Z1648 96),Z2465,Z3291⟩,⟨⟨(R u91 Z967 91),Z4137,(R u91 Z967 91),(R u91 Z967 91)⟩,Z1856,Z2665,Z3551⟩⟩,⟨⟨⟨Z187,Z3858,Z187,Z187⟩,Z1192,Z2051,Z2851⟩,⟨⟨(R u75 Z543 75),Z3951,(R u75 Z543 75),(R u75 Z543 75)⟩,Z1518,(R u106 Z2374 106),(R (R Z3073 u44 44) u64 64)⟩,⟨⟨Z774,Z4046,Z774,Z774⟩,(R u101 (R u65 Z1704 65) 101),Z2541,(R u96 Z3308 96)⟩,⟨⟨(R u28 Z1007 28),Z4153,(R u28 Z1007 28),(R u28 Z1007 28)⟩,(R u101 Z1898 101),Z2687,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3721,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1068 85),Z1958,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z334,Z3884,Z334,Z334⟩,Z1231,(R u106 Z2161 106),Z2899⟩,⟨⟨(R u75 Z596 75),Z3975,(R u75 Z596 75),(R u75 Z596 75)⟩,Z1551,Z2412,(R Z3179 u64 64)⟩,⟨⟨(R u96 Z815 96),Z4098,(R u96 Z815 96),(R u96 Z815 96)⟩,Z1788,Z2618,Z3399⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3764,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1109 85),(R u101 Z1996 101),Z2793⟩,⟨⟨Z406,Z3915,Z406,Z406⟩,(R (R Z1336 u92 92) u122 122),(R u37 Z2281 37),(R u57 Z2923 57)⟩,⟨⟨Z671,Z4006,Z671,Z671⟩,(R u91 Z1596 91),Z2434,Z3211⟩,⟨⟨Z903,Z4125,Z903,Z903⟩,Z1824,Z2653,Z3501⟩⟩,⟨⟨⟨Z160,Z3823,Z160,Z160⟩,(R u85 Z1156 85),Z2030,Z2824⟩,⟨⟨Z488,Z3935,Z488,Z488⟩,(R u21 Z1452 21),(R Z2354 u42 42),(R u57 Z2950 57)⟩,⟨⟨Z719,Z4031,Z719,Z719⟩,(R u96 (R Z1655 u92 92) 96),Z2476,Z3295⟩,⟨⟨(R u91 Z971 91),Z4141,(R u91 Z971 91),(R u91 Z971 91)⟩,(R Z1868 u108 108),Z2675,Z3587⟩⟩,⟨⟨⟨Z247,Z3862,Z247,Z247⟩,(R Z1203 u32 32),Z2056,Z2856⟩,⟨⟨(R u75 Z547 75),Z3955,(R u75 Z547 75),(R u75 Z547 75)⟩,(R u96 Z1527 96),Z2383,(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨Z781,Z4079,Z781,Z781⟩,Z1731,Z2564,Z3317⟩,⟨⟨Z1019,Z4157,Z1019,Z1019⟩,(R u37 Z1907 37),Z2691,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3735,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1077 21),(R u37 Z1962 37),Z2766⟩,⟨⟨(R Z349 u69 69),Z3896,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u121 Z1271 121),(R (R u106 Z2168 106) u122 122),Z2907⟩,⟨⟨Z621,Z3979,Z621,Z621⟩,(R (R Z1574 u27 27) u32 32),Z2417,Z3183⟩,⟨⟨Z821,Z4102,Z821,Z821⟩,Z1799,Z2630,Z3433⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3778,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,Z1128,Z2009,Z2797⟩,⟨⟨(R u65 Z441 65),Z3919,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1340 u92 92) u122 122),(R u101 Z2310 101),(R u57 Z2927 57)⟩,⟨⟨Z684,Z4015,Z684,Z684⟩,(R u96 Z1634 96),(R (R Z2456 u44 44) u64 64),(R Z3235 u64 64)⟩,⟨⟨Z924,Z4129,Z924,Z924⟩,(R Z1840 u44 44),Z2657,Z3515⟩⟩,⟨⟨⟨Z173,Z3827,Z173,Z173⟩,(R u85 Z1167 85),Z2043,Z2837⟩,⟨⟨Z497,Z3939,Z497,Z497⟩,(R u85 Z1482 85),(R u106 Z2362 106),(R u57 Z3000 57)⟩,⟨⟨Z723,Z4037,Z723,Z723⟩,Z1659,(R Z2484 u108 108),(R u96 Z3300 96)⟩,⟨⟨(R u91 Z982 91),Z4145,(R u91 Z982 91),(R u91 Z982 91)⟩,(R u37 (R Z1888 u5 5) 37),Z2679,Z3611⟩⟩,⟨⟨⟨Z288,Z3868,Z288,Z288⟩,(R u96 Z1216 96),Z2060,Z2862⟩,⟨⟨(R u91 (R u75 Z554 75) 91),Z3959,(R u91 (R u75 Z554 75) 91),(R u91 (R u75 Z554 75) 91)⟩,Z1533,Z2389,(R u57 Z3111 57)⟩,⟨⟨Z788,Z4085,Z788,Z788⟩,Z1750,Z2580,Z3323⟩,⟨⟨Z1031,Z4162,Z1031,Z1031⟩,(R u37 Z1911 37),Z2695,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3672,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1041 u92 92),Z4167,(R Z1041 u92 92),(R Z1041 u92 92)⟩,(R u101 Z1933 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z308,Z3877,Z308,Z308⟩,(R u96 Z1222 96),(R u57 Z2076 57),(R Z2881 u64 64)⟩,⟨⟨(R u75 Z560 75),Z3967,(R u75 Z560 75),(R u75 Z560 75)⟩,(R u96 Z1540 96),Z2395,(R u121 Z3137 121)⟩,⟨⟨(R u96 Z806 96),Z4090,(R u96 Z806 96),(R u96 Z806 96)⟩,Z1770,(R Z2591 u122 122),Z3330⟩⟩,⟨⟨⟨Z88,Z3756,Z88,Z88⟩,(R u21 Z1085 21),(R u37 Z1974 37),Z2771⟩,⟨⟨Z397,Z3906,Z397,Z397⟩,Z1293,(R (R Z2192 u11 11) u44 44),(R u57 Z2914 57)⟩,⟨⟨Z650,Z3990,Z650,Z650⟩,(R u96 (R u91 Z1585 91) 96),Z2427,Z3200⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4108,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1813,(R Z2646 u123 123),Z3449⟩⟩,⟨⟨⟨Z153,Z3786,Z153,Z153⟩,(R u21 Z1133 21),Z2020,Z2806⟩,⟨⟨Z460,Z3927,Z460,Z460⟩,(R u28 Z1409 28),Z2333,(R u121 Z2941 121)⟩,⟨⟨Z697,Z4024,Z697,Z697⟩,(R u96 Z1642 96),(R (R Z2461 u44 44) u64 64),(R Z3260 u123 123)⟩,⟨⟨Z936,Z4134,Z936,Z936⟩,Z1848,Z2662,Z3525⟩⟩,⟨⟨⟨Z184,Z3833,Z184,Z184⟩,Z1180,Z2048,Z2842⟩,⟨⟨(R u75 Z539 75),Z3947,(R u75 Z539 75),(R u75 Z539 75)⟩,Z1507,Z2369,(R u57 Z3013 57)⟩,⟨⟨(R Z749 u11 11),Z4043,(R Z749 u11 11),(R Z749 u11 11)⟩,(R u101 (R u65 Z1692 65) 101),Z2511,(R u96 Z3305 96)⟩,⟨⟨(R u28 Z997 28),Z4150,(R u28 Z997 28),(R u28 Z997 28)⟩,(R u101 Z1894 101),Z2684,Z3639⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3716,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1062 85),(R u101 Z1939 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z331,Z3881,Z331,Z331⟩,(R u96 Z1226 96),(R u121 (R u106 Z2100 106) 121),Z2888⟩,⟨⟨(R u28 Z582 28),Z3972,(R u28 Z582 28),(R u28 Z582 28)⟩,Z1544,Z2402,Z3155⟩,⟨⟨Z812,Z4095,Z812,Z812⟩,Z1782,Z2600,Z3351⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3761,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1106 85),(R u101 Z1987 101),Z2790⟩,⟨⟨Z403,Z3911,Z403,Z403⟩,Z1319,(R u75 Z2214 75),(R u57 Z2920 57)⟩,⟨⟨(R Z666 u69 69),Z4001,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u96 Z1589 96),Z2431,(R Z3207 u122 122)⟩,⟨⟨Z896,Z4112,Z896,Z896⟩,Z1818,Z2650,Z3467⟩⟩,⟨⟨⟨Z157,Z3810,Z157,Z157⟩,(R u21 Z1143 21),Z2026,Z2814⟩,⟨⟨Z473,Z3932,Z473,Z473⟩,(R (R u28 (R Z1416 u27 27) 28) u32 32),Z2345,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z710,Z4028,Z710,Z710⟩,(R u96 Z1652 96),Z2470,Z3292⟩,⟨⟨Z968,Z4138,Z968,Z968⟩,(R Z1865 u108 108),Z2666,Z3564⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3859,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1195,Z2052,Z2852⟩,⟨⟨(R u91 (R u75 Z544 75) 91),Z3952,(R u91 (R u75 Z544 75) 91),(R u91 (R u75 Z544 75) 91)⟩,Z1519,Z2375,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z777,Z4047,Z777,Z777⟩,Z1712,Z2560,(R u96 Z3309 96)⟩,⟨⟨Z1012,Z4154,Z1012,Z1012⟩,(R u101 Z1901 101),Z2688,Z3651⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z3722,(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,(R u85 Z1073 85),(R u37 Z1959 37),Z2753⟩,⟨⟨Z335,Z3885,Z335,Z335⟩,Z1235,(R (R (R u106 Z2164 106) u108 108) u122 122),Z2900⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z3976,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,Z1553,Z2413,(R Z3180 u64 64)⟩,⟨⟨(R u96 Z817 96),Z4099,(R u96 Z817 96),(R u96 Z817 96)⟩,Z1796,Z2619,Z3415⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3773,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1110 85),(R u101 Z1997 101),Z2794⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z3916,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,(R (R Z1337 u92 92) u122 122),Z2299,(R u57 Z2924 57)⟩,⟨⟨Z674,Z4009,Z674,Z674⟩,(R u91 Z1597 91),Z2435,(R Z3232 u64 64)⟩,⟨⟨Z904,Z4126,Z904,Z904⟩,Z1825,Z2654,Z3505⟩⟩,⟨⟨⟨Z161,Z3824,Z161,Z161⟩,(R u85 Z1157 85),Z2031,Z2829⟩,⟨⟨(R u106 Z489 106),Z3936,(R u106 Z489 106),(R u106 Z489 106)⟩,(R u85 Z1475 85),(R u106 Z2356 106),(R u57 Z2951 57)⟩,⟨⟨Z720,Z4032,Z720,Z720⟩,(R u96 Z1656 96),Z2477,Z3296⟩,⟨⟨Z972,Z4142,Z972,Z972⟩,(R Z1869 u108 108),Z2676,Z3598⟩⟩,⟨⟨⟨Z258,Z3863,Z258,Z258⟩,(R Z1204 u32 32),Z2057,Z2858⟩,⟨⟨(R u91 (R u75 Z548 75) 91),Z3956,(R u91 (R u75 Z548 75) 91),(R u91 (R u75 Z548 75) 91)⟩,(R u96 Z1529 96),Z2385,(R (R (R Z3104 u92 92) u108 108) u122 122)⟩,⟨⟨Z782,Z4080,Z782,Z782⟩,(R Z1734 u42 42),Z2565,Z3318⟩,⟨⟨Z1022,Z4159,Z1022,Z1022⟩,(R u37 Z1908 37),Z2692,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3737,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1078 21),(R u37 Z1969 37),Z2767⟩,⟨⟨(R Z352 u69 69),Z3897,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u121 (R u91 Z1274 91) 121),(R (R (R u106 Z2169 106) u108 108) u122 122),Z2908⟩,⟨⟨Z622,Z3980,Z622,Z622⟩,(R u96 (R u91 Z1580 91) 96),Z2418,(R Z3184 u64 64)⟩,⟨⟨(R u96 Z822 96),Z4104,(R u96 Z822 96),(R u96 Z822 96)⟩,Z1800,(R Z2641 u123 123),Z3434⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3780,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1129,Z2011,Z2798⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z3920,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,(R u91 (R u75 Z1379 75) 91),(R u101 Z2316 101),(R u57 Z2928 57)⟩,⟨⟨Z687,Z4017,Z687,Z687⟩,(R u96 Z1635 96),(R Z2457 u44 44),(R Z3236 u64 64)⟩,⟨⟨Z927,Z4130,Z927,Z927⟩,(R Z1842 u44 44),Z2658,Z3517⟩⟩,⟨⟨⟨Z174,Z3828,Z174,Z174⟩,(R u85 Z1168 85),Z2044,Z2838⟩,⟨⟨(R u106 Z498 106),Z3940,(R u106 Z498 106),(R u106 Z498 106)⟩,(R u85 Z1487 85),Z2365,(R u57 Z3001 57)⟩,⟨⟨Z724,Z4038,Z724,Z724⟩,(R u37 (R u1 Z1666 1) 37),(R Z2486 u108 108),Z3301⟩,⟨⟨(R Z985 u81 81),Z4146,(R Z985 u81 81),(R Z985 u81 81)⟩,(R u101 Z1889 101),Z2680,Z3613⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3873,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u96 Z1217 96),Z2061,Z2871⟩,⟨⟨(R u91 (R u75 Z555 75) 91),Z3960,(R u91 (R u75 Z555 75) 91),(R u91 (R u75 Z555 75) 91)⟩,Z1536,Z2390,(R u57 Z3112 57)⟩,⟨⟨Z790,Z4086,Z790,Z790⟩,(R u106 Z1752 106),Z2583,Z3325⟩,⟨⟨(R Z1036 u92 92),Z4163,(R Z1036 u92 92),(R Z1036 u92 92)⟩,(R u37 Z1913 37),Z2696,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3677,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 Z1045 21),(R u101 Z1934 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z309,Z3878,Z309,Z309⟩,(R u96 Z1223 96),(R u57 Z2080 57),(R Z2884 u64 64)⟩,⟨⟨Z565,Z3968,Z565,Z565⟩,(R u96 Z1541 96),Z2398,(R u121 Z3138 121)⟩,⟨⟨(R u96 Z809 96),Z4092,(R u96 Z809 96),(R u96 Z809 96)⟩,Z1771,(R Z2592 u122 122),Z3331⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3758,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1103 85),Z1983,Z2773⟩,⟨⟨Z400,Z3908,Z400,Z400⟩,(R u28 Z1299 28),(R (R Z2193 u11 11) u44 44),(R u57 Z2915 57)⟩,⟨⟨Z651,Z3993,Z651,Z651⟩,(R u96 (R u91 Z1586 91) 96),Z2428,Z3204⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4109,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1814,Z2647,Z3452⟩⟩,⟨⟨⟨Z154,Z3787,Z154,Z154⟩,(R u21 Z1140 21),Z2022,Z2811⟩,⟨⟨Z462,Z3928,Z462,Z462⟩,(R u28 Z1410 28),Z2339,(R u121 Z2942 121)⟩,⟨⟨Z698,Z4025,Z698,Z698⟩,(R u96 Z1646 96),Z2463,(R Z3262 u123 123)⟩,⟨⟨(R Z957 u27 27),Z4135,(R Z957 u27 27),(R Z957 u27 27)⟩,Z1851,Z2663,Z3545⟩⟩,⟨⟨⟨Z185,Z3835,Z185,Z185⟩,Z1182,Z2049,Z2849⟩,⟨⟨(R u91 (R u75 Z541 75) 91),Z3948,(R u91 (R u75 Z541 75) 91),(R u91 (R u75 Z541 75) 91)⟩,Z1510,(R u106 Z2372 106),Z3052⟩,⟨⟨(R u75 Z751 75),Z4044,(R u75 Z751 75),(R u75 Z751 75)⟩,(R u101 (R u65 Z1698 65) 101),(R u121 Z2516 121),(R u96 Z3306 96)⟩,⟨⟨(R u28 Z1000 28),Z4151,(R u28 Z1000 28),(R u28 Z1000 28)⟩,(R u101 Z1895 101),Z2685,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3718,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1064 85),(R u101 Z1940 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z332,Z3882,Z332,Z332⟩,Z1227,(R u121 Z2102 121),Z2889⟩,⟨⟨(R (R Z587 u11 11) u44 44),Z3973,(R (R Z587 u11 11) u44 44),(R (R Z587 u11 11) u44 44)⟩,Z1545,Z2409,Z3158⟩,⟨⟨(R u96 Z813 96),Z4096,(R u96 Z813 96),(R u96 Z813 96)⟩,Z1785,Z2615,Z3353⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3762,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1107 85),(R u101 Z1988 101),Z2791⟩,⟨⟨Z404,Z3913,Z404,Z404⟩,Z1322,(R (R Z2217 u108 108) u123 123),(R u57 Z2921 57)⟩,⟨⟨(R Z669 u69 69),Z4003,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u91 Z1592 91),Z2432,(R Z3209 u122 122)⟩,⟨⟨Z898,Z4113,Z898,Z898⟩,Z1819,Z2651,Z3491⟩⟩,⟨⟨⟨Z158,Z3816,Z158,Z158⟩,(R u21 Z1144 21),Z2028,Z2815⟩,⟨⟨Z476,Z3933,Z476,Z476⟩,Z1447,Z2349,(R u57 Z2947 57)⟩,⟨⟨Z715,Z4029,Z715,Z715⟩,(R u96 (R Z1653 u92 92) 96),Z2471,Z3293⟩,⟨⟨Z969,Z4139,Z969,Z969⟩,(R Z1866 u108 108),Z2667,Z3570⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3860,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1198,Z2054,Z2854⟩,⟨⟨(R u75 Z545 75),Z3953,(R u75 Z545 75),(R u75 Z545 75)⟩,Z1520,Z2379,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z778,Z4048,Z778,Z778⟩,Z1724,Z2562,(R u96 Z3310 96)⟩,⟨⟨Z1016,Z4155,Z1016,Z1016⟩,(R u101 (R Z1904 u69 69) 101),Z2689,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3724,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1960 37),Z2764⟩,⟨⟨Z345,Z3886,Z345,Z345⟩,(R u121 (R u91 Z1265 91) 121),(R (R (R u106 Z2166 106) u108 108) u122 122),Z2903⟩,⟨⟨Z618,Z3977,Z618,Z618⟩,Z1569,Z2414,(R Z3181 u64 64)⟩,⟨⟨(R u96 Z819 96),Z4100,(R u96 Z819 96),(R u96 Z819 96)⟩,Z1797,Z2620,Z3417⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3775,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,(R u85 Z1111 85),(R u101 Z1998 101),Z2795⟩,⟨⟨(R u65 Z437 65),Z3917,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1338 u92 92) u122 122),(R u101 Z2304 101),(R u57 Z2925 57)⟩,⟨⟨Z676,Z4011,Z676,Z676⟩,(R u91 Z1598 91),Z2437,(R Z3233 u64 64)⟩,⟨⟨Z920,Z4127,Z920,Z920⟩,Z1837,Z2655,Z3506⟩⟩,⟨⟨⟨Z164,Z3825,Z164,Z164⟩,(R u85 Z1159 85),Z2034,Z2830⟩,⟨⟨(R u106 Z492 106),Z3937,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u85 Z1478 85),Z2358,(R u57 Z2953 57)⟩,⟨⟨Z721,Z4033,Z721,Z721⟩,(R u96 (R Z1657 u92 92) 96),(R Z2482 u108 108),(R u96 Z3297 96)⟩,⟨⟨(R u91 Z979 91),Z4143,(R u91 Z979 91),(R u91 Z979 91)⟩,(R Z1870 u108 108),Z2677,Z3608⟩⟩,⟨⟨⟨Z265,Z3864,Z265,Z265⟩,(R u96 Z1213 96),Z2058,Z2859⟩,⟨⟨(R u91 (R u75 Z550 75) 91),Z3957,(R u91 (R u75 Z550 75) 91),(R u91 (R u75 Z550 75) 91)⟩,(R u96 Z1530 96),Z2387,Z3105⟩,⟨⟨Z784,Z4083,Z784,Z784⟩,(R Z1737 u42 42),Z2567,Z3321⟩,⟨⟨Z1027,Z4160,Z1027,Z1027⟩,(R u37 Z1909 37),Z2693,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3742,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1080 21),(R u37 Z1970 37),Z2768⟩,⟨⟨Z353,Z3900,Z353,Z353⟩,(R u121 (R u91 Z1277 91) 121),Z2170,Z2909⟩,⟨⟨(R Z643 u5 5),Z3981,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u96 Z1582 96),Z2420,Z3187⟩,⟨⟨(R u96 Z823 96),Z4105,(R u96 Z823 96),(R u96 Z823 96)⟩,Z1801,(R Z2642 u123 123),Z3436⟩⟩,⟨⟨⟨Z141,Z3782,Z141,Z141⟩,(R u21 Z1130 21),Z2016,Z2802⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z3922,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,(R u91 (R u75 Z1384 75) 91),Z2325,(R u57 Z2929 57)⟩,⟨⟨Z692,Z4020,Z692,Z692⟩,(R u96 Z1636 96),(R (R Z2458 u44 44) u64 64),Z3237⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4131,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,(R Z1843 u44 44),Z2659,Z3519⟩⟩,⟨⟨⟨Z175,Z3829,Z175,Z175⟩,(R u85 Z1169 85),Z2045,Z2839⟩,⟨⟨(R u106 Z501 106),Z3941,(R u106 Z501 106),(R u106 Z501 106)⟩,Z1496,(R u106 Z2366 106),(R u57 Z3002 57)⟩,⟨⟨Z738,Z4040,Z738,Z738⟩,(R u37 (R u1 Z1672 1) 37),(R Z2487 u108 108),Z3302⟩,⟨⟨Z989,Z4147,Z989,Z989⟩,(R u101 Z1890 101),Z2681,Z3620⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3874,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u96 Z1219 96),Z2062,Z2872⟩,⟨⟨(R u75 Z556 75),Z3961,(R u75 Z556 75),(R u75 Z556 75)⟩,(R u96 Z1537 96),Z2391,(R u57 Z3117 57)⟩,⟨⟨Z792,Z4087,Z792,Z792⟩,(R u106 Z1755 106),Z2586,Z3327⟩,⟨⟨(R Z1037 u92 92),Z4164,(R Z1037 u92 92),(R Z1037 u92 92)⟩,(R u37 Z1915 37),Z2697,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3680,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1936 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z323 u5 5),Z3879,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1224,(R u121 (R u106 Z2093 106) 121),(R Z2885 u64 64)⟩,⟨⟨(R u28 Z577 28),Z3969,(R u28 Z577 28),(R u28 Z577 28)⟩,(R u96 Z1542 96),Z2399,(R u121 Z3143 121)⟩,⟨⟨Z810,Z4093,Z810,Z810⟩,Z1773,(R Z2593 u122 122),Z3339⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3759,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1104 85),(R u101 Z1985 101),Z2776⟩,⟨⟨Z401,Z3909,Z401,Z401⟩,(R u28 Z1302 28),(R (R Z2194 u11 11) u44 44),(R u57 Z2917 57)⟩,⟨⟨Z656,Z3997,Z656,Z656⟩,(R u96 Z1587 96),Z2429,(R Z3205 u122 122)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4110,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1815,Z2648,Z3458⟩⟩,⟨⟨⟨Z155,Z3789,Z155,Z155⟩,(R u21 Z1141 21),Z2023,Z2812⟩,⟨⟨Z470,Z3930,Z470,Z470⟩,(R u28 Z1414 28),Z2343,(R u121 Z2943 121)⟩,⟨⟨Z700,Z4026,Z700,Z700⟩,(R u96 Z1647 96),Z2464,(R Z3263 u123 123)⟩,⟨⟨(R Z962 u27 27),Z4136,(R Z962 u27 27),(R Z962 u27 27)⟩,Z1854,Z2664,Z3546⟩⟩,⟨⟨⟨Z186,Z3854,Z186,Z186⟩,Z1189,Z2050,Z2850⟩,⟨⟨(R u75 Z542 75),Z3949,(R u75 Z542 75),(R u75 Z542 75)⟩,Z1517,(R u106 Z2373 106),(R u28 Z3067 28)⟩,⟨⟨(R u75 Z757 75),Z4045,(R u75 Z757 75),(R u75 Z757 75)⟩,(R u101 (R u65 Z1703 65) 101),(R Z2537 u81 81),Z3307⟩,⟨⟨(R u28 Z1006 28),Z4152,(R u28 Z1006 28),(R u28 Z1006 28)⟩,(R u101 Z1896 101),Z2686,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3719,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1066 85),(R u101 Z1941 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z333,Z3883,Z333,Z333⟩,(R u96 Z1228 96),(R u121 Z2109 121),Z2895⟩,⟨⟨(R u75 Z592 75),Z3974,(R u75 Z592 75),(R u75 Z592 75)⟩,Z1546,Z2411,Z3167⟩,⟨⟨Z814,Z4097,Z814,Z814⟩,Z1787,Z2616,Z3388⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3763,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,(R u85 Z1108 85),(R u101 Z1995 101),Z2792⟩,⟨⟨Z405,Z3914,Z405,Z405⟩,Z1331,(R u37 Z2278 37),(R u57 Z2922 57)⟩,⟨⟨(R Z670 u69 69),Z4005,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1595,Z2433,(R Z3210 u122 122)⟩,⟨⟨Z901,Z4124,Z901,Z901⟩,Z1822,Z2652,Z3500⟩⟩,⟨⟨⟨Z159,Z3820,Z159,Z159⟩,(R u21 Z1145 21),Z2029,Z2823⟩,⟨⟨(R Z484 u42 42),Z3934,(R Z484 u42 42),(R Z484 u42 42)⟩,(R u21 Z1449 21),(R Z2351 u42 42),(R u57 Z2948 57)⟩,⟨⟨Z718,Z4030,Z718,Z718⟩,(R u96 (R Z1654 u92 92) 96),Z2475,(R u96 Z3294 96)⟩,⟨⟨(R u91 Z970 91),Z4140,(R u91 Z970 91),(R u91 Z970 91)⟩,Z1867,Z2674,Z3582⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3861,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1201,Z2055,Z2855⟩,⟨⟨(R u91 (R u75 Z546 75) 91),Z3954,(R u91 (R u75 Z546 75) 91),(R u91 (R u75 Z546 75) 91)⟩,(R Z1521 u32 32),Z2382,(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨Z779,Z4049,Z779,Z779⟩,Z1728,Z2563,Z3311⟩,⟨⟨Z1018,Z4156,Z1018,Z1018⟩,(R u37 Z1906 37),Z2690,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3733,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1076,(R u37 Z1961 37),Z2765⟩,⟨⟨(R Z348 u69 69),Z3895,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u121 Z1268 121),(R (R (R u106 Z2167 106) u108 108) u122 122),Z2906⟩,⟨⟨Z619,Z3978,Z619,Z619⟩,Z1573,Z2416,(R Z3182 u64 64)⟩,⟨⟨(R u96 Z820 96),Z4101,(R u96 Z820 96),(R u96 Z820 96)⟩,Z1798,Z2627,Z3432⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3776,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,(R u85 Z1112 85),(R u101 Z2000 101),Z2796⟩,⟨⟨(R u65 Z440 65),Z3918,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1339 u122 122),(R u101 Z2307 101),(R u57 Z2926 57)⟩,⟨⟨Z681,Z4013,Z681,Z681⟩,Z1599,Z2450,(R Z3234 u64 64)⟩,⟨⟨Z922,Z4128,Z922,Z922⟩,(R Z1839 u44 44),Z2656,Z3514⟩⟩,⟨⟨⟨Z172,Z3826,Z172,Z172⟩,(R u85 Z1166 85),Z2042,Z2832⟩,⟨⟨(R u106 Z495 106),Z3938,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u85 Z1481 85),(R u106 Z2361 106),(R u57 Z2955 57)⟩,⟨⟨Z722,Z4036,Z722,Z722⟩,(R u96 (R Z1658 u92 92) 96),(R Z2483 u108 108),(R u96 Z3299 96)⟩,⟨⟨(R u91 Z980 91),Z4144,(R u91 Z980 91),(R u91 Z980 91)⟩,(R u37 Z1873 37),Z2678,Z3609⟩⟩,⟨⟨⟨Z287,Z3866,Z287,Z287⟩,Z1215,Z2059,Z2860⟩,⟨⟨(R u75 Z551 75),Z3958,(R u75 Z551 75),(R u75 Z551 75)⟩,Z1532,Z2388,(R u57 Z3106 57)⟩,⟨⟨Z786,Z4084,Z786,Z786⟩,(R u106 Z1749 106),Z2579,Z3322⟩,⟨⟨Z1028,Z4161,Z1028,Z1028⟩,(R u37 Z1910 37),Z2694,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3746,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1081 21),(R u37 Z1971 37),Z2769⟩,⟨⟨Z377,Z3901,Z377,Z377⟩,Z1288,Z2181,Z2910⟩,⟨⟨Z645,Z3983,Z645,Z645⟩,(R u96 Z1583 96),Z2424,Z3188⟩,⟨⟨Z825,Z4106,Z825,Z825⟩,Z1808,(R Z2644 u123 123),Z3437⟩⟩,⟨⟨⟨Z150,Z3783,Z150,Z150⟩,(R u21 Z1131 21),Z2017,Z2803⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z3923,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),Z2329,(R u121 Z2939 121)⟩,⟨⟨Z693,Z4021,Z693,Z693⟩,(R u96 Z1640 96),(R Z2459 u64 64),(R Z3258 u123 123)⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z4132,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,(R Z1844 u44 44),Z2660,Z3521⟩⟩,⟨⟨⟨Z176,Z3830,Z176,Z176⟩,(R u85 Z1170 85),Z2046,Z2840⟩,⟨⟨(R u106 Z504 106),Z3943,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1500,(R u106 Z2367 106),(R u57 Z3010 57)⟩,⟨⟨(R Z746 u11 11),Z4041,(R Z746 u11 11),(R Z746 u11 11)⟩,(R u37 (R u1 Z1677 1) 37),Z2488,(R u96 Z3303 96)⟩,⟨⟨Z990,Z4148,Z990,Z990⟩,(R u101 Z1891 101),Z2682,Z3632⟩⟩,⟨⟨⟨Z300,Z3875,Z300,Z300⟩,Z1220,Z2063,Z2875⟩,⟨⟨(R u91 (R u75 Z557 75) 91),Z3963,(R u91 (R u75 Z557 75) 91),(R u91 (R u75 Z557 75) 91)⟩,(R u96 Z1538 96),Z2392,(R u57 Z3118 57)⟩,⟨⟨Z795,Z4088,Z795,Z795⟩,(R Z1761 u66 66),(R Z2588 u122 122),Z3328⟩,⟨⟨(R Z1039 u92 92),Z4165,(R Z1039 u92 92),(R Z1039 u92 92)⟩,Z1931,Z2699,Z3668⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
