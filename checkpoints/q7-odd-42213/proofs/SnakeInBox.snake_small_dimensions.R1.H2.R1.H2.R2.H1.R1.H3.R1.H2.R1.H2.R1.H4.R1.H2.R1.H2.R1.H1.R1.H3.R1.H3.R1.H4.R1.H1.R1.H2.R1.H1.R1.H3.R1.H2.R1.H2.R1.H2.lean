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
private def s2743052 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1613893) (lf 8855504637150434525356) (lf 136351522422836)) (node (lf 1253401) (lf 14027448463) (lf 2056315) (lf 1253401)) (node (lf 26940786663461) (lf 16980386013) (lf 3522847) (lf 26940786663461)) (node (lf 4094074917) (lf 108203214782563847118798918) (lf 86871619387416) (lf 4094074917))) (node (node (lf 110511187370119) (lf 118210990497927) (lf 9372026984762365821102) (lf 17047249022)) (node (lf 6936696433977169445004) (lf 132505178546321) (lf 114852565098911132447113276) (lf 6936696433977169445004)) (node (lf 1532077) (lf 69825364418591) (lf 3244363) (lf 1532077)) (node (lf 12819341499) (lf 66528037642343) (lf 139648178307096) (lf 12819341499))) (node (node (lf 1220755) (lf 936859236700815496) (lf 958515) (lf 138552827412566)) (node (lf 123705863905425) (lf 14765555860) (lf 115457101795695841518534718) (lf 123705863905425)) (node (lf 7449485359) (lf 123710025212113) (lf 3457383) (lf 7449485359)) (node (lf 16980091061) (lf 128108608430249) (lf 12080021539) (lf 16980091061))) (node (node (lf 1253523) (lf 5436448837) (lf 8121131061) (lf 16643981419)) (node (lf 125355869667493) (lf 8120770585) (lf 17249050873) (lf 125355869667493)) (node (lf 132503030833321) (lf 1876069) (lf 3441021) (lf 132503030833321)) (node (lf 17248542909) (lf 1941739) (lf 123156577386536) (lf 17248542909)))) (node (node (node (lf 13020315782) (lf 125907840344261) (lf 69826572574823) (lf 13423370312)) (node (lf 87971199090824) (lf 8781650092566125265038) (lf 8523833403) (lf 87971199090824)) (node (lf 89464347790445215167578120) (lf 14832738461) (lf 3162411) (lf 89464347790445215167578120)) (node (lf 103366241173668) (lf 131407277777063) (lf 10201096216) (lf 103366241173668))) (node (node (lf 110512261177481) (lf 8486466154191170060422) (lf 13577312605488510992432) (lf 15772221512)) (node (lf 1318945) (lf 1728595) (lf 141304224522429) (lf 1318945)) (node (lf 1417261) (lf 123710025162959) (lf 3490139) (lf 1417261)) (node (lf 9224227824150620029082) (lf 66528037642341) (lf 117658213859356) (lf 9224227824150620029082))) (node (node (lf 1466515) (lf 1044949476249731208) (lf 811091) (lf 15033262176)) (node (lf 303139) (lf 6376054855) (lf 1148555359906676926) (lf 303139)) (node (lf 16040468655) (lf 141302345490593) (lf 3457393) (lf 16040468655)) (node (lf 139100905971885) (lf 136904835899593) (lf 15033172003) (lf 139100905971885))) (node (node (lf 14429708441) (lf 5167947789) (lf 8523817079) (lf 136355548954736)) (node (lf 10846892702916925472774) (lf 16846135515) (lf 141303956250849) (lf 10846892702916925472774)) (node (lf 16174686377) (lf 107598678076773038304034852) (lf 3359103) (lf 16174686377)) (node (lf 17248526497) (lf 1941613) (lf 131952670539816) (lf 17248526497)))) (node (node (node (lf 1122439) (lf 1630279) (lf 132507192058063) (lf 15033983072)) (node (lf 837756402579759250) (lf 123709085573321) (lf 17114816731) (lf 837756402579759250)) (node (lf 128104447385737) (lf 1826911) (lf 3326251) (lf 128104447385737)) (node (lf 1564839) (lf 1044962122311188646) (lf 123155503644696) (lf 1564839))) (node (node (lf 900812294115631238) (lf 4899528773) (lf 9445818464107210014928) (lf 139651399532616)) (node (lf 123705863954585) (lf 1728659) (lf 1139548160517701820) (lf 123705863954585)) (node (lf 15906250925) (lf 140202699612375) (lf 3375461) (lf 15906250925)) (node (lf 68723570810909) (lf 136904835916005) (lf 10603487262) (lf 68723570810909))) (node (node (lf 10537312403) (lf 1794253) (lf 2056403) (lf 138553498501216)) (node (lf 1351717) (lf 8120967255) (lf 141304358969585) (lf 1351717)) (node (lf 1450033) (lf 1153045214564942032) (lf 3473779) (lf 1450033)) (node (lf 1564859) (lf 136905372803241) (lf 16107044899) (lf 1564859))) (node (node (lf 1302675) (lf 15906513101) (lf 8523800663) (lf 139654889193596)) (node (lf 11342766215) (lf 68725987057693) (lf 9482770506747171700960) (lf 11342766215)) (node (lf 1482931) (lf 128108474179749) (lf 3473791) (lf 1482931)) (node (lf 140750240481440) (lf 68726792429645) (lf 13087703092) (lf 140750240481440)))) (node (node (node (lf 1630343) (lf 118211393167559) (lf 140203773452463) (lf 16107724912)) (node (lf 88521223397525) (lf 132505178579145) (lf 14020088513050675347548) (lf 88521223397525)) (node (lf 1044931881915957384) (lf 69825364451415) (lf 3227973) (lf 1044931881915957384)) (node (lf 8120606745) (lf 62129454243941) (lf 15771828248) (lf 8120606745))) (node (node (lf 43432789811215) (lf 110514274869385) (lf 9445818464106941382832) (lf 14362173526)) (node (lf 10805813401) (lf 14765670596) (lf 14093884496544902529086) (lf 10805813401)) (node (lf 12684992653) (lf 9371954918370892693662) (lf 3539301) (lf 12684992653)) (node (lf 16980091067) (lf 132506789404873) (lf 117658348077086) (lf 16980091067))) (node (node (lf 12147957909) (lf 1925327) (lf 1728691) (lf 139653278580836)) (node (lf 125905692598437) (lf 8120885273) (lf 17249067249) (lf 125905692598437)) (node (lf 132503030849705) (lf 1859683) (lf 3219847) (lf 132503030849705)) (node (lf 2089151) (lf 9150666052579048063144) (lf 98967321215016) (lf 2089151))) (node (node (lf 14429708423) (lf 1695823) (lf 17181909224) (lf 14429708423)) (node (lf 15503581351) (lf 139103322218715) (lf 3416479) (lf 15503581351)) (node (lf 1466515) (lf 1044961022799544484) (lf 117657408552976) (lf 1466515)) (node (lf 1614019) (lf 139104396091565) (lf 125356405981236) (lf 1614019))))) (node (node (node (node (lf 1204359) (lf 55530505150469) (lf 9298240007368015970476) (lf 138550545711156)) (node (lf 204809) (lf 14966972615) (lf 8523849851) (lf 204809)) (node (lf 3288670247) (lf 15101304989) (lf 3178789) (lf 3288670247)) (node (lf 3557072917) (lf 108203214782563847118798886) (lf 10200834072) (lf 3557072917))) (node (node (lf 110512261111943) (lf 127007083520135) (lf 9372022478413690945710) (lf 117661166649416)) (node (lf 10551960982613844549658) (lf 132506252353681) (lf 14020088509751603462204) (lf 10551960982613844549658)) (node (lf 1925293) (lf 69825364353055) (lf 3293515) (lf 1925293)) (node (lf 12685107379) (lf 62129454243913) (lf 10469269532) (lf 12685107379))) (node (node (lf 10403094675) (lf 8560226109437932765320) (lf 1007735) (lf 139652339056726)) (node (lf 15100813465) (lf 1761367) (lf 1153061709118554302) (lf 15100813465)) (node (lf 4228243495) (lf 141302345490653) (lf 3375473) (lf 4228243495)) (node (lf 12684992669) (lf 136905372803301) (lf 1597475) (lf 12684992669))) (node (node (lf 14429659283) (lf 6241787981) (lf 8389566565) (lf 16644923512)) (node (lf 125356406571173) (lf 6241869907) (lf 141304224686305) (lf 125356406571173)) (node (lf 11879686289) (lf 107598678076773038304280644) (lf 3473789) (lf 11879686289)) (node (lf 17248542897) (lf 1958123) (lf 125355600674856) (lf 17248542897)))) (node (node (node (lf 4630814725) (lf 15369576645) (lf 62129856897103) (lf 14362001475)) (node (lf 17044376608787) (lf 1712209) (lf 17114833147) (lf 17044376608787)) (node (lf 97318121824421) (lf 16980353181) (lf 3195179) (lf 97318121824421)) (node (lf 103366241173652) (lf 128108608413863) (lf 13087473688) (lf 103366241173652))) (node (node (lf 110512261243017) (lf 8486466157489704943750) (lf 13577312605488242360368) (lf 131954818023496)) (node (lf 18144022470681) (lf 6107619411) (lf 1153060609606910172) (lf 18144022470681)) (node (lf 4094042157) (lf 140202833862871) (lf 3178845) (lf 4094042157)) (node (lf 1548349) (lf 62129454227497) (lf 123155772080156) (lf 1548349))) (node (node (lf 1220629) (lf 12175328519692063703106) (lf 679987) (lf 15772418144)) (node (lf 319523) (lf 12618104422856248672326) (lf 141304359002353) (lf 319523)) (node (lf 12819226791) (lf 141302345474257) (lf 3482023) (lf 12819226791)) (node (lf 1564735) (lf 136904835899561) (lf 15301640227) (lf 1564735))) (node (node (lf 1253511) (lf 7315628109) (lf 8121147495) (lf 139654083887216)) (node (lf 11745435815) (lf 9224371956933029675162) (lf 17249018097) (lf 11745435815)) (node (lf 132503030800529) (lf 125909316706469) (lf 3383707) (lf 132503030800529)) (node (lf 104466222547104) (lf 68727060930661) (lf 136350717116456) (lf 104466222547104)))) (node (node (node (lf 13355786375) (lf 56630687899719) (lf 132507192058031) (lf 15302418532)) (node (lf 1286173) (lf 132505178595529) (lf 17114816699) (lf 1286173)) (node (lf 792726454291169416) (lf 69825498701911) (lf 3522869) (lf 792726454291169416)) (node (lf 12752142502) (lf 1071984270166769830) (lf 125354526933016) (lf 12752142502))) (node (node (lf 15944059559941) (lf 5436416071) (lf 9445818464107210014896) (lf 123159664394326)) (node (lf 123705863954577) (lf 14698602707) (lf 1153060608667254972) (lf 123705863954577)) (node (lf 12684992677) (lf 140202699579599) (lf 3391845) (lf 12684992677)) (node (lf 68723570745373) (lf 128108608659657) (lf 92369580261406) (lf 68723570745373))) (node (node (lf 12147925139) (lf 1925325) (lf 2056371) (lf 139653010145376)) (node (lf 55528894308389) (lf 6510272537) (lf 141304358969569) (lf 55528894308389)) (node (lf 62125695688745) (lf 1153045214564941984) (lf 3252619) (lf 62125695688745)) (node (lf 17114325179) (lf 132506789159081) (lf 16643981347) (lf 17114325179))) (node (node (lf 14429708435) (lf 14832738501) (lf 7986798679) (lf 14429708435)) (node (lf 15503532199) (lf 68725718491165) (lf 3227907) (lf 15503532199)) (node (lf 12550840499) (lf 130307497435301) (lf 3539327) (lf 12550840499)) (node (lf 140750106263712) (lf 139104396091621) (lf 109963242962996) (lf 140750106263712)))) (node (node (node (lf 13356032135) (lf 127007486189767) (lf 140203773255855) (lf 16643981379)) (node (lf 103914654638235) (lf 132506252353741) (lf 14020088513050675347516) (lf 103914654638235)) (node (lf 1044931881915941000) (lf 52232909938719) (lf 3211591) (lf 1044931881915941000)) (node (lf 8120508441) (lf 66527500755045) (lf 131951596797976) (lf 8120508441))) (node (node (lf 6493974569610265067656) (lf 114912455614601) (lf 9445818463007429755056) (lf 15772336214)) (node (lf 10805813393) (lf 14765670548) (lf 14093884496544902398014) (lf 10805813393)) (node (lf 15906349229) (lf 9371950412022486253726) (lf 3359079) (lf 15906349229)) (node (lf 139100906021045) (lf 132506789404841) (lf 123155906297886) (lf 139100906021045))) (node (node (lf 12147990677) (lf 1794243) (lf 137454121795762) (lf 15772467302)) (node (lf 125906229469349) (lf 8120967241) (lf 17249067233) (lf 125906229469349)) (node (lf 11879702673) (lf 6913040483) (lf 3375485) (lf 11879702673)) (node (lf 17114325167) (lf 8855486620552901755048) (lf 13087604776) (lf 17114325167))) (node (node (lf 1761439) (lf 14027448519) (lf 2097401) (lf 1761439)) (node (lf 15503515783) (lf 16980353243) (lf 3547567) (lf 15503515783)) (node (lf 1482805) (lf 1062975421309026468) (lf 136349106503696) (lf 1482805)) (node (lf 1630403) (lf 132507057627309) (lf 126455917625396) (lf 1630403))))) (node (node (node (node (lf 1597575) (lf 11953832472922519257092) (lf 9298226494919463764140) (lf 139650057355316)) (node (lf 10805780629) (lf 16040714439) (lf 8389615707) (lf 10805780629)) (node (lf 3288670245) (lf 139103322218701) (lf 3227943) (lf 3288670245)) (node (lf 93091568025196665124454420) (lf 108203214755541699262988326) (lf 92369177608216) (lf 93091568025196665124454420))) (node (node (lf 92919001391241) (lf 7896134315035445444742) (lf 1974385) (lf 123158724870216)) (node (lf 10551960982613844549646) (lf 8855378520966094717072) (lf 141304224768221) (lf 10551960982613844549646)) (node (lf 1925295) (lf 123710025195735) (lf 3342667) (lf 1925295)) (node (lf 12685107355) (lf 62129454243881) (lf 13087506460) (lf 12685107355))) (node (node (lf 12013707411) (lf 1044945627757707400) (lf 974931) (lf 125359358771296)) (node (lf 15100813457) (lf 6376054867) (lf 1153061709118423230) (lf 15100813457)) (node (lf 11879702695) (lf 123710025212065) (lf 3408241) (lf 11879702695)) (node (lf 16980091053) (lf 132506789388489) (lf 13422362659) (lf 16980091053))) (node (node (lf 10671562887) (lf 6241755205) (lf 8389566517) (lf 16913358972)) (node (lf 1368103) (lf 104576584825608357357961242) (lf 17249050865) (lf 1368103)) (node (lf 16174686381) (lf 107598678076773038304280612) (lf 3506557) (lf 16174686381)) (node (lf 12685025441) (lf 1925347) (lf 126455112319016) (lf 12685025441)))) (node (node (node (lf 78582687194285503361908741) (lf 15369609413) (lf 69826572574767) (lf 14362894422)) (node (lf 32437673631771) (lf 62128917192777) (lf 16980599003) (lf 32437673631771)) (node (lf 128104984289447) (lf 139103053652125) (lf 3244331) (lf 128104984289447)) (node (lf 99517749035156) (lf 1071984270166999238) (lf 109961363914776) (lf 99517749035156))) (node (node (lf 756688309946753158) (lf 1646665) (lf 13577312604388730732592) (lf 136352864600136)) (node (lf 18144022470673) (lf 1761491) (lf 1153060609606910140) (lf 18144022470673)) (node (lf 11879686309) (lf 140202833862863) (lf 3318163) (lf 11879686309)) (node (lf 68723570860061) (lf 66528037642313) (lf 15771861020) (lf 68723570860061))) (node (node (lf 99516071190675) (lf 1695949) (lf 111830139851395718072385586) (lf 131956428636256)) (node (lf 417827) (lf 122060220809414) (lf 141304359002337) (lf 417827)) (node (lf 16040452263) (lf 123709890896033) (lf 3359091) (lf 16040452263)) (node (lf 69823216705567) (lf 128108474212521) (lf 15435874339) (lf 69823216705567))) (node (node (lf 14429659271) (lf 14027432133) (lf 8121147479) (lf 138555109113976)) (node (lf 96218610196615) (lf 1810525) (lf 17249018081) (lf 96218610196615)) (node (lf 8855234388183685070992) (lf 130307766132933) (lf 3408255) (lf 8855234388183685070992)) (node (lf 140750240579760) (lf 68727060930637) (lf 138549740404776) (lf 140750240579760)))) (node (node (node (lf 1171591) (lf 56630687948871) (lf 132507191861423) (lf 15436636262)) (node (lf 51131384569883) (lf 132506252353743) (lf 9372081034554964132026) (lf 51131384569883)) (node (lf 1044931881915957412) (lf 53332690001951) (lf 3211577) (lf 1044931881915957412)) (node (lf 3557105689) (lf 1071983720075411622) (lf 126454038577176) (lf 3557105689))) (node (node (lf 17043571204103) (lf 5436416069) (lf 8892402629997261095088) (lf 125358687682646)) (node (lf 15100813471) (lf 14698569875) (lf 2089087) (lf 15100813471)) (node (lf 11611185293) (lf 9371954918371161194654) (lf 3424613) (lf 11611185293)) (node (lf 12685107381) (lf 128108608659625) (lf 98966650126366) (lf 12685107381))) (node (node (lf 99516339658901) (lf 1695939) (lf 1859795) (lf 15772450916)) (node (lf 88253503491431971867082756) (lf 8120885321) (lf 17249067257) (lf 88253503491431971867082756)) (node (lf 62125695639569) (lf 1153045214564843680) (lf 3449251) (lf 62125695639569)) (node (lf 1564847) (lf 136904835670185) (lf 16912449571) (lf 1564847))) (node (node (lf 1761427) (lf 15906480325) (lf 2039929) (lf 1761427)) (node (lf 127004935774343) (lf 12839366271999406604316) (lf 3350935) (lf 127004935774343)) (node (lf 12148170899) (lf 1062977070778040516) (lf 83572547584016) (lf 12148170899)) (node (lf 565315) (lf 132507057823949) (lf 117659824472116) (lf 565315)))) (node (node (node (lf 22541129293829) (lf 113812943986823) (lf 9372026984762366017710) (lf 16644595832)) (node (lf 121508719763613) (lf 132506252353737) (lf 14020088513050675216444) (lf 121508719763613)) (node (lf 10994736881380318609442) (lf 69825364451359) (lf 3162443) (lf 10994736881380318609442)) (node (lf 171527303921688) (lf 57731273498697) (lf 136349643374616) (lf 171527303921688))) (node (node (lf 7674638256168252850312) (lf 128107132035269) (lf 1007733) (lf 131955757547606)) (node (lf 15100813469) (lf 14094467220) (lf 14093884496544365527102) (lf 15100813469)) (node (lf 3288719399) (lf 1843297) (lf 3408231) (lf 3288719399)) (node (lf 12685058221) (lf 136904835915977) (lf 136350046027806) (lf 12685058221))) (node (node (lf 810733705035423890) (lf 1925339) (lf 8389599349) (lf 136354877866086)) (node (lf 125906229502117) (lf 6510157849) (lf 141304224751857) (lf 125906229502117)) (node (lf 16174686383) (lf 15504023779) (lf 3391869) (lf 16174686383)) (node (lf 12819341489) (lf 9150634525732254580904) (lf 109962437656616) (lf 12819341489))) (node (node (lf 1761415) (lf 14966989007) (lf 2040040) (lf 1761415)) (node (lf 1035923583082487942) (lf 14832853149) (lf 3383707) (lf 1035923583082487942)) (node (lf 4094074931) (lf 1062977070777794724) (lf 139647641436176) (lf 4094074931)) (node (lf 1728707) (lf 139104127590605) (lf 15772057652) (lf 1728707))))) (node (node (node (node (lf 1597587) (lf 13758963909) (lf 1957999) (lf 13422362691)) (node (lf 10805780617) (lf 16040845519) (lf 8523833435) (lf 10805780617)) (node (lf 7046832169) (lf 16980353229) (lf 3375401) (lf 7046832169)) (node (lf 103915996881045) (lf 108203214782563847118569510) (lf 98966247473176) (lf 103915996881045))) (node (node (lf 110511187435657) (lf 8486430125394151096454) (lf 13577312605488510992464) (lf 13422649416)) (node (lf 10805829787) (lf 8855446076609906966672) (lf 141304224768189) (lf 10805829787)) (node (lf 128655344124076) (lf 140202833862875) (lf 3408215) (lf 128655344124076)) (node (lf 16845873339) (lf 66527500754985) (lf 109961632350236) (lf 16845873339))) (node (node (lf 1269907) (lf 1044949476249747592) (lf 1007715) (lf 126458870415456)) (node (lf 8264866511433774596240) (lf 5839151175) (lf 1153061708313116862) (lf 8264866511433774596240)) (node (lf 12819243183) (lf 123710025113761) (lf 3441009) (lf 12819243183)) (node (lf 16980091037) (lf 132506789388457) (lf 14362001443) (lf 16980091037))) (node (node (lf 1302681) (lf 7315497029) (lf 7852564533) (lf 17047576702)) (node (lf 56628003282983) (lf 14967087323) (lf 17249050849) (lf 56628003282983)) (node (lf 11879653521) (lf 107598678058756990325784612) (lf 3539325) (lf 11879653521)) (node (lf 17248526513) (lf 2056427) (lf 15771959336) (lf 17248526513)))) (node (node (node (lf 4765048839) (lf 1026932878649893058) (lf 140203907735783) (lf 15033172035)) (node (lf 50029859676187) (lf 62128917192721) (lf 16980598971) (lf 50029859676187)) (node (lf 97318121808009) (lf 9298167940976811278492) (lf 3309867) (lf 97318121808009)) (node (lf 103366241058964) (lf 1071984270166999206) (lf 117657945423896) (lf 103366241058964))) (node (node (lf 900803498022609030) (lf 44535120453701) (lf 141303419347153) (lf 138551887888456)) (node (lf 10805829785) (lf 1794259) (lf 1153060609606779068) (lf 10805829785)) (node (lf 12685025453) (lf 140202833862815) (lf 3514795) (lf 12685025453)) (node (lf 68723570810925) (lf 132506789404901) (lf 136349911810076) (lf 68723570810925))) (node (node (lf 10268876947) (lf 1679555) (lf 2056419) (lf 136354475212896)) (node (lf 811043) (lf 6510272585) (lf 17249067261) (lf 811043)) (node (lf 16040583343) (lf 141302345474209) (lf 3391859) (lf 16040583343)) (node (lf 69823216607263) (lf 136905372803273) (lf 1925155) (lf 69823216607263))) (node (node (lf 1761433) (lf 14832771277) (lf 8523800679) (lf 139654620758136)) (node (lf 127005338443943) (lf 68725718605853) (lf 17248952545) (lf 127005338443943)) (node (lf 1466419) (lf 130307766132901) (lf 3441023) (lf 1466419)) (node (lf 140750240579744) (lf 68727060930605) (lf 139649252048936) (lf 140750240579744)))) (node (node (node (lf 1368199) (lf 98530627489893313900199942) (lf 140203773452495) (lf 1925315)) (node (lf 85837127663781805736230924) (lf 123709085556937) (lf 2072701) (lf 85837127663781805736230924)) (node (lf 1044928033423917192) (lf 69825498701855) (lf 3547567) (lf 1044928033423917192)) (node (lf 8120606761) (lf 1908841) (lf 10201423896) (lf 8120606761))) (node (node (lf 25840603766799) (lf 128106595147973) (lf 9445818464107209818288) (lf 126458199326806)) (node (lf 88521223381137) (lf 14832672917) (lf 14093884496544902529118) (lf 88521223381137)) (node (lf 15906218149) (lf 9371954918371161129118) (lf 3457381) (lf 15906218149)) (node (lf 12685107357) (lf 136905372803303) (lf 109961766567966) (lf 12685107357))) (node (node (lf 10537345173) (lf 1794255) (lf 1859763) (lf 136354743648356)) (node (lf 99517413531813) (lf 5839069209) (lf 141304358904033) (lf 99517413531813)) (node (lf 11879702697) (lf 1153045214430625952) (lf 3187075) (lf 11879702697)) (node (lf 1564831) (lf 9150666052579048063176) (lf 17046683683) (lf 1564831))) (node (node (lf 1302663) (lf 15906611405) (lf 17181909224) (lf 1302663)) (node (lf 11745419399) (lf 15101305051) (lf 3375365) (lf 11745419399)) (node (lf 1532083) (lf 1062977070778040484) (lf 109960827043856) (lf 1532083)) (node (lf 581699) (lf 132507057823917) (lf 123157382692916) (lf 581699)))) (node (node (node (lf 92919001325703) (lf 127008023060679) (lf 8855513644349823500462) (lf 16913031292)) (node (lf 121506572181645) (lf 123709085524113) (lf 14020088513050138345532) (lf 121506572181645)) (node (lf 1433773) (lf 69825364418639) (lf 3195211) (lf 1433773)) (node (lf 4228358203) (lf 57731273498665) (lf 138548666662936) (lf 4228358203))) (node (node (lf 7674638256168252833928) (lf 1044949476249747652) (lf 958547) (lf 136353804124246)) (node (lf 10805780625) (lf 120960373522580) (lf 14093884494345342271550) (lf 10805780625)) (node (lf 4228259887) (lf 6510321745) (lf 3424615) (lf 4228259887)) (node (lf 12685058205) (lf 136904835915945) (lf 11274616867) (lf 12685058205))) (node (node (lf 10671562899) (lf 1053962173398220994) (lf 8121131109) (lf 16108052592)) (node (lf 98967590600869) (lf 8120967193) (lf 141304224751841) (lf 98967590600869)) (node (lf 11879686313) (lf 1053968771944571074) (lf 3416479) (lf 11879686313)) (node (lf 12819341473) (lf 893035) (lf 117659019165736) (lf 12819341473))) (node (node (lf 963857191877623942) (lf 16040730831) (lf 17181909224) (lf 963857191877623942)) (node (lf 1384489) (lf 15101305037) (lf 3522845) (lf 1384489)) (node (lf 33538661834789) (lf 1892455) (lf 85772107743256) (lf 33538661834789)) (node (lf 1859779) (lf 139104127590573) (lf 131953475846196) (lf 1859779))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x282339c4830975 0x49a050c133026a 0xd5a0e9c1d303b6 0x157c299467589b6) (w 0x62a33bc5450a67 0xccc1664679837e 0x19ee2af855c8667 0x83a33ec4090971)) (q (w 0x123425582b907e6 0x10c048467f855e 0xc9c12f40438132 0x114415d4099865a) (w 0x122c25546818956 0x1a162b585688d07 0x127425d86878ab6 0x12ee24184710642))) (q (q (w 0x109c24c867b0a89 0x138427686508d13 0x19b427384aa8d17 0xd6c1c0468d8c9e) (w 0x122c26784ae8d1f 0x1a4e02c82ba8d23 0x2be06180af0b75 0x1a4234ac48b095d)) (q (w 0x153422646978382 0xef423e44fd89fa 0x1a661ea847e8a9b 0x16342c983c90b39) (w 0x1a7607983908d37 0x12b234fc2070571 0x133434a46a18916 0x1a8e2b5855a8d2b)))) (q (q (q (w 0x49a352c3cf08fd 0x81c16046a782be 0x1aae0b481f28d53 0x150a356c29d06ad) (w 0xf5423e46af8ad6 0x1ace1f984b28d63 0x148a35ac0590c09 0x474125850f0a5a)) (q (w 0x14c0ba818a8a1f 0x14b602980088a47 0x2235bc16903d9 0x70425746b98442) (w 0x47427a85108d77 0x144615682ba89eb 0x49a35ec4710cdd 0xc2c15d46bf891e))) (q (q (w 0x1b0e0b8818a8d83 0xb02362c61d0011 0xea42c946c780a2 0x7ec35c46c98b36) (w 0x1b2e148825e8d73 0x14ea1a4c349095d 0x1abc2b446cd8ad6 0x97a367c4b90d5f)) (q (w 0xa0c368c2e704e6 0x7c2369c35506ae 0x18400446d582d2 0x5a408c46d780d6) (w 0x188436b46d987a6 0x1b762aa85608db7 0x12721c5c38b08f9 0xba422d46df85e2))))) (q (q (q (q (w 0x1b8e18486a88dc3 0x1b4615e86d10575 0x7aa252c4a508b5 0xde2372c14b028a) (w 0xbb415c46e78416 0x14342a984f28dd3 0x4dc20140018002 0x46a279c37506f2)) (q (w 0x100e2018131026e 0x49a375c49508b5 0x12720ddc1bb0392 0xd9227cc4f90aba) (w 0x5c40c64447888e 0x1bbe1fe83748ddb 0x49a378c1d103dd 0x5140f644938926))) (q (q (w 0x99c24c46f38296 0x1bde0b881888deb 0x17a2077c0ef024d 0x1be62f184eb07d6) (w 0x47227dc4fb0a25 0x37437b40018002 0x1436286811c8a27 0x49a290c5210495)) (q (w 0x152c2a446fb836a 0x1bf6099818a8a93 0x124a37fc3ff06ed 0x122c261449387ce) (w 0xaec15880088e03 0x17ba382c52d0e07 0x116a383c5df0626 0x1262384c2b102f2)))) (q (q (q (w 0x6f437d470b87d6 0x12dc35784288df7 0x1c3e2b585308e1b 0x10a2388c4ed08f5) (w 0x56c37d46cf8d9e 0x622389c1f103de 0x4c42568453025a 0x5c40eb81928e2b)) (q (w 0x1c6620484b68e2f 0x19a4277829d086d 0x143a38dc4070812 0x99c38ec08d011e) (w 0xd9c1b280a301ce 0x141c29885010212 0x15a42b9856b0a2e 0x19b424184630982))) (q (q (w 0x9e414383510602 0x186c33186610846 0xe7c1ad866f0ba6 0x1c3c2b440e78cba) (w 0x1304133c3670213 0x12cc336848308c6 0xf6411f8201056e 0x19bc07f80e7086e)) (q (w 0x197432b839f06b6 0x15ac2a1842881cf 0x19b4334856907d6 0x9e627384ef097e) (w 0x19cc1ecc6af0855 0xd3433484b30cda 0x7cc073828b053a 0x20c316871b04f2)))))) (q (q (q (q (q (w 0xc8432b839f05ae 0x4a409b812d01ba 0x7540ec81270cde 0x11cc33181cb03a2) (w 0x2ac37b80d10cba 0x5c40c5805b0b5e 0x20e0cd81950c02 0x90417f82f70d95)) (q (w 0x64a055c20b0572 0x1c5c2de81710106 0x20e0cd81950c02 0x82c008852d0579) (w 0xf6425b40ab8156 0x1bec0ea819281cf 0x18040b886630106 0x20e0cd8711032a))) (q (q (w 0x1f41a6c0750d89 0x20c283c63f0857 0x15ba041c19b0e22 0xadc1a846cb8aaa) (w 0x108414882870482 0x198c1cb83b904f2 0x108213cc4070cde 0x9e41238291053a)) (q (w 0x19ca13cc6570cc6 0xadc346846304ce 0x11c419e82410402 0xbdc15c42678642) (w 0xa4414b823d04be 0x113c22a835904ce 0x9e41c98395072e 0x204020807f0022)))) (q (q (q (w 0x4dc06884710c3a 0x75c2de83210dee 0x764337842b0c7e 0x75409386fb0396) (w 0x5c40c981d10cc6 0xb5c31642678cae 0x62c06e826704f3 0x49c215863f0dee)) (q (w 0x64c0e881d50df6 0x99e331860102e2 0x11ea15bc4e908f1 0x4bc0b6468d89a6) (w 0x1c3e0f881ef0292 0x99a36ec6dd0a69 0x66c0ca80830e22 0x99e00b834c8107))) (q (q (w 0x20c0cd87110c7e 0x1c5e15886c4869b 0x38415880ab04f1 0x63409980ff0d8a) (w 0x1874296818b0cc6 0x1804055c01702e2 0xd34041819b032a 0x70433286fa8107)) (q (w 0x6dc0e18126869b 0x14ee351853a8e3f 0xd6c1f583830936 0x1c861e4847c8d47) (w 0x14b2351c4630d45 0x1c440414723802e 0x5cc07081888107 0x1c4430047258242))))) (q (q (q (q (w 0x1ca6296818a8e4f 0x75400c872b8df6 0x1cb60b881fb0326 0x6c395c0f90e55) (w 0x198c0b881fb0e5a 0x99c396401b8e22 0x7ec00d82290cc6 0x6e11680190e22)) (q (w 0x5c40c580410d89 0x1cb6142842084cf 0x99a00dc19b0035 0x198c0c981d50df6) (w 0x66c38881710032 0x14b4070818c8e5f 0x3fc07e811f01fe 0x1caa1b0c36102e2))) (q (q (w 0x5c400c866303f6 0x82c38b82bc8e57 0xd8432b87178a5a 0x18b400c81fb0e56) (w 0x1cbc0cd87110036 0x7ec296401b8106 0x63438b80e08107 0x65400d872686c3)) (q (w 0x15542a3401b8336 0xfac1c1853f0852 0x120c20486a28a8f 0xd6c20485468e2f) (w 0x1c9e33b84288a8f 0x7c40f981d50e3d 0x49c38f86f08e57 0x1bc6395816502ba)))) (q (q (q (w 0xd5a397c0590319 0x1cce1828731852e 0x14fa29ac5550a69 0x130626086cb8d96) (w 0x1502073c48301cd 0xca41aa45418a96 0xdc38e4735852a 0xd401b80008e6f)) (q (w 0x28c052808d0116 0xfac24d4001815a 0x22e2a58536806b 0x62a046c3b108f9) (w 0x5140f8453780b2 0x1bec0b181f28a97 0x31438981db03a6 0x7540b281268e27))) (q (q (w 0x1ce60f781f303a2 0xe1a39dc0f90325 0x3821c3c4b70592 0x13bc14e8439078a) (w 0x15b41c384090b36 0x15742c6855f0a7a 0x11a422e849d05aa 0xdac1af43878906)) (q (w 0x163c156845b057a 0xbb417b8387092a 0x162c296818d0e06 0x165425a859f0b32) (w 0x5142ca83a706d7 0x39407c814d01ee 0x6ac0b880ff0326 0x1bec0ea81bd036a))))))) (q (q (q (q (q (q (w 0x65c2c381c10b32 0x10436843878b3a 0xcb4197832b00fe 0x3dc26184c708a2) (w 0x168426d8193029a 0x162c37d81d5070e 0x65c2c381710b32 0xd3c382432f8b3a)) (q (w 0x162c07b86f30dca 0x7540c981970b0e 0x3de0cb858702e2 0x12ca1c3c1d1024d) (w 0x167c27383a78602 0xcc101800c8abb 0xdc000871d003a 0x28c05285750072))) (q (q (w 0x165c2c480a9018a 0x25424d40018b06 0x2b41f580a30932 0xec27785750b36) (w 0x16c2bf800103e6 0x145c2ad84f70a02 0x19cc2b485730ad6 0x12c19084690906)) (q (w 0x164c2ae800188be 0x3740968137026a 0x4a437b818b01a2 0x442c081270b1e) (w 0x75c0e8807d002a 0x5c42cc81930396 0x3607b81970b0e 0x1ca200ec1d90325)))) (q (q (q (w 0x168400681710b16 0x65c2c38171003a 0x5c0208008801b 0x5c4197800d0316) (w 0x162c2ce81970b0e 0x14da006c7110036 0x96c375401b82e2 0x1b5c019c1fd03fe)) (q (w 0x1b5a01bc171024a 0xdc37d80958c2e 0x130a01bc1b50382 0x51437d849307c6) (w 0x30c01b84db03e2 0x199201bc01b037a 0x49c1f383e1095a 0xd3437b81f3025a))) (q (q (w 0xde0c8803681ef 0x74424b84e701ed 0x185c01940f783aa 0x740e880f70dae) (w 0xaf2019c0c302e2 0xcc0c940f780b2 0xab407b403382e2 0x80e0ae86fa828b)) (q (w 0xcbe0ea854b0325 0x1bea019c0370065 0xde0f981f103aa 0xd3633581550af9) (w 0xf227bc4bb0b79 0x5340c9403d853e 0x152e1ad8382853f 0x157621b83f501c1))))) (q (q (q (q (w 0x64a2b4c6fd0319 0x4dc259456b8396 0x7440ea81270602 0x139c0e081ed0312) (w 0x5341b5458982e2 0x5c40c9801701f2 0x1bec0ea85990b12 0x15a40c581ab036a)) (q (w 0x2621b5c59902e2 0x131c0c683470aba 0x1bec0aa814d0b36 0xdc0f68575037a) (w 0x136c0ec801d0e26 0x54407f836b0b42 0x2660b885990b16 0x1bec0ea87230325))) (q (q (w 0xdae2cc81710b16 0x4d406e80010b25 0x7440ea81270252 0x64c2c0858f0396) (w 0x1dc03e80150022 0xdac0c48009002e 0x16242cf81710b16 0x131a000c0410b32)) (q (w 0x1bec03f814d0656 0xdc0f68017016a 0x168426d81d9003a 0x54404c80410002) (w 0x4140cd81710b32 0xcc0068103020e 0x26624984c28003 0xd82082c7110b39)))) (q (q (q (w 0x3e405582290a5a 0xb0c0b880ff002e 0x7540c980ab8c3a 0x6f40b886630df6) (w 0x1d40044105820a 0x1874082863f00fa 0x41601980010e22 0x4d638d84c10a95)) (q (w 0x8a614e83b9048d 0x5542bd80c50079 0x4d432e82290cd2 0x37432b827902a2) (w 0x7541908127026e 0x64c2de81cb03a2 0x1dc00a80190022 0x11c40c48267002e))) (q (q (w 0x19b4241859d02e2 0xf60a886630b12 0xf431f807d04cd 0x40c08381050e22) (w 0xf60008033001a 0x2ac263832b0c7d 0x7b40de86fb029a 0x19bc26d81d9003a)) (q (w 0x1c440b8859d0cc6 0xcc0068151007a 0x5c0c940018002 0xce2aa853e801b) (w 0x1b5a01ec3010575 0x40cb80ab8be2 0x7140dc81268207 0x4140a48700820b)))))) (q (q (q (q (q (w 0x4d630e86d6820f 0x145c28041038206 0x40e38881028453 0x1802133c36d0955) (w 0x16721b0c5870336 0xd841b5c197032a 0x4081871106c3 0x40e23686bc8003)) (q (w 0xde01b82030e71 0x1252101c3210ce5 0xf8c211449587ce 0x8ae0fd822a8847) (w 0x107220fc3e3083d 0x7ec113441d87c6 0xd7e0ff835e844f 0x83a112c1fb0449))) (q (q (w 0xf8c210420f83f2 0x10061f084008843 0x1cb2202c3e10809 0x13a435244c187c6) (w 0x15602a86788a03 0x85a074c0cb01d1 0x32406a41f783ee 0x8160fa820481ab)) (q (w 0x80a10bc1c90e29 0x7e4369420388e2 0xf861f084028a5b 0x1c5a201c3990a8d) (w 0x96c33f453f8732 0x41e0f381068a8f 0x4720f3c3990d45 0x142c08e45098a12)))) (q (q (q (w 0x142e28e824a823b 0x92a28ec51f0495 0x14a4172424b8a4a 0x147e2a7844c85cb) (w 0x147a226c5510899 0x14bc172451f8abe 0x13fe28b84fe85cb 0x142a284c5570a11)) (q (w 0x156408e450b8aae 0x145e2ac851c823b 0x1462282c5530a09 0x185c00445198aa6) (w 0x95612a80088a3b 0x220fec1fd0011 0x170c00441f983f2 0x7ee0fd80088a4b))) (q (q (w 0x220ffc1ff0011 0x96c004424f849e 0x14a62ed800884b7 0x22297c6130011) (w 0x187c004454f8c12 0x154e31080088aa3 0x222aac6190011 0x185400445578c1a)) (q (w 0x15762c580088ab3 0x222afc6110011 0x169400445898be2 0x1e003825e8013) (w 0x100a002c00504bd 0x11bc29f425f88de 0x14fe12885468807 0x922083c1dd020d))))) (q (q (q (q (w 0x77614e83c50416 0x6342a3c56901c1 0x1400386c48b17 0x118c01a45a58cc6) (w 0xc9c1968004806b 0x176e09d84ae8b87 0x9d422885f18802 0xc0434082bb0582)) (q (w 0xa741e982468c13 0x17c62f884aa8c1b 0xb0434982b103f1 0x28c39b80a48c23) (w 0x14a201cc0a50072 0x7c2051c06b00c2 0x296082810703b6 0x7bc0ad8163070d))) (q (q (w 0x7540f8410783e6 0x41c082815b070f 0x29605281ee8c27 0x85c0a38725024d) (w 0x1afa30ac1f303de 0x4c625984af0262 0x185230bc48b0989 0x4dc07046158382)) (q (w 0x12cc25784530312 0x58c0ad81268c33 0x187624784ae82c7 0x1a7a199c2190665) (w 0x133c30b461f860e 0x19e61f484268c43 0x19fe1ad84090701 0x32406783650b95)))) (q (q (q (w 0x1a8e1f583628d03 0x13c235ec4830069 0x7ae0f981eb03b2 0x1ce03980790d89) (w 0x1e609f81410971 0x154209fc4cf0d41 0x1b0a0a0c07d00ea 0x103c21c46a18382)) (q (w 0x1b461ad83628d7f 0x7b2369c1c10ded 0x1429746d783b2 0x11ac2a546e5800e) (w 0x122624484b888d7 0x12e615e8273061d 0x3e620980f9071d 0x18ec00380050aad))) (q (q (w 0x1bce0ea81ec8dd7 0x132237ec07b0b79 0x110c25e44c9889e 0x74c04c4443897e) (w 0x26626c816502ba 0x1b0a25ec4510571 0x169225fc1bf00b6 0x1b741b144d9860e)) (q (w 0x118c1f882610932 0xa4c14c85a484c3 0x69e0d387248e07 0xaec15e8273041d) (w 0x1bda389c0530e0b 0x140fc471581c2 0x1c6e0fc82bc8e2f 0x5960b2815d024d)))))))) (q (q (q (q (q (q (q (w 0x7ca38ec4eb08f5 0xf941af47238176 0x1c9602982bc86bf 0xab4110823703f6) (w 0x152c08084288e53 0x11da396c54906ca 0x9fc21044d189a2 0xab439482cc84ff)) (q (w 0x7de00781f68e53 0xb3239bc0eb0325 0xe2c1c743318662 0x1040fd438b871a) (w 0xc5618a85b28e7b 0x11fa39fc20b0579 0x1a223a0c3cf09d6 0x1c32344c4090906))) (q (q (w 0x1c3623784090906 0x8aa3a1c4df08f5 0x120c36742838506 0xd141a446cf87d6) (w 0x1d161f984aa8693 0xe1a052c1d90149 0x1ce40dc810502ca 0x1d2622c80f68e8f)) (q (w 0x11ea04cc40f0131 0xe5c23e440f89aa 0x1d36270847a8e97 0x19cc24184f90ad9) (w 0x25a27cc2f10362 0xc542ef409784d2 0xc5626780a484d3 0x1d1a380c4cf0e01)))) (q (q (q (w 0xedc23e474f89ca 0x1d4e26e847a8ea3 0x382216c28f0859 0x44044475586e2) (w 0xa7a3acc1e90eaf 0xb4c2ef429f829e 0x5c4006475b80ea 0x16143ad8528801b)) (q (w 0x5c400e80170146 0x103c2f581990bb2 0x1a423adc0a30b0a 0x17aa3aec1c70616) (w 0x28c2c2875f85be 0x1c6623787188ec3 0x1a8e1ad84630d45 0x152424c833f084d))) (q (q (w 0x12dc2b685710cf6 0x120c231846f0812 0x178c37c85e90bca 0xf241e783bd0bda) (w 0x11f423d874d072e 0x28c2c282dd0bba 0xcfe3b0875b0bde 0x102438c86af084d)) (q (w 0x178e15682b88bbb 0x16ca1c4c38901f9 0x16ca2f2c31700f6 0x7640eb85ef062e) (w 0x1f403b82688b67 0xa7c1c4801c84d3 0x11e426284c708a6 0x1794383438989aa))))) (q (q (q (q (w 0x16cc13483890bde 0x16143af833f0622 0x82c15c42698146 0x1d403e8528867f) (w 0x28c2c282d90bbe 0x28c38885ea8147 0x10ea051c2690bc2 0x641664269853a)) (q (w 0x184a2c2c2ad0713 0xe641b245b3818a 0xab438d45df86b6 0xd7422d45e580ea) (w 0x62c0ba81f88bd3 0x1abe14e83508c27 0x37a37cc32d098d 0x71c2574707826e))) (q (q (w 0x122c0e284ac8e37 0x9cc15e475b87fe 0x12e415d475f8576 0x5ae0b5803e8973) (w 0xb323b0c30306a5 0x19dc2134763855a 0x12a40c5476586c6 0x1d9e07b82c108b2)) (q (w 0x9223b4c2ad0c3d 0x30c1a9476b8526 0x82c160476d89ce 0x1dc615882ba8edf) (w 0x52e08a814b03e1 0x1aea3b9c2b10e7d 0xe240fd477589ce 0x1de622884aa8eef)))) (q (q (q (w 0x9b613682710572 0x9b2058c0b10675 0xefc23e477b84de 0x1dfe02b85108efb) (w 0xb3220ac4150865 0x82c2f14227844e 0x1e0622a83748bc7 0xde4383c70706e9)) (q (w 0x9223c2c4550f07 0x13c3b94787853a 0x1ace27186b28f13 0xf6a36cc02b0db1) (w 0xc0415c478b89d6 0xc0426686828f1b 0x1e461e1847c8f1f 0x622350c0590d41))) (q (q (w 0x1a9a0b9c0db02e6 0x4c11546a782ae 0x1e4e11f8249050a 0x6323cac35d0d39) (w 0x15723cbc17100b6 0x1e662cc8005000e 0x1e6e14882970009 0x1b7a198c2b30661)) (q (w 0x1e5236fc4830362 0x71c2564795876a 0xbfc34f479d889e 0x1e7e229832e8d3f) (w 0x1e862eb84030ba1 0x62c3d1c0410a49 0x1ac03085248f4b 0x179603e85e48f4f)))))) (q (q (q (q (q (w 0x32c26984e90f41 0x134c16985c889a7 0xf241de85cb0b9a 0x17942e382d70b8a) (w 0x1d342ea847b08fa 0x1e9400b87a30356 0x1722269c171002e 0x1f42e382d30e22)) (q (w 0x1bec0c580410a4a 0x173c269819303aa 0x75439b44d382e2 0x11cc109838489d3) (w 0x16c21c2c0cf0196 0x15c438c831700ce 0x32c20483830a82 0x11ea2d8c46f019e))) (q (q (w 0xf441e183cf0f16 0x160c1cb85b10ba2 0x1d342ea848309a6 0x175c2e687110b92) (w 0x12622d8c47d081e 0x1542b185a305e2 0x118c1f586810116 0xedc1d885d10b96)) (q (w 0x17242d8847d072e 0x103c2eb84830e22 0x1d342ea84d30b06 0x1b7424c405582e2) (w 0x134e2e583eb0d02 0x14922d8c4090705 0xb642e3807500fa 0x1543d385830ba6)))) (q (q (q (w 0x14960b8872e80ab 0x1796078804700fd 0x174236ec7a70b05 0xe1420485c5079e) (w 0xe5c06780cb0706 0xc1420084ac8f17 0x17341c285c4860b 0x1cfa1dbc3b7079e)) (q (w 0x35c08a44ad855a 0x1e8e1e5847c8f43 0x134e2e5846309a5 0x16c23d2c4d50bad) (w 0x12da2d8c0cf0196 0x1a023d4c4830626 0x5ca3d5c5cb07d6 0x6c42d14173836a))) (q (q (w 0x3340258057030a 0x1542e084650192 0x1a041f585d08097 0xe5c1e583d10b96) (w 0x61602a85c108ca 0x17040ca85bf08fa 0x1eaa0dac53300aa 0x168e02a85c108ca)) (q (w 0x17040da81990ba5 0x6d63d3858300aa 0x175a340c47d0ba5 0x66436e47a7881e) (w 0x1eb602a85c10f57 0xede2688397076d 0xef42e6878b0f49 0xbb415482ba89a3))))) (q (q (q (q (w 0x175c24184d309fa 0x14c427d84d50096 0x17341d885a30a72 0x11f426885c5070a) (w 0x119406780cd08f6 0x6d429e80550b82 0x11f2025c7ad0ba6 0x175c3a885cd0f16)) (q (w 0x14f402585d1076e 0x12e3d685d3036a 0x17141c287510b99 0x174c0da853d0e82) (w 0x1eb434040cd8f5a 0xefc0ca85be8553 0x1542e083850b9a 0x17342d887a6870b))) (q (q (w 0xaa41c285c5077a 0x12c2c180cd0ba2 0x1eb42e981b50a7a 0x1540ca85c08097) (w 0x12c1cb82a8819b 0x6d60bb81928097 0xaa6025874d0ba9 0x17c21c2c27d06ad)) (q (w 0xcec157848d067e 0x1d1c136827d054a 0x1db40338357014a 0xc042e780c30b66) (w 0x89600c8224814b 0x462052c4e70149 0x1722043c0f3010e 0x6642c180a505a2)))) (q (q (q (w 0x12c2ea82a90ba6 0x12e16180550b82 0x175c236840f0ba5 0x1722025c04b08e2) (w 0x1754100878d05ba 0x14f4299818506ce 0x175c204846f0706 0x17142e68467081e)) (q (w 0xf2c1ea83bf0b96 0x3342df874b08fa 0x170406780c90196 0xab438e85d100aa) (w 0x12e36e804b0b8e 0x170402587ab0ba5 0x1b2c38c404b80aa 0x296267875a80ab))) (q (q (w 0x14fa064c39b08d5 0xe6433f40cb85f6 0x33e23286de819b 0x9820c2c0590c21) (w 0x55c0a5426184c6 0x9b627385b28297 0x9f619a82570671 0x1c4a066c46f0199)) (q (w 0x11c43d442a98562 0xce623284f8866b 0xd9e2f580230d89 0x1c5a1d8c0d70da5) (w 0x146410243b7800e 0x9d425942058a42 0x13461b8820e88d7 0x1b920a4c14904fd))))))) (q (q (q (q (q (q (w 0x2f41ab427f8caa 0x134e277829d0606 0x13e603680630aa5 0x1cba27dc0830575) (w 0xafa27ec0590a8e 0x93c12d81f9061e 0x111e22380348a33 0x1a2228cc1fd0a31)) (q (w 0x18428c452187d6 0x6c0e081bf00d6 0xe141a9401b80b2 0xe161ec8442837f) (w 0xf662438319096d 0x13d201cc04b0071 0x12c28644438096 0x12de0258508890f))) (q (q (w 0x143a08ec04b0239 0x3c408c404b8096 0x3cc1da838e89eb 0x4b421a450986ba) (w 0x1414074412d826e 0x142af40e9890e 0x11aa243c64b000e 0xd84051427384e6)) (q (w 0x142c29582f486c3 0x113c22b81a888d7 0x62c30987488a0b 0x222286c0590eae) (w 0x120c33e450f8082 0xab40b8845a8a33 0xb640cc86eb0bfa 0x1b3a1f3c3e507ce)))) (q (q (q (w 0xab411345398812 0xfbc02542278b0a 0x5c407e819287df 0xc4c38640fd801a) (w 0x13b432f848707d6 0x97412c825309d6 0x96412983e68a7f 0xef431443e784ba)) (q (w 0x13b4243838b05ba 0x97412c825307c6 0x1d428e438b87ca 0x1bac10f8395002e) (w 0x198c17082d90c52 0x96412983e30716 0x1262129c3e504ba 0x2fc044438b8906))) (q (q (w 0x40514027804e 0xe56037863a817f 0x1e321f1c17109f9 0x5c40c943e5855a) (w 0x14761cc853889fb 0x436086810b06f9 0x18a229cc4830935 0x4041c14547859e)) (q (w 0x179c29980330bbe 0xcd41ea856d0ade 0x11f41cb853f0a8e 0xfac237835b08c6) (w 0x199c275865f0812 0xc44113433589aa 0x964314828d0bba 0x120c32d847d072e))))) (q (q (q (q (w 0x14d4396453f87d6 0x156c2b085630d9a 0x1dfc2d6458386b6 0x160c24c82ed05e2) (w 0x18ec29f83d50bce 0x11f42318397066a 0x10241f5846f0906 0x135433384eb0cbe)) (q (w 0x151c1ca45a38cb6 0xef41df80bf0c96 0x94c2cc439588fa 0x197a129c47b072a) (w 0xcd431d43958e3a 0xf2c1ea86550a7e 0x1354333847d0cb6 0x138433284ed0c96))) (q (q (w 0x9640348336866b 0x18a4167863b04ba 0x192c2d186550792 0x199412984d509da) (w 0x89c23e847b09c2 0xf2431482cf0c76 0x11f412c85a30caa 0x138433284ed0c96)) (q (w 0x18a2034c25308f6 0x78438a83c905ba 0x16640ca85fd01fa 0x192c19a85e700d2) (w 0x94c1ca847b09da 0x1a623e81250246 0x166207ec4830e31 0x1a6034866307ce)))) (q (q (q (w 0x1a2091c1d703e1 0x139c30c4069812a 0x4042a540958382 0xee414e823e8203) (w 0x70427381f2824b 0x89e07d839083c3 0x94e1f983c506f9 0x194c2fb86970ca1)) (q (w 0x9760ec862084b3 0xcd626784e70ca5 0x15421cac1d90989 0xdd21dec06100d6) (w 0xebc1ba43e7889e 0xffe1ff80de875f 0x74a1d7c35d075d 0x1a409341d380d2))) (q (q (w 0x1316034852c824f 0x1bea279c06909e5 0x1a438f452d80d2 0x151e034872a8a7f) (w 0x1ce201bc069006d 0x1a4082454b80d2 0x6ee03481ba820b 0x41a2ccc0690c29)) (q (w 0x1a4098410780d2 0x58e03481628263 0x1a002c0690009 0x1a42e1400780d2) (w 0x59603481648b47 0x1d3a04cc0690131 0x1a418a45ad80d2 0x16c603486f0862b)))))) (q (q (q (q (q (w 0x1a9a136c06904d9 0x1a43cd45b380d2 0xede03483b68b7f 0x1602034c06901dd) (w 0x2be0578591016a 0x3be05c80c30b55 0x48a01bc4ef006d 0xf4c3c345c182d2)) (q (w 0x57c0e945c38056 0xdda2e2c1ef03e6 0xdde1e380d907ee 0x7c22e3c1b90b65) (w 0xc122e4c1d30b66 0x16cc0988173091e 0x7843558157042e 0x7442d941e18382))) (q (q (w 0xe1a10bc1f303de 0x85c0dc81050b66 0x64c05385e4860b 0x5de09381770352) (w 0x5aa0d4c02b0c19 0x131a0b5c0c10546 0xf4c1344387880e 0xda61f58368898f)) (q (w 0x17140db81c30b91 0x58409341b789b6 0x36c37b415982b2 0x48e2e3812282c3) (w 0x7b40ab815f02ed 0xf04115417783b2 0xd1c12082490032 0xf4c21c41c3865a)))) (q (q (q (w 0x7440934347853a 0x78627381e08b8b 0x5a41e98793068d 0x2d409182168b93) (w 0x16cc08d412389ce 0x46e06d8173079a 0x44a2e2c1d50b89 0x38a00fc0ed003e)) (q (w 0x3b60898119078e 0x172e3ca84c10a11 0x10a22d8c4ef0b61 0xfcc1f3440d881a) (w 0x16521f3c745078e 0x10a607280f30192 0x108a2e6c0e30229 0x55c29f45cf8526))) (q (q (w 0x1b1210bc2170a8e 0xe3a2e8c07700e2 0x13a429645d38982 0x116c07584928bab) (w 0x17560b885d48927 0x1bfa23cc3bf08f1 0xa8c1ab45d781b2 0x78606181e08547)) (q (w 0x9c41ab80b106a1 0x17c4255824d04a2 0x1e603c840c8163 0x85a1f6c3ed07dd) (w 0xcb42d24217817a 0x9ec11543ef864e 0x332206c2450492 0x17c2a942138426))))) (q (q (q (q (w 0x3442ef405f80ca 0x179600c81fa80cb 0x170a2f3c1790d89 0x6a614e81a9098a) (w 0x153a262c29b06ad 0x6da2e1c06100d6 0xa5421141b7817a 0xfe42e281ec8bfb)) (q (w 0x122c0bb460d82d2 0x51c0984177860a 0x29605281d28263 0x185a308c7330801) (w 0xa1e24584c3050e 0x10e230ac1950145 0xffc1bc44118822 0x55c0f6437986ea))) (q (q (w 0x185e0cb80a287ff 0x1c0230cc5b30231 0x1a408a44198832 0x5cc06d85d70b66) (w 0x174c1c8406986ba 0x174e2e2819282e7 0x4140e281d30831 0x10661d885c483a7)) (q (w 0x153a2ebc011005d 0x1732310c007000a 0x6840c945cd81d6 0x1bba0acc1590346) (w 0xa4c20841a38412 0x18a61fc81268823 0x113c24780f90966 0x1c9c2ef40f9895e)))) (q (q (q (w 0xff418684aa8c77 0x12ac13885f0861b 0xf6623883d884e3 0x5aa1c5c45d0715) (w 0x11bc28e4025804a 0x1466237851882d7 0x16c21b4c46306d1 0x118c385451d817a)) (q (w 0xf7e1ef83ec8b63 0x1a21f6c4e50c19 0x133c0bb4069876a 0xed61cc863a82ef) (w 0xe2267c3a50b05 0x123c3144039815a 0x2c2056c4af0966 0x892259c48d05f2))) (q (q (w 0x8962848795050a 0x49a2c1c22303f5 0x7fa0ddc1bb0c3a 0x12ba306c005000e) (w 0x53c2e5444f889e 0x11de26f8476829f 0x137e02882b10d81 0x1a42143c1d9050d)) (q (w 0x104c21c461d83a6 0xee407c810503ca 0x139c180829d0d5a 0x18a63a683608827) (w 0x176e24585db0d05 0x132e27184cb0ca5 0x18ee1ae83b30dcd 0x4c60f7813103e5))))))))) (q (q (q (q (q (q (q (q (w 0x7ce08a813701c5 0x49a26cc2fb09b1 0x187c2d24147828e 0x1a72325c451091a) (w 0x160e22b81790b06 0x10ea32ac4e108f1 0x193a1f6c16907da 0x197e32a865b85a6)) (q (w 0x8940e285cd0209 0xc0420980f902d2 0xa7c260422589ce 0x113c229838f0d3a) (w 0x179a14fc0f3095e 0x77c30c81930022 0x3cc112829f0372 0x139c18283010c3a))) (q (q (w 0xf0413c42258caa 0xb0c32a865f044a 0x7ec34e42258c52 0x53c284438f83fe) (w 0x5de0e98176829f 0x64a0e9c2d90449 0xa7c182858303be 0xf0420984e70602)) (q (w 0xb54168858d0b22 0x74c161817701e6 0x1df42ce41778c52 0x5de31481d302ee) (w 0x1144158871b00b9 0x139c180833f0582 0xb6413c41d38416 0x83610683b6844b)))) (q (q (q (w 0x180214fc0bd0261 0x139c14f43b785b2 0x1dbc304429f838e 0x1822209c4cd0602) (w 0x13c2af444f89ce 0x21427383048983 0x64c0a7844e810b 0x3cc042803d08b2)) (q (w 0x157a042c177017e 0x2140a7c06100d6 0x139c098408582ee 0xa6c002838e8263) (w 0x6a41ab81bf0196 0x1841dd84e30602 0x3e40ac8086889f 0xc041dd80f3089e))) (q (q (w 0x7e43c640f989c6 0xa6c002800703fa 0x1ab41ab81bf0196 0x56606184e30602) (w 0x16b2227c08502ee 0x185c1dd8169010e 0x2140bb844f0c9e 0x17dc07c80be810f)) (q (w 0x1d340bb8085010e 0xf143c0873e810b 0xae2043c3f30416 0xd8207cc2fb055e) (w 0x11640c9436182f6 0x133606b8188889f 0x140fe805d057d 0xafe1fe820d000e))))) (q (q (q (q (w 0x832271c30b0e35 0xf9e3a283e7091a 0x2b2284c2d50c49 0x6642c840ad820a) (w 0xbec18384868b07 0x4122d6c3e7060f 0x1be220ac169082a 0x175c07641db83b6)) (q (w 0x9b42e680eb07a6 0x2b6056811f02d2 0x3b616c82d50b19 0x125c183861704b1) (w 0xaea136c653050e 0x3e41b9801f0982 0x55c15781990b22 0x1a441fe8105090e))) (q (q (w 0x125c18382590d06 0x194a00fc26d0ca6 0x30c33a4259850e 0x1c0fe878c84db) (w 0x1db419385a3041a 0xa1e3c783fd0602 0x141fec1f90571 0x12cc228804f0ef6)) (q (w 0x30c058860906ae 0x30c0df404f8602 0x76e20d81da8163 0xc04136828704e1) (w 0x4403f426d8916 0x173438483d70386 0x176c182825d0246 0x122c2f882750d2e)))) (q (q (q (w 0x6e42d981050f1e 0xc0430e835f0d2a 0xc9c12e41b98586 0x1a5c13681b9057e) (w 0x6e6180878f0eba 0x1aec06d84530311 0x76c08241c38382 0xd420edc3010d2a)) (q (w 0x10402e425d8522 0xc04058804e84eb 0x133420083a6809f 0xc042f884530382) (w 0xd5e14b8350850f 0x10da1ebc4510f19 0x99c07c44018846 0xdb41eb4267891a))) (q (q (w 0xdb618083a7095e 0x83415f87790f19 0x140fe43d78602 0x137c228830d0837) (w 0xc3610683d70f1a 0x1921b6c36d08ed 0x30c0d443d78a66 0x10de16885088353)) (q (w 0x185c2c886a10bed 0x10461dc841088ef 0x11de16882d908ed 0x15f2245c207090d) (w 0xd36335834d085a 0x12ba07dc0fb0325 0x854347442d897a 0x10241ec440b8816)))))) (q (q (q (q (q (w 0xac1e6824887b3 0x11540d144b38416 0xf3410582428347 0x106427286b68487) (w 0xf3437344bd8382 0x137e06d86d28983 0xe862ca83a10b35 0x8ac00281a30c3d)) (q (w 0x12cc07c824504f6 0xaea0d1c20b0056 0x6d213dc2b100a6 0x11da0dac61903a2) (w 0x4c11f44b3817e 0x77c39b40138492 0x53a284c459020a 0x15f6168859105a2))) (q (q (w 0x139425e83010159 0x15f42598159015b 0x2c4136804e82b3 0x15f4161830109ce) (w 0xa7c13a404f82b2 0x139c304830102f6 0x704103842c84db 0x3b41368587050e)) (q (w 0xc040ac804f09ce 0x13e16c84b30afa 0xc04359841507cd 0x4fa0acc3f3078e) (w 0x56432985ad082a 0x4fe26583f3078e 0xb4419a8259003d 0x11d40ed81b8803f)))) (q (q (q (w 0x4c42e381f082b3 0xc040ac85a10186 0xb4419a813f003e 0x2960528652803f) (w 0x3e40a583730955 0xcec082848d04ce 0x30c058876d0262 0xc040ac85a10246)) (q (w 0xb0c19a801f014a 0x68a00fc2d1027e 0x164421b80a5879a 0x13c25982d10586) (w 0x139c06183048163 0x74c07641238966 0x2c40bd81238246 0x7842f94131809e))) (q (q (w 0x294058813105aa 0x29616184b3009e 0x130209fc4e70385 0x3b40a5c33f08aa) (w 0xc04052858701b6 0x13c25981310162 0x1bcc09340a585b2 0x114c24784cd0b66)) (q (w 0x4c607984fc8163 0x21404084b5003d 0x13c052806902ee 0x13a00fc47705a2) (w 0x4fa034c01f0246 0x7c25980690602 0xb3c316401f809e 0x1a6270804f8c9e))))) (q (q (q (q (w 0x7c034847f009d 0xf743a983da810b 0x1a423d4085810a 0x2fc0424069803e) (w 0x13e00f804e810b 0x29616782d30b19 0x116407b875f041d 0x1cba091c0590316)) (q (w 0x1a4c16084590eaa 0x16409181c90952 0x1a4027413f88fa 0xefc30a404f817e) (w 0x42c0f6406988fa 0x56603a81f88217 0x2420d1c4ef0b81 0x29c02381a50136))) (q (q (w 0x95c06582a48123 0xcfc138409b84a2 0xbe4246809b053a 0xd4c0598351055e) (w 0x694021409b85f2 0x1234157803d05d6 0xd4c24684af05f2 0x139c192809b05f2)) (q (w 0x139c04884ae8087 0x12ba048c2f9091a 0x66431f409b8a12 0xd2417540a78b1e) (w 0x123427380bf0136 0x38a048c09105f2 0x26e08c811306de 0x41407584ab0bae)))) (q (q (q (w 0x1aec04881c503ca 0x314273848d05f2 0x1fa048c0bf0186 0x64c0bc809b0046) (w 0x77c0f2810501d6 0x1aec25784ab038a 0x123417c80bf0122 0x30c05a804309ce)) (q (w 0x24619383948087 0x2fa04dc47b0449 0x10e02184e7060a 0x1842059c3050b31) (w 0x12bc25586ad038a 0x5dc2738301010a 0x32e27383050166 0x70406e85c503dd))) (q (q (w 0x6fc15f40dd8da6 0x37418084e30956 0x32e27380430196 0x139c229832f0209) (w 0x69613c859c81bb 0xc0419f80dd06da 0x32c2738451003e 0x1d0c0df864a81bb)) (q (w 0x5dc00f8301010a 0xc1406580dd0166 0xdcc216408589ce 0x139c36981c1074e) (w 0x74c04d40b38602 0x1d0c2ce84e70166 0x9d4304409b803e 0x2f427380bf015a))))))) (q (q (q (q (q (q (w 0x2c2042c0850136 0x2143ba80950382 0x21627383010136 0xf6156805d0079) (w 0xca43b180750eed 0x17d204ac2ad061a 0x2542c784df0332 0x10c27384df0a0e)) (q (w 0x2563a180bf010a 0x29a04dc1990b1d 0x2142fa8743010a 0x10641ff81ba810b) (w 0x139c04281c10762 0xa1a042c301017e 0x139c0e084bd04e6 0x85c03a803c814f))) (q (q (w 0x25404283e5014e 0x46201ec0bf09ce 0x11a4321402f805e 0x19c037833a810b) (w 0x10c2738353037e 0xc0401e80c3062a 0xc60188088807b 0x128a021c1f907c9)) (q (w 0xdf204ac49f087a 0x562053c20b079a 0x4041b240ad80fa 0x15b42b785330066) (w 0xd6c07e84090e1a 0x1d7a058c3eb08c6 0x7f416640b388b2 0x14fc0f740cb83f6)))) (q (q (q (w 0x10403f40dd817a 0x56605a81a28203 0x2520d1c3c30f05 0xbfc39841b985da) (w 0x15c416280fc8377 0x84c29e85410a3e 0x2c20dfc35b0906 0x103c24a41c3873e)) (q (w 0xe0c0fb8380838b 0x2fc276869883a7 0x77e181805c83b7 0xd4a0f0c19b0ab9) (w 0x15720f2c32505ee 0x1bc3cc41f78332 0x5160a28798841f 0xe3a12cc3370195))) (q (q (w 0x8bc1b14267877e 0x7f40fc86e8845f 0xe340a6842084db 0x14b40c5414d8722) (w 0x664362427182e2 0x1d8c1a182b884e7 0x9e60fe81fb03f2 0x17540c9810b0ded)) (q (w 0x2fc13c810b82e2 0x1ec12c42798396 0x95413c84b504b3 0x1bc0fb427984b6) (w 0x96213cc2790b12 0x12d412d82550e22 0x95413c85a504b3 0x2fa13cc25b049e))))) (q (q (q (q (w 0xfa413f837b01b6 0x15b433d84990b62 0x9b406583110ce6 0x9540fc825b03fe) (w 0x120c2348279049e 0x964362855108ba 0x121c16f814484db 0x964362826d028b)) (q (w 0x96c0fc8255049e 0x96436281450086 0x96c0fc8255049e 0x16240cc820e8087) (w 0x96c12c86c50086 0x124a021c24f04aa 0x5c42ea801d099a 0x66c0cc85290b12))) (q (q (w 0x7f40ff840f0d8a 0x10c2a9806f0aba 0x5161e484f28087 0xc3c02b81950ab9) (w 0x4127825b092e 0x7e40fe82b9057a 0x83c3a68550841f 0x83c0cb86c4841f)) (q (w 0x9660fe83fc841f 0x8fc1228029054d 0xc3c02b81f68053 0xa41ea86c5003e) (w 0x1bac0fd81f9084a 0x95412d86210086 0x9641078529049e 0x109c0ec838683ef)))) (q (q (q (w 0x1a242b185530a92 0xf3429783eb012a 0xa2c1a0834b072e 0x6c40158241048a) (w 0x1544004805d08ca 0xaf40fb878d0606 0x18840fe81fb03f2 0xbb4107852902f6)) (q (w 0x96c127825504b2 0xaf401581de8013 0x15641e082450052 0x7e421282590012) (w 0x96c31081fd03f6 0x14a40bd824f04aa 0xd2c15c4009841e 0x109434c823f0052))) (q (q (w 0xf540fe81fb03f2 0x93c12a825b0c42 0x77e16c855c8053 0x7e401486c501ee) (w 0x96c02186eb03fa 0x242c4824f04aa 0x7e407b81e08053 0x242c4852903fa)) (q (w 0x69c0e241e18052 0xa421281f9028a 0x242c4817108b6 0x93c12a825b0c42) (w 0x7842d281ff03fa 0x125c127825504b6 0x5c4252847a8053 0x154400f85a50572)))))) (q (q (q (q (q (w 0x7f40fc81ff0052 0x95412d80430dd6 0x260048589049e 0x1572014c3cb09e5) (w 0x7e40fe80f705ae 0x95402186eb0012 0x126a0a2c25b049e 0x19ec28f85df02fe)) (q (w 0x120c109853d0a66 0xd6c23983eb08ca 0x5fc207855282ff 0x95402186eb0ab2) (w 0x5142c4800904b6 0x93c24b80290a5e 0x51621281ff03f2 0xefc23c84d50299))) (q (q (w 0x7fc12a81fb028a 0xb3c2434145884a 0x10c3758743029b 0x2412d824f04aa) (w 0x121a0a2c1450aa2 0x6fc375417f8f1a 0x96c12782550086 0x2421f84450896)) (q (w 0x154c346814c834f 0x95402186eb034e 0x15440a2800904b6 0x7e412780290a5e) (w 0x1562014c42503fe 0x1baa014c02904ce 0x9540a2c043059e 0x5fc004825b049e)))) (q (q (q (w 0x9540fc825b0052 0xa605f81fd049e 0x9540148145090d 0xa6004825b049e) (w 0x95402182d50dd5 0xa4362825b049e 0xca41c440098012 0x10e19283888053)) (q (w 0x110c1ef81b30935 0x5c400b801c828b 0x1840358556803b 0x1d04013834c829b) (w 0x1d7c26882bc804f 0x62a0c7c18f02ff 0x48a0d3c453094e 0x6fe06d86b10382))) (q (q (w 0x17c00a827d0511 0xbec002841d09f2 0x2cc2a6823d046e 0x15a409f84b10c26) (w 0xdc408f81c9026e 0x137423e87670eaa 0x1d0c0df847b034e 0xda433b8026802b)) (q (w 0x19ac329865907d6 0xf3c1a7820106e2 0x1a4c07b818f072e 0x143429b845908fa) (w 0x17bc00a867101a2 0x1d642a9401588f6 0x1d5423e40278562 0x11ec01380f700bf))))) (q (q (q (q (w 0x11ea00ac0150266 0x444091808903d2 0x5406d847d07aa 0x190a00ac6050d6a) (w 0x1c14156802785ae 0x2ce23e83d50c62 0x12e17782f30095 0x12a013c07d004d)) (q (w 0x18c2025c1ad0366 0x154c23e83d5004e 0x181406d80b300a6 0x9e33780150b42) (w 0x17ba059c0010ca5 0xb4c32141118002 0x168415e82ad0247 0x61c088805f0ca6))) (q (q (w 0x48a02fc66f0266 0x1684291855300fa 0x181400a802700be 0x9c2f780b30cde) (w 0x9e1058784802b 0x2ec01f82810075 0xfe0ad853e8077 0x1cfa02fc6150b41)) (q (w 0x1b6c02f4027804e 0x2ce00c824480bf 0x194c35882dd0c61 0x1b6c2d0847b09da) (w 0x56337801500be 0xeec07a80110231 0x44617f84c480bf 0x64c29180f10aa5)))) (q (q (q (w 0x35c2e281710baa 0x66c0cc85ef0c0a 0xac43924015802a 0x5436d85a08247) (w 0x4fe17e82ba802b 0x2fa022c04503f5 0x1a2c23d415b8efa 0x135c35f4187867a)) (q (w 0x69e156869e831f 0x6fe1268257061d 0xa8a0e0c70f0985 0x18c2c440c18182) (w 0x1d34301406380da 0x1f403a858880db 0x14d4117868e838b 0xd6c2ad85610d9a))) (q (q (w 0x78620786048393 0x7a638882cf0bed 0x17d403182dd0b0d 0x18e38885f703d2) (w 0x16d4189807b0be9 0x18c30041e9862e 0x2c623780b080c7 0x17620fbc3990da1)) (q (w 0x17ec1cb85ff0162 0x153423e87410d62 0x17cc39085f900da 0x17dc0f4860100c6) (w 0x180403185f303b6 0x41a031c60103c2 0xeba01fc547007e 0xf3405f406d87ea)))))))) (q (q (q (q (q (q (q (w 0x1f403a80088163 0x8c10e8242820f 0x78610586c683b7 0x1cf2031c47500c5) (w 0x4420f4c7630b0a 0xc02e420f89de 0x8be22e85388007 0x51a11bc1e90a21)) (q (w 0x2120a3c1a1025e 0x88c11340858206 0x89e15a86e08343 0x7ea11ec0090aa9) (w 0xb84311425980ea 0x99e112863f01da 0x9b62e2852d0a25 0x8f2106c20d06e9))) (q (q (w 0xbf400142798032 0x9f615782bd0572 0x169213fc0530ab9 0x212140c2f705fe) (w 0xc04183408588ea 0xa26037814c850f 0x9fa133c08104cd 0x6f4266427f80b2)) (q (w 0xa8e17f8356853f 0x2420d4c4ef0351 0xacc02140918922 0x9b60ea826c8087) (w 0x1732152c4730815 0x3fc30b42a7823e 0xad627283ec8567 0x1e820e4c39d0391)))) (q (q (q (w 0x4c40e885c50b66 0x824036413181e6 0x26604c818e80db 0xf7c0a282f50715) (w 0x14ac125848308ba 0x120c2d841458a16 0x92e0288770831f 0xafe15782f7067d)) (q (w 0x4bc0e0879f02d9 0x4be0ec81f103de 0x5b62cf819b0bd9 0xd7431d820b0e0d) (w 0x6d607981b48383 0x17d20f7c3d3017d 0x2d435641c5838a 0x18c1db42eb89de))) (q (q (w 0x2ac2c34063838a 0x136c048406380c6 0xdd413b84f28123 0x6dc01f812e8157) (w 0xecc0e0403f89b6 0x6de36a80be825f 0x2620e0c52d00c5 0x172204cc29d0772)) (q (w 0x99437a41c5853a 0xc9c19686ea84ef 0xbdc14a86ea85eb 0xa56088835306aa) (w 0xbe629685230aa1 0xbee0b8829f0ba5 0xbec07580f105f1 0xef40b642f9803e))))) (q (q (q (q (w 0x61c169865082db 0xef42cf816d0cda 0x5b40a0864082db 0x10c01480048283) (w 0x10e38e862a8053 0x5b603580610479 0x8f2021c0430e82 0x18f2026c58b009a)) (q (w 0x14c11e807d05a6 0xf542c5859b05f7 0x11f4315864d0792 0x5c4021871d0e22) (w 0x18542cd430180c6 0x18ac35883010086 0x10ec2fe84328603 0xc0638e83008607))) (q (q (w 0xc1e21d85cf0865 0x1d82186c6b10c29 0xbfc3544315817a 0xca610e823e864b) (w 0x166a197c1790479 0x664031433582da 0x1f403a823c866f 0xd0e1e081b48683)) (q (w 0x5b433482d90b35 0xd241a0863c8693 0x19ec11743498602 0x6c42bf434b8b42) (w 0x49610d8124869b 0x4c4202820b0389 0xf4c01e8171053e 0x4c62778169098e)))) (q (q (q (w 0x8fc3c9821b0f31 0x14f21a7c20b057e 0x4ec21486d70696 0xd3c20281f30b26) (w 0x6642cf857f0362 0xa7401e813100c6 0x101c1e982170352 0x5a426383e9068e)) (q (w 0x4c61a484ef017e 0x1d405681fb047d 0x4c414e81ef00fa 0xfec20041318692) (w 0x7442e281d502ca 0x7403f41a9849a 0x30c02082750676 0xbfc0dd832505d6))) (q (q (w 0x93427784d30546 0xd2409881a704a2 0xa7c2e2810a80ff 0x13bc05f833702e2) (w 0x4c6061810b8b1a 0x42e03f810b0691 0x8a406080390aed 0x12ec2b982ed05e6)) (q (w 0x16dc31883210ce6 0x17140eb81d90252 0x117431386070396 0x169c236803d0c5e) (w 0x13bc2a581ab0a3a 0x188c098810b036e 0x30603f834909de 0x1cd408881e50c41)))))) (q (q (q (q (q (w 0xa403a854e8217 0x175419b4029855a 0x4460b481a903da 0x17c1dd80f3005d) (w 0xcac05f81690222 0xa414d82ff06a2 0x42c06180c50b1a 0x1fc1a484ef0182)) (q (w 0xbe25f80628053 0x18942e182df0b19 0x9ec0fe405f8052 0xbe40a0407f8576) (w 0x1d42ae40c18c82 0x4462c7810b80fa 0xb440a6413185a2 0x50616f813100de))) (q (q (w 0x148c2ea819b0bc1 0x5c42e980170abe 0xb6431940178b22 0x6f4291855f00fa) (w 0x53c0318591002e 0x185c00bc0290282 0xe443ce80c68283 0x6d4079802b0476)) (q (w 0xc1415a83070542 0x5941fc814107a6 0x139402f80290b8a 0x7540eb81d10692) (w 0x502063c1d5020a 0xd2427280c70d6e 0x1b6413a8086818f 0x5041e980eb054e)))) (q (q (q (w 0x31c0e3810502ba 0xd2400b817b00be 0x17e30a8062802f 0x1942063c4950e11) (w 0x2f401f4105830e 0x5c4035804c807f 0x1cea0a0c59b009b 0xbec138414d83aa)) (q (w 0x5040b8864d029a 0x2343be815b00be 0x170c2c6405f866a 0x1d5c03080088283) (w 0x50205bc057016e 0x163a0a0c069059e 0x1d34320415d8512 0x1a40a0815c834f))) (q (q (w 0x292034c54d0682 0x163a0a0c04d0a9a 0x188c1f181a985ba 0x1a4031854d0282) (w 0x1a63be808d0682 0x118c299867b088d 0x1534312414187d6 0x18cc026859105ae)) (q (w 0x1d5c018404d8682 0x16ac07780b700ae 0xc8411882ca8063 0xd9422480670b76) (w 0x149c2b0853506d2 0xc40d881410d7a 0xfac26a865308e2 0x11ec319804f020a))))) (q (q (q (q (w 0x178406983ab00de 0x1914026806308ce 0x1df402f854d0c4a 0xc6034815b011a) (w 0x18c01886150b21 0x234034877d009a 0x1012018c75102b6 0x1e5c031404d8276)) (q (w 0x17e20b86f8809f 0x18a033c2af027d 0x16403140698316 0x2362df81fc80b3) (w 0x1d8a05bc0050479 0x1c05b40d38622 0xd4025818e816f 0x16c031404b8906))) (q (q (w 0x3be17885a880b7 0x1c8a082c297016d 0x1a1c35e413b82ce 0x16320a0c0fd027f) (w 0xe64351415b8d62 0x62e22882bc82cf 0x18a0bac17500c5 0x62403140d781ae)) (q (w 0x6360c680628313 0x1720dac1bd00c5 0x14c031405d82f6 0x5c60b8806280a7) (w 0x37a06dc0db00c5 0x5ec07140df82f6 0x6de37b806281c7 0x18a0dec6ed00c5)))) (q (q (q (w 0x15a403140f781ee 0x6160c28062838f 0x18a0f2c6c300c5 0x3403141ef8552) (w 0x7ce3948062801b 0x1e12118c61300c5 0x13ec031427182f6 0x6e00d806284f7)) (q (w 0x18a041c08300c5 0x584031411b8236 0xde01b806282c3 0x5da14bc17b06f1) (w 0xa7c031417782f6 0x68e0bd81a28537 0x18a13ac17b04e9 0x148c03141238246))) (q (q (w 0x7600e8062853f 0x9f2136c26d00c5 0x9fc031427d82f6 0xe0bd800284ff) (w 0x18a097c17b025d 0x30403142a18a4a 0x18e03f80628183 0x74a013c17b004d)) (q (w 0x155a03fc35b0812 0xe20bdc07700e2 0x15e4117849d04d6 0x15b401282290cf6) (w 0x19cc09481390ae6 0x1b542dc81cb0b8a 0x1174305863902b2 0x6ac188851d0b52))))))) (q (q (q (q (q (q (w 0x190c24180850a96 0x83c277829505ea 0x2fc01e86410186 0x18f401482e10b1e) (w 0xbf418480b6804b 0xf0407981728073 0x1024164868e810b 0x104c33640b78282)) (q (w 0x2c42794129830e 0x125c105873f08aa 0xaea058c3250252 0xc9414085a5055e) (w 0x6ac0d881e48273 0x7dc04585630942 0xe5402f84810cba 0x16bc1f5820103b2))) (q (q (w 0x118c09c825d05da 0xc941f783150cae 0x62c1ca405f89b6 0xfbc26d866900be) (w 0x1a340588129064a 0x2c6148810480bf 0x416173826f0b49 0x7ea094c2ad0665)) (q (w 0xac4046823f0006 0xafc19f820b0ede 0x8b40048028811b 0x1c44362400980fa) (w 0x2603a807d0012 0xdd2084c10901f9 0x4e610483f5078a 0x14620acc05903c9)))) (q (q (q (w 0x1c4431f413f827e 0xa3c0aa83848317 0x1cfa0e9c3a50812 0x6411541e580ae) (w 0x7de137830e8033 0x7f2104c3c90269 0x3942b5420f80d6 0x83e3c4820e8453)) (q (w 0x185c135c3cd0165 0x1e2411e802101ee 0x9aa148c20b041e 0x1e2413c426b8042) (w 0x9e4104824484f3 0x1e2411e82910042 0x840fd42098416 0x68a13cc249047e))) (q (q (w 0x1b140ff82450056 0x82c07b878903f6 0x68e10483c5041e 0xf140d180210165) (w 0x9aa010c2090416 0x3dc01086170416 0xa5a010c20b041e 0x7fc122830f0056)) (q (w 0xa7401081fb04b6 0x8241e2827904de 0x83c07b81e5067e 0x832010c20b0f12) (w 0x2ce187860d07e6 0x2cc15782750e7d 0x8fc137829d0526 0x3de1e280210416))))) (q (q (q (q (w 0xba439f80450bd1 0x1b41878045855e 0xb0c00f81bf0456 0x9d20d1c33d01ee) (w 0x26c0f2c4ad0042 0x160a04dc0210346 0x7120d1c09b0042 0x31401641c589de)) (q (w 0x82c14181c506aa 0x13bc0ee829d0042 0x7ec0038125005b 0x82c0d182bf05fe) (w 0x43c06f40c581ee 0x314004858281bf 0x3da004c0210136 0x1b4115409b84b2))) (q (q (w 0xb40df406d849a 0x26c07b802d8456 0xa0402280b2818b 0x1b41e280c50436) (w 0x11604d800901ee 0x103409680df0869 0x13640bb8703050a 0x82c02280f907e6)) (q (w 0x18fc01080f7078a 0xb2004c09b0012 0x82c004863b04a6 0x10c2004c09b01ee) (w 0x14040df83f309ba 0x1034115823b050a 0x3dc04d80090062 0xc3a004c3c50416)))) (q (q (q (w 0x1154011813903ba 0x9f439f8087004e 0x8410580090006 0xac402e4009878a) (w 0x82c00482b90582 0x1dac00240098042 0x9c40fe81390046 0xae41258455055e)) (q (w 0x9e00483c50416 0x9c40fe829303b5 0xf1410582b10836 0x141498328805b) (w 0x10bc3528272808b 0x15740ff823f06ea 0xb439f805103f6 0xc2417e80450042))) (q (q (w 0x82c1e28009004e 0x106c02282548013 0x16c371873f00ce 0x82c0048123078a) (w 0xae414e80b2804f 0x93c12a81fd047e 0x2409183c503f6 0x4a013c0270416)) (q (w 0x82c01380450532 0x48c2f24027878a 0x912016c20b0012 0x9c12d802d0022) (w 0x82c1e280090246 0x9e08681928013 0x632016c45d0931 0x11c282404580a6)))))) (q (q (q (q (q (w 0x1b141b384f480a3 0x1043b9405d81fe 0x1b400886c480db 0x26e2e885bc810f) (w 0xd0431f80bf0cb5 0x46c010859d0012 0x14c11e40b3810e 0x2aa062c009095a)) (q (w 0x2ae32e835d0766 0x2c412483cd06c1 0x24105864f057e 0x37e05980870042) (w 0x107a07bc1e50165 0x13cc22b84c909d2 0x3e60ec826f020a 0x3dc07c80190485))) (q (q (w 0x6fc1b083cd0686 0x84004820b0126 0x37c19e80b3010e 0x14fc02881268033) (w 0x9c27480d900ba 0xf840ec8457014e 0x82c1b083cd09e6 0x2cc04380210012)) (q (w 0x6600c85af0612 0x5440aa803b0af5 0x16f418b80e6804f 0x90401380730516) (w 0x18fc2568219013e 0xe94237840905a6 0x82c2f5812f0cba 0x21c010859d0cd2)))) (q (q (q (w 0x19bc33680df0166 0x9e00480390032 0xb4c31f82190489 0x21c010859d0416) (w 0xe6004803901be 0x9e01c83cd004d 0x3f431f83170df9 0x156c34280ab05a6)) (q (w 0x19bc01385af019e 0x24334820b0032 0x37c05980210b3a 0xb4c2ce40198cda) (w 0x642f180278c7e 0x37a00cc02101be 0x9d201cc63f05a6 0x8425685e30616))) (q (q (w 0x167401c80190166 0xb4c31f40398042 0x14617782e48077 0x18fa007c00f01d1) (w 0x1540664025804a 0x17616d858c80ab 0x7c039c3410b1d 0x167416d8017084a)) (q (w 0x76401e85910e9a 0x21e0b8829a802f 0x2fc04382170699 0x19ec16a8029006a) (w 0x42c2c782030ada 0x75c2c085c50396 0x7642d085930906 0x164204fc0170b3e))))) (q (q (q (q (w 0x11ec2ce809f0262 0x2ae168859c813f 0xd942ca83590109 0x2fc04381810bbe) (w 0xa436483eb006a 0x1634055859109de 0x118c241859d05aa 0xd62d0859f0b26)) (q (w 0x70c109815b0145 0xc427585950b36 0x14cc33d8033006a 0xc84101856d0ade) (w 0x164c2cf85a108e2 0x72c0ea85c50222 0x75c2c08017013e 0x2402e403383b2))) (q (q (w 0x17601880358b3a 0xc402e85cb06c1 0x2162e580be80bb 0x16440428377017d) (w 0xc0a02ec35d00ba 0x5941fb80bf078e 0x3b4039408589de 0xfa4176802c810f)) (q (w 0x36404380a70296 0x14642b6867b017e 0x1c442ce80850b36 0x9b402e85950906) (w 0x171400b859f0066 0x16840e581d503a2 0xa3c33c402d83b2 0x4ec2c68575014e)))) (w 0x11d41d084f105b6 0xc5c33985710a92 0x1024237859f0b22 0x2162ca85a10b36)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1843241),(1,702645114753835061),(2,119860593524871),(3,119860593524883),(4,16175112393),(6,12751790132),(7,32039153918680209994088487),(9,1044949476249731207),(10,17047003262),(11,139101039951896),(12,1135043460908785784),(13,15033638964),(14,17113866292),(15,16979533911),(16,15369576601),(18,1117016417008222294),(19,1117010365533585505),(20,123703179214920),(22,123707877163032),(23,1286196),(24,2040039),(25,125357144604696),(26,9150670553974416613400),(27,132506251952180),(28,136354811420792),(29,1117010363385913369),(30,2072801),(31,140203840512157),(33,136899466231880),(34,97867541930036),(37,63140905975322333611988508737368604701),(38,1135037413527748797),(39,11007139892),(40,1062190337140148175408543801370),(41,10000425012),(42,38387896287281850947977286),(44,10268876852),(45,10537312308),(46,628943363872448431695688278040),(47,9408920465210988462200),(49,120956212265012),(50,107600485893726007131431013),(51,14698127508),(52,103366039601204),(54,15369576595),(57,131951596584984),(60,7748791630851748451635522859499567),(63,487338518047770322670398552373074110038088),(65,109411407282228),(66,1557204060232087519907443983506208583039078584386754699288),(69,3481957),(70,574473397533615120672154124341),(72,17114603739),(74,1711436585126035516),(75,703177750449056501326776868884),(76,1148550411634614473),(77,16643981342),(80,6383316631413488566420),(81,1376296),(82,109961364119639),(85,1116976276981866520),(86,1761477),(87,88517128732696),(88,1080987620258488521),(89,1117018615159128116),(91,59485528986915326377045499185126367292),(96,1135024762164027444),(98,1031442525657808948),(99,9372081020809994780819),(100,13208413752811003355174),(101,122060220285062),(102,13208440776058035019846),(105,14430027871),(106,10773132750418941878276),(107,95119098552372),(109,125905424130100),(110,1153045212417081501),(113,125355869642805),(119,7895909093815544946774),(125,127006345150599),(126,14093884498193834369118),(128,963857191877648518),(129,139654620700759),(131,1761393),(132,13171547294508356788318),(133,14429650968),(136,10201251864),(142,1769972931565568044),(145,13154541620),(148,140202162643145),(154,16644251768),(159,38388006967746293205024828),(160,38388006967746293205286972),(162,34712080154090341327987238397894703216697601900590),(163,12819341489),(164,1144046262788169905),(166,15503605935),(167,15033639008),(172,12617719860),(174,14362001432),(176,125906699231284),(177,12483698833),(179,13134644792563942072388),(181,38388006967746293205024816),(182,1966233),(184,1466420),(185,76775645027646455489609894),(186,12013690932),(189,14362599510),(191,1049454175321366676),(194,120956547809332),(195,16711950460),(196,103366039732276),(197,123709420404822),(198,97867541938228),(199,14020097521898996146268),(208,1044962122311213191),(210,1117002668952191063),(211,136903559970902),(212,963853889651261513),(218,12684992564),(219,12617809972),(220,1711489362825150524),(221,1153045213423935648),(222,11007066164),(224,12685000756),(225,314474553264290111771061764137),(227,97868145918004),(228,7727890247903465320234632484626505),(233,314470925933356883127793164305),(239,684627416702722135),(240,1031445274437066899),(243,2535603293493525574025291447631910),(244,14899929237),(245,76171477301769266433228960),(247,125357748543540),(249,1049460773398061108),(251,9298167940976811319452),(252,13221642374),(253,13355860102),(258,262470492037476336092465086468),(274,136352864329753),(275,1017935026518900883),(276,11945893927),(279,14020097521899533074492),(280,887312490618208308),(283,14899970263),(286,16107323526),(302,9445746397716005118153),(303,38388006967746293204910118),(304,37783433336941040001228877),(307,136353804779545),(308,77380144848956865694474416),(310,15369494580),(314,85772108734517),(315,14020088513050675093573),(317,990907380098187316),(319,81922609283096),(320,1117016417478754424),(323,139103053660256),(324,1253462),(335,12617670708),(336,11007107124),(338,108203030288100962368938063),(345,8120606761),(347,136905372795105),(351,125909182669001),(384,16711024712),(390,136902686973977),(407,16107593862),(408,140202431144134),(412,314474553264218049226603929629),(416,1966295),(420,16107044936),(431,15436906723),(435,9150490364358582796328),(437,136349642825769),(464,8855473066865884733464),(474,287236245327382478658266857508),(491,126036604642849102045700197),(492,14093884491596093415511),(513,38388006967746293205008422),(514,1135037413527748780),(519,2089209),(520,9445818460256972906672),(529,1144045712428351662),(533,16644759672),(539,123158725075031),(550,128150638416193211930918962),(551,14161526950),(565,262472305979671133941301526556),(579,1008926177124515936),(580,14093884494345342009403),(581,8265123243003834048608),(603,1751958533056086060),(604,9298167939327006572692),(615,7727890247903576009709022910128169),(633,76171182117838041390874820),(635,41209272804524322362035595350922215484),(639,3547421),(643,16643981398),(647,87971199082632),(651,14499618272979467206722),(652,14093884498193834369086),(655,126035018231867610875183154),(656,2576175539736601690325922993635408),(665,3416421),(666,3449189),(669,3121511),(671,12685000861),(672,3481959),(675,140749300826269),(679,109960961769544),(683,117657543163990),(686,83572682702872),(687,123155101302880),(702,123153423196184),(705,1008889887535661109),(706,14899929223),(738,1564844),(745,11946786982),(750,314473646385435442613838397520),(751,107598678099293235598630948),(813,1117015860943970329),(829,3416445),(834,3383679),(836,2576175539736601708340871393149008),(845,8596867351469420511256),(855,9445818456959444811977),(856,16711753897),(860,118210990497938),(862,14020097521898996146236),(866,136349240836216),(868,8855464059666629992472),(870,3383655),(872,107598678076773038438522948),(881,112713432014996),(904,2040033),(908,14093884496544566927454),(910,2040049),(912,16711983305),(925,127006345150639),(928,16712081609),(934,2072825),(939,87971199090823),(946,2353039321721917269672125079879748),(948,139102650998985),(968,16712081637),(969,72241878047169870420320452),(977,16711983273)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2743052,get4 s2743052 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2743052 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x36404287a30b39 0x21e390858c810b 0x7ac04382cf00e5 0x15d40b180bb0b22) (w 0x166c04280a303a6 0x164418b83390afe 0x16842ca846f0b3e 0x1cc3c8803480e7)) (q (w 0xc5c19c857f0a7e 0x1654237802d0b22 0x72c019826d00ba 0x16842e281d103aa) (w 0x167c0eb858103b2 0x5840514017802e 0xce06d80a2805b 0x8f201ac7a30145))) (q (q (w 0xe432b405d8eae 0x30c01b816c8073 0x10940b6401b8036 0x10c167828880e7) (w 0x1c44326404380e6 0x1cc021871d010b 0x1ce08b80a28087 0x18da043c19f0911)) (q (w 0xeb432e409f8062 0x1ac405140a78746 0x2fe1e980a28177 0x5ea058c29d0161) (w 0xe64152407b80f6 0x33e23781c28187 0x81206cc1710ba5 0x11bc05b40db83ea)))) (q (q (q (w 0x1fe1cc807e816f 0x28a06fc3d10145 0x35c05140e782be 0x3a60ab80a281af) (w 0x28a076c1690145 0xf3405140f787aa 0x4161e080a281f3 0x28a015c02b0145)) (q (w 0x3ac05140238046 0x3d607a80a281d7 0x28a079c0f30145 0x45405140f181e2) (w 0x43e08980a2821b 0x382051c1190145 0x3b405140e181fe 0xac05f824481ff))) (q (q (w 0x153c16a85568227 0x7e411e811300de 0x37c23e411383f6 0x44a08bc6c5022b) (w 0xada089c01b032e 0x10c36240df81be 0x65408b41138226 0x44c2ae823d0332)) (q (w 0x1b1438e823c822f 0x32c1a280368233 0x7e411e82ad0572 0xb7c2af4037822e) (w 0x44c2ae8119006e 0x46408981de806f 0xda065c0370aae 0x10c2ca403780ea))))) (q (q (q (q (w 0x2fc12341138062 0x1ac06541178056 0x167a092c50f0237 0x1041604127803e) (w 0x8c243855f05ce 0x8fc12282990526 0x4b619884868083 0x121a091c1230abd)) (q (w 0x19e02d86e300ce 0x18cc31281290332 0x492097c2d905c2 0x2e60cb80b90056) (w 0x2740c2406780ce 0x924044821d0462 0x15c01580bf022e 0x4cc070402b8526))) (q (q (w 0x8401582a102b2 0x4bc2c880b900ce 0x18c04e805c8057 0x15c0ac806b00c2) (w 0x4bc2c880b90056 0x164403786328057 0xae097802b086e 0xac02bc40f0c9d)) (q (w 0xac403581188057 0x88c07a839280bb 0x19e030811a80c7 0x1be20785830c9d) (w 0x81c15c81f70481 0xab419884870ed2 0xd7c11340898252 0xa1c0ba84b9043e)))) (q (q (q (w 0x9ec35c8083018a 0x4a415680890442 0x1be312806f0107 0x102044c0670b05) (w 0xab419882cd0916 0x48a020c0bf0252 0x193402082390112 0x193c17086250046)) (q (w 0x1060338591081e 0x4a410382390259 0x1bc08380408113 0xac207864f05c2) (w 0x48a020c0670b22 0x1be04481950022 0x193c03782b30105 0xb8402b406f881e))) (q (q (w 0xac020806f0c4a 0x15a015c0670b22 0x1644015863305b2 0x734007402b80ce) (w 0xe041c1851900f2 0x102429e85450ada 0x12a007c48308de 0xc7c2d583b502a6)) (q (w 0x624319805b01a2 0xbb40d5823700d2 0x133c188818f0d7a 0x11bc324860f019e) (w 0xfac220816f0812 0x100c114813e8083 0xc44084404b82de 0x62406881e90bbe)))))) (q (q (q (q (q (w 0x18cc02581ab00d2 0x10405d862505ae 0x5bc015865307d6 0xd0431940418882) (w 0x1c84025c62505ae 0x1094020864500af 0x15e21280568083 0xc4402a82330bb9)) (q (w 0xb5c08c86330b0a 0x120c23a862503de 0xfac1cc802b0ca6 0xc44067405b8c8a) (w 0x1a623e81f301ee 0x1542b682c70a3d 0x118c241846f01fa 0x1504066406f86b6))) (q (q (w 0x1bc16282c9089a 0xd6c02d80690c66 0x120c237864508c6 0x10402b802b0ca6) (w 0x1043a686508083 0x10438e864c8083 0x1f405681228083 0x15e32782d90c66)) (q (w 0xc402b40418082 0x193a020c0410c8e 0x1060208199061a 0x150c0b38235084d) (w 0x15e1f5839d0a62 0x33407e821101a5 0x102402b86cd0d0a 0x11ec32884eb0c9a)))) (q (q (q (w 0xac32986450e9a 0xc432382d70c66 0xae31282e10c9e 0x193c01587910095) (w 0xae020862505c2 0x28c03980e701c5 0x1642018c10501e6 0xae0158041829e)) (q (w 0x164150805d02fd 0x1f408c404b88fa 0x1ac030811880af 0x16e01981bc80b3) (w 0x43202ec0530195 0x362030c193028e 0x1a60da81c101d6 0x8c05f80f101fd))) (q (q (w 0x1c00280ca80df 0x6dc06b85c4800b 0x1e076806903da 0xd541a982f70161) (w 0xcb4193800480e7 0x43a039c1bb00e6 0x372041c191028e 0x22605e81f101d2)) (q (w 0x18b204ec01b0b25 0x197405383990072 0x29e13a82ba8073 0x1712056c07d006d) (w 0x1a2205cc54701ce 0x63c204846f0392 0x2e404440c587d6 0xe642904089817a))))) (q (q (q (q (w 0x26e190809a8173 0x3362ce80ad04cd 0x18fc336803d0cb5 0xea069c59d015a) (w 0x125c00c403b815a 0x994131876481bb 0x85418f805481c7 0x28408640e78906)) (q (w 0x17140f18101008e 0x5e4011819303ae 0x3cc044803106ce 0x11e05e8105015a) (w 0x3940e5844f014d 0x24c0d88403027e 0xbb4330861b08d6 0x38c056863f01ce))) (q (q (w 0x10241f5839906b6 0x18fc2ce82d308ca 0x147a044c66f015a 0xf640a0856d02fa) (w 0xd6c044831905c6 0x18fc08180dd0cae 0x19bc2418465015a 0x754197873a8113)) (q (w 0x4141ae81a102e6 0xac4053409381e6 0x24c023803106ce 0x22432e803b0c9e) (w 0x33406982ed0b3a 0x193a044c36b0cd2 0x13da01dc0470076 0x5e40c981cb03ae)))) (q (q (q (w 0x18fc079803106ce 0x643378465015a 0x1672023c36b092e 0x6c42d7836b0076) (w 0x22424b8019008e 0xee066865d01a6 0x177c130800b01b5 0xfac1ad80b902ce)) (q (w 0x198400c80390cae 0x8b41bf8483092e 0x1a1429a80fd063e 0x2b431f855b0ac2) (w 0x6432b403988ca 0x125c01c8019831e 0x224069803b019a 0x6201cc6690cde))) (q (q (w 0xe41ec856d0cf6 0x2b431f803b019a 0x19bc06984970112 0xc08040198cd2) (w 0x17c05a80bd0007 0xb4c32784db00e6 0x167400c80cd0c7e 0x2b40134019815a)) (q (w 0x1c403b80ca804f 0x108c12b80c68073 0x1bc0f680cb03b2 0x1014026811f0242) (w 0xf43c9835f040e 0x3b421c82690012 0x9c32784ef053a 0x18fc1128019017e))))))) (q (q (q (q (q (q (w 0x43201dc59d015a 0x944202813701e6 0x104414086af0676 0x3b4134803b0132) (w 0x242778039017e 0x2b431f82250032 0x9c327803d0b3a 0x1ca004c13506d6)) (q (w 0x524051401989b6 0xf43364027848e 0x2940d486228077 0x18ca026c0ad008f) (w 0x134020862505ae 0x10c004404d815a 0x10c2d0404d809a 0x1be021859e80bf))) (q (q (w 0x1ba038c30d0011 0x24038806f8e9a 0x61c0044071809a 0x226021859a80e7) (w 0x11a038c07300e1 0x18cc05d80ad0102 0xaa039c009015a 0x1ce039808185a6)) (q (w 0x1ca049c0230195 0x10c2c64073832a 0x2405d804c8133 0xc4c207805e8143) (w 0x11f4067869a8147 0x44c116840f00be 0x57400480a30086 0x2b4039804100e2)))) (q (q (q (w 0x1cc044804d0142 0x10e00487110012 0x654026c009022a 0x1c63a0809880bf) (w 0x1c2020c0010081 0x5740218009059e 0x17c02080ad00be 0x1060cc8009809a)) (q (w 0x44201ec03d0c81 0x2416a80438082 0xf601e8632809b 0xf202fc1e10195) (w 0x943194071803e 0x9dc1f886d0804b 0x22616f802a80e7 0xbfc009805f0119))) (q (q (w 0x82c15f84f30162 0x24021801f06ba 0x134020858d020a 0x10941d086c90027) (w 0x24020804d0052 0x24c0248192803f 0x1634009803101e6 0x1340148425002e)) (q (w 0x2da009c0090082 0xc61f5822f0a76 0xcb412e85630371 0x81c36880050116) (w 0x1600484610402 0x25417680030581 0x6405a8425007e 0xfac04884db000a))))) (q (q (q (q (w 0x7c00985950052 0x2402181270586 0xe02680410b1a 0x142002c2f3012d) (w 0xaac18d8485011e 0x2c0c1800501b6 0x14d4061816706ca 0x15842b284ff0d9a)) (q (w 0x2bc00185670ab6 0xfc00c857f0152 0x165c23080310b42 0xd6c00f84250b1a) (w 0xa41f580130b2a 0x10c093804d0b22 0x1602001c0090082 0x14cc01c85a1001e))) (q (q (w 0x6bc2bf8365007e 0x165c23081b10302 0x16541ad801f084a 0x13401483eb0026) (w 0x240208043024e 0xe02085910006 0x2c4124806d0125 0x164c07c820b057e)) (q (w 0x1342c685910006 0x10c00482d10082 0xda001c009032e 0x19c001400580d6) (w 0xc010804a8007 0xcc03481b68013 0x17402d400f8336 0x182009c00300fa)))) (q (q (q (w 0xb40b8803301f2 0x1d402b40198006 0x860ba8044803f 0x82014c003009d) (w 0x3c400c40218006 0xa8402d858d04fe 0x57416a80030066 0x1408540138026)) (q (w 0x42be400582ba 0xc0078013000a 0x1400d859c800b 0x14215400f8006) (w 0x14059800f04ce 0x3e39080058006 0x7a009c0350009 0x3c023401988ea))) (q (q (w 0x1400c84750012 0x3c16b86248037 0x6400d85910c66 0x11d400480130002) (w 0xc0c44005800a 0x3e001818c8013 0x352009c00300a5 0xc0ce401b8006)) (q (w 0xb60018170803f 0x6f2019c003036d 0xc0e040358006 0xe600181c6806f) (w 0xa7a006c0030019 0xc00e403f8006 0x10600180d8803b 0xba021c0030181)))))) (q (q (q (q (q (w 0xc06b402f8006 0x1e0018006808b 0x272023c00300d1 0x8c12340038006) (w 0x12e04f863e8093 0x32a026c1cd0911 0x4c065403f807e 0x11e023803e8027)) (q (w 0x2240ae404f80fa 0x18f2028c507015a 0x14e0278051022a 0xa202bc0bb0c45) (w 0x15142d4853300ca 0xa34062842705e2 0xe6420483eb00ae 0x18d4319846300a6))) (q (q (w 0x11d402781a70096 0x142014c00500a2 0xb7418040198032 0x18cc02882890b1e) (w 0x3bc0c740538032 0xfac20484cf005e 0x18cc231846f00a6 0x640d3804b0c6a)) (q (w 0x1402884750052 0xa601c80e08033 0x19b201cc1270b39 0x20401c40438086) (w 0x2aa01cc01900ce 0x12e00c808100ce 0x6402582cf0601 0x14e006801280a3)))) (q (q (q (w 0x6401c808100dd 0x3dc024803e8073 0x16340d582110516 0x5041cc80550bba) (w 0x44c1f582cf019e 0x1424183130006 0x6401c804b0102 0x66015806700a2)) (q (w 0x1a015c001009d 0x1e00c800109de 0xe61cd845f00e5 0x94015c02b0031) (w 0x406f8019067a 0xac31e40258032 0x1c40214025804a 0x1602021c2c3067a))) (q (q (w 0x19c2bf404980ce 0x13e03385968097 0xa60028029001d 0x19a41a482d50049) (w 0xcf40424025800e 0x1e00380250032 0x6e25b85030035 0x9600384090191)) (q (w 0x1e4043800b0035 0x150c2b881670bbe 0x1b342a0812b0a66 0x79c012825f0a7a) (w 0x117423484830812 0x512005c00707d6 0x182c299867b0072 0x102402681430906))))) (q (q (q (q (w 0x16e418e832308d2 0x18e4005851900f6 0x3f400086350752 0x6419e802b007a) (w 0x145a00dc005000e 0x1fc213851b04c2 0xc7400d853d0a8a 0x3f403d85b90646)) (q (w 0x182c170848307d6 0xd6c204815d08d2 0x18d400383a90c72 0x6419e802b007a) (w 0x6ac004401b800a 0x19ec2ef86bd01a2 0x118c00d856d0a66 0xf4003863507d6))) (q (q (w 0xac0168019067a 0x114019401b800a 0x53407980370082 0x4016801b0c6e) (w 0xac0c5802b0032 0x10c00c401b8032 0x64a012c4750036 0xb64001402b81e6)) (q (w 0x5aa001c0050036 0x16540e7800b027a 0x47403b80fb0092 0x6ac0d681b3007e) (w 0x1c00183a9005a 0x5c00f8515009e 0x4017804b00ce 0x1652005c019004a)))) (q (q (q (w 0x5c00580310056 0x4012801b00ce 0xc1d4802d0032 0xe00d82d9000e) (w 0x3d4111802700c5 0x1c21284b5020a 0xec00c400b8046 0xf5c01940178006)) (q (w 0x50438c81ab0ada 0x5c1f584630906 0x140018657000e 0x1e0058046800b) (w 0x1c32e809b0009 0x692002c0030036 0xc00d800500b2 0x62000c0190002))) (q (q (w 0x20a000c0010e22 0x8400480cb0022 0x5401a8053005a 0x7402340038002) (w 0x4c01440038006 0xe001802d003a 0xdc00981d50019 0x540168033001e)) (w 0x30002 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h64 h66 h75 h81 h91 h96 h106 h108 h122 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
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
  have good : Claims4 f s2743052 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1712,Z2802,Z4047⟩,⟨Z565,(R u101 Z1988 101),Z3105,Z565⟩,⟨Z990,(R u106 Z2367 106),Z3467,Z990⟩,⟨(R u28 Z1299 28),Z2615,Z3919,(R u28 Z1299 28)⟩⟩,⟨⟨Z176,Z1800,Z2856,Z4102⟩,⟨Z718,Z2056,Z3183,Z718⟩,⟨(R u85 Z1062 85),Z2401,Z3665,(R u85 Z1062 85)⟩,⟨(R u85 Z1475 85),Z2652,Z3939,(R u85 Z1475 85)⟩⟩,⟨⟨(R u75 (R u65 Z434 65) 75),(R Z1866 u108 108),(R u57 Z2918 57),Z4131⟩,⟨Z821,(R (R (R u106 Z2169 106) u108 108) u122 122),Z3237,Z821⟩,⟨(R u21 Z1133 21),Z2463,Z3789,(R u21 Z1133 21)⟩,⟨(R u96 Z1539 96),Z2683,Z3983,(R u96 Z1539 96)⟩⟩,⟨⟨(R u91 (R u75 Z541 75) 91),(R u37 Z1906 37),(R u57 Z2950 57),Z4156⟩,⟨(R (R Z932 u66 66) u81 81),(R u44 Z2243 44),(R u96 Z3303 96),(R (R Z932 u66 66) u81 81)⟩,⟨Z1221,Z2541,Z3876,Z1221⟩,⟨(R u96 Z1636 96),(R u101 (R u85 Z2736 85) 101),Z4025,(R u96 Z1636 96)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z1750,Z2811,Z4080⟩,⟨(R (R Z617 u92 92) u108 108),Z2009,(R u57 Z3118 57),(R (R Z617 u92 92) u108 108)⟩,⟨Z1012,(R u106 Z2373 106),Z3517,Z1012⟩,⟨(R (R Z1336 u92 92) u122 122),Z2627,Z3926,(R (R Z1336 u92 92) u122 122)⟩⟩,⟨⟨Z186,Z1815,(R Z2881 u64 64),Z4109⟩,⟨Z777,Z2064,Z3200,Z777⟩,⟨Z1076,Z2413,Z3739,Z1076⟩,⟨Z1496,Z2658,Z3951,Z1496⟩⟩,⟨⟨(R u75 (R u65 Z446 65) 75),(R Z1870 u108 108),(R u57 Z2926 57),Z4135⟩,⟨(R u21 (R u1 Z836 1) 21),(R u44 Z2175 44),(R Z3263 u123 123),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1159 85),Z2471,Z3829,(R u85 Z1159 85)⟩,⟨Z1544,Z2687,Z3999,Z1544⟩⟩,⟨⟨(R u75 Z545 75),(R u37 Z1912 37),(R u57 Z3000 57),Z4162⟩,⟨(R Z957 u27 27),(R u101 Z2310 101),Z3307,(R Z957 u27 27)⟩,⟨(R u96 Z1226 96),Z2567,Z3880,(R u96 Z1226 96)⟩,⟨(R u96 Z1648 96),Z2753,Z4030,(R u96 Z1648 96)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z1765,Z2838,Z4086⟩,⟨(R Z665 u69 69),Z2042,(R u121 Z3143 121),(R Z665 u69 69)⟩,⟨Z1031,Z2382,Z3525,Z1031⟩,⟨(R u91 (R u75 Z1384 75) 91),(R Z2644 u123 123),Z3931,(R u91 (R u75 Z1384 75) 91)⟩⟩,⟨⟨(R Z190 u66 66),(R u44 Z1820 44),Z2906,Z4113⟩,⟨Z810,(R u121 (R u106 Z2100 106) 121),(R Z3209 u122 122),Z810⟩,⟨(R u85 Z1106 85),Z2420,Z3775,(R u85 Z1106 85)⟩,⟨Z1519,Z2675,Z3961,Z1519⟩⟩,⟨⟨(R u106 Z492 106),(R u101 Z1891 101),(R u121 Z2940 121),Z4139⟩,⟨Z883,(R u44 Z2229 44),Z3295,Z883⟩,⟨Z1182,(R Z2482 u108 108),Z3839,Z1182⟩,⟨(R u96 (R u91 Z1580 91) 96),Z2691,Z4009,(R u96 (R u91 Z1580 91) 96)⟩⟩,⟨⟨(R u91 (R u75 Z550 75) 91),(R u101 Z1934 101),(R u57 Z3011 57),Z4167⟩,⟨(R u91 Z970 91),Z2345,Z3311,(R u91 Z970 91)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z2583,Z3884,(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u96 (R Z1657 u92 92) 96),Z2770,Z4037,(R u96 (R Z1657 u92 92) 96)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z1796,Z2850,Z4096⟩,⟨Z698,Z2049,(R Z3179 u64 64),Z698⟩,⟨(R Z1040 u92 92),Z2394,Z3635,(R Z1040 u92 92)⟩,⟨(R u28 Z1410 28),Z2648,Z3935,(R u28 Z1410 28)⟩⟩,⟨⟨Z309,Z1848,Z2910,Z4127⟩,⟨(R u96 Z815 96),(R (R (R u106 Z2164 106) u108 108) u122 122),(R Z3233 u64 64),(R u96 Z815 96)⟩,⟨(R u85 Z1110 85),Z2433,Z3783,(R u85 Z1110 85)⟩,⟨(R u96 Z1530 96),Z2679,Z3971,(R u96 Z1530 96)⟩⟩,⟨⟨(R u106 Z501 106),(R u101 Z1896 101),(R u121 Z2944 121),Z4147⟩,⟨Z922,(R u44 Z2233 44),(R u96 Z3299 96),Z922⟩,⟨Z1215,Z2488,Z3868,Z1215⟩,⟨(R u96 (R u91 Z1586 91) 96),Z2695,Z4017,(R u96 (R u91 Z1586 91) 96)⟩⟩,⟨⟨(R u75 Z556 75),Z1958,(R (R (R Z3100 u92 92) u122 122) u123 123),(R u75 Z556 75)⟩,⟨(R u91 Z980 91),Z2358,Z3331,(R u91 Z980 91)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z2591 u122 122),Z3908,(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z2794,Z4042,(R u101 (R u65 Z1692 65) 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1731,Z2803,Z4048⟩,⟨(R u44 (R u28 Z585 28) 44),(R u101 Z1995 101),(R u57 Z3106 57),(R u44 (R u28 Z585 28) 44)⟩,⟨(R u28 Z994 28),(R u106 Z2368 106),Z3488,(R u28 Z994 28)⟩,⟨(R u28 Z1302 28),Z2616,Z3920,(R u28 Z1302 28)⟩⟩,⟨⟨Z177,Z1801,Z2858,Z4104⟩,⟨(R Z747 u11 11),Z2057,(R Z3184 u64 64),(R Z747 u11 11)⟩,⟨(R u85 Z1064 85),Z2402,Z3668,(R u85 Z1064 85)⟩,⟨(R u85 Z1478 85),Z2653,Z3941,(R u85 Z1478 85)⟩⟩,⟨⟨(R u65 Z437 65),Z1867,(R u57 Z2919 57),Z4132⟩,⟨(R u96 Z822 96),Z2170,(R Z3259 u123 123),(R u96 Z822 96)⟩,⟨(R u21 Z1140 21),Z2464,Z3826,(R u21 Z1140 21)⟩,⟨(R u96 Z1540 96),Z2684,Z3990,(R u96 Z1540 96)⟩⟩,⟨⟨(R u75 Z542 75),(R u37 Z1907 37),(R u57 Z2951 57),Z4157⟩,⟨(R (R Z934 u66 66) u81 81),(R u37 Z2281 37),Z3304,(R (R Z934 u66 66) u81 81)⟩,⟨(R u96 Z1222 96),Z2562,Z3877,(R u96 Z1222 96)⟩,⟨(R u96 Z1641 96),(R u101 (R u85 Z2742 85) 101),Z4026,(R u96 Z1641 96)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u106 Z1752 106),Z2812,Z4083⟩,⟨Z619,Z2011,(R u121 Z3132 121),Z619⟩,⟨Z1016,(R u106 Z2374 106),Z3519,Z1016⟩,⟨(R (R Z1337 u92 92) u122 122),Z2630,Z3927,(R (R Z1337 u92 92) u122 122)⟩⟩,⟨⟨Z187,Z1817,(R Z2884 u64 64),Z4110⟩,⟨Z778,(R u57 Z2076 57),(R Z3205 u122 122),Z778⟩,⟨(R u21 Z1078 21),Z2414,Z3742,(R u21 Z1078 21)⟩,⟨Z1500,Z2660,Z3952,Z1500⟩⟩,⟨⟨Z459,(R u37 (R Z1888 u5 5) 37),(R u57 Z2928 57),Z4136⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z2196 u11 11),Z3292,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1166 85),Z2475,Z3830,(R u85 Z1166 85)⟩,⟨Z1553,Z2688,Z4001,Z1553⟩⟩,⟨⟨(R u91 (R u75 Z546 75) 91),(R u37 Z1913 37),(R u57 Z3001 57),Z4164⟩,⟨(R u91 Z967 91),Z2325,(R u96 Z3308 96),(R u91 Z967 91)⟩,⟨Z1227,Z2577,Z3881,Z1227⟩,⟨(R u96 (R Z1653 u92 92) 96),Z2764,Z4031,(R u96 (R Z1653 u92 92) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1773,Z2839,Z4088⟩,⟨Z671,Z2043,(R u121 Z3144 121),Z671⟩,⟨(R Z1036 u92 92),Z2388,Z3570,(R Z1036 u92 92)⟩,⟨(R (R (R u91 Z1389 91) u92 92) u123 123),(R Z2645 u123 123),Z3932,(R (R (R u91 Z1389 91) u92 92) u123 123)⟩⟩,⟨⟨Z258,(R u44 Z1823 44),Z2907,Z4124⟩,⟨Z812,(R u121 Z2102 121),(R Z3210 u122 122),Z812⟩,⟨(R u85 Z1107 85),Z2425,Z3776,(R u85 Z1107 85)⟩,⟨Z1520,Z2676,Z3963,Z1520⟩⟩,⟨⟨(R u106 Z495 106),(R u101 Z1892 101),(R u121 Z2941 121),Z4140⟩,⟨Z898,(R u44 Z2230 44),Z3296,Z898⟩,⟨Z1189,(R Z2484 u108 108),Z3854,Z1189⟩,⟨(R u96 Z1583 96),Z2692,Z4011,(R u96 Z1583 96)⟩⟩,⟨⟨(R u75 Z551 75),(R u101 Z1936 101),(R u57 Z3013 57),(R u75 Z551 75)⟩,⟨(R u91 Z971 91),Z2349,Z3321,(R u91 Z971 91)⟩,⟨(R u121 Z1268 121),Z2586,Z3886,(R u121 Z1268 121)⟩,⟨(R u96 (R Z1658 u92 92) 96),Z2790,Z4038,(R u96 (R Z1658 u92 92) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1797,Z2852,Z4097⟩,⟨Z700,Z2051,(R Z3180 u64 64),Z700⟩,⟨(R Z1041 u92 92),Z2395,Z3644,(R Z1041 u92 92)⟩,⟨(R u28 Z1414 28),Z2649,Z3936,(R u28 Z1414 28)⟩⟩,⟨⟨Z400,Z1851,Z2911,Z4128⟩,⟨(R u96 Z817 96),(R (R (R u106 Z2166 106) u108 108) u122 122),(R Z3234 u64 64),(R u96 Z817 96)⟩,⟨(R u85 Z1111 85),Z2434,Z3784,(R u85 Z1111 85)⟩,⟨Z1533,Z2680,Z3972,Z1533⟩⟩,⟨⟨(R u106 Z504 106),(R u101 Z1898 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4149⟩,⟨Z924,(R u44 Z2240 44),(R u96 Z3300 96),Z924⟩,⟨(R u96 Z1216 96),(R u57 Z2490 57),Z3873,(R u96 Z1216 96)⟩,⟨(R u96 Z1588 96),Z2696,Z4021,(R u96 Z1588 96)⟩⟩,⟨⟨(R u91 (R u75 Z557 75) 91),(R u101 Z1985 101),(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123),(R u91 (R u75 Z557 75) 91)⟩,⟨(R u91 Z982 91),(R u106 Z2361 106),Z3339,(R u91 Z982 91)⟩,⟨Z1288,(R Z2592 u122 122),Z3915,Z1288⟩,⟨(R u101 (R u65 Z1698 65) 101),Z2795,Z4043,(R u101 (R u65 Z1698 65) 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z1734 u42 42),Z2804,Z4049⟩,⟨(R u75 Z592 75),(R u101 Z1996 101),(R u57 Z3111 57),(R u75 Z592 75)⟩,⟨(R u28 Z1000 28),Z2369,Z3501,(R u28 Z1000 28)⟩,⟨Z1313,Z2618,Z3922,Z1313⟩⟩,⟨⟨Z184,Z1813,Z2859,Z4105⟩,⟨(R Z749 u11 11),Z2060,Z3187,(R Z749 u11 11)⟩,⟨(R u85 Z1068 85),Z2409,Z3670,(R u85 Z1068 85)⟩,⟨(R u85 Z1481 85),Z2654,Z3948,(R u85 Z1481 85)⟩⟩,⟨⟨(R u65 Z440 65),(R Z1868 u108 108),(R u57 Z2921 57),Z4133⟩,⟨(R u96 Z823 96),(R u44 Z2171 44),(R Z3260 u123 123),(R u96 Z823 96)⟩,⟨(R u85 Z1156 85),Z2465,Z3827,(R u85 Z1156 85)⟩,⟨(R u96 Z1541 96),Z2685,Z3993,(R u96 Z1541 96)⟩⟩,⟨⟨(R u75 Z543 75),(R u37 Z1910 37),(R u57 Z2953 57),Z4159⟩,⟨Z936,Z2299,(R u96 Z3305 96),Z936⟩,⟨(R u96 Z1223 96),Z2563,Z3878,(R u96 Z1223 96)⟩,⟨(R u96 Z1646 96),(R u101 (R u85 Z2745 85) 101),Z4027,(R u96 Z1646 96)⟩⟩⟩,⟨⟨⟨Z61,(R u106 Z1755 106),Z2815,Z4084⟩,⟨Z621,Z2028,(R u121 Z3137 121),Z621⟩,⟨Z1022,Z2375,Z3521,Z1022⟩,⟨(R (R Z1338 u92 92) u122 122),(R Z2641 u123 123),Z3928,(R (R Z1338 u92 92) u122 122)⟩⟩,⟨⟨(R Z188 u66 66),Z1818,(R Z2885 u64 64),Z4111⟩,⟨Z779,(R u121 (R u106 Z2093 106) 121),(R Z3206 u122 122),Z779⟩,⟨(R u85 Z1103 85),Z2416,Z3756,(R u85 Z1103 85)⟩,⟨Z1510,Z2664,Z3956,Z1510⟩⟩,⟨⟨Z488,(R u101 Z1889 101),(R u57 Z2929 57),Z4137⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R Z2217 u108 108) u123 123),Z3293,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1168 85),Z2476,Z3833,(R u85 Z1168 85)⟩,⟨Z1569,Z2689,Z4003,Z1569⟩⟩,⟨⟨(R u75 Z547 75),(R u101 Z1932 101),(R u57 Z3002 57),Z4165⟩,⟨Z968,Z2329,(R u96 Z3309 96),Z968⟩,⟨Z1231,Z2579,Z3882,Z1231⟩,⟨(R u96 (R Z1654 u92 92) 96),Z2767,Z4032,(R u96 (R Z1654 u92 92) 96)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z1782,Z2842,Z4090⟩,⟨Z681,Z2045,Z3155,Z681⟩,⟨(R Z1037 u92 92),Z2389,Z3582,(R Z1037 u92 92)⟩,⟨(R u28 Z1408 28),(R Z2646 u123 123),Z3933,(R u28 Z1408 28)⟩⟩,⟨⟨Z305,(R u44 Z1829 44),Z2908,Z4125⟩,⟨(R u96 Z813 96),(R u121 Z2109 121),Z3211,(R u96 Z813 96)⟩,⟨(R u85 Z1108 85),Z2431,Z3778,(R u85 Z1108 85)⟩,⟨(R u96 Z1527 96),Z2677,Z3964,(R u96 Z1527 96)⟩⟩,⟨⟨Z497,(R u101 Z1894 101),(R u121 Z2942 121),Z4143⟩,⟨Z904,(R u44 Z2231 44),(R u96 Z3297 96),Z904⟩,⟨Z1201,(R Z2486 u108 108),Z3861,Z1201⟩,⟨(R u96 (R u91 Z1584 91) 96),Z2693,Z4013,(R u96 (R u91 Z1584 91) 96)⟩⟩,⟨⟨(R u91 (R u75 Z554 75) 91),(R u101 Z1937 101),Z3052,(R u91 (R u75 Z554 75) 91)⟩,⟨Z972,(R Z2351 u42 42),Z3328,Z972⟩,⟨(R u121 Z1271 121),(R Z2588 u122 122),Z3895,(R u121 Z1271 121)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z2791,Z4040,(R u37 (R u1 Z1666 1) 37)⟩⟩⟩,⟨⟨⟨Z153,Z1798,Z2854,Z4098⟩,⟨Z713,Z2054,(R Z3181 u64 64),Z713⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2398,Z3661,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R (R u28 (R Z1415 u27 27) 28) u32 32),Z2650,Z3937,(R (R u28 (R Z1415 u27 27) 28) u32 32)⟩⟩,⟨⟨Z404,Z1856,(R u57 Z2915 57),Z4129⟩,⟨(R u96 Z819 96),(R (R (R u106 Z2167 106) u108 108) u122 122),(R Z3235 u64 64),(R u96 Z819 96)⟩,⟨(R u21 Z1130 21),Z2435,Z3786,(R u21 Z1130 21)⟩,⟨(R u96 Z1537 96),Z2681,Z3978,(R u96 Z1537 96)⟩⟩,⟨⟨(R Z506 u66 66),(R u101 Z1901 101),(R u57 Z2947 57),Z4151⟩,⟨Z927,(R u44 Z2241 44),Z3301,Z927⟩,⟨(R u96 Z1217 96),(R u121 Z2516 121),Z3874,(R u96 Z1217 96)⟩,⟨(R u96 Z1634 96),Z2697,Z4022,(R u96 Z1634 96)⟩⟩,⟨⟨(R u91 (R u75 Z558 75) 91),(R u101 Z1986 101),(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123),(R u91 (R u75 Z558 75) 91)⟩,⟨(R Z985 u81 81),(R u106 Z2362 106),Z3341,(R Z985 u81 81)⟩,⟨(R u28 Z1289 28),(R Z2593 u122 122),Z3917,(R u28 Z1289 28)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z2796,Z4045,(R u101 (R u65 Z1703 65) 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u106 Z1749 106),Z2806,Z4079⟩,⟨(R u75 Z596 75),(R u101 Z1998 101),(R u57 Z3117 57),(R u75 Z596 75)⟩,⟨(R u28 Z1007 28),(R u106 Z2372 106),Z3508,(R u28 Z1007 28)⟩,⟨Z1331,Z2619,Z3923,Z1331⟩⟩,⟨⟨Z185,Z1814,(R Z2880 u64 64),Z4108⟩,⟨(R u75 Z751 75),Z2061,Z3188,(R u75 Z751 75)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2411,Z3718,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨(R u85 Z1482 85),Z2656,Z3949,(R u85 Z1482 85)⟩⟩,⟨⟨(R u75 (R u65 Z443 65) 75),(R Z1869 u108 108),(R u57 Z2923 57),Z4134⟩,⟨Z825,(R u44 Z2172 44),(R Z3262 u123 123),Z825⟩,⟨(R u85 Z1157 85),Z2470,Z3828,(R u85 Z1157 85)⟩,⟨(R u96 Z1542 96),Z2686,Z3997,(R u96 Z1542 96)⟩⟩,⟨⟨(R u91 (R u75 Z544 75) 91),(R u37 Z1911 37),(R u57 Z2955 57),Z4161⟩,⟨Z943,(R u101 Z2304 101),(R u96 Z3306 96),Z943⟩,⟨(R u96 Z1225 96),Z2565,Z3879,(R u96 Z1225 96)⟩,⟨(R u96 Z1647 96),(R u101 (R u85 Z2746 85) 101),Z4029,(R u96 Z1647 96)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z1761 u66 66),Z2837,Z4085⟩,⟨Z622,Z2031,(R u121 Z3138 121),Z622⟩,⟨Z1027,Z2379,Z3524,Z1027⟩,⟨(R (R Z1340 u92 92) u122 122),(R Z2642 u123 123),Z3930,(R (R Z1340 u92 92) u122 122)⟩⟩,⟨⟨(R Z189 u66 66),Z1819,Z2899,Z4112⟩,⟨(R u96 Z809 96),(R u121 (R u106 Z2096 106) 121),(R Z3207 u122 122),(R u96 Z809 96)⟩,⟨(R u85 Z1104 85),Z2418,Z3763,(R u85 Z1104 85)⟩,⟨Z1518,Z2674,Z3958,Z1518⟩⟩,⟨⟨(R u106 Z489 106),(R u101 Z1890 101),(R u121 Z2939 121),Z4138⟩,⟨(R u21 (R u1 Z849 1) 21),(R u44 Z2228 44),(R u96 Z3294 96),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1170 85),Z2477,Z3835,(R u85 Z1170 85)⟩,⟨Z1573,Z2690,Z4006,Z1573⟩⟩,⟨⟨(R u91 (R u75 Z548 75) 91),(R u101 Z1933 101),(R u57 Z3010 57),Z4166⟩,⟨Z969,Z2339,(R u96 Z3310 96),Z969⟩,⟨Z1235,Z2580,Z3883,Z1235⟩,⟨(R u96 (R Z1655 u92 92) 96),Z2768,Z4033,(R u96 (R Z1655 u92 92) 96)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z1787,Z2849,Z4094⟩,⟨Z697,Z2048,Z3158,Z697⟩,⟨(R Z1039 u92 92),Z2392,Z3620,(R Z1039 u92 92)⟩,⟨(R u28 Z1409 28),Z2647,Z3934,(R u28 Z1409 28)⟩⟩,⟨⟨Z308,Z1847,Z2909,Z4126⟩,⟨Z814,(R u106 Z2161 106),(R Z3232 u64 64),Z814⟩,⟨(R u85 Z1109 85),Z2432,Z3780,(R u85 Z1109 85)⟩,⟨(R u96 Z1529 96),Z2678,Z3969,(R u96 Z1529 96)⟩⟩,⟨⟨(R u106 Z498 106),(R u101 Z1895 101),(R u121 Z2943 121),Z4145⟩,⟨Z920,(R u44 Z2232 44),Z3298,Z920⟩,⟨(R u96 Z1213 96),(R Z2487 u108 108),Z3866,(R u96 Z1213 96)⟩,⟨(R u96 (R u91 Z1585 91) 96),Z2694,Z4015,(R u96 (R u91 Z1585 91) 96)⟩⟩,⟨⟨(R u91 (R u75 Z555 75) 91),(R u101 Z1939 101),(R (R (R Z3099 u108 108) u122 122) u123 123),(R u91 (R u75 Z555 75) 91)⟩,⟨(R u91 Z979 91),(R u106 Z2356 106),Z3329,(R u91 Z979 91)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z2589 u122 122),Z3906,(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z2792,Z4041,(R u37 (R u1 Z1672 1) 37)⟩⟩⟩,⟨⟨⟨Z175,Z1799,Z2855,Z4100⟩,⟨Z715,Z2055,(R Z3182 u64 64),Z715⟩,⟨(R u85 Z1060 85),Z2399,Z3663,(R u85 Z1060 85)⟩,⟨(R u21 Z1449 21),Z2651,Z3938,(R u21 Z1449 21)⟩⟩,⟨⟨Z405,(R Z1865 u108 108),(R u57 Z2917 57),Z4130⟩,⟨(R u96 Z820 96),(R (R u106 Z2168 106) u122 122),(R Z3236 u64 64),(R u96 Z820 96)⟩,⟨(R u21 Z1131 21),(R u44 Z2446 44),Z3787,(R u21 Z1131 21)⟩,⟨(R u96 Z1538 96),Z2682,Z3981,(R u96 Z1538 96)⟩⟩,⟨⟨(R u75 Z539 75),(R u101 (R Z1904 u69 69) 101),(R u57 Z2948 57),Z4155⟩,⟨(R (R Z930 u66 66) u81 81),(R u44 Z2242 44),Z3302,(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1219 96),(R Z2537 u81 81),Z3875,(R u96 Z1219 96)⟩,⟨(R u96 Z1635 96),(R u37 (R u21 Z2710 21) 37),Z4024,(R u96 Z1635 96)⟩⟩,⟨⟨(R u75 Z560 75),(R u101 Z1987 101),(R (R (R Z3104 u92 92) u108 108) u122 122),(R u75 Z560 75)⟩,⟨Z989,(R u106 Z2366 106),Z3458,Z989⟩,⟨Z1293,Z2594,Z3918,Z1293⟩,⟨(R u101 (R u65 Z1704 65) 101),Z2797,Z4046,(R u101 (R u65 Z1704 65) 101)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
