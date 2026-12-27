import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2677490 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326247) (lf 57349) (lf 57349)) (node (lf 86441664369572614550798358) (lf 15301640259) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 16980025501) (lf 123710025195735)) (node (node (lf 2751668233) (lf 3490135) (lf 2751668233) (lf 2751668233)) (lf 88858040197222780681601030) (lf 127008023109831) (lf 8121032807)) (node (node (lf 3422740499) (lf 105562780467216) (lf 3422740499) (lf 3422740499)) (lf 1941677) (lf 14027448463) (lf 811059)) (node (node (lf 100615582834835) (lf 14227767331) (lf 100615582834835) (lf 100615582834835)) (lf 11363716796102272647188) (lf 9076770979996205891734) (lf 1024121))) (node (node (node (lf 4630683653) (lf 3473717) (lf 4630683653) (lf 4630683653)) (node (lf 53328528793629) (lf 123159664394326) (lf 53328528793629) (lf 53328528793629)) (lf 96111964126363120197550110) (lf 1013431976714764496)) (node (node (lf 9887797121270329483268) (lf 3375461) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1384489) (lf 1477237857751449608) (lf 1007723)) (node (node (lf 46731190542357) (lf 10201096216) (lf 46731190542357) (lf 46731190542357)) (lf 16040452263) (lf 15101206735) (lf 8121131093)) (node (node (lf 7896026205551422750854) (lf 125355600674856) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 135802505322647) (lf 104576584825608357357961242) (lf 3326211))) (node (node (node (lf 2617319431) (lf 3506497) (lf 2617319431) (lf 2617319431)) (node (lf 319523) (lf 15435915366) (lf 319523) (lf 319523)) (lf 565315) (lf 107598678076773038304280612)) (node (node (lf 43432789794823) (lf 3244399) (lf 43432789794823) (lf 43432789794823)) (lf 128104447385737) (lf 1679437) (lf 9298226494919463764140)) (node (node (lf 99516339658901) (lf 105563585773596) (lf 99516339658901) (lf 99516339658901)) (lf 11879702673) (lf 14295916691) (lf 7986798679)) (node (node (lf 118757524668552) (lf 15772057652) (lf 118757524668552) (lf 118757524668552)) (lf 66524279136281) (lf 51132995575837) (lf 3522833))) (node (node (node (lf 13355901063) (lf 3260747) (lf 13355901063) (lf 13355901063)) (lf 99517145063557) (lf 97926681115943859833552900) (lf 108203214755541699262988326)) (node (node (lf 44532435656713) (lf 3375485) (lf 44532435656713) (lf 44532435656713)) (lf 1925293) (lf 13758931085) (lf 130857723298000)) (node (node (lf 17044108140551) (lf 105563719991326) (lf 17044108140551) (lf 17044108140551)) (lf 3691405331) (lf 990909030104334484) (lf 16846119099)) (node (node (lf 981886983952621714) (lf 13087801408) (lf 981886983952621714) (lf 981886983952621714)) (lf 12819325083) (lf 139103053717661) (lf 3440925)))) (node (node (node (node (lf 1204357) (lf 3457321) (lf 1204357) (lf 1204357)) (node (lf 122606218076311) (lf 1925315) (lf 122606218076311) (lf 122606218076311)) (lf 1135009372759752860) (lf 123710025097375)) (node (node (lf 84122371432581) (lf 3178845) (lf 84122371432581) (lf 84122371432581)) (lf 96218610196615) (lf 963883583311200390) (lf 66527500738601)) (node (node (lf 14161191059) (lf 117657408552976) (lf 14161191059) (lf 14161191059)) (lf 4228259887) (lf 16040845519) (lf 2023651)) (node (node (lf 118208171548823) (lf 15435874339) (lf 118208171548823) (lf 118208171548823)) (lf 1499191) (lf 119311441764505) (lf 991297))) (node (node (node (lf 10000343173) (lf 3408183) (lf 10000343173) (lf 10000343173)) (node (lf 35736342749201) (lf 138552827412566) (lf 35736342749201) (lf 35736342749201)) (lf 106115691372703) (lf 123709958062288)) (node (node (lf 112709673787525) (lf 3506533) (lf 112709673787525) (lf 112709673787525)) (lf 31339370061863) (lf 876635) (lf 2056427)) (node (node (lf 29139004465157) (lf 123155503644696) (lf 29139004465157) (lf 29139004465157)) (lf 8781505959783715618958) (lf 123709085556881) (lf 8389566517)) (node (node (lf 10330428896601853558792) (lf 11275272232) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1107986125593821334) (lf 14967070875) (lf 3482023))) (node (node (node (lf 2617434119) (lf 3211591) (lf 2617434119) (lf 2617434119)) (node (lf 29140078370853) (lf 983147) (lf 29140078370853) (lf 29140078370853)) (lf 1614019) (lf 1062977070778040516)) (node (node (lf 113810124972175) (lf 3359091) (lf 113810124972175) (lf 113810124972175)) (lf 8560081976655523119240) (lf 6241755205) (lf 7449731119)) (node (node (lf 117110136316053) (lf 117658213859356) (lf 117110136316053) (lf 117110136316053)) (lf 106114751766673) (lf 1744981) (lf 16577781943)) (node (node (lf 50029859676187) (lf 12214362166) (lf 50029859676187) (lf 50029859676187)) (lf 31339638497305) (lf 139103322218715) (lf 3211543))) (node (node (node (lf 1140924423) (lf 3293521) (lf 1140924423) (lf 1140924423)) (lf 125906229502117) (lf 125908377182341) (lf 128108608413863)) (node (node (lf 82209907429036952849072136) (lf 3506557) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1417261) (lf 8707854109071898083468) (lf 130857454665904)) (node (node (lf 47830433718279) (lf 123155906297886) (lf 47830433718279) (lf 47830433718279)) (lf 12148170899) (lf 12618104422856248672326) (lf 16980599005)) (node (node (lf 51129505521685) (lf 125357211287616) (lf 51129505521685) (lf 51129505521685)) (lf 16980123835) (lf 53332690034775) (lf 3440927)))) (node (node (node (node (lf 1597587) (lf 3309867) (lf 1597587) (lf 1597587)) (node (lf 999886538786652302) (lf 16913031292) (lf 999886538786652302) (lf 999886538786652302)) (lf 4362592311) (lf 1004422578034032798)) (node (node (lf 684626317392527492) (lf 3375457) (lf 684626317392527492) (lf 684626317392527492)) (lf 127004935774343) (lf 4765294601) (lf 128108608659625)) (node (node (lf 1220629) (lf 138548129792016) (lf 1220629) (lf 1220629)) (lf 7449468967) (lf 1712209) (lf 2056403)) (node (node (lf 100615985488019) (lf 98967321215016) (lf 100615985488019) (lf 100615985488019)) (lf 34638307581975) (lf 119311374647448) (lf 8120967233))) (node (node (node (lf 11074117765) (lf 3359035) (lf 11074117765) (lf 11074117765)) (node (lf 53328528777241) (lf 15772418144) (lf 53328528777241) (lf 53328528777241)) (lf 864796144299262110) (lf 106993846205060452603936802)) (node (node (lf 112710479093893) (lf 3457383) (lf 112710479093893) (lf 112710479093893)) (lf 57728186064937) (lf 1794253) (lf 13429788191944845393964)) (node (node (lf 83417800140907063963435012) (lf 15771828248) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 35737416622097) (lf 1728595) (lf 2023543)) (node (node (lf 119307280507029) (lf 12080144436) (lf 119307280507029) (lf 119307280507029)) (lf 31339772813353) (lf 53332555817045) (lf 3358983))) (node (node (node (lf 9597689991) (lf 3408201) (lf 9597689991) (lf 9597689991)) (node (lf 55528894308389) (lf 16912449656) (lf 55528894308389) (lf 55528894308389)) (lf 1613893) (lf 1062977070777794724)) (node (node (lf 113811198828687) (lf 3375481) (lf 113811198828687) (lf 113811198828687)) (lf 385069) (lf 6241755149) (lf 16040714415)) (node (node (lf 117110136283269) (lf 10469859356) (lf 117110136283269) (lf 117110136283269)) (lf 12953460905) (lf 12544308438262509879316) (lf 13872496543863466164280)) (node (node (lf 102815008792731) (lf 123157516910646) (lf 102815008792731) (lf 102815008792731)) (lf 66524816023593) (lf 139103053766813) (lf 3473689))) (node (node (node (lf 13745036271621) (lf 3424597) (lf 13745036271621) (lf 13745036271621)) (lf 1026919682631049348) (lf 5839118407) (lf 8781695141208057757862)) (node (node (lf 936828446616682632) (lf 3408255) (lf 936828446616682632) (lf 936828446616682632)) (lf 7315234829) (lf 7449747535) (lf 958547)) (node (node (lf 47832446984211) (lf 15771877406) (lf 47832446984211) (lf 47832446984211)) (lf 1482805) (lf 12618104422856248573974) (lf 1007711)) (node (node (lf 10537312397) (lf 12885884992) (lf 10537312397) (lf 10537312397)) (lf 12953493677) (lf 53332690001951) (lf 3326241)))) (node (node (node (node (lf 1409359877) (lf 3309875) (lf 1409359877) (lf 1409359877)) (node (lf 8191210140077751713934) (lf 126458065109076) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 4228341791) (lf 123710025212121)) (node (node (lf 15944059559941) (lf 3162467) (lf 15944059559941) (lf 15944059559941)) (lf 127005875298439) (lf 1477237857751449668) (lf 1925227)) (node (node (lf 46731190509587) (lf 92369177608216) (lf 46731190509587) (lf 46731190509587)) (lf 11879702671) (lf 6510223437) (lf 1728691)) (node (node (lf 118208171532423) (lf 13087604776) (lf 118208171532423) (lf 118208171532423)) (lf 93696104703966975552176150) (lf 8255152219) (lf 3227907))) (node (node (node (lf 13221798021) (lf 3350935) (lf 13221798021) (lf 13221798021)) (node (lf 53330676293657) (lf 15301697636) (lf 53330676293657) (lf 53330676293657)) (lf 11806208975238511067168) (lf 59930162520101)) (node (node (lf 1171471) (lf 3195245) (lf 1171471) (lf 1171471)) (lf 89464347826477860678582280) (lf 1925327) (lf 16980484301)) (node (node (lf 117108257235091) (lf 10469269532) (lf 117108257235091) (lf 117108257235091)) (lf 106114751783081) (lf 6107619411) (lf 8121147447)) (node (node (lf 972861642219094152) (lf 123157382692916) (lf 972861642219094152) (lf 972861642219094152)) (lf 35737953558553) (lf 53332555767885) (lf 3178765))) (node (node (node (lf 10134610055) (lf 3539273) (lf 10134610055) (lf 10134610055)) (lf 88255274378863047984037892) (lf 5704818693) (lf 61029808365607)) (node (node (lf 927837191354310790) (lf 3506553) (lf 927837191354310790) (lf 927837191354310790)) (lf 876603) (lf 15906513101) (lf 16040960209)) (node (node (lf 1237015) (lf 10603487262) (lf 1237015) (lf 1237015)) (lf 3691421747) (lf 119311307415701) (lf 1007707)) (node (node (lf 120409073901723) (lf 15772074038) (lf 120409073901723) (lf 120409073901723)) (lf 11585104751532957909018) (lf 139103322218701) (lf 3244315))) (node (node (node (lf 2751537157) (lf 3359063) (lf 2751537157) (lf 2751537157)) (lf 30239321546759) (lf 6912794631) (lf 1908841)) (node (node (lf 1204243) (lf 83572547584016) (lf 1204243) (lf 1204243)) (lf 15906250925) (lf 7449862223) (lf 1007715)) (node (node (lf 47832446984199) (lf 12080021539) (lf 47832446984199) (lf 47832446984199)) (lf 11363446580124630417428) (lf 122609976533143) (lf 778303)) (node (node (lf 17044242358287) (lf 14362001475) (lf 17044242358287) (lf 17044242358287)) (lf 16980123821) (lf 52232909938719) (lf 3211559))))) (node (node (node (node (node (lf 155655) (lf 3375401) (lf 155655) (lf 155655)) (node (lf 86441664369572614550798350) (lf 15302418532) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 16979959965) (lf 123710025195679)) (node (node (lf 79790579942186610048679940) (lf 3539287) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 88859811084653856798556166) (lf 118211393151111) (lf 66527500754985)) (node (node (lf 82814444134824463330082835) (lf 9664225296) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 15906218125) (lf 14966972615) (lf 679987)) (node (node (lf 118207768879251) (lf 14362001443) (lf 118207768879251) (lf 118207768879251)) (lf 11363716797751741415444) (lf 9076798002144061472918) (lf 1024097))) (node (node (node (lf 4630814725) (lf 3506485) (lf 4630814725) (lf 4630814725)) (node (lf 18144022437905) (lf 125358687682646) (lf 18144022437905) (lf 18144022437905)) (lf 106115691405495) (lf 1013431976714764496)) (node (node (lf 9887797121271134789636) (lf 3391845) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 26940786663461) (lf 1477237857751433224) (lf 1941739)) (node (node (lf 29138736029701) (lf 13087473688) (lf 29138736029701) (lf 29138736029701)) (lf 12819226767) (lf 123709085573265) (lf 8121131061)) (node (node (lf 1253401) (lf 126455112319016) (lf 1253401) (lf 1253401)) (lf 855784546461073558) (lf 14967087323) (lf 3350935))) (node (node (node (lf 4764803079) (lf 3522881) (lf 4764803079) (lf 4764803079)) (node (lf 417827) (lf 15772467302) (lf 417827) (lf 417827)) (lf 581699) (lf 107598678058756990325784612)) (node (node (lf 9961593105863934074886) (lf 3285391) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 128104984289417) (lf 5436448837) (lf 1957999)) (node (node (lf 117108525703317) (lf 10469531676) (lf 117108525703317) (lf 117108525703317)) (lf 106114751766697) (lf 14698602707) (lf 7986798647)) (node (node (lf 1269787) (lf 12080578612) (lf 1269787) (lf 1269787)) (lf 35737953542185) (lf 68725718556701) (lf 3522835))) (node (node (node (lf 13356032135) (lf 3293515) (lf 13356032135) (lf 13356032135)) (lf 125906229469349) (lf 125908377247941) (lf 108203214782563847118569510)) (node (node (lf 44533509529617) (lf 3391869) (lf 44533509529617) (lf 44533509529617)) (lf 1532079) (lf 15906611405) (lf 130857723297968)) (node (node (lf 30238650343447) (lf 13087522846) (lf 30238650343447) (lf 30238650343447)) (lf 92484965266054652776169490) (lf 990910679573102740) (lf 2072701)) (node (node (lf 1286173) (lf 116561118134336) (lf 1286173) (lf 1286173)) (lf 16845889723) (lf 139103053652125) (lf 3522845)))) (node (node (node (node (lf 1597573) (lf 3522857) (lf 1597573) (lf 1597573)) (node (lf 122606218076303) (lf 983107) (lf 122606218076303) (lf 122606218076303)) (lf 1564735) (lf 122610245099679)) (node (node (lf 92918464454789) (lf 3277149) (lf 92918464454789) (lf 92918464454789)) (lf 127005338443943) (lf 1035941177349128326) (lf 7047258153)) (node (node (lf 14161207443) (lf 123154966773776) (lf 14161207443) (lf 14161207443)) (lf 7449485359) (lf 14966972559) (lf 2023635)) (node (node (lf 100615582834823) (lf 1925155) (lf 100615582834823) (lf 100615582834823)) (lf 31339772796967) (lf 123709622509721) (lf 794689))) (node (node (node (lf 11074084997) (lf 3473719) (lf 11074084997) (lf 11074084997)) (node (lf 53328528793617) (lf 125359358771296) (lf 53328528793617) (lf 53328528793617)) (lf 106115691307167) (lf 123709823844560)) (node (node (lf 95118293082253) (lf 3539301) (lf 95118293082253) (lf 95118293082253)) (lf 26940786663433) (lf 12175328519692063703106) (lf 1941613)) (node (node (lf 46731190509573) (lf 125354526933016) (lf 46731190509573) (lf 46731190509573)) (lf 1450033) (lf 14027432081) (lf 7852564565)) (node (node (lf 10330428900450345598984) (lf 138549740404776) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 1107989974220062870) (lf 14698569883) (lf 3514795))) (node (node (node (lf 4764917767) (lf 3227975) (lf 4764917767) (lf 4764917767)) (node (lf 24741763391493) (lf 1925240) (lf 24741763391493) (lf 24741763391493)) (lf 1630403) (lf 1062977070778040484)) (node (node (lf 113811198713999) (lf 3391859) (lf 113811198713999) (lf 113811198713999)) (lf 1044928033423917192) (lf 7315497029) (lf 13503516619794991923246)) (node (node (lf 99516339626117) (lf 123155772080156) (lf 99516339626117) (lf 99516339626117)) (lf 12953460909) (lf 51132995510293) (lf 16577650871)) (node (node (lf 10404369013426366930962) (lf 13087719478) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 66524279119913) (lf 123709890977949) (lf 3277079))) (node (node (node (lf 22541666164743) (lf 3342673) (lf 22541666164743) (lf 22541666164743)) (lf 125906229436549) (lf 954875284410613892) (lf 131407143297191)) (node (node (lf 82209907429036952849055752) (lf 3539325) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3288703013) (lf 1695823) (lf 129757943038128)) (node (node (lf 47832447000599) (lf 125354929586206) (lf 47832447000599) (lf 47832447000599)) (lf 12550856883) (lf 12617996332616565440534) (lf 16980484317)) (node (node (lf 10478164982626875818004) (lf 126456722931776) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 12550840477) (lf 6510338139) (lf 3490079)))) (node (node (node (node (lf 106662426886276) (lf 3326251) (lf 106662426886276) (lf 106662426886276)) (node (lf 999903581552459926) (lf 117661971955796) (lf 999903581552459926) (lf 999903581552459926)) (lf 4362592303) (lf 1843297)) (node (node (lf 756683911430455428) (lf 3408225) (lf 756683911430455428) (lf 756683911430455428)) (lf 100617059360903) (lf 7047012361) (lf 15638257833)) (node (node (lf 15944596496403) (lf 85772107743256) (lf 15944596496403) (lf 15944596496403)) (lf 7449468943) (lf 6510223439) (lf 2056371)) (node (node (lf 118208171532435) (lf 100066832859176) (lf 118208171532435) (lf 118208171532435)) (lf 93694038668630720082395158) (lf 123159866687640) (lf 3162371))) (node (node (node (lf 13221601413) (lf 3391803) (lf 13221601413) (lf 13221601413)) (node (lf 35736342732817) (lf 15033368672) (lf 35736342732817) (lf 35736342732817)) (lf 860289795624386718) (lf 15504023779)) (node (node (lf 774704907479523460) (lf 3506535) (lf 774704907479523460) (lf 774704907479523460)) (lf 89464347826477860678582308) (lf 1925325) (lf 16980484325)) (node (node (lf 83418980840616371454885892) (lf 10201530392) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 35737416605737) (lf 5839167571) (lf 991351)) (node (node (lf 119307280507017) (lf 13087703092) (lf 119307280507017) (lf 119307280507017)) (lf 31339772813337) (lf 68725718605909) (lf 3383707))) (node (node (node (lf 10134560903) (lf 3424585) (lf 10134560903) (lf 10134560903)) (lf 55528088969221) (lf 5704884293) (lf 1892455)) (node (node (lf 783713206245908614) (lf 3408249) (lf 783713206245908614) (lf 783713206245908614)) (lf 483373) (lf 7315496973) (lf 131407143362735)) (node (node (lf 6641530511650192507012) (lf 15771861020) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11879653521) (lf 12544308434414017740820) (lf 2056315)) (node (node (lf 120407194837147) (lf 125356540198966) (lf 120407194837147) (lf 120407194837147)) (lf 66524816023577) (lf 123709890928845) (lf 3490073))) (node (node (node (lf 1140924421) (lf 3473749) (lf 1140924421) (lf 1140924421)) (lf 1368103) (lf 6912860231) (lf 9076843046387410583718)) (node (node (lf 936845489248256140) (lf 3441023) (lf 936845489248256140) (lf 936845489248256140)) (lf 11068532859376786243596) (lf 6375989319) (lf 958515)) (node (node (lf 30238650327047) (lf 10604183582) (lf 30238650327047) (lf 30238650327047)) (lf 31339638579221) (lf 135804653084887) (lf 1007679)) (node (node (lf 990878240020267148) (lf 138551351017536) (lf 990878240020267148) (lf 990878240020267148)) (lf 12953493661) (lf 6510338127) (lf 3178789)))) (node (node (node (node (lf 2483101701) (lf 3375413) (lf 2483101701) (lf 2483101701)) (node (lf 18144022470681) (lf 15772319828) (lf 18144022470681) (lf 18144022470681)) (lf 4228309039) (lf 123710025212113)) (node (node (lf 24740957921293) (lf 3228003) (lf 24740957921293) (lf 24740957921293)) (lf 819750800968704134) (lf 1477224662940811272) (lf 893035)) (node (node (lf 46732801122323) (lf 98966247473176) (lf 46732801122323) (lf 46732801122323)) (lf 16040468655) (lf 5436448785) (lf 1126035161941164210)) (node (node (lf 118209782210711) (lf 116559507521576) (lf 118209782210711) (lf 118209782210711)) (lf 93696104730989123407757334) (lf 6241869851) (lf 3252619))) (node (node (node (lf 1105927) (lf 3375425) (lf 1105927) (lf 1105927)) (node (lf 87046201075363972919820304) (lf 15772450916) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 12953575601) (lf 59930430971941)) (node (node (lf 17043571204103) (lf 3244397) (lf 17043571204103) (lf 17043571204103)) (lf 89464347826477860678565896) (lf 1794243) (lf 16980484269)) (node (node (lf 117108525670547) (lf 92369446043676) (lf 117108525670547) (lf 117108525670547)) (lf 11879702697) (lf 5839151123) (lf 974951)) (node (node (lf 118757524684948) (lf 125356405981236) (lf 118757524684948) (lf 118757524684948)) (lf 66524816023607) (lf 68725987057749) (lf 3244301))) (node (node (node (lf 11208351879) (lf 3162443) (lf 11208351879) (lf 11208351879)) (lf 88255274414894044026257412) (lf 6778560517) (lf 61029808136231)) (node (node (lf 1187857) (lf 3539321) (lf 1187857) (lf 1187857)) (lf 10994736881380318609442) (lf 14027432077) (lf 16040960177)) (node (node (lf 17044108140563) (lf 92369580261406) (lf 17044108140563) (lf 17044108140563)) (lf 3959857203) (lf 990910679573217476) (lf 1007675)) (node (node (lf 837756402579759250) (lf 12214796342) (lf 837756402579759250) (lf 837756402579759250)) (lf 1564859) (lf 123709890863261) (lf 3277083))) (node (node (node (lf 22541666230281) (lf 3408215) (lf 22541666230281) (lf 22541666230281)) (lf 56628540153895) (lf 56630687948871) (lf 66527500755045)) (node (node (lf 1543675923) (lf 85771570872336) (lf 1543675923) (lf 1543675923)) (lf 1417381) (lf 14027448519) (lf 1007699)) (node (node (lf 84022336846697872777953286) (lf 12214255651) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 11363716797751741530148) (lf 9076798002144061571270) (lf 8255168575)) (node (node (lf 34636696870935) (lf 14362894422) (lf 34636696870935) (lf 34636696870935)) (lf 16980123805) (lf 6376054863) (lf 3227943))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3408169) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 86441664369572614550765582) (lf 15436636262) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 864793395117523100) (lf 123710025162959)) (node (node (lf 84122371432583) (lf 3359067) (lf 84122371432583) (lf 84122371432583)) (lf 88859811120685952352403462) (lf 127008023044231) (lf 7047274537)) (node (node (lf 10134659219) (lf 13087408144) (lf 10134659219) (lf 10134659219)) (lf 1433647) (lf 16040714439) (lf 111830139851395718072385586)) (node (node (lf 87421443301511) (lf 15033172003) (lf 87421443301511) (lf 87421443301511)) (lf 12148056213) (lf 9076798001593970114710) (lf 1024065))) (node (node (node (lf 78582687194285503361908741) (lf 3522869) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 35736342749209) (lf 15772336214) (lf 35736342749209) (lf 35736342749209)) (lf 106115691405471) (lf 123709958095064)) (node (node (lf 86321394720901) (lf 3424613) (lf 86321394720901) (lf 86321394720901)) (lf 31338833174565) (lf 647245) (lf 1958123)) (node (node (lf 46730922074117) (lf 116558433779736) (lf 46730922074117) (lf 46730922074117)) (lf 16040583343) (lf 14027448465) (lf 8389566565)) (node (node (lf 10330320810210796666888) (lf 11275165736) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1107989974220161190) (lf 14832853147) (lf 3375365))) (node (node (node (lf 2617368583) (lf 3547567) (lf 2617368583) (lf 2617368583)) (node (lf 811043) (lf 15436021862) (lf 811043) (lf 811043)) (lf 680003) (lf 107598678076773038304034852)) (node (node (lf 87420906365063) (lf 3342703) (lf 87420906365063) (lf 87420906365063)) (lf 792726454291169416) (lf 6241787981) (lf 7449927759)) (node (node (lf 99516071190661) (lf 13087506460) (lf 99516071190661) (lf 99516071190661)) (lf 97318390276241) (lf 14430134419) (lf 7986667575)) (node (node (lf 17044376608787) (lf 138550545711156) (lf 17044376608787) (lf 17044376608787)) (lf 35737953542169) (lf 105181121531399715726917660) (lf 3178773))) (node (node (node (lf 7305658333200028598407) (lf 3342667) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 125905424130181) (lf 117111747289221) (lf 131407277777095)) (node (node (lf 82209907356971112272592904) (lf 3416479) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 1925295) (lf 14832738445) (lf 1071986469257216176)) (node (node (lf 47830836387863) (lf 116558836432926) (lf 47830836387863) (lf 47830836387863)) (lf 12282405043) (lf 1761367) (lf 8389501021)) (node (node (lf 51129237069845) (lf 117660629778496) (lf 51129237069845) (lf 51129237069845)) (lf 12953542837) (lf 9298154428528259072156) (lf 3359007)))) (node (node (node (node (lf 1204359) (lf 3195179) (lf 1204359) (lf 1204359)) (node (lf 122608365592727) (lf 1597560) (lf 122608365592727) (lf 122608365592727)) (lf 4362592315) (lf 122609976598687)) (node (node (lf 92919001325701) (lf 3342685) (lf 92919001325701) (lf 92919001325701)) (lf 100616656707719) (lf 1035945575395639430) (lf 8121032745)) (node (node (lf 14161240211) (lf 15771762704) (lf 14161240211) (lf 14161240211)) (lf 4228243495) (lf 16040714383) (lf 2023603)) (node (node (lf 118207768879239) (lf 983075) (lf 118207768879239) (lf 118207768879239)) (lf 34638441930791) (lf 123709622493337) (lf 8389599329))) (node (node (node (lf 13221568645) (lf 3506487) (lf 13221568645) (lf 13221568645)) (node (lf 18143888220177) (lf 126458870415456) (lf 18143888220177) (lf 18143888220177)) (lf 105015911309471) (lf 1859683)) (node (node (lf 112710479126669) (lf 3359079) (lf 112710479126669) (lf 112710479126669)) (lf 31339370061861) (lf 1695949) (lf 68726792429645)) (node (node (lf 46732801187861) (lf 126454038577176) (lf 46732801187861) (lf 46732801187861)) (lf 35737416622121) (lf 15101206673) (lf 7852564533)) (node (node (lf 10330428900450345582600) (lf 100067638165556) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 9076653868811560468630) (lf 9224371956933029675162) (lf 3522821))) (node (node (node (lf 4765048839) (lf 3342663) (lf 4765048839) (lf 4765048839)) (node (lf 55528357437477) (lf 16912449643) (lf 55528357437477) (lf 55528357437477)) (lf 1728707) (lf 1044961022799544484)) (node (node (lf 96217938911367) (lf 3539315) (lf 96217938911367) (lf 96217938911367)) (lf 1044931881915957384) (lf 5167947789) (lf 16040911055)) (node (node (lf 117108525670533) (lf 125354795368476) (lf 117108525670533) (lf 117108525670533)) (lf 11879686289) (lf 12544308438262509879364) (lf 135805122822326)) (node (node (lf 10404369013426501148690) (lf 116560447045686) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 66524279119897) (lf 139103053766869) (lf 3375385))) (node (node (node (lf 1677795335) (lf 3375445) (lf 1677795335) (lf 1677795335)) (lf 810742502202318980) (lf 1026932878448541828) (lf 9076870068535266394310)) (node (node (lf 114910844559497) (lf 3359103) (lf 114910844559497) (lf 114910844559497)) (lf 7315267629) (lf 5436465223) (lf 974965)) (node (node (lf 30238650327059) (lf 126454441230366) (lf 30238650327059) (lf 30238650327059)) (lf 12282388627) (lf 12618104422856248672278) (lf 139105000063196)) (node (node (lf 10478164982626875817996) (lf 12885778496) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 16980074677) (lf 53332690001999) (lf 3522847)))) (node (node (node (node (lf 1089541) (lf 3457325) (lf 1089541) (lf 1089541)) (node (lf 999903581552459918) (lf 123159530176596) (lf 999903581552459918) (lf 999903581552459918)) (lf 4362592287) (lf 6510223393)) (node (node (lf 756688309476966532) (lf 3514795) (lf 756688309476966532) (lf 756688309476966532)) (lf 127005875364007) (lf 5436383241) (lf 15638241449)) (node (node (lf 29138736029715) (lf 86871619387416) (lf 29138736029715) (lf 29138736029715)) (lf 11879702695) (lf 5436465169) (lf 1859795)) (node (node (lf 118209782145171) (lf 105564391079976) (lf 118209782145171) (lf 118209782145171)) (lf 93696104730989123407855654) (lf 1794139) (lf 3187075))) (node (node (node (lf 11074183301) (lf 3440955) (lf 11074183301) (lf 11074183301)) (node (lf 53328528777233) (lf 138553498501216) (lf 53328528777233) (lf 53328528777233)) (lf 1581121) (lf 1053968771944571074)) (node (node (lf 918828891648401540) (lf 3539303) (lf 918828891648401540) (lf 918828891648401540)) (lf 89464347790445215167578120) (lf 1695939) (lf 15906676941)) (node (node (lf 86321931657363) (lf 138548666662936) (lf 86321931657363) (lf 86321931657363)) (lf 26941055115281) (lf 6107603027) (lf 8121147495)) (node (node (lf 119307280490633) (lf 116560312827956) (lf 119307280490633) (lf 119307280490633)) (lf 66524279136309) (lf 51133398294557) (lf 3178761))) (node (node (node (lf 11208302727) (lf 3457353) (lf 11208302727) (lf 11208302727)) (lf 55528894341157) (lf 6778626117) (lf 61029942616163)) (node (node (lf 927828394321764486) (lf 3449251) (lf 927828394321764486) (lf 927828394321764486)) (lf 483375) (lf 14027432133) (lf 1076488969238724782)) (node (node (lf 7822122132367603810436) (lf 10469965852) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12953460881) (lf 102762974726246480931749908) (lf 1024123)) (node (node (lf 102815008776339) (lf 126456051843126) (lf 102815008776339) (lf 102815008776339)) (lf 66524279021593) (lf 139103322218709) (lf 3522841))) (node (node (node (lf 22541666164741) (lf 3490133) (lf 22541666164741) (lf 22541666164741)) (lf 30239724216359) (lf 6912925767) (lf 9076870068535266164902)) (node (node (lf 936845489248256136) (lf 3506559) (lf 936845489248256136) (lf 936845489248256136)) (lf 11879686309) (lf 7449731143) (lf 974931)) (node (node (lf 47830836371463) (lf 138549069316126) (lf 47830836371463) (lf 47830836371463)) (lf 29140480991253) (lf 122610110881943) (lf 909407)) (node (node (lf 1302559) (lf 14227767363) (lf 1302559) (lf 1302559)) (lf 16980123829) (lf 6510338079) (lf 3227941)))) (node (node (node (node (lf 4630585349) (lf 3391797) (lf 4630585349) (lf 4630585349)) (node (lf 18144022470673) (lf 14228062292) (lf 18144022470673) (lf 18144022470673)) (lf 4228309023) (lf 123710025179345)) (node (node (lf 42333143965709) (lf 3309923) (lf 42333143965709) (lf 42333143965709)) (lf 1035923583082487942) (lf 12101532530699875680264) (lf 909419)) (node (node (lf 15944596496389) (lf 100065759117336) (lf 15944596496389) (lf 15944596496389)) (lf 12819226791) (lf 6510223377) (lf 8389599349)) (node (node (lf 118209782145159) (lf 117659019165736) (lf 118209782145159) (lf 118209782145159)) (lf 93696104730988573316399126) (lf 6376087635) (lf 3260675))) (node (node (node (lf 1006706695) (lf 3408193) (lf 1006706695) (lf 1006706695)) (node (lf 87046201075363972785569808) (lf 15301804132) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (lf 12953567408) (lf 57731139018789)) (node (node (lf 25840603766799) (lf 3342701) (lf 25840603766799) (lf 25840603766799)) (lf 92919941079177) (lf 1925339) (lf 139104127590605)) (node (node (lf 117110136283283) (lf 98966515908636) (lf 117110136283283) (lf 117110136283283)) (lf 106114751783057) (lf 14430150867) (lf 974935)) (node (node (lf 972861642219094152) (lf 126455917625396) (lf 972861642219094152) (lf 972861642219094152)) (lf 31339772715033) (lf 53332555767837) (lf 3326223))) (node (node (node (lf 13355835527) (lf 3195211) (lf 13355835527) (lf 13355835527)) (lf 99517413531813) (lf 55531042086981) (lf 108203214782563847118798918)) (node (node (lf 26939175854089) (lf 3187075) (lf 26939175854089) (lf 26939175854089)) (lf 1433773) (lf 14832738501) (lf 15906709713)) (node (node (lf 30238247673875) (lf 98966650126366) (lf 30238247673875) (lf 30238247673875)) (lf 3557187603) (lf 990910679573217428) (lf 16980599003)) (node (node (lf 981886983952629915) (lf 138550679928886) (lf 981886983952629915) (lf 981886983952629915)) (lf 1532059) (lf 139103322218653) (lf 3375389))) (node (node (node (lf 1677860873) (lf 3424599) (lf 1677860873) (lf 1677860873)) (lf 56627600613383) (lf 56630687883271) (lf 7047274597)) (node (node (lf 3422724115) (lf 86871082516496) (lf 3422724115) (lf 3422724115)) (lf 15906218149) (lf 14966989007) (lf 1007667)) (node (node (lf 84023517546408279781031942) (lf 12885426211) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 11363716797751741530132) (lf 8191327264458147414166) (lf 7449862207)) (node (node (lf 52228882915351) (lf 15033172035) (lf 52228882915351) (lf 52228882915351)) (lf 12148121757) (lf 52232641437727) (lf 3260711))))) (node (node (node (node (node (lf 1106053) (lf 3424553) (lf 1106053) (lf 1106053)) (node (lf 86441664369572064459407374) (lf 1925187) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 1135012671697289372) (lf 123710025162911)) (node (node (lf 92919001325703) (lf 3391835) (lf 92919001325703) (lf 92919001325703)) (lf 100617059377319) (lf 1035945575865442498) (lf 8121032805)) (node (node (lf 10403094675) (lf 116557896908816) (lf 10403094675) (lf 10403094675)) (lf 3288719399) (lf 13893165199) (lf 2056439)) (node (node (lf 100615985504407) (lf 15301640227) (lf 100615985504407) (lf 100615985504407)) (lf 99517749035156) (lf 123709622509781) (lf 991329))) (node (node (node (lf 9463472261) (lf 3359031) (lf 9463472261) (lf 9463472261)) (node (lf 53328528793625) (lf 14362280022) (lf 53328528793625) (lf 53328528793625)) (lf 106115691372719) (lf 123709958095056)) (node (node (lf 95117487743109) (lf 3457381) (lf 95117487743109) (lf 95117487743109)) (lf 22542605918217) (lf 745551) (lf 1925347)) (node (node (lf 46732801155093) (lf 117657945423896) (lf 46732801155093) (lf 46732801155093)) (lf 16040452239) (lf 15101206733) (lf 8389566549)) (node (node (lf 10330428900450345598996) (lf 15771959336) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 1107989974220161174) (lf 14967070931) (lf 3416479))) (node (node (node (lf 4764852231) (lf 3227973) (lf 4764852231) (lf 4764852231)) (node (lf 1351717) (lf 138553901154406) (lf 1351717) (lf 1351717)) (lf 811075) (lf 128108474179749)) (node (node (lf 96217938927759) (lf 3482023) (lf 96217938927759) (lf 96217938927759)) (lf 1044931881915957412) (lf 7315529805) (lf 7449927727)) (node (node (lf 117108257235077) (lf 116558702215196) (lf 117108257235077) (lf 117108257235077)) (lf 11879686313) (lf 8043744303020015894674) (lf 16577781975)) (node (node (lf 32437673631771) (lf 105565330604086) (lf 32437673631771) (lf 32437673631771)) (lf 66524816023605) (lf 123709890978005) (lf 3277077))) (node (node (node (lf 1122313) (lf 3178833) (lf 1122313) (lf 1122313)) (lf 99517413499013) (lf 125907840311429) (lf 131407277777063)) (node (node (lf 82209907429028706310520840) (lf 3441021) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 128655344124076) (lf 15906480269) (lf 130857723101360)) (node (node (lf 30238247673863) (lf 117658348077086) (lf 30238247673863) (lf 30238247673863)) (lf 12550840499) (lf 52232641372183) (lf 14020088513050675347548)) (node (node (lf 51129237069837) (lf 123158187999296) (lf 51129237069837) (lf 51129237069837)) (lf 12953542813) (lf 1826911) (lf 3408159)))) (node (node (node (node (lf 1597575) (lf 3244331) (lf 1597575) (lf 1597575)) (node (lf 855771350710796430) (lf 16912449603) (lf 855771350710796430) (lf 855771350710796430)) (lf 35738356211743) (lf 1008928926708908190)) (node (node (lf 92919001391241) (lf 3318163) (lf 92919001391241) (lf 92919001391241)) (lf 127005875314855) (lf 5436399685) (lf 15638257893)) (node (node (lf 7748434236364146507923) (lf 9664659472) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3154436111) (lf 8781650092566125265038) (lf 2056419)) (node (node (lf 118209782161559) (lf 16912449571) (lf 118209782161559) (lf 118209782161559)) (lf 30239992635415) (lf 123159866687700) (lf 8389599297))) (node (node (node (lf 10000375941) (lf 3522871) (lf 10000375941) (lf 10000375941)) (node (lf 35736342732825) (lf 15033262176) (lf 35736342732825) (lf 35736342732825)) (lf 105015642808479) (lf 6913040483)) (node (node (lf 112711552868493) (lf 3408231) (lf 112711552868493) (lf 112711552868493)) (lf 31339370061833) (lf 1679555) (lf 68726792429613)) (node (node (lf 46732801122309) (lf 10201423896) (lf 46732801122309) (lf 46732801122309)) (lf 26941189333009) (lf 1008921229322190992) (lf 7852433461)) (node (node (lf 84122774184073) (lf 105565196386356) (lf 84122774184073) (lf 84122774184073)) (lf 35737953558581) (lf 1810525) (lf 3547567))) (node (node (node (lf 79187223900077411688054791) (lf 3375433) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 29139809902597) (lf 16913358972) (lf 29139809902597) (lf 29139809902597)) (lf 1859779) (lf 1062975421309026468)) (node (node (lf 113810124955783) (lf 3252619) (lf 113810124955783) (lf 113810124955783)) (lf 1044931881915941000) (lf 7315628109) (lf 16040911023)) (node (node (lf 117110136348821) (lf 126454307012636) (lf 117110136348821) (lf 117110136348821)) (lf 106114751733905) (lf 12544200348022960848916) (lf 8121032761)) (node (node (lf 87421711769747) (lf 117659958689846) (lf 87421711769747) (lf 87421711769747)) (lf 35737953443865) (lf 121510733455517) (lf 3408153))) (node (node (node (lf 2751537159) (lf 3391829) (lf 2751537159) (lf 2751537159)) (lf 1026915284316102788) (lf 1630279) (lf 9076870068535266394278)) (node (node (lf 792713258540826760) (lf 3383707) (lf 792713258540826760) (lf 792713258540826760)) (lf 7315234853) (lf 6376005711) (lf 958563)) (node (node (lf 47830836371475) (lf 10604077086) (lf 47830836371475) (lf 47830836371475)) (lf 837769598330101906) (lf 12618104419007622332438) (lf 1007727)) (node (node (lf 10478164982626875768844) (lf 15772155968) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 16980074653) (lf 6510338135) (lf 3211553)))) (node (node (node (node (lf 872488965) (lf 3277107) (lf 872488965) (lf 872488965)) (node (lf 999903581552427150) (lf 125358553464916) (lf 999903581552427150) (lf 999903581552427150)) (lf 4228341815) (lf 12986944728738600452128)) (node (node (lf 1155085) (lf 3539297) (lf 1155085) (lf 1155085)) (lf 127005338427527) (lf 7046995977) (lf 128108541542568)) (node (node (lf 46730922074131) (lf 10200834072) (lf 46730922074131) (lf 46730922074131)) (lf 12819243183) (lf 53331750412305) (lf 1859763)) (node (node (lf 100615985488007) (lf 11274838056) (lf 100615985488007) (lf 100615985488007)) (lf 93696104730989123407855638) (lf 6376104027) (lf 3195139))) (node (node (node (lf 13221666949) (lf 3211583) (lf 13221666949) (lf 13221666949)) (node (lf 35736342700049) (lf 126459138850916) (lf 35736342700049) (lf 35736342700049)) (lf 4362477601) (lf 1876069)) (node (node (lf 918828892453707908) (lf 3178861) (lf 918828892453707908) (lf 918828892453707908)) (lf 89464347826474012186542088) (lf 1794255) (lf 15906676909)) (node (node (lf 99516071190675) (lf 86871887822876) (lf 99516071190675) (lf 99516071190675)) (lf 35737416572945) (lf 5704933395) (lf 8121147479)) (node (node (lf 84122707067016) (lf 117659824472116) (lf 84122707067016) (lf 84122707067016)) (lf 35737953558569) (lf 68725718605853) (lf 3211529))) (node (node (node (lf 13355786375) (lf 3490121) (lf 13355786375) (lf 13355786375)) (lf 55528894275589) (lf 6778691653) (lf 57731273252903)) (node (node (lf 927837190414786694) (lf 3473785) (lf 927837190414786694) (lf 927837190414786694)) (lf 876591) (lf 14832771277) (lf 16040960233)) (node (node (lf 7822230220957683957892) (lf 138548935098396) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1466419) (lf 12544308438262509764628) (lf 8389615707)) (node (node (lf 120407194820755) (lf 12214689846) (lf 120407194820755) (lf 120407194820755)) (lf 4228341787) (lf 123709890928797) (lf 3162395))) (node (node (node (lf 1677795333) (lf 3539285) (lf 1677795333) (lf 1677795333)) (lf 56628003282983) (lf 5839052807) (lf 9076870067985174806694)) (node (node (lf 936845489248239752) (lf 3539327) (lf 936845489248239752) (lf 936845489248239752)) (lf 1450157) (lf 5302181903) (lf 974899)) (node (node (lf 47832447049751) (lf 11274616867) (lf 47832447049751) (lf 47832447049751)) (lf 31339638464533) (lf 119311441649815) (lf 909375)) (node (node (lf 34636831121431) (lf 14228676692) (lf 34636831121431) (lf 34636831121431)) (lf 12953428125) (lf 6376087639) (lf 3309861)))) (node (node (node (node (lf 2483200005) (lf 3424565) (lf 2483200005) (lf 2483200005)) (node (lf 35736342749213) (lf 138552693194836) (lf 35736342749213) (lf 35736342749213)) (lf 4228243487) (lf 123709890961617)) (node (node (lf 24740957888517) (lf 3342691) (lf 24740957888517) (lf 24740957888517)) (lf 1035927981531652230) (lf 1477237857080344584) (lf 876643)) (node (node (lf 29139004497941) (lf 105563317338136) (lf 29139004497941) (lf 29139004497941)) (lf 11745419407) (lf 12396644407632502292496) (lf 8121131109)) (node (node (lf 7895918115861830975622) (lf 123156577386536) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 105015642742935) (lf 6376087579) (lf 3293443))) (node (node (node (lf 1543577607) (lf 3440961) (lf 1543577607) (lf 1543577607)) (node (lf 303139) (lf 138553766936676) (lf 303139) (lf 303139)) (lf 1597507) (lf 107598678076773038304280644)) (node (node (lf 43432789811215) (lf 3211631) (lf 43432789811215) (lf 43432789811215)) (lf 97318121808009) (lf 1053962173398220994) (lf 139104127590573)) (node (node (lf 86321931657349) (lf 100066027552796) (lf 86321931657349) (lf 86321931657349)) (lf 12953460911) (lf 14698586323) (lf 974903)) (node (node (lf 118757524684936) (lf 12080472116) (lf 118757524684936) (lf 118757524684936)) (lf 66524279136297) (lf 68725718556749) (lf 3440913))) (node (node (node (lf 11208417415) (lf 3244363) (lf 11208417415) (lf 11208417415)) (lf 125905692598437) (lf 55531042021381) (lf 108203214782563847118798886)) (node (node (lf 44531361898505) (lf 3219847) (lf 44531361898505) (lf 44531361898505)) (lf 1532077) (lf 15906480325) (lf 15906513073)) (node (node (lf 47830433718291) (lf 100066161770526) (lf 47830433718291) (lf 47830433718291)) (lf 3959873587) (lf 972894631594852500) (lf 16980598971)) (node (node (lf 981886983818403986) (lf 12885450816) (lf 981886983818403986) (lf 981886983818403986)) (lf 2056379) (lf 139103053717709) (lf 3391773))) (node (node (node (lf 2751602697) (lf 3473751) (lf 2751602697) (lf 2751602697)) (lf 56628540137479) (lf 98531217821735768159698950) (lf 57731273498665)) (node (node (lf 1812127763) (lf 98965710602256) (lf 1812127763) (lf 1812127763)) (lf 1417357) (lf 16040730831) (lf 811091)) (node (node (lf 87421443301523) (lf 1597475) (lf 87421443301523) (lf 87421443301523)) (lf 93091568007182266614972436) (lf 9076798002144061571222) (lf 14093861976347205419070)) (node (node (lf 86441664234464075638292494) (lf 15033983072) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 16980025517) (lf 6376054815) (lf 3309863))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x294e1e883bb1325 0x4a52ac4750ad1 0xeaa52bc0850112 0xe9a1d1c3a30e1a) (w 0x14cc2b643ab86ca 0x296e47288a294b3 0x15ae2b886f50ad5 0x1f342b8c7b310f2)) (q (w 0xdf252fc1ab14bb 0xd643978a61824e 0x2996477887894c7 0x127c2b58a67909e) (w 0xe62534c4750d0a 0x22c441686610e02 0x21fc44087a90f56 0x11d4342827b0ad6))) (q (q (w 0x23bc41347a98e8a 0xe5c535c7cd0f57 0x49c536c359034e 0x238e47288e294df) (w 0xb6c20d82750729 0x1e6c3f9880f04b2 0x143c987990f2a 0x1c5c33742598e7e)) (q (w 0x5ac0d34a718e1a 0x1acc01b846c94e7 0x1d743b6855b0aba 0xf740f04a758a7e) (w 0x29943e641e183e6 0x15b253cc56d14ef 0x157253dc6f70e06 0xe5a53ec76d0e22)))) (q (q (q (w 0x2a060bb8a7f86b2 0x4a541c5330aa1 0x23b2542c137028a 0x61400948ed91de) (w 0x1c2c2c14a8782fe 0x47c1be457d8afa 0x1c0c37883c51513 0xdb41b581de9517)) (q (w 0x1ff646187fc951b 0x26ea547c6f90efd 0x1db2548c9c50d66 0x10ac1734a938e0e) (w 0x18bc32e4425884a 0x1f7e47287de952b 0x21b254bc1490ab9 0x153c54cc87911de))) (q (q (w 0x2a3c32e4a9b8ad2 0x2a6e2998a9a951f 0x2a7640f88d50fc1 0x1c842b48a990aa5) (w 0x23243824a9f8a66 0x235440f48c98f66 0x2a86463887e903f 0x1eac40d4aa39162)) (q (w 0x190a553c395154b 0x23944374aa98dfe 0x2ab61da837e9557 0x2abe0f78a9d0701) (w 0x21c2558c74b074d 0x15543f08ab391aa 0x181c2bf4ab583de 0x2ae639b8a9e956f))))) (q (q (q (q (w 0x20ea3e4c7c902f5 0x166c30b4abb8f56 0xd0c173459f8b3e 0x2ab61ac8aac8687) (w 0xde61c186f306f1 0xe0e4e181491439 0x2af6408888f10c5 0xea255fc2db0956)) (q (w 0x1e0c5284ac1851a 0x2b1609e80129587 0x153e2a786f10aad 0x155e16d87a31025) (w 0x204e1da8aa71559 0x2a9e40e88e511a5 0x204a563c53d0ab9 0xe8a409c3590e72))) (q (q (w 0x1c043214ac9851a 0x2b362f0855c9597 0x207217ac2f505cd 0x28340094acf91ca) (w 0x2b4e44a882295a3 0x2b5e1bf8ad590ea 0x231c4394ad98aa6 0x190c2a98adb914e)) (q (w 0xa3c3a4867495bb 0x2b8614383a295bf 0x2b8e1c087030aa9 0x2b62572c89510e9) (w 0x2aac4694ae78e5e 0x174c2e384be95d3 0x2bb6303857c95d7 0xea2456c8ef1159)))) (q (q (q (w 0x1882577c70b0e32 0x1acc3714af18bb2 0x2bd6381855295e7 0x279a408c81105b5) (w 0xd4421e4af78f12 0x1aec1a386ea95f3 0x2bf63c4891e95f7 0x2bfe0c681830025)) (q (w 0x4a580c1410381 0x6340c1896392c6 0x1d2c1d44b038312 0x62c0c08012960b) (w 0x2c2640f88e6960f 0x2b12585c8d511cd 0x10441ca4ac582a2 0x20744728804961b))) (q (q (w 0x20fa588c2b3161f 0x1c6a41fc80711aa 0x17bc2b44b138ec2 0x2c5e381837c962b) (w 0x2c6620c841f05b5 0x1e6247cc07f11f1 0x144078b1b919e 0xfb41ff82e6963b)) (q (w 0x1458d885e963f 0x99c1c34b1b8956 0x2c861ac837a84cf 0x2c52591c365070d) (w 0x23944284b258e7a 0x17442d64b2790de 0xd641ca45d183a6 0xfbc20182e69653)))))) (q (q (q (q (q (w 0x1e863d187a087df 0x216a3d1c369021d 0x2cae25587b911ba 0x228c2a686ff0c7d) (w 0xb9a3d3c7a710de 0xeac1c3842d05f6 0xdac38d48a386ca 0x2cbe44a8880965b)) (q (w 0x9441594b31905a 0x2cd61b582e69667 0x154a59bc29507dd 0x1d7438d4b398dfe) (w 0x16f409685509677 0x1a2c3214b3d8e5e 0x115c4f44b3f84a2 0x14cc3a285689683))) (q (q (w 0x1ba417c86e09687 0x2d16598856a85f3 0x1b02540c7451501 0xe6217cc6e105f2) (w 0x225442b4b479662 0x1f563d787d49693 0x10925a5c6ab0dc5 0x15325a6c43d07ee)) (q (w 0x48449e4b4f88ae 0x2d4e55988e696a3 0x1e6c3ccc7990009 0x2d563e781ac8f37) (w 0x1cf42a88a991629 0x13643604b158a66 0x127a5abc6e30dd2 0x7441094b598d16)))) (q (q (q (w 0x2c4e2a18b1283a3 0x26ea5acc08116b1 0x115c4e94b5b88ae 0xa5459a83a696bb) (w 0x202e3d7880a966b 0x1ebc4174b5f8572 0x2d8614582e6905f 0x20925b1c3b91619)) (q (w 0x2c7416d47af8f5e 0x203e40782da904b 0x127a58ec7010729 0x217c2554b658102) (w 0x2da61f282e696cf 0xff61fe83eb05cd 0x6b25b5c1d30b59 0x23943e74b6d80ce))) (q (q (w 0x2dbe0d6881d903a 0xdfa5b8ca5b10a1 0x2d8a5b9c72f024e 0x10745374b638e7e) (w 0x2152537c73f02c6 0x2dde3e88b75918e 0x154a5a8c12716a1 0x1afc3254b79964e)) (q (w 0x1cfc0b1839a8d7f 0x2df655587ce96f7 0x1e4e3ca87930009 0x20223cac41d16f5) (w 0x2dfe3e88809918e 0x2dca5a3cb470add 0x2df40d34b818f5e 0x2df42a84b838aa2))))) (q (q (q (q (w 0x8fc1218b72970b 0x2e1e228854c96e7 0xe4e1cd86f70725 0x19321cdc02d0025) (w 0x1a2c15b4b8988d2 0x209c1cc4b8b84a2 0x23743eb47b38f66 0x1f4c569837c8faf)) (q (w 0x3ca5c6c6ed15a7 0x1f7c3e74b8f8692 0x2ddc0d54b9183d6 0x2e4e1ab83a696ef) (w 0x158a5cac34d01e5 0x2045c54b9788d2 0x2e6e1b6871a9733 0x2e7609d81cf021d))) (q (q (w 0x2e7e4e3828f1329 0x4b439785bd1629 0x2e8e04780f49743 0x6ea5a3c745168d) (w 0x20bc1ce4ba58222 0x2ea629e857e974f 0x15ba5d5c31f01ad 0x2cc42b74bad82b2)) (q (w 0x2da25d7c745073a 0xbec2034bb187e2 0x2e8e1a98ba2880f 0xdf22a3c10b0a8d) (w 0x14f42af4bb3954a 0x2ede47788a0976b 0xdfc5dcc7010c81 0x1ba426c86e29777)))) (q (q (q (w 0x2efe18f80d8977b 0x6b2133c26716d1 0x151c38d4b6996fe 0x1aa425e86a71412) (w 0x17fc2b545479762 0x1bfc32e4bc188ea 0xcf45d84bc38ade 0x48449f4bc5887a)) (q (w 0x2f262e18a82978f 0xfd44ee4bcb8242 0x2f0453b81a4979b 0x2f4619f843c979f) (w 0x157c3e681110349 0x29a443c845111de 0x59410d85ff1782 0x34410a4bd38102))) (q (q (w 0x171c30c84bf03be 0xfcc2af85610ba6 0xe1c133803905c6 0x10f210ac013158a) (w 0x8b4487826786aa 0x21bc47287cf034a 0x294439385c30aa2 0x3d2562c12107ea)) (q (w 0x2045624bd5818e 0x287429983f312aa 0x6440cb870b042a 0x10a41d183a502b2) (w 0x8561b28a0d1496 0x23942ff887b0ad9 0x170c090855110de 0xfcc52889550e4e))))))) (q (q (q (q (q (q (w 0x2b16299816507ea 0x2b125ebc5c30aa1 0x27c410a89730e82 0x71c0e48abe958b) (w 0xc6418d850e97b3 0x171c30c84bf087a 0x44428885610ba6 0x1f3442781a50942)) (q (w 0x29a443c845111de 0x1a1423a8bc117a6 0x17fc10d81650102 0x12ac55e8b188637) (w 0xc6a534c09d0136 0x255421383a50e16 0x2b1450e83f31762 0x2834525821512e6))) (q (q (w 0x270c1b28a4513e2 0xef41ea89db0792 0xc6e2138bb0842b 0x289c3a58abd874a) (w 0x270c4ed8365042a 0xf541e48a4b13e2 0x1d2455e4215877a 0x27c44e189db06ca)) (q (w 0xb7c2184ac59496 0x1c0cf4b1985ba 0x2c9c251419f8012 0x229658588a4964f) (w 0x852585c6050af5 0xef41ea83c9158a 0x10f418a8bb0842b 0x2f4e18e8bb0958b)))) (q (q (q (w 0x15ea5edc5871769 0x16025eec5430c02 0x2aa42a94bdf8a8a 0x2b42554c72b08ae) (w 0x199c3754be1832a 0x292c5e946678dce 0xf541e489c317a7 0x2f9618a843c97c7)) (q (w 0x2b164f88a4b1589 0xf244f889c317c6 0x2f2a10ac21507aa 0xc7421e4bcb8e4e) (w 0x2ec25f3c31517c7 0xb9a5f4c3f5149e 0x193a1f3c3e707ee 0x2e140d24beb88a2))) (q (q (w 0x2fb63958552970b 0x15ba5f7c9e91682 0x276a5f8c6631546 0x15ba5f9c3bd07aa) (w 0x22ba42ac8551542 0x18c1d44aa191ca 0x2dc424f4bf580c2 0x1984152864097ef)) (q (w 0x1b143638abe854b 0xd945258abc97f3 0x2ec255ec3d517e6 0x2ff614a8bfb9496) (w 0x2b125ffc6ff0cc1 0xa845fe829d084e 0xf545f9836517ea 0xe8a55ec215157a))))) (q (q (q (q (w 0x112c24680630636 0x1842464ac59496 0x2af43a4874b158a 0x8545f9844b07aa) (w 0x215642a849e842b 0xf541e482151385 0x2af6533849e842b 0x21562998b4110a9)) (q (w 0x27c2562c6330cdd 0x6fa10ac3d5042a 0xc7414e8bf380aa 0x15ba5fec3a9074e) (w 0x1d0423a8a831532 0xac1c34c018a66 0x2f42601c1450382 0x22cc3304c05884a))) (q (q (w 0x301e4408701112a 0x2b8e09685c315c5 0x302621e842707cd 0x302e604833f07cd) (w 0x10f4606c33f1761 0x15bc6038bae981f 0xfc42124baf8e82 0x30460e485a0980f)) (q (w 0x19025a9cb530ecd 0x1abc1268767114a 0x2b6c31f48a58e4a 0x304e0e481ea95b7) (w 0x21ba458c8c71161 0x2d6c2a94aa19542 0x14843144c158a66 0x30663038628982f)))) (q (q (q (w 0x306e29086050c51 0x180460ec5cb0c49 0xb9c21183a4983f 0x308619f834b053a) (w 0x18a437385090da9 0x2ec05e88249847 0x80410281c7038a 0x144431540bd843a)) (q (w 0x28a42ff8974984b 0x21cc4108ae2984f 0x154014809295c7 0x30a60df81bb0752) (w 0x6ea615c8c7114d 0x101a616c1bf0052 0x295a203c38707b6 0x30be0df81bb026e))) (q (q (w 0xfc45d8842517c9 0xcf406383289863 0xfc45d88c31084a 0x1c0441183809863) (w 0x229c43a8b3f112a 0x170c09688c70a9a 0x21d6128845715c6 0x15ba453c2950749)) (q (w 0x1e0449a4c3397fe 0xf2c48d83f5186b 0x29944684c379266 0x30ee2c38ba89873) (w 0x160c0848bf50025 0x114432145838afe 0x85461b891e987b 0x30de5748550842b)))))) (q (q (q (q (q (w 0x2ec45f487811495 0x310621e8315187f 0x310e38e8721143d 0x1c641b4839b0abd) (w 0xe7c02f829a8737 0x1e045f4439f863a 0x310418e8bd3188b 0xfd43c08a2897a7)) (q (w 0x311e2c58c41944e 0xfd4624c781143d 0x31162138c449897 0x311c2998c4b1439) (w 0x109c5fd4c478b1a 0x21e2626cc4517f7 0x115c2b78643176e 0x1c7c5dbc62f08ea))) (q (q (w 0xd941d287311896 0x28fa625c3a302b2 0x1e045234c4f8f02 0x2c1c3c08a1098a3) (w 0x31446258c4f04d6 0x312e12383a30d1a 0x9ac3938bb71479 0x29145688a510d0a)) (q (w 0xfd41238c4b143a 0x62c0d88181070e 0xe941d1873102b2 0xd94623858d189a) (w 0x109c2a34c4b97a6 0x312c3a483a50752 0x162c2c68bd306ca 0x312e3478a3c8a8f)))) (q (q (q (w 0x153435584570dc6 0x23bc470886d0ece 0x1c9c3aa8a5910f2 0x294439e85ff0b86) (w 0x313e50e897312aa 0xefc628c78113b9 0xb9c2128325189e 0x292c1df89d8989f)) (q (w 0x31563c08bcc98a7 0x315217ac31705e9 0x15c3394c55877e 0x31661fa8a5098af) (w 0xfcc1f2843b189d 0x10944b9817707ea 0x163462a89db07e2 0x314c6074c5b98a6))) (q (q (w 0x316e623854718b6 0x25ca62ec64d1479 0x102c5d78177180e 0x11d4342827b181e) (w 0x316c62a8a4513b6 0x3104623854718a6 0x5242af45478b16 0x1e041fa8a10980f)) (q (w 0x300c62283a3160e 0xefc62c4c0f86ca 0x2a6452c4c41979a 0x17fc623ca83188b) (w 0x316e4aa85c30e4e 0x25cc51387450222 0x5141c18a8715fe 0x6fc58081c102b2))))) (q (q (q (q (w 0x151c4ed8a0d06e2 0x233c08c8798950f 0x12ac5ec885f03d6 0x1abc35680bf0176) (w 0x1efc3f0876701d2 0x165442988d511ce 0x144429385e5093a 0x11bc2bc86290c4a)) (q (w 0x152410e87250ec6 0xe1a05dc4570b86 0x1d1c33b47998e2e 0x2d5c3aa86970176) (w 0xcfc21e839f064a 0x26345058a490ec6 0x2ee1828955147a 0x287242fc53d180d))) (q (q (w 0x6244b9885f0176 0x2ec41f883f300ce 0x2ec60281a08177 0xb4487868b0f32) (w 0x2400a802b0112 0x28f402981af0542 0x1b0205dcbb107e2 0x2c06373862b09c6)) (q (w 0x2c04602c52d0125 0x2ec19f843d064a 0x1d8c15083f11762 0x168c2f240bb80a6) (w 0x1ad436e86290c56 0x1e64327864d0736 0xe6e015802d1806 0x3cc37384e7016d)))) (q (q (q (w 0xc8c19280930a5a 0x12603c33f087a 0x26c5ec47a18f42 0x317e10e81eb03de) (w 0xfc45d8839b180d 0x6bc02980bb07e6 0x28343b18c530542 0x18042be40bb950e)) (q (w 0x289c5938a8298c3 0x148429384bf18c2 0x1b9a631ca0d0a22 0x319619f843d064a) (w 0x168c2f284e31762 0x115c63186290c56 0x28f43458c63947a 0x25542e187270ec6))) (q (q (w 0x149c35a8c6498cf 0x318430284be98d3 0x5dc6224c6b8afa 0x31ac5138a830bfe) (w 0x10944b9873f18d2 0xfc45d8833f087a 0x1d1c3394c45941a 0x3112634c6330d1e)) (q (w 0x15c63385c30e4e 0x5241c18a8512aa 0x2ec0dd81110282 0x276c5068c5306e2) (w 0x2ee2a38a8700ce 0x2ea543c07f0945 0x2c1a05dcc410f02 0xd940dd8c419806)))))))) (q (q (q (q (q (q (q (w 0x1545fd83a298a7 0x5145428b07037e 0x151c5068c53141a 0x303a629c0bb17f7) (w 0x314a05dc0bb17a6 0x2ec62c4bd38f02 0x10f205dc54717a6 0x1e04527431b8636)) (q (w 0xc6c5e9c3f50a8f 0x2fee5fd80bb0656 0x11bc477884f0939 0x115c1ce8677104e) (w 0x28f434b8511143a 0x1e6442f870d06ae 0xe6c39f8b571602 0xc94015802d1806))) (q (q (w 0x2b445258a0d13b6 0x102c0c481830866 0x704029839f02b2 0x6840048c068737) (w 0xfc41f98bb1084a 0x10f41cd8a4b00a6 0xfc41f283f307ea 0x11d45d7439b8382)) (q (w 0xabc150839a873f 0xcac5fd82a90562 0x1cfc62d439b8176 0x109457f8973144e) (w 0x292c50689db143a 0x4440a2814902b2 0xfc41f98bfb0736 0xe6e05d832b087a)))) (q (q (q (w 0x1c9c02b8c4518c5 0x255450e8ad10b86 0xfcc1fa8a4b13b6 0x4dc0888c2d037e) (w 0xac415781bb0292 0x294405d839b17f6 0xe7c52242af87ea 0x10944b98177189e)) (q (w 0xfcc1f283f10816 0x276c525843d07ea 0x85a1cdca1d0a66 0xe6c5134827818e) (w 0xcac157858d0b16 0x2fec05d82a90562 0x10c205dcbfb18aa 0x1e144f842af87b6))) (q (q (w 0xe1a1cdc0bb0563 0x7941004aff84d6 0x1fa42a9854d03cb 0x21f447788d510da) (w 0x14cc22b856d10f2 0xc841d2487d8e56 0xeac18e83a89603 0x22cc1524bfb86ca)) (q (w 0x220447788951142 0xa96317867f10f2 0xb9a440c5210dd1 0x301e383875f17f6) (w 0x145431585af18bd 0x213c25085110a36 0x15a443c88ef0fba 0xc1421789730bfe))))) (q (q (q (q (w 0x29241ff83ed05ce 0x14cc4c68a0b1496 0x291451384750d0a 0xe8c39887490e96) (w 0x243c4aa80551852 0x504542838300ce 0x6ec0df8c2f0222 0xe6c5288c03160e)) (q (w 0xd9450683710542 0x2ec4f883b713b6 0x146e3c089f28737 0x229a3eec62f0cbd) (w 0x27846204c0f8e92 0xf441df89c706ca 0xeaa620c0bb0736 0x2fec1574c458e92))) (q (q (w 0xa944f442af8756 0xe1a152c6ab0d66 0x1acc3274c4f85f6 0x17fc54f84511682) (w 0xe1458f842f12c2 0x27ac23a811113de 0x1d2c4f2851b153f 0xe8c38487310e92)) (q (w 0x2a144f180551852 0x30bc0dd81bf0292 0x27844e383651882 0xa841cd83d1077e) (w 0x2de424f439b8176 0x27c41df89c696f3 0xf441db89da985f 0x211442143b7985e)))) (q (q (q (w 0xa5420583a49087 0x7a44f5887d0e92 0x2c7c5f7854d176e 0xe1c4a0886d048e) (w 0x27cc43c840111de 0x1e044f48b410ada 0x2c1c4b08aff0bfe 0xd940ac81870362)) (q (w 0x14cc39089ef13c2 0xc7c10b4c2f8e6e 0x2584620c42f0746 0xe8a629c5e70bfe) (w 0x1b9c17a8c55862a 0x172430f84bf0da2 0x15a4152876d0bb2 0x1d244f5847518a6))) (q (q (w 0x2c7c1f68bfb0e0e 0x27bc4f08365070e 0x30bc39b85330e42 0x278c2c589e50d1a) (w 0xe6c1db89f10b1a 0x2ec4f8851b0176 0x314e5fd8b1e854b 0x2a7c1d18293163d)) (q (w 0x27bc62987090e92 0x27943468c2f0e6e 0x27c42c689e30b16 0xa94542839b076e) (w 0x27c428d80bb13c2 0x18bc33042a58176 0x87c43e4a9f88ea 0x17fc20a8955147a)))))) (q (q (q (q (q (w 0x2c1c4b9840115fe 0xd940ac81870362 0x6da0d8c73d141a 0x1b9a617c26f0056) (w 0x30bc359876d0c3e 0x314e1908315185f 0xe8c18b8325185d 0x2c7c5fd870718a6)) (q (w 0xd941508c4f070e 0x289c5288a4b0362 0x30be2c68a1d0b16 0x140c313876b0dcd) (w 0xc94032848709f6 0x1d241d18323062e 0x2a1458f8bfb0526 0x29440d88c2f036a))) (q (q (w 0x163450e8a0d1496 0xedc3c2858b144e 0xe6c15283d10176 0x2fec45182ae80cb) (w 0x6c619b890e8177 0x127a152c741153d 0x19410a42af88ea 0xe6e212843c842b)) (q (w 0x8541e883cf1265 0x1c745e4406580ca 0xf3e2ea855c842b 0xfa4173842717a1) (w 0xf444d7848787f2 0x2a1603283cb1382 0x2a1454fc7811389 0x4a542c3cb00ca)))) (q (q (q (w 0xfa41734c2f80aa 0x15c0094c5387f2 0x1d2c38c836d0b02 0x6fc6168c2e98b7) (w 0x2bc2948b8e985f 0xb9c25f8bbf0126 0x109c02a86010c0a 0xea42c184290846)) (q (w 0x6fc6168c5b074e 0x1d2c2c5818f0376 0x292c2438a508b07 0x270c1e189f1171f) (w 0x2f5a5dfca8500ca 0x317e3978c5b825a 0x318e16e82e30811 0x14cc52c8a9918bd))) (q (q (w 0x5645258c0b12aa 0x61c4b985ff0e7a 0xf0c4f88bbf1386 0x2a6654280651386) (w 0x1b9c211830105cd 0x312c3704bbf887a 0x1d9c15a86ab04a2 0x238639488e11006)) (q (w 0xbe4625c6330cd9 0x29a429c8c1085f3 0x2f420f8bd903da 0x1f843b386af0d5a) (w 0xad440388d511ce 0x23bc12887e5110a 0x19e434788e1147a 0x30841d2827305f2))))) (q (q (q (q (w 0xbdc21d840906d6 0x140c2848bbf0656 0x292415085210c52 0x27c44c68a0b1496) (w 0x8744e187290786 0x1d542ff84eb12aa 0x12fc0328c6314a2 0x17542eb85d30b8e)) (q (w 0xb448785630b5e 0x51c0e080670112 0x5454c8a1d0b1a 0x61c0c58b0712e6) (w 0x2a145068a4b02b2 0x109c62a843c83db 0x199c2968c28856b 0x108c21d82e70602))) (q (q (w 0xdb41d383a917fa 0xad41f3854902ae 0xbe661681bb1496 0x208c05e824f0701) (w 0x215c46a88950fd2 0x1a3c522466790a6 0x11b424e864b08ea 0x156c288852708a2)) (q (w 0x2efa357ca0d0c56 0x1fa629086290a12 0x2740fc83d917f1 0xe0415680eb01d2) (w 0x20d447988230efe 0x199c46a88950f7e 0x1abc522885310ae 0x11b432586790d1e)))) (q (q (q (w 0x184428885270b2a 0x2bac312862b0ab6 0x282c5068a490fd2 0x1ca439e8565131a) (w 0x17fc6298a510eaa 0xf9c4aa8973043a 0x270c1e189f11496 0xbec18081f980ca)) (q (w 0xd5c38b82e705d2 0x102c21484230876 0xe8c1d48aef121e 0x287409c8c2f14ae) (w 0x30b4088806705f2 0x283415081bb037e 0x27c452581ed056a 0x2a1403289c30786))) (q (q (w 0x7dc0fd81ea855b 0x18cc33686c30efe 0x11bc23a8a450d1e 0x1cf42ff8a590ad2) (w 0xdac20441f78a66 0x10a421e83a705ee 0x23c43f081f712e6 0x21c447288d510f6)) (q (w 0x21d45eb8a3d10de 0x2874299812d0b86 0x1ca43aa82ad0b1a 0xf9c629895514a2) (w 0x27c40f682b51496 0x2a1403289c30786 0x7de23a8a4483db 0x157a156c33f18a5))))))) (q (q (q (q (q (q (w 0x199e0e082f9805a 0x2872403c70b028e 0x283458388071532 0x308a41aca8503da) (w 0x10ec1738301180a 0x3414e83a30846 0xad452583e702ae 0x27407548718a92)) (q (w 0x1dfc3308bf90552 0x22543df88f31166 0x1654429885711aa 0x12fc380835b0d5e) (w 0x7e4288852715d6 0x28345248c230fd2 0x29443aa898d1416 0x291423a868518a6))) (q (q (w 0x25544b9821d0bfe 0xf0c4f88a4b07ce 0xbec18080651386 0x108c21d82e705d2) (w 0xe8c487840b0852 0x287409c8c2f14ae 0x292c15082b510e2 0x1cc43858709141a)) (q (w 0x44461681ed0e92 0x20d40df80670376 0x1944e183c313e2 0x316c52840eb950a) (w 0xcfc1f38c5312aa 0x10f443c88ef10da 0x292c0ac83a10ade 0x1d2452284750e62)))) (q (q (q (w 0xe8a0fcc5330e5e 0x25cc13982a98852 0x15a43ba85ff0cc6 0x21bc472887b115e) (w 0x314c4aa8a5118be 0x14cc23a8a4b07ce 0x1a1439881f9056a 0x163450e8749148a)) (q (w 0xf0c4f881ed01d6 0x3ae54280651386 0x27c40758583144d 0x292c50689c30786) (w 0x3ae54280650542 0x6ea0f6c8450fd9 0xefc4d641f9830e 0xec44ed43a19386))) (q (q (w 0xe861d085838796 0x270a075c06501d6 0x24ca2cac91b07aa 0x1654357c3cb0792) (w 0x19603280eb0b2b 0x3ae4ba817713b9 0x193a18dcc0d0635 0x28fa398c76d0e1e)) (q (w 0xda40d047bf88ae 0x16c5d547e986ca 0x1b5635286d48fdb 0x18d2245c44b0915) (w 0x112c2444635889e 0x11ae224846a8913 0x1232236c44908d9 0x1a8c360448d8896))))) (q (q (q (q (w 0x20d62c4885e8d83 0xa02358c69b0d61 0x90414242818482 0xa0e1208282850b) (w 0x11821b1c24306c5 0x110c23f44618882 0x1b2e34e86ca88ff 0x96a318c69f0c61)) (q (w 0xecc531425b847e 0x215e3918aac90a7 0x2952152c67d0549 0x1c8c409485f8e82) (w 0x21be39f8b0c9027 0x2f02438c72d167d 0x1c9c5eb487982ca 0x23563938ae2910b))) (q (q (w 0x2cd2470c3b314dd 0x12ec53a48e78e92 0x28363a08bf091e7 0x2fe252bc73b151d) (w 0x2fec4514a638d3a 0x21d639488749147 0x962534c741176d 0x1e7c0024259847e)) (q (w 0x1e5e3cb80048f3f 0x92002c79d0009 0x1eb4012479d8f4a 0x13e3d8804e804b) (w 0xb6a081c7c30205 0x205417942db901a 0x1e9640b836285e7 0xf621b1c81906c5)))) (q (q (q (w 0x20cc1ec47ad9062 0x1ec642d84aa87b3 0x12aa3e1c85d0955 0x218c255480d90c2) (w 0x12ae43284aa902b 0x18c22d0c8870b41 0x227c31848179136 0x20c644e86309033)) (q (w 0x1c12318c8990c61 0x233438248339196 0x1f9647787e48e0b 0x1eb2027c8ef009d) (w 0x23941ec47ad91de 0x168647285a087b3 0xbca419c8e51065 0x22543e942f3918e))) (q (q (w 0x1fae44a87ea8fa7 0x1f023f1c8450fc5 0x211401247c1908a 0x40e4228102804b) (w 0x18c23d8c8dd0f61 0x237c45c463191ba 0x1e5e46f8796908b 0x1f0a16dc8df05b5)) (q (w 0x233c3fa47c391be 0x1fee46787fa8feb 0x212a423c8cf108d 0x233c40b484b919e) (w 0x164618004902f 0x21a2406c8c31019 0x223c3cf485b911e 0x205644788148f3f)))))) (q (q (q (q (q (w 0x20023dec8390f79 0x20e43f848019072 0x20e650480128fe3 0x4a25ac4b50025) (w 0x1124009444d889a 0x21764bf80128893 0x4a21fc43f0025 0x113c009444b8896)) (q (w 0x12be2578012889f 0x4a25dc4bb0025 0x280c00948619332 0x21964fb801290c7) (w 0x4a434c9e10025 0x27ec00948879422 0x22564e58012911f 0x4a44cca050025))) (q (q (w 0x27fc009489b9246 0x227e4d98012913b 0x4a45cc9050025 0x4425f4013928a) (w 0x2e00584be8023 0x2062007c00f097d 0x91441844bf848a 0x18c612286309033)) (q (w 0xe8a40bc245102d 0x12c4479483191ce 0x231e33e8a689187 0x21a2465c2511775) (w 0x1912466c18b0302 0x2b2c1bd48cf84a2 0xd6c41248dd84a2 0xdf412788df86ba)))) (q (q (q (w 0xac13748e586f2 0x2372473c387189e 0x23763968acf14b6 0x2c007801115a1) (w 0x60456848ef9496 0x5dc1cb48f38316 0x1d243394905881e 0xe5a4a2c28f1247)) (q (w 0xd1c202497f905e 0x1acc3b686eb0ebe 0xed454049998d2a 0x2a9c1be49b3883a) (w 0x98c1b483869397 0x1c8438f8a1693c3 0xbb42658abe93ef 0x27ee32086430d36))) (q (q (w 0x15ac29d84770f35 0x9841c349ff8ada 0x274a502c3651407 0x1a1c50b4a098d0e) (w 0x29a639b8a589423 0x29be38e871f147d 0x112253ac5210c41 0x158c54b8a858a82)) (q (w 0x1c7c39189ba951f 0x2a9e34389ba9533 0x2a02556c687147d 0x10f2571c3591766) (w 0x314c19e8aeb884e 0x2c362288560960f 0x3be18b832301dd 0x2c6e29b85351635))))) (q (q (q (q (w 0x153a59acbb9072d 0x2df42a74b3f8242 0xdf25dbc1ad1757 0x2bd65678aab15ea) (w 0x209613b827d1049 0xd261a4833d05cd 0x16025dcc15d0f35 0x150c2e84bbb8e22)) (q (w 0x1f2a2e8c75d0c16 0xe5a0bec17d000a 0x2f5e0ae8bbf86c2 0xd940cd8429074d) (w 0x2fc64ed89730e96 0xe5a5fcc80911ad 0x1eac2a887030dea 0x69c3e787cd1556))) (q (q (w 0x1c0c1cb4bfd82c6 0x1f1e00287c6980b 0x1982606c4e1016d 0x5442ae4c1184f6) (w 0x183430588ee9843 0x30a6089879e9847 0x2c007801110d1 0x20422b84a2985f)) (q (w 0x2ee60b38bb898b7 0xe5a633c0810355 0xcc2364c6b82c6 0x31be306857c98db) (w 0x31c60c9819915a1 0x15325f0c19d17c1 0x1ac2639c4450882 0x131c45bc7b1116e)))) (q (q (q (w 0x22da63ac69b05da 0x1ec443348b78d36 0xbb617686b090cf 0x2c7a63bc69f0c81) (w 0x198263cc6a50642 0x6544434c7b8e02 0x8fc15b4c7d833a 0x1f1c0994c7f8482)) (q (w 0x1f1e02586608267 0x320603a81250359 0x1d443208c2b11ad 0x320e38f87350c5e) (w 0x32161fa83f312ad 0x236a3e3c0490f8d 0x1d440d58c878faa 0x322e26382ec9913))) (q (q (w 0x1912646c62f0c7d 0x1db2647c4c9099e 0x2042504c918d56 0x31de34d8c769927) (w 0x6b264ac0390891 0x7c15b4c978102 0x3266090894c803f 0x2c008800f10c5)) (q (w 0x326e3a583aa90c7 0x236264ec151110d 0xf5c0e54c9f9692 0xeb21ebc1ff040a) (w 0x27bc6174ca18336 0x130c26387a6985f 0x1a6c34f863e8f4f 0x32429280f28d37))))))))) (q (q (q (q (q (q (q (q (w 0xcb419988109947 0x1b3c14a866e994b 0x2c007888e994f 0x1532654ca250022) (w 0x1e2c4f84cab8a6a 0x2dd42514cad8f0e 0x116c24f4caf8fa2 0x32ce13d82b69963)) (q (w 0x316265ac75d11dd 0x32b462cc7870f06 0x6ac5358794996f 0x13742364cb982c6) (w 0x4f465dc55d0abe 0x1b3c33a4cbd8012 0x330620089f2997f 0x11b2661c00f1929))) (q (q (w 0x157c26e8cc58016 0x20bc45a4cc78aba 0x6ac5358392916b 0x17cc2f58b669993) (w 0x17ce41f84388bd7 0x2dfc0d5483f8572 0xc945d84b7f8572 0xb9a5d8cc31178a)) (q (w 0x2432618c34b067e 0x1d0c6084ccb86aa 0x18d635386349823 0xe4a666c13d0abd) (w 0x1132667c57d02b2 0x31c0794cd18a8a 0x10bc4534cd38682 0x1154356863e914f)))) (q (q (q (w 0x31cc4fa46ad8e4a 0x58c207839699ab 0x335e26f846c881f 0x153266cc46f0935) (w 0xe6266dc8a915ca 0x1e7c5dc8cdd84fe 0x197266fc811101e 0xe1a278c4f109da)) (q (w 0x110424c4ce1848e 0x9c0794ce38886 0x1d0c66f4ce581ea 0x1994282848a99bf) (w 0x140c2bc84888ccb 0x9c05b4ce780c2 0xe8a013c0f301ea 0xc8c06b4ce982b2))) (q (q (w 0x12dc30182130422 0x33b63c089aa99d7 0x1e244d44cef87ea 0x33ce4d3831a99e3) (w 0x33c66798cf11329 0x1db2679c5d50ac5 0x340494cf58d66 0x30b40dd81bf02ae)) (q (w 0xf1c243899499ef 0x269c67889911352 0x26441da89a899e3 0x33e6678899307ea) (w 0x33e44ca8a531351 0x2b942aa4a5399e2 0x33c60c781ba8aab 0x33b267cc4fb0911))))) (q (q (q (q (w 0xfcc49d4a5394a6 0x294e52989a899db 0x122a67dc457093d 0x15fc2c0860500ae) (w 0x162c0c48ab699fb 0x3c0058092956f 0x315a67fc52d0a4e 0x1ebc1c04c5780aa)) (q (w 0x1aac31f4d01848e 0x34160c7857e9a07 0x267a683c0890381 0x2bbc2c04d098f0e) (w 0x2cac0504aef831e 0x342e281848a9657 0x343e2c08d0d8afe 0x29a2688c3f51355))) (q (q (w 0x1a044d14d1382ee 0xe4323826e9347 0x6ec02981c08c8f 0x345e3cc864c9a2b) (w 0x346618f87490539 0x192a68dc0d7042d 0x311a134c6b704d2 0x5dc52c4d1d82ee)) (q (w 0x34865328a589a3f 0x192a5a7c72b169d 0x29942b64d238c66 0x2c061928b009a4b) (w 0x2cfa693c53d0b01 0x11d42b54b3f88ae 0x22de17788b69a53 0x27fc0af81690f41)))) (q (q (q (w 0x1972695cb670956 0x1db2696c56b1546 0x2a8c3304d2f8e26 0x34ce39e8c469a63) (w 0x7aa69ac45715b9 0x161c5634d378386 0x29944568bc29a73 0x2b6e56d85529787)) (q (w 0x349a69dc14b15fd 0x115c2a74d3d833a 0x82610481f29a7f 0x16762cb859d0aa1) (w 0x240a6a0c16b0add 0x1444296849b00fa 0x2342481c4410886 0x10441cb4d438f56))) (q (q (w 0x156c01b855c9a8b 0x35265d581a69a8f 0x31ce2dd872718e5 0x126a6a5c11f034d) (w 0x189a6a6c6270a22 0xfd45074d4f8a22 0x4842de854e9aa3 0x35561fa89b09aa7)) (q (w 0x27e26abcad506f9 0x163454b4b25964a 0x35663c08a0e952f 0x35425fec21b17f9) (w 0x1ebc4294d518f02 0x27f26aec8771ab7 0x1a1c31f4d5f8f0e 0x1aac3598a010e3e)))))) (q (q (q (q (q (w 0x189a6b0c4470882 0x1e244ef4d638a5a 0x44005843e9acb 0x140410b443f8a42) (w 0x4b41be4d678c52 0x35ae3a385809ad3 0x27f26b6c5d51ab1 0x2c962c68589164a)) (q (w 0x16f450783fb1285 0x27f62c589fd18e6 0x179c0db80671a99 0x163c2b7856902b2) (w 0x1104222844313f2 0x23645a488d114ca 0x33542a9811113fa 0x1ce4220844513ea))) (q (q (w 0x110c59288d31556 0x163e4688a65088a 0x10fa4fec589158d 0x35444d8443f8a4e) (w 0x234c3a84ac7876a 0x25fe4bf8882964b 0x22aa639c5230c51 0x140c2c04d4d8f5e)) (q (w 0xecc1cb4d6f8afe 0x157a6b8c35902c6 0x7026b9c55d09ba 0x281c21f4d75811a) (w 0x35de5ba849e887f 0x35c26bcc40b0879 0x1842bf4d7b883a 0x120c2be4d7d8af6)))) (q (q (q (w 0x35fe3f5882c8907 0x192a6c0c1990b09 0x17c2c04d838d66 0x1cbc09385529b0b) (w 0x1db26c3c441088a 0x3626383846d09be 0x33526c5c07d0355 0x21c1664cd58b5e)) (q (w 0x363e34687509b1b 0xe5a66acaab19a9 0x20ca6bfc2011afe 0xd641be4d9186b2) (w 0x26c41f989429b27 0x11142a98d870242 0x1baa6c3c9f50882 0x1a344cb8d6106a2))) (q (q (w 0x240e48187510cf2 0x2aac5ba8c2b11a6 0x23444814d6190e6 0x21fc5328a5b16ea) (w 0x161c4fc8d4110f6 0x11142218d611b0e 0x277c4e483c10e72 0x283a481cd590f12)) (q (w 0x240c38e87231aaa 0x163a481c78913be 0x27d439088d319aa 0x33561da8d548b1f) (w 0x1b8c21e832518a5 0x28044cb86b306a2 0x1d4433c86870d1a 0x1c8439c8a0719aa))))) (q (q (q (q (w 0x35642c6858f13ea 0x272448189211aca 0x1d74007843e8b1f 0x1e0450786b30eda) (w 0x281c31585270a42 0x3094671443f8b1e 0xda42a2810e9207 0x1d42490c183026e)) (q (w 0x277a66ac3bf0d12 0x1ce43a883bb158e 0x23645a48902958f 0x280438f8687158e) (w 0x10fe2c789c9087e 0x163e19d8be3058d 0x277a481c73919a9 0x120a500c7891aa2))) (q (q (w 0x1c843a84483831a 0x2f8e319864c958f 0x111466acd570aa5 0xfec6b24ce38882) (w 0xd64671812d1286 0x26c439189c9076a 0x250e6ac89f51402 0x10fe4a18d6d087d)) (q (w 0x156c4a1c7110ed9 0x282a4d8c4d509b2 0x2b407b443f887e 0x357a4fac52b1393) (w 0x1b8a21fca0b087e 0x194227fc6eb09fe 0x1b443714a01848e 0x3546150869699c7)))) (q (q (q (w 0xae24fec14913f9 0x150c2bf4d5584e6 0x358614782ca9abf 0x10fc50384871ab1) (w 0x179c6a74d599aca 0x35b63a583ac9acb 0x324631f85af1921 0xe9a6c3c3751065)) (q (w 0x35645054d958e32 0x365e2ea855a9ab3 0xe1a6ccc28f0751 0x15c5774d9b8292) (w 0xea2577c74b00aa 0x1d2c5d44d9d8e2e 0x98c09b83869753 0x36861318b229b3f))) (q (q (w 0xab635982ad0dc5 0x21926d1ca7b0731 0x286c007800b0022 0x4dc0a288649b4b) (w 0x15fc2428cd09b4f 0xd0a668c7470afa 0xcec37143438672 0xb326d4c3ef0d9e)) (q (w 0xe926d5c28b0676 0x1d1c2444dad8e92 0x127a6d7c66f0ce2 0x36c61528475054e) (w 0x2afa596c7491659 0x9b26d9c4170836 0x192417d8db58072 0x10044a04db78c96))))))) (q (q (q (q (q (q (w 0x36ee31989449b73 0x1bb637986ed072d 0x36f608d812f0f41 0x2c00780111135) (w 0x4f43d14dbf9262 0xf840ef47a38a82 0xf34391875087c3 0x370e53d83969b83)) (q (w 0x29943d5816b0e8a 0x371e1ed82e69b8b 0x352a6e4c76d0602 0x61c06a4dcb8436) (w 0x1663f683a300b2 0x35601a80290589 0x84246fc8df06f9 0x1a446dd43e187c2))) (q (q (w 0xe64026856e9b77 0x236c468882f14ca 0x90c1bd4dcd82f2 0x2cbc52c4dcf847e) (w 0x1d145408177105a 0x69c64387509ba3 0x231e29988c69ba7 0x11d41528aa30ad5)) (q (w 0x375e0a28afe9bab 0x280a6ecc18f0b01 0x6745604a0382a2 0x376e3c0898c9583) (w 0x26326eec4570c85 0x262c2434ddf8f0e 0x378e3c4898c9bc3 0x26126f2c1451409)))) (q (q (q (w 0x1e044c74de78f0e 0x37ae64381ac9bd3 0x2b126f6c42715c1 0x37844be4ac5852a) (w 0x2bbc0df4def8f12 0x20ac458865e9be3 0x37d638c83869be7 0x21726fbc3f512f9)) (q (w 0x37e6005800f0022 0xe626fbc7891bed 0x37dc4c64dfb82d6 0x37f626f846a9bef) (w 0x37a64c68df71bd1 0x36ba65fc28b197d 0x6b26d7c67109f6 0x14142444df7845a))) (q (q (w 0x21c0db4dff8cde 0x8fc1bd4e018316 0x37fe6ff89449c07 0x37ea702c39912f5) (w 0x25e412182410766 0xed43a84dfb9bd2 0x376c6f7898e9c0f 0x263c67a89869bdf)) (q (w 0x16bc5c34e098ea6 0x1acc319876d0c92 0x1a2434189871312 0x37a44bc872f0cf2) (w 0x382e3d7837a970f 0x2e1c706cac711b6 0x376c4c7823f0796 0x91412188c90ea6))))) (q (q (q (q (w 0x14cc6f489790e5e 0x8fc1218e0c970f 0x38366f489790e5e 0x25f41da8de112f5) (w 0x383e6f48979078e 0x15442d786871c11 0x38266f489790e5e 0x26244c386b31b51)) (q (w 0x4b449c86810d0e 0x383c70686791c12 0x263c4c58b8712ee 0x91412188c91bb6) (w 0x14cc6f489790e5e 0x383c1bd4b87931a 0x8fc1218b871036 0x25e43978ddb131e))) (q (q (w 0x261a5c3c98d1bd2 0x1cbc6e74e098d0e 0x1ebc7078de912f2 0x263c4c68b8710ee) (w 0x1c442b04b879bb6 0x3836396837a9b9f 0x38464148acf06f5 0x26c430486031bf1)) (q (w 0x16342ea862b0c4a 0x5dc4ac8de71316 0x260412182410732 0x26346ed898f170e) (w 0x8fc1218e11122e 0x37a44bc898d0e46 0x189427e862a970f 0x25ec6f7898c9bcf)))) (q (q (q (w 0x1d644194b87970e 0x37ec243897a9bdf 0x263c4c5881b0f56 0x90c1bd8b871bb6) (w 0x25e44c68723047e 0x2e1e6f1897d1bd2 0x2e1a562c7491589 0x376c4c7898d1c1e)) (q (w 0x37ee56a8550970f 0x37e25c3c73d170d 0x63c7024df99316 0x90c120873302b2) (w 0x38164c68b871306 0x25e44c687231c05 0x2632701c2431bd2 0x1a344c64e0f9c1e))) (q (q (w 0x380e5678e029c27 0x380c4024e159052 0x380e0dc806718fe 0x23244ac8531156d) (w 0x1e1c3b9841d130a 0x4441bf88131036 0x90c1208e131c06 0x25e43918245047e)) (q (w 0x25ec39c8e0f1bd2 0x260c3a3898d1bc2 0x140c0084773970e 0x173442e8cd10b02) (w 0x23429e855d1ae6 0x4b40de8981010e 0x24e46bc88130222 0x1dcc4bb835107f6)))))) (q (q (q (q (q (w 0x8fc4c582410e8e 0x2e1c4c18de912f2 0x1dce6f0897b131a 0xd445d28d791025) (w 0x37a44bc823f0482 0x21766f0897b131a 0x256645687770cbd 0x9041bf88131036)) (q (w 0x1c8c122823f0486 0x263439c8de912f2 0x31fc4ac88029027 0x91412081b900ce) (w 0x4444c686830e72 0x6e64c686831026 0x25dc0dc8e151651 0x1ce43b9898910ba))) (q (q (w 0x26341208de112f6 0x6e67078de912f2 0x25f2120c7331319 0x38120dcc1b91bc6) (w 0x90c70781b91c22 0x25e44c68723047e 0x377c4c241b99bd2 0x260c0dc858b048b)) (q (w 0xe423541b9970e 0x1e241fd897c8ee7 0x149c3754813931a 0x1b44173485d8d72) (w 0x148437586e90d76 0x25f4618885d1bf2 0x1d7c4c6898b0f12 0x33d470449598eba)))) (q (q (q (w 0x37046ef898512b2 0x90c1bf8acf11a6 0x24e408f8733047e 0x245c1e687231026) (w 0x26346f489790372 0x261c36682ac92b3 0x37e434086871312 0x25f44ac85d90b92)) (q (w 0x377c4c28dc10f12 0x2b3c469898b0e66 0x204c49c811f06fe 0x1c8c0dc8917079a) (w 0x37a44bc8243131a 0x14b431441b9847e 0x17642e48df8855b 0x9142c586251836))) (q (q (w 0xf3a409cb871306 0x4444c0853d0b0e 0x8fc121837f16e6 0xf343918b871306) (w 0x8fe6f48979131a 0x90e4098917048a 0x90c49ccacf1649 0x204c48b83cd0482)) (q (w 0x37a44bc898d0e46 0x8fa120c1b90cf2 0x26341e687231272 0x19e41228de912f2) (w 0x6e64c687330372 0x176411fc5270c55 0x18143008df90487 0x245c6ef89850b16))))) (q (q (q (q (w 0x260c4c782410372 0x20620dccddb170e 0x111c40b4241888e 0x12fe22384be848b) (w 0x369a223c4470c61 0x1d2445346318292 0x205e39b8ac69027 0x26c240cc71f1205)) (q (w 0x1d2c69e48a789ae 0x245e3a58ac09207 0x32fa49cc6931b55 0x173446149598d26) (w 0x24163a289049187 0x320a467c72d119d 0xee4207467b8cf6 0x25de3a28d40881f))) (q (q (w 0x2a3a4bcc72f15e9 0x1a2c62d497b8292 0x1e9e39587a692fb 0x2f0a4c0c52119fd) (w 0x1d146e649838e82 0x232e39688ca930b 0x36a24c3c7451b45 0x1c2433a49898d26)) (q (w 0xf4452946718ce2 0x19d61b48d9e87a3 0x231a4c5c5411979 0x13143d348c78e56) (w 0x26360828bde8f4f 0x16c62d885b90955 0x18bc128872d0c85 0x6e408e8c288b73)))) (q (q (q (w 0x26c60088cc2931f 0x23e24d1c68d1345 0x361c2a948f98102 0x1d4446e88d2951f) (w 0x234a55bc6870796 0x2b066e083cd12f2 0x1c8c6e083cd1395 0x2bd61ac8e0a9397)) (q (w 0x2bd445584910c85 0x19fc33082b70e5a 0x2bd6317874304f6 0xdfa592c4bf1191) (w 0x2c9c2a64b7384ae 0x2f0e2998457170f 0x9f613e806b056d 0xd3635d834d0dd5))) (q (q (w 0x16bc2a88ad506f1 0x17744a04ad58eda 0x2a8655082a497bf 0x2dd46158db10c85) (w 0x2d3c4368873115a 0x30a6395862f0a66 0x316e3d58a65130d 0x16c263fc4dd0ee5)) (q (w 0x1cbc5a785531b7a 0x57c2b74c838372 0x32f63a084750a76 0x1cb41bf8d4d0c85) (w 0x330e2c88624997f 0x29de0d38a7714b1 0xc2458ecb1d0cbd 0x1d0452243098616)))))))) (q (q (q (q (q (q (q (w 0x11d432e4cff8e6e 0x6a26a0c62f1a7b 0x35e61e08d4d82d6 0x15b2431ca3b10c5) (w 0x1c0ab4d8782be 0x11d42b74d9f801a 0x22d41cc4da38e82 0xe626d3c745054a)) (q (w 0x4c26d4c17106c2 0x4c60dc87930f8a 0x341a3e2c2eb04b5 0x4dc0dd4d07828a) (w 0x30e440b4dab8306 0x16340e04c3994d2 0x373623685609b63 0x376e39b8739139d))) (q (q (w 0x376c4ed8745144d 0x28d43c08a329bb7 0x316662c83f51bbf 0x28d26f0c2890589) (w 0x8d449b4de38f02 0x8ac47d423591fa 0x22e2115c2350442 0x2434007800b0022)) (q (w 0x5c40bc8130846b 0x176c31348b982d6 0x161c6cb4de98a4e 0x232e52d88ca9bf3) (w 0x7cc19182ff1b8d 0x262a6e3c2130422 0x15f24c5c13d13c2 0xe4a701c05300ae)))) (q (q (q (w 0x15b2702c41d02ee 0x2afa704c1650bf2 0x382e0dc85f70bf6 0x2a530c35b14c1) (w 0x1582707c5290a46 0x8940d54e118e2a 0x6e405e4e1382ca 0x2f660dc8bd8817b)) (q (w 0x2392531c1b914c5 0x6e441248e58372 0x27ee0dc89fa904b 0x123c9c1b90f25) (w 0x6e43cb40058372 0x2c6e0dc8b1a8f2f 0x1e6a3d0c1b90f41 0x6e43cf479b8372))) (q (q (w 0x20460dc88108f3f 0x203a2abc1b90aad 0x6e416d480f8372 0x27fe0dc89fe85b7) (w 0x2afa0bec1b902f9 0x6e46524abf8372 0x4ce0dc8132994b 0x337a5dcc1b91771)) (q (w 0x6e46954cdf8372 0x36ce0dc8db29a57 0x36f246fc1b911bd 0x162451341b98372) (w 0xa341664dbd9266 0x4fc5684e15810e 0x1ffc1414135826a 0x1a4c56f4e178f3e))))) (q (q (q (q (w 0x1e7c3ff828095bf 0x386e0ba856c9c33 0x18cc14786910cdd 0x387e24786609c3b) (w 0x1d7c1d4828705cd 0xa02710c7070e26 0x34d2711c80f0ff6 0x5ac53b4d358c5e)) (q (w 0x3c44e4e258e8a 0x389e51880110016 0x1262714c7a10955 0x363a715c51308e2) (w 0x1c0432f4d8f8796 0x234441788ad0732 0x9441bf4e2d91b6 0x381e39c8e069c5f))) (q (q (w 0x38c6166802b058d 0x272a719c59514a5 0x47c4a34e358e66 0x38d471cc1271c6f) (w 0x38f62c5862a9c77 0x18fa71fcb610ce1 0x16ac0ef4bf797ee 0x63c1d3410d821a)) (q (w 0x2ea20efc7190e16 0x122c2be45ab831e 0x11c42b44ba999a2 0x12fa720c7330bf6) (w 0x390e23a84770372 0x29da3e4c7970f91 0x1012722c22502ca 0x4c2723c2dd05c6)))) (q (q (q (w 0x17a45b34e4981f6 0x1cbc6b445e98bda 0x39362298e289c97 0x15826ccc7491b31) (w 0x5ac1cb4e4f82a2 0x39461ac87450766 0x1cf42ff81650ad9 0x395614786769ca7)) (q (w 0x1a3472bc351134d 0x38763a48e1c9cb3 0xaea72dc0570911 0x42441c4e5d84a2) (w 0x36062428d808213 0xae272fc065134d 0x7025fcc75117f2 0xdfa730c1bf020a))) (q (q (w 0xd641d8827b1622 0x398e13d8b289623 0x2dea72bc6831cad 0x1ec6654b7b84f6) (w 0x128c1238bea9997 0x23644058b490576 0x1c8c1e58d8f11b6 0x2fa25f5c6a70d46)) (q (w 0x2fac4e082e50f1a 0x389c525807f0a3a 0x1cd425e84b90966 0xfd44e04beb9496) (w 0x293e38e8723149e 0x36fc732c2230355 0x32a40cd818f12e2 0xe8c24f815908ea)))))) (q (q (q (q (q (w 0x9ec32789d908a2 0xaec15c824704e6 0x23643ea880b1692 0x12e4259875111b6) (w 0x1cd435386a3097a 0x2fac0328a4f00fe 0x8d44d3843b0656 0x12cc25e84b906aa)) (q (w 0x6a25f5ca4b1cae 0xe944ec4dbf824e 0x20e272bc27304f6 0x399e73081bf031a) (w 0x28ea734c7d50351 0x9ec15c4beb97d6 0xd9472b4e6b877e 0x39ac4ec4e578e96))) (q (q (w 0xae412889c11cae 0x269a72bc67f0576 0x9445884ccb9996 0x4440a289d91382) (w 0x6fc0e08e67031e 0x19c66589310b16 0x1c7c4d3867f0656 0x235c3a84b1197d6)) (q (w 0x1945888e571012 0x10ec19587871462 0x32a439d89a70cfe 0x1c7c25984b9097a) (w 0x2b3c5904b1197d6 0x292a72bc251100a 0xb945f44b119622 0x399e3be839285cb)))) (q (q (q (w 0x25c2736cbd31495 0x332c49881871782 0xaec13983a302b2 0x23444058a650566) (w 0x10ec195875111b6 0x1cb4588873b0cfe 0x269c1e58beb04a2 0x36c221dce6d1382)) (q (w 0x1f4c6e54b11828e 0x6a2665c8231783 0x20415d4e6f8102 0x10ee21d8a4a9ce3) (w 0x9ec1d88e570565 0x1cb4128843b13b2 0x19fc1958e6d1382 0x702159c9a717d6))) (q (q (w 0xd44159443b828e 0x9cc23786708567 0x395e0b58c5a97d7 0xe4a739c16b0ad5) (w 0x1e1c5254e758ef2 0xe6438189769cef 0x28c41a88e5e9cf3 0x397e52787510f0e)) (q (w 0x39ee35186a90ed9 0x20e272fce591cbd 0x1ccc72f483986da 0x1fc72e4e5f9496) (w 0x12cc33c868f10c6 0x1282431c4bd0972 0x396403f82b917d6 0x270443186e10a22))))) (q (q (q (q (w 0x8d44d3806505ca 0x1e1c518835506a2 0x1a941958a4b0f02 0x1a8c25e84b90966) (w 0x236c40582b31486 0x8d672f88d91692 0xace3258db50c91 0x15b2259c13f036d)) (q (w 0x194529486382e2 0x39662f2862497d7 0x27ba02fc05f17e5 0x1e245254bf38f12) (w 0x8d473ec9ef1cbf 0x39fe153886e846b 0x25da740c5d70c4d 0x20bc0b58c05980a))) (q (q (w 0x3a0e4688a6511b6 0x351a6fcc53d1bf1 0x3952742c5d50a7a 0x395635386a50e92) (w 0x1582743c1870745 0xd744124c3d987a 0x115c2dc4e8986b6 0x11f40bc8c328b73)) (q (w 0x1ea60bb87a89867 0x22b463dcc7b0729 0x18c6c24e8b905e 0x162c23a8a249b0b) (w 0x30a63428c289d1b 0x8d435186a50dc5 0x3a465328da29d1f 0x254a749c24706f1)))) (q (q (q (w 0x8d421e4e9587e6 0xf1409389789d2f 0x18fc5b884989d33 0x6246168cd096e3) (w 0x38361288e0c9d37 0x28c274ec05d0915 0x8b474a4e9f9cee 0x161c2be4e958356)) (q (w 0x58c51289710c0e 0x3942750c15902d6 0x270474b8a250816 0x175c2b183f30b0e) (w 0x6ac088822d12a6 0x1f544178ea10352 0x28ec4be8a1b11b6 0x128c2288c9308de))) (q (q (w 0x1ccc3a888d91692 0x14445258a4f07aa 0x19e44d389310102 0x1b9c296890d0dc6) (w 0x3a5e11a86a30d4a 0x9cc5c58bd31381 0x3a5c4ec87490cee 0x2d24649846f1d3e)) (q (w 0x1d4446d88d91016 0x28ec4d3808107aa 0x1ccc353868f0d26 0x27bc5258a4f1262) (w 0x1b9c28886e30cf2 0x2e2e11a86a30d4a 0x3a5422b8ea11435 0x236c3ea86951476))))))) (q (q (q (q (q (q (w 0x2d24250846f0946 0x1ccc1e0875111b2 0x1f42888a4b149e 0x19e4373852d121a) (w 0x1a8c35282350dc6 0xadc123864e97a7 0x2f4c4d3869704f6 0x236c4058a430d4e)) (q (w 0x23645a484a308a2 0x293c39983c10ea2 0x243403e85111496 0x1b9c37186790a5a) (w 0x2f4e11a86a30d4a 0x115c50d8df90a8d 0x28942288a4b1d2b 0x2ee44074e9788ea))) (q (q (w 0xcd420b824f1773 0x398c15b83990612 0x1a544d3827b1cd6 0x27041ac8e971476) (w 0x2d2425084a317a6 0x2364417880b115a 0xf043a888db11a2 0x293c3998a070d32)) (q (w 0x290c28886e30cf2 0x14b4486807d1496 0x8d435186a50dce 0x1a5474a8a3a8613) (w 0x1a8c35286e31496 0x9b24d3c451046a 0x193c2af8bd3806a 0x1a8c17085870a7a)))) (q (q (q (w 0xd741be42e18d4e 0x6b4111817d1d2b 0x286c09384590352 0x28944d3869705c2) (w 0x128c23c847508a2 0x1f543d78b490942 0xf346e088db11b2 0x1f41848e6d1382)) (q (w 0x290c74f852d121a 0x293c33c85111716 0x1a8c35286e30dce 0x27bc3998235140e) (w 0x39ca170ca4b1262 0x5740d343098bde 0x243664f84a082bb 0x24c6093845712f1))) (q (q (w 0x19824d3c35d02f9 0xccc15d4a4f904a 0x219c28f4b8b849a 0xdb40c88b9c90cf) (w 0x117c3214b9d8a82 0x17ec2554c9f84a6 0x39ce42184389cdb 0x2b02170ce5f05c1)) (q (w 0x2042514ac1824e 0x203c13c879a9cbf 0x3a7e29d879a9d2f 0x3a860af81690f41) (w 0x122273dc5d51cf5 0x115424c4ea380c2 0x10c0208e789d4b 0x39545214e7982d6))))) (q (q (q (q (w 0x104c20688109487 0x3a9e214843c9cab 0x1e0452582e517e5 0x42467e42e59496) (w 0x6fc61681bb15de 0xb840c7874b0b16 0x2fce01685628213 0x1dfc3d084f50955)) (q (w 0x1bf401184c90b6a 0xdf41bc85510ad2 0x1ebc5558a6511da 0x23444bc817502de) (w 0x205c61c88db11a6 0x281c34c85ff0a66 0x4b452587230e66 0x55c2a28b9a8d33))) (q (q (w 0x1d2c0c78c2d0376 0x25c434c8a250b16 0xfec205842912a6 0x8d435386a9087a) (w 0x286c17082e51382 0x234c70346999cf6 0x292c391837d159e 0x4b417289c106b2)) (q (w 0x1a644ec83fb12a6 0xb944e08e7b1436 0x1a9e0a68b968d33 0x28c473e86990a8d) (w 0x16bc3b646999496 0x15a443d8aab1506 0x1aa629986a30d52 0xb842378e8d1485)))) (q (q (q (w 0x4b42ff86a8940f 0xfec753895312e2 0x292c3918733046a 0x281c170858d1436) (w 0x1aa652589c10a8e 0x19c34a8bc31475 0x34cc0ac81bf0dc6 0x189431485af0a22)) (q (w 0x25c4308812d0bfe 0x39ec75389531436 0x12f425c86a507f6 0xb8439182350d46) (w 0xed44ec86a90aca 0x292c4e083c713de 0x292c2a38beb05ca 0x2bbc41c8d98846b))) (q (q (w 0x63c61681bf0212 0x276411a8a250b16 0x2fac17289c1076a 0x28c41708a4b0d32) (w 0x8d62888b868213 0x3a3a170c52d0dcd 0x6da084c1090cf2 0x39dc08442e591ce)) (q (w 0x12ce04684b28213 0xb1225ccc750c7d 0xb2225ec273048e 0x934408454784e2) (w 0x1ac0b481a88d33 0x16c18f829c8d47 0xb643d288c88d4b 0x222c2e242d98d42)))))) (q (q (q (q (q (w 0x129c2e246a9901a 0xb6634f82d88f4b 0x154a406c45d0a99 0x2aac390883988ae) (w 0x222e40b853311a6 0x30ba4a9cc8513e5 0xfd46dc49718c12 0x27663ac88c89383)) (q (w 0x27be3a484290755 0x222a503caab1071 0x27bc4ba4a1b87aa 0x27be52389dd13e6) (w 0xadc15d83070509 0x289603581a8860f 0x2932518cea10f42 0x13415b4a3b8f02))) (q (q (w 0x292e4e0851a9487 0x1e2450d8b878242 0x2e6e3c08c84972f 0x286e5cb8a1b0242) (w 0x222a5cbc4570d35 0x33b263aca1b14a6 0x1e244ca8c750242 0x17746614a1b9436)) (q (w 0x96c169836298eb 0x166418388c906c7 0x11c469587f90fee 0x1e5c3cf84bf0102) (w 0x5a40af816b1d42 0x132453285690886 0x27b4299845919db 0xdc446d880b08ea)))) (q (q (q (w 0x299439b85690aa2 0x2aac299855311a2 0x30e4390881711a6 0x10dc15d4cfd87aa) (w 0x36e600e80231902 0x5ac00282d919d9 0x15a4221816902be 0x11d46dc8ced94ca)) (q (w 0x1c842a8855319fa 0x236c40587d506e2 0x1cdc2b488d31556 0x205c4688a650a66) (w 0xc1a67ec3d51872 0xb441424db988ea 0xc1c3e2825b0572 0x4843c48a4a84b7))) (q (q (w 0x33f650d8cfd1497 0x2344532873714a9 0x33b273bc8170a66 0x33b6532856908ea) (w 0x10d44a9c78112a5 0x277415489749cf7 0x39f410a8e7a9cfb 0x7401182b704e6)) (q (w 0x15442a983f519da 0x236c40583710e42 0x5ac0ac88d31556 0x14cc39b8c3902ca) (w 0x8561ea881711a2 0x85409083f512a5 0x85650d8cfd086a 0xb6464984ef0955))))) (q (q (q (q (w 0x5ac2208ea1000a 0x132422c856702be 0x2d242a9859d0d46 0x1cdc1b888d111b2) (w 0x1c842a888db0faa 0x205c4698aab0a66 0x1f54737821507aa 0x8561ea881711b6)) (q (w 0x85216cccc11281 0x8540908b9b1496 0x1a8e3c789ec842b 0x1e7c3fc87f704b5) (w 0x114c25549538f2e 0x188e3118a2e9437 0x292e15b87c50571 0x154c2b784910351))) (q (q (w 0x22146884cc18a66 0x1e244ca83f31276 0x205c4698aab0a66 0x265267ec21514a6) (w 0x24ec1f98d118f12 0x85610a8cfd0242 0x27ca67ec3110571 0x1e24084830507de)) (q (w 0x1664464835b1022 0x28c444685c50952 0x1e7c12087d503c6 0x1fe423a83070492) (w 0x5a40af84910f2e 0x132453285690886 0x154c2a88ced02d6 0x236c40588d31556)))) (q (q (q (w 0x14cc61c881711a2 0x34aa518c7210e6e 0x11c451885b30d46 0x1cdc2b484431116) (w 0x154c26488d114ca 0x2aac29987210aa2 0xde2351c81711a6 0x1e244a04a3184a2)) (q (w 0x8bc4f68d2a9cdf 0x15a423884430b6a 0x12440d68e6f0a66 0x15a446d87d50d46) (w 0x13244688a650e6e 0x14cc39085510aa6 0x1a8e40b88d31556 0x1ebc21b8379135d))) (q (q (w 0x320415d881711b6 0x154c351801d0046 0x202c3ea85330e42 0x205c4698aab11b6) (w 0x32063c489ae8d47 0x85471986a3024e 0xc3c07346a38346 0xd6c408832f0572)) (q (w 0x8ec25485991192 0x1dfa051c5c50146 0x1a8416b869d0842 0x28c2da8d2b14c2) (w 0x11c412083070492 0x12440d68475091e 0x202c3ea888b19da 0x23b446d87c10f5e)))))))))) (q (w 0x1e7c21a816502d6 0x1fe43f78ea1111a 0x1e4c3dc8797106e 0x1cdc2b4844302be) (w 0x30e40b488d114ca 0x1c842a885530992 0x205c4698aab0a66 0xa38f02)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979735667294212),(5,1053962173398220933),(7,1053962173398220935),(8,1053962173398220947),(9,702641815212294172),(15,732891937394475107831146151941),(18,130868728892618215167950853),(19,62871669684270893469147278),(39,124824173590529663033212935),(44,7600914342913118437519),(47,118758464233607),(50,15099961385),(81,2152186625605706156659394653157581097917382660),(93,74357571847317936231596180),(94,389300641935207681905832873525591345864708),(106,792726454291046533),(117,9297978755151536250903),(119,860283745827127432),(129,130869245464505973024653331),(132,235),(134,116010960257179),(152,163423802254450952530827460612),(153,207993875794555023565875363844),(154,707149264137011320),(174,84626873656075871068520467),(190,212945636025492529259076435972),(207,963857191877664901),(216,648584321401495593),(220,15089819494550180372486),(232,8191210155471250104470),(239,968389931113570457),(240,66498963570875804693971084),(242,5801001907481576239178095651897365),(246,3547423),(251,126451890970695),(252,972878135497531540),(260,67405731727066671241920652),(266,54710091988563471920439321),(277,711654512695975969),(282,517493999107394924385952890888),(287,123709823844557),(288,222108194734179),(289,139103322177741),(290,218259904036963),(300,28317776298905680239081928889019472716925268705284),(301,27041058897632974585024688894688022616954728660996),(307,12953567377),(308,1044961022799421613),(318,732891939128536606404528775175),(320,10846928735012546469894),(321,10847144907794660253702),(322,10847144912193109417990),(338,1612345298226176038),(340,869295344537821334),(342,123709958062225),(343,12101532543345400250376),(344,12885926008),(345,71335183677961894102401192),(346,106115154436246),(364,864790642579472412),(365,1769972931565568044),(368,1071986468787191953),(370,68915450241121648733503636),(374,1639378441399271473),(377,15680218877804174147596),(378,1053947328648847525),(380,7969952822021810364549),(387,49187399129987718734583325122975825926),(388,12618009843414642122777),(397,128655813959861),(417,1053948428160475305),(420,1053948428160475281),(422,1139538263033618577),(433,8194816467083355486296141260275716),(444,1387139475112755220),(449,689132664657707060),(457,11437260579666835849238),(461,1053948427489345695),(463,257522661221316971963724644374),(464,100067638190121),(465,104465886920854),(469,1107989974220185750),(475,105565330546729),(487,9335065929974743187604),(488,92367097438265),(491,47525620721578901624694724067850338318),(492,15385134030717125541914),(496,549711270947250233615007760526),(499,128655813886109),(503,139103925813405),(510,128655008579741),(515,76169411045732989051043988),(519,93696104744499372198453273),(530,1053948428495978655),(541,972894627769155717),(543,1491011),(547,213861857525859),(548,108311694327940),(549,109411205955716),(550,116008275722372),(551,124804368744580),(560,11953940565911115702276),(565,116561924366468),(566,125358017388676),(575,12027736550504854511622),(577,8191327264457945718919),(579,139103925969079),(580,117661570228358),(581,126457663250566),(582,126458200121478),(597,15053020595190753755202),(599,112709740839044),(601,761194658957279365),(602,113809252466820),(604,3969701444668359264244805556172129060753260593),(605,120406322233476),(606,792726452276879397),(607,224307217989731),(632,108203214755541699263078479),(639,129757943029936),(653,138551350992960),(675,4706083583113257583045430704406660),(679,1531274456545656852),(682,129661574212671980068962324),(683,1842030525603495980),(693,1540282755446259734),(696,1860038328989564950),(702,999917878962077846),(705,100059383767081),(711,1044941228167471268),(714,98966247514153),(718,12544308439912179998740),(719,12986944727088527310875),(720,126035018123768025208995866),(725,8191327264458348617881),(728,123314344747336099095494722),(732,107598235332395620796637225),(744,1139531116677685405),(756,119687567288493311217205314),(757,14610298741271156064322),(761,10957658747847871692832),(785,8191345279406277746784),(792,815235655193903188),(794,15436906723),(803,1049447026616762533),(818,131407277514886),(819,7969952822022145998981),(824,1071984270166769830),(826,1031423831812808851),(829,4464598511229094789156),(844,122105418945716624359235621),(845,13134604256868827963460),(849,31904879643264319550892847820741877785),(850,126455112851599),(851,8449599696438547423365),(852,2515281263158786803703400460992540),(854,13134644787616005505101),(855,83566709350441),(856,1639378441399271468),(863,9335097462319832473764),(864,1135037413527748780),(869,1648378493358686254),(874,131407076245678),(886,11437508280944943357974),(898,130568490055422470280331314),(920,9335115476717939490980),(953,116561924366501),(969,1751936540138848260),(970,11437233557518174904345),(971,1769950938648330244),(972,124806717800596),(973,1787965337157812228),(974,124521868339641412000743429),(975,1823994134176776196),(976,1842008532686258180),(977,959366236768223379),(978,105181121531399714988720156),(979,15385052987366054699085),(980,31133308234806516242522143),(981,3383607),(982,15237560078127449128986),(983,3547445),(984,14352044320389790793794),(985,124825944559043676800860182),(990,3350799),(991,1135032458745126981),(992,3547409),(993,14499618272979467206722),(994,10773348927599706152964),(995,108203214755541699262603271),(996,163424406791147737239764647940),(1001,3514649),(1002,3547417),(1003,3186971),(1006,108203214782563847118823462),(1007,3416349),(1009,3547421),(1010,3383583),(1012,7896021713497137275014),(1013,3514655),(1014,113260906021007),(1016,3350817),(1018,3252517),(1021,3252519),(1022,3285287),(1024,3350823),(1027,1112507869511753861),(1028,3481897),(1029,3547433),(1030,102762974766782726070222925),(1031,1783483730447679532),(1032,1819512527466643500),(1033,1040432131183337631),(1034,14942340130748496445506),(1035,13872496536164938457144),(1036,1693419987123232809),(1038,2531609),(1039,3449141),(1042,2150190453584585897409895756611588),(1043,8191210148874180280465),(1047,3547447),(1048,8634116662475879710870),(1049,126035018231867610875183154),(1050,968391031027835033),(1052,12544308443210312204308),(1055,2109531549725297279084583350173704),(1057,3547457),(1058,3219821),(1059,3252549),(1061,3252551),(1065,1387155418165714969),(1066,37886892394699288051255937605963005960),(1067,11363739315200122454036),(1069,3318097),(1070,1139538264174731440),(1071,1540287703718486098),(1072,756685010740740136),(1073,103367511432038389123571731),(1074,954843394345042004),(1075,262472305868950137102397882384),(1076,864771401797632064),(1079,11437274090465718059046),(1080,13134536697924198768681),(1082,37782658488111102899331101),(1084,1540287703248265241),(1086,19608161693956502602497815978887585814),(1088,1071984269764190384),(1090,12544348966810663755796),(1091,1134987379439861884),(1093,36573843421021260946538516),(1095,963850593599782998),(1098,819735405523927094),(1100,1035908187637710950),(1101,684627416702812184),(1102,1008886589873487968),(1103,810728206269186100),(1105,74357571806784438597238932),(1106,309521885896220999690804895785),(1107,1139529467276435661),(1110,3383655),(1112,3481959),(1114,2941239),(1115,37480722203628425615786021),(1116,215421516141055859897210675204),(1121,139102919524565),(1123,3800484190580992409622),(1124,124826092412252981700476978),(1125,8458527408431780868292013197697044),(1126,7084373967159050666048),(1127,107598382910851808959569961),(1130,128150748948012475185659933),(1134,126034354072493372568150057),(1135,419247152002633911266214393359402937663492),(1136,3136194219649335025689),(1137,3416445),(1138,419247152002633911266214393359404347064326),(1139,8412530547011919970441),(1142,3383679),(1143,119860593524856),(1145,824242854582845560),(1148,83572547723273),(1153,7969961830873688367239),(1154,93694961046367352297766943),(1158,1697914239492603912),(1163,968374537145360519),(1168,968373436022988947),(1169,8560329705973257527462),(1176,15385039467769133178905),(1180,127005338443912),(1185,139104060408019),(1186,8560329705973257527465),(1193,27038940068223849971639433251896972408795800059908),(1196,1108012515215138985),(1201,711649014467035166),(1208,68010305583076647376248896),(1211,12617964804669589348377),(1212,15384967400829246414868),(1213,66498890031610683836121220),(1214,12101519022650443505689),(1215,103669742742809814099181590),(1216,8634089656273023074441),(1217,124825649627337670324174870),(1218,113944468601473584639393799),(1219,846844682090599971607034511382),(1220,9335115479467456536733),(1221,972894629648474259),(1222,9076770979995400183955),(1223,14942159953224739758086),(1228,626466878999079603339101806748),(1233,126455112474729),(1235,1744450650321683476025132579864580),(1240,8634058124478226407589),(1241,11437526309087281061919),(1248,139100368142364),(1252,7674768869354344947848),(1253,36574359943347429649358868),(1260,124825944829283296694911026),(1264,1031423831812767891),(1271,623976489227750945065361915934),(1274,923334691171475592),(1275,125358553636981),(1277,3969690553638714945877731433676775144420655140),(1278,990910129817165977),(1279,983027758704023976657954193412),(1280,1062977070777794597),(1281,959366238378991749),(1282,824258248953725061),(1283,15385107030561583153172),(1284,1026920778719633462),(1286,272378244514514778272773226518),(1288,1026937271394050132),(1293,123314344715806503187554370),(1298,84626873593021627793309703),(1304,11363649243757330898964),(1309,16912425067),(1313,732891937947944985687117332487),(1317,49187358565167906968323662714765377540),(1319,32702415023542671729326757736682564768141433520132),(1321,11274756136),(1322,12618104427804520800338),(1323,945894392933638166542572634174),(1324,12618104422856248696854),(1325,3416421),(1326,1265563178176659478),(1327,232759024105024499357919133704),(1328,93091568137789954746392601),(1329,33551491928950896100589612),(1330,3383639),(1331,2810185),(1332,12618117933655130808342),(1333,2547993),(1334,2393477854722759352341153754300436),(1335,138553766912117),(1336,1071984270166614182),(1337,84628017358724685541613588),(1338,1013431976714764495),(1339,2393557092255555536847344857432084),(1340,10367601645863683375126),(1341,1540282755446104086),(1342,9335115471769868869780),(1343,93696104730989123407880214),(1344,93694961032856553415680031),(1345,12544308438262644121620),(1346,959382732328190084),(1347,12101532530699741241361),(1348,93091568007182266614915097),(1349,11363568183911840456729),(1350,981885336094474395),(1351,567647482688692376538747111976438147227685),(1352,1067452076055625780),(1353,139104798736604),(1354,108203214782563847118823494),(1355,8302025742199402438809),(1356,125356406153333),(1357,292182262422703458125880000532),(1358,2531613),(1359,138550545686580),(1360,1535784104560877606),(1361,2941271),(1362,2548021),(1363,1026919679208005684),(1364,107606942200102011332231188),(1365,3416405),(1366,1135032458745421929),(1367,2352987311010934225596850825756684),(1368,968378385771675798),(1369,3449173),(1370,2352987320683521518249789710565388),(1371,36574359997417014665060393),(1372,36573474423088291454156820),(1373,2629943),(1374,1544791851490902024),(1375,262470492037476332793191841836),(1376,36574359943365023043592217),(1377,16912416865),(1378,8781695141208258961583),(1379,13872496543862660702264),(1380,855784545856962695),(1381,107598678058756988312379428),(1382,9335025395928627650708),(1383,3416373),(1384,80273342496888),(1385,10367592617771425742868),(1386,42041906553441637925973017582591311892),(1387,103065206019002957306298388),(1388,2352969988615760595349256127414292),(1389,2353026940507877405000005461770260),(1390,2353017036080758018233946767392788),(1391,1071983718196240553),(1392,855784546259771542),(1393,287228385538433338920390615060),(1394,3514709),(1395,210474592166826171374978236436),(1396,3088725),(1397,106115154444463),(1398,8302007728899599098006),(1399,7969961814377993674887),(1400,9335065933273479381197),(1401,1139541563179573424),(1402,7261835529744121306507266079662116),(1403,123158188204128),(1404,12953567401),(1405,1139538263033618601),(1406,105563317805080),(1407,1031423832416747653),(1408,1108016912255041711),(1409,968358042658701342),(1410,968374537145335958),(1411,1139539361538695313),(1412,3121461),(1413,74357239914028594649227462),(1414,990909030103941189),(1415,2531625),(1416,1013427024415490181),(1417,9076816018191838306482),(1418,35062427851553545898213396),(1419,11363716812595349856276),(1420,105565935476894),(1421,262468981064678267941168398340),(1422,59489240650539215899052608955766726694),(1423,139103925870766),(1424,11363716797751875772452),(1425,100617461989524),(1426,8377645362256788207715756328763442),(1427,1535784652907249672),(1428,93696104730989123407880230),(1429,2150158270771006118234128973406212),(1430,9224412492627606724791),(1431,3514711),(1432,2810167),(1433,732891939054749636707565772838),(1434,3969954615081898847656069439618632353927430166),(1435,9335106470615713112221),(1436,12544308442110800461844),(1437,9335160511064878760114),(1438,12544222866021097578525),(1439,12544240884268098887705),(1440,1026926273861558336),(1441,12617996332616766767159),(1442,1400671166997774358),(1443,215426352397754669868924583958),(1444,3514697),(1445,130857454403693),(1446,1053948427489239197),(1447,1531279404817883218),(1448,810733700538114069),(1449,12581242475301330321500),(1450,15347943288499343622152),(1451,76171108339870595208839340),(1452,12101519014403300991001),(1453,1026919676791791668),(1454,1026920776303419446),(1455,130870057148278909912268808),(1456,8634116660276118233255),(1457,11437274089915626602521),(1458,12101532525202183102489),(1459,14610298737421724516418),(1460,10957618198956470337544),(1461,75566055071195379098968221),(1462,10330793705214771929108),(1463,11400340056725499576328),(1464,287234733948715503539704086596),(1465,762606126775057607192802918405),(1466,3481929),(1467,12138209819673881657352),(1468,287233524321834030322677874696),(1469,767553956484439344097144332313),(1470,2793753),(1471,2109509262572796326225276819390472),(1472,130869356172006858332340249),(1473,2352987320683521464206593913700372),(1474,2352987320683521356116354364768264),(1475,58035117607839171694764053),(1476,8560320698775009263749),(1477,732891939054790170753278222344),(1478,10367606128570307854356),(1479,106115154018424),(1480,10367484518184618508308),(1481,1107989974219931699),(1482,936843839980814476),(1483,13134604256868827963477),(1484,89464237146016167200342041),(1485,106115019776028),(1486,959367336615452819),(1487,8523260544995784310824),(1488,3579060210201176481821),(1489,936841641494454414),(1490,118757524684821),(1491,130870573684138420438614038),(1492,67103352950438941372235908),(1493,1265562078530797588),(1494,12618253054838091432006),(1495,2109625640725028670359478737354774),(1496,1053948427824783505),(1497,11474397262193998839828),(1498,972895731307806868),(1499,227806659411186194648897060872),(1500,2150098843603716468584700197396484),(1501,9261373529272213880982),(1502,130857454641328),(1503,93696104730989123407626259),(1504,129659360427713059084247062),(1505,287233524912174886024647409672),(1506,1053948428428943505),(1507,6715317451105014849557),(1508,102763306875727298473205780),(1509,12544348967910376710169),(1510,869294795788353590),(1511,255041943410096200865001144328),(1512,12953567407),(1513,810742502202318997),(1514,7674638264415529607304),(1515,93696104730989123407650835),(1516,2150128559605231334346751075393563),(1517,1013428127954141332),(1518,9076811514592278274246),(1519,9335065932722111774748),(1520,968374535333118072),(1521,1044962122512498852),(1522,106115624198311),(1523,12953444519),(1524,106115020210300),(1525,15100870713),(1526,12544240880419607183380),(1527,102767107247278954608328724),(1528,7932969245937045520414),(1529,8117540287059636330629),(1530,1107994922022486151),(1531,287234733948715503539032981512),(1532,2454463750953809414862041415729160),(1533,1107986125795221654),(1534,19275672131033363205785930285594124308),(1535,108203214755541698256355366),(1536,35062649212482430412439572),(1537,972877037260972165),(1538,56830784658962431575218962821877538838),(1539,76473819410093227761827990),(1540,1053948427959140509),(1541,128655813959837),(1542,887303695062114436),(1543,1040435979809603759),(1544,108202698242201285109932073),(1545,85837127803393394319007764),(1546,841868142127126952721036771348),(1547,123709958062287),(1548,1013428677844271263),(1549,123709555400911),(1550,1013431976647655581),(1551,1013430327178879133),(1552,8117540287063797440645),(1553,1004420928095117432),(1554,123709823844433),(1555,1135024764445753439),(1556,31133566511758590756814889),(1557,3481957),(1558,118757524684933),(1559,981897982156210240),(1560,128655813984433),(1561,7261949424761318277198633268199431),(1562,138548666638360),(1563,13909367499717016698900),(1564,36573843389496063554945046),(1565,9076811516241478590614),(1566,59155108469967490513573168272642949156),(1567,12953493678),(1568,999899734335545494),(1569,138552693170293),(1570,1040435979809628310),(1571,292188911588520833979833827348),(1572,138552693170260),(1573,9076870068535266418886),(1574,106115691372725),(1575,99517749108884),(1576,138550679904310),(1577,139103925969070),(1578,855784546394038422),(1579,9076843046387410083975),(1580,15033966773),(1581,124825059254940277282226198),(1582,8560307171480164040804),(1583,12544348966810663952413),(1584,8302021240249378193558),(1585,138550546129052),(1586,129756332302511),(1587,10330428905398617710614),(1588,1040457422433992870),(1589,767558489956262898957153460249),(1590,125358017388685),(1591,7969961827575153287318),(1592,968361341193584760),(1593,1013431976446255249),(1594,76472860125375243847180440),(1595,13134604256868827963428),(1596,139104261415079),(1597,59489240650537402473281080076882337830),(1598,9298127387684947132540),(1599,121510263562405),(1600,105565196853300),(1601,462801633332184016474644802299873380966406),(1602,106115019800604),(1603,3088665),(1604,2454463750953809414853244248834056),(1605,1639378441399312433),(1606,107598678076773038438522948),(1607,107598678058756989990314020),(1608,7221164292122016912313637610954820),(1609,12101532530699875459097),(1610,108312969494662),(1611,10330428905398617710612),(1612,8412417914134711181333),(1613,968378385771700374),(1614,76170185763930494244798588),(1615,881448370657337264749968433157),(1616,74356870862035935812698271),(1617,932341890560434316),(1618,14905446628855839596585),(1619,9076843046387410460847),(1620,981902380337037398),(1621,12544308438262912557124),(1622,1572961),(1623,1265568675265019912),(1624,12101532542244747280389),(1625,732891939128536614101445804040),(1626,1139548708260118648),(1627,1482849),(1628,16926990787607296603267080),(1629,8412688192243149996164),(1630,1540287703248216083),(1631,2109620692288900960889202582781972),(1632,465562775817031554876292828346655239749652),(1633,8302034753247216566424),(1634,8634103167071704154309),(1635,579424855201029313284707827860),(1636,153521491862174761383691993096),(1637,93391585839274183843061782),(1638,7969952822025031950483),(1639,6288096687799387791154188489515046),(1640,8523395679932774531204),(1641,936844940431990924),(1642,287227781813447338299469742100),(1643,130307430326404),(1644,1477290084553752584),(1645,13171497736768634634308),(1646,767558491468895913001336619015),(1647,28317776302989068642133190450579977017154502541316),(1648,99517748903973),(1649,1062977069301235887),(1650,936845489248256133),(1651,14966907031),(1652,104465886920727),(1653,68010157743384189075587206),(1655,869294245160099880),(1656,972895729294188692),(1657,9335065929974743072916),(1658,139105000005852),(1659,534854176681308411147693768848),(1660,117661771554950),(1661,12101532542245754421256),(1662,732894054785614424002032640008),(1663,15436013655),(1664,15975623525546219421716),(1665,107603142224867673034735684),(1666,74357129233564152391721113),(1667,972877035583185029),(1668,123156577591336),(1669,126458804101254),(1670,609136020532996765652402487430),(1671,74357424381469331744276614),(1672,105564391546920),(1673,103367622112502831582208031),(1674,118757524668551),(1675,8560320682280187363476),(1676,9113515823514512384134),(1677,549707644132965457223742521478),(1678,2393611563733162671962800928317460),(1679,103367511432038389324898335),(1680,15237542081323005026326),(1681,1062977070912282788),(1682,15237542081323005001750),(1683,9076770979996407218326),(1684,1540287703718486038),(1685,465525886210949823445525536671426419040260),(1686,2393596711475411674350242536931350),(1687,139104060407987),(1688,103669742931986839857840166),(1689,35062317171089103640510484),(1690,287233524986002393616418635796),(1691,10478448742388950343700),(1692,1013430876867567764),(1693,1031423832416821381),(1694,108203214782563847118798935),(1695,1531279404817883156),(1696,108203214782563847118823511),(1697,3088695),(1698,93696104744499922289967126),(1699,990910679573217413),(1700,227806659411186194648897077268),(1701,84626873647068672082255894),(1702,84628017358724685071810568),(1703,123709958094929),(1704,128108541542441),(1705,12544222866020157857817),(1706,89466672332408328712167432),(1707,12581201906616571936788),(1708,67),(1709,1950105371587026969),(1710,1535774205868941337),(1711,9076798003793396162710),(1712,8560329682331811217544),(1713,123709958094993),(1714,123709822853201),(1715,68010268680582949835628694),(1716,93091568137788305277599773),(1717,8523368657784919343254),(1718,7932955736241568268438),(1719,9076770979996205965462),(1720,93696104730988573517668377),(1721,972894631594926228),(1722,972870438513442949),(1723,1914087020935282696),(1724,84629271876933285769805832),(1725,11437512780696078508057),(1726,9076798002144061571207),(1727,19608019637851744244579809760379093014),(1728,74357461301979076927676551),(1729,1139538264443338916),(1730,9076770979996205637767),(1731,103367511432038389123325971),(1732,9335165015764084760708),(1733,10330428900450345598993),(1734,8560081976655523029127),(1735,13872496543863465746473),(1736,1032478869355459468289500438581),(1737,11363716797751875772436),(1738,1108001519562055830),(1739,9335065929974743187652),(1740,1040432131183288470),(1741,959366238378950809),(1742,1108010315185176726),(1743,954862087519248519),(1744,1031424932129874068),(1745,1540287703248683030),(1746,981901280825409620),(1747,255046176679719306660401168406),(1748,93696104843579114092019731),(1749,972895729159970963),(1750,1040435979809603750),(1751,71939646596776409890603142),(1752,1013427024415588488),(1753,262470492037476332793527459884),(1754,887308094182588581),(1755,8707908163813707776168),(1756,402943173672822258206073707079871049564166),(1757,1040457421293019305),(1758,977398225181523992),(1759,84627943571747290721992712),(1760,13872496543862660440089),(1761,6937351642940008279125071646613526),(1762,124825059254943575884357657),(1763,579423041885830131666939723924),(1764,9335178529861501706414),(1765,84626873647068122326442006),(1766,68916889244808478203216004),(1767,1130524467044843668),(1768,232759024658453856363122958367),(1769,2454463750953809414853244248834068),(1770,3800484194429417340950),(1771,1031423832416788613),(1772,74356907868128918665355417),(1773,14362787959),(1774,107598678058756990325923876),(1775,16913268832),(1776,6494042136800291520647),(1777,138553498476640),(1778,824258248953766021),(1779,123709823844559),(1780,123709957972125),(1781,13909097250749998596104),(1782,869295345141883030),(1783,126034870648897925869617202),(1784,7969961814377993781383),(1785,93998336402091954316001318),(1786,116010624778388),(1787,84626873538978432130621448),(1788,1139534415213011140),(1789,11400610305692517679124),(1790,130306356584580),(1791,4990047236500344315675665480597638),(1792,824251650810216583),(1793,999917878961578119),(1794,11437373169657520111647),(1795,13872496542763148828725),(1796,103367511418527590241263641),(1797,262472003526792244406432153644),(1798,11363649243757330972713),(1799,8634089656273022886021),(1800,1022438075987951764),(1801,84628017399257631876653064),(1802,8560113505701406646407),(1803,252559716987521837668862312452),(1804,163424407381515613988601249796),(1805,103367511432038389123375111),(1806,1071983720276615337),(1807,886400735277397600363138818086),(1808,76473819410093227157823638),(1809,262460819745340580137078677510),(1810,232759024658426834214059188244),(1811,1008926177124515936),(1812,262470492037476332790507159556),(1813,12101532540046865457220),(1814,7646760607675248525644175455338518),(1815,762606126775057607192803090452),(1816,1044931881915957381),(1817,98967322034233),(1818,4464580469339371806740),(1819,7822122094977765023765),(1820,954848886466486293),(1821,64078824368719076713185305),(1822,1013430876867526809),(1823,589330189420618157237992784041),(1824,1540297598853333071),(1825,247617931981227830882779701269),(1826,2393557092255555577392936045977620),(1827,105565197295772),(1828,163423802254450953630540414980),(1829,11363577186163293044765),(1830,2150158272886700103058918511525892),(1831,8117526774614708363397),(1832,11437373172956055117849),(1833,1540278906819698713),(1834,1819512527936544812),(1835,124825059254940277282226201),(1836,623989790068521253647528067228),(1837,117661570228361),(1838,732891939054749636707565772808),(1839,12101532530699741241369),(1840,118757524660360),(1841,767558491468922935149192454185),(1842,84626873547985631519580168),(1843,93695846625190879177261078),(1844,15975132583156976353288),(1845,732897077100375133605813624840),(1846,123314344738327250707513410),(1848,89464347826477860678565913),(1849,15975173135896869732384),(1850,11437409198454539075606),(1851,36573843430032308626432056),(1852,6937351642939749885092600892956679),(1854,76169447826614099730939934),(1855,767542471467787569887063613449),(1856,1013431976244936861),(1857,933442456142904113722590421017),(1858,9335065929974877429893),(1859,855784545655709849),(1860,2150190453584401461496005454520324),(1861,71952842199210164903807937833893027878),(1864,1860043276791988246),(1865,1387199398697934868),(1866,11363716797751741284371),(1867,17613609726801645310645872814238875652),(1868,15384967400829850394649),(1869,8523395679932774604953),(1870,126457663250575),(1871,14647106653327127003140),(1872,15089828501747556081668),(1873,117661570228375),(1874,12101532542245418934342),(1875,106115154444447)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2677490,get4 s2677490 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2677490 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x39e3c083fb1389 0x28e051812716a2 0xb5e09284590aa5 0x14cc39086a30146) (w 0x38cc40b88d31556 0x12aa051c1a3042a 0x164428884ef0c46 0x15942b38ea11926)) (q (w 0x330422085e70346 0x16bc2ce8a650a92 0x14cc2a885530992 0x234c55588d91692) (w 0x205c46888db0faa 0x85471987210e6e 0x39b2187c0a30346 0x31d454f44218bee))) (q (q (w 0x179c0d185650a92 0xc3c09389b916a2 0xb5a051c0a3042a 0x1c844698aab0a66) (w 0x68c10a8e33102e 0x11c425540a38146 0x28a16bc4431d42 0x9541bc40a38f0e)) (q (w 0x123e0518d10861f 0x16cc49d83fb1355 0x13244d282d70b6a 0x188e01183788953) (w 0x30e42b4848f0952 0x299446d87af0e6e 0x49c2a8855311a2 0x2aac29987211322)))) (q (q (q (w 0x854719881711a6 0x3a82247c0a30346 0x17ec25584a98c46 0x1ebc3ea87371982) (w 0x265c4688a6511b6 0x15442a984c9134a 0x49c247859d0a66 0x234c55580a31322)) (q (w 0x68c10a8e33102e 0xfd43df42158e42 0x188e1fa8a34891f 0x2d9c3f987fb04b5) (w 0xe3c525469d8f62 0x200412d46a39192 0x111e22384bf0fe6 0x111c46485990d39))) (q (q (w 0x1a8a223c9530202 0x1a7625f87f70b32 0x1a8e22c84711c51 0x1c8422c8471088d) (w 0x202c46885330e6e 0x12c264881711b6 0x29942b48e770922 0x14cc39b881711a2)) (q (w 0x1e7c34e44479872 0x14cc22c86a30f42 0x12c0b884750922 0x202c39084470992) (w 0x2344532856911b6 0x30e42998737102e 0x2aac2a885531ab2 0x14cc40b872111a6))))) (q (q (q (q (w 0xfd452644479116 0xfcc4a888850d3b 0x111c4df878913da 0x14cc40b88d31556) (w 0x252c2e18622888f 0x1e0431147ef87e6 0x1e1c4dc862393ce 0x111e223806507a2)) (q (w 0x19ca400c109180d 0x109c17348378532 0x221608483a70846 0x4ac2da85c11c51) (w 0x7a4cbc4711117 0x265c4e0401f8032 0x12c22380fb1ab2 0x205c4688a650ad2))) (q (q (w 0x27b461c85330e6e 0x128a603c7890a36 0x33b64f386270a22 0x3446350869f1191) (w 0x301a719c7f9060d 0x265a5cdc3711736 0x2e6c2e183f5149a 0x3ec53285690096)) (q (w 0x205c61c8c0711a2 0x111c6ac85330e6e 0x1fbc4f34b9b86e2 0x1fbe5cd806507a2) (w 0x2ec3a4847513d5 0x5643c48109138e 0x2e6e39b8a650ad2 0x1532603c6371681)))) (q (q (q (w 0x1c844698aab0922 0x1cdc4688a650ad2 0x1d643514e6d8a66 0xe3c25f84531192) (w 0x115c3e282b704f6 0x2aac2a688db1016 0x1fdc3d0872111a6 0x1cdc2b4804b0f3e)) (q (w 0x39b44f68c390a66 0xe3e40b88d114ca 0x129c3ac86cb0efd 0x153407d86a28f8b) (w 0x35643f788d31556 0x14cc53285690096 0x111c61c881711a2 0x27b4390873706e2))) (q (q (w 0x9d41c887c508a6 0x39b41c782b91cd6 0x23b45cd87a1118a 0x356439b85690096) (w 0x234c555854d0042 0x3ec46d880b0fde 0xdc422381111872 0x234453287210a66)) (q (w 0x146a1c7c789102e 0xcbc4074b9b8f12 0xe3e1fa838e9cdb 0x1efa737c2a31b71) (w 0x39bc52586370f02 0x202c0ac81b700ce 0x234c555854d11b6 0x29942b4804b0e42)))))) (q (q (q (q (q (w 0x14cc39b881711a2 0x2c8c0754e6f9872 0x19c15d82470f02 0x236c4058159036e) (w 0x1f240fa8e6f102e 0x1fdc3cb87f906e2 0x15a40258c350f3e 0x30e4299873714ca)) (q (w 0x2c8e40b88d11ab2 0x1a8c13a83910f89 0x115c22984751496 0x231447688db1016) (w 0x12c3cf87f70f42 0x205c4688a650ad2 0x39be61c85330e6e 0x30e40ac81b700ce))) (q (q (w 0x28ec2998aab0a9a 0x2c8c390881711a6 0x1534010838f186a 0x30e446980fb1556) (w 0x35642998721102e 0xdc42238111042a 0xf44311438f8fde 0xde21c7c38f00ca)) (q (w 0x85457e46238492 0x2bf61c78c808fdf 0x1acc18382470e61 0x14cc5f7849108ea) (w 0x236c405878908a2 0x1c842a885530b5e 0x1e5c3fc88d31556 0x234453285690096)))) (q (q (q (w 0x30e42998737102e 0x39de3c489ec9647 0x1ebc74a8d591645 0x2c8e40b872111b6) (w 0x1a8c16a84170f89 0x924462847504b2 0x5c442b87a104a2 0x236c3d7882f06b2)) (q (w 0x29942b4804b11da 0x132461c873711a2 0x14cc39085510aa6 0x39ee40b88d31556) (w 0x2c8e73b8d591646 0x2c8c746c24f06f1 0x2c8e40b88db0f5e 0x18cc3478b370ce5))) (q (q (w 0x2adc4f589e90e92 0x11bc39b872108ea 0x29942b4854b0212 0x1cdc40b88d10a66) (w 0x2cde0968941138e 0x27ac14a86cf0ced 0x11d41f787070e1e 0x17742378b4119ea)) (q (w 0x250459b854d0212 0x234c5558721138e 0x23442998a650ad2 0x1e240968737102e) (w 0x390c4ec4b379646 0x14cc22b84530d46 0x322c15d49d98236 0x232472182510c8a))))) (q (q (q (q (w 0x128c26285c50b32 0x6dc03389d90a9a 0x223409681110a66 0x1c841ac81b9117a) (w 0x236c40581591ab2 0x2d244698a5b1556 0x29942b4804b11b2 0x234473b8c390a66)) (q (w 0x322e57e8737102e 0x2c8c6458b3715ed 0x1fbe3b187ef15fa 0x254e010845712a5) (w 0x222c57ec3fb1279 0x11c423a89530a9a 0x356439081b700ce 0x2aac46d880b02b2))) (q (q (w 0x29942b4804b11a6 0x14cc39b881711a2 0x3ec08889bf1236 0x13d43654b239872) (w 0x1d6c1ca877f04f6 0x2cde16a841706be 0x29942b484911cdd 0x14cc39b881711a2)) (q (w 0x3ec4df8d590042 0x1fbc2238b231872 0x3922591c215071e 0x15a40258d59132e) (w 0x1cdc40b88d114ca 0x30e407d89bf0a66 0x265c0958afc932f 0x1c842238b230a9a)))) (q (q (q (w 0x2aac1c782150a66 0x111e3f7881711a6 0x1a8c1fd85b51225 0x29942b4804b1ab2) (w 0x24bc61c873711a2 0x1c842a885530992 0x205c4698aab0a66 0x1c8446d87af1d2a)) (q (w 0x93c73d4997902e 0x244a591c85715fb 0x265c0968c8b87f6 0xc2c67e4997842a) (w 0xd6c407841f0efe 0x12fc2cc82491192 0x124423a86a3060e 0x236c3d7880b1462))) (q (q (w 0x15442a984c911da 0x1e6c4698aab0e42 0x12c3cb87f90f42 0x205c4688a650ad2) (w 0xc2e61c85330e6e 0x1666084848713ad 0x12c6ac830b0f91 0x205c4688a650ad2)) (q (w 0x3a5461c85330e6e 0x1c8446d87af0617 0x1ebc74688170b32 0x2bf267ec81711b6) (w 0x33f41ac88571a22 0x356429987370e42 0x205c46d87af11a2 0xaec176867a95fb))))))) (q (q (q (q (q (q (w 0x11740db8067060e 0x22f440b88db1016 0x205c469825111ba 0x121c4e942ed8ec6) (w 0x1c844ec4cfd8212 0x1c1c4424e498e6e 0x24fc3598cf51a5e 0x39be67e83fb07f2)) (q (w 0x392473bc54d0b5e 0x234c555872106ea 0x1fe42cc82ed025a 0x6e408d812f0f2e) (w 0x29942b4804b0222 0x14cc39b881711a2 0x36e22cccc3902b2 0x236c4058e498922))) (q (q (w 0x46c09787970ff2 0x234453285690096 0x30e42998737102e 0x1c8417685991cee) (w 0x4444698aab02b2 0x1e5c3fc81b9025a 0x29942b4804b025e 0x14cc39b881711a2)) (q (w 0x356457e811b1872 0x1c8422b8ab685db 0xd6412482588b33 0x166459b837b04b3) (w 0x231417683591a22 0x2bf4097811b0372 0x8546ac8721132e 0x23b446d87af105e)))) (q (q (q (w 0x234453285690096 0x30e42998737102e 0x2742176c4470fde 0x962223c109090e) (w 0x96659b837b04a2 0x1666176838f153d 0x205c46d87af1d19 0x236c3d787210616)) (q (w 0x2d9a185c8171476 0x128c46484c50eb2 0x11c44ec8e430a9a 0x14cc49a81b700ce) (w 0x4bc08d879b0222 0x9441ba87811ab2 0x2d2455581590e42 0xc2c0258a3b11b2))) (q (q (w 0x234c4688a650ad2 0x1cdc2998c39102e 0x6dc0338db886eb 0x1fe41ba8781126a) (w 0x444097811b0f2e 0x202c0ac8d590616 0x29942b4804b11b6 0x205c4688c390a66)) (q (w 0x1ebc591430b8e6e 0x9621bac81711b6 0xdd409781b9118a 0x28ec185835902e2) (w 0x15a402582ed0b32 0x20bc3d78a6511da 0x205c61c88db11a2 0x356429987370e42))))) (q (q (q (q (w 0xf2c4dc4259842a 0x9661c7825900ca 0x96216cc2d9135d 0x11c43d842598f0e) (w 0xbb626485c51112 0x11c423a88150481 0x24fc1fd89c68617 0x16fc2d98b6686eb)) (q (w 0x166619a8e6c871f 0x1ec651585dd1299 0x254a3f7cbdf13cd 0x1e924a9c4750922) (w 0x216c28f44a5894a 0x4bc12788568f4b 0x265e50d854c90b7 0x115c5a7869b1115))) (q (q (w 0x27a251dc53308e2 0x3a4c3984ab799fa 0x17744a84afd8d66 0x11dc3514b23945e) (w 0x10c52146a388a6 0x12401f82b68087 0x2032021c0430ade 0x2ada521c4ab191e)) (q (w 0x16410b4b3795fa 0x10a40c3852d0a42 0x277451a89750c4e 0x114459b89f3126a) (w 0x1662a885530b5e 0x2cde4b083fb126d 0xdd461781871cdd 0x33d429385210eba)))) (q (q (q (w 0x252a5efcab70c4e 0x244a67ec9e707f6 0x2cdc67e8bdf18ea 0xfec3e3894e966f) (w 0x91c327862d0c66 0x1a8c0dc856f0086 0x1fbc59186b30956 0x15942a48b370f62)) (q (w 0x46c0968d590a66 0x16bc2a6845308a2 0x14cc2b28549166e 0x302c4ab47b1825a) (w 0x4b43d889f313ba 0x17fc2fb85fb00b2 0x29942f385330bde 0x290a02cc109115a))) (q (q (w 0x28c40dc85f70bf6 0x1641288c770086 0x14cc39b87210f12 0x202c12c82151ab2) (w 0x296c55588db0f5e 0x205c4688a6511a6 0x1bc25040598796 0x1ebc3908d928f63)) (q (w 0x28c61e5881711b6 0x9ec731877d0cc5 0x17dc2fd8a1a8efb 0x6e429983591a22) (w 0x1dec5924a439ab2 0x2c8e1cc839704f6 0x131459185670931 0x290c2a685970b8a)))))) (q (q (q (q (q (w 0x2d244698aab105e 0x1c8439b88d111b2 0x28c40dc888d025a 0xd644c288db04b2) (w 0x1641e58533102e 0x28c612c85ef1ab2 0x290e64785970b89 0x290c2a6845d0841)) (q (w 0x94429983591a22 0x35640dc888d025a 0x17a42d8880c8843 0x6e43cd84210bda) (w 0x28c412888570236 0xd6442d8d11130a 0x14cc39b872100b2 0x1ebc46882591ab2))) (q (q (w 0x234c52d8aab11b6 0x1663c083cb102e 0x13cc2fe817b0add 0x6e400284ab0f96) (w 0x46c0978d590a66 0x11dc037849e8843 0x17a613d86628b63 0x15bc6d1849104b5)) (q (w 0x12463d0810104b7 0x12422f6ccc31251 0x12ac3fb87ff08b2 0x29946ac8737102a) (w 0x13242ce88db1016 0x234c55585510aa6 0x12462998721102e 0x8c00e87fd060d)))) (q (q (q (w 0x4040bd87c90f96 0x13e42fe856f0cba 0x356439b849109e6 0x202c4568a650e02) (w 0x234c555855311b6 0x4063908533102e 0x1ec20bdc7f706c5 0x5ec40a84f309de)) (q (w 0x40400180010086 0x15442a9859d0992 0x23644058aab1692 0x1c8440b88db11a6) (w 0x29946ac85330e6e 0x279c1fa89b88007 0x17bc12c4101946a 0x19402c810102f7))) (q (q (w 0xc248c3d106c7 0xe02c8259042a 0x17fc400818712dd 0x16bc35983ff0eda) (w 0x1c844698aab0aa2 0x24bc52689d70a66 0x17f6248881689f3 0x8544df8a3909f2)) (q (w 0x17f227cc05904b2 0xe27c800311a2 0x91c4008e491759 0x1acc1ff8cf50e62) (w 0xfc25044f988a2 0x13ce27984ef0ade 0x1bc52580490add 0x13cc40a87f708ee))))) (q (q (q (q (w 0x1c1c1d344f38002 0x1db421481871a5e 0x26b4548895d135e 0x13e44f445fd9236) (w 0xfd44e344f987ea 0x20543ff85fd09f2 0x2d2426484f30bfe 0x35644688a651a22)) (q (w 0x16742a885af0e6e 0x1c844698aab0aa6 0x205c46c88db1016 0x16c68c44f98a66) (w 0x61c10b8e7d0756 0x27744ba89f30852 0x17fc27c89c5126a 0x16400187890bce))) (q (q (w 0x9642fd821504b2 0x1ffc12d40038922 0x15ba12dc0fb0fee 0x356429987c912a6) (w 0x13cc40a825b0042 0x3564299802108a6 0x1246387864884b7 0x96a27cc1191115)) (q (w 0x27b412d45fd937e 0x1fb22fec5fd07ea 0x85c21e80ed0a02 0x61c0db86270746) (w 0x26b44ae89af0852 0x10a076c9b91236 0x27b427c836519c2 0x3b41fa82d9138e)))) (q (q (q (w 0x1e242fe854d0b5e 0x356429987370e42 0x236c40581110bce 0x234453288d31556) (w 0x17fc40b88d91692 0x291a076c5fb0bee 0x228c3a4825b055e 0x25d40c381b700ce)) (q (w 0x29344e2893513ba 0x17fc2fb85fb01da 0x23644058a651692 0x1cdc40b88db11a2) (w 0x279a076c1090222 0xf44080425b87ea 0x96410a80ed00ca 0x9642f7800300b2))) (q (q (w 0x3b63bd88c88007 0xd842b783970616 0x17ec25587a102e2 0x26fc080c4f308b2) (w 0x202c4178d590e6e 0x2d244688a6511b6 0x154c264859d11b2 0x2aac29987210aa2)) (q (w 0xabe1df881711a6 0x2efa16cc68f0c91 0xd84076830b82e2 0x3b422c87a081db) (w 0xada1e8c5330482 0x36a43d08023003a 0xadc13d83d0856f 0x14cc27988150956)))))))) (q (q (q (q (q (q (q (w 0xf462fd8a651ab2 0xf44280c3f513d9 0x20bc39b82af0f12 0x2d2446888db1016) (w 0x154c264859d11b2 0x2aac29987210aa2 0xabe1df881711a6 0x13241578a4d0201)) (q (w 0x1c842a885530b3a 0x20bc6ac85330e6e 0x234c55588db1016 0x23645a488d114ca) (w 0x128a080c3bf102e 0x18cc16c42af8032 0x26ec4de8a9105b3 0xb9e08482e687a3))) (q (q (w 0x20c2212c1090849 0x42445145fd8212 0x1dee0848b4c8cbb 0xfba3d8c10916ad) (w 0x4241fe43ef8212 0xf9e08483e687fb 0xc6a3e5c1091811 0x42417a431b8212)) (q (w 0xe6e084839a85eb 0x2c7a3fbc10918a5 0x42405d47fd8212 0x20360848bc48177) (w 0xd22005c1090015 0x42400743498212 0x460848010801f 0x3312418c109198d)))) (q (q (q (w 0x4244c0485b8212 0x24be0848bb09147 0x121a4a9c1091861 0x42460544878212) (w 0x26060848b0692df 0xd0a518c1091b91 0x4244c443438212 0x2c1e0848e0e9313)) (q (w 0x26c258fc1091b8d 0x42471f49b18212 0x2d360848b60964b 0x2052084c1091c41) (w 0x1a8c076824108a6 0x356429983d10a02 0x114446d882f11a2 0xefc40b85fb0bee))) (q (q (w 0xaba120c7210e6e 0x1aa445c82af898a 0x1d8c6ac89bf1116 0x270245cc17901f6) (w 0x5e445c85011116 0x356439b856f01f6 0x23645a488d114ca 0x17dc02c81010f12)) (q (w 0x2aac2a682590bf6 0xc1df881711a6 0x1c8429982a10ec6 0x1aa415781309173) (w 0xabe6ac85b109f2 0x17ec2fb88d91692 0x205c4698aab0a9a 0x14043908533077e))))) (q (q (q (q (w 0x1d8c00181010f12 0xa84051825900b2 0xaac15382f296af 0x133c26285570946) (w 0x2c8c13a841709a2 0x3f46d4830b0d52 0x1cdc2808b570232 0x20bc46b88d11ab2)) (q (w 0x1e2446c8b4911b6 0x17ec2fb80590202 0x205c4698aab0a9a 0x14cc3b18003077e) (w 0x96445c85670e42 0x1de418540fd8542 0x153407e89bf055e 0x20bc39b87210a66))) (q (q (w 0x2d244698aab11b6 0x4041df881711b2 0x1d8c05180590006 0xa8412c85fb0bee) (w 0xaae2808a1a81fb 0x356401080fb0f42 0x9042b7817907a2 0x1cdc29980fd08a2)) (q (w 0xefc40b88d114ca 0x1e2402c80030202 0x9642fd85f70ec6 0x1e2415540fd8542) (w 0x30cc15b85fb0bee 0x35644688a65115a 0x3f413d8737105e 0x205c46d880b04b2)))) (q (q (q (w 0xa843b18003077e 0x9044df8a1a8483 0x1644058d59056e 0x20bc12c85fb0bee) (w 0x3f413d8c3311b6 0x205c4688a65115a 0xa843b18003077e 0x14044df42418e6e)) (q (w 0x153400f813109f2 0x9ec6d48c330482 0x4043c485fb01fa 0x96439b87210a66) (w 0x20bc0518d5900b2 0x234c55588db1016 0x205c46888ad14ca 0xa843b18003077e))) (q (q (w 0x3f615082590bde 0x1f22098c2a102f5 0xa07dcd5901f6 0x3b20bdc2a10f02) (w 0x12ac5b387a1048a 0x29342fb85fb09e6 0x1cdc39085330f02 0xa8412c8d5900b2)) (q (w 0x236c405882f01fa 0x23645a488d114ca 0x840bd83bf102e 0x9060bf888681db) (w 0xaba076c45301d9 0x356402c86a90232 0x165c46c8b490146 0x205c4698aab0a9a)))))) (q (q (q (q (q (w 0xa8412c87210a66 0x170464289c4848b 0x1643c089f3048a 0x153409880fd0542) (w 0x205c4698aab01da 0x1c84299817b077e 0x91615082590bf6 0x27b42e183f312a1)) (q (w 0x153412289bf149a 0x205c4698aab01da 0x1c84299817b077e 0x3b607e82a100b2) (w 0x19c0db81591b45 0x30cc3c987f31496 0x29944568da9003e 0x236c468882f1016))) (q (q (w 0x24d41df827b102e 0x44407687810006 0x356402c87370a66 0x7e07e82a10146) (w 0xe8a076c00b113d 0x40400140fd832e 0x16412c801f0f02 0x115c001c7890542)) (q (w 0x1e041508362803f 0x2aac00f854c8203 0x14cc080881711a6 0x106c705401f8e42) (w 0x10c1af8393049a 0x4060bc898504f2 0x39f410b86530d49 0x25d40c3842913de)))) (q (q (q (w 0x5ee1fa893513ba 0x61c122c2b50fed 0x246c4e289ad12ba 0x444172417b82f6) (w 0x205c4698aab0aa6 0x25841b28beb030e 0x26bc48f89c713ce 0x17bc2ff845702f6)) (q (w 0x16405187210a66 0x18dc15082590bce 0x154a0bdc7810006 0x40427c427989f2) (w 0x170424785530203 0x1c8429983f312ae 0x1e0431b8d590e6e 0x202c41783bf003e))) (q (q (w 0x29944698aab11b6 0xc0bd881911a2 0xfd415082590bf6 0x1aa41538c8e8557) (w 0x305415784f91b52 0x14445ad85b10946 0x1c8415589b90c4e 0x28c6ac80590e6e)) (q (w 0x16bc3c086370bce 0x20bc1df801f0b2e 0x234c52d8aab11b6 0x5ec40c88d91692) (w 0x9642fd81310006 0x301c00140a38542 0x40435442ab8146 0x165c3c08d590e6e))))) (q (q (q (q (w 0x202c41783bf003e 0x4c44688a6511b6 0x154c15082590bf6 0x234c55585330556) (w 0x1c84001817b1032 0x4042e089c08203 0x7c05189af13e6 0x7e3c082a100b2)) (q (w 0x16600580111129 0x221a00fc789003d 0x1e7c34c40a38022 0x4400788988203) (w 0x296c5cb41318016 0x28bc5f5881711a6 0x964001801f0bde 0x2462001c7210542))) (q (q (w 0x40a00fc003042a 0x30dc6e04103838a 0x26bc48f817b824e 0xed44c242598e42) (w 0xabe0dc82ab86b2 0xade1a883f10735 0xbce13186951a2d 0x3b6008800f01d9)) (q (w 0x1a5412f86b70c95 0x97c35b865086c7 0x163c61f43d18d2a 0x20bc540448f84c6) (w 0x19c11a44cf91b6 0xf4416786eb08a2 0x11ac04682ce846b 0x26e463a8b5089a3)))) (q (q (q (w 0xfa41a144f38a92 0x2c00888608a03 0x1fdc1a18aea8b2f 0xf8410b46a587d2) (w 0x2472067c185019e 0xaba1f0c9ad024e 0x1a445f142af8a66 0x2c00780a28f93)) (q (w 0x1fce35986508147 0x11dc2b748198d2a 0x2266317864290c3 0x2d44489812d1235) (w 0x21860bc88609173 0x235e1e983bb1239 0x2b223e4c2630f91 0xd1c17349518316))) (q (q (w 0x5ac66049858676 0x372a4f7c7370e42 0x86c6e94a1b82ca 0x1cdc1e68a2f82ca) (w 0x10bc21682e69593 0x14062808ea695d7 0x3ea0bdc72102f5 0xf0461c40fb825e)) (q (w 0x3c0094b2382d6 0x24725abc00b0022 0x2d3c4f44b61978e 0xbce2a6845105e6) (w 0x25045d6c1cf163d 0x29945f785691476 0x21444278aab14b6 0x19d44f48b4119da))))))) (q (q (q (q (q (q (w 0x19c046808710d2 0x1cdc3908533036e 0x1d5c2d04bb19ab2 0x11c435182788b43) (w 0x9e62da87210a66 0xdea081c35d0205 0x36ec523475784aa 0xdb46cc4bbf8f7e)) (q (w 0x165a5e2c86913d6 0x3c02c4597801e 0x2efe5df89dc80b3 0x36625e3c42305cd) (w 0xc341414bdf86ca 0x26440018cee97c7 0x1902603c003132a 0xa3c6d64c098d56))) (q (q (w 0x27be1e089ee9817 0x484618c3f51269 0x4844e04c33990a 0x30ce619891f13e6) (w 0x1f545558a6513dd 0x205c46d88d311a2 0xc6c5e649ef8782 0x30c44f78bcd8f02)) (q (w 0x21a261bc7811866 0xe8c0cb8c538322 0x28143fe8287085e 0x55419d80d498ef) (w 0xa1c21783a3020a 0xa3407e4cc58ffa 0x31dc2008cc481fb 0x27cc4b089ef138e)))) (q (q (q (w 0x15246198c37123e 0x30ce3c085ff180e 0x26b2279c4f31235 0x257427989ef0a02) (w 0x30cc4d7891b138a 0x179c3c38c070aca 0x30c2279c7810bfe 0x13cc3c08bcd1646)) (q (w 0xe8c06a8c5293df 0x3f43fe82870676 0x2f3663b83ff15d6 0xffc3fe8aeb15c1) (w 0x271c6d08bee9863 0x69403382c49867 0xe1410d82870676 0x2aac61989c10ffa))) (q (q (w 0x2964441887b0faa 0x27cc5e6896102ca 0x2c8c4e38b870f02 0x1cdc29989ef123e) (w 0x22e24f7c4f3180e 0x692073c9af01ce 0x296444187d500fa 0x8b4280895d02ca)) (q (w 0x26041fd88ff127a 0x26b40738781138a 0x27bc4d7891b1646 0x39e603873709e6) (w 0x13ce1fa82b7184d 0x265e27c87a1132d 0x1e04279c56509e5 0x6140db49ef980e))))) (q (q (q (q (w 0x5fc5d64b87810e 0x4ac08c8996975b 0x1bac3558644932f 0x2f0c43985111856) (w 0x2f0e390853305e6 0x13e40bc847710a9 0x19c16082471786 0x6dc4f48b41070e)) (q (w 0x35640bf867506d2 0x31dc4e389c10676 0x25843fe87370bf6 0x2f363c089f30bfe) (w 0x5644f58273073d 0x9840db8939058a 0x33b2619c33b011a 0x21cc5e18b750b5e))) (q (q (w 0x2fbc03382c1048e 0x6dc4f48b41070e 0x5fc33a8369179a 0x1de419d8c3310d2) (w 0x2e1c63b89c70ffa 0x17fc4b085e70a66 0x2f363c089f30bde 0x11445a082631031)) (q (w 0xa2419d82c4986f 0x21a404387fd070a 0x27cc5e68137028a 0x39c60389ef0f02) (w 0x2f361a1839a93df 0x2a7c629c3f907d2 0x17fc4f789af12ba 0x109c5e349ef980e)))) (q (q (q (w 0x291c4638a3e978f 0xb1449c824704c6 0x23433a888698ef 0x244410e887d147e) (w 0x3ac63b808f010e 0xe6c205831d12ea 0x2fa41a1831b087a 0xfd464283f107ca)) (q (w 0x39c4f787370f02 0x1e1c4f340eb980e 0x27a4205887c98ef 0x37946d088cd15c2) (w 0xbcc0f28552998b 0x271c0f68aab083a 0x2964662888310f6 0x30dc39b87210a66))) (q (q (w 0x18bc3558bf683cb 0xb044f586e308ea 0x6dc5ef832500ce 0xe1c46689e90746) (w 0xd946f28da1050e 0x27ac23a8a0c919b 0x30cc49c8777071a 0x11dc51d438d811a)) (q (w 0x6dc4f4806710aa 0xe34434817f0cea 0x7a40f28961170e 0x296c17985530232) (w 0x30e452c887b1556 0x356439b87210a66 0x2ec4301897083cb 0xb045e1885d0b5e)))))) (q (q (q (q (q (w 0xda44f48387048e 0x23404388690cea 0x5c40db896100ce 0x7940ac817702f2) (w 0x30dc4c288cd138e 0x27cc1f689c10ffa 0x31dc30987210f02 0x301c07389ef01d6)) (q (w 0x27ac49c87fc83cb 0x21c61b8ab908ea 0x5143c0886913e6 0x3ac0f28111026e) (w 0x39e4f780e7180e 0x9c2075c7871371 0x79616282cd0d2a 0x2a44179c6950dc5))) (q (q (w 0x7a460a438d9376 0xe3431b8b4f10fa 0x5dc689887b1556 0x24f43fb840b064a) (w 0x25741fd843d135a 0x27146298351090e 0x1cdc39085330f02 0x301c4f780e7135e)) (q (w 0x7a6188828281cf 0x127a141c74917f5 0xe3622c85530032 0x1e8231bc4591c99) (w 0x127a42ac117024a 0x299423b856f007e 0x233646c8b4911a2 0x2b824b8caeb1d0d)))) (q (q (q (w 0xc5c16249ef885e 0x2aac1c64a0d8ffa 0xe3646c8b4911a6 0x39a51dc4bf1bdd) (w 0x121c4b040e78f12 0x2adc51f4bb192ea 0x27ac2808a469787 0x1c4c5188b9a97ef)) (q (w 0xa3c6cc82a91d0e 0x1e043c48c4117ee 0x121c51a4c07830e 0x12407d4c1593ce) (w 0x22b44c185530cc6 0x1264428884f1556 0x301c31384750a22 0x1e043ba8bb1182a))) (q (q (w 0x1c8429981a30f12 0x17bc2f380e70e6e 0x17b207dc5af0bfe 0x17b2619c549024e) (w 0x154c55588d31b82 0x14cc2b285491866 0x179c07387370e42 0x19c22f6c5af0bde)) (q (w 0x314c4ee4c338db2 0x1e243c08c37938e 0x17b407d8c7792be 0x1a4c4a240fb8bfe) (w 0x2fdc2f6cd990e2e 0x2bea4a2c46f08ea 0xaa45758b9b0d26 0x33160c3828f1d0e))))) (q (q (q (q (w 0x2e6c173869515f5 0x9cc74382a9085a 0x2fdc6a086631786 0x251424c8511198a) (w 0x1cdc5d881871882 0x1dd43c085ff0bce 0x245428089348553 0x17fc1b882a904b2)) (q (w 0x2dd443688ad02f6 0x39c40b83c710e6 0x153455588d30f02 0x1cdc390853301f6) (w 0x96461b895e84b3 0x234c40b83c70f02 0x14cc07d854d1556 0x3ee2ff80e70e42))) (q (q (w 0x247a12cc111036d 0x2454154c9350a02 0x2ba65748dc0986f 0xf8648e83e10aa6) (w 0x6da662c5210c4d 0x108426284a300ce 0x154c2a68111119a 0x23645558a651692)) (q (w 0x205c0c388d311a2 0x294c00f899312b6 0x1c8429980fb042a 0x17fc07380030e6e) (w 0x74417340fb8bee 0x2bac68d41d195d6 0x128403381b71b3e 0x189c28885210a5a)))) (q (q (q (w 0x2f0c0c38c4107a2 0x2fda10ac187128a 0x108623784751b76 0x23365a085010f7d) (w 0x3a1c21683d105cd 0x1dd4603866304e6 0x1cdc10a884f115a 0x10842f381871882)) (q (w 0x78c3c488cd042b 0x152422b87810d52 0x11442f780e706e2 0x17ec2fb84c90b5e) (w 0x2ec2210c0fb0882 0x301e3c0842d8f12 0x84a210c4210bfe 0x221c1e881cf15d6))) (q (q (w 0x114431385dd0f7e 0x25c20e7ce01030e 0x25341e88819057a 0x23422881cf12ae) (w 0x8544b78b9a839f 0x6ec0e7861f166e 0x1524088812d04b2 0x114407383710aca)) (q (w 0x17fc3c488cd0346 0x115c3c085e70bde 0x2fda0e7c0fb030e 0x25c42fe82730cc6) (w 0x22b40c383d115d6 0x25140e7855110da 0x14cc3c48775119a 0x1e0422887370e42))))))))) (q (q (q (q (q (q (q (q (w 0x301c07d8421030e 0x1e2460a41cf8bfe 0x73e2f781cf0f02 0x31da10ac3510ef5) (w 0x33020e7c5ff039e 0x1cdc39083cd0952 0x1324255854b01ce 0x1f5422085fb0bee)) (q (w 0x234c55588db0f5e 0x1cdc6e088d114ca 0x1e2461b82bd81ce 0x1e040e780fb0bfe) (w 0x24543c482a88843 0x39c210817b0bfe 0x1e040e785330e6e 0x247415e817a8553))) (q (q (w 0x1cdc29981cf0552 0x1fda07dc0fb01ce 0x264c0c389951882 0x256c3c089ab0f12) (w 0x179c2ff80fb003e 0xfec523401f8006 0x3ee147894f13d6 0x25140bdcabd0ad1)) (q (w 0x73e0c381b700ce 0x2e6c4a0898913d5 0x1f142058af90f12 0x191435586b105a2) (w 0x23143ac8833097e 0x11d40dc86a9117a 0x1c84299847708e2 0x30e41b98377025a)))) (q (q (q (w 0x23d443d8a5b01ce 0xaa639b8a59165e 0x166c07080df03fd 0x22343db85c50106) (w 0x46c6ac81b90f2e 0xf5a06fc12f025a 0x22343eb87f1047a 0x8f2070c5c51112)) (q (w 0x147c0ff886b0fe2 0xf407084a70b36 0x127c24c80df00d2 0x1e246ac80030552) (w 0x7b4073812d0236 0x296443f8b751106 0x33d4523403d8e6e 0x11d44198dbb0ea6))) (q (q (w 0x12647218bc308de 0x14cc01e84c5191e 0x35642d787810e42 0x30e41b983770f12) (w 0x2dd443d8a5b01ce 0x7c39b8a5910fe 0x73c5d881a302b2 0x14cc39b801f0222)) (q (w 0xf630987810f12 0x914034c96f12ad 0x5ea070cbc501bf 0x234070817b88ea) (w 0x380401e81b700ce 0x1cdc2998111025a 0x1e243c0801f01ce 0x1d244ac8a30807b))))) (q (q (q (q (w 0x2e6c4f58b190212 0xe8c06f80e18f12 0x2f1207dc78901f6 0x3863c480e112a2) (w 0x9140e7c5ed148d 0x2d9c3cd801501c2 0x5bc07d85c10b6a 0x251423884751762)) (q (w 0x11bc3c48d590b5e 0x29a4070c04b02b2 0x154c55c886d14ca 0x7c3908533007a) (w 0x1e1c60a403d8f02 0x1e0401e80fb8f12 0x27543498670807b 0xc9455c846f08ea))) (q (q (w 0x24fc3fb831d025a 0x271c1a883fb087a 0x277400f80e70f12 0x247a01ec781007a) (w 0x7fe45c893507f6 0x24b211ec371024e 0x37040ac85ed08ea 0x11bc53288d314d2)) (q (w 0x154c55c886d1556 0x1c842998789047a 0x1e0400f80e70e6e 0x14cc01e83e1007a) (w 0x39c1b887370e42 0x253c1fd89ea807b 0x251211ecab71b76 0x9e4081842d030e)))) (q (q (q (w 0x11dc23a8bbf047a 0x152c220853308ae 0x21ec555846f0f12 0x38439b8a591106) (w 0x1a54359849081c3 0x2e6c5f7810399ea 0x121c034423d8f12 0x10f421184088553)) (q (w 0x78c352835107a2 0x115c11e8bc30552 0x21ec555878908a2 0x1cdc29980e10ad2) (w 0x1e0400f80e706e2 0x38601e854b0b5e 0x1e2448f8ae90479 0xaf66458934847b))) (q (q (w 0xf3461c815901bd 0x40c49540df857a 0xb5c2b442bd926a 0xf344688c3914ca) (w 0x37c2da82bd1b82 0x14cc22c8457047a 0x11442d780e70e6e 0x7c07084c90a96)) (q (w 0x24a206fc03d0f02 0x8f66e080e18f0e 0x11442d7810316b9 0x1e0406f89dd007a) (w 0x271c1fd89dc807b 0xaf62f689ea81bf 0xf1c23a81cf048a 0x15a440b815908de)))))) (q (q (q (q (q (w 0x2aac53288d314d2 0x39c39b853310da 0x40a0e7c781003e 0x2f0c1548b9b0fde) (w 0x1144096878908ae 0x184c0e7854d0aa2 0x39c01e87810e42 0x3ee3c080fb0a66)) (q (w 0x11bc4ea86931649 0x21b4532856908ea 0xfa43fb8551064a 0x24fc21e812d07f2) (w 0x1e244e380df06a2 0x1e0401e80fb13ba 0x39c39b87210a66 0x121c4d5401f803e))) (q (q (w 0x264c3c48781132a 0x28ea00fc003003e 0x116422b86370f42 0x1e8426284aa807b) (w 0x2d2431b838d0932 0xe2421f82ab11b2 0xc2c29985fb0bee 0xed43bc83970ace)) (q (w 0x236c417873706b2 0x39c390801f1c0e 0x37c31b854c81bf 0x17dc2fd87790616) (w 0x14cc15583b50e6e 0x234c5558389087e 0x1c8470388db105e 0x1dfa06fc01f01ce)))) (q (q (q (w 0x203a07dcb2903d2 0x12fc20d84170eae 0x1aa43ac883301f6 0x96403384a3098a) (w 0x152c3cd87970ff2 0xc39b812f055e 0x2d2447687af06b2 0x39040ac878111b2)) (q (w 0x234c555827908ea 0xaac4688a651686 0x37c61c81710a66 0x1e1c1c4843f076a) (w 0x1c8470388db105e 0x7fa001c01f01ce 0xf42a9800306e2 0xd6439b8e4108ea))) (q (q (w 0xe2421f85330556 0x1e043c488d31556 0x23445328b431646 0x30e40b887211c0e) (w 0x7c07383b501be 0x15344ec85508007 0x299406f8b430006 0x10fc46988d11556)) (q (w 0xe241ac8e070556 0x1c8429980e7003e 0x1a744f640038e6e 0x26fc00187890f02) (w 0xce41f3401f8006 0x3444468403d8f96 0x293206fc3591c0e 0x2d4a073c781090e))))) (q (q (q (q (w 0x27b207dcc5f0b86 0x275c073c78901ce 0x1c8439b801f01be 0x2b42001c0030a66) (w 0xa9200fc1970322 0x24ca06fcda31546 0x29420e7c9550242 0x221405d41e98f0a)) (q (w 0x28320ffc365189e 0x27455a4279870a 0x552154c5c108ba 0x55608280070316) (w 0xb32157c7fd080d 0x97c35f42d19cb6 0x5fc0c28ad085af 0xdce367866e82ff))) (q (q (w 0x14841c6c5cb11dd 0xf1e31486251bd2 0xf5e291852911dd 0x14cc2a98b7d14e5) (w 0x101e698897687c3 0x1ff2210c52d0c55 0x10b62968ba3018e 0x1aa2248c60911dd)) (q (w 0x12f406f445d88ba 0x14cc49c8a45118e 0x33e437440df8676 0x231c52286cf164a) (w 0x4dc1c382470582 0x2340438ad106d2 0x1ff41f6833b01be 0x182466244a78aca)))) (q (q (q (w 0x12f61ff84a68953 0x5141c28de115a1 0x33aa25fc1b7026e 0xb0442e44c983ae) (w 0x4dc264838711de 0x2340438ad106d2 0x29443fe833b097e 0x10b6528842d0952)) (q (w 0xcec25fc6d10dcd 0x23bc29087fd0ed6 0x10b4264c5c90bb2 0x8bc5c1454b94a2) (w 0x17164998955039e 0x330234ec05515a1 0x20b455587d3165e 0x23456847539052))) (q (q (w 0x192a3abcb87036e 0x85a3acc6b30d2a 0xc543fe47b7862e 0x221a3e2c2cb059e) (w 0x192a3e5c08d010e 0x336c32147d79bfa 0x98c3e248178e56 0x22263958ada8f8b)) (q (w 0x220a466c829072d 0x8bc1f049459cd2 0x37f24a7c1210772 0xde326864b006e) (w 0x25de384870d070e 0x11f623e827f175d 0x9c24ecc2fb0735 0x32442a64a0d800e))))))) (q (q (q (q (q (q (w 0xfec4d74a318e56 0x74c4774a3b927a 0x2a8e3388a4494d3 0x2ade441882f0dd9) (w 0x1d1443084771579 0x2b6e65781aa957b 0x11aa574c5fb0c6d 0xf41584b2384ca)) (q (w 0x295a01ec5c312aa 0x21fc59788b111ea 0x11ec2fd86c50ad2 0x222c31b8888966f) (w 0x18bc253816f02ea 0x1db467a86ab147a 0x10b41ff89731002 0x2f7c67f8a45166e))) (q (q (w 0x37944aa88f30b6a 0x16bc01e8a510802 0x27c201ec0030a66 0x10b600187850636) (w 0x91c3178457102d 0xd946d08387147a 0xa340438278894f 0x129c09b8ad112a2)) (q (w 0x23cc5ef8a450a66 0x10b452880031bca 0x276c4998a33007a 0x1ff201ecd590006) (w 0x29446f288f315c2 0x24cc01e840b085a 0x1f3201ec00313b6 0x1a4c0d28a451d22)))) (q (q (q (w 0x9e616282c700ce 0x2914316874906e5 0x37c69a8add0582 0x91c1318a3d08ae) (w 0x1ff44c2828704f2 0x37e001853307da 0x5640b28c3112e5 0x1cac1318a3c8583)) (q (w 0x261429980df04f2 0xb043fe828707da 0x25540e7822f0006 0xc52881a30802) (w 0xc52883f513e2 0xf400189db085a 0x37e1fa89f0807b 0xc3c18a510f16))) (q (q (w 0x1a54247403d807a 0x21ec5558b4f147a 0x25cc2ff817714b2 0x170c3a28533056e) (w 0x1e144f883f312aa 0x25ca13cc003007a 0x12f40ac81770a96 0x10b60018a51056f)) (q (w 0x1d640468087089d 0x98c33a86950f8a 0x113c2168a3c889f 0x2552216c00314a2) (w 0x115c4a7848f8802 0x33d2253c0030e56 0xb4235870f0bb2 0x1a543e288190eb2))))) (q (q (q (q (w 0x24cc2538a3d04c6 0xc5288549085a 0x294406f80031466 0xf6001803d04f2) (w 0xf213cc5db0719 0x1e0c52880df0f16 0x18fa01ec003007a 0x2d341b940df8eca)) (q (w 0xe36387875f05ce 0xf6001803d1385 0x10b62e485d901d9 0x231c43d8aab151d) (w 0x115c39785331b46 0x38c456844a78c5e 0x36641a3836d1c2a 0x152e147818712e2))) (q (q (w 0x29c4282898505a1 0xa3c6cc85ed06d6 0x19d603681a885a3 0x614120476582d2) (w 0x17ec23d8d2c830b 0x2eb43ab42418e7a 0x1f4c5728cc088f7 0x214c40d882314ca)) (q (w 0xa3c1528a448eaf 0x20740d347c584e6 0xc5414f481986f2 0x6440cb88869117) (w 0x231e3488d608323 0x253e2df85b3157d 0x7a24a8c36d15a1 0x1cbc66a49718006)))) (q (q (q (w 0x2a3e23a8d7694e3 0x189c0e9852111dd 0x27c258fcde9163e 0xeb24b8c00312e2) (w 0x1a5411a4b53885e 0x1ebc1c08639147a 0xd6443b886d1192 0x4b462f85c301f6)) (q (w 0x27644aa89db0602 0x1cbc10a8ea70736 0x17b4522423586a2 0x17b62b4846f08ea) (w 0x21b46998a6502b2 0x25540968c5f0b86 0x2d76397853312de 0x2c9437485211cb5))) (q (q (w 0x196452286931272 0x20cc47a839d0efe 0x220c43d8b2f105e 0x5dc16e832514b2) (w 0x2d744ed843306b2 0x1d5411a89730bfe 0xc29985650e7a 0x10f420583db0e5e)) (q (w 0x1e0c519423586a2 0x25c400182350cb3 0x8d6001803d14a2 0x18244778279047d) (w 0x2e0a1e3c3c70c06 0x69a4b8c5c30436 0x1d4c7284b5d844a 0x2e8e0e981f28ea7)))))) (q (q (q (q (q (w 0x9c25d6c78313cd 0xf9c4ab4bb19c62 0x12cc4a88d98977f 0x254602084a08967) (w 0x2542011c0230aa5 0x11dc43f8b4716ea 0x11742a8495190c2 0x2b3c5558e4b0aa6)) (q (w 0xbb42b7445d8e5e 0x2cbc72585530aa2 0x20a44168acf1556 0xd643978533072e) (w 0x25fe4bf8a5885db 0x368c2378dbb1489 0x29a41094bc38ade 0x25cc0c3847a94d3))) (q (q (w 0x11ee2ee85e70bfe 0x152c5e2c5ff12e5 0x29946d18a450d26 0x14cc22b855310da) (w 0x2b74380838097df 0x11744664bf78e5e 0x14cc2fd85f70822 0x276c6ed83af06b2)) (q (w 0x6cc49c83ee88bb 0x25cc2538b1f148a 0x18946ed85ff0ee2 0x4b44aa85dd08f6) (w 0x8d401e85650222 0xc51985e71266 0x17242ec88ee8367 0xf43978bee8ee3)))) (q (q (q (w 0x11740d980031266 0x1d8c01e85650366 0x6ce0018a0b046a 0x11764f88c531789) (w 0x5dc466cb1f12e5 0x25542ee847b13b6 0x179c0018111025a 0xf6c4c24bc582b2)) (q (w 0x19c5fb8247058a 0x2dd43e2849f0746 0x21b443987af115a 0x14cc22b855310ee) (w 0x2f142b381590e5e 0x2fbe00189331466 0x2fde1d7845714e1 0x2fbc603c9db06b2))) (q (q (w 0x28cc22e81b3178a 0x24cc11a803d0a66 0x9620d9c5ef0006 0xebc6a24259830e) (w 0xddc21c4bc586b2 0x3742cd86a9191e 0x105411482050402 0x2f144ed825912e6)) (q (w 0x19c3c987b50106 0x1264251847708e2 0x2aac52d8b75169e 0x21fc421882f03da) (w 0x1cf452c888310f6 0x1d8c39782a10a66 0x4bc08d81b31416 0x177422b86270a22))))) (q (q (q (q (w 0xf40968955046a 0x20e0018a331266 0x19c259817b1489 0x5ee244867681bb) (w 0x339c71886db0ce1 0x12cc349898911e6 0x34b43b784a684b3 0x964522862f08ea)) (q (w 0x2f144ed8e010f8a 0x220c43f882f1162 0x8d4088873d14b2 0xc01e812d12aa) (w 0xc0d989330106 0x2964503887a8107 0xf439785330e7a 0x2552041c1b30106))) (q (q (w 0x129e096837787f6 0x296443d8aab1072 0x14cc04189f10e7a 0x6cc11a803d0e5e) (w 0x3740db40838006 0x37bc43d40dd9c02 0x11d459b8b430956 0x1ae44c48a450c5e)) (q (w 0x2c7c30188ef0982 0x5e44b981b90952 0x276c1ac81770822 0x1cbc299873d01ba) (w 0x177408881b31416 0x115c0968955046a 0x24cc519808302b2 0x27c2259c003007a)))) (q (q (q (w 0x8d401e84b3094e 0x29942f644b38006 0x14cc22b855310da 0xf4397859b8e7a) (w 0x14cc603800302b2 0x20c00181b3007a 0x5dc4ed44b38966 0x27c4629824512e6)) (q (w 0x8d404181590966 0x2cf41bb40838006 0x1cf452c887b1556 0xf43c589f10a66) (w 0x20c0d98003046a 0xc12289da8367 0x5dc6298972848b 0x5643c589f1048a))) (q (q (w 0xc11a80830366 0x12a465a8cf48107 0x17dc4b984ab0982 0x177450585fb0bfe) (w 0x9162ff88cc8367 0x376c4a881b90365 0x177431385110aca 0x276c1d783590bce)) (q (w 0x2554505853308f6 0x20c51e8111025a 0xc01e82351266 0xbb20d9c0031466) (w 0xebc3a285f70822 0x11442d7810285db 0x2aac2a9855108f7 0x1cf45e184b390f6)))))))) (q (q (q (q (q (w 0xc4ed80030a66 0x20c51e803d0e5e 0x6cc17682350006 0x8d45058763007a) (w 0x149c65a41b38006 0x189c2f6c4a919ea 0x85a3b7c003147a 0x2bec3708aeb0a1a)) (q (w 0x1ed634a86b30a42 0x17242ec87c591de 0x28f42ff89730ede 0xc4ed80030bce) (w 0x177458f476f82b2 0x179c088812d12aa 0x1dbc0bb897302b2 0xf411a80831466))) (q (q (w 0x2ba241cc0030366 0xdf44118ae50b3a 0x5e40b8883914e2 0x6cc3b78359075e) (w 0x282c01e872f0a66 0xc51982350106 0x33d438787588367 0x4b44aa85dd0edf)) (q (w 0x1dba41cc0031466 0x33fc41c8c470b5e 0x23cc0468265118e 0xc49989db0e5e) (w 0x231e22881029073 0x11ee623847b0aa5 0x25542ee88c701b9 0x276c2998111025a)))) (q (q (q (w 0x2aac23d873d0006 0x14cc39e8a5910f6 0x24cc51988390e5e 0x4b44aa40dd8006) (w 0x1dbc12f810888f7 0x291241cc6b30eda 0x21b43668a6514aa 0x4b429085510dc2)) (q (w 0x17242ec895511de 0x1acc41c85af0bba 0x1cbc299873d0d2a 0x276c06e81590006) (w 0x25fa06ec0031466 0xebc1ac87450822 0x1bac3af8984919b 0x1a5435985ed19ea))) (q (q (w 0x23340bb897312a3 0x28f40d980dd1466 0xc11a803d0106 0x4b46fd8e4a919b) (w 0x1cbc2d785dd12aa 0xd641d788cd140f 0xf429981b301ba 0x28cc11a8083147a)) (q (w 0x231c2a940dd8006 0x14cc1fd8955025a 0xf40418a3d0e5e 0x5dc52c887b1556) (w 0x314c4b986a513b6 0x37422e89f10e7a 0x34ca041c003046a 0x20c2d785dd08f6))))) (q (q (w 0x25cc35289db02ee 0x3744f8845d18a6 0x8d401e872f1466 0x3763c580838006) (w 0x314c4b985f11a39 0xfec4aa812d0b7a 0x27c435289db1bb6 0x1cbc2b2808301ba)) (q (w 0x20e0018235007a 0x391206ec591078d 0x25cc0d9c73d0bfe 0x155c198843888f7) (w 0x21041878a611caa 0x1cbc3e787d3159e 0xc3e11783c5024e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,66527433515093),(2,1805979735667294212),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(15,824246153117728888),(17,102762974694719631252422661),(18,130868728892618215167950853),(19,62871669684270893469147278),(27,8560320698774942154901),(30,6235476935654773530676),(33,56830500705233119013845760232084766727),(39,124824173590529663033212935),(44,981897982156128310),(47,118758464233607),(50,15099961385),(52,1135013221251383324),(65,6235476935654773530648),(81,1135026966690889852),(93,9076662876011016405140),(94,389300641935207681905832873525591345864708),(103,549711271537546043973914738823),(106,792726454291046533),(110,68009973514636981479604344),(111,881451091183166767883663155268),(112,123155503849496),(115,12281913451),(117,123157382897716),(118,981897982156111924),(119,860283745827127432),(125,309521886338974375509729124381),(126,855784545857036423),(128,17614319630945720442027993338986151940),(129,1139536614571671721),(132,9335183005420361162902),(134,116010960257179),(152,1035947774888738918),(153,207993875794555023565875363844),(154,707149264137011320),(170,7822243731756700311687),(174,84626873656075871068520467),(189,609138438938087858917432672390),(190,212945636025492529259076435972),(191,716156463525953656),(194,9297875169613139968124),(200,9297983259302731743356),(207,963857191877664901),(216,648584321401495593),(217,26297272815875479358873620),(220,15089819494550180372486),(231,702645112807268373),(232,67102135280663800726134934),(239,968389931113570457),(240,66498963570875804693971084),(242,54408155911284314405404804),(244,16912416833),(246,3547423),(251,126451890970695),(252,972878135497531540),(255,1107986125795016852),(260,67405731727066671241920652),(266,106114214781085),(277,711654512695975969),(282,9297920179767735935061),(286,113647291869733836034998325),(287,123709823844557),(288,33249297426094277419196438),(289,139103322177741),(290,4564091872695781586295252178427991),(300,42041521155492980129724982760068661368),(301,1139533863174537280),(307,12953567377),(308,1044961022799421613),(316,1013431426018943096),(318,732891939128536606404528775175),(320,10846928735012546469894),(321,1040432131384664214),(322,10847144912193109417990),(338,1612345298226176038),(340,2353009603604228695627134541135889),(341,113945723002602888676941831),(342,123709958062225),(343,58035486812987758201766036),(344,12885926008),(345,71335183677961894102401192),(346,106115154436246),(347,344403143532905784024079260839220563583031),(350,59848912444900099224289344),(352,626452974913132317380119306263),(360,8560329699375181013142),(363,9335097462319832473769),(364,129757876101316),(365,1769972931565568044),(368,1071986468787191953),(370,68915450241121648733503636),(371,12483674284),(374,1382790497985136106442319331859669843305480212),(377,1071986469055627433),(378,105015844151461),(380,7969952822021810364549),(387,49187399129987718734583325122975825926),(388,12618009843414642122777),(389,93696104843582412694151187),(391,556769083996062036920623574287405245734929),(397,12953510069),(417,106115355779241),(420,106115355779217),(422,1139538263033618577),(433,125909249401001),(441,9076843046387410395302),(442,1139510765578272796),(443,139101173907484),(444,1387139475112755220),(449,689132664657707060),(454,76473819464163364680597673),(455,119688268305299409180672066),(457,11437260579666835849238),(461,106114684649631),(463,257522661221316971963724644374),(464,100067638190121),(465,104465886920854),(469,1107989974220185750),(475,105565330546729),(483,1013428674085757048),(487,9335065929974743187604),(488,125907236135081),(491,1013429776952729720),(492,15385134030717125541914),(496,2352974941282612101582425908518932),(499,12953436317),(503,16979968157),(510,12148129949),(515,19608222563471558884526942178773352473),(519,93696104744499372198453273),(528,123709823844497),(530,106115691282591),(534,9335065932723052249140),(541,972894627769155717),(543,1491011),(547,1139533863979843638),(548,108311694327940),(549,109411205955716),(550,116008275722372),(551,1139536611954204825),(558,9334813675611132452928),(560,11953940565911115702276),(565,116561924366468),(566,125358017388676),(573,391225323398884916275039117332),(574,257522661221316971963724513287),(575,12027736550504854511622),(577,8191327264457945718919),(579,16980123831),(580,117661570228358),(581,126457663250566),(582,126458200121478),(583,139100368601116),(584,8302039255746660786296),(594,12839492374438441771036),(595,9334921762001517977621),(596,123709823770783),(597,15053020595190753755202),(599,112709740839044),(601,849303339957231451749478973460),(602,113809252466820),(604,3969701444668359264244805556172129060753260593),(605,120406322233476),(606,5131897815100855047810292273291286),(607,1062963875161702575),(612,9335065932721374437496),(615,113944468511401592092008479),(616,574468258824014910867908100249),(632,108203214755541699263078479),(633,7121258456901495808087),(636,262471398990104467994314973190),(639,129757943029936),(640,1139516820879122591),(653,138551350992960),(675,4706083583113257583045430704406660),(677,70126220757662197158715512),(679,1531274456545656852),(682,129661574212671980068962324),(693,1540282755446259734),(696,1860038328989564950),(702,999917878962077846),(705,100059383767081),(711,1044941228167471268),(714,98966247514153),(715,981897982156013608),(716,14610298719827592028177),(717,30409518502221251565278295280224739348),(718,12544308439912179998740),(719,12986944727088527310875),(720,126035128804232467466305562),(725,8191327264458348617881),(728,12101532534548031938567),(732,107598235332395620796637225),(738,25923029141206286247372528494741749782),(744,1139531116677685405),(756,886400735498763035595321565225),(757,14610298741271156064322),(758,76473007712841930739277944),(761,10957658747847871692832),(766,1040435979809554582),(785,11363446580124294914068),(792,815235655193903188),(794,15436906723),(795,262470492295739758674184388614),(803,1049447026616762533),(812,15033409656),(814,9076622342513382047892),(818,131407277514886),(819,7969952822022145998981),(824,1071984270166769830),(826,10330428896601853558791),(829,4464598511229094789156),(844,122105418945716624359235621),(845,13134604256868827963460),(846,752181411314696312),(849,262470492369558261266127536146),(850,139101174423721),(851,8449599696438547423365),(852,2515281263158786803703400460992540),(854,13134644787616005505101),(855,83566709350441),(856,1639378441399271468),(863,9335097462319832473764),(864,1135037413527748780),(869,1648378493358686254),(874,131407076245678),(886,11437508280944943357974),(898,130568490055422470280331314),(920,9335115476717939490980),(937,160632552757401940099660248530438292946964),(939,19608465912768791294706374096405577748),(940,1139536614974103716),(946,10330568525232933601287),(951,1139536614571450532),(952,1139534415615606904),(953,116561924366501),(957,106114684543133),(958,487335859409202401062040981222302608171049),(969,1751936540138848260),(970,11437233557518174904345),(971,1769950938648330244),(972,124806717800596),(973,1787965337157812228),(974,124521868339641412000743429),(975,1823994134176776196),(976,1842008532686258180),(977,959366236768223379),(978,14942295089804420415504),(979,15385052987366054699085),(980,31133308234806516242522143),(981,3383607),(982,15237560078127449128986),(983,3547445),(984,9298230997419579277484),(985,124825944559043676800860182),(986,5132016674272133961461916014731414),(987,8191151602079024464014),(990,3350799),(991,1135032458745126981),(992,3547409),(993,14499618272979467206722),(994,344403809039460940334849793259251436798072),(995,108203214755541699262603271),(996,1040457421158785193),(997,9297920205609078169724),(1001,3514649),(1002,3547417),(1003,70126147164364328347664516),(1006,108203214782563847118823462),(1007,3416349),(1009,3547421),(1010,3383583),(1012,7896021713497137275014),(1013,3514655),(1014,113260906021007),(1015,9335047902374241239068),(1016,3350817),(1017,1139538264443093156),(1018,3252517),(1019,16980123822),(1021,3252519),(1022,16980025518),(1024,9335183005420965167254),(1027,1112507869511753861),(1028,3481897),(1029,3547433),(1030,106115624247441),(1031,1783483730447679532),(1032,1819512527466643500),(1033,1040432131183337631),(1034,14942340130748496445506),(1035,257522057164280582913217036324),(1036,16926916991623802107641876),(1038,2531609),(1039,3449141),(1042,2150190453584585897409895756611588),(1043,8191210148874180280465),(1047,3547447),(1048,68916815471344631917691028),(1049,126035018231867610875183154),(1050,968391031027835033),(1051,74357498236005667501957255),(1052,9335083946570262323350),(1055,2109531549725297279084583350173704),(1057,3547457),(1058,3219821),(1059,3252549),(1061,3252551),(1065,1387155418165714969),(1066,15089819494548301324294),(1067,11363739315200122454036),(1069,1026940575633998021),(1070,1139538264174731440),(1071,1540287703718486098),(1072,12618104419007622209543),(1073,103367511432038389123571731),(1074,954843394345042004),(1075,262472305868950137102397882384),(1076,864771401797632064),(1079,11437274090465718059046),(1080,13134536697924198768681),(1082,37782658488111102899331101),(1084,1540287703248265241),(1086,19608161693956502602497815978887585814),(1088,1071984269764190384),(1090,9076667379610442629270),(1091,1134987379439861884),(1092,267426484283635822124312592404),(1093,1035927981732978822),(1095,963850593599782998),(1098,819735405523927094),(1100,107598678058758090038738980),(1101,684627416702812184),(1102,1008886589873487968),(1103,810728206269186100),(1105,1013429776952918153),(1106,309521885896220999690804895785),(1107,1139529467276435661),(1110,3383655),(1112,3481959),(1114,2941239),(1115,37480722203628425615786021),(1116,810733705034899477),(1121,139102919524565),(1124,124826092412252981700476978),(1125,8458527408431780868292013197697044),(1127,107598382910851808959569961),(1130,128150748948012475185659933),(1131,819738703185846329),(1134,126034354072493372568150057),(1135,419247152002633911266214393359402937663492),(1136,3136194219649335025689),(1137,3416445),(1138,419247152002633911266214393359404347064326),(1139,8412530547011919970441),(1142,3383679),(1143,119860593524856),(1145,824242854582845560),(1148,83572547723273),(1153,7969961830873688367239),(1154,93694961046367352297766943),(1158,1697914239492603912),(1163,968374537145360519),(1168,968373436022988947),(1169,8560329705973257527462),(1175,106115020087441),(1176,15385039467769133178905),(1180,127005338443912),(1185,139104060408019),(1186,12654718649889257062408),(1191,2535563671855448907461402672087084),(1192,76473007712841928054923384),(1193,12953534641),(1196,1108012515215138985),(1201,711649014467035166),(1207,12953510045),(1208,20771540404127925831882873617476927508),(1211,9113736533434378395812),(1212,15384967400829246414868),(1213,66498890031610683836121220),(1214,12101519022650443505689),(1215,2393557092255555563882138774683670),(1216,139101174423697),(1217,124825649627337670324174870),(1218,12483698857),(1219,846844682090599971607034511382),(1220,1139540463600345245),(1221,972894629648474259),(1222,9076770979995400183955),(1223,14942159953224739758086),(1227,462803294968573464477194288853484405170182),(1228,626466878999079603339101806748),(1233,126455112474729),(1235,1744450650321683476025132579864580),(1240,981897982156251301),(1241,11437526309087281061919),(1248,139100368142364),(1252,7674768869354344947848),(1253,36574359943347429649358868),(1260,106114684592287),(1264,1031423831812767891),(1271,824254950418931862),(1274,923334691171475592),(1275,125358553636981),(1277,3969690553638714945877731433676775144420655140),(1278,990910129817165977),(1279,983027758704023976657954193412),(1280,1062977070777794597),(1281,959366238378991749),(1282,824258248953725061),(1283,5132006769539130173519363437928498),(1284,1026920778719633462),(1286,1026919682631049351),(1288,1026937271394050132),(1293,84628017358723585962909721),(1298,84626873593021627793309703),(1303,20106967047813607870283999146502463508),(1304,59157542458167219491669574446014414916),(1309,1139509666066628636),(1313,484619914428539040190036082064241027481628),(1317,49187358565167906968323662714765377540),(1319,32702415023542671729326757736682564768141433520132),(1321,11274756136),(1323,945894392933638166542572634174),(1324,12618104422856248696854),(1325,3416421),(1326,1265563178176659478),(1327,232759024105024499357919133704),(1329,33551491928950896100589612),(1330,3383639),(1331,2810185),(1332,549707644649546348882117705848),(1333,2547993),(1334,2393477854722759352341153754300436),(1335,138553766912117),(1336,25692699239114522872922132),(1337,84628017358724685541613588),(1338,1013431976714764495),(1339,2393557092255555536847344857432084),(1340,10367601645863683375126),(1341,1540282755446104086),(1342,9335115471769868869780),(1343,93696104730989123407880214),(1344,93694961032856553415680031),(1345,12544308438262644121620),(1346,959382732328190084),(1347,12101532530699741241361),(1348,93091568007182266614915097),(1349,11363568183911840456729),(1350,981885336094474395),(1351,15680200893645053263880),(1352,1067452076055625780),(1353,139104798736604),(1354,108203214782563847118823494),(1355,8302025742199402438809),(1356,125356406153333),(1357,292182262422703458125880000532),(1358,2531613),(1359,138550545686580),(1360,1535784104560877606),(1361,8781695123062088728678),(1362,2548021),(1363,1026919679208005684),(1364,107606942200102011332231188),(1365,3416405),(1366,1135032458745421929),(1367,2352987311010934225596850825756684),(1368,968378385771675798),(1369,3449173),(1370,2352987320683521518249789710565388),(1371,12654993389809773764630),(1372,36573474423088291454156820),(1373,2629943),(1374,31435281412781740535119879),(1375,262470492037476332793191841836),(1376,36574359943365023043592217),(1377,16912416865),(1378,8781695141208258961583),(1379,13872496543862660702264),(1380,2454458795566247611678402633998356),(1381,107598678058756988312379428),(1382,9335025395928627650708),(1383,3416373),(1384,80273342496888),(1385,10367592617771425742868),(1386,42041906553441637925973017582591311892),(1387,103065206019002957306298388),(1388,2352969988615760595349256127414292),(1389,257515709196760802960007675912),(1390,2353017036080758018233946767392788),(1391,1071983718196240553),(1392,855784546259771542),(1393,287228385538433338920390615060),(1394,3514709),(1395,210474592166826171374978236436),(1396,2150170653798582344832527269773318),(1397,105015642783903),(1398,8302007728899599098006),(1399,7969961814377993674887),(1400,9335065933273479381197),(1401,1139541563179573424),(1402,7261835529744121306507266079662116),(1403,123158188204128),(1404,12953567401),(1405,1139538263033618601),(1406,762647537207484560066054889492),(1407,1031423832416747653),(1408,1108016912255041711),(1409,968358042658701342),(1410,968374537145335958),(1411,1013429776952729733),(1412,3121461),(1413,74357239914028594649227462),(1414,990909030103941189),(1415,2531625),(1416,1013427024415490181),(1417,9076816018191838306482),(1418,35062427851553545898213396),(1419,11363716812595349856276),(1420,105565935476894),(1421,262468981064678267941168398340),(1422,59489240650539215899052608955766726694),(1424,11363716797751875772452),(1425,8449563661043385049253),(1426,71939646596761015184359593),(1427,1535784652907249672),(1428,93696104730989123407880230),(1429,2150158270771006118234128973406212),(1430,9224412492627606724791),(1431,3514711),(1432,2810167),(1433,732891939054749636707565772838),(1434,3969954615081898847656069439618632353927430166),(1435,35667149065317488119111742),(1436,12544308442110800461844),(1437,9335160511064878760114),(1438,12544222866021097578525),(1439,12544240884268098887705),(1440,1026926273861558336),(1441,12617996332616766767159),(1442,1400671166997774358),(1443,215426352397754669868924583958),(1444,3514697),(1445,130857454403693),(1446,1040433780048076967),(1447,1531279404817883218),(1448,810733700538114069),(1449,74355690216367624021074070),(1450,15347943288499343622152),(1451,981897982155915292),(1452,12101519014403300991001),(1453,1026919676791791668),(1454,84627205701972247712022548),(1455,130870057148278909912268808),(1456,6715317487940734992405),(1457,11437274089915626602521),(1458,12101532525202183102489),(1459,14610298737421724516418),(1460,10957618198956470337544),(1461,75566055071195379098968221),(1462,10330793705214771929108),(1463,11400340056725499576328),(1464,287234733948715503539704086596),(1465,762606126775057607192802918405),(1466,3481929),(1467,12138209819673881657352),(1468,287233524321834030322677874696),(1469,767553956484439344097144332313),(1470,2793753),(1471,2109509262572796326225276819390472),(1472,130869356172006858332340249),(1473,2352987320683521464206593913700372),(1474,2352987320683521356116354364768264),(1475,761195758468890759),(1476,8560320698775009263749),(1477,732891939054790170753278222344),(1478,10367606128570307854356),(1479,106115154018424),(1480,10367484518184618508308),(1481,1107989974219931699),(1482,936843839980814476),(1483,13134604256868827963477),(1484,89464237146016167200342041),(1485,16913006713),(1486,959367336615452819),(1487,8523260544995784310824),(1488,3579060210201176481821),(1489,8117553768172308562060),(1490,118757524684821),(1491,130870573684138420438614038),(1492,67103352950438941372235908),(1493,1265562078530797588),(1494,123158188236864),(1495,2109625640725028670359478737354774),(1496,574473093641755076055350427813),(1497,11474397262193998839828),(1498,972895731307806868),(1499,227806659411186194648897060872),(1500,2150098843603716468584700197396484),(1501,9261373529272213880982),(1502,130857454641328),(1503,1135013220647403548),(1504,129659360427713059084247062),(1507,106115691372716),(1508,102763306875727298473205780),(1509,12544348967910376710169),(1510,869296994207998111),(1511,255041943410096200865001144328),(1512,12953567407),(1513,810742502202318997),(1514,7674638264415529607304),(1515,93696104730989123407650835),(1516,2150128559605231334346751075393563),(1517,1013428127954141332),(1518,9076811514592278274246),(1519,1040432131384615062),(1520,968374535333118072),(1521,10847144917140509089798),(1522,106115624198311),(1523,12953444519),(1524,106115020210300),(1525,15100870713),(1526,12544240880419607183380),(1528,7932969245937045520414),(1529,8117540287059636330629),(1530,1107994922022486151),(1531,250089580634872418703858090004),(1532,2454463750953809414862041415729160),(1533,1107986125795221654),(1534,19275672131033363205785930285594124308),(1535,108203214755541698256355366),(1536,35062649212482430412439572),(1537,972877037260972165),(1538,56830784658962431575218962821877538838),(1540,107603142224867673034735652),(1541,1040435979809603753),(1542,887303695062114436),(1543,1040435979809603759),(1544,108202698242201285109932073),(1545,85837127803393394319007764),(1547,123709958062287),(1548,1013428677844271263),(1549,123709555400911),(1550,1013431976647655581),(1551,1013430327178879133),(1552,8117540287063797440645),(1553,1004420928095117432),(1554,123709823844433),(1555,1135024764445753439),(1556,31133566511758590756814889),(1557,3481957),(1558,118757524684933),(1559,981897982156210240),(1560,9334876759545986932886),(1561,8744801653059497803942),(1562,138548666638360),(1565,9076811516241478590614),(1566,59155108469967490513573168272642949156),(1567,12953493678),(1568,999899734335545494),(1569,138552693170293),(1570,1040435979809628310),(1571,292188911588520833979833827348),(1572,138552693170260),(1573,9076870068535266418886),(1574,106115691372725),(1575,99517749108884),(1576,138550679904310),(1577,139101174309023),(1578,855784546394038422),(1579,9076843046387410083975),(1580,15033966773),(1581,124825059254940277282226198),(1582,8560307171480164040804),(1583,12544348966810663952413),(1584,8302021240249378193558),(1585,138550546129052),(1586,129756332302511),(1587,10330428905398617710614),(1588,1040457422433992870),(1589,767558489956262898957153460249),(1590,125358017388685),(1591,7969961827575153287318),(1592,968361341193584760),(1593,1013431976446255249),(1594,76472860125375243847180440),(1596,139104261415079),(1597,59489240650537402473281080076882337830),(1598,9298127387684947132540),(1599,121510263562405),(1600,105565196853300),(1601,462801633332184016474644802299873380966406),(1602,106115019800604),(1603,3088665),(1604,2454463750953809414853244248834056),(1606,107598678076773038438522948),(1609,12101532530699875459097),(1610,108312969494662),(1611,10330428905398617710612),(1612,8412417914134711181333),(1613,968378385771700374),(1614,76170185763930494244798588),(1615,881448370657337264749968433157),(1616,74356870862035935812698271),(1617,932341890560434316),(1618,14905446628855839596585),(1619,9076843046387410460847),(1620,981902380337037398),(1621,12544308438262912557124),(1622,1572961),(1624,12101532542244747280389),(1625,732891939128536614101445804040),(1627,1482849),(1628,16926990787607296603267080),(1629,8412688192243149996164),(1630,1540287703248216083),(1631,2109620692288900960889202582781972),(1633,8302034753247216566424),(1634,123709958095055),(1636,153521491862174761383691993096),(1637,93391585839274183843061782),(1638,7969952822025031950483),(1639,6288096687799387791154188489515046),(1640,8523395679932774531204),(1641,936844940431990924),(1643,130307430326404),(1644,1477290084553752584),(1646,767558491468895913001336619015),(1647,28317776302989068642133190450579977017154502541316),(1649,1062977069301235887),(1650,936845489248256133),(1652,104465886920727),(1656,972895729294188692),(1657,9335065929974743072916),(1658,139105000005852),(1659,534854176681308411147693768848),(1661,12101532542245754421256),(1663,15436013655),(1664,15975623525546219421716),(1665,107603142224867673034735684),(1666,74357129233564152391721113),(1667,972877035583185029),(1668,123156577591336),(1669,126458804101254),(1670,609136020532996765652402487430),(1671,74357424381469331744276614),(1674,118757524668551),(1679,103367511432038389324898335),(1680,15237542081323005026326),(1681,1062977070912282788),(1682,15237542081323005001750),(1683,9076770979996407218326),(1684,1540287703718486038),(1685,465525886210949823445525536671426419040260),(1686,2393596711475411674350242536931350),(1687,139104060407987),(1689,35062317171089103640510484),(1691,10478448742388950343700),(1692,1013430876867567764),(1693,1031423832416821381),(1694,108203214782563847118798935),(1695,1531279404817883156),(1696,108203214782563847118823511),(1697,3088695),(1699,990910679573217413),(1700,227806659411186194648897077268),(1701,84626873647068672082255894),(1702,84628017358724685071810568),(1703,123709958094929),(1704,128108541542441),(1705,12544222866020157857817),(1706,89466672332408328712167432),(1707,12581201906616571936788),(1708,67),(1709,1950105371587026969),(1710,1535774205868941337),(1711,9076798003793396162710),(1713,123709958094993),(1714,123709822853201),(1715,68010268680582949835628694),(1716,93091568137788305277599773),(1717,8523368657784919343254),(1718,7932955736241568268438),(1719,9076770979996205965462),(1720,93696104730988573517668377),(1721,972894631594926228),(1722,972870438513442949),(1724,84629271876933285769805832),(1725,11437512780696078508057),(1726,9076798002144061571207),(1727,19608019637851744244579809760379093014),(1728,74357461301979076927676551),(1729,1139538264443338916),(1730,9076770979996205637767),(1731,103367511432038389123325971),(1732,9335165015764084760708),(1733,10330428900450345598993),(1734,8560081976655523029127),(1735,13872496543863465746473),(1736,1032478869355459468289500438581),(1737,11363716797751875772436),(1738,1108001519562055830),(1739,9335065929974743187652),(1740,1040432131183288470),(1741,959366238378950809),(1742,1108010315185176726),(1743,954862087519248519),(1744,1031424932129874068),(1745,1540287703248683030),(1746,981901280825409620),(1747,255046176679719306660401168406),(1749,972895729159970963),(1750,1040435979809603750),(1751,71939646596776409890603142),(1752,1013427024415588488),(1753,262470492037476332793527459884),(1754,887308094182588581),(1755,8707908163813707776168),(1757,1040457421293019305),(1758,977398225181523992),(1759,84627943571747290721992712),(1760,13872496543862660440089),(1761,6937351642940008279125071646613526),(1762,124825059254943575884357657),(1765,84626873647068122326442006),(1766,68916889244808478203216004),(1767,1130524467044843668),(1768,232759024658453856363122958367),(1769,2454463750953809414853244248834068),(1770,3800484194429417340950),(1771,1031423832416788613),(1772,74356907868128918665355417),(1773,14362787959),(1774,107598678058756990325923876),(1775,16913268832),(1777,138553498476640),(1779,123709823844559),(1780,123709957972125),(1781,13909097250749998596104),(1782,869295345141883030),(1784,7969961814377993781383),(1785,93998336402091954316001318),(1786,116010624778388),(1787,84626873538978432130621448),(1788,1139534415213011140),(1791,4990047236500344315675665480597638),(1792,824251650810216583),(1793,999917878961578119),(1794,11437373169657520111647),(1795,13872496542763148828725),(1796,103367511418527590241263641),(1798,11363649243757330972713),(1800,1022438075987951764),(1801,84628017399257631876653064),(1803,252559716987521837668862312452),(1804,163424407381515613988601249796),(1805,103367511432038389123375111),(1806,1071983720276615337),(1807,886400735277397600363138818086),(1809,262460819745340580137078677510),(1810,232759024658426834214059188244),(1811,1008926177124515936),(1812,262470492037476332790507159556),(1813,12101532540046865457220),(1814,7646760607675248525644175455338518),(1815,762606126775057607192803090452),(1816,1044931881915957381),(1817,65138175644225916512769857740842532870),(1818,4464580469339371806740),(1819,7822122094977765023765),(1820,954848886466486293),(1821,64078824368719076713185305),(1822,1013430876867526809),(1827,105565197295772),(1829,11363577186163293044765),(1831,8117526774614708363397),(1832,11437373172956055117849),(1833,1540278906819698713),(1834,1819512527936544812),(1835,124825059254940277282226201),(1836,623989790068521253647528067228),(1837,117661570228361),(1838,732891939054749636707565772808),(1839,12101532530699741241369),(1840,118757524660360),(1841,767558491468922935149192454185),(1842,84626873547985631519580168),(1843,93695846625190879177261078),(1845,732897077100375133605813624840),(1848,89464347826477860678565913),(1849,15975173135896869732384),(1850,11437409198454539075606),(1852,6937351642939749885092600892956679),(1854,76169447826614099730939934),(1855,767542471467787569887063613449),(1856,1013431976244936861),(1857,933442456142904113722590421017),(1858,9335065929974877429893),(1860,2150190453584401461496005454520324),(1861,71952842199210164903807937833893027878),(1864,1860043276791988246),(1867,17613609726801645310645872814238875652),(1868,15384967400829850394649),(1869,8523395679932774604953),(1870,126457663250575),(1871,14647106653327127003140),(1872,15089828501747556081668),(1873,117661570228375),(1874,12101532542245418934342)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2677490 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x69c0d680711d41 0xaa42558815061e 0xf14093872f0a66 0x1c62fb85fb045e) (w 0x3243f18d370421 0x1544477815910ee 0x16bc2e485d90b8a 0x179c038890f1986)) (q (w 0x1cbc29985650a92 0xf1409381a31416 0x18aa038c955045e 0x180c47785270b22) (w 0x18a2108ccc30952 0x23bc30485210b22 0x152410885c90bb2 0x28cc0d182350aca))) (q (q (w 0xc23d80830006 0xf404183c5024e 0xdac1b982e68423 0x1d2457583ad0e2e) (w 0x8463c582108553 0x1d7429085271361 0x33d43b789990206 0x29646ad8882861f)) (q (w 0x155e0b587450663 0x8d410886a513e1 0x152466145f18006 0x28cc2f381a30aca) (w 0x16bc6ae8550902b 0x49c3978533102a 0x276c6ed816b0662 0xf404185650be2)))) (q (q (q (w 0x8c45c143318006 0x5ac1d983770b7a 0x27c419886a513b6 0x14cc04181270422) (w 0x8d401e872f0006 0x20e0e58206807b 0x28c20e5c5af15f9 0x2d72103caab14b6)) (q (w 0x1df42b4423582ca 0x1cf43d58a65115a 0x115c56c43318762 0x84a2f8c72f04a2) (w 0x2b5c59e477d884a 0x294a40ac72f025a 0x1c0456e48c78792 0x251452c45f18be2))) (q (q (w 0x94422b85f0919b 0x25146d145f18e5e 0x17ec2fb8636928b 0x10f41f483489363) (w 0x110431b4a558852 0x22ac3d783788883 0x17fc10d8a768c6f 0x25fa530c73d02ca)) (q (w 0x239256bc5ff083a 0x115c4444ad98c46 0x2c7e3a08d3c9113 0x6a25aec72f1b21) (w 0xfd46da4bc3903a 0x2f16324864b07f2 0x299e24f8a671685 0x36d256bc17715ad))))) (q (q (q (q (w 0x1a3c324864b07f2 0xdda5f7c6330d66 0xec41288359102a 0x276a40ac0030a66) (w 0x26a440a8c07890e 0x270a40ac003007a 0xc40a8c1587ea 0x30de2de8954902b)) (q (w 0x30e63a2835915ad 0xfd44e184a70be1 0x14cc40a8a3300ca 0x129e001803d1352) (w 0xf460a837117dd 0xc52284a7147a 0x205635289da894f 0x26a45f7868b1479))) (q (q (w 0x163c680888298ef 0x25543fb8a59025a 0x11744b983fb02ee 0x276c1ac8c7718a6) (w 0xdc43978679090e 0x305452284a70e7a 0x30561e58a5288bb 0x31de4dd86891321)) (q (w 0x268c4d083f517dd 0x24ac6c684889917 0x1b8c59286b309f6 0xd443fb86cf0dd2) (w 0x15941f483f9169a 0x1b8c192843c991f 0x28dc1a887f70d66 0x1a343438c8b191e)))) (q (q (q (w 0x117622e84a70cf2 0x1a343438c8f1349 0x292452080030cf2 0x22c457a445d88ba) (w 0x129e128882b1012 0x25cc4ed85ff1ba1 0x2f442058425178e 0x11d45d08a3317d6)) (q (w 0x2bca520c9c30542 0x19f421e8a3d064a 0xf41a18af38cf2 0x1fdc4aa8a411352) (w 0xfe41f483fb07ea 0xa520ca4908ba 0x117622e8a410d02 0x29062f385af1985))) (q (q (w 0xe625d0c42912e5 0x323e37986ef1be6 0xfe4530839b12e5 0xfec4aa845d16a2) (w 0x29861f4834307ea 0xde2648c0530121 0x1a2c2f84caf903a 0x32d61828ad88be3)) (q (w 0x15a444187f70f5e 0x251439781690e7a 0xa845f78a4508ea 0x282c29985f1147a) (w 0x165409380811492 0x26c422e81a31386 0x1a145bc816902be 0x2fbc5228475128a)))))) (q (q (q (q (q (w 0xa843978a0b1492 0x16542f88a3d0102 0x270c22e81270346 0x18246b345958a66) (w 0x11741d98a60928b 0x270c2ca89a9102a 0x125c2498ab88b2b 0x5ac1e08003119a)) (q (w 0x20543bc8752902b 0xf04390873d024e 0x1b3c3fb475382d6 0x2a441a888158dc6) (w 0x233633c8763137a 0x275440ac6b31029 0x19e4352835113a6 0x1a3464586810006))) (q (q (w 0x23343a980030d0e 0x1a3434386811916 0xfd422e85950006 0x1acc3198db688bb) (w 0x1a0c4f489eb0b2b 0x233633c82a10d12 0x26c62e485d9185d 0x135426e89891331)) (q (w 0x1d64324826508d6 0x27a44f586b30c66 0x265433c86870d02 0xed46c944dd919a) (w 0xc2a484dc8eb3 0xa26ec45d13e2 0x266622e89f10d0e 0x192c319868113d5)))) (q (q (q (w 0x1acc346899504c6 0xc33c899913d2 0x117626e845d13e2 0x42638782d70211) (w 0xb9a26ec78b08b9 0xd045ea49998d9e 0xc8418a86e894c3 0x2a461738aeb075a)) (q (w 0x293a55cc6d10dc1 0x2dc25eac35d06b6 0x2dc628886ab08de 0x2ba2645cca705cd) (w 0x14cc2b7856902d2 0x320a351c6a30e7a 0x2d245728e2b0b62 0x2ba622b868b0a66))) (q (q (w 0x22a4438870106f5 0x2ba441183c308ae 0x9443978a491416 0x11c43654ae988ba) (w 0x1d6c2f3877f0ad2 0xccc6528d631caa 0xa1403f8b33121e 0x1e7c46287ff060e)) (q (w 0x21ec47885b10372 0xc1439e880510a2 0x282c52483ef11ba 0x4bc22b82510d16) (w 0x2ba451985dd0236 0xf0c2f8812d12aa 0x194c1c4853308ba 0x1b2c208877e8237))))) (q (q (q (q (w 0x231437c8a43094a 0x6e44388b4f111a 0x208c2d88c2b15ca 0xc1442888f11042) (w 0x1d8c1f788dd06f6 0x944345872f1416 0x17c4096895508ae 0x194c299845d0786)) (q (w 0x46c4ed8ddb06b2 0x126208dcae90aca 0x29945a485691aca 0x11d42dc88a11152) (w 0x177408d8a4519fe 0x4b44aa8ae91466 0x14cc34584570be2 0x28ca08dc45d0786))) (q (q (w 0x17ec354412f89ba 0x2b942b48a830b3a 0x2bf440d882314ca 0x1d8c299845108a6) (w 0x2b6226ec6130e5e 0x2de443b806f0f5e 0x1cbc29984dd0aa6 0x23ba26ec45d0786)) (q (w 0x7842f684a909d2 0x1cc413680090062 0x177467a875d0d66 0x5642f3824483c3) (w 0x91623a8da30ad2 0x21ac44684a50a3d 0x12640dc807f098a 0x2dd42a685b1093e)))) (q (q (q (w 0x91443d887f1556 0x137408881e108a2 0x19e43478a4508ea 0xc1439e870f0566) (w 0x177420183ef19ea 0x29243b1853303c6 0x28f4359872f1416 0x26a409786130236)) (q (w 0x1a3c69141b99386 0x1a1423a8a4e83c3 0x93c45681e1148a 0x2b5443682470492) (w 0x1544380835d06b6 0x14cc2d78a070ed2 0xf0c3978a0b1492 0x46c51e86b308ba))) (q (q (w 0x2de403c8824848b 0x1c041ae835b0cc2 0x25e45388475115e 0x192c2288a450cf2) (w 0xba417d873103c2 0x33d4387875f080a 0x292421a8533048a 0x11741e1872f1416)) (q (w 0x4b408d8a3d0d66 0x6e439e89c312aa 0x1db208dc9a9025e 0x15b20dcc6bd0bc6) (w 0x1ac0d542459662 0xace1ed840480d7 0x1afa1e1c29516a5 0xd6472544a585f6))))))) (q (q (q (q (q (q (w 0x13766e287cc898b 0x25fc43d8701040d 0x1d1422b853314b2 0x147e124837a840f) (w 0x5ea1e1c7490785 0x5ee06880cd064e 0x280a2a6c0331819 0x16242d5459d86ca)) (q (w 0x16c61b28dd68b57 0x381a2dcc5871d09 0x1d1418545e38e46 0x17b639187588617) (w 0x2c6a2f8c749194d 0x14e470446a9888a 0x1d663968b728d7f 0x39aa435c7411a81))) (q (q (w 0x1c8c6c7488d8d06 0x23c61de8b7a918b 0x17a24bfc7431cc5 0x1cac64f45e98e86) (w 0x21863a288609487 0x3a6a527c7451d05 0x340674a718c0e 0x3ee39480fa819f)) (q (w 0x2cda23ec17908f9 0x1d1456b4ad58e76 0x129e1d884a695af 0x5ea574c743191d) (w 0x1d04696417b863e 0x2b763958adc9637 0x2b22598c7451cf1 0x1a4c1684ac9823e)))) (q (q (q (w 0x2bd61288af485a3 0x25fa435c67d10d5 0x115c614497f8762 0x29c62c58a709667) (w 0x8f2067c4b7019d 0xec457a423d8e66 0x2bd60408d4c896f 0x2a8459bc45717d9)) (q (w 0x9d40804aa18a66 0x1d6c4378a4315ba 0x39fa080c6fd0df2 0x131c44486450e02) (w 0x126403c87a10956 0x1cac345845716f2 0x30ac5ba8877105e 0x2a82444cb3710e6))) (q (q (w 0x1a7c3824aa184f6 0x3944176882f0d42 0x14cc1ac872f0aae 0xe2421f84110e7a) (w 0x6b2176c16b0f16 0x12da2abc23700fa 0xeb225bc8ad1012 0x124234fc7070e26)) (q (w 0x1e2c51944918c06 0x29dc0ac82a88d43 0x1c4296834d045e 0x155c06e890f12aa) (w 0x21dc52287d5051e 0x15942a48b370cfa 0x84433c83c50a66 0x1cf4524893308ba))))) (q (q (q (q (w 0x23bc0ac87b480e3 0x17242ec85c50922 0x28f406e830f0b5e 0x15942a4812f00e2) (w 0xf1421a872f0a66 0x24cc22e811b1386 0x11743b182ec80e3 0xf14038847a81bb)) (q (w 0x24cc06e89db08ba 0x152c52240719386 0x1f1206ec6790cfa 0x33d42e485d90922) (w 0x4bc06e8a3d0212 0x84433c8071030e 0x1c6524845d0236 0x276c1ac8bf708b9))) (q (q (w 0x37629989c300e2 0x281c06e89511479 0x276c1ac845d075e 0x4bc29989c300e2) (w 0x56469040718236 0x14cc59b859b10da 0x1cbc4ed80dd8e7a 0x25cc2ff811b1386)) (q (w 0xebc61c410980e2 0xb442828ea28553 0x217a176ce1d1b76 0x15941768a450966) (w 0x276c2ff872f0a66 0xaa40848a3d0236 0x270c22e807112e6 0xd941e187fc80e3)))) (q (q (q (w 0x372187ca450213 0x8bc24740dd8e56 0x38c400f434d9266 0x1ff461882870676) (w 0x26a45f58c9688f7 0x17fc23d8972891f 0x2924108867901ba 0x123a06ec07108ba)) (q (w 0x1ff2108c933069a 0x217c0ac8a450506 0x1ff2141c73d0ada 0x17fc4b981871882) (w 0x37410882830bce 0x21dc43687d514ca 0x1c422e8533166e 0xc3a06ec12f13b6))) (q (q (w 0x14cc2b6885f02b2 0x32f4351849e861f 0x12ce04084750d0a 0x784135801f0211) (w 0xc3c2fb84b3148a 0x1f444b98a6516ea 0x2fac10881b30f9a 0x11745058a491352)) (q (w 0x4bc4ed873d00e2 0x24cc06e8a3d0d66 0x98c264876e8213 0x1b9c17a8c548367) (w 0x23bc32785210da2 0x33d42ec85c908d6 0xffc5fd88010e12 0x16c447987fd07da)))))) (q (q (q (q (q (w 0x28f435981b30212 0x276c038854901ba 0x209c0e840dd825e 0xd34712410995d6) (w 0x117449983b900e2 0x1a8c1f041b381ba 0x1eac53286ed17ae 0x5ac2fb8a730f9a)) (q (w 0x292449981b3069a 0x104439e80711416 0x1ff20d9c45d01ba 0x11ac29386e10d9e) (w 0x18cc0f0864904d6 0x21b20e8c6b30d1e 0x243a108c8771d16 0xbd6288852d150e))) (q (q (w 0x1e6c40783050ff9 0xd7c3218a43049a 0x30ac5058a490e02 0x115c59b88730d16) (w 0x191426986b0861f 0x1e412980251716 0x1a2c40588450f2e 0xc441878394804b)) (q (w 0x2d0c3bf84710d96 0x404476873d00e2 0x9445f8a490d16 0xc2c4368a6510c2) (w 0x30ac06e8411105e 0x14cc59b887710e6 0x1d8c505845d08ae 0x159c1878396804b)))) (q (q (q (w 0x942fd85f71112 0x1cf40388a0b1492 0x104443b882f0616 0x21b4532886108ba) (w 0x2a842998b3701ba 0xadc4d4402581ba 0x3740388763004a 0x1102012c1b3025e)) (q (w 0x5c42a985510b6a 0x11f456a8baf0422 0x291423a868504f6 0x10040e889a912aa) (w 0x15240128a3d089e 0x1cf40388a490a66 0x4bc22e80dd0822 0x22d433040258366))) (q (q (w 0x1a1413d83950203 0x7444d48a4508ea 0x1bbc3958a3d089e 0x15240d980250de6) (w 0x374208873d00e2 0x28f2012c12f08ba 0x5c63b1844f056e 0x941dc8beb1266)) (q (w 0x1c422e80dd025e 0x1c611781a6804b 0xdfa06ec7b30f99 0x1c045a341b3849e) (w 0xade0b58745080e 0x1c041af8699102d 0x1be0378abc861f 0xc4648c81211275))))) (q (q (q (q (w 0x17fc0bb82451c09 0x13e459942458e8a 0x148c313434d95aa 0x9ec342839e87c3) (w 0x26ec096894c873f 0x12ce200811a880f 0xb961b2818705c9 0x81c37381590f6d)) (q (w 0x186430f876b01a2 0x1a2c5f587710ed2 0x276c2088a3d1352 0x12cc0e7812f05ca) (w 0x1b3c22e80250222 0x39ca103c11b0ffa 0xbd448788590466 0x299a17ac6271ac6))) (q (q (w 0x19dc487846f00fe 0x1c1c3878341062a 0x187435c876d0dce 0x1b3c4d4812f0922) (w 0x358c0d882f48993 0x25545f582070992 0x28f422b89a90d16 0x4bc17289db0822)) (q (w 0x9408884b3039e 0x6c608d87fd08ba 0x126415384c70c89 0x21bc1cb8567093e) (w 0x21cc4178b751856 0x265c5b3830f10ee 0x6c42fd85f709f2 0x29245f587fd060a)))) (q (q (q (w 0x1174208873d0e56 0x276c037879f0f36 0x115c088811b05ca 0x26a40e7812f0d16) (w 0x4640958533147a 0x282c01284b312aa 0x4641a68a448233 0xb944ed841100de)) (q (w 0x282c52481110a66 0x1a2c22e89550236 0x12cc0e784571352 0x2912037ca3d004a) (w 0x2aac52d8a310c5e 0x7fc43d87070e92 0x5640bb89db0506 0x17fc10f841510fa))) (q (q (w 0x1a2c22b806f12e6 0x28f44d481110a66 0x9425989550236 0x305a037c73d08ba) (w 0x4662ec87710922 0x1894095c5270921 0x46608c81b18c56 0x276c1b288e70379)) (q (w 0x105443e815902ee 0x4644b985ff043e 0x28f4097811100de 0x12cc0e789550236) (w 0x1be39e845d004a 0x270a0dec4910c4d 0x24cc0e781270802 0x186462041ff804a)))))))) (q (q (q (q (q (q (q (w 0x313c40087fd19ea 0x81e1b285b111e6 0x21fc41788b118f5 0x40443742839106) (w 0x17dc4cb86f30dde 0x11f4108828310be 0x276c208827b15aa 0x25543428475040e)) (q (w 0x4642008a4519fe 0x14cc2a4811b03a2 0x29245f580250222 0x117403789a91416) (w 0x1b9a103c1ff025e 0x33d419587710a42 0x313c47988010872 0x84635983650b62))) (q (q (w 0x8444ed827b0489 0x22c447a8a570d86 0x220c43f8b2f1086 0x2914342847510be) (w 0x87c2ff841503a2 0x14cc2a4840112aa 0x4bc5f580250222 0x25cc0ff806f1352)) (q (w 0x1be22e811b040e 0x189a08dc6b91311 0x23cc12c8e310dbe 0x17744c482d1051e) (w 0x1dbc01c88f283ff 0x19f451e88390206 0x19e470081ff148a 0x1b3c59241ff8bba)))) (q (q (q (w 0x262435d83ef05c6 0x28f4244867d148a 0x19e44a884a9170e 0xaa44b942078bba) (w 0x15940ff89db040e 0x2554524803d08ba 0x444037812f025a 0x270c01281271266)) (q (w 0x2f7a103c40103ff 0x5c425e89db02b2 0xf4097867d148a 0x1bc2278a3d1492) (w 0x7fc0128207039e 0x267c3418a2c804b 0x943c4845c80df 0x1a3434389a0825f))) (q (q (w 0x7fe26a846a82e3 0x81e3848717074d 0x8463438681146d 0x1b3c49c8e5b1649) (w 0x59453c424585c6 0x2b3c1bc4235846a 0x29e40d3425984a2 0xa9e52e81a68507)) (q (w 0x1db2154cacf1195 0x1a3c2ca42e58eba 0x4ec2a08acc85eb 0xc3e12c8b548277) (w 0x28ca1a6c0350ac5 0xd24079444f891e 0x11f61ab83ac88bb 0x85a259c24f060d))))) (q (q (q (q (w 0x369225ec6090192 0x193a263c5c90bb2 0x9c2264c6bd08c6 0x9c61638e3105fa) (w 0xbf62e685df11dd 0x37fa27cc31705cd 0x373a2a5c28f0e92 0x17744a345678066)) (q (w 0x116c56545958baa 0x11b22cdc2570eb2 0xd6c1be45b189aa 0x106c29d8e168b8b) (w 0x29946e28c5b0ada 0x5ac1c4843f0e8a 0x187e3968e2e8c33 0x19c2322c3550dd1))) (q (q (w 0x1b7c36c82c91cb6 0x1a663498627198a 0x331434c8a0d0911 0x1a6634986271866) (w 0x118c00780110891 0x11342b046a388d2 0x3c005885b0022 0xf341e289f08dbf)) (q (w 0x1b423b8a5e8ddf 0x1c4e3cb8e328e0b 0x2daa035c16900d5 0x17862f0875d0a7e) (w 0x126e2b084510935 0x144424d8c75128d 0x2b3224dc5950c4e 0x126c4a58a150b26)))) (q (q (q (w 0x14c4184856b0bce 0x385c1558041009a 0x10fc09785650542 0x2d244688a650712) (w 0xecc39e839911b2 0x394420d835902d6 0x15aa020c8db105e 0x5ac62d8619009a)) (q (w 0x254c1cd42ab94ca 0x15b2184c3f907d2 0x27fa24dc5f70a72 0x15322c9c79b02ea) (w 0x14fc3b685610d76 0x3d428586110eba 0x14b41aa862701ee 0x16562ea806711f2))) (q (q (w 0x2ca230cc53b10c5 0x3c220dc41b04ea 0x11246cb4759818a 0x3c0058011089a) (w 0x18ac6f388c30a4e 0x2c323b4c58d0baa 0x96612c88dd0222 0x365a2fecbc70bf9)) (q (w 0x2c3c1bc476f88da 0x6ec03381110576 0xd6470647b3837e 0x10f418e87f68f6b) (w 0x173429f855a863b 0x1f3c5678a8a8f6f 0x8d608f8a1b046a 0x17b23e2c4fd0dcd)))))) (q (q (q (q (q (w 0x20061da81a7103a 0x1dfa40bc1110bd9 0x2c6c59786f911ea 0x1be636184750ad6) (w 0x209e1f489530879 0x15b453d86f106f9 0x1f3c3e68acf14ca 0x211653288789073)) (q (w 0x20e40d348618f9a 0xb6c09486229073 0xc4c36588bf0f2e 0x13dc02386fb0efe) (w 0x23dc102856b0ada 0x71c56787eb165e 0x20a4416882f038a 0x5dc1d88a811afe))) (q (q (w 0x26a46038359083a 0x59408f8838808f 0x1c641d242db879a 0x133c2f148638e16) (w 0x1acc13844cf876a 0x21be3498b4d0dc6 0x39441d98bc11059 0xe843d4487d82ee)) (q (w 0x5dc69443a193b6 0x121c1d047a994ca 0xe862f783711352 0x10740bb8b451501) (w 0x116c039879c9113 0x27c12a80c30252 0x12ac5ec87bd0f42 0x3a92039c1c9038a)))) (q (q (q (w 0xbca039c0730a32 0x1b140398a3d0d66 0x292450586f914ae 0x22c45ba8a65060a) (w 0x80459788f510fe 0x15ac44181ed040a 0x255411085ef08ea 0x9fc579835107f6)) (q (w 0x15ac441882f073a 0x276c1ac841d02ee 0xd442f787f70d4a 0x1ce4b983a108ea) (w 0x1b3c110886f008d 0xfa43fb895512a6 0x282c1b883fb07f2 0x25cc52285ef1492))) (q (q (w 0x30f2023c73d00e6 0x11a039c5310dfe 0x2412023c7870612 0xd641d78177168a) (w 0x11e0238cac813f 0x370a061c71f1ba5 0x236c468882f14ca 0x1d42179c7370ea2)) (q (w 0x243a1cecae91c5a 0xb7c21943a180fa 0xfd465646f985ba 0x11e02387871386) (w 0x1e7635d82f70dcd 0x1ef60bb816b1229 0x20e40d386f71719 0x11340a985609073))))) (q (q (q (q (w 0x1a8c008800b001e 0x107443e487f8d7a 0x22c6243891c90fb 0x6b245ac7d3192d) (w 0x232e08f88bf995e 0x1a8a47ccb770941 0x241667a81030eba 0x40249cc75d19e9)) (q (w 0x4065a383990dfe 0xa9c03b81151c31 0x402153c70514be 0x237a080c2b70e06) (w 0x30243b642b78eca 0x96470687110e02 0x1c161288a5b0baa 0x25a41bd8aa51365))) (q (q (w 0x10f44e8842506b2 0xfa44a983f9090e 0x30544cf8a2b04a2 0x26e45198a99008e) (w 0x86c16d4765808e 0x256c46fc5ff05b7 0xfe41f489530736 0x24641fd893b0e7a)) (q (w 0x1c124a8c7691352 0x256e46d88d30f5e 0x1aac0888637119d 0x1edc3b683cf08a2) (w 0x9442ea875d0a7e 0x1ede4ad87508c6f 0x2532467c73d0d12 0x24ac4b585ff05b6)))) (q (q (q (w 0x1cf44a9839b119e 0xfa41fc83fb0ed2 0x113a16dcbeb1532 0xe6c3e989730436) (w 0xfa41bc89531046 0x255408f8beb07f2 0x28f449983fb04a2 0xb6e3b4895105b6)) (q (w 0x374c0d581110b29 0x15944ae81650436 0x1d4446d87d5127a 0xc2439e87691236) (w 0x264463b8a9907f6 0x1d945f582db1386 0x24343a842db808e 0x1494485847500fe))) (q (q (w 0x389c36886e70a22 0x2212227c5cd0bbe 0x1ea42b589d102b2 0x149653284750bfe) (w 0x2344292839b12d1 0x33d469787070ea2 0x1c8c60a86b30e7a 0xfa44a983f91372)) (q (w 0x113c17a806f145a 0x1fdc4a98a2d00de 0x267c39e83e905ea 0x26e43918c150d66) (w 0x44457e406f9466 0x1424373444f8ac2 0x16562908cc50a4b 0x1d963278bd30ac1))))))) (q (q (q (q (q (q (w 0xfa43fb8953097d 0x1d9435185210f53 0xfe438787110eba 0x1acc03785d50eda) (w 0x28ca037c04705b6 0xb6e037804715ee 0x1eda467c769123d 0x1e244ca89e9119a)) (q (w 0x1cdc16d8beb00de 0x1ede0378c811532 0x12442f088cb12a9 0x384c15d8973086e) (w 0x1f3c40289330102 0x175431b82590b1a 0x2fac345853f04a2 0x1bc4f889a905b6))) (q (q (w 0x1c1212cc6b91386 0x384a21bc72d159e 0x2e448780f500ce 0x10e4102832b066e) (w 0x17fc20a822502ca 0x1da449981bd12e6 0x10dc41e87cf0fce 0x270c4d48beb0baa)) (q (w 0x23bc345852113e2 0xb6c03786b904b2 0x1b3c34b42599352 0xaec19586e70dd6) (w 0x149c31bc9a90102 0x1db43ae8beb11de 0x148431b47058baa 0x1d7c12882e70e0a)))) (q (q (q (w 0x24cc40285d50eda 0x270c51e84370ed2 0x123a382cbeb1352 0x100c4aa811f045e) (w 0x1f3c3b489330e0a 0x270c4d48beb086e 0x96434589f1147a 0x1bc3db89a9147a)) (q (w 0x204709425985b6 0x127c04088ce8807 0x1ebc5a4844f08a2 0x11d43a888db11b2) (w 0x26bc4ca89eb0e46 0xbd45f589a30f12 0x10de2ea8cf50e22 0x276c21c8abb12fd))) (q (q (w 0x243c1d284150452 0xc541a0831712e6 0x148437381bd0656 0xb9c35184630da2) (w 0x270c4d48beb0eca 0x1654477431793e2 0xc5c17d82f70992 0x1d7c3ae8437148a)) (q (w 0x1cf4383870f0e22 0x1acc67a82f51a5e 0x1bc16d85d504b2 0x28cc3c4825a80df) (w 0xbca12cc06f008e 0x96e0bb85ff083a 0xa0a16dc4a91229 0x1ba141c5ff0436))))) (q (q (q (q (w 0x1e2446742f587ea 0x86218bc2f504b2 0x240210cc0d10c12 0x6ac288822d19a6) (w 0x11442a680811cbe 0x1f544a085d50ac2 0x1d4446c8b4911b6 0x91c3bc8b34886f)) (q (w 0x1db41c3856d0d56 0x10dc38887190a62 0x17541ff87fd0802 0x234c52d88db105e) (w 0x1cdc3a888d114ca 0x1a2412d896102d6 0x2bd221bc7890e3e 0x1bc4e384370222))) (q (q (w 0x1a243a888db0faa 0x9645f58789132a 0x1db221bc71f0e6e 0x19dc387862d1a06) (w 0x27ac14a86cf0e92 0x11445ac847508de 0x2582227c5d50ac2 0x17fc237850f01a2)) (q (w 0x16562b6856f0bce 0x5944b08aeb0431 0x1484368859502b2 0x4343b686b9185e) (w 0x175438885310a7e 0x2bac1d1459585c6 0x21a44b08293032e 0x44409e8151145e)))) (q (q (q (w 0x2d2421b8595089e 0x234446c8a5b14ca 0x1ff438f875111a6 0x26544f489410d12) (w 0x100439b83170f12 0x1bc12c83ff17d6 0xa8c4fd431785ea 0x17dc21c870106be)) (q (w 0x21041cb86ed0bf6 0x1f4c52d87ab1b8a 0x6ac66487cf0f9a 0x5ac505868b0102) (w 0x26a45f589db0822 0x8bc3fe8305147a 0x1cf420089551266 0x203a21bc9f10ed2))) (q (q (w 0x8044ff8b8b038e 0x1f443f28a651012 0x10540b284030f9a 0x8bc5248a0b0bfe) (w 0x2b6a227c0810d16 0x1656040868b1a9e 0x217c15186f100e5 0x21ac72a87750872)) (q (w 0x29944568b8b054a 0x213c421880b14b6 0x11d45ac885910a2 0x5a41e1879f148a) (w 0x12442ca815902be 0x11b400a844f12e6 0xc145248a0b17d6 0x11441b289f1045e)))))) (q (q (q (q (q (w 0x26a40408a3d0d16 0x202431b40739266 0x100c22787d104a6 0x28f44d4868b060a) (w 0xf0c34b8a908547 0x1c1c1518973003e 0x1ae429384650eda 0x25545f5856100e6)) (q (w 0xffc3fe82e30802 0x1da439e89330baa 0xc5c21b836513e2 0x1ce037825905ea) (w 0x594141811d089d 0x25544f8893312e6 0x65c409848c8547 0x2bac06882190a1e))) (q (q (w 0x2fac2b282a30922 0x1cf41828a3d1352 0xbd421b83650ed2 0xb8c200810d0a62) (w 0x1ae447786d10a42 0x1cc29f87110eda 0x17541ff83170ffa 0x190a039c06f04b2)) (q (w 0x113c345825308b6 0x59414186f10dfe 0x2bac00f83a28433 0x1f3c52d82188547) (w 0x8bc4d48beb091e 0x2b4414982a312e6 0x1cc088813d02a2 0x1da4499873d086e)))) (q (q (q (w 0x27c44aa87fd060a 0x100417a8317147a 0x1ce037825907fe 0x1b443708647070d) (w 0x1c442b086a30a42 0x30bc2ac8de68433 0x8641c284c90e62 0x34bc1ff87890ffa)) (q (w 0xfd43ae870f0d66 0x1754037807319ea 0x19e4547429384b2 0x192c3e88a4508a2) (w 0xe1424781e10e62 0x8bc04082190222 0x27c44aa89330ffa 0xfd454b82931352))) (q (q (w 0x34bc38787110eba 0xffc03986b319ea 0x1bc20082590baa 0x274420e84ce80df) (w 0x314c4b486a50d0e 0x237a039c9b91456 0x1cc51942198e6e 0xed412d407387ea)) (q (w 0xa4e3bb8e5084b3 0x1ba151c3c104b5 0x28cc57b804700e6 0x177c7134073808e) (w 0xbd648282a58b9a 0xb5c4c28ce305cd 0x1a54359870f0ebe 0xd4467187f685af))))) (q (q (q (q (w 0x1a5417a8af7062f 0x11c51980730d66 0xa2c338404780de 0x122438d874d0d26) (w 0x24003862d06de 0x1584228846d0c7e 0x1db4355837d0222 0x1754258875d0a7e)) (q (w 0xfec0a9407385c6 0x175436f800b0022 0x149c37342f58ed2 0xd4403982f50d72) (w 0x1db436b827080e7 0x24b2138c5d50eba 0x337c020436f90d6 0x394408a811f082e))) (q (q (w 0x1584228869b06de 0xdec088825704aa 0x1ae43b6871106fa 0x1b3c190827105ea) (w 0x296c45680730d86 0x234c468882f0f5e 0xed41ac85e311b6 0xc143b483510aca)) (q (w 0x10fc54c85d50fee 0x8b46c540418712 0x96c629895c80e7 0x95e3b4891b0782) (w 0x253417ac11f0bd9 0x236c49587af07f6 0x1da412b85e30082 0x166c15b40419532)))) (q (q (q (w 0xdd408f837904aa 0x234c3ea87af14b6 0x275c1e68dc111b6 0x1da421a843f123a) (w 0xade3fb83050e6e 0x2b840cf8c9103c9 0x14044c08bc7050e 0x274a0cfc2dd06a2)) (q (w 0x2a6402089ad056e 0x15943b487f7033e 0xb7412282108083 0x1fdc02085650cf2) (w 0x1061fa806f008e 0x34437f8b1f12d9 0x1ddc13983290ada 0x39441cc840b0ef2))) (q (q (w 0x5ac4178a65115a 0xd6416d88db11a2 0x95c12c83b50bc6 0x1a4c33c87370ed2) (w 0x1b441a885210dd2 0x257a12bc5d50fee 0x234453288790952 0x26b448e89d51b82)) (q (w 0x159454c819f04ae 0x1ba434986790e6e 0x17543fb86d10a42 0x1041fa876906a2) (w 0x2222020c04700de 0x1f4c03942578bfe 0x31c1be890f1046 0x10ac4aa8329023e))))))))) (q (q (q (q (q (q (q (q (w 0x9cc12b897307f6 0x1cb43fb8da708ea 0xade1ac83b302d6 0x122472d80070a8d) (w 0x2914349828b0ce2 0x28f41a88565056e 0xb6e4e187f705ba 0x179c1b7c5270c4d)) (q (w 0x18bc23a8b1b11de 0x1b3c1908a4504e2 0x28f41a882db0d86 0x1fdc0cf89db02d6) (w 0x1da449985650baa 0xdd636c862684e3 0x21f44b9849105b6 0x1d741fd876d12aa))) (q (q (w 0x9c433c885d11de 0x67c4ed893306a2 0x15943b485d50fee 0xadc52242719386) (w 0x148436886e90d26 0x67c4e189db04e2 0x24cc51e83510aca 0x1041fa87f70ed2)) (q (w 0x1b7a020c04700de 0x67e4618a7d0d72 0x26ba138c5270c41 0x373215bc3cd07a6) (w 0xb6e0ed8009027a 0x17542c68149033d 0x18bc70b8398833f 0x1584228863f0e02)))) (q (q (q (w 0x44408e81131662 0x20bc0b58dd30356 0x234c52d88db0faa 0x1cdc3a888d114ca) (w 0x17844a044038e3e 0x17b44b0811f0c06 0x370446d87af04b2 0x1d244ac44378e6e)) (q (w 0x27ac23783ef089f 0x86443c856b1282 0x179c301896102ca 0x258443c89ea891f) (w 0x101414381d30d32 0x123c2d683dd05ce 0x1db435d8437138e 0x17542b2875d0a7e))) (q (q (w 0x37044688a650e3e 0x1cdc4f48687135e 0x1b0c43589ea886f 0x261442e86e70d26) (w 0x1ae4293876d0ebe 0x23444568437185e 0x1a1c3b4891f1b82 0x26bc4f487370baa)) (q (w 0x14c5e782bc886f 0x21a4162805700ce 0x1584088813d070a 0x271c2ce828708da) (w 0x1c7c0b2821b0546 0x2402151c9e90d0e 0x100a15ec22d1ac6 0x3f443443858782))))) (q (q (q (q (w 0xe144e3859d15d6 0x180c2d681d7057a 0x1db435582a312c2 0xa84258875d0a7e) (w 0xc14200894113be 0x17541ff87fd0676 0x271a07ec9e90d0e 0x23443a883c11602)) (q (w 0x1b0c4f5886b115a 0x34bc37386930e0e 0x1ae4293885d0eda 0x247c34380fd185e) (w 0x27a438f8737033e 0x175421b87fd0676 0x280c23640fd8f12 0x2a5c0a48cf30e32))) (q (q (w 0x1dba0cfc5d50b1a 0x27aa0ebc5d51a8e 0x96443c89c715be 0x1824284850312c2) (w 0x1cdc6e088d114ca 0x26bc3b4891f198a 0x27a4343871f0baa 0x7240e28e288547)) (q (w 0x80422d8455008a 0x296c3bb863f040a 0x21ec6ea8b1b03da 0x21e40b2821b1106) (w 0x71623a862f0bfe 0x271c1e08a4f0ea1 0xa24194840b15d6 0x1824068850f091a)))) (q (q (q (w 0x27ac23a81c512c2 0x1b9c37486ab0d26 0x250448f833b0da2 0x10041ff819f0ffa) (w 0x1cdc2b286870546 0x27b429084eb095a 0x1e244f4871f13be 0x9c447740fd81fa)) (q (w 0x163408c88c30c22 0x31b40f941198baa 0x255441c81110ac2 0x8d4258853f0b52) (w 0x25cc308822502ca 0x24cc1e2873d0baa 0x8062f385650232 0x5640b5869f13b5))) (q (q (w 0x11d419283211636 0x1a4c52286d50c5e 0x1b9c37586c30cf2 0x149c3b6875f130a) (w 0x179c10084910d72 0x4644998a3d0baa 0x113c4ed42018aca 0x11bc23a8dc5148a)) (q (w 0x1f47098a5f0f9a 0x25541f78d63121e 0x17fc20a8165046a 0x1012138c3c5044a) (w 0x16b43b683dd0d76 0xa262ea875d0a7e 0x2bec3ce86930da9 0x1db4723875f05ce)))))) (q (q (q (q (q (w 0xa2447786b90a4e 0x37a447742898baa 0x9c44b982890bc2 0x27c42ea89c30402) (w 0x159408c89330e7a 0x1f44c781a48403 0x9c140890f0ffe 0x1bcc05c8045081e)) (q (w 0x1f540f681c5040a 0x2c6c44186c5105e 0x18bc23a88791baa 0xa8433c8693148a) (w 0x25541178a491416 0x2c6a022c165082a 0x18bc33e81c588ea 0x1ba436186cf148a))) (q (q (w 0x1db430e86ab008a 0x594258875d1186 0x27c451e89730c22 0x159408c89330e7a) (w 0x1ff419d83050802 0x10407e820107fe 0x179c03780470baa 0x5ac16089da84e3)) (q (w 0x291431784751636 0x1b9c33c86930d86 0x124435c852710ba 0x24cc51e85e704e2) (w 0x1ff419d85650232 0x11c02080fd0402 0xb6c2d6427180de 0xa06477875d0a7e)))) (q (q (q (w 0x1b0c522862f0389 0x217437386790d26 0x59414086b90a4e 0x100451e89730bfe) (w 0x17543fe833b05c6 0xee40b588f8838b 0x243c23d807d13b6 0xa06288852d0dba)) (q (w 0x11bc23a8b251489 0x19f41228a448513 0x189c36e82890502 0xffc3fe82e30aca) (w 0x17543ae876d06ea 0xa062008955045e 0x714140836f11dd 0x464499820104e2))) (q (q (w 0x27c451e85d50aca 0x104037804701fa 0x375404f82a68233 0x1ba43498a4508ea) (w 0x25541f783050676 0x5941e28225046a 0x14244b987691266 0x282c15085e70c12)) (q (w 0x270c29089f1147a 0x4642ea8cc50e7a 0x1bc023804101fa 0x18240228972813f) (w 0x27c429084ad0bce 0x33143498cff1266 0x1b4437486e70d56 0x67c3fe83050676))))) (q (q (q (q (w 0x175404f840107fe 0x10403780fd147a 0x11c08c8521095a 0x33d416b89048083) (w 0x11c2ea8041008b 0x1bfc58f404180de 0x5ac080404790be 0x379a037c27b08ea)) (q (w 0x4140a9409f8b1a 0x4065d98e5081fb 0x1a8c43f89431b2d 0x3c22641198baa) (w 0x4ec35387110372 0x175435181191b2e 0x4ee18489648233 0x28720cfc4871399))) (q (q (w 0x1040978a150f0e 0x7161288b208373 0x714100c3f51369 0x1d4446d87af1336) (w 0x1a1c4fb81b917d6 0x4bc50b8a1d0e6e 0x104097819f0082 0x8d63c489e2838b)) (q (w 0x1040978a1d038a 0x4bc12c8200838b 0x293c3bb898284b3 0xa06629896484e3) (w 0x1043c489e304b2 0x278a12cc687025e 0x9644e68789090e 0x27dc0e2812f0082)))) (q (q (q (w 0x4bc0208a17143a 0x1be3a2806e838b 0x1eac532846f1809 0x6ac13987cd0ce2) (w 0x9660b587451992 0xcc2037c68500dd 0x231446888ad17fe 0x9ec23a868d0e6e)) (q (w 0x104097899b0402 0x7460e88bee8403 0x74450c8201033d 0x10450e81b9038a) (w 0x10450e8235025e 0xb946d24201825e 0x21743758521098e 0x4bc359869506a2))) (q (q (w 0x10410081b9038a 0x2874020812f046a 0x1fda020c041025e 0x105c40841b9867e) (w 0x3cc17f8026838b 0x33d43878bc48403 0x11142b442898d66 0x270451d42a38886)) (q (w 0x10a40c38b92854f 0x27fc0b78592857b 0x1d603a8ea082df 0x1e82160c16b1a95) (w 0x192208ac123022a 0x15aa16bc4d909aa 0xb6e5328c5b0cae 0x2d92172c6811379))))))) (q (q (q (q (q (q (w 0x1144398432188ea 0xdbe0cb83ac8663 0xe160b583c1034d 0x361a1f7c0771961) (w 0x175402244038a76 0x260c1c88662808b 0x9c44684391915a 0x10de10d81aa84e3)) (q (w 0xa641b7444382ca 0x32fc3818adc86df 0x1116128868b08ae 0x35b2227c15115fd) (w 0x36542bf446d82b2 0x123658086e688f7 0x2922247cdeb0ea1 0x1b3462540e781ce))) (q (q (w 0x39e07389d68953 0x3a5a264cb170aa1 0x134c050427584ea 0x13bc37f8568899f) (w 0x18c14d44d389e2 0x1d9a14dc66f0cda 0x4b42e1837d1612 0x1cfc6bd44ef8e52)) (q (w 0x1cfc2ff8d1e8a63 0xe6c1f289528a77 0x1a2c06f454787e2 0x37e3938457169e) (w 0x170c19f8b4b0ecd 0xfcc3478955187e 0x270c38080df147a 0xe7c61c8ad7148a)))) (q (q (q (w 0x28cc3aa872700ca 0x1e144f8841d0f06 0x14cc0128a5102ee 0x21ec4718a5b1556) (w 0x2d744e140df8a76 0x1ec452282630caa 0xc0429082450b1e 0xf6c37186e90866)) (q (w 0xd4401e843d0cf2 0x1dfc36180df1352 0x21ec59789f111ea 0x10742ff853b0f0a) (w 0x376c2998a4912e6 0x1e0c51987550aca 0x960128a5113b6 0x1c9c0968d5718bd))) (q (q (w 0x37e2e48624807b 0x9161e683b51239 0x27921cfc0411425 0x8d229dc7890082) (w 0x33d4508423587f6 0x161c1fd853a8ab3 0x335a11ac0df046a 0x24083856119ea)) (q (w 0x41e1ee876d03b6 0xfc03b8359134d 0xf346e9848f1396 0x33d451141db8e46) (w 0x5640d445618d0e 0x31c4ce82170102 0x1f544e789090a02 0x76c46d8359045a))))) (q (q (q (q (w 0x1ccc2b08dc11396 0x101408381f50856 0x16b41ee830105ce 0x14fc08f83cd0eda) (w 0x27e44a48927136e 0x8d42e4875d1426 0xfd429d41078082 0x358c4834107820e)) (q (w 0x1ccc247807d03b7 0x26d408f83cd0e46 0x15643c489e307ea 0x101411681da880b) (w 0x41c2c38925128e 0x37c2e4875d046a 0x16342c5839e820f 0x271a083c0df020e))) (q (q (w 0x23f20edc3d30782 0x240211ac237044a 0x8d611a89610446 0xa0a031c0630759) (w 0x2b22141c73d02ca 0x115c646439f8e46 0x140628286e6880b 0x123a29dc6070c4d)) (q (w 0x7444d145598102 0x1ee03d8e6483a3 0x7022b0c74b1bb1 0x19da2b4c1570126) (w 0x164e3a3857b0e2a 0x60c2b48c1b0015 0x17642c58cf7031a 0x122a2b4c5c90bba)))) (q (q (q (w 0x2e9a2cac4fb001e 0x2c0c13d88db083a 0x16439988c506b2 0x10b400585970262) (w 0x5642e485d90ee2 0x38f42938da48b53 0x162c31286011bce 0x135439884068bc3)) (q (w 0x24ec5ab8e0d09b2 0x17b41bd812d048e 0x1ebc1fd83590e5e 0x379c5f585e311b6) (w 0x101c0e88170880f 0x74429388ee83a3 0x18943008de71c7a 0x1620e8c5e10b16))) (q (q (w 0x379c24381d10a4e 0x162c31286011c7a 0x101e29380ec83a3 0x18946f3860103a2) (w 0x13662c585691c7a 0x379c71e80ed0a52 0x7442c586250c02 0x1d1c2d441d18a92)) (q (w 0x112c2268ba90af6 0x186c583800f0022 0x17242ec858b0a46 0x236c3d785ec8ad3) (w 0x2d5c346812d0bc6 0x18143b8859700b2 0x17642c584870c52 0x136202cc5c90bba)))))) (q (q (q (q (q (w 0x7442a484870ad2 0x164302842c8ad3 0x162c0e885690c52 0x181463984d880b3) (w 0x1642c585d5098e 0x7443b485e083a3 0x1814639405980b2 0x1661fa805883a3)) (q (w 0x6bc2458c610021 0x7944378d9f02ae 0xb741fa858b0ed2 0xc941fd8be705c6) (w 0x6be02c8339087a 0x17640f2c5271c79 0x2b3c2f641af835e 0xe5c4328829025a))) (q (q (w 0x1cfc1da83cf06b2 0x2b442268013113e 0x34540ac8183112a 0x162c24381af0376) (w 0x10f420583fb07ea 0x35d20d7c0590672 0xce45f381af01aa 0x37a02cc0590b16)) (q (w 0x1643fb40d58c02 0x26d202cc58b1836 0x2eea06fc7210e46 0x2b0a0d7c76d0e0e) (w 0x65422442e38082 0x640d344c7833a 0xfe421240198356 0x15a62148ab089b3)))) (q (q (q (w 0x35ca1c6c6930719 0x1e645c445a98e32 0x53c69c45e184d6 0x112c226857a829f) (w 0x18763c488688bf7 0x315a310c00313c9 0x17cc15d46379b3a 0x217a15dc33700fe)) (q (w 0x4022f9c5390bee 0x1bfc59b410186b2 0x1044db45f7888a 0x191e35981e08c87) (w 0x63c2d58d0b0b01 0x16ae2c4853d0e96 0x126627884730931 0x1d42278c6bd0c9d))) (q (q (w 0x10744bf46558d06 0x198e27d848a8caf 0x29fa2fbc1270bed 0x12dc4104677876a) (w 0x175c2b144b79036 0x1a5e26b86248d13 0x180434cc5c70c49 0x53e2eb814e8d37)) (q (w 0x1d2c0cd84290759 0x162c0c48aec8d3f 0x45c092879e8d4b 0x4960408dbe822f) (w 0x492353c5870ab5 0x163434441258792 0x33e30480ce8d13 0x1aee097872714a1))))) (q (q (q (q (w 0x1af650e812f03d1 0x27c436bc04103d1 0x1b760208a508db3 0x223a36fc28d0589) (w 0x4ca382c137028a 0xe2421f830b1ca2 0xc2e24084a88267 0x19221a6c0390699)) (q (w 0x182c6af471f8d6a 0x22141b582e68e63 0x215c0b18cca8e9b 0x15f23afc11f079a) (w 0x32ca3b2c5050a12 0x1204585476f8102 0x174c11f47758e8e 0x1ede31989228f3b))) (q (q (w 0x33323f2c11f06f1 0x36bc37447e78a82 0x210e3468e709027 0xb62230c4c308c1) (w 0x72a42bc6471646 0x1cbc2a9855108a2 0x21ae3008d5e8397 0xb1a305c60b0d45)) (q (w 0x173c2ae486f86a2 0xd6425b8e0c90fb 0x1a260a1868890ff 0x22262a0813d0ab9) (w 0x227e37e870301f5 0x2ea245ac1211169 0xb454248cb8c0e 0x1a2468a81c10aba)))) (q (q (q (w 0x1a5437546898bae 0x171c07648cd8d6a 0x237e19380d8919f 0xb9a219c3db0865) (w 0x64c2fd48f9864a 0x54a0c9ccd10332 0x3f465d4199800e 0x10b411f80ec920b)) (q (w 0x101a486c0d51836 0x86c65c44078a42 0x18ac3008406922b 0xc0447c493b8c4a) (w 0x23e61ed86eb0dd2 0x233a4a1c643153d 0x161c49d8c1b0f3a 0x24ee23c849e919f))) (q (q (w 0x2536370833f0da9 0x34ca481c4851205 0x9d22f7c5ef0e4e 0x2534375495186be) (w 0x17a623785e8929b 0x11ee214819b08f5 0x1dec4acc33f07cd 0x2bd45be8a8292b7)) (q (w 0x233e46789b892bf 0xb62185c7470615 0x16124b5c6a30d6a 0x237a4b6c19b0e96) (w 0x1b43cd450d8a1a 0x16242bd48df80ee 0x1d2c682457b8a7a 0x1acc42b89909303)))))))) (q (q (q (q (q (q (w 0x260e1728aa70d1a 0x11024c2c7470af5 0x337223cc47908e6 0x1e244e149898f8e) (w 0xcf40638200931f 0xc2e347830a932f 0x35aa4d0c2ff016d 0x6541d449a7890a)) (q (w 0xb824d9c74b06da 0x3a7c5b342e186aa 0xbe60a382f89373 0x233a4ddc14717e5) (w 0x270a467c9c30f0e 0x173c5b540eb81d6 0x6660068198937b 0x3b6300860501d9))) (q (q (w 0x2cf22e7c5cf1745 0x1ebc09689c1962e 0x27364498aab112e 0x134a4ebcdbd0ab9) (w 0xbdc27c44d389da 0x47c4a442f787b6 0x23fa27cc9b7124e 0x180c05149b780e6)) (q (w 0x119405484e893ef 0x56c0b0879a8153 0x2b1419283ac93f3 0x31124fdc749052a) (w 0x1c6a501c3db0216 0x18cc3a48a0307be 0x9a41734a0386ca 0x281e5018633052a)))) (q (q (q (w 0x19bc1348b0105cd 0x18cc3a48a03140e 0xdc57f4a0386ca 0x2e6c5284a0784d6) (w 0x1844fd87fc941b 0x18cc1b282991246 0x2194097888e93f7 0x2b42432ca0313f6)) (q (w 0x27ca4fdc8870f02 0x12244914a118f12 0x1ff414a8ac50da6 0x1b4e3198865000e) (w 0x248a432c63304d1 0x18cc3a4829917ea 0x1b4c50189fb06ca 0x1b4e1b28633140e))) (q (q (w 0x14fc351871f001d 0x1841d683e30e36 0xb9c1b2866b0912 0x1b4c31985f104d2) (w 0x27ea335c6cd0e92 0x112238dc29904d6 0x1c6a38fc64d1712 0x19cc14c871f0d66)) (q (w 0x1b4c3198a030cd6 0x1c7c64a86490e92 0x18cc33586730532 0x19ae3a486d31406) (w 0xa64225826b0e3d 0x280c319866f0cda 0x19ae33587490da6 0x12163a48485106d))))) (q (q (q (q (w 0x112423386cd0015 0x9ac35989fa8da7 0x2c4c369864d0c92 0x19b414a886505ce) (w 0x280c1b287490ce6 0x19ce319866b090a 0x119c0058b131915 0x2194225826b0c9a)) (q (w 0x121450183650e92 0x19ac33984810c66 0x19ae2a18b3a8c9b 0x9ac005846709e1) (w 0x1936347864c89e3 0x249a1b7c74906dd 0xf2339c925025e 0x4bc51346d38a66))) (q (q (w 0x51c25a471b943a 0x47c6fb471f8272 0xb6463f8646906f 0x13409948658d66) (w 0x293c1c283930032 0x236c3ea882f02d6 0x366424585808033 0x36fa099c9170e96)) (q (w 0x14d42a94385879a 0x212442687c310aa 0x171c2e988ee8f87 0x1aee39086ba9093) (w 0x133a152c5d50549 0x17746b142f185e2 0x18663a28618899f 0x1782037c3bd00dd)))) (q (q (q (w 0x1cac5cb45e182a2 0x15a60cd85688e8b 0x3282254c68f0951 0x14fc4de484d8e96) (w 0x106e1d8841a922f 0x1952493c68719f5 0x1cac20246558e6a 0x17de1e485f6880b)) (q (w 0x147a4dec72b1bb9 0x1c1c1c6451f8e52 0x64e3a38192871b 0x23e2190c6850641) (w 0xf5442148f985ee 0x27ee0c58df09087 0xb02120c6c50481 0xecc08042c18766))) (q (q (w 0x134e3a084d28203 0x1dba3a0c6b310ad 0xa8c4ff476f8d0a 0x27fe39b8a2e90af) (w 0x166a1cec7430739 0xa8c0b7459b8e5a 0xa8e3a1839082df 0x26221c8c721091d)) (q (w 0xc6406c49898e86 0x291a18cc0f701e2 0x1d3c0014a038d02 0x97c26883d08e9f) (w 0x134634089d487a3 0x275649a81271389 0x98c1f28b4d10dd 0x302a503c63304d2)))))) (q (q (q (q (q (w 0xc5414d4a1b978e 0xf214dc6e50cde 0x1a0c52346e5913e 0x28be2e58626913f) (w 0x1f5a518c5210a1d 0x1f2631987c904c6 0x4bc628856505d9 0x36343a989348faf)) (q (w 0x4bc3c08b9b06a2 0x1f5c00186790522 0x4bc2a487c9153e 0xa4600380030cf2) (w 0x26aa3e4c68d1329 0xa443c087d78d1a 0x2ab2148c003025e 0x4bc1488a378f02))) (q (q (w 0x28dc00142918006 0x149c1e84a37825e 0x24d421e839b11f2 0x271461c89750ea6) (w 0x27745cd8a0706a2 0x18cc3c087d70a96 0x15242b28291146e 0x1d3c0018679025e)) (q (w 0xf463c08a028523 0xa46001812f0522 0x22522a5c35102e1 0x112e225844d0ac2) (w 0x6b40d5816710a9 0x1e8442a815c8ac3 0x1b62b0807700da 0xd641d9872906f9)))) (q (q (q (w 0x15865e383a482bb 0x27c44f1829113c9 0x1d4e3948a888e9f 0x12de12884b71641) (w 0x9ac13181ff0535 0xb640f086330e8e 0x1a5c60c41ff8d1e 0x15c465426b8c0e)) (q (w 0x1a942c58c2d037e 0x181453a429b8312 0xdac1b182e68d2f 0x1044ab48558e2e) (w 0x287c1488a289197 0x28de2c6858b140f 0x18a234cc6030d31 0x24ea51dc62509ae))) (q (q (w 0x12645b386a911be 0x1bd637a85350a6e 0x397249dc07d1221 0x8bc4ab4a4f8d16) (w 0x29762eb862494af 0x1552533c5d30145 0x171c53345558dfe 0x1f0e3e1847e94cf)) (q (w 0x111443b87011701 0x17de09382510bee 0x29ce5558a5b1551 0x29d6573870115b9) (w 0x74e0e985cb0b59 0x25d2138c2710ea1 0xd0c16345cb883a 0x1a5453bc26307ca))))) (w 0x1c8c53789c514f3 0x28441a7843c94ff 0x34f94a2 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,66527433515093),(2,1805979735667294212),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(12,62642323688353158928229777336067915801),(15,824246153117728888),(17,102762974694719631252422661),(18,819742001653801045),(19,62871669684270893469147278),(27,8560320698774942154901),(30,37782068178775651660480541),(32,2072663),(33,56830500705233119013845760232084766727),(34,1139536614907355305),(35,108211478923908868997890135),(39,124824173590529663033212935),(44,1139534415212847257),(47,118758464233607),(49,74356280566225577106915463),(50,15099961385),(52,1135013221251383324),(53,84628017358716988960219143),(54,1012719580079057849805760102425),(55,463918594066292761),(56,84627205701971148200394772),(57,10330428898801078157329),(58,123615875086324775648419849),(61,84626873593024926529536017),(65,389329884951174371177438964367626783047694),(79,1013430876733300889),(81,1135026966690889852),(84,71334740884036637108084869),(93,9076662876011016405140),(94,389300641935207681905832873525591345864708),(97,2454463747326921275544914467405844),(103,8301967165713808564359),(106,1139534415481471191),(110,84931392511760914035556374),(111,116560313131125),(112,123155503849496),(115,876598),(117,15033860148),(118,8302039254097393516596),(119,860283745827127432),(125,37783433354946641343717405),(126,6641530511650326749316),(128,35062058781546488552169492),(129,1139536614571671721),(131,9335065933273679994964),(132,67102135271649454511538321),(134,116010960257179),(138,15089733919008555704326),(139,14942245541958624911366),(140,5132016674271986428058218142269592),(141,1139537713076445341),(146,10330559516385485201430),(149,1013432525731913848),(151,16979255381),(152,1035947774888738918),(153,534855084482648918173072826518),(154,707149264137011320),(157,1139527266909978654),(167,1013428127954018461),(170,7822243731756700311687),(174,11363757329598631845908),(183,119998505701174801837842436),(184,125355600846953),(189,74357461319992923332534415),(190,212945636025492529259076435972),(191,716156463525953656),(194,9297875169613139968124),(200,9297983259302731743356),(201,8523395679932774604932),(204,810733705035423879),(207,1139527266909978678),(215,76473265944738765915865238),(216,1013430876934234232),(217,762606125114837128110189740037),(220,16980123825),(222,8302025739450220535928),(226,14905446627756126617644),(229,6896781912778774820653509634334740),(231,702645112807268373),(232,1013428677844263057),(233,75566165760667020611018909),(235,76472970819351584565772492),(237,864791192133902361),(239,968389931113570457),(240,129757876101284),(242,1013430876867502233),(244,16912416833),(246,3547423),(251,126451890970695),(252,972878135497531540),(255,589330793846625478553500041397),(256,7674764365754650468494),(259,124807321936022),(260,67405731727066671241920652),(264,126459139006569),(266,106114214781085),(268,4464503908144431472665),(277,711654512695975969),(282,864777999537676313),(286,13872960433317118541877),(287,123709823844557),(288,3837386691975114776598),(289,139103322177741),(290,819738703185780789),(299,3210048751589394915359),(300,39549238965583888980497417951418458120),(301,36574286156389826911723551),(307,12953567377),(308,1044961022799421613),(309,1013428677844246687),(312,164716274055689080510213673254465759813654),(314,2150098843603716459575852614696964),(316,1013431426018943096),(318,732891939128536606404528775175),(320,9335007370532249829406),(321,26297162094864896425664532),(322,10847144912193109417990),(324,9335097462319429984424),(328,123703179010133),(329,11437481273091007356953),(333,1013428127484076185),(337,1022571721747150195295640870967),(338,1139532216055480416),(339,139092516306972),(340,1032474637598514405937420509204),(341,8376887734489120849310723657113604),(342,123709958062225),(343,58035486812987758201766036),(344,12885926008),(345,864796143896592540),(346,106115154436246),(347,864790092622274585),(349,257511175503576324164628512785),(350,9076667379609167405107),(352,84628017354219986402648089),(360,1040449173949063318),(363,1044961022799651021),(364,129757876101316),(365,1022570210552941656464167460886),(368,1071986468787331217),(369,8053858391),(370,1035926878462746676),(371,12483674284),(374,1040457422366761129),(376,1207024624592855044),(377,2454458795566506019234866140733462),(378,11363739315200122396697),(379,1564849),(380,7969952822022145908869),(382,1139532216055480440),(387,49187399129987718734583325122975825926),(388,16980123807),(389,127008962699471),(391,250080814852660957329867571208),(392,6198808653876867432469),(395,9335115478366334492841),(396,62871743390167550533894278),(397,12953510069),(398,139101174366375),(400,12101528030948404568089),(408,9335115476717939228741),(417,106115355779241),(420,106115355779217),(422,990910679572848773),(423,1135011571044589692),(433,125909249401001),(439,8523251546600273862791),(441,9076843046387410395302),(442,1076490618170753244),(443,139101173907484),(444,1387139475112755220),(449,689132664657707060),(450,84629271867924987003453448),(454,1139548709937578153),(455,119688268305299409180672066),(456,2454463747326330979734555761737736),(457,11437260579666835849238),(461,106114684649631),(462,299614738804488097711115255830),(463,36573843357952170841579545),(464,79172890468361),(465,104465886920854),(469,1107989974220185750),(475,105565330546729),(481,8523220018653901873302),(483,1013428674085757048),(487,9335065929974743187604),(488,138553901129833),(491,1013429776952729720),(492,15385134030717125541914),(496,1013431976714690705),(499,12953436317),(503,12101532542244747419653),(510,12148129949),(513,12618104422856248205331),(514,13134568226422474448981),(515,1013429776953016372),(519,93696104744499372198453273),(525,11437512780696078639145),(528,123709823844497),(530,106115691282591),(534,9335065932723052249140),(537,105015575691422),(539,84626873547987830744203272),(541,972894627769155717),(543,1491011),(544,32039855016569794759639046),(545,84628017358711491200753672),(546,30528992889944591942623252),(547,1139533863979843638),(548,108311694327940),(549,65289927048272686871511094),(550,116008275722372),(551,1031441424804364421),(558,7674714831655569309836),(560,11953940565911451246596),(565,116561924366468),(566,7932955736241568268311),(572,32040334654437557770166290),(573,74357129233564151250870431),(574,9076653868810755031091),(575,12027736550504854511622),(577,8191327264457945718919),(578,8560329705974398378119),(579,16980123831),(580,117661570228358),(581,126457663250566),(582,74357645706351824906617007),(583,2454463750953809414853244248817672),(584,1013432525396369528),(588,886464204399440708808225710148),(589,1540295949854367766),(594,1139538264443338925),(595,11474338740137988890665),(596,1108012517295775942),(597,15053020595190753755202),(599,112709740839044),(601,402943173672859391873706653453362273501189),(602,113809252466820),(603,35062649252997782615531561),(604,3969701444668359264244805556172129060753260593),(605,120406322233476),(606,8301967182756440096913),(607,1062963875161702575),(610,11363577186163427287069),(611,968382234062151812),(612,841892318282227916377193619476),(615,1139534415682314385),(616,1035927977974374454),(617,108211478896886720404004943),(620,139101174489247),(622,84930507207660813119053849),(631,309521886043722871594081992733),(632,76473007717344430653874309),(633,7121258456901495808087),(636,7896017197252722999317),(639,129757943029936),(640,1062963875161890992),(646,131402243891334),(653,138551350992960),(655,93091900048575593386975273),(658,1062972121566273712),(664,1396146124611641369),(669,1013430876867526815),(675,12953493663),(677,1026926829791813737),(678,108313439338637),(679,1531274456545656852),(682,129661574244201025952579604),(683,10330469446041131450385),(684,2454463750953809414858192520945684),(688,9076667379610442629286),(691,9261256434028138045573),(692,968380035039117471),(693,1540282755446259734),(696,1860038328989564950),(701,9076798001594171441305),(702,999917878962077846),(705,100059383767081),(711,1044941228167471268),(713,71939609662750368669941926),(714,1035947775090065607),(715,981897982156013608),(716,14610298719827592028177),(717,881506399096678743858462490629),(718,959367338091946117),(719,12986944727088527310875),(720,126035128804232467466305562),(724,972894631259168916),(725,8486470664936548933766),(728,125358352932996),(732,1139534415213011077),(738,11363716799401210322964),(741,1134993975837974583),(743,8080633258427125235852),(744,1139531116677685405),(752,1044961021927006341),(753,1693419987324559413),(756,108206203155103788065808425),(757,14610298741271156064322),(758,1387175209375014932),(759,37782510945686461540909076),(760,1044962122311065775),(761,188023401308247),(763,3726625139647538602009),(765,74357129233564148096352388),(766,1040437629076996246),(773,69219231389185426411004063),(780,1540282755446136851),(782,864771401797632121),(783,93091014604860055328464916),(784,7896071221203576725568),(785,11363446580124294914068),(792,815235655193903188),(794,15436906723),(795,609136625549164755797656281223),(801,139102583685172),(802,1071984268623224977),(803,139103724937380),(806,127008962437301),(810,13872496542763081728041),(811,11437445226701668032543),(812,15033409656),(814,9076622342513382047892),(817,126457864577158),(818,131407277514886),(819,7969952822022145998981),(821,9335160511064878801074),(824,1071984270166769830),(825,1139528367697231896),(826,10330428896601853558791),(827,93696215663658443332821014),(829,4464598511229094789156),(836,8302007727797335957652),(843,1013430876934693071),(844,1013430327178862751),(845,1013430327178879189),(846,752181411314696312),(847,7932969247040450379935),(848,15033368641),(849,1031444175731146949),(850,1013428126947205273),(851,8302025743299115630788),(852,32039670540121858879045636),(854,13134644787616005505101),(855,83566709350441),(856,1639378441399271468),(861,7852449877),(862,116556286320705),(863,12618104421206980812825),(864,1135037413527748780),(869,1648378493358686254),(873,37782141979262745380798493),(874,131407076245678),(875,8053776449),(876,12885885015),(878,8322482263),(879,6752301057431852613767),(882,37782916742528135034478621),(886,11437508280944943357974),(887,105556941905945),(890,32704756601788517444756623521200286777454201348100),(892,105015575683230),(898,7896021699202881994838),(905,3300651863796167059305211869282711465090924548),(909,139102583947384),(911,959380530352267398),(920,9076784491345179041942),(928,9335092958719265833129),(930,1603340298196131925),(934,9076667379610174193814),(935,1013427578131185728),(937,93091900048575593386844185),(939,19608465912768791294706374096405577748),(940,7674561686727914750087),(943,36572035423901214126088217),(946,1076479072627450006),(948,139103322153113),(951,89464310932993561550159897),(952,1139534415615606904),(953,116561924366501),(954,8523409190731657134287),(957,106114684543133),(958,8191223658023794983062),(969,1751936540138848260),(970,11437233557518174904345),(971,1769950938648330244),(972,124806717800596),(973,1787965337157812228),(974,123709555384525),(975,1823994134176776196),(976,1842008532686258180),(977,959366236768223379),(978,14942295089804420415504),(979,15385052987366054699085),(980,1139540462057152705),(981,3383607),(982,15237560078127449128986),(983,3547445),(984,9298230997419579277484),(985,4381379329379337548483370460454948),(986,11363649243757465215017),(987,8560329707622524969126),(990,711652309847171095),(991,1135032458745126981),(992,3547409),(993,31058203380799874763892377250311063347374797824006),(994,1071986468653228208),(995,108203214755541699262603271),(996,864783495552901184),(997,9297920205609078169724),(1001,3514649),(1002,3547417),(1003,1134999473396588649),(1006,108203214782563847118823462),(1007,3416349),(1009,3547421),(1010,11363446580123690835993),(1011,972894630655205523),(1012,7896021713497137275014),(1013,3514655),(1014,113260906021007),(1015,9335047902374241239068),(1016,3350817),(1017,1139538264443093156),(1018,3252517),(1019,16980123822),(1021,3252519),(1022,16980025518),(1024,36572035423899014700122132),(1027,1112507869511753861),(1028,3481897),(1029,3547433),(1030,106115624247441),(1031,1783483730447679532),(1032,1819512527466643500),(1033,71939646596776407676010630),(1034,9335097463419545591984),(1035,1387190606967005237),(1036,16926916991623802107641876),(1038,2531609),(1039,3449141),(1042,2150190453584585897409895756611588),(1043,16980123838),(1047,3547447),(1048,68916815471344631917691028),(1049,126035018231867610875183154),(1050,968391031027835033),(1051,84626873647067022546313224),(1052,232759023588502154495169576980),(1055,2109531549725297279084583350173704),(1057,10921017453581997211673),(1058,1860043276791570457),(1059,3252549),(1060,1013431426489106552),(1061,3252551),(1062,7932955736241568268447),(1065,1387155418165714969),(1066,1031424931995697321),(1067,119998505701174801837768708),(1069,1026940575633998021),(1070,1139538264174731440),(1071,1540287703718486098),(1072,1265568125978664985),(1073,116011228913830),(1074,1139537714687484116),(1075,262472305868950137102397882384),(1076,864771401797632064),(1077,9076811514592278274198),(1079,1044941227764793508),(1080,13134536697924198768681),(1082,37782658488111102899331101),(1084,1540287703248265241),(1086,8080646798916378140820),(1087,3800484173536549052457),(1088,1071984269764190384),(1090,9076667379610442629270),(1091,1134987379439861884),(1092,990910679572979859),(1093,1035927981732978822),(1094,89464975227449398050234376),(1095,963850593599782998),(1098,819735405523927094),(1100,107598678058758090038738980),(1101,684627416702812184),(1102,1008886589873487968),(1103,9298194909241751183401),(1105,1013429776952918153),(1106,309521885896220999690804895785),(1107,1139529467276435661),(1110,3383655),(1112,1139516818797805592),(1114,129660430352385630879850521),(1115,37480722203628425615786021),(1116,810733705034899477),(1119,16926916991623802107625480),(1121,139102919524565),(1122,1693419988264067113),(1123,92362802372633),(1124,124826092412252981700476978),(1125,85770229178396),(1126,1031438677635891369),(1127,118211795648564),(1130,128150748948012475185659933),(1131,819738703185846329),(1134,126034354072493372568150057),(1135,1787965337627672585),(1136,3136194219649335025689),(1137,3416445),(1138,419247152002633911266214393359404347064326),(1139,8412530547011919970441),(1142,3383679),(1143,119860593524856),(1144,93695551328666361425813529),(1145,824242854582845560),(1148,15570960575),(1153,8523368657785120546951),(1154,4624924244112600478662396315099268),(1158,9335065929974877159476),(1162,16926990787606746713235464),(1163,9224371956382870790301),(1168,968373436022988947),(1169,8560329705973257527462),(1171,12101609103439419719688),(1175,106115020087441),(1176,15385039467769133178905),(1180,139103590645979),(1181,1134986279256268809),(1185,117659824758836),(1186,8302007724501015715990),(1190,8707908164362255843521),(1191,2535563671855448907461402672087084),(1192,2150098842696874520912291057254404),(1193,12953534641),(1196,12953460893),(1197,12953313437),(1199,2352987321288095054490996215848980),(1201,711649014467035166),(1205,8523427206229543993549),(1206,8191322758108935544991),(1207,12953510045),(1208,20771540404127925831882873617476927508),(1211,9113736533434378395812),(1212,15384967400829246414868),(1213,66498890031610683836121220),(1214,12101519022650443505689),(1215,11437445230550093045801),(1216,8191327264458147291289),(1217,76472380428945836301164596),(1218,8523395679382884892825),(1219,846844682090599971607034511382),(1220,7261870192367526728186649626689543),(1221,972894629648474259),(1222,9076770979995400183955),(1223,12080128052),(1227,62871669760833736603304081),(1228,131407143190700),(1232,112160656171140),(1233,126455112474729),(1235,8523368657784918950023),(1240,9335065932723052347456),(1241,118209782268051),(1243,693300828974610135653103640598),(1244,2150158273491347520844867620093956),(1245,8117540287059971874949),(1246,13134550210374361849892),(1248,6896781871368195558402707226337300),(1252,7674768869354344947848),(1253,36574359943347429649358868),(1254,106691983662512022141444125),(1258,9297969744653746610197),(1259,66498779337617298539855896),(1260,106114684592287),(1264,1031423831812767891),(1271,824254950418931862),(1274,923334691171475592),(1275,76170628674970787597508732),(1276,14647012049144898576388),(1277,972895729294188679),(1278,990910129817165977),(1279,2454458795566247625189201516109844),(1280,1062977070777794597),(1281,1135033558257049705),(1282,824258248953725061),(1283,9298172440727744643193),(1284,1026920778719633462),(1286,16913006716),(1288,138551351017593),(1293,8523265057399156080809),(1298,84626873593021627793309703),(1303,1013431976647590045),(1304,8781663611061588770958),(1307,9298172442373052661881),(1309,123709958062285),(1312,8301998720047989383261),(1313,107598235323386772274356229),(1317,49187358565167906968323662714765377540),(1319,89464237146016167670128648),(1321,11274756136),(1322,1139516820879040657),(1323,9297861642865567080473),(1324,12618104422856248696854),(1325,3416421),(1326,1013431976446304413),(1327,232759024105024499357919133704),(1328,936844940431990920),(1329,33551491928950896100589612),(1330,3383639),(1331,9298172444576103121020),(1332,549707644649546348882117705848),(1333,2547993),(1334,2393477854722759352341153754300436),(1335,138553766912117),(1336,1040455223410417817),(1337,15385052987366054330388),(1338,2109620688360408610020566629646356),(1339,8560320680630919962790),(1340,1031430429688012966),(1341,1540282755446104086),(1342,9335115471769868869780),(1343,76169447840133694706622581),(1344,93694961032856553415680031),(1347,12101532530699741241361),(1350,981885336094474395),(1353,139104798736604),(1354,108203214782563847118823494),(1355,8302025742199402438809),(1357,292182262422703458125880000532),(1358,2531613),(1359,138550545686580),(1361,8781695123062088728678),(1363,1026919679208005684),(1365,3416405),(1366,1135032458745421929),(1367,2352987311010934225596850825756684),(1369,3449173),(1370,2352987320683521518249789710565388),(1371,12654993389809773764630),(1372,1062977069368598703),(1375,262470492037476332793191841836),(1376,36574359943365023043592217),(1377,16912416865),(1379,13872496543862660702264),(1383,3416373),(1384,80273342496888),(1385,10367592617771425742868),(1388,51177630859696522371364061689178914822),(1393,287228385538433338920390615060),(1394,3514709),(1397,105015642783903),(1399,7969961814377993674887),(1400,9335065933273479381197),(1403,123158188204128),(1404,12953567401),(1405,1139538263033618601),(1406,762647537207484560066054889492),(1407,1031423832416747653),(1410,968374537145335958),(1416,1013427024415490181),(1417,9076816018191838306482),(1418,35062427851553545898213396),(1420,105565935476894),(1421,272378244514564324466885181462),(1422,59489240650539215899052608955766726694),(1427,1535784652907249672),(1428,93696104730989123407880230),(1429,2150158270771006118234128973406212),(1430,9224412492627606724791),(1431,3514711),(1435,1531279404348096532),(1436,12544308442110800461844),(1438,12544222866021097578525),(1439,12544240884268098887705),(1440,1026926273861558336),(1443,215426352397754669868924583958),(1444,3514697),(1447,1531279404817883218),(1448,810733700538114069),(1453,1026919676791791668),(1455,130870057148278909912268808),(1456,6715317487940734992405),(1457,11437274089915626602521),(1459,14610298737421724516418),(1460,10957618198956470337544),(1462,10330793705214771929108),(1463,11400340056725499576328),(1464,586846752337671730751123243076),(1466,3481929),(1471,2109509262572796326225276819390472),(1473,2352987320683521464206593913700372),(1474,2352987320683521356116354364768264),(1476,8560320698775009263749),(1479,106115154018424),(1480,10367484518184618508308),(1482,936843839980814476),(1484,89464237146016167200342041),(1485,16913006713),(1486,959367336615452819),(1487,8523260544995784310824),(1488,869299743724863518),(1490,118757524684821),(1492,67103352950438941372235908),(1493,1265562078530797588),(1494,123158188236864),(1496,574473093641755076055350427813),(1497,11474397262193998839828),(1498,972895731307806868),(1499,227806659411186194648897060872),(1500,2150098843603716468584700197396484),(1502,130857454641328),(1503,1135013220647403548),(1505,11400340052877007552520),(1507,106115691372716),(1508,102763306875727298473205780),(1509,12544348967910376710169),(1510,869296994207998111),(1512,12953567407),(1514,32702415023542671729326757736682542253991788879876),(1515,93696104730989123407650835),(1516,2150128559605231334346751075393563),(1517,1013428127954141332),(1518,9076811514592278274246),(1520,968374535333118072),(1521,10847144917140509089798),(1522,106115624198311),(1523,12953444519),(1524,106115020210300),(1525,15100870713),(1528,7932969245937045520414),(1530,1107994922022486151),(1532,2454463750953809414862041415729160),(1533,1107986125795221654),(1534,19275672131033363205785930285594124308),(1536,35062649212482430412439572),(1537,972877037260972165),(1539,139101173907510),(1543,1040435979809603759),(1544,108202698242201285109932073),(1545,85837127803393394319007764),(1548,1013428677844271263),(1549,123709555400911),(1550,1013431976647655581),(1551,1013430327178879133),(1552,8117540287063797440645),(1553,1004420928095117432),(1554,123709823844433),(1555,1135024764445753439),(1557,3481957),(1558,118757524684933),(1559,981897982156210240),(1562,138548666638360),(1563,702627519077785685),(1565,9076811516241478590614),(1567,12953493678),(1569,138552693170293),(1570,1040435979809628310),(1571,292188911588520833979833827348),(1572,138552693170260),(1574,106115691372725),(1576,138550679904310),(1580,15033966773),(1582,8560307171480164040804),(1583,12544348966810663952413),(1585,138550546129052),(1586,129756332302511),(1587,10330428905398617710614),(1588,1040457422433992870),(1589,767558489956262898957153460249),(1591,7969961827575153287318),(1592,968361341193584760),(1596,139104261415079),(1598,9298127387684947132540),(1600,105565196853300),(1602,106115019800604),(1603,3088665),(1604,2454463750953809414853244248834056),(1606,107598678076773038438522948),(1609,12101532530699875459097),(1611,10330428905398617710612),(1612,8412417914134711181333),(1613,968378385771700374),(1614,76170185763930494244798588),(1617,932341890560434316),(1620,981902380337037398),(1621,12544308438262912557124),(1622,1572961),(1626,51178827546634028232771222488098177030),(1627,1482849),(1628,16926990787607296603267080),(1629,8412688192243149996164),(1631,2109620692288900960889202582781972),(1634,123709958095055),(1636,153521491862174761383691993096),(1639,6288096687799387791154188489515046),(1641,936844940431990924),(1643,130307430326404),(1644,1477290084553752584),(1650,936845489248256133),(1652,104465886920727),(1656,972895729294188692),(1657,9335065929974743072916),(1658,139105000005852),(1663,15436013655),(1667,972877035583185029),(1668,123156577591336),(1670,609136020532996765652402487430),(1671,74357424381469331744276614),(1674,118757524668551),(1682,15237542081323005001750),(1683,9076770979996407218326),(1684,1540287703718486038),(1685,465525886210949823445525536671426419040260),(1687,139104060407987),(1693,1031423832416821381),(1695,1531279404817883156),(1697,3088695),(1699,990910679573217413),(1700,227806659411186194648897077268),(1703,123709958094929),(1704,128108541542441),(1705,12544222866020157857817),(1706,89466672332408328712167432),(1708,67),(1713,123709958094993),(1716,93091568137788305277599773),(1718,7932955736241568268438),(1719,9076770979996205965462),(1720,93696104730988573517668377),(1721,972894631594926228),(1722,972870438513442949),(1724,84629271876933285769805832),(1726,9076798002144061571207),(1728,74357461301979076927676551),(1729,1139538264443338916),(1730,9076770979996205637767),(1732,9335165015764084760708),(1741,959366238378950809),(1743,954862087519248519),(1744,1031424932129874068),(1745,1540287703248683030),(1749,972895729159970963),(1750,1040435979809603750),(1751,71939646596776409890603142),(1752,1013427024415588488),(1753,262470492037476332793527459884),(1758,977398225181523992),(1760,13872496543862660440089),(1762,124825059254943575884357657),(1765,84626873647068122326442006),(1767,1130524467044843668),(1769,2454463750953809414853244248834068),(1770,3800484194429417340950),(1773,14362787959),(1775,16913268832),(1777,138553498476640),(1779,123709823844559),(1780,123709957972125),(1782,869295345141883030),(1786,116010624778388),(1788,1139534415213011140),(1792,824251650810216583),(1793,999917878961578119),(1798,11363649243757330972713),(1800,1022438075987951764),(1803,252559716987521837668862312452),(1805,103367511432038389123375111),(1806,1071983720276615337),(1807,886400735277397600363138818086),(1809,262460819745340580137078677510),(1818,4464580469339371806740),(1819,7822122094977765023765),(1820,954848886466486293),(1821,64078824368719076713185305),(1822,1013430876867526809),(1829,11363577186163293044765),(1831,8117526774614708363397),(1832,11437373172956055117849),(1833,1540278906819698713),(1835,124825059254940277282226201),(1836,623989790068521253647528067228),(1839,12101532530699741241369),(1840,118757524660360),(1843,93695846625190879177261078),(1850,11437409198454539075606),(1854,76169447826614099730939934),(1856,1013431976244936861),(1860,2150190453584401461496005454520324),(1864,1860043276791988246),(1868,15384967400829850394649),(1870,126457663250575)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2677490 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f2c4c58dab140d 0xa445284a07946e 0x2a163c38a349507 0x2942541ca511506) (w 0x2a2e51a8a898f0e 0x2a3e0a28137110d 0x3492548c92f1221 0x281c6d84a998de2)) (q (w 0x2a0c50f8a0d18b2 0x28dc0dd4a0794a2 0x15b437887509543 0xca2552ca6511b2) (w 0x1a3c14b867100ba 0xa5e5508a8480bb 0x2942272c4e501e5 0x32c0794297852e))) (q (q (w 0x2a142e386a30a46 0x25ec3f3833d0a9a 0x239c60188870126 0xa5c2b281f50fd2) (w 0xfc45f48d15140e 0x32e0e08a83143e 0x153617c87191805 0x7040658975030a)) (q (w 0x32e14b8a83143e 0x29440658a371509 0x22404288868197 0x6340c18886830b) (w 0x14fc2e38a96852f 0x32e0658a0c8fcf 0x28a42c681490d12 0x28a24bdca3513fa)))) (q (q (q (w 0x7042a682970196 0x175c2c681490376 0x32e5448a3512f6 0x28a40e08dab0f95) (w 0x25ee0658a1f1506 0x25ec503c58b1509 0x32c50f8a831452 0x14dc220497b94a2)) (q (w 0x162c54544418a6a 0x4dc14b87cb037e 0x2a0c514897b028a 0x15423e5c0cb143e) (w 0x1282220c54f0882 0x1bec28a877f09ea 0x25d42a88441083a 0x244455588ed1692))) (q (q (w 0x23644ee85e70c0e 0x61408888d311a2 0x1d440338aef1c06 0x162c5f581bf0376) (w 0x1c845268787146a 0x3439987cb0fae 0x2a0c514818d0076 0x28d227ac0cb143e)) (q (w 0x5042c589570b7a 0x2a0c51481b7037e 0x2c124bdc0cb143e 0x9ec5254a0d86ca) (w 0x128422b845908fe 0x2d9c3fa884b150e 0x3940f3820288ff 0x3094250847f09ee))))) (q (q (q (q (w 0x255c2e085b5043a 0x25d40a085e7083a 0x1f045a481bb1c06 0x162c352880b03da) (w 0x1d4451a88db11b2 0x28344ee83bf0f0e 0x61402b80551222 0x13d42d7897b00ce)) (q (w 0x26ac1b88a0f149a 0x1ccc3e587d70e42 0x28a40c6803b001a 0x3960658a1f1506) (w 0x9d451f824d1379 0x1c041b0835f15fe 0x296c1cb839306ae 0x2b1c46d88d3105e))) (q (q (w 0x56414b841d002a 0x28d42a38aa112ea 0x29341df87871736 0x287c5418a29141e) (w 0x1f2c3eb89ab0196 0x5060728a8f0e66 0x27740c78a070375 0x28a40728a8f0282)) (q (w 0x29440658a1f1506 0x221c02986de8197 0x231c2fb40e59bda 0x1d40d641418542) (w 0x139c3604075834e 0x14428641858606 0x158a0f3c0f301ee 0x1a34649420388ca)))) (q (q (q (w 0x2ae0558b9484eb 0x15aa14bc487153d 0xa5c4e1430382ca 0x243214bc98f135e) (w 0x11fe07586430b16 0xa7a273cc811385 0x1dc251429f80aa 0x13de31380ea89eb)) (q (w 0x1b0c17089b71279 0x27143bf86b907f6 0x58c63587810dfa 0x181c076895d083a) (w 0x1f5447684f70bce 0x2b1c46d88d1105e 0x3ac39c88cf136a 0xa5c4d683c109ce))) (q (q (w 0x3b64e189431386 0x3ac4e186011285 0x1c8408389c489ef 0x158e07589c30e3a) (w 0x41c3ae8cf516b5 0x128c54f80eb1386 0x158c3a888d91692 0x101c47f807d09ee)) (q (w 0x1ce407685110a5a 0x26b44e183c101d6 0x149c46640ed852e 0x101e4a189c2820f) (w 0x101c4678741153d 0x1a344c88351020e 0x3ac27382e5154e 0x19d2076c0ed1386)))))) (q (q (q (q (q (w 0x2aac22082e582ce 0x1d4446d88d30faa 0x17642758b511306 0x1ce44df842d0bba) (w 0xa5c4d683c101d6 0x37c4da80ed0b5e 0x37e4e18a9f1386 0x3b406f85d5153d)) (q (w 0x2a7a06fc0eb1386 0x270c06f891b08fe 0x1f41118c8881bf 0x23447338e5681d7) (w 0x3b60b588db105e 0x2da14bc5071d39 0xcf407780f509b6 0x2be45f540b785ba))) (q (q (w 0x10b661f80de880f 0x11fe4788d430ca9 0x32a426dc5c91271 0x1acc34a8107062e) (w 0x284a083c3e912a6 0xdc427c812d0ed2 0x1a1c51143179292 0x1a344ce4107820e)) (q (w 0x2b3c4698751020e 0x1c8c1fd83170bda 0x41e24389cf076a 0x41c18bc3f501bd) (w 0x1e044f28a211452 0x41e39987890f0e 0x16745f4813d01c9 0x3961f283431b42)))) (q (q (q (w 0x5ac1398e751cad 0x29e446d882f11a2 0x1d443e589350782 0x1f2c49a87370782) (w 0x4f44f044e78082 0x29dc1678055110e 0xd0c27386790bc2 0x139e020826307ca)) (q (w 0x277227bc04114fd 0x10413184e701ca 0x2fa405c832881cb 0x1ddc0f68351040a) (w 0x21e458d88830d86 0x24444ba8c27045a 0xe8c1a781590322 0xfcc1f888cb178e))) (q (q (w 0x1f2c49a85650b3a 0x28fc31784751406 0x10452384f701ca 0x5ac1e082708173) (w 0x11d427b80b913ba 0x24d439b8a471406 0x29da05cc0410f96 0x2ab43a841ed8d22)) (q (w 0x7b405c420594de 0x9c61458c3e83db 0x9cc5a38475148e 0x39437986f103da) (w 0x32c49a83c102d6 0xfc450d40e58082 0x1dc6bc434f86ca 0x13470b8c85023a))))) (q (q (q (q (w 0x283c2b58e570c32 0xf040b586530542 0x13cc53280cb126a 0x23443ea8c3f060a) (w 0x27741e0820511b6 0x1cdc13881ed069e 0x7b602080cb126a 0x2ab410280ed0739)) (q (w 0x5ac1398a470e6e 0x10406589350782 0x39607281ed0172 0x3944ee8287187d) (w 0x2e602081ed0172 0x27744ba81911cf9 0xa0c37889fe81cb 0x374c1168a9081db))) (q (q (w 0x25d4072844f14de 0x1cdc1f9895701da 0x27741b280cb126a 0x12ac29c8da281db) (w 0x9f444c87a10996 0x23444058a5b14ca 0x1d4412088db11a6 0x28fc537862f0cf6)) (q (w 0xf5439b8a0f149a 0x1cdc0408c8883db 0x204221420587aa 0x1bc42b688830faa) (w 0x3942ff821b040a 0xe1c12381ed089e 0x3b40888113023a 0x255c1b283a302b2)))) (q (q (q (w 0xf5439b89dd07e6 0x291c5f280cb126a 0x27742138365181e 0x39661f89ab0fae) (w 0x2942076c13d1939 0x2f6c51a40e581ca 0x3b41c38cb70072 0x28a41b2819d18fa)) (q (w 0x44c6268c9a8227 0x3964ee80e51452 0x1eac46c86ed0ea1 0x44e39c87cd0fa6) (w 0x319a0f6c42b187d 0xef40b1821b0226 0x102c0f68975190a 0x1f5c06589351356))) (q (q (w 0x2f445f440e581ca 0x8163bc811283db 0x9a2072c0e503d9 0x24420f6c6330d1e) (w 0x2a643e6426986aa 0x1a6a138c1ab1912 0x8140d5427d8b0e 0xd7c20b83d88507)) (q (w 0x18cc1b1434f8eb6 0xe764b58c2e86c7 0xe7429f87611659 0x17c41b1863305ce) (w 0x387428286910c66 0x80e2e9820286c7 0x25421ecc18d134d 0x351c434436186c2))))))) (q (q (q (q (q (q (w 0x1e0c541442b9112 0x16ec2f74443825e 0x28a45418a1e889f 0x1d4c40e88368997) (w 0x13ce2e1893e89cf 0x83a0e9c60303a5 0x1d32107c2130a16 0x2f1c3a58c9b18c6)) (q (w 0x37c5a88e3689ef 0x141e3c084ca89f3 0x158e35584511401 0x16764a48291128d) (w 0xe8a18dc31b01bd 0x3d202ac05500a6 0xbec5e345ef86aa 0xa3c21e886f0bef))) (q (q (w 0x37a321c3510d26 0x1ff406f43f387e6 0x132c05c80e48ceb 0x32c49a40b99452) (w 0x19ee3c38de281cb 0x2882348c041020d 0x104511469b8082 0xdc427c88188dbf)) (q (w 0x119e233800a89f3 0x278a376c5290c55 0x28fa38ec9e90282 0x2dbc30f474d8282) (w 0x111437f8a748eb7 0x1c7638e891e888b 0x37a42ed80b10411 0x21c2058c1d30016)))) (q (q (q (w 0xde461588230aaa 0x170c128812d11aa 0x1a2c12884448413 0x1204338444588ae) (w 0xa2c1b945558d9a 0x1b0618086c08f43 0x1f2e1ac8251197d 0x1f5e1458339058d)) (q (w 0x5e60bc84770ad5 0x10fc1cb83610725 0x62463743618712 0x1fd629f887c88ef) (w 0x1132193c32701e5 0xd346fa444d8016 0x257a1a6cc2102a2 0x11323fec1210b86))) (q (q (w 0x2043ad444d801e 0x20661d98a6c8eb7 0x58c2988a6b0249 0xce45d887d69097) (w 0x238219cc2dd0516 0x20740ae47d78446 0x20761d981a702bb 0x21be08f8bc30ea5)) (q (w 0x2a0a40ec21b1039 0x156a438c12f1792 0x298c3bf48798b62 0x222660d829a90fb) (w 0x6ea463c6a30ab5 0xd544e448cb8312 0x1dc09181a8919b 0x1ce40b180ea919f))))) (q (q (q (q (w 0x173c1fb80b491ab 0xc2c0b840b58962 0x339404a43f79346 0x53c06f48f181ea) (w 0x306c1218596829f 0x1eb60e387ac8487 0x90a47fc52715e1 0x26a43c089ab01aa)) (q (w 0x272c33c885c8487 0xfa406f895306b2 0x24641fd831107ea 0x33121f4c4871326) (w 0xc4417284410b5e 0x13ac48c89a514a6 0xb942ee862685cb 0x236c46987d51556))) (q (q (w 0x18141fb85210ea2 0x121c4c9872114a6 0xd6409389ca85cb 0xfd467a80df02e2) (w 0xb942cb875d0b92 0x2654243899307d2 0x162c48c87330f12 0x26a412185871336)) (q (w 0x1e044d58041133a 0x5c64d48d091352 0x1baa121c36901bd 0x97406f42e58d1e) (w 0xc461c380de84bb 0x37a1b4c3ab01bd 0xfc406f438787ca 0x5260a480de8757)))) (q (q (q (w 0x37a0a9c37102a5 0xdc40ab414b8296 0x4de09b80de82af 0x37a09ec13d01bd) (w 0x54406f4145828a 0x98613080de82a3 0x10221b2c36501bd 0xd9c06f43e586e2)) (q (w 0xfa61f580de86cf 0x37a1f5c3ed01bd 0xdc4136426384c6 0xfb620080de84db) (w 0x37a1f8c3ff01bd 0xff406f43f58cba 0xff641a80de87ef 0x37a05dc0bb01bd))) (q (q (w 0x2bfc06f43ff97f6 0x102640680de8803 0x318a2cbc79901bd 0x2fc406f465d86e2) (w 0x1fa63f480de8f33 0x37a406c8e701bd 0x31e406f4835990a 0x243649780de91cf)) (q (w 0x37a48cc92101bd 0x18c406f491b9a76 0x24866cd80de8c63 0x37a3d1c7a301bd) (w 0x36ac06f492f93fa 0x24f668380de9273 0x367a49fc98b01bd 0x393c06f494386e2)))))) (q (q (q (q (q (w 0x254662280de9293 0x37a45cc3711171 0x25dc06f42af855e 0xade1b882b692bb) (w 0x462159c3710565 0x178406f411986e2 0x151e2a380de8bc3 0x241207ec37101f9)) (q (w 0x313406f490586e2 0x25de1b889d492bf 0x662278c4f101bd 0x193406f419986e2) (w 0x1f9e3f380de8c9b 0x37a0ffc1ff01bd 0x32c06f497b941a 0x260e50280de8197))) (q (q (w 0x37a2a6c54d01bd 0x10ac06f40e581ca 0x1c1638280de8857 0x37a05cc0b901bd) (w 0x7b406f40ed81da 0x37e1a680de83db 0x289a19cc3710671 0x94513434d820e)) (q (w 0xdc61ac8d68804b 0x28924a1c9431a29 0x1f441b498b82ce 0xe6420d8bb8906f) (w 0x1354328441b86b2 0x6ca26ac6b50dd6 0x105c20d41b38246 0x93c12483b31652)))) (q (q (q (w 0x7762d281dc882f 0x106e2c3853d118d 0x1a22463c9970859 0x135c47746898b1a) (w 0x112c44d44d78b46 0x168e6a380fc8897 0x226e1e088d7123d 0x22b41ca87011821)) (q (w 0x236c468882f11af 0x1043c78a1e931f 0xd641da83988f1f 0x4be0978a828733) (w 0x13e43e7863d12f1 0x1c8410d8dcb1ba6 0x4141e78b9a89f3 0x14f46be8c3b0bf6))) (q (q (w 0x4164f887470b0e 0x27c408285b91735 0x17ee6fc851a820b 0x23645a4849f08a2) (w 0x26543e48081118a 0x160423789f10e66 0x1d1c29e858702b2 0x17ee2fd89f08c7b)) (q (w 0x19c03e83191201 0x11942d884e1093e 0x23645a485fb08a2 0xd8c4f486871b82) (w 0x269c4e3846f0c7a 0x1d1c0ac81630b02 0x1804617860712c2 0x1ccc29e85870eea))))) (q (q (q (q (w 0x1bb4480431993e2 0x1ccc303896101d6 0x1dd43008c2f0ba6 0xadc391853d0b0e) (w 0x27a2075c31913e2 0xc664f88687073a 0x161c3ba860101d6 0x86c06140eb8a7a)) (q (w 0x271c44d89e90222 0x1a8c2ae894102b2 0x156c0a789a71206 0x174c18c80eb0856) (w 0x18044b08c2f0e66 0x161c3ba81a30c0e 0x30e08289f10a7a 0x1e041f18cf513e5))) (q (q (w 0x15e442a83ad0862 0x1d1c3198c690f42 0x271c349860713e2 0x2e6a075c2a1173e) (w 0x27c411a835310ba 0x11b427c41058d26 0x1ae44a08d2f0566 0x27a45cd8afb0236)) (q (w 0x149c349873301d6 0x2e7c4e38127056e 0x1804617810511c2 0x278c30389610c0a) (w 0x3ae15089f10186 0x27c407585d91735 0x3ae3028601185e 0x27cc42e833b0ce9)))) (q (q (q (w 0x27c434980eb0f02 0x3ae3028601185e 0x1ae436183410dcd 0x14c437e877f0cea) (w 0x20bc4768529072e 0x1ec46d88d11202 0x1e04089875113e6 0x41620e81630e66)) (q (w 0x27ca08dc7c913e1 0x2fe43c0832b10ba 0x27c4399892304e6 0x91c0b08712846b) (w 0x193435a8651024a 0x127c4f4845108b2 0x3e411a846f124e 0x194c4ef848510d2))) (q (q (w 0x2d2446d880b0faa 0x204399875111b2 0x2fac08d8105138e 0x181c4b08601185e) (w 0x278c39085e70c0a 0x3ac4ca89f10186 0x1aac4d8876c81f3 0x2d043c0863f13e6)) (q (w 0x1c3c316863313d2 0x1ccc3a888d314b6 0x1c4a15bc9f10e42 0x494123816102b6) (w 0x114432686b50ca2 0x54493849f13d2 0x277c11a80f908de 0x236c40587d50ca6)))))))) (q (q (q (q (q (q (q (w 0x1ccc3a888d91692 0x4144e382b70102 0x181c4b08601185e 0x46c4f887210bce) (w 0x1814075899517d6 0x6a207cc0c313c6 0x1f0c0b082a70242 0x1e0449389f309da)) (q (w 0x27a438e8b4112fa 0x277c04080f90d1e 0x68c329856513da 0x180461789950982) (w 0x236c3ea860712c2 0x23645a488d31556 0x2fac302811b0ea2 0x278c390873301d6))) (q (q (w 0xe12061c9f10186 0x196c66740eb82b2 0x1c3418840f988de 0x9ec3a1898e820b) (w 0x56e2ce89548237 0x4ba11ac781025d 0xbb451642b78f1a 0x159415b899f1456)) (q (w 0x1a04343868d0522 0x1e344e842b78006 0xade0978291056e 0x2394361841f0efd) (w 0xd2c4d48beb0dc6 0xb44355868f05d2 0x1d540ac80fb0bfa 0x159439e8c471c36)))) (q (q (q (w 0x1ebc0968a0b1492 0x21b44768a6510ee 0x1aec2e1853318be 0x299442f8a45025e) (w 0x28cc2998c5f10da 0x4bc4b7895505c6 0x7da168c31b0bfe 0x4b44d48a9b0c86)) (q (w 0x25bc4aa85c310ea 0x14cc097873d08ae 0xb4451e831b0bfe 0x11720fbc2b713b6) (w 0x23bc0498529015e 0x6fc6b780d90266 0xb742a2858b10d6 0x2b441b6888505be))) (q (q (w 0x2942099c18f0e96 0x4cc5198783063a 0xd2c56889b303ea 0x2b441b6874b110a) (w 0x10643d64133831e 0x2fc3cd80e90b32 0x1c0c37d853708b2 0x2aac59e854f0882)) (q (w 0x225c44988910f82 0x147439785f50c2e 0x243c03f85bd025a 0x38040db89a9010a) (w 0x15240f1822102ae 0x3601d800d1416 0x3405fc96f12a9 0x4cc4fd858b1466))))) (q (q (q (q (w 0x1e0c5c7400d831e 0x30b42c58a3301d3 0x69a006c00d031e 0x14b4478413395a6) (w 0x2b3c55584c8856f 0x3451342d18e5e 0x3652481f713b6 0x7de60d87710c55)) (q (w 0x289a176caab1a7d 0x2b0c51943198082 0xd8e1718a268683 0xe162a0853f0899) (w 0x2a8a030c06100c5 0x19d2031c27304f6 0x40c144439d9572 0xcf406384e48207))) (q (q (w 0x2b62144c42d118e 0x1ac08a433d84ee 0x134711406b80ea 0x456093855680eb) (w 0x72a1f1c58b1301 0x72e0968e4b0e06 0x249a20cc785025d 0xdc2215c4a309da)) (q (w 0x1c841b844318f5e 0x11761ac89ca889b 0xc62236c5d51bcd 0x161c348846d0b0e) (w 0x34a4513446d88da 0x138602c86908993 0x33121b8c3711225 0x236c3d783710bba)))) (q (q (q (w 0xed43918739158e 0x13843398605124a 0xc2c496437188da 0xdc434386811256) (w 0xdc623684e10ce6 0x16418c44e59266 0x1c6a1b8c37109ca 0x17741f044e588da)) (q (w 0x86c1118955121e 0xc244b943e191c2 0x181450e83e109f3 0xf861b8846d09ca) (w 0x38e2140c46d0501 0x293c30f832b0ef6 0x259414081710102 0x202c23683b306b2))) (q (q (w 0x1a1c6e088db0f5e 0x14c41b883e10e72 0x1a1c6e088db105e 0xa061f083710e72) (w 0x1a0412386471431 0x38e44a3845d0ebe 0xf841b8873907f6 0x4ec2368281142e)) (q (w 0x1acc3d4413b88da 0x1ce422e42818a42 0xf8409d8371024e 0x152c36688808277) (w 0x4ec1b8c6790422 0x217209dc3e10502 0xce43fb42818a96 0x19e434681710673)))))) (q (q (q (q (q (w 0x5c41a8885d0e82 0x4c21f0c6790d1a 0x21741f0821109b6 0x1a0433c813b06a2) (w 0x1b7a098c68d02e2 0xa0442d4045808a 0x37e42c380d50232 0x5c4098804500b2)) (q (w 0x19e409d868d0d0e 0x29141c68170808b 0xfe433e868b0eda 0x35408c8a3d19ae) (w 0x17546fc85b90b0e 0xce4522411980b2 0x5c433c80450cfa 0x4c60228a3d0d16))) (q (q (w 0x1d7442e846708d5 0x1dc43b681b90206 0x46433c81310d66 0x11418c813b008a) (w 0x40e30088ee808b 0x2874470821b06ed 0x13e418c80591266 0x1b9c33281ae8233)) (q (w 0x3f445386b910ba 0xfec19f88ef0332 0x161c3fb80d5079e 0x1dc408c85b90a7a) (w 0x46618c80590276 0x236c49284311225 0x1ce41ac87511c76 0x2492098c3b50e46)))) (q (q (q (w 0xfec2f68e391172 0xed43a888db0f5e 0x46402287230e72 0x6be3a28a38808b) (w 0x11608c84e10089 0x1e741fd801102a5 0x14f42c3827d079e 0x10408387690b72)) (q (w 0x11609d8119008a 0xc5a08cc4571479 0x32644954045808a 0x1bd209dcb4f0aa2) (w 0x2cfc59b80770b82 0x22b45a48ae5035a 0x22ac45088a90faa 0x48422b862f0cfa))) (q (q (w 0xa06020834c8423 0x89c0b1841d1031 0x27bc1fb42278e7e 0x7c0a589828673) (w 0x19f420243398672 0xf3e0c48212871b 0x2e0a1f0c58b1ae9 0x1dba202c6f30e06)) (q (w 0x10f2218c08116d2 0x121c4e7445d8692 0x25c0f74467808a 0x11b616888d2812f) (w 0x36c426dc3171bbd 0x16240a48cbb05f2 0x246217cc34d0a7a 0x11241f9838703ba))))) (q (q (q (q (w 0x162446583fd125e 0x52468a41dd8292 0x11a417c44e18b12 0xd341fe84e103ba) (w 0xbe618b80ca83bb 0x28f2167c2cf02e1 0xd5c38088a50802 0x292400a839706c2)) (q (w 0x19e43458c5c87fb 0x1274347811889c3 0x2f74371846f0cc6 0x10f428888a3064a) (w 0x1d9c355895318ca 0x20a441588e316ea 0x170c39f84e107fa 0x25544ed8755083a))) (q (q (w 0x5c45f5878112e6 0xfcc2cb802d00ce 0xac082842d070e 0x1e0450e41198e4e) (w 0x232c0ac811907fb 0x33c40dd81c10196 0x136c1f083170b16 0x4660ee834d028a)) (q (w 0x1640eec7810195 0xf862c5893915a2 0x136a0eec31703b9 0x4661a6811907c2) (w 0x1ce41df811b158d 0x98c0b843bf8d02 0x18ac2718c6484c7 0x1814007842d1146)))) (q (q (q (w 0x6fc0438e030c02 0x46426d858b031a 0x90c1884119869a 0x1e0c17c43e1826e) (w 0x63c1ff41198232 0x60c0c68ad085f3 0x1a8c291820089b7 0x2484137855f1ae6)) (q (w 0x32a100c93d0fce 0x92137c31707fa 0x138613780258522 0xd2420483230402) (w 0x6843f4810b085a 0xeac1f981190aca 0x42e0dd8d15070e 0xab41aa820d0879))) (q (q (w 0x92085c1bb0216 0xff408c80258aca 0x32c085858d121a 0x3454049410b862e) (w 0x8066d8858d0a9a 0x80408c856509c1 0xff2085c5470216 0x2f340124201804a)) (q (w 0x83608c83870756 0xe6c0d0893f07f9 0xafe1d58565057e 0x8021a4c58f0859) (w 0x4642b281a1127e 0x10f421283170196 0x6ec15f83490586 0xeac08c8d150382))))))) (q (q (q (q (q (q (w 0x42c10683170196 0xd0c1cd82008343 0xeac08c81a10b1a 0x42c18b80cb070e) (w 0x252c10e890a8217 0x19620d0c22b12d2 0x42c18b80cb03ba 0x2d7c43b410b8636)) (q (w 0x4bc393887100fe 0x151c18d802483bb 0xe34180028403 0x5c2106c2350231) (w 0x80408c4087810e 0x8042218a328403 0x5241378119041a 0x176c0f2410b8216))) (q (q (w 0x7964fd85aa8233 0x1b9a100c1430d11 0x6340df420d8d6e 0x8761658170831b) (w 0x8ae2ef85cd001d 0x23f211ac3891bb5 0x25ca137c233043e 0xafe4b389650522)) (q (w 0x4dc009821f12c5 0x87c15f42c3828a 0xafe2c6858b02b6 0x258c119808911f9) (w 0x22447d42cb926e 0xb2c10f82290026 0x6ec68a81c10302 0x214137815a8027)))) (q (q (q (w 0x55402f81bf12f6 0xafc00981490586 0x243c14889068027 0x5240ad82331212) (w 0x21402a842f055e 0x33c21a829b06ca 0xa441a6405f8026 0x22638d81e8810b)) (q (w 0x1e3c1c14085810a 0x6dc0a480851426 0x61c067829b00be 0xa44382405f8026) (w 0x4dc318858b15a2 0x61c0db81bf028a 0x1c1414888ee810b 0x12bc25a844b0976))) (q (q (w 0x51409b81b50c62 0x222067c1a30712 0x7e42c5858d0f12 0x4c02f8085019e) (w 0xfb43c280ca8027 0x1e2451940138026 0x24ca009c78b0026 0x4c3c48a330472)) (q (w 0xa1c18a82b680bf 0x3c2042c0c7032e 0x52c20080a5101a 0x74c00f83d70672) (w 0x2141d288630e0e 0xfdc1b2842f018e 0x25cc1128932803f 0x1e2402f801f010b))))) (q (q (q (q (w 0x4c499401f8026 0x8dc48740898f12 0x1e2400f80a58112 0x2963c480a4803f) (w 0x15424880ad0eb1 0x3140558aeb0212 0x2b447740ab8a5a 0x1c2c14e81d319a6)) (q (w 0xe8c25e83390e0e 0x2ac296836912a2 0x2ac21783f68157 0x294044822512e6) (w 0x7e3c4805f003e 0x17e4aa822f1265 0x4e009801f0f12 0x7e6b88d431b81))) (q (q (w 0x1ba2044c21502e1 0x1a6437c40a58a5a 0x1e1c44e40ab8b1a 0x121c02288948197) (w 0x23bc44380cb019f 0x32e25784bb096a 0x221a078c79115a1 0x3c444e41098082)) (q (w 0x112406588691bf2 0x32e084888f110e 0x1e1c44e80cf0c39 0x12bc25d88ef110e) (w 0x1e1c17140cf896a 0x4265e5812e81e3 0x19da09bc4fd09ad 0x14b42f741458e72)))) (q (q (q (w 0x556256896a8297 0x23320cbc3b10f69 0xebc26241b58a56 0x85639c839883f3) (w 0x1582119c3bd0edd 0x1b3c02e423786ca 0x8e61e48b9880bb 0x6ca137c3bd1315)) (q (w 0x1cbc4e641b38792 0xade1d887ca855f 0xa2205bc323016d 0xfcc463428987e6) (w 0x9c639b8270857f 0x1d6a104c7290411 0x1ff409742c38792 0x1ae1e4806a8597))) (q (q (w 0x10aa171c76b0739 0xef421843158d0e 0xd0e1ea85588673 0x5c2067c781019d) (w 0xd1c0b84345868a 0x97612e8170868f 0x5c21a4c35102e1 0x1a4c0b843518d2a)) (q (w 0xd4e1a981708707 0x5c219dc33b02e1 0x2340b8408f811e 0x22e0458170811b) (w 0x5c2130c26102e1 0xa2c0b84287850e 0xa3e14781708517 0x5c212fc25f02e1)))))) (q (q (q (q (q (w 0xa340b8426584ca 0xb1e1638170851b 0x5c2162c2c502e1 0xb240b842cd859a) (w 0xa76150829c82e3 0x24a136c2a104d9 0xa8404a40938542 0x33e0678ad0812b)) (q (w 0x512150c65d0865 0xa3c1d142c9883a 0xe661a4843c870f 0xe761958a4f0691) (w 0x101a0c2c1850dcd 0x18244fb43af8852 0x1cc13486e88763 0x28c4ab85210d9a))) (q (q (w 0x27cc2e985c70bae 0x2ada134c5d714ae 0x1bc40b58e53083a 0x397c30a823a8793) (w 0x210c08e8021066a 0x1f544058b490352 0x32243a888db11b2 0x36cc5f1824b0d1a)) (q (w 0x237c23a8411083a 0x15ac6e288570de2 0x15b430c8179130e 0x1fc45b387fb0782) (w 0x126c1c4843f0956 0x863d5873702d6 0xf043818779072d 0x843d5873702d6)))) (q (q (q (w 0xd540c28ca28043 0x28c34789110d9a 0x174c2e3826900e6 0x476740862712ae) (w 0x74c05a85670b9d 0x1cc0d489570222 0x28c48885c700fa 0x1484293852d070a)) (q (w 0x25d44f98a35023a 0x4761e08c49148e 0xf341e980b913e5 0x5ac1418270830b) (w 0x17fc102811c83a7 0x29440c2812f0bce 0x2a92102ca2902d6 0x8ee39b87cd0fa6))) (q (q (w 0x182430181550145 0x19ec3c38975023a 0x1d4453783c90f12 0x61439b812f0996) (w 0x92e514806f148e 0x4bc51a83b10239 0x3c408ec9751452 0x104423880210982)) (q (w 0x37142b5856d083a 0x1bc12588d114ca 0x61411d8737149a 0xaac46840219452) (w 0x8ec39b8dc1119e 0x234423a85708497 0x2e6c05c8dc10496 0x61451487370042))))) (q (q (q (q (w 0x11d44678e168043 0x6c1bf404d809a 0x712091c1230352 0x1c8c091879f149a) (w 0x1cdc6e088db0f5e 0x7165078a29030a 0x28a450782490099 0x1340e282f2809b)) (q (w 0x15ac201872314f6 0x1cdc6e088d114ca 0x13651481850476 0x15ac02684750509) (w 0x100c50787970ff2 0x23445328a7b0246 0x370446d87af0e46 0x28a40c2823b0e6e))) (q (q (w 0x299453d837a809b 0x236c3d7872311a2 0x28a40c287371b82 0xe0c0b8404d809a) (w 0x1edc5014123851e 0xd2450841c5955a 0xa3414c889e8477 0xd1c12f81708497)) (q (w 0x1845e38a1084d3 0xdcc13482e706d6 0x1a343a4863300ae 0x92c5568a03038a) (w 0xb9c1b583a880c3 0x1d24319837304d2 0x99411d81708497 0xb1a0b8c24b18fa)))) (q (q (q (w 0xac01686510db6 0x97c163423b98fa 0x33a125c3490bfa 0x2e6a132c02b1366) (w 0x12240b8823b0496 0x1d24319866f0a0a 0x2ab450181c50d1a 0x484116839082e3)) (q (w 0x29442b48b9a838b 0x8ee4ba89dd0e32 0x29c1a2808b01ed 0x92e2148b9a814f) (w 0x123c117845d13e5 0x1cdc0c28723023e 0xfd2134ca511452 0x9a4076825d020a))) (q (q (w 0x32c5ce89570496 0x3cc05380c50322 0x29e2658a5105be 0x123c117843d13e5) (w 0x43c3d181110e46 0x255c05382e703aa 0xdb42a08b9d0496 0x132c0458191110e)) (q (w 0x28a45288737030a 0x19c07980c5018e 0x2404a408b81ee 0x1ad451f40098346) (w 0x47c6e088d30552 0x2842053c6ab0e6e 0x7cc4ab80a7085a 0x82c31340a794a2))))))))) (q (q (q (q (q (q (q (q (w 0x2a405384cb0ba6 0x174c00480cb0052 0x28a452881850996 0x16b2004c0c7018a) (w 0x171c30181d90ec2 0xb9c00483850146 0x2606480c70996 0x25241c283010151)) (q (w 0x209402187128147 0x944381835d06b6 0x193c51f8e0d0472 0xba45148a0f149a) (w 0x202c3d78a650602 0x28c6e088db11a2 0xac01680291c22 0x1cdc2658389002a))) (q (q (w 0x25407b80671452 0x22c00480650346 0x3240628a5101ee 0x3cc0648a6701e6) (w 0x1840b840098996 0x25540e78c12802b 0x73424a859e8087 0x3fc01f80050fb6)) (q (w 0x185c28b80a0800b 0x1aa400285eb05a6 0x2b946a98b3d099a 0x1e6c42987b91046) (w 0x6b401f817d0f26 0x49c15782d10f9e 0x2a74429400581fe 0xfc002817d03de)))) (q (q (q (w 0x49c16887cf035a 0x1c0c55a400581fe 0x6c00e8017155e 0x207c4e040178e5e) (w 0x140f587e11566 0xb443e781ad002e 0xecc11881270e5e 0x1b1454a400582c6)) (q (w 0xd1c19d82e6802f 0x7621a8cac8037 0xfe51384750605 0x1942030c6050205) (w 0x1a9a045c6b508c6 0x12c40aa40958a7a 0x243c1a986ea8143 0xd241a886ea8147))) (q (q (w 0x31629386b5014f 0xc413683f30165 0xbc0f880b28197 0xbfc065864f1c22) (w 0x118c062852709d2 0xa72059c6b50ba6 0x3f40cc83ad0cba 0x1c2438b8e110636)) (q (w 0x32e243858d0c9e 0x2f1c065826d0811 0x2a427480ad015e 0x276c35a80b30a52) (w 0x25451380c500de 0x163449985d308c6 0x1b5c51340a9948a 0x27c42e98463012a))))) (q (q (q (q (w 0x14407940a98152 0x284054405181ee 0x2a629d89748143 0x3122057c6070ef9) (w 0x4e40dd40b38522 0x3b60468b108197 0x39840df818b019d 0x32e0c080ca81fb)) (q (w 0x15607e8055019d 0x3f407fc087019d 0x403c84b28207 0x343a000c7fb02de) (w 0x1d2c1d181df1b0a 0x7944ee4079831e 0x632082c935143e 0x4e4067410f810e))) (q (q (w 0x63c16489d082e3 0x124389417d82b2 0x166c0d4835d1d12 0x1ebc3ea82510c3e) (w 0x8e404088d314b6 0xe92024c8db1016 0x115c1044181853a 0x62e6868d26830b)) (q (w 0x6fa0c6c4691769 0x8ac5494191810e 0x73629e8d7d0906 0x73430785090f89) (w 0x3f20e6c6b30372 0x14f40c540fd8876 0xb3c445821c8317 0xed408589e683ab)))) (q (q (q (w 0xe0c16641d98776 0xbdc16341df851e 0x205433d41f1874a 0x1a1c1a48a2d1456) (w 0x279c33c868d0d02 0x56423e41f38f12 0x252c08f8dcb1396 0x236c3ea83cd07f6)) (q (w 0x13ec28042099b82 0xfec17a894a8417 0xc5c11e88db0f5e 0x242a10ec1a303e6) (w 0x236c3ea883714aa 0x68c1fd894b047a 0xd0c143422b879a 0x1ccc10d811f0412))) (q (q (w 0xfec3fb894b084e 0x25a4391869b0e96 0x8740f989d10456 0x82610e89d10636) (w 0x82c3d484fd0af5 0x16242ae876b054a 0x13140888a150a7a 0x178c46d87af0bda)) (q (w 0x252c085869b03b2 0x111c3fb833f07f6 0x25a40be857c843b 0x82c3d4847709fa) (w 0x16242ae876b054a 0x17b42628111142a 0x178c46d882f0f5e 0x1c2c3a589d103b2)))))) (q (q (q (q (q (w 0x1fdc4a5833f043a 0x824494810b07f6 0x8da0bec1f30d36 0x7661d5842d050e) (w 0x5f657b817d0cf5 0x1c8c1e5846d0ca9 0x226424c88b683e7 0x11b2104c62f071a)) (q (w 0x205210ecdc10dde 0x1612115c1b90d1e 0x564099422f89fa 0xe0c1458372846f) (w 0x5f63c3817c847b 0x236c417827b1639 0x33a125c8d1115a 0x2e005800f0022))) (q (q (w 0x1dca007c5d90b92 0x6c3248d8310ba 0x1acc67a83df0e1e 0x16d4655401186a2) (w 0x296c4568b490412 0x234c46888d91556 0x1b8c5b886e884bb 0x8f419d86710c5a)) (q (w 0x9a61c1828b0d9e 0x1a942c9831f01a5 0x28c42c582ad0906 0x1f1a069c6050902) (w 0x1140cf42718dfe 0x8fc617419f93c6 0x16406a823f9836 0x1e2402081070b16)))) (q (q (q (w 0x1144560428382fa 0xa1609383cd15fa 0x1ebc142893113d1 0xf346e088db11a6) (w 0x181c4b042918d02 0x123c480821b1ac6 0x1940408121038a 0x1040838011054e)) (q (w 0x1e240be819f0e42 0x13043358c2e8533 0xbbc3588a931a5e 0xe344de88bd0d56) (w 0x234c3ea8a5b00da 0x271c0ed875111b6 0x1a044ef87210ec6 0xcec246406d8c5e))) (q (q (w 0x1ae415381210686 0x1d2c1b2866b185e 0x1c84020810700da 0x1a040be8789033e) (w 0x86c153406d8cea 0x1b4313860712c2 0x1e24020810702fa 0x214452d838c80db)) (q (w 0x1f43b684a30d56 0x14b461789010eba 0x67c03685110a4e 0x1b6340817d0f12) (w 0x1b843738d510035 0x15dc191850e8037 0x1d2c1b283ff074a 0x2b1c03281db050e))))) (q (q (q (q (w 0x1aac1c68a5b11a6 0x148434b86d10036 0x27a45a0806d0c0a 0x19d41f582990c6a) (w 0x27ac48f86810522 0x1e240cf8041020e 0x1b6141873302fa 0x1ebc142893113a5)) (q (w 0xf346e088db11a6 0x13440edc317123a 0xa0c0368045090e 0x1ccc0be8789033e) (w 0xa0e1a882e280db 0x107408d80f90495 0x6a07cc8db105e 0x1dac1f586750da2))) (q (q (w 0x3c2c58c1a8237 0x5f4020810700da 0x484340821c850b 0x15441388440843b) (w 0x1f5455588ad0352 0x195446d88d311a2 0x1a0439080650102 0x9c4141811a84e3)) (q (w 0xa1448f8121043a 0x184c4f689eb0fde 0x16bc3998789033e 0x1b4007852109d6) (w 0x11b46e0411b82fa 0x2d8418b821d879a 0x164243891d09a2 0x16bc2ee811b008a)))) (q (q (q (w 0x104083873300da 0x1b60be8789033e 0x162c06a8789047d 0x46e0be8041020e) (w 0xb64252803904d9 0x4434786330c8e 0x1a1c56040398d66 0x1b401c89e91682)) (q (w 0x247c0be819f0e66 0x7fa01cc7890236 0x397a11fc6b30c9a 0x1d4446c8b491a9e) (w 0x2d04343826900ca 0x19d4367823f13d2 0x46c48f80c30072 0x1e240cf87210e66))) (q (q (w 0x41c036874702fa 0x28240ed40398082 0x164243822b0e66 0x1e240cf8039008a) (w 0x104083806d02fa 0x1ccc343821c8073 0x30e2d789e9123e 0xdc4399821d1239)) (q (w 0x22e40618045090e 0x17742d78789033e 0x3c36680d310ca 0x104083806d0072) (w 0x2e7c33840c382fa 0x2b1c03283c10706 0x2cfc3438aab11a6 0x1fbc4f4891f0e66))))))) (q (q (q (q (q (q (w 0x30c18b85af0c26 0x2194366848101a6 0x41c0368039001e 0x5f43c4819f0082) (w 0x1a8c3ce81d68073 0x37e42ea853d0d2e 0x41c01c858701aa 0x128201cc17d0082)) (q (w 0x1b6288852d1276 0x2e6a061c52d1221 0x11fc4ba40d38072 0x46e523893513ba) (w 0x67e50f874d1269 0x27744ba8735003d 0x49200fca47126a 0x287c49a8655190e))) (q (q (w 0x27720ebc723148e 0x1320edca4700de 0xc344688a6502f2 0x20bc0b582151ca2) (w 0x18a2026c5e311b6 0x170c0f941798b1a 0x249449689131172 0x54c2d441f3926a)) (q (w 0xe41e8415386da 0x5f43c08a36842b 0x3e44ba421d8072 0xe43c08a4713ba) (w 0x1ccc10a87230ea2 0x34c0be8407079e 0xe428340f9843a 0x9b601c8c48847f)))) (q (q (q (w 0x28ec00585a501f1 0x3e610e8c1b0c4a 0x5f2138c43d01a5 0x9c41a4823f01f2) (w 0x13cc4ee40f981a6 0x7cc45c885305a2 0x234c3d780f907ce 0xcfc03288c511b6)) (q (w 0xe40be82710692 0x3e6136873301a6 0x25d20f9c39901a5 0x1e0452389dd0cae) (w 0x7cc46288db105e 0xe40be80f90c0e 0xf9207cc23f0e66 0xf6c00586f9183a))) (q (q (w 0x87460d8a3b1112 0xa1611f803902fa 0x34c01c895b003d 0x4c407c840b042a) (w 0xe4142878113ba 0xf92098c0f9042a 0xa4671e83db0bb6 0xa4400fc781003d)) (q (w 0x1be420582150072 0x2c29380f90c0e 0x8fc09886050c02 0x47c71a40f982fa) (w 0x277449a895706b2 0x4c63c082150072 0x291c49a847500d9 0x189c2c381070f02))))) (q (q (q (q (w 0x2d2409885d714ba 0xe40be875111b2 0x3e439182150e66 0xe461a406d848a) (w 0x9163ce800a8263 0xa462c386050c02 0x148414cc5c70015 0x16340bc879d0c4a)) (q (w 0xa9660d800a82f3 0xa9e2c3826b0d32 0x7e10a8039003d 0xa9c0838e5118a1) (w 0x370446d882f003e 0x1ccc01c817d0262 0x7e20580f9042a 0x5643d788170375))) (q (q (w 0xed42f182f311b6 0xe462842a98e46 0x5f40bc806c855b 0x1ddc023406d81f2) (w 0x22b43c08a4712fe 0x236c468882f14ca 0xabe10a80390bc6 0x7cc1578291020d)) (q (w 0x179c07c82ad02fa 0xaa408342af80da 0x102c00f858d0522 0x3e403685e7055e) (w 0x7e156821502fa 0xf044ba88d51221 0x14b41448d6280db 0x25d441a81c51222)))) (q (q (q (w 0x5f4523827b0f2a 0x1d4446d882f04da 0xf0439980391886 0x85415681f30102) (w 0x34c00f810b0262 0xd4409d40f98f02 0x189c47c83f30b5e 0x1b4635852d0e06)) (q (w 0x9b40be854712ea 0x234c55588db105e 0x85401c8c430ea2 0x42c09883c10e66) (w 0x34c07c840b055a 0x8a036c781003e 0xd7c408879f022e 0x12c36382eb0e06))) (q (q (w 0x92c44683950726 0x291c13d8233077e 0x234c555880b149a 0x1d4446d882f17ae) (w 0x1e0404083c10e66 0x10fc07c840b00da 0x85401c8c4304da 0x34c00f810b0262)) (q (w 0x172c08d4023855a 0xf0401c8c430f02 0x34c00f810b0262 0x8fc0118607055a) (w 0x97441a404b82fa 0x10fc5238a3f0f7e 0xe4621875104da 0x4c41e08733042a)))))) (q (q (q (q (q (w 0x7c26082ad0216 0x2c069804b018a 0x8fc01186050c02 0x25d2011c78102fa) (w 0x53c1538957122a 0x291c0ed827b020e 0xab41e0803902fa 0x42c09880810046)) (q (w 0x12e3c080d3003e 0x35cc2ae81d10531 0x69c03981111222 0x255c0b1821b0226) (w 0x14f42c3814f12ea 0xe40be80b90a8e 0x34c08581310782 0x12c3c081f30816))) (q (q (w 0x854156801f0046 0x122c4c68156803f 0x27ec60d8cf1185a 0x8fc3a5821d031e) (w 0x7c069817d12de 0x14b417f80f68047 0x123c033807d1222 0x255c4ba812d0436)) (q (w 0x1c8c10a87330072 0x7c069817d12de 0x4c43c0804b879a 0x9c45e384290046) (w 0x9b400f80d30692 0x7c10e807880db 0x32d41f34079847e 0x1940b0821b12ae)))) (q (q (q (w 0xa5c11d896c81ef 0x3dc4ba8607042e 0x25dc0eb834302b2 0x1c8c10a80d30072) (w 0x7c1c4823f01ce 0x236c3d7817d00ca 0x9b439988c51ab2 0x1e0403680790262)) (q (w 0x2f1c025826c80db 0x1b421189530852 0x8c09880d3003e 0xdac0c040238f02) (w 0xd244a98007100e 0x12e065843d00aa 0x163406580ed0205 0x5d45d288e480db))) (q (q (w 0x11c2b586c702b2 0x23443d78a65115a 0x1b403288c511b6 0x2f1c21482e912ea) (w 0x41c32e84750096 0x25bc0bc81050bce 0x34c0be89350b1a 0x7c1c482150e66)) (q (w 0x283c01185490e46 0x11e01c8a47149a 0xc0417f81e70035 0x108c5e3842906a2) (w 0x2444296843d11f2 0xd244b78957106e 0x306c13e82448037 0x93c23040798b0e))))) (q (q (q (q (w 0x211c0718843149e 0x12ac5b3886700d6 0xc8413a84c309a6 0x1e408384750be6) (w 0x22b45a4801b0102 0x23643ea880b14ca 0xf346e088db11a2 0x283c5268a47008e)) (q (w 0x34c01c817d0c26 0x152400f82150e66 0x6cc695401b8046 0x8e42f87030a72) (w 0x7a00dc7810035 0x6e069801b0636 0x18042a183e30509 0x10f447c85270016))) (q (q (w 0x34c0be83830692 0x2efa00fc23f0036 0x19421e833f098a 0x231446d82ad0f5e) (w 0x306c00f873304da 0x34c01c8a37047e 0x255a023c13102fa 0x149c71e85db089a)) (q (w 0x5140ac886b0016 0x1d1c15680470816 0x1ebc41780650036 0x306c00f88c511b6) (w 0x4c40be8a37047e 0x11e01c873304da 0xd2c17f852d01e5 0x17f415a80d90126)))) (q (q (q (w 0x27ec53881bf185a 0x306c00f8047031e 0x28dc069801b047e 0x7e0be81310072) (w 0x2c055820107c9 0x10f41ed88f90a42 0x6c1c1834900da 0x34c01c8a370f3a)) (q (w 0x1824005404782fa 0x35546d6406b8d32 0x254c588836b00ce 0x19421e80550656) (w 0x1ac432040558196 0x237470684550e02 0xbec0f08a3f04a2 0x1545e382e90602))) (q (q (w 0x96c00089dd1176 0x296c532806b12ea 0x234c468880b0f5e 0x19434688c511b6) (w 0x1e742f38107008e 0x1ccc00f817900f2 0x6c3298039146e 0x5f406981310e46)) (q (w 0x307c08c800a8003 0x1e04000401f9836 0x9b44bb8e348003 0xd6400081a30072) (w 0x84c24b80ea808f 0x358c2d785a50a9e 0x14c441b89751222 0x208c3d587d315ca)))))))) (q (q (q (q (q (q (w 0xf9c4ab88531036 0x25dc1e680d302fa 0x15600081a30072 0x24444ab852d145d) (w 0x1ae47082230436 0x1944235802d059d 0x2ae12f86b7005b 0x1540358975084a)) (q (w 0xc2c005823d0c02 0x11c55680c50c66 0x9b401c800102fa 0x6c1c1823f0e8e) (w 0xb1a023c0d30692 0x2774147843d0bee 0x6c1c18039008e 0xab2023c0d30692))) (q (q (w 0x236c3d7826d10a6 0x1ccc0008047118a 0x358c2d782d080ab 0x25d4303821701ae) (w 0x25dc5268a0f01ee 0x1baa035c1590346 0x254c35b82230186 0x10a42118bc712ea)) (q (w 0x1542f8848500d6 0x234c3ea87af024a 0x1a3c319830b11b6 0x1a340cf88c50686) (w 0x8fc1368977008e 0x1c8c00d80d302fa 0x1ccc00083cd0346 0x44c16040478072)))) (q (q (q (w 0x178c3bc82050032 0x10d40be8613009a 0xf3400d865301a6 0x5ac02385490072) (w 0x19c200cc001020e 0x11bc1f386cf0516 0xf3410c825712ae 0x6c1c180390002)) (q (w 0x174409404d81a6 0x18cc1c186cf0516 0x208c3e9811c80ab 0x255c08f85ed1002) (w 0x184c026805507ce 0xd2400d8653086a 0x314000810702d6 0x11c03c8019155a))) (q (q (w 0x136069817d0072 0x88c36180a51221 0x124c37d81ab0efe 0x5ac12b85ff1ca6) (w 0x23dc4168b2f0fa6 0x78202ace51105e 0x25d4212825f0d6e 0x2ab4026840b00aa)) (q (w 0x5f403c81070032 0xe43998001079a 0xd2400d8383008e 0x86c247404d81a6) (w 0x255c4ec811f12ea 0x25bc163801500ce 0x1344ee828f03be 0x6c06983830692))))) (q (q (q (q (w 0x1ccc00083cd0e46 0xe7c03440158072 0x644ee810701a6 0x5f4023800100f2) (w 0x13601c80150d1a 0x33c1d6814d0161 0x33438787170e2a 0xa54194817b01a2)) (q (w 0x1d245ce83e70d9e 0x2e244d040558852 0x2434786330116 0x244451f82470a5a) (w 0x20dc311804906f2 0x283c02a8957023e 0x1ebc3ea8079149a 0x19ba004c9dd11b6))) (q (q (w 0x1a3c31981e10db6 0xae451f824704e6 0x24195839d1086 0x27743a4804d12ea) (w 0x1e446d80191016 0x543468081118a 0xe40be8733008e 0x41e6801b01a6)) (q (w 0x18cc3d840018f02 0xeac21686cf047a 0x1d1c004c3490706 0x34c00d80390172) (w 0x15c16640158002 0x1b3c1458daf0ce2 0x2421688f90e12 0x261a48383087a)))) (q (q (q (w 0x1aa200ac7810029 0x29cc18a87a704a6 0x1efc4be826f0aa6 0x2934040868d0242) (w 0x665558a3f14de 0x5ac0e982050041 0x194c21a8613020e 0x1a340be80650036)) (q (w 0x42c09880150102 0x8601c80d30002 0x234c13680191069 0x23645a488db0faa) (w 0x8403c8c430ea2 0xe4399831b055a 0x5f400a80650d1a 0x34c000810b0262))) (q (q (w 0x1ad42d285e48033 0x25d405786eb0152 0x244410d81590a5a 0x4840e2848f0352) (w 0x1a3c0f6883503c6 0x9b4040801b0032 0x310c3a888db0faa 0xc6c156802100f2)) (q (w 0x19434680390e66 0x42c098817d002a 0x255a00cc0d30002 0x254c48881c507d2) (w 0x1e4136801906aa 0x19418d82ad0042 0x54040868d02fa 0x34c000810b0262)))))) (q (q (q (q (w 0x63c080390e66 0x56043808d019d 0x66146819d12f5 0x24d200dc62113c5) (w 0x2aac0e540219162 0x11e19d82ce8073 0xdc17383670621 0x18cc0f68263047a)) (q (w 0xa2c16640378706 0xa72024c3830676 0xd9c589404d863e 0x13602d804c80af) (w 0x10da02dc3590a3d 0x51c067405d82c6 0x91c1a887f280d3 0x25e41bc8a3d08a2))) (q (q (w 0x1ae56781271262 0x1c3c36882d70015 0x2b42052c6eb0dc6 0x2a629e813907b2) (w 0x23ba057c6d51779 0x182a058c30b02aa 0x2c451e40c38c1a 0x1e450e40cb8d16)) (q (w 0x3463c58a33019b 0x1a5c477852703ed 0x331400540d381aa 0x3a6206cc6071bd2) (w 0x22fc3e782470662 0x1d7406c8085035a 0x50451e8cf50d66 0x24cc09383c50102)))) (q (q (q (w 0x27d40428b6c81c7 0x133c1a9860700c2 0x49c1e28115121e 0x1ac3e740859266) (w 0x24cc1e280e3010a 0x1e2c51985af01c7 0x7a2068c1e901a2 0x28cc068858b01a6)) (q (w 0xaca068c5af0f16 0x23844ed83a71632 0x15cc2ba8d2f143a 0x18406986b900f2) (w 0x7a402f860712e6 0xe2075c4351266 0x29443e78a3d159e 0x28742e18c970282))) (w 0x17c3c58a330b0e 0x2554499811f078a 0x3981a2 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,121),(1,544992185599828009),(2,144295842330121435528249441377823521710103),(4,1135034112642809896),(5,14631420108),(6,58336316040571100955320351),(7,139103322218702),(8,9335083949321524772904),(9,100609676443681),(10,84122438541352),(11,108203214755541699464388678),(12,968374534258720808),(13,7896161332229927927872),(14,794689),(15,1013428677843853465),(16,869278299288158232),(17,255942917925610919816231795776972032517667797002952729),(18,1013409982320402517),(19,62871669684270893469147278),(22,584377824689800799286495313960),(27,9076838541687330865192),(28,537330962421010007119001722921),(30,37782068178775651660480541),(31,103371053324002928567246873),(32,2072663),(33,5760590610672940217361586024874015),(34,139103321989175),(35,1044931331824353320),(36,127005338173480),(37,569517707924716391023269757081),(38,126455045546025),(39,124824173590529663033212935),(40,936845489248239751),(42,4685793756146604820708925977649309),(43,9076816018191838306356),(44,1139534415212847257),(45,93091900048576693099929641),(46,84626873656075321581182984),(47,702645112807104545),(48,1013432526134935672),(49,71939646448099337735315495),(50,15099961385),(52,959350843269857414),(53,1032518461749699189009671323673),(54,1013427026428895272),(55,463918594066292761),(56,84627205701971148200394772),(57,10330428898801078157329),(58,262464748901864310168371920935),(60,15101255893),(61,84626873593024926529536017),(65,389329884951174371177438964367626783047694),(66,381158292350892299537925472679491627556904),(67,84121834545192),(68,106113543675944),(69,1044961021927202980),(70,84121834528808),(71,84122371432488),(73,648593671881523241),(74,1013430876867567812),(75,10478385691994167156756),(79,1013430876733300889),(80,8449622214986440482936),(81,8707908152261720997904),(82,75868803088981793883685039),(83,1062975420101042216),(84,571993588077164179517206462584),(85,70126147101309534108753960),(87,8560325191378983583918),(88,8523427206229678268536),(89,1135030815383560279),(90,542282119628050410523604418692),(91,58337718240857721156993156),(92,9298122889581065871412),(93,9076662876008936013876),(94,389300641935207681905832873525591345864708),(95,106115153985564),(97,8449613206687674048671),(98,1031448023484866600),(101,69823509831551998130724905),(102,123709487513684),(103,9798992004),(104,7932807082813543686197),(105,9335065932173967810680),(106,1139534415481471191),(108,8302025744948516872349),(110,84931392511760914035556374),(111,990910679572586548),(112,123155503849496),(113,42041399453617388947762145951222341685),(114,138546787024920),(115,876598),(116,106115153985633),(117,4564094348578000006392149071896629),(118,1013427024415465512),(119,860283745827127432),(120,794711),(125,37783433354946641343717405),(126,972894629782560904),(127,689131016531509288),(128,35062058781546488552169492),(131,14362288214),(132,1531271707766267929),(133,12953264180),(134,116010960257179),(135,972895727280775208),(138,84627943612281338514841617),(145,8523220017553651859496),(146,10330559516385485201430),(149,1013432525731913848),(151,8322211925),(153,287219016031262897973487648788),(154,707149264137011320),(155,122610379268216),(158,117107988783156),(160,454910295165706265),(164,117108257234996),(165,1013416028762390664),(168,117107988668468),(169,4381527898809696953380541612195893),(173,1013427578130890780),(174,10367633149618316058644),(183,119998505701174801837842436),(184,959350843269759108),(188,123709958037657),(191,716156463525953656),(194,37782658488096809248170013),(197,74357424381469331945603206),(198,8449581681490282053765),(200,972861642218987560),(201,8523395679932774604932),(203,1387164214258737193),(204,702645114753835061),(208,1008893188419747873),(215,1603406818850963541),(216,1013430876934234232),(218,923344037020311688),(220,16980123825),(222,8302025739450220535928),(230,344403809019168626606826893476594908864647),(231,702645112807268373),(234,70126183859667699789512744),(236,1107991623486570536),(238,17281728725306157454137726289309761553),(239,1040432131048800296),(240,129757876101284),(242,8486475169637701443737),(244,16912416833),(246,127008962355252),(248,74357498019806494961467432),(251,9335065929974877388920),(252,11363577191111229612061),(255,589330793846625478553500041268),(256,123709353599129),(257,8302007727800557142149),(259,124807321936022),(260,267919926185126806106473582639021837149838090598645826),(261,129756265242800),(262,1071982619355644077),(263,932349587141902486),(264,59318949502366034511374695384031141913),(275,3578916077418297106452),(277,139103724937409),(279,74356870952122223957688470),(281,10920936392636995239961),(282,14362271799),(283,373892952779227721791260794900),(284,10920927384338228887577),(286,1108012517094187048),(287,14363033721),(288,3837386691975114776598),(289,12013690932),(299,3210048751589394915359),(300,39549238965583888980497417951418458120),(304,90718635196456),(305,125905154768936),(306,7932924201697455186054),(307,12953567377),(308,609136321251372740621709639720),(309,1013428677844246687),(316,1013431426018943096),(320,2072790),(321,76473007694820935024934952),(323,100617059360808),(324,8154397735415658455092),(325,127005338427432),(327,127005875298344),(329,11437481273091007356953),(331,15436669071),(333,1013428127484076185),(334,1035923583015108649),(335,1035927981531652233),(336,9298019300744604385333),(337,1022571721747150195295640870967),(338,1013429777423065292),(341,8376887734489120849310723657113604),(344,12885926008),(347,257522057164172480027539349524),(349,257511175503576324164628512785),(350,9076667379609167405107),(351,7674764375100700631092),(353,30527332525343723378384916),(354,792724804889280552),(355,1044931881714614312),(357,287228386386983566310224666649),(359,1044931881580167208),(360,15384998935372486844436),(365,1022570210552941656464167460886),(368,1071986468787331217),(369,9335097457920578281524),(370,1062976521022079152),(371,12483674284),(374,1878056576125411348),(376,1207024624592855044),(379,1564849),(380,9076766458802043297844),(382,1139532216055480440),(387,49187399129987718734583325122975825926),(388,16980123807),(389,127008962699471),(391,250080814852660957329867571208),(392,97867541938228),(395,16980123700),(396,16980295800),(397,12953509940),(398,139101174366375),(403,8818480512724427219084),(412,31131869181592187378540564),(413,11879702568),(414,419247152002725521851546772524310066266118),(416,16913268856),(420,12953460776),(422,1753174),(423,229252134264858),(424,15638241320),(425,11879456808),(432,51509978423460749717120252819319996420),(433,14362280033),(434,12282388532),(436,1107989974219931700),(439,8523251546600273862791),(441,9076843046387410395302),(442,1076490618170753244),(443,139101173907484),(444,1387139475112755220),(449,15638257704),(450,117112150016204),(451,1040435979809374248),(455,119688268305299409180672066),(460,12953567272),(461,106114684649631),(462,89467631891887673955491848),(464,79172890468361),(465,104465886920854),(471,1013416031312666681),(475,105565330546729),(481,8523220018653901873302),(483,1013428674085757048),(492,8523368657784918974599),(496,90170222338100),(498,1135009372222750773),(499,12953436317),(501,16980074548),(502,16979828788),(503,12101532542244747419653),(504,16979959860),(505,12953296948),(511,1107986125392363572),(513,12618104422856248205331),(514,227806658968441818881730986004),(519,93696104744499372198453273),(523,51509978423461958606037370452352213017),(524,5839167553),(525,69219305198682468769243342),(528,123709823844497),(530,106115691282591),(534,12953436212),(537,105015575691422),(543,1491011),(544,841834289473951532704092815366),(545,6510272597),(546,3726625139647538602004),(551,4612122915425703084052),(563,1139534415145738326),(571,7969961827575153287321),(572,32040334654437557770166290),(573,74357129233564151250870431),(579,16980123831),(584,1013432525396369528),(595,11474338740137988890665),(596,1108012517295775942),(603,35062649252997782615531561),(604,3969701444668359264244805556172129060753260593),(606,8301967182756440096913),(607,1062963875161702575),(610,11363577186163427287069),(611,968382234062151812),(612,12618536782715201241110),(613,138552828133500),(618,1044961021390094500),(620,139101174489247),(621,968358042658701432),(622,84930507207660813119053849),(627,309501936738399741272404402184),(631,309521886043722871594081992733),(632,76473007717344430653481012),(634,12101532530699741110277),(635,76170259604968678054133910),(639,129757943029936),(646,131402243891334),(653,138551350992960),(658,1062972121566273712),(664,1396146124611641369),(675,12953313332),(679,1531274456545656852),(682,1044962121573064870),(689,1044961014946766885),(702,999917878962077846),(705,100059383767081),(714,1035947775090065607),(720,126035128804232467466305562),(721,4462664967283387007182228157538357),(732,1139534415213011077),(738,11363716799401210322964),(743,8080633258427125235852),(744,1139531116677685405),(752,1044961021926613044),(756,108206203155103788065808425),(760,1044962122311065775),(766,1040437629076996246),(785,11363446580124294914068),(795,609136625549164755797656281223),(802,1071984268623224977),(803,139103724937380),(806,127008962437172),(812,15033409656),(814,138550210428981),(819,7969952822022145998981),(824,1071984270166769830),(826,16979968052),(843,1013430876934693071),(846,752181411314696312),(847,7932969247040450379935),(848,15033368641),(849,1031444175731146949),(850,1013428126947205273),(852,32039670540121858879045636),(854,13134644787616005505101),(855,83566709350441),(861,7852449877),(862,116556286320705),(863,12618104421206980812825),(864,138554371768524),(869,1648378493358686254),(873,37782141979262745380798493),(874,131407076245678),(875,8053776449),(876,12885885015),(878,8322482263),(882,37782916742528135034478621),(892,105015575683230),(905,3300651863796167059305211869282711465090924548),(909,139102583947384),(911,959380530352267398),(920,9076784491345179041942),(935,1013427578131185728),(937,93091900048575593386844185),(939,19608465912768791294706374096405577748),(946,1076479072627450006),(948,139103322153113),(952,1139534415615606904),(954,8523409190731657134287),(957,106114684543133),(972,7932969212397511671838),(973,1787965337157812228),(974,123709555384525),(978,14942295089804420415504),(980,1139540462057152705),(981,3383607),(983,3547445),(985,4381379329379337548483370460454948),(990,711652309847171095),(1001,3514649),(1002,3547417),(1003,3136194219649267867665),(1006,108203214782563847118823462),(1007,3416349),(1009,3547421),(1010,11363446580123690835993),(1013,3514655),(1014,113260906021007),(1018,986407079945412756),(1019,16980123822),(1028,3481897),(1031,1783483730447679532),(1036,292172589650934328110566522900),(1038,309501634506859269222190727188),(1043,16980123838),(1047,3547447),(1048,68916815471344631917691028),(1049,126035018231867610875183154),(1051,10330428911995486150673),(1052,232759023588502154495169576980),(1055,2109531549725297279084583350173704),(1058,1860043276791570457),(1060,1013431426489106552),(1061,3136194219649939005465),(1062,7932955736241568268447),(1065,1387155418165714969),(1072,1265568125978664985),(1075,262472305868950137102397882384),(1077,9076811514592278274198),(1079,309501936738399741272404443144),(1084,68916889258320926755922052),(1086,519971729775709069431165598762729023684652),(1087,3800484173536549052457),(1110,3383655),(1114,129660430352385630879850521),(1119,16926916991623802107625480),(1121,139102919524565),(1124,124826092412252981700476978),(1127,10330428911995217690629),(1131,562197980131808863023061021624809118048294),(1134,126034354072493372568150057),(1135,1787965337627672585),(1137,3416445),(1138,419247152002633911266214393359404347064326),(1139,139104261300276),(1142,3383679),(1143,119860593524856),(1145,824242854582845560),(1151,1139534415682797773),(1154,4624924244112600370573806167687221),(1163,9224371956382870790301),(1165,1031422181739896884),(1180,972895727280873524),(1185,7969948288735704571957),(1186,8302007724501015715990),(1190,8707908164362255843521),(1191,2535563671855448907461402672087084),(1196,12953460893),(1197,12953313437),(1198,9113736533434378256436),(1199,106115691372596),(1206,8191322758108935544991),(1207,12953510045),(1208,20771540404127925831882873617476927508),(1212,15384967400829246414868),(1214,12101519022650443505689),(1215,11437445230550093045801),(1218,8523395679382884892825),(1220,7261870192367526728186649626689543),(1228,131407143190700),(1244,2150158273491347520844867620093956),(1245,8117540287059971874949),(1259,66498779337617298539855896),(1260,106114684592287),(1276,14647012049144898576388),(1277,972895729294188679),(1309,123709958062285),(1312,8301998720047989383261),(1313,107598235323386772274356229),(1324,12618104422856248696854),(1325,3416421),(1327,232759024105024499357919133704),(1328,936844940431990920),(1329,33551491928950896100589612),(1330,3383639),(1332,549707644649546348882117705848),(1337,15385052987366054330388),(1341,1540282755446104086),(1342,9335115471769868869780),(1344,93694961032856553415680031),(1350,981885336094474395),(1353,139104798736604),(1354,108203214782563847118823494),(1365,3416405),(1375,262470492037476332793191841836),(1377,16912416865),(1383,3416373),(1384,80273342496888),(1385,10367592617771425742868),(1388,51177630859696522371364061689178914822),(1393,287228385538433338920390615060),(1394,3514709),(1397,105015642783903),(1406,762647537207484560066054889492),(1418,35062427851553545898213396),(1421,272378244514564324466885181462),(1427,1535784652907249672),(1429,2150158270771006118234128973406212),(1431,3514711),(1435,1531279404348096532),(1436,12544308442110800461844),(1438,12544222866021097578525),(1439,12544240884268098887705),(1457,11437274089915626602521),(1459,14610298737421724516418),(1466,3481929),(1471,2109509262572796326225276819390472),(1474,2352987320683521356116354364768264),(1480,10367484518184618508308),(1488,869299743724863518),(1492,67103352950438941372235908),(1493,1265562078530797588),(1494,123158188236864),(1497,11474397262193998839828),(1498,972895731307806868),(1499,227806659411186194648897060872),(1502,130857454641328),(1507,106115691372716),(1514,32702415023542671729326757736682542253991788879876),(1516,2150128559605231334346751075393563),(1520,968374535333118072),(1523,12953444519),(1530,1107994922022486151),(1534,19275672131033363205785930285594124308),(1536,35062649212482430412439572),(1539,139101173907510),(1548,1013428677844271263),(1549,123709555400911),(1553,1004420928095117432),(1557,3481957),(1558,118757524684933),(1563,702627519077785685),(1583,12544348966810663952413),(1592,968361341193584760),(1606,107598678076773038438522948),(1609,12101532530699875459097),(1611,10330428905398617710612),(1622,1572961),(1628,16926990787607296603267080),(1629,8412688192243149996164),(1636,153521491862174761383691993096),(1641,936844940431990924),(1643,130307430326404),(1644,1477290084553752584),(1652,104465886920727),(1657,9335065929974743072916),(1658,139105000005852),(1663,15436013655),(1683,9076770979996407218326),(1699,990910679573217413),(1700,227806659411186194648897077268),(1704,128108541542441),(1708,67),(1713,123709958094993),(1718,7932955736241568268438),(1719,9076770979996205965462),(1728,74357461301979076927676551),(1729,1139538264443338916),(1732,9335165015764084760708),(1758,977398225181523992),(1762,124825059254943575884357657),(1767,1130524467044843668),(1770,3800484194429417340950),(1773,14362787959),(1779,123709823844559),(1780,123709957972125),(1788,1139534415213011140),(1798,11363649243757330972713),(1807,886400735277397600363138818086),(1829,11363577186163293044765),(1833,1540278906819698713),(1835,124825059254940277282226201),(1836,623989790068521253647528067228),(1860,2150190453584401461496005454520324),(1864,1860043276791988246)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2677490 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23fc06a86970015 0xe407cc1e901ef 0x1e2c51980d101d6 0x3ac07c40398b5e) (w 0x16bc3c58a3301a2 0x4546b1890e81f3 0x170c528806b0f9e 0xe407c8587143a)) (q (w 0x3ac4aa8933078a 0x16bc3c58a3301a2 0x3462d1855c8073 0x16bc07cc58b01a5) (w 0x7a43c58a330072 0x33d435980a48073 0x202420b8232814b 0x1cec40d88210f56))) (q (q (w 0xfec4f8410384f6 0x8bc3d441058072 0x11a435184c70416 0x6e467a8afd0eba) (w 0x1d2c29e85af0d66 0x2040d687cf159e 0xc3a089c03913e2 0x44c08bca3d0102)) (q (w 0x4144aa8231023e 0x44e35789331466 0x30c638820b0b09 0x2a4c3ae84690d46) (w 0x1acc0dc8cf515fa 0x1f3c56780c38a7a 0x20411381ad12e6 0x47c08b811f0462)))) (q (q (q (w 0x276c1fd89550462 0x27c451985af0226 0x44e35789330072 0x33d41a8875d0149) (w 0x16bc052c7f70692 0x14c208bc03913e2 0x46608f83591766 0x298410b852b1845)) (q (w 0x243c033811b818e 0x5643e98837035a 0x10941be81331046 0x1fdc1fc811f0462) (w 0x47408c8972823b 0x47601c89f106b2 0xe941d18357046d 0x276c3a58bc7050e))) (q (q (w 0x47c5198231023a 0x28f4396810512aa 0xfe44998113022e 0x41601c89f10fee) (w 0x27c408283b3180d 0xdda082c9330072 0x41450e81138b7a 0x2b0c01c89f11466)) (q (w 0x1d1c6c041059466 0x19c0da83a0822f 0x4c60228c06823b 0x4ce30086050835) (w 0x2ea209dc45909e9 0x351c2ae80d10332 0x28742c386970a7a 0x29442d789550b86))))) (q (q (q (q (w 0xe44f881050262 0x1f5c3bd897281a3 0x243c50e896f13b6 0x16bc0688d6300f2) (w 0x27c41a481051266 0x107c03a40d18072 0x298c3ee8a950efe 0x1f341ad88ad11da)) (q (w 0x22fc0d684e704aa 0x1cec10d811f0eaa 0x1c0a98bf480eb 0x1d2003c18b1a4e) (w 0x1ca45058a490232 0x25cc2db84c10bce 0x10841d0890f0c0e 0x25542e18a1d0b0e))) (q (q (w 0x24cc2d7813114a2 0x31451e8a450cfa 0x27c408280d100c2 0x114404a40758072) (w 0x18bc3e78a5b0c7e 0x1e3a580068233 0x1aac39481190349 0x1194101802f09d2)) (q (w 0x276c003815917c2 0x291433e80750766 0x1840628a3d0a4e 0x181c4b9821b023e) (w 0x161c21083a101a2 0x29444aa85c3143a 0x16bc01c89f10262 0x252003c933020a)))) (q (q (q (w 0x1c1c186eb09be 0x16bc4aa85c3143a 0x27c41a4813114a2 0x34403085270072) (w 0x25e44144007820a 0xecc298812708ae 0x25bc03c89db143a 0x25cc0628a3d000e)) (q (w 0x24cc068860700c2 0x1e082803913e2 0x29444aa85c30199 0x41401c89f10262) (w 0xcbc4fc8b7e805f 0x11cc1c78abf04ee 0x188c2e2813b0942 0x1f3c3e88acf16ea))) (q (q (w 0x256c4b98223192e 0x189c6b18511121e 0x1ca45058a490b5e 0x24cc09380810d5e) (w 0x1e450e85bf0b66 0x1a140988a51005e 0x41401c89f1000e 0x584060804e80eb)) (q (w 0x2394239824f1d12 0x107c4a788bf06fa 0x188c2e28a630efe 0x1f3c3e68acf11da) (w 0x1ca45058a49192e 0x16fc2d981270102 0x1b52027c73b0eaa 0xb841aa80ad064e)))))) (q (q (q (q (q (w 0x1ad40278223121e 0x181c03089730a4e 0x291403a85e70c0a 0x28f4357813114a2) (w 0xbc03c8a1d0282 0xe44f88933000e 0x17c41f3404f820a 0x256c4b9884b13b6)) (q (w 0x50451e86330d1e 0x13c4998079143a 0xe44f88007005e 0x43c0b84007820a) (w 0x14f46de89d71a8e 0xbe0d18565143a 0x13e2d783fb186e 0x156c35184db1add))) (q (q (w 0x16f450e8dbd1a8e 0x2a4c388875d12aa 0x15943598cf507f6 0x1864f881a30b5e) (w 0x18bc33f82b713b5 0x2b442288a4513f6 0x156c08881390152 0x14f46de89d71a8e)) (q (w 0x68c2d78565143a 0x18451e8113000e 0x27c40038a51009e 0x52027ca330072) (w 0x1c0e081bb0306 0x28cc3c1804e802b 0x43c0768170809f 0x136c0c840618b16)))) (q (q (q (w 0x170c4aa813f026a 0x162c00a8061143a 0x1c027805914a2 0x189200ac03913e2) (w 0x276c25b8a3d0266 0x51c0548a4503ca 0x194394858b0b5e 0x29442e18a1d002a)) (q (w 0xe44f8800700b2 0x287429e89d7009e 0x68c2d785650b86 0x27c4003805914a2) (w 0x7a00ac04f0072 0x544aa801f8b16 0x11e2003c007009e 0x334a00ac5370a6a))) (q (q (w 0x147448787f7012e 0x1f7c44b86170a22 0x20643e787d50ef2 0x25cc1d98231034e) (w 0xbf201cc11f044e 0x2941a886b309fe 0xd64569404f8692 0x19c08d87f680c3)) (q (w 0x18441b81ad121e 0x1d0c003803902b2 0xecc08f822712e6 0x13c51e872d0462) (w 0x47c113897309b2 0x1401c406192aa 0x282c52480070aca 0x1d0c4aa8061143a))))) (q (q (q (q (w 0x3a44ed40059586 0x24cc5198a45000a 0xca4063852e800b 0x1b3c2aa8bbd0dd2) (w 0x13643fb83830516 0x276a002c0050692 0x144b98487044e 0x24cc4aa811f1466)) (q (w 0xd041fd8a331586 0xce2002ca33195a 0x1cec4ed827b082e 0x308c1058a4512da) (w 0x17342ef82fd0162 0x292435981b90186 0x1eac3e78acf1416 0x14f404081ad0f9a))) (q (q (w 0x9cc34f89da8073 0xb0c11c835706b2 0x1f444048039147a 0x2caa01cc081035a) (w 0x7ac0f7824f0392 0x2b3c31187df117e 0x147408f81ad0f9e 0x17d430b85190a26)) (q (w 0x2924003803912e6 0x6b43ea88971416 0xe608f82310102 0x1c01c82d11439) (w 0x8c404081ad0f9e 0x25544f88ac3023e 0x24cc51980050d5e 0x27c41fd8a33003a)))) (q (q (q (w 0x2b0a002ca331586 0x74002403987f6 0x19a442640059466 0x1346b6406192da) (w 0x13614b896d0e32 0x49403ac2d10f9d 0x49c35789db02c6 0x181c23d40959266)) (q (w 0x14b405340978e96 0x2cfc41b8a3d121e 0x1d9c3558079143a 0x1f4c39480070eaa) (w 0x1ebc475882315ca 0x4c452883590ea6 0x24cc1d9800513e2 0x2940448954814b))) (q (q (w 0x2b3c42940a593e2 0x2944b985311052 0x24cc0028079143a 0x29e03c8004814b) (w 0x144079850d05c1 0x10a45e382ff0602 0x20da028c52d087a 0x29c50e82d10f9e)) (q (w 0x2554499811f000e 0x276c028890f12de 0x144f88349014a 0x153c2b18766815b) (w 0x2b3c55588e30702 0x6945c287cf0e06 0x2ac27b40c18e52 0x3141a880c102b2))))))) (q (q (q (q (q (q (w 0xe02055c96f0692 0x1dfc25186f70c76 0x203c5b386c90a2a 0x26404d809d13f2) (w 0x1d9c0e381fb03fa 0x6940f581ef0086 0x1f8c4768b7511d2 0x21cc57287d50f5e)) (q (w 0x2cfc22b887710da 0x29c50e80ab147a 0x1d5405683af12e6 0x1ca45058a49000e) (w 0xe840988a51023e 0xd24028890f045a 0x2944ed896f12aa 0x10e499800513e2))) (q (q (w 0x14b41aa82e51489 0x13bc48781030d56 0x25543aa84e70ea6 0x25451e897312b6) (w 0xd640538a1d0282 0x282c524800713b6 0x144f8813114a2 0x24cc02180810d5e)) (q (w 0x18417d84d4812b 0x43402682e70016 0x19741ee85a5151a 0x189c25e8213042e) (w 0x14b41aa86070852 0x56410d890f12e6 0x1f3c0928c97106e 0x4c400381e305a2)))) (q (q (q (w 0x254357800513e2 0x28740a08a3d024e 0x10e0218933014e 0x10c4aa896f0129) (w 0x3ac2bf404393e2 0x161c2dc85d5120a 0x10c0028a1d0a7a 0x175409980f680c3)) (q (w 0x45405140958b0e 0x1ac3b887cf0a42 0x1acc04a8a1d0022 0x24cc02183c5000a) (w 0x1e14021401186a2 0x10c00881e880d7 0x37e42ea8d888023 0x1450e80610b72))) (q (q (w 0xbc433e8c8c80c3 0x237c09187bb148a 0xd4c4ed835d048e 0x7e4725837903de) (w 0x19c1d0807700fa 0x2edc3d787e31856 0x2cfc22b887710e6 0x24cc08f83c51416)) (q (w 0x1ac528407d8e5a 0x28f403e806100d7 0x1c4aa805f0022 0x2eac04240618086) (w 0x1e450e812708ae 0x10c0028933000e 0x1840088a3d03d2 0x1d464b40118086))))) (q (q (q (q (w 0x3ac07b4061943a 0x142c380430baa 0x17c08f806100d6 0x10c1e2800712aa) (w 0x2872008c9330022 0x142ee807901c6 0x10c0f480110086 0x20c46a380a8800b)) (q (w 0x10e02682168023 0x1a92026c1470319 0x199c65d406b8bd2 0xbc02782fd0e3e) (w 0x36f429e89f1021e 0x159400281a3143a 0x156c2318a3c809f 0x1b9a03ac5df10fe))) (q (q (w 0x29f43b2857d026e 0x1acc38f84db0416 0x28f40e6804d0372 0x25cc20e897f094e) (w 0x160c03a88ef0612 0x276c4f888c3009e 0x28746de853d148a 0x2b0c2b280050346)) (q (w 0x1bec43e404d9466 0x7240e384cd0136 0x7ac0f7854f167a 0x22443f18aab11da) (w 0x147430b88971126 0x13e2fa8221025a 0xb143fb8035016d 0x23c18e8827036e)))) (q (q (q (w 0xc407740358692 0x209c26d82c50fee 0xd240478035063a 0xc4027890e8063) (w 0x1c1848973083a 0x25543a189f11416 0x28cc56180051466 0x198423986a8806b)) (q (w 0x116422986ff1312 0x208c572854f167a 0xb442628829115e 0x1a14096874306b2) (w 0x13401a858304f6 0x28cc4aa8a49000e 0x261201aca4513b6 0x1b3424086e9026e))) (q (q (w 0xd2450e802f05fa 0xbb4449402f8706 0x4b41158617147a 0x6842fa851d005e) (w 0xc240188973121e 0x145198955000e 0x1e5198ac313e2 0x36f429e82fd0021)) (q (w 0x20a2008c5650346 0x114420e839711ba 0x11dc0ac8bb512e6 0x442408d6f0e3e) (w 0xf640658a3d0e7e 0x14f46de88c30162 0x140d18565143a 0x28f2008c74706b2)))))) (q (q (q (q (q (w 0x44096822b088a 0x160c56189f112aa 0x28cc4ed8035000e 0x1e4f88a3301d2) (w 0xd2421e829b0541 0x462c58c1b00b2 0x10743bb806b12e5 0x206c3d588ad12fe)) (q (w 0x440328685098a 0x1e450e895513b6 0x27c40028007148a 0xc60068972805f) (w 0x142c58389012e 0x9ac3988e58806b 0x1642c586070312 0x1dfc2f38a3a809b))) (q (q (w 0x19bc43586c30016 0xe541cb827302b2 0x1cfc0268973083a 0x23b4319868f0eaa) (w 0x61440d8a3d0f56 0x1d1c0088065098a 0xd44ed802f06b2 0x294460d8079143a)) (q (w 0x27c4003858b00b2 0x1e2c003c955000a 0x3e460d87708017 0x1c0f480050b16) (w 0x2872003c00b1466 0xe4003400b8062 0x256c4f8401193e2 0x28cc00e8010805f)))) (q (q (q (w 0x5cc0b6879a8023 0x1c00f80108063 0x66c0214005800a 0x46593854e800f) (w 0x2dd42a880151925 0x443e787d11556 0x9ac2ca40118102 0xb3a00ac6a51832)) (q (w 0xd8a00fc2c7053e 0x8b40d24035800a 0x289a01cc90f0742 0x13600280438dba) (w 0x3a42027c11f1039 0xc6202cc7cd0e06 0x5740d4406b800a 0x14840de40758766))) (q (q (w 0x164437407d895a 0x1451383a10072 0xd540284059823e 0x2fc4998059010b) (w 0xa8a02cc9db075e 0x206c3bb877905b6 0x1ca408f87530202 0x358a047c3b306b2)) (q (w 0x25e1d0811d0922 0x19f441782931635 0x132451e88830c5e 0x189c0de85e7018a) (w 0x1bc0788a3308ea 0x2660028a271266 0x373c29680330169 0x124447785cf122e))))) (q (q (q (q (w 0x1d408880990a4e 0x25542eb807d012e 0x28cc23a8933011e 0x1640028a2701e2) (w 0x29444f880f11466 0x145138a4500d6 0x16629686ea8067 0x206c03b87790555)) (q (w 0x1ca43a9886f0202 0x1d203bc3b306b2 0x1dc4aa85d7012e 0x289c0208a510ca6) (w 0x1d649989db000a 0x21bc03bc95b12a9 0x276c1d983590102 0x47c03b408f9266))) (q (q (w 0x294404780751266 0x1d60028a270082 0x784336884906e9 0x11bc34786330952) (w 0x9442b785e7147a 0x1f943818a7b048e 0x10452889330ea6 0x1f3c5678005144e)) (q (w 0x15203bc7cd14ca 0x6a202ac00512b2 0x1544aa811f00ee 0xebc39e83990102) (w 0x28cc03a84290e92 0x27c45138033006a 0x1d5a019c933000a 0x1cbc4ed8ddb0766)))) (q (q (q (w 0x145138933024e 0x24cc093844e80eb 0x1de0028a27025e 0x1cf42a88a4114b1) (w 0x1f3c3e68aab14ca 0x1dc5198399024a 0x49c29980750852 0x289c0198a1d0e5e)) (q (w 0xce499800513e2 0x93c12488ad17a9 0x139c45f87cd0e02 0x1a14040822d106e) (w 0x19740574075823e 0x124405083551aa2 0x12f44248d630842 0x282c4aa8075121e))) (q (q (w 0x4c452889331492 0x289c522847519fe 0x37a45344075800a 0x22b400b802280ef) (w 0x22ac45087af14ca 0x9444a686ab0c82 0x28451e8d510c5e 0x124426085270f3a)) (q (w 0x175c03e80770bce 0x33fc23a868500ea 0x289c5248a0b148a 0x29443948933000a) (w 0x2e4441b40178262 0x243c0e185af045a 0x182425e820f0c4e 0x8e499811f0a42)))))))) (q (q (q (q (q (q (q (w 0x1a3c10b808b0921 0xdbc1e18a3d01ae 0x22fc1ab824704a2 0x47c487822d09ce) (w 0x11c43d240759266 0x116c1f787ff0946 0x20245ba8713060e 0x94434587e51042)) (q (w 0x124426080a1147a 0x1d406d8d630842 0x1544aa80231092 0xe6404080170ca6) (w 0x28cc09883af14a2 0x5a40ac8a0b006a 0x5ac4ed842902be 0x1451389330066))) (q (q (w 0x16ec58a401793e2 0x4bc49981270e5e 0x8e0028a2708ea 0x22bc3d7833d0cc1) (w 0xf416888770e02 0x49c39785c30212 0x18aa01ec12f0a66 0x255413c80770256)) (q (w 0x25141cc8685007a 0x11d40118a33075e 0x29245058a4519fe 0x276c214816902b2) (w 0x289c499803302d6 0x5c2c88a1d13e2 0xd5402c4023800a 0x184355822d121e)))) (q (q (q (w 0x24cc09385c30dca 0x289c50e812f0a66 0x255201ec6af000a 0x110c519803d07ce) (w 0x28f434786330be2 0x287401183870282 0x5ac4ed8429002e 0x14513803302b2)) (q (w 0x95a00bc9f11266 0x24cc00b89730766 0x8e0028a2708ea 0x255408f88610071) (w 0x8c4ed896f00a2 0x5c4b98165148a 0x28cc4998005144e 0x8e4f88349006a))) (q (q (w 0x1b2c16a83130105 0x1dfc0b787d91182 0x23dc46786bf0806 0x20bc3e687eb165e) (w 0x14c42388dc5105a 0xecc12b804f083a 0xce2ff875502ca 0xac04880530c6d)) (q (w 0xa3c0ef8051058e 0x1cf401989db0e92 0xd2401186530706 0x25cc4998005144e) (w 0x28cc0988a51002e 0xca011c9f1006a 0x25cc4ed8ddb00de 0x24cc0028a27002e))))) (q (q (q (q (w 0xd4519813114a2 0x20e2015c02313e2 0x59408f821b0bfe 0x14513801712e6) (w 0x5e49980230d5e 0x2554015896f13e1 0x142c4244017802e 0xae3c2804c8047)) (q (w 0x4e40344017802e 0x16340bf81910376 0x28ca019ca3301da 0x7242d0403d8402) (w 0xd44016404d8bf2 0xe0431c8a3d018a 0x21dc43687af1192 0x14cc09680fb18be))) (q (q (w 0x1be43aa8033143a 0xd640028ddb144e 0x2554528872913b6 0xf6c1f282fb0602) (w 0x5c1a48131087a 0xb64f880351466 0xf404480251439 0x1451389f1005a)) (q (w 0xac01a8a33002e 0xce3b481e8805b 0x28741cc800d1741 0xd4519801700da) (w 0x2944158802d0712 0x8c013402d80d6 0xd542968421041a 0x1dfc51e890f0d86)))) (q (q (q (w 0x23dc0cb805b017a 0x20bc0948acf0fd6 0x2a045718829105a 0x12444b98177083a) (w 0x5e439487550bce 0x282c098879d14a2 0x1940028a271492 0xd4519858d005a)) (q (w 0x27c2011c955002e 0x28cc00b80230066 0x1fd44774023806a 0x175c2c6879d013e) (w 0x146ed80230286 0x5c01a8a3313b6 0x9420c802e8047 0xb403286d312aa))) (q (q (w 0x276c1ac80351466 0x289c0118a1d025e 0x341584023800a 0x4bc0118389002e) (w 0x772012c005144e 0x9cc487864b0cf2 0xe8c123832b06aa 0x10a41bc8207087a)) (q (w 0x21dc4f881870f5e 0x1e1451e89730d56 0x61401286e518be 0x2874299812f025a) (w 0x5c0028a270b1a 0xd4519802d00ca 0x1b1c3bf40278046 0x213c3d788ed15b2)))))) (q (q (q (q (q (w 0x156c228849d10b2 0x102c04981110076 0x3f402589bb0aba 0x179c00685a7143a) (w 0x18944b986110a22 0x282c0d88de70c56 0xd451980651492 0x11d4013873d0712)) (q (w 0x1fc3428005144e 0x8c00b802d121e 0x33a4600402f948a 0x28744a1812d053a) (w 0xb40028a270096 0x5c0118a4512aa 0x212430d85248067 0xc040068a1d02f2))) (q (q (w 0x10a45e382f712e6 0x197401785af0066 0x1ca43aa878513e2 0x14513804114a2) (w 0xe2401a8a33002e 0x364aa80270046 0x289c00680850db1 0x8c01a8a33000a)) (q (w 0xc040f08878801b 0xe1447985fd05f6 0x1e746f3862b1376 0xe240d8800b01fa) (w 0xd451980170046 0x299453d8e0c8017 0x20144018159159e 0x1b9c195839d0f66)))) (q (q (q (w 0x28f436082510d16 0x186c28485030952 0x5e43ce88490bce 0xb40328005144e) (w 0x28cc00b80230e92 0xaf44b9402f806a 0xbc50e80250da6 0x28cc03280170016)) (q (w 0x29440118749004e 0x1451380350082 0xac4016890f00fe 0x14513804114a2) (w 0x2c04282b08017 0x289c006804114a2 0x8c01a8a33000a 0x175438d400592aa))) (q (q (w 0x25bc01589f08017 0x7a002c023000a 0x364ec839b05ba 0x360a00bcbad025d) (w 0x1ef2011ccf50e1e 0x2792006c389001a 0x24d2012ca2908ce 0x12010c021008a)) (q (w 0x174406c40058002 0x161c2ea80f6804f 0x1e30380068057 0x9602080251441) (w 0x15a016c0c9001d 0x1418b402f800a 0xd60008a508067 0x465680951465))))) (q (q (q (q (w 0xee01a8033006a 0x1413183510045 0xec00080428047 0xf600283ea8077) (w 0xea021c7850075 0x4499404b8f06 0x14600089f0809f 0x144466c40538086)) (q (w 0x42c02740558ce2 0x235a029c00500a6 0x16dc02640578f56 0x4f4188404d8a72) (w 0xb1a02cc0050486 0xd242f082cf0d3a 0x14131805906a2 0x4021805993e2))) (q (q (w 0x12c03c8a3280b7 0x27c2025c001144e 0x14000804307e6 0x243c29682be80c3) (w 0x1ae050879c80d3 0x10742ff84dd00b9 0x395c237806280bb 0x5ac12c877914be)) (q (w 0x14367842c80c7 0x1cc03187cc80db 0x29140b58081045a 0x28cc036806900de) (w 0x27c402e89730f06 0x1844aa868f0f0a 0x204025806f148a 0x401d805300b6)))) (q (q (q (w 0x1e0c519806b000a 0x16201dc0010076 0xec1e083bd0772 0x1418d403b80a6) (w 0x10c029c9f10097 0xee01d800113b6 0x10e067808d03a9 0x10c04380470ce9)) (q (w 0x98c1f083510c8e 0x141f94043800a 0x69c20280dc808f 0xce0198ac280b3) (w 0x76000801d13e2 0x16e01d80011439 0x8c00785210505 0x1400e80431252))) (q (q (w 0x18600283108087 0x542031c0050279 0x141b24069800a 0x1b600283ec80d7) (w 0x10b2039c00507e1 0x1433a4075800a 0x1f600283fe80ef 0xda2041c0050f31)) (q (w 0x144734085800a 0x226002891a810f 0x2572045c0051271 0x144af408d800a) (w 0x24600280ba811f 0x1932049c00509e1 0x140ff4095800a 0x26600280e4812f))))))) (q (q (q (q (q (q (w 0x7b204dc0050171 0x140a4409d800a 0x28600280de813f 0xa22051c0050a8d) (w 0x1417140a5800a 0x2a60028262814f 0x982055c0050215 0x1400940ad800a)) (q (w 0x2be00282f88027 0x762004c0050011 0x1400c40b1800a 0x1600280368033) (w 0x28ca01bc0430131 0x1b404c40438002 0x162c29681f6816b 0xcdc03f883e816f))) (q (q (w 0x1a1410f80b7121e 0x54000895512e6 0x1044021858b01aa 0xedc05a827b0ca6) (w 0x7402d812f069a 0x14401b80ab0132 0x10a00ac04f0156 0x4158401d803a)) (q (w 0x1d0c02b40378156 0xdc00a404384f6 0x266404b4015809e 0x291201bc03b013a) (w 0xd3401e80370002 0x1e1404c812f0d66 0x44f8801500b6 0xd8200ac04f0156)))) (q (q (q (w 0x148405340318062 0xd41a88023001e 0x23ba011c785003a 0x78417386b5005e) (w 0x2741858747047a 0xbe0548a450c66 0x197c2da85c114c5 0x1c041af84410666)) (q (w 0x2d8c23982b90de6 0x22b4021880902ce 0x1f446648aab0f56 0x20434287cf0f9a) (w 0x25540e7805f192e 0x28745248a5100da 0x10fc01d827b0002 0x104439f81a30772))) (q (q (w 0x1acc01e8036806b 0xd40008a4514a2 0xd600a80230f0a 0xde01a803b047d) (w 0xec01ec71b0995 0xd601a80370f0a 0x194c1638be7003d 0x44f8802f0692)) (q (w 0x7e01a80a906a2 0xbe29680a51ac5 0x32e410d804712a9 0x27c413d8081077a) (w 0x7c0008015006a 0xdc0518972806f 0xde000803513e2 0x1d2021c41d17f9))))) (q (q (q (q (w 0x1d1c347863306e6 0x56402c404f948a 0x243c3f6822d042e 0x10940278273005e) (w 0x170c02189730c0e 0xc2c0238955039e 0x1cfc01b8a45013a 0x5400f83bd0346)) (q (w 0x27c40228a510e4e 0xec0008a1d006a 0x2cc083401f803a 0x1d3a017c03b0502) (w 0x86c5c240378076 0x14cc4b980670b86 0xb3c0ad81cf0d76 0x289c50e80a3001a))) (q (q (w 0x2a41a88349008e 0xec02284cb0346 0x340378a26801b 0x7c0178653006e) (w 0xde00a801d006a 0xd44006808d0009 0x1912002c03b0152 0x1dfc48786c30a5a)) (q (w 0x2cbc3e688f500f6 0x10742ff8e531b8a 0x25ca006c16b077a 0x1a3c0ad800d078e) (w 0x164452285330596 0x1d5411a81a3144e 0x287402284cb0e4e 0x1d3c00283bd0076)))) (q (q (q (w 0x7c017803b006e 0x1600a801d006a 0x16002800113b5 0x25c2006c1c7069d) (w 0x1c9c0d1815b039e 0x565138533007a 0xb1a00fc0010079 0xbe1a48075050e)) (q (w 0x143a580b100a1 0x5c4f240358046 0x140548351005e 0x5e01a805b0046) (w 0xec1a8802f0e9d 0xd401180050152 0x2bc03b4017802e 0xbe00280238e96))) (q (q (w 0x1a01ac0010d41 0x2f841d6400795d6 0x21c19286d10126 0x33d403b870f0eba) (w 0xde002874b00d6 0x7ac275845317b1 0xdc2d7800f0a9e 0xcdc487852d0dce)) (q (w 0x39c195832d0666 0x25543598a0b0712 0x325c3e78aab0fbe 0xbc499806d039e) (w 0x194002801300b6 0x210420a8439002e 0x1b40e78c970fa6 0x4c02d802f1266)))))) (q (q (q (q (q (w 0xde00b8065000a 0x5c04a8073000d 0x294401b8973000a 0x1e3c280350002) (w 0x1e14003803b003d 0x24b40018932800f 0xe00b8005012a 0x7e00380ab00a1)) (q (w 0x7e00f80e11265 0x2ac4f8802f0a35 0x1e04010402f800e 0x7c017891f1266) (w 0x6a00fc34d000e 0x6e4f589f10d06 0xec2b280030156 0x1c00b8005012a))) (q (q (w 0x28ca001c01f00b6 0x1c00089f10066 0x1bfc4598e1e803f 0x1a1445a8d490022) (w 0xc0408c97170a 0x254522801700ca 0x29442e18727000a 0x86c00389f10262)) (q (w 0x9cc04481cf12aa 0x2141d2815917c2 0x25cc047873b0e96 0x44f88a45144e) (w 0xe24073805b003e 0x1c002809500d6 0xf2008c0030346 0x159401d80010cb2)))) (q (q (q (w 0x25bc00a401f8022 0x450e897302ca 0x159400f80650e9e 0x5c002803b0022) (w 0x289a001c003000e 0x141c489f10106 0x400181f5000e 0x25401d801a8023)) (q (w 0x15940038017000a 0x28c00140058022 0x1a40674003800a 0x2b4030400580c6) (w 0x654048400780d2 0x6400380cf00c6 0x290a003c74b00d6 0x822008c45f1672))) (q (q (w 0x564568b750cfa 0x27ca00bc7850131 0x26c528401b8082 0xc0008a3c803f) (w 0x6fc61680fe8043 0xbe2c581890116 0x203a019c0d50549 0x177401340318062)) (q (w 0x1dac29084be804f 0xcec0698077001e 0xc2007c58b00ee 0x20ec41e87ab001a) (w 0xaec21c824d04a6 0x8a419b8077060a 0x1b4524890f12aa 0x104439f801d016e))))) (q (q (q (q (w 0x162c1358032801b 0x276c345800c8063 0x3c018802312e6 0x3564010801d0132) (w 0x451389330f0a 0x24cc05589f0801b 0x34018c0010047 0x351c2e38830801b)) (q (w 0x45c0c98775000a 0xc2c3853d0c0e 0xce0368a50800b 0x1eac59b8703081d) (w 0x1c43e787cd1556 0x28740198955039e 0xd60d1816300f2 0xd4c6b1802d01e9))) (q (q (w 0x181c03383a10a5a 0x1bfc27684b8805b 0x10e459b84a3093e 0x2aac52d8b751082) (w 0x1f3c3e887d30b6a 0x115c01681ad176e 0x17c50e81210e56 0x181c013802b12aa)) (q (w 0x29440d1803512e6 0x10e201bc389087e 0x440d783610666 0x2aac52d87ab1082) (w 0x1c43e787cd0fa6 0x287439589550242 0x1b4112816300f2 0x294439f8411006e)))) (q (q (q (w 0x219a008c003003a 0x25f421c84ed066e 0x21042da85c1093e 0x1f443e98bb716ea) (w 0x17c64b808108ae 0x68c5248955039e 0x181c0158a1d0077 0xdc036801112e6)) (q (w 0x1cfc00680210822 0x74309800114a2 0x1144f88389087e 0x4600e800114a2) (w 0x170439d82110029 0x29143e687d10b6a 0x56413480711a92 0x255439581cf08ae))) (q (q (w 0x1dc0368a1d00fa 0x276c3a58013000e 0x29440d180211416 0x105401d4007886a) (w 0x184c5058973143a 0x1b403c8021003a 0x4e00e800714a2 0x127c5228473157d)) (q (w 0x29cc5ba83c3049a 0x1704209840d00ee 0xec3e787d10b6a 0x48422b81ad176e) (w 0x2874040806b0336 0x282c4ed895500be 0x68c010801d0c26 0x4c30380270056))))))))) (q (q (q (q (q (w 0x1e00e8a51000e 0x39c003813113e1 0x4528800d0022 0x1543744007803a) (w 0x1dc19d86cf0516 0x115c0d687d116ea 0xb450e805f039e 0x29144b98005004e)) (q (w 0x1cfc345867d006a 0x294409889f10346 0x7c2002c01d0cf2 0x1dc024828f04ca) (w 0x1a2c33e8019148a 0x144ed806b0e96 0x294451380070cf2 0x16000800d0042))) (q (q (w 0x1e400e40078f0a 0x73c2e180428023 0x25cc4aa8011143a 0x1c940d180a3008e) (w 0x34002800713e2 0x14a003c0010042 0x1400089db0f0a 0xca002c34d000e)) (q (w 0x1b44f9400787a6 0x1e1402380b5000e 0x24ca003c04700a2 0x740328001001e) (w 0x1d2006c031002e 0x99c033814b0646 0x21dc3ea8039034a 0x28740e785c3167e)))) (q (q (q (w 0x27c40988a510022 0x744ed83b902c6 0x1c4aa821b0346 0xa4162400792e6) (w 0x1f45f080ad00c2 0x294403b833b050e 0xac4007c74b00d6 0x1d2c058801d00ca)) (q (w 0x840068001000e 0x1e00e800500ca 0xee44ed8785001d 0x28c000893313e2) (w 0x140328007005e 0x335a002c34d003a 0x2c6798a7d0142 0x5c001809f0b1a))) (q (q (w 0x2ac4f88565003a 0x2ac4f886bd1266 0xe00280011266 0x184c012801f0035) (w 0x436b40078aca 0xc8c219400b800a 0x19c1d0814b087a 0x25cc1a4838900ba)) (q (w 0x7402389550146 0x3402589da801b 0xc000800b13e2 0x20402e400d800a) (w 0x34002804712aa 0x2c4f889db0006 0x27c4051800112e6 0x1b62001c0010016))))) (q (q (q (w 0x3600080050096 0x1e0400340038006 0x20ca007c01d0046 0x1341f786ad1372) (w 0x213c450838b04fe 0x21146ea824110f6 0x18bc33e8475007e 0x1c943aa873d0aca)) (q (w 0x17fc0b58a490042 0x245224011800a 0x28c4aa89730022 0x44ed89f1008e) (w 0x7403280070ec6 0xc005800f087e 0xd000a 0x0))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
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
  intro h36 h44 h63 h64 h80 h81 h92 h94 h120 h122 h124
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u30 := (R u94 Z1500 94)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2677490 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3506,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z747,Z4087,Z747,Z747⟩,(R u94 Z1545 94),Z2409⟩,⟨⟨(R u36 Z161 36),Z3722,(R u36 Z161 36),(R u36 Z161 36)⟩,Z957,Z1808,(R u36 Z2655 36)⟩,⟨⟨(R u1 Z420 1),Z3903,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u94 (R u85 Z1111 85) 94),(R u101 Z1988 101),(R u57 Z2927 57)⟩,⟨⟨Z541,Z3995,Z541,Z541⟩,(R Z1313 u30 30),Z2220,(R u64 (R u63 Z3265 63) 64)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3568,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z781,Z4124,Z781,Z781⟩,Z1574,(R Z2482 u128 128)⟩,⟨⟨(R Z270 u5 5),Z3775,(R Z270 u5 5),(R Z270 u5 5)⟩,Z989,(R (R u36 Z1843 36) u44 44),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z472,Z3926,Z472,Z472⟩,(R u85 Z1168 85),(R u120 Z2045 120),(R u57 Z2949 57)⟩,⟨⟨Z564,Z4026,Z564,Z564⟩,Z1386,Z2299,Z3327⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3618,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4148,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u37 (R u1 Z1666 1) 37),Z2563⟩,⟨⟨Z318,Z3821,Z318,Z318⟩,Z1031,Z1905,Z2804⟩,⟨⟨Z497,Z3946,Z497,Z497⟩,(R u120 Z1218 120),(R u121 Z2100 121),(R u57 Z3013 57)⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4045,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,Z1404,Z2347,Z3399⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3666,(R u65 Z129 65),(R u65 Z129 65)⟩,Z923,Z1737,Z2618⟩,⟨⟨Z371,Z3873,Z371,Z371⟩,(R u85 Z1064 85),(R u101 Z1938 101),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z517,Z3966,Z517,Z517⟩,(R u57 Z1251 57),(R Z2168 u122 122),(R u121 Z3150 121)⟩,⟨⟨(R Z670 u69 69),Z4066,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u85 Z1487 85),Z2374,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3512,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z763,Z4094,Z763,Z763⟩,(R u94 Z1551 94),Z2417⟩,⟨⟨Z178,Z3742,Z178,Z178⟩,Z968,(R Z1813 u100 100),Z2662⟩,⟨⟨(R u65 Z441 65),Z3908,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u21 Z1131 21),(R u101 Z1998 101),(R u121 Z2936 121)⟩,⟨⟨Z545,Z4003,Z545,Z545⟩,Z1341,Z2253,(R u64 (R u63 Z3271 63) 64)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3574,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z785,Z4131,Z785,Z785⟩,Z1585,(R (R Z2486 u80 80) u128 128)⟩,⟨⟨Z286,Z3782,Z286,Z286⟩,Z994,(R u37 Z1885 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z476,Z3931,Z476,Z476⟩,Z1180,Z2052,(R u57 Z2953 57)⟩,⟨⟨(R Z589 u44 44),(R Z4031 u124 124),(R Z589 u44 44),(R Z589 u44 44)⟩,(R Z1391 u92 92),(R u101 Z2317 101),Z3335⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3644,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z894,(R Z4156 u124 124),Z894,Z894⟩,(R u101 (R u65 Z1692 65) 101),(R Z2588 u122 122)⟩,⟨⟨Z335,Z3833,Z335,Z335⟩,Z1038,(R u37 Z1910 37),(R u63 Z2826 63)⟩,⟨⟨Z501,Z3951,Z501,Z501⟩,Z1222,Z2117,(R u121 Z3040 121)⟩,⟨⟨Z622,Z4051,Z622,Z622⟩,Z1408,Z2358,Z3424⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3694,(R u36 Z148 36),(R u36 Z148 36)⟩,Z927,Z1758,Z2630⟩,⟨⟨Z378,Z3878,Z378,Z378⟩,Z1076,Z1957,(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z521,Z3972,Z521,Z521⟩,(R u121 Z1271 121),(R Z2191 u44 44),(R u94 Z3194 94)⟩,⟨⟨Z684,Z4071,Z684,Z684⟩,(R u94 Z1530 94),Z2383,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3524,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z772 u80 80),Z4100,(R Z772 u80 80),(R Z772 u80 80)⟩,(R u63 Z1560 63),(R Z2434 u127 127)⟩,⟨⟨(R Z189 u100 100),Z3758,(R Z189 u100 100),(R Z189 u100 100)⟩,Z972,(R u36 Z1822 36),Z2677⟩,⟨⟨Z459,Z3916,Z459,Z459⟩,(R u21 Z1142 21),Z2011,(R u121 Z2940 121)⟩,⟨⟨Z550,Z4017,Z550,Z550⟩,Z1358,(R (R Z2273 u100 100) u124 124),(R u64 Z3283 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3589,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z790,Z4136,Z790,Z790⟩,(R Z1603 u127 127),Z2511⟩,⟨⟨Z291,Z3789,Z291,Z291⟩,Z1007,(R u101 Z1891 101),(R Z2777 u56 56)⟩,⟨⟨Z480,Z3935,Z480,Z480⟩,Z1190,Z2064,Z2999⟩,⟨⟨Z595,Z4036,Z595,Z595⟩,Z1396,Z2330,Z3340⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3653,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z898,(R Z4165 u124 124),Z898,Z898⟩,Z1712,(R Z2593 u122 122)⟩,⟨⟨Z346,Z3858,Z346,Z346⟩,(R u21 Z1044 21),(R u37 Z1914 37),(R u120 Z2842 120)⟩,⟨⟨Z505,Z3955,Z505,Z505⟩,(R u120 Z1226 120),(R Z2140 u44 44),(R Z3076 u44 44)⟩,⟨⟨Z647,Z4056,Z647,Z647⟩,Z1412,Z2365,Z3436⟩⟩,⟨⟨⟨Z152,Z3710,Z152,Z152⟩,(R Z934 u81 81),(R u36 Z1770 36),Z2643⟩,⟨⟨(R Z401 u80 80),Z3882,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u21 Z1086 21),(R u37 Z1961 37),(R u57 Z2917 57)⟩,⟨⟨Z528,Z3976,Z528,Z528⟩,Z1288,(R Z2195 u44 44),(R u64 (R u63 Z3214 63) 64)⟩,⟨⟨(R u94 Z714 94),(R Z4076 u124 124),(R u94 Z714 94),(R u94 Z714 94)⟩,(R u94 Z1537 94),Z2389,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3560,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z776,Z4117,Z776,Z776⟩,(R u63 Z1569 63),Z2462⟩,⟨⟨Z258,Z3765,Z258,Z258⟩,Z982,(R (R u36 Z1839 36) u44 44),Z2700⟩,⟨⟨Z466,Z3922,Z466,Z466⟩,(R u85 Z1158 85),(R u36 Z2022 36),(R u121 Z2944 121)⟩,⟨⟨Z556,Z4021,Z556,Z556⟩,Z1365,(R u37 Z2284 37),Z3321⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3613,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z796,Z4142,Z796,Z796⟩,(R Z1627 u30 30),Z2548⟩,⟨⟨Z300,Z3811,Z300,Z300⟩,Z1014,(R u101 Z1896 101),(R u120 Z2793 120)⟩,⟨⟨Z489,Z3941,Z489,Z489⟩,Z1213,(R u57 Z2076 57),(R u57 Z3003 57)⟩,⟨⟨(R Z613 u80 80),Z4041,(R Z613 u80 80),(R Z613 u80 80)⟩,Z1400,Z2340,Z3372⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3660,(R u65 Z125 65),(R u65 Z125 65)⟩,Z906,(R u36 Z1727 36),Z2607⟩,⟨⟨(R Z352 u69 69),Z3863,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1057 21),(R u101 Z1934 101),(R u120 Z2888 120)⟩,⟨⟨Z512,Z3961,Z512,Z512⟩,(R u57 Z1239 57),Z2158,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z660,Z4060,Z660,Z660⟩,(R Z1470 u30 30),Z2369,Z3445⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3716,(R u36 Z157 36),(R u36 Z157 36)⟩,Z944,(R u36 Z1775 36),Z2647⟩,⟨⟨Z406,Z3895,Z406,Z406⟩,(R u85 Z1106 85),(R u37 Z1972 37),(R u57 Z2923 57)⟩,⟨⟨Z532,Z3983,Z532,Z532⟩,(R Z1309 u30 30),Z2214,(R u64 (R u63 Z3221 63) 64)⟩,⟨⟨Z735,Z4083,Z735,Z735⟩,(R u94 Z1541 94),Z2395,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3508,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z748,Z4088,Z748,Z748⟩,(R u94 Z1546 94),Z2412⟩,⟨⟨Z162,Z3724,Z162,Z162⟩,Z959,Z1809,Z2656⟩,⟨⟨Z429,Z3904,Z429,Z429⟩,(R u85 Z1112 85),(R u101 Z1995 101),(R u57 Z2928 57)⟩,⟨⟨Z542,Z3997,Z542,Z542⟩,(R Z1314 u30 30),Z2221,(R u64 (R u63 Z3267 63) 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3569,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z782,Z4125,Z782,Z782⟩,Z1580,(R Z2483 u80 80)⟩,⟨⟨(R Z272 u5 5),Z3776,(R Z272 u5 5),(R Z272 u5 5)⟩,Z990,(R (R u36 Z1844 36) u44 44),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z473,Z3927,Z473,Z473⟩,(R u85 Z1169 85),Z2046,(R u57 Z2950 57)⟩,⟨⟨Z565,Z4027,Z565,Z565⟩,(R Z1388 u92 92),(R u101 Z2304 101),Z3328⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3619,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u21 (R u1 Z847 1) 21),Z4149,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R u37 (R u1 Z1672 1) 37),Z2565⟩,⟨⟨(R Z323 u5 5),Z3823,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1034,(R u37 Z1906 37),Z2806⟩,⟨⟨Z498,Z3947,Z498,Z498⟩,Z1219,(R u121 Z2102 121),(R u57 Z3014 57)⟩,⟨⟨Z618,(R Z4047 u124 124),Z618,Z618⟩,Z1405,Z2348,Z3410⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3668,(R u65 Z130 65),(R u65 Z130 65)⟩,Z924,Z1755,Z2619⟩,⟨⟨Z373,Z3874,Z373,Z373⟩,(R u85 Z1066 85),(R u101 Z1939 101),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z518,Z3968,Z518,Z518⟩,Z1256,(R Z2169 u122 122),Z3158⟩,⟨⟨Z671,Z4068,Z671,Z671⟩,(R u85 Z1488 85),Z2375,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3515,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z765,(R Z4097 u124 124),Z765,Z765⟩,Z1553,Z2421⟩,⟨⟨Z179,Z3746,Z179,Z179⟩,Z969,(R Z1814 u100 100),(R u36 Z2663 36)⟩,⟨⟨(R u65 Z447 65),Z3909,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u21 Z1133 21),(R u101 Z1999 101),(R u121 Z2937 121)⟩,⟨⟨Z546,Z4006,Z546,Z546⟩,Z1343,Z2256,(R u64 (R u63 Z3274 63) 64)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3577,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z786,Z4133,Z786,Z786⟩,Z1587,(R (R Z2487 u80 80) u128 128)⟩,⟨⟨Z287,Z3783,Z287,Z287⟩,Z995,(R u37 (R Z1888 u5 5) 37),Z2753⟩,⟨⟨Z477,Z3932,Z477,Z477⟩,Z1182,(R u120 Z2053 120),(R u57 Z2954 57)⟩,⟨⟨(R Z590 u44 44),Z4032,(R Z590 u44 44),(R Z590 u44 44)⟩,(R Z1392 u92 92),(R u101 Z2320 101),Z3337⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3645,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z895,(R Z4157 u124 124),Z895,Z895⟩,(R u101 (R u65 Z1698 65) 101),(R Z2589 u122 122)⟩,⟨⟨Z336,Z3835,Z336,Z336⟩,(R Z1039 u92 92),(R u37 Z1911 37),(R Z2829 u56 56)⟩,⟨⟨Z502,Z3952,Z502,Z502⟩,(R u120 Z1223 120),Z2135,(R u121 Z3041 121)⟩,⟨⟨(R Z643 u5 5),Z4052,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1409,Z2359,Z3427⟩⟩,⟨⟨⟨Z149,Z3696,Z149,Z149⟩,Z929,(R Z1760 u100 100),Z2639⟩,⟨⟨Z379,Z3879,Z379,Z379⟩,(R u21 Z1077 21),Z1958,(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z522,Z3973,Z522,Z522⟩,(R u121 Z1274 121),(R Z2192 u44 44),(R u94 Z3204 94)⟩,⟨⟨(R Z694 u30 30),Z4072,(R Z694 u30 30),(R Z694 u30 30)⟩,(R u94 Z1532 94),(R u63 Z2385 63),Z3465⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3525,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R Z773 u80 80),Z4114,(R Z773 u80 80),(R Z773 u80 80)⟩,(R u63 Z1562 63),Z2435⟩,⟨⟨(R Z190 u100 100),Z3759,(R Z190 u100 100),(R Z190 u100 100)⟩,Z979,(R u36 Z1828 36),(R u120 Z2680 120)⟩,⟨⟨Z460,Z3918,Z460,Z460⟩,(R u21 Z1145 21),(R u36 Z2016 36),(R u121 Z2941 121)⟩,⟨⟨Z551,Z4018,Z551,Z551⟩,Z1362,(R (R Z2274 u100 100) u124 124),Z3317⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3591,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z791,(R Z4138 u124 124),Z791,Z791⟩,(R Z1605 u127 127),(R u121 Z2516 121)⟩,⟨⟨(R Z294 u69 69),Z3791,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1011,(R u101 Z1892 101),(R u120 Z2790 120)⟩,⟨⟨Z484,(R Z3937 u124 124),Z484,Z484⟩,Z1193,(R u57 Z2067 57),(R u63 (R u57 Z3000 57) 63)⟩,⟨⟨Z600,Z4037,Z600,Z600⟩,Z1397,Z2335,Z3341⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3654,(R u65 Z116 65),(R u65 Z116 65)⟩,Z899,(R u36 Z1723 36),Z2594⟩,⟨⟨(R Z347 u69 69),Z3859,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u21 Z1046 21),(R u37 Z1915 37),Z2851⟩,⟨⟨Z506,Z3956,Z506,Z506⟩,(R u120 Z1227 120),(R Z2141 u44 44),Z3105⟩,⟨⟨Z648,Z4057,Z648,Z648⟩,Z1413,Z2366,Z3437⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3712,(R u36 Z154 36),(R u36 Z154 36)⟩,Z936,(R u36 Z1771 36),Z2644⟩,⟨⟨(R Z403 u80 80),Z3883,(R Z403 u80 80),(R Z403 u80 80)⟩,(R Z1102 u30 30),(R u37 Z1969 37),(R u57 Z2918 57)⟩,⟨⟨Z529,(R Z3978 u124 124),Z529,Z529⟩,Z1291,Z2202,(R u64 (R u63 Z3215 63) 64)⟩,⟨⟨(R Z719 u80 80),Z4077,(R Z719 u80 80),(R Z719 u80 80)⟩,(R u94 Z1538 94),(R u63 Z2390 63),Z3488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3563,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z778,Z4119,Z778,Z778⟩,(R u63 Z1571 63),Z2463⟩,⟨⟨Z261,Z3769,Z261,Z261⟩,(R Z983 u81 81),(R (R u36 Z1840 36) u44 44),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z469,Z3923,Z469,Z469⟩,(R u85 Z1159 85),(R u36 Z2024 36),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z557,Z4023,Z557,Z557⟩,Z1366,(R u37 Z2285 37),Z3322⟩⟩,⟨⟨⟨Z88,Z3614,Z88,Z88⟩,⟨Z801,Z4143,Z801,Z801⟩,(R u94 Z1634 94),Z2554⟩,⟨⟨Z305,Z3813,Z305,Z305⟩,Z1015,(R u101 Z1898 101),(R u120 Z2794 120)⟩,⟨⟨Z492,Z3943,Z492,Z492⟩,(R u120 Z1215 120),(R u57 Z2080 57),(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z4042,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,Z1401,Z2341,Z3375⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3661,(R u65 Z126 65),(R u65 Z126 65)⟩,Z908,(R u36 Z1728 36),Z2613⟩,⟨⟨Z353,Z3864,Z353,Z353⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1935 101),(R u120 Z2889 120)⟩,⟨⟨Z513,Z3963,Z513,Z513⟩,(R u57 Z1242 57),(R Z2164 u122 122),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R Z665 u69 69),(R Z4062 u124 124),(R Z665 u69 69),(R Z665 u69 69)⟩,(R u94 (R u85 Z1475 85) 94),Z2370,Z3446⟩⟩,⟨⟨⟨Z158,Z3718,Z158,Z158⟩,Z945,Z1782,Z2649⟩,⟨⟨(R u1 Z408 1),Z3896,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u94 (R u85 Z1107 85) 94),(R u101 Z1985 101),(R u57 Z2924 57)⟩,⟨⟨Z533,Z3985,Z533,Z533⟩,(R Z1310 u30 30),Z2217,(R u63 Z3227 63)⟩,⟨⟨Z736,Z4084,Z736,Z736⟩,(R u94 Z1542 94),(R u63 Z2399 63),Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3509,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z749,Z4090,Z749,Z749⟩,(R u94 Z1547 94),Z2413⟩,⟨⟨Z172,Z3733,Z172,Z172⟩,Z962,Z1811,(R u36 Z2657 36)⟩,⟨⟨(R u65 Z434 65),Z3905,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1129,(R u101 Z1996 101),(R u57 Z2929 57)⟩,⟨⟨Z543,Z3999,Z543,Z543⟩,(R u94 Z1331 94),Z2222,(R u64 (R u63 Z3268 63) 64)⟩⟩,⟨⟨⟨Z61,Z3570,Z61,Z61⟩,⟨Z783,Z4128,Z783,Z783⟩,Z1582,(R (R Z2484 u80 80) u128 128)⟩,⟨⟨Z284,Z3778,Z284,Z284⟩,Z991,(R u37 Z1873 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z474,Z3929,Z474,Z474⟩,(R u85 Z1170 85),(R u120 Z2047 120),(R u57 Z2951 57)⟩,⟨⟨(R Z587 u44 44),Z4028,(R Z587 u44 44),(R Z587 u44 44)⟩,(R Z1389 u92 92),(R u101 Z2311 101),Z3329⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3620,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z4151 u124 124),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u37 (R u1 Z1677 1) 37),Z2567⟩,⟨⟨Z331,Z3825,Z331,Z331⟩,(R Z1036 u92 92),(R u37 Z1907 37),(R u63 Z2823 63)⟩,⟨⟨Z499,Z3948,Z499,Z499⟩,Z1220,(R u121 Z2106 121),(R u57 Z3015 57)⟩,⟨⟨Z619,Z4048,Z619,Z619⟩,Z1406,Z2353,Z3412⟩⟩,⟨⟨⟨Z139,Z3670,Z139,Z139⟩,Z925,Z1756,Z2626⟩,⟨⟨Z375,Z3875,Z375,Z375⟩,(R u85 Z1068 85),(R u101 Z1940 101),(R u120 Z2908 120)⟩,⟨⟨Z519,Z3970,Z519,Z519⟩,(R u121 Z1265 121),Z2170,(R u64 Z3172 64)⟩,⟨⟨Z678,Z4069,Z678,Z678⟩,(R u94 Z1527 94),Z2380,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3519,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z769,(R Z4098 u124 124),Z769,Z769⟩,(R u63 Z1557 63),Z2426⟩,⟨⟨Z181,Z3749,Z181,Z181⟩,Z970,(R Z1815 u100 100),(R u36 Z2667 36)⟩,⟨⟨(R u65 Z450 65),Z3913,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u21 Z1140 21),(R u101 Z2000 101),(R u121 Z2938 121)⟩,⟨⟨Z547,(R Z4011 u124 124),Z547,Z547⟩,Z1346,Z2262,(R u64 Z3276 64)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3578,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z788,Z4134,Z788,Z788⟩,Z1591,Z2488⟩,⟨⟨Z288,Z3784,Z288,Z288⟩,Z1000,(R u101 Z1889 101),Z2770⟩,⟨⟨Z478,Z3933,Z478,Z478⟩,Z1187,(R u120 Z2057 120),(R u57 Z2955 57)⟩,⟨⟨(R Z591 u44 44),Z4034,(R Z591 u44 44),(R Z591 u44 44)⟩,Z1393,Z2325,Z3338⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3651,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z896,Z4158,Z896,Z896⟩,(R u101 (R u65 Z1703 65) 101),(R Z2591 u122 122)⟩,⟨⟨Z343,Z3841,Z343,Z343⟩,(R Z1040 u92 92),(R u37 Z1912 37),(R u120 Z2838 120)⟩,⟨⟨Z503,Z3953,Z503,Z503⟩,(R u120 Z1224 120),(R Z2138 u44 44),(R (R Z3050 u124 124) u127 127)⟩,⟨⟨(R Z644 u5 5),Z4054,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1410,Z2361,Z3432⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3707,(R u36 Z150 36),(R u36 Z150 36)⟩,(R Z930 u81 81),(R Z1761 u100 100),Z2641⟩,⟨⟨Z398,Z3880,Z398,Z398⟩,(R u21 Z1080 21),(R u37 Z1959 37),(R u57 Z2914 57)⟩,⟨⟨Z524,Z3974,Z524,Z524⟩,(R u121 Z1277 121),(R Z2193 u44 44),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R Z695 u30 30),Z4073,(R Z695 u30 30),(R Z695 u30 30)⟩,(R u94 Z1533 94),Z2387,Z3467⟩⟩⟩,⟨⟨⟨⟨Z35,Z3531,Z35,Z35⟩,⟨(R Z774 u80 80),Z4115,(R Z774 u80 80),(R Z774 u80 80)⟩,(R u63 Z1563 63),(R u64 Z2455 64)⟩,⟨⟨(R Z191 u100 100),Z3763,(R Z191 u100 100),(R Z191 u100 100)⟩,Z980,(R u36 Z1831 36),(R u120 Z2686 120)⟩,⟨⟨Z462,Z3919,Z462,Z462⟩,(R u85 Z1156 85),(R u36 Z2018 36),(R u121 Z2942 121)⟩,⟨⟨Z554,Z4019,Z554,Z554⟩,Z1363,Z2276,Z3318⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3593,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z792,Z4139,Z792,Z792⟩,Z1606,(R Z2537 u81 81)⟩,⟨⟨(R Z296 u69 69),Z3792,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1012,(R u101 Z1894 101),(R u120 Z2791 120)⟩,⟨⟨Z486,Z3938,Z486,Z486⟩,Z1194,(R u57 Z2070 57),(R u57 Z3001 57)⟩,⟨⟨Z606,Z4039,Z606,Z606⟩,Z1398,Z2336,Z3351⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3656,(R u65 Z117 65),(R u65 Z117 65)⟩,Z901,(R u36 Z1724 36),Z2595⟩,⟨⟨(R Z348 u69 69),Z3861,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u21 Z1050 21),(R u101 Z1932 101),(R Z2858 u127 127)⟩,⟨⟨Z507,(R Z3958 u124 124),Z507,Z507⟩,(R u120 Z1228 120),Z2142,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z656,Z4058,Z656,Z656⟩,Z1414,Z2367,Z3439⟩⟩,⟨⟨⟨Z155,Z3713,Z155,Z155⟩,Z941,(R u36 Z1773 36),Z2645⟩,⟨⟨(R Z404 u80 80),Z3885,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u85 Z1103 85),(R u37 Z1970 37),(R u57 Z2921 57)⟩,⟨⟨Z530,Z3979,Z530,Z530⟩,Z1296,Z2203,(R u64 (R u63 Z3219 63) 64)⟩,⟨⟨Z724,Z4081,Z724,Z724⟩,(R u94 Z1539 94),(R u63 Z2392 63),Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3564,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z779,(R Z4121 u124 124),Z779,Z779⟩,(R u63 Z1572 63),Z2466⟩,⟨⟨Z262,Z3773,Z262,Z262⟩,(R Z985 u81 81),(R u36 Z1841 36),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z470,Z3924,Z470,Z470⟩,(R u85 Z1166 85),(R u36 Z2029 36),(R u57 Z2947 57)⟩,⟨⟨Z558,Z4024,Z558,Z558⟩,Z1367,(R u37 Z2287 37),Z3323⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3615,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z803,(R Z4145 u124 124),Z803,Z803⟩,(R (R (R Z1657 u80 80) u92 92) u128 128),Z2557⟩,⟨⟨Z308,Z3817,Z308,Z308⟩,Z1018,(R u101 Z1901 101),Z2796⟩,⟨⟨Z495,Z3944,Z495,Z495⟩,Z1216,(R u121 Z2093 121),(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨(R Z615 u92 92),Z4043,(R Z615 u92 92),(R Z615 u92 92)⟩,Z1402,Z2342,Z3390⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3663,(R u65 Z127 65),(R u65 Z127 65)⟩,Z920,Z1729,Z2615⟩,⟨⟨Z359,Z3866,Z359,Z359⟩,(R u85 Z1060 85),(R u101 Z1936 101),(R u120 Z2897 120)⟩,⟨⟨Z515,Z3964,Z515,Z515⟩,(R u57 Z1245 57),(R Z2166 u122 122),(R u121 Z3137 121)⟩,⟨⟨(R Z668 u69 69),Z4063,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u94 (R u85 Z1481 85) 94),Z2371,Z3451⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3719,(R u36 Z159 36),(R u36 Z159 36)⟩,Z946,Z1785,(R u36 Z2650 36)⟩,⟨⟨(R u1 Z414 1),Z3897,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u85 Z1109 85),(R u101 Z1986 101),(R u57 Z2925 57)⟩,⟨⟨Z538,Z3987,Z538,Z538⟩,(R Z1311 u30 30),Z2218,(R u63 Z3231 63)⟩,⟨⟨Z737,Z4085,Z737,Z737⟩,(R u94 Z1543 94),Z2400,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3510,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z750,Z4092,Z750,Z750⟩,(R u94 Z1550 94),Z2415⟩,⟨⟨Z175,Z3735,Z175,Z175⟩,Z967,(R Z1812 u100 100),(R u36 Z2661 36)⟩,⟨⟨(R u65 Z437 65),Z3907,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1130 21),(R u101 Z1997 101),(R u121 Z2935 121)⟩,⟨⟨Z544,Z4001,Z544,Z544⟩,(R (R Z1338 u92 92) u122 122),Z2250,(R u64 (R u63 Z3270 63) 64)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3572,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z784,(R Z4130 u124 124),Z784,Z784⟩,Z1584,(R (R Z2485 u80 80) u128 128)⟩,⟨⟨Z285,Z3780,Z285,Z285⟩,Z992,(R u37 Z1879 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z475,Z3930,Z475,Z475⟩,(R u85 Z1171 85),(R u120 Z2051 120),(R u57 Z2952 57)⟩,⟨⟨(R Z588 u44 44),Z4029,(R Z588 u44 44),(R Z588 u44 44)⟩,(R Z1390 u92 92),(R u101 Z2313 101),Z3331⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3635,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z883,Z4152,Z883,Z883⟩,(R u37 (R u1 Z1678 1) 37),Z2583⟩,⟨⟨Z334,Z3830,Z334,Z334⟩,(R Z1037 u92 92),(R u37 Z1908 37),(R u63 Z2824 63)⟩,⟨⟨Z500,Z3950,Z500,Z500⟩,(R u120 Z1221 120),Z2112,(R u121 Z3039 121)⟩,⟨⟨Z621,Z4050,Z621,Z621⟩,Z1407,Z2356,Z3417⟩⟩,⟨⟨⟨Z141,Z3689,Z141,Z141⟩,Z926,Z1757,Z2627⟩,⟨⟨Z376,Z3876,Z376,Z376⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1941 101),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z520,Z3971,Z520,Z520⟩,(R u121 Z1268 121),Z2188,(R Z3183 u30 30)⟩,⟨⟨Z680,Z4070,Z680,Z680⟩,(R u94 Z1529 94),Z2382,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3521,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z771 u80 80),Z4099,(R Z771 u80 80),(R Z771 u80 80)⟩,Z1559,(R Z2432 u127 127)⟩,⟨⟨Z184,Z3756,Z184,Z184⟩,Z971,(R u36 Z1819 36),(R u120 Z2674 120)⟩,⟨⟨Z455,(R Z3915 u124 124),Z455,Z455⟩,(R u21 Z1141 21),Z2009,(R u121 Z2939 121)⟩,⟨⟨Z548,Z4013,Z548,Z548⟩,Z1355,(R (R Z2270 u100 100) u124 124),(R u64 Z3277 64)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3579,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z789,Z4135,Z789,Z789⟩,Z1596,(R u57 Z2490 57)⟩,⟨⟨Z289,Z3786,Z289,Z289⟩,Z1006,(R u101 Z1890 101),Z2771⟩,⟨⟨Z479,Z3934,Z479,Z479⟩,Z1188,(R Z2059 u100 100),(R u57 Z2956 57)⟩,⟨⟨Z593,Z4035,Z593,Z593⟩,Z1395,Z2329,Z3339⟩⟩,⟨⟨⟨Z113,Z3652,Z113,Z113⟩,⟨Z897,Z4159,Z897,Z897⟩,(R u101 (R u65 Z1704 65) 101),(R Z2592 u122 122)⟩,⟨⟨Z344,Z3854,Z344,Z344⟩,(R Z1041 u92 92),(R u37 Z1913 37),(R u120 Z2839 120)⟩,⟨⟨Z504,Z3954,Z504,Z504⟩,Z1225,(R Z2139 u44 44),(R u64 Z3070 64)⟩,⟨⟨Z645,Z4055,Z645,Z645⟩,Z1411,Z2362,Z3433⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3708,(R u36 Z151 36),(R u36 Z151 36)⟩,(R Z932 u81 81),Z1765,Z2642⟩,⟨⟨(R Z400 u80 80),Z3881,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u21 Z1083 21),(R u37 Z1960 37),(R u57 Z2916 57)⟩,⟨⟨Z525,Z3975,Z525,Z525⟩,(R Z1282 u81 81),(R Z2194 u44 44),(R u64 (R u63 Z3213 63) 64)⟩,⟨⟨(R Z697 u30 30),Z4074,(R Z697 u30 30),(R Z697 u30 30)⟩,(R u94 Z1536 94),(R u63 Z2388 63),Z3470⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3559,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z775 u80 80),Z4116,(R Z775 u80 80),(R Z775 u80 80)⟩,(R u63 Z1566 63),(R Z2457 u44 44)⟩,⟨⟨Z247,Z3764,Z247,Z247⟩,Z981,(R u36 Z1834 36),(R (R Z2697 u100 100) u124 124)⟩,⟨⟨Z463,Z3920,Z463,Z463⟩,(R u85 Z1157 85),Z2020,(R u121 Z2943 121)⟩,⟨⟨Z555,Z4020,Z555,Z555⟩,Z1364,(R u37 Z2278 37),Z3319⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3608,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z794,Z4141,Z794,Z794⟩,(R u64 Z1626 64),Z2541⟩,⟨⟨(R Z298 u69 69),Z3810,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1013,(R u101 Z1895 101),(R u120 Z2792 120)⟩,⟨⟨Z488,Z3940,Z488,Z488⟩,Z1199,(R u57 Z2074 57),(R u57 Z3002 57)⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4040,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,Z1399,Z2339,Z3352⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3658,(R u65 Z118 65),(R u65 Z118 65)⟩,Z903,(R u36 Z1726 36),Z2604⟩,⟨⟨(R Z349 u69 69),Z3862,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1052 21),(R u101 Z1933 101),(R u120 Z2886 120)⟩,⟨⟨Z510,Z3959,Z510,Z510⟩,Z1235,(R Z2143 u44 44),(R u57 Z3111 57)⟩,⟨⟨Z657,Z4059,Z657,Z657⟩,(R u21 Z1461 21),Z2368,Z3441⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3715,(R u36 Z156 36),(R u36 Z156 36)⟩,Z943,(R u36 Z1774 36),Z2646⟩,⟨⟨(R Z405 u80 80),Z3886,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u94 (R u85 Z1104 85) 94),(R u37 Z1971 37),(R u57 Z2922 57)⟩,⟨⟨Z531,Z3981,Z531,Z531⟩,Z1302,Z2205,(R u64 (R u63 Z3220 63) 64)⟩,⟨⟨Z730,Z4082,Z730,Z730⟩,(R u94 Z1540 94),(R u63 Z2394 63),Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3566,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z780,Z4122,Z780,Z780⟩,(R u63 Z1573 63),Z2472⟩,⟨⟨Z264,Z3774,Z264,Z264⟩,(R Z988 u81 81),(R (R u36 Z1842 36) u44 44),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z471,Z3925,Z471,Z471⟩,(R u85 Z1167 85),(R Z2035 u56 56),(R u57 Z2948 57)⟩,⟨⟨Z560,Z4025,Z560,Z560⟩,Z1384,(R u37 Z2291 37),Z3325⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3616,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4146,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1659,Z2562⟩,⟨⟨Z309,Z3820,Z309,Z309⟩,Z1027,(R u101 (R Z1904 u69 69) 101),Z2797⟩,⟨⟨Z496,Z3945,Z496,Z496⟩,(R u120 Z1217 120),(R u121 Z2096 121),(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z4044,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,Z1403,Z2346,Z3394⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3665,(R u65 Z128 65),(R u65 Z128 65)⟩,Z922,Z1732,Z2616⟩,⟨⟨Z360,Z3868,Z360,Z360⟩,(R u85 Z1062 85),(R u101 Z1937 101),(R u120 Z2901 120)⟩,⟨⟨Z516,Z3965,Z516,Z516⟩,(R u57 Z1248 57),(R Z2167 u122 122),(R u121 Z3138 121)⟩,⟨⟨(R Z669 u69 69),Z4065,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u94 (R u85 Z1482 85) 94),Z2372,Z3452⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3721,(R u36 Z160 36),(R u36 Z160 36)⟩,Z956,Z1791,Z2651⟩,⟨⟨(R u1 Z417 1),Z3901,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u94 (R u85 Z1110 85) 94),(R u101 Z1987 101),(R u57 Z2926 57)⟩,⟨⟨Z539,Z3990,Z539,Z539⟩,Z1312,Z2219,(R u63 Z3237 63)⟩,⟨⟨Z746,Z4086,Z746,Z746⟩,(R u94 Z1544 94),(R u63 Z2401 63),Z3505⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
