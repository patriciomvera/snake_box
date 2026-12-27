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
private def s2677568 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3342721) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 99517145063557) (lf 5436399625) (lf 1941739)) (node (node (lf 86321394720901) (lf 11274616867) (lf 86321394720901) (lf 86321394720901)) (lf 11879686309) (lf 123709085573265) (lf 974935)) (node (node (lf 30238247673875) (lf 15301640259) (lf 30238247673875) (lf 30238247673875)) (lf 11363716797751741530132) (lf 6376104027) (lf 3211543)) (node (lf 120409073885339) (lf 35738356211743) (lf 53332690051153) (lf 3342673))) (node (node (node (lf 11074084997) (lf 138548129792016) (lf 11074084997) (lf 11074084997)) (lf 88859811084653856798556166) (lf 1679555) (lf 7449927759)) (node (node (lf 936845489248256136) (lf 13087604776) (lf 936845489248256136) (lf 936845489248256136)) (lf 12819243183) (lf 14698602707) (lf 1900760)) (node (node (lf 100615582834835) (lf 123159664394326) (lf 100615582834835) (lf 100615582834835)) (lf 93696104730989123407757334) (lf 53332555767837) (lf 3178789)) (node (lf 14832345237) (lf 864796144299327662) (lf 1053968771944571074) (lf 3277149))) (node (node (node (lf 13355786375) (lf 15771828248) (lf 13355786375) (lf 13355786375)) (lf 31339370061863) (lf 14832771277) (lf 958563)) (node (node (lf 46731190509587) (lf 125356405981236) (lf 46731190509587) (lf 46731190509587)) (lf 97318524493969) (lf 990910679573217476) (lf 909375)) (node (node (lf 7896026205551422750854) (lf 15772467302) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 35737953542169) (lf 123709890863261) (lf 3391797)) (node (lf 35736342749209) (lf 1728707) (lf 61029942616103) (lf 3424615))) (node (node (node (lf 2751602697) (lf 15771861020) (lf 2751602697) (lf 2751602697)) (lf 1044928033423917192) (lf 14966989007) (lf 2023603)) (node (node (lf 117108257235091) (lf 12885450816) (lf 117108257235091) (lf 117108257235091)) (lf 3959857203) (lf 9076798002144061571222) (lf 3326211)) (node (lf 972861642219094152) (lf 12953493661) (lf 6376087639) (lf 3547567)) (node (lf 417827) (lf 6912860231) (lf 57731273498665) (lf 3539315)))) (node (node (node (node (lf 1204359) (lf 92368640737296) (lf 1204359) (lf 1204359)) (lf 810742502202318980) (lf 7047094281) (lf 1941613)) (node (node (lf 1171471) (lf 1597475) (lf 1171471) (lf 1171471)) (lf 15906218149) (lf 14027432081) (lf 7986667575)) (node (node (lf 47830836387863) (lf 1925187) (lf 47830836387863) (lf 47830836387863)) (lf 12148170901) (lf 14967070875) (lf 3490073)) (node (lf 981886983818403986) (lf 4228341815) (lf 123710025212121) (lf 3473749))) (node (node (node (lf 13221798021) (lf 92369177608216) (lf 13221798021) (lf 13221798021)) (lf 127005338443943) (lf 1794255) (lf 16040911023)) (node (node (lf 1812111379) (lf 125355600674856) (lf 1812111379) (lf 1812111379)) (lf 16040452263) (lf 1744981) (lf 1007675)) (node (node (lf 118208171548823) (lf 15772336214) (lf 118208171548823) (lf 118208171548823)) (lf 1107989974220161190) (lf 51132995575837) (lf 3375401)) (node (lf 86441664369572614550765582) (lf 4362592305) (lf 107598678076773038304280612) (lf 3408225))) (node (node (node (lf 13355901063) (lf 92369446043676) (lf 13355901063) (lf 13355901063)) (lf 31339370061833) (lf 15906480325) (lf 974931)) (node (node (lf 46731190542357) (lf 138550545711156) (lf 46731190542357) (lf 46731190542357)) (lf 11879702673) (lf 990910679573102740) (lf 1024097)) (node (lf 31337759301641) (lf 11585104751532957909018) (lf 139103053652125) (lf 3522869)) (node (lf 18143888220177) (lf 6778626117) (lf 108203214755541699262988326) (lf 3178861))) (node (node (node (lf 92919001325703) (lf 98966650126366) (lf 92919001325703) (lf 92919001325703)) (lf 10994736881380318609442) (lf 16040845519) (lf 1859795)) (node (node (lf 117108525703317) (lf 123158187999296) (lf 117108525703317) (lf 117108525703317)) (lf 3959840787) (lf 123709622509781) (lf 3449251)) (node (lf 118757524668552) (lf 16980123805) (lf 6376054815) (lf 3457353)) (node (lf 55528357437477) (lf 56630687948871) (lf 15638257893) (lf 3219847)))) (node (node (node (node (lf 1409359877) (lf 9664225296) (lf 1409359877) (lf 1409359877)) (lf 30239724216359) (lf 1477237857751449608) (lf 16980484325)) (node (node (lf 87420906365063) (lf 15301640227) (lf 87420906365063) (lf 87420906365063)) (lf 3288719399) (lf 5839167571) (lf 16577781975)) (node (node (lf 30238650327059) (lf 16913031292) (lf 30238650327059) (lf 30238650327059)) (lf 34638441930803) (lf 1810525) (lf 3375389)) (node (lf 85837127537679366701088780) (lf 4228243487) (lf 123709958095064) (lf 3408215))) (node (node (node (lf 4764852231) (lf 10201096216) (lf 4764852231) (lf 4764852231)) (lf 127005875298439) (lf 1053962173398220994) (lf 15638077617)) (node (node (lf 14161191059) (lf 138549740404776) (lf 14161191059) (lf 14161191059)) (lf 8781505959783715618958) (lf 12544308438262509879316) (lf 68727732019293)) (node (node (lf 100615985488019) (lf 15033262176) (lf 100615985488019) (lf 100615985488019)) (lf 9076653868811560468630) (lf 139103322218715) (lf 3522857)) (node (lf 999886538786652302) (lf 12953567408) (lf 128108474179749) (lf 3375461))) (node (node (node (lf 1677795335) (lf 10469531676) (lf 1677795335) (lf 1677795335)) (lf 89464347826474012186542088) (lf 1695823) (lf 1007667)) (node (node (lf 29139004465157) (lf 116560447045686) (lf 29139004465157) (lf 29139004465157)) (lf 12953460909) (lf 12618104422856248672326) (lf 211114554818624)) (node (lf 84626873552489231146975240) (lf 12550824091) (lf 1826911) (lf 3506487)) (node (lf 53328528777233) (lf 55531042086981) (lf 128108608413863) (lf 3211631))) (node (node (node (lf 92919001391241) (lf 116558836432926) (lf 92919001391241) (lf 92919001391241)) (lf 1532079) (lf 1712209) (lf 8389566565)) (node (node (lf 117108525670533) (lf 15772155968) (lf 117108525670533) (lf 117108525670533)) (lf 12550856883) (lf 123709622509721) (lf 3383707)) (node (lf 50029859676187) (lf 16979959965) (lf 123710025162959) (lf 3195211)) (node (lf 29140078338053) (lf 1035945575865442498) (lf 1908965) (lf 3506557)))) (node (node (node (node (lf 4630618117) (lf 123154966773776) (lf 4630618117) (lf 4630618117)) (lf 56627600613383) (lf 745551) (lf 16980484269)) (node (node (lf 927837190414786694) (lf 98967321215016) (lf 927837190414786694) (lf 927837190414786694)) (lf 7449468967) (lf 5839151123) (lf 16510681304)) (node (node (lf 47832447049751) (lf 126458065109076) (lf 47832447049751) (lf 47832447049751)) (lf 93694038668630720082395158) (lf 51133398294557) (lf 3440927)) (node (lf 10537361557) (lf 106115691372703) (lf 1859683) (lf 3539287))) (node (node (node (lf 79187223900077411688054791) (lf 123155503644696) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 1035927981531652230) (lf 6241755205) (lf 130857723101360)) (node (node (lf 14161240211) (lf 13087703092) (lf 14161240211) (lf 14161240211)) (lf 26941055115281) (lf 121510599237843) (lf 16980599005)) (node (node (lf 118209782145159) (lf 15301697636) (lf 118209782145159) (lf 118209782145159)) (lf 35737953558569) (lf 123709890928845) (lf 3309867)) (node (lf 18144022470673) (lf 680003) (lf 1062975421309026468) (lf 3506533))) (node (node (node (lf 1677795333) (lf 123155772080156) (lf 1677795333) (lf 1677795333)) (lf 128104447385737) (lf 6375989319) (lf 111830139851395718072385586)) (node (node (lf 83417800140907063963435012) (lf 126456051843126) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12953460881) (lf 12618104422856248573974) (lf 3227907)) (node (lf 10330428900450345598984) (lf 12550840477) (lf 6510338135) (lf 3350935)) (node (lf 53330676293657) (lf 954875284410613892) (lf 9076843046387410583718) (lf 3359091))) (node (node (node (lf 24740957921293) (lf 126454441230366) (lf 24740957921293) (lf 24740957921293)) (lf 7315267629) (lf 5436448785) (lf 7852564533)) (node (node (lf 7822122132367603810436) (lf 14362001475) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 29140480991253) (lf 14564368537) (lf 3211535)) (node (lf 87421711769747) (lf 1564735) (lf 122609976598687) (lf 3342667)) (node (lf 88253503491431971867082756) (lf 5436399685) (lf 893035) (lf 3441023))))) (node (node (node (node (node (lf 1106053) (lf 83572547584016) (lf 1106053) (lf 1106053)) (lf 125906229469349) (lf 7047012361) (lf 1958123)) (node (node (lf 112710479126669) (lf 12080021539) (lf 112710479126669) (lf 112710479126669)) (lf 1450157) (lf 14027448465) (lf 974903)) (node (node (lf 47830433718291) (lf 15302418532) (lf 47830433718291) (lf 47830433718291)) (lf 93091568007182266614972436) (lf 104576584825608357357961242) (lf 3375385)) (node (lf 120407194820755) (lf 4362592311) (lf 6510321697) (lf 3375445))) (node (node (node (lf 13221568645) (lf 85772107743256) (lf 13221568645) (lf 13221568645)) (lf 88859811120685952352403462) (lf 1794253) (lf 7449927727)) (node (node (lf 936845489248239752) (lf 116559507521576) (lf 936845489248239752) (lf 936845489248239752)) (lf 11879702671) (lf 14430134419) (lf 2056315)) (node (node (lf 118207768879251) (lf 125358687682646) (lf 118207768879251) (lf 118207768879251)) (lf 93696104730988573316399126) (lf 53332555702301) (lf 3309861)) (node (lf 990878240020267148) (lf 864796144299262110) (lf 1876069) (lf 3342685))) (node (node (node (lf 10134610055) (lf 138548666662936) (lf 10134610055) (lf 10134610055)) (lf 31338833174537) (lf 15906513101) (lf 958547)) (node (node (lf 46732801122323) (lf 126455917625396) (lf 46732801122323) (lf 46732801122323)) (lf 11879702697) (lf 990910679573217428) (lf 8255168575)) (node (node (lf 1253401) (lf 138553901154406) (lf 1253401) (lf 1253401)) (lf 31339638497305) (lf 139103322218653) (lf 3424565)) (node (lf 53328528793625) (lf 1859779) (lf 61029808365607) (lf 3457383))) (node (node (node (lf 2751668233) (lf 138548935098396) (lf 2751668233) (lf 2751668233)) (lf 1044931881915957384) (lf 16040730831) (lf 2056419)) (node (node (lf 117110136283283) (lf 13087801408) (lf 117110136283283) (lf 117110136283283)) (lf 3557187603) (lf 9076770979996205891734) (lf 3350935)) (node (lf 118757524684948) (lf 16980123829) (lf 52232909938719) (lf 3342663)) (node (lf 811043) (lf 6912925767) (lf 7047274537) (lf 3252619)))) (node (node (node (node (lf 1597575) (lf 98965710602256) (lf 1597575) (lf 1597575)) (lf 1026915284316102788) (lf 1477237857751449668) (lf 68726792429645)) (node (node (lf 25840603766799) (lf 14227767331) (lf 25840603766799) (lf 25840603766799)) (lf 1417357) (lf 15101206673) (lf 2023655)) (node (node (lf 30238247673863) (lf 1597547) (lf 30238247673863) (lf 30238247673863)) (lf 12148056213) (lf 14698569883) (lf 3522841)) (node (lf 981886983952621714) (lf 4228341791) (lf 123710025179345) (lf 3490133))) (node (node (node (lf 1105927) (lf 98966247473176) (lf 1105927) (lf 1105927)) (lf 100617059360903) (lf 1925327) (lf 16040714415)) (node (node (lf 82814444134824463330082835) (lf 126455112319016) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12819226767) (lf 51132995510293) (lf 16980599003)) (node (node (lf 100615582834823) (lf 138552827412566) (lf 100615582834823) (lf 100615582834823)) (lf 1107989974220161174) (lf 68725718556701) (lf 3408169)) (node (lf 86441664369572064459407374) (lf 4362477601) (lf 107598678058756990325784612) (lf 3514795))) (node (node (node (lf 13356032135) (lf 98966515908636) (lf 13356032135) (lf 13356032135)) (lf 57728186064937) (lf 15906611405) (lf 974899)) (node (node (lf 29138736029701) (lf 105565330604086) (lf 29138736029701) (lf 29138736029701)) (lf 106114751766697) (lf 1761367) (lf 1024065)) (node (lf 18143619751945) (lf 1564859) (lf 8265136760400524181660) (lf 3359031)) (node (lf 35736342732825) (lf 6778691653) (lf 108203214782563847118569510) (lf 3244397))) (node (node (node (lf 84122371432581) (lf 100066161770526) (lf 84122371432581) (lf 84122371432581)) (lf 1433773) (lf 14966972559) (lf 1859763)) (node (node (lf 99516071190661) (lf 125357211287616) (lf 99516071190661) (lf 99516071190661)) (lf 12282405043) (lf 14564384981) (lf 3482023)) (node (lf 1269787) (lf 12148121757) (lf 6375989279) (lf 3490121)) (node (lf 29139809902597) (lf 56630687883271) (lf 1908967) (lf 3375485)))) (node (node (node (node (lf 2483101701) (lf 13087408144) (lf 2483101701) (lf 2483101701)) (lf 56628003282983) (lf 1477237857751433224) (lf 15906676941)) (node (node (lf 96217938927759) (lf 15435874339) (lf 96217938927759) (lf 96217938927759)) (lf 4228259887) (lf 6107603027) (lf 16577781943)) (node (node (lf 47830836371475) (lf 117661971955796) (lf 47830836371475) (lf 47830836371475)) (lf 31339772796951) (lf 53332555817045) (lf 3440925)) (node (lf 10478164982626875818004) (lf 106115691405495) (lf 123709958095056) (lf 3424599))) (node (node (node (lf 2617434119) (lf 13087473688) (lf 2617434119) (lf 2617434119)) (lf 819750800968704134) (lf 1679437) (lf 130857723298000)) (node (node (lf 10403111059) (lf 100067638165556) (lf 10403111059) (lf 10403111059)) (lf 1450033) (lf 12544308434414017740820) (lf 8389501021)) (node (node (lf 118209782145171) (lf 15772418144) (lf 118209782145171) (lf 118209782145171)) (lf 35737953558581) (lf 123709890977949) (lf 3162411)) (node (lf 999903581552459926) (lf 1597507) (lf 1062977070778040516) (lf 3391845))) (node (node (node (lf 2751537159) (lf 13087506460) (lf 2751537159) (lf 2751537159)) (lf 89464347826477860678582280) (lf 5436465223) (lf 811091)) (node (node (lf 46731190509573) (lf 117659958689846) (lf 46731190509573) (lf 46731190509573)) (lf 106114751733905) (lf 12617996332616565440534) (lf 3162371)) (node (lf 10330320810210796666888) (lf 12953542837) (lf 53332690034775) (lf 3522871)) (node (lf 53330676293661) (lf 55531042021381) (lf 9076870068535266394310) (lf 3244399))) (node (node (node (lf 684626317392527492) (lf 117658348077086) (lf 684626317392527492) (lf 684626317392527492)) (lf 1925295) (lf 6510223439) (lf 8389566549)) (node (node (lf 117110136348821) (lf 138551351017536) (lf 117110136348821) (lf 117110136348821)) (lf 12282388627) (lf 14564384921) (lf 3457287)) (node (lf 50029725442067) (lf 864793395117523100) (lf 123710025162911) (lf 3244363)) (node (lf 55528894341157) (lf 963883583311200390) (lf 15638241449) (lf 3539325)))) (node (node (node (node (lf 4630814725) (lf 125353990062096) (lf 4630814725) (lf 4630814725)) (lf 56628540203047) (lf 876635) (lf 139104127590573)) (node (node (lf 927837191354310790) (lf 100066832859176) (lf 927837191354310790) (lf 927837191354310790)) (lf 7449600047) (lf 14430150867) (lf 2015464)) (node (node (lf 47832446984199) (lf 14227955796) (lf 47832446984199) (lf 47832446984199)) (lf 93696104730989123407855654) (lf 68725718605853) (lf 3490079)) (node (lf 10537361549) (lf 106115691307167) (lf 6913040483) (lf 3359067))) (node (node (node (lf 9597689991) (lf 125354526933016) (lf 9597689991) (lf 9597689991)) (lf 1384489) (lf 7315628109) (lf 130857454665904)) (node (node (lf 7748434236364146507923) (lf 116560312827956) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737416572945) (lf 121510599237829) (lf 16980484317)) (node (node (lf 6715326495144419672198) (lf 15772450916) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 35737953558553) (lf 139103322218709) (lf 3326251)) (node (lf 35736342749213) (lf 811075) (lf 1062977070777794724) (lf 3539301))) (node (node (node (lf 2751537157) (lf 125354795368476) (lf 2751537157) (lf 2751537157)) (lf 792726454291169416) (lf 5302181903) (lf 2056439)) (node (node (lf 83418980732527781374738436) (lf 12214689846) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 7084346957107568115856) (lf 103367511432038389123694614) (lf 3252619)) (node (lf 10330428900450345582600) (lf 16980074677) (lf 53332690001951) (lf 3375425)) (node (lf 87046201075363972919820304) (lf 1026932878448541828) (lf 9076870068535266164902) (lf 3391859))) (node (node (node (lf 42333143965709) (lf 10604077086) (lf 42333143965709) (lf 42333143965709)) (lf 3020201997) (lf 6510223377) (lf 7852433461)) (node (node (lf 7822230220957683957892) (lf 14362894422) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 31339638464533) (lf 15101272217) (lf 3522835)) (node (lf 102815008792731) (lf 35738356244535) (lf 1008928926708973774) (lf 3178833)) (node (lf 88255274378863047984037892) (lf 7047012421) (lf 909419) (lf 3506559))))) (node (node (node (node (node (lf 1204357) (lf 85771570872336) (lf 1204357) (lf 1204357)) (lf 125905424130181) (lf 7047094341) (lf 1925347)) (node (node (lf 918828891648401540) (lf 12214255651) (lf 918828891648401540) (lf 918828891648401540)) (lf 15906250925) (lf 15101206733) (lf 7986798679)) (node (node (lf 17044108140551) (lf 15435874371) (lf 17044108140551) (lf 17044108140551)) (lf 11363716796102272647188) (lf 14967087323) (lf 3408153)) (node (lf 981871590655615122) (lf 4362592303) (lf 6510223393) (lf 3391829))) (node (node (node (lf 11074183301) (lf 86871619387416) (lf 11074183301) (lf 11074183301)) (lf 100617059377319) (lf 1925325) (lf 13503516619794991923246)) (node (node (lf 1204243) (lf 117659019165736) (lf 1204243) (lf 1204243)) (lf 16040468655) (lf 14698569875) (lf 1024123)) (node (node (lf 87421443301511) (lf 126458199326806) (lf 87421443301511) (lf 87421443301511)) (lf 105015642742935) (lf 68725987057693) (lf 3227943)) (node (lf 1302559) (lf 860289795624386718) (lf 59930162520101) (lf 3318163))) (node (node (node (lf 13355835527) (lf 86871887822876) (lf 13355835527) (lf 13355835527)) (lf 31339370061861) (lf 14027432077) (lf 958515)) (node (node (lf 15944596496389) (lf 12080472116) (lf 15944596496389) (lf 15944596496389)) (lf 106114751783057) (lf 972894631594852500) (lf 7449862207)) (node (node (lf 18143619768341) (lf 16912449643) (lf 18143619768341) (lf 18143619768341)) (lf 35737953443865) (lf 139103053717709) (lf 3473717)) (node (lf 53328528793617) (lf 1613893) (lf 108203214782563847118798918) (lf 3506535))) (node (node (node (lf 84122371432583) (lf 10603487262) (lf 84122371432583) (lf 84122371432583)) (lf 1044931881915941000) (lf 14966972615) (lf 2056403)) (node (node (lf 86321931657349) (lf 116561118134336) (lf 86321931657349) (lf 86321931657349)) (lf 3959873587) (lf 9076798002144061472918) (lf 3391749)) (node (lf 972861642219094152) (lf 12953428125) (lf 6376087583) (lf 3375433)) (node (lf 1351717) (lf 5839052807) (lf 7047258153) (lf 3449251)))) (node (node (node (node (lf 1597587) (lf 100065222246416) (lf 1597587) (lf 1597587)) (lf 1026919682631049348) (lf 1477224662940811272) (lf 68726792429613)) (node (node (lf 43432789811215) (lf 14362001443) (lf 43432789811215) (lf 43432789811215)) (lf 1941677) (lf 1008921229322190992) (lf 2023639)) (node (node (lf 47830433718279) (lf 1925315) (lf 47830433718279) (lf 47830433718279)) (lf 99517749035156) (lf 16846119067) (lf 3244315)) (node (lf 1286173) (lf 4228309039) (lf 123709890961617) (lf 3539285))) (node (node (node (lf 1543577607) (lf 100065759117336) (lf 1543577607) (lf 1543577607)) (lf 127005875364007) (lf 1794243) (lf 1076488969238724782)) (node (node (lf 10134659219) (lf 11275165736) (lf 10134659219) (lf 10134659219)) (lf 16040583343) (lf 12544308438262509879364) (lf 16980598971)) (node (node (lf 118207768879239) (lf 125359358771296) (lf 118207768879239) (lf 118207768879239)) (lf 1107986125593821334) (lf 105181121531399715726917660) (lf 3424553)) (node (lf 122606218076311) (lf 11806208975238511067168) (lf 107598678076773038304034852) (lf 3539297))) (node (node (node (lf 1122313) (lf 100066027552796) (lf 1122313) (lf 1122313)) (lf 89464347826477860678582308) (lf 15906480269) (lf 1007715)) (node (node (lf 46730922074117) (lf 12214362166) (lf 46730922074117) (lf 46730922074117)) (lf 11879686313) (lf 65427317907527) (lf 794689)) (node (lf 31337759285257) (lf 1532059) (lf 9298167940976811278492) (lf 3408183)) (node (lf 53328528777241) (lf 5704818693) (lf 108203214782563297027211302) (lf 3309933))) (node (node (node (lf 92918464454789) (lf 105563719991326) (lf 92918464454789) (lf 92918464454789)) (lf 1532077) (lf 16040714383) (lf 1728691)) (node (node (lf 117108257235077) (lf 126456722931776) (lf 117108257235077) (lf 117108257235077)) (lf 12550840499) (lf 119311441764505) (lf 3514795)) (node (lf 17044376608787) (lf 16980025517) (lf 123710025195735) (lf 3539273)) (node (lf 55528894308389) (lf 98531217821735768159698950) (lf 15638257833) (lf 3416479)))) (node (node (node (node (lf 4630585349) (lf 116557896908816) (lf 4630585349) (lf 4630585349)) (lf 30239321546759) (lf 647245) (lf 15906676909)) (node (node (lf 113810124972175) (lf 1925155) (lf 113810124972175) (lf 113810124972175)) (lf 7449485359) (lf 5704933395) (lf 16577650871)) (node (node (lf 47832446984211) (lf 123159530176596) (lf 47832446984211) (lf 47832446984211)) (lf 31339772698647) (lf 53332555816989) (lf 3490077)) (node (lf 10478164980977407000588) (lf 106115691405471) (lf 123709958062288) (lf 3473751))) (node (node (node (lf 4764917767) (lf 116558433779736) (lf 4764917767) (lf 4764917767)) (lf 1035927981531660455) (lf 6241787981) (lf 130857723297968)) (node (node (lf 14161207443) (lf 105565196386356) (lf 14161207443) (lf 14161207443)) (lf 35737416622121) (lf 102762974726246480931749908) (lf 14020088513050675347548)) (node (node (lf 100615985488007) (lf 138553498501216) (lf 100615985488007) (lf 100615985488007)) (lf 31339772813353) (lf 139103053766869) (lf 3195179)) (node (lf 999903581552427150) (lf 565315) (lf 1062977070778040484) (lf 3424613))) (node (node (node (lf 22541129293829) (lf 116558702215196) (lf 22541129293829) (lf 22541129293829)) (lf 89464347826477860678565896) (lf 6376005711) (lf 811059)) (node (node (lf 46732801187861) (lf 123157516910646) (lf 46732801187861) (lf 46732801187861)) (lf 12953460905) (lf 12618104422856248672278) (lf 3187075)) (node (lf 10330428900450345598996) (lf 12953542813) (lf 6510338139) (lf 3359035)) (node (lf 35736342700049) (lf 125908377247941) (lf 9076870068535266394278) (lf 3285391))) (node (node (node (lf 756683911430455428) (lf 123155906297886) (lf 756683911430455428) (lf 756683911430455428)) (lf 1925307) (lf 5436465169) (lf 8389566517)) (node (node (lf 117110136283269) (lf 14227767363) (lf 117110136283269) (lf 117110136283269)) (lf 837769598330101906) (lf 15101272277) (lf 3178765)) (node (lf 10404369013426366930962) (lf 1135012671697289372) (lf 123710025097375) (lf 3260747)) (node (lf 55528357404677) (lf 1035941177349128326) (lf 15638241449) (lf 3359103)))) (node (node (node (node (lf 78582687194285503361908741) (lf 126453501706256) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 56628540137479) (lf 12175328519692063703106) (lf 9298226494919463764140)) (node (node (lf 792713258540826760) (lf 105564391079976) (lf 792713258540826760) (lf 792713258540826760)) (lf 7449468943) (lf 14698586323) (lf 2015448)) (node (node (lf 84022336846697872777953286) (lf 15772319828) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 93696104730989123407855638) (lf 53332555767885) (lf 3522847)) (node (lf 14832345243) (lf 105015911309471) (lf 106993846205060452603936802) (lf 3440987))) (node (node (node (lf 10134560903) (lf 126454038577176) (lf 10134560903) (lf 10134560903)) (lf 31338833174565) (lf 7315496973) (lf 129757943038128)) (node (node (lf 1220629) (lf 117659824472116) (lf 1220629) (lf 1220629)) (lf 11215908654132681342992) (lf 119311307415701) (lf 139105000063196)) (node (node (lf 7895918115861830975622) (lf 138553766936676) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 31339772715033) (lf 123709890928797) (lf 3178801)) (node (lf 53328528793629) (lf 1614019) (lf 1892455) (lf 3359079))) (node (node (node (lf 22541666230281) (lf 126454307012636) (lf 22541666230281) (lf 22541666230281)) (lf 1044931881915957412) (lf 7449731087) (lf 2023651)) (node (node (lf 83418980840616371454885892) (lf 15772074038) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1466419) (lf 9076798002144061571270) (lf 3260675)) (node (lf 119307280490633) (lf 16980074653) (lf 6510338127) (lf 3440961)) (node (lf 303139) (lf 1630279) (lf 1908841) (lf 3473779))) (node (node (node (lf 24740957888517) (lf 15771877406) (lf 24740957888517) (lf 24740957888517)) (lf 7315234853) (lf 12396644407632502292496) (lf 2023543)) (node (node (lf 1237015) (lf 15033172035) (lf 1237015) (lf 1237015)) (lf 11363446580124630417428) (lf 1008925627905638552) (lf 3178773)) (node (lf 120407194837147) (lf 4362592315) (lf 1004422578034032798) (lf 3211601)) (node (lf 99517413531813) (lf 4765294601) (lf 876643) (lf 3539327))))) (node (node (node (node (node (lf 1597573) (lf 86871082516496) (lf 1597573) (lf 1597573)) (lf 125906229436549) (lf 7046995977) (lf 2056427)) (node (node (lf 918828892453707908) (lf 12885426211) (lf 918828892453707908) (lf 918828892453707908)) (lf 1417381) (lf 123709085556881) (lf 7986798647)) (node (node (lf 30238650343447) (lf 15436636262) (lf 30238650343447) (lf 30238650343447)) (lf 11363716797751741415444) (lf 14832853147) (lf 3473689)) (node (lf 981886983952629915) (lf 4362592287) (lf 12986944728738600452128) (lf 3424597))) (node (node (node (lf 13221666949) (lf 10200834072) (lf 13221666949) (lf 13221666949)) (lf 96218610196615) (lf 1695939) (lf 16040911055)) (node (node (lf 1543675923) (lf 123156577386536) (lf 1543675923) (lf 1543675923)) (lf 12819226791) (lf 8043744303020015894674) (lf 1007707)) (node (node (lf 100615985504407) (lf 14362173526) (lf 100615985504407) (lf 100615985504407)) (lf 855784546461073558) (lf 68725718556749) (lf 3309863)) (node (lf 86441664369572614550798358) (lf 1581121) (lf 107598678076773038304280644) (lf 3375457))) (node (node (node (lf 11208417415) (lf 10469269532) (lf 11208417415) (lf 11208417415)) (lf 31338833158153) (lf 14832738501) (lf 974947)) (node (node (lf 29139004497941) (lf 15772057652) (lf 29139004497941) (lf 29139004497941)) (lf 12953460911) (lf 990909030104334484) (lf 14093861976347205419070)) (node (node (lf 31337759301653) (lf 16913358972) (lf 31337759301653) (lf 31337759301653)) (lf 1531963) (lf 139103053717661) (lf 3506485)) (node (lf 53330676293663) (lf 5704884293) (lf 108203214782563847118798886) (lf 3539303))) (node (node (node (lf 92918464454791) (lf 92369580261406) (lf 92918464454791) (lf 92918464454791)) (lf 483375) (lf 16040714439) (lf 2056371)) (node (node (lf 99516339658901) (lf 117660629778496) (lf 99516339658901) (lf 99516339658901)) (lf 3691405331) (lf 9076798001593970114710) (lf 3416479)) (node (lf 118757524684936) (lf 16980123821) (lf 6376054863) (lf 3408201)) (node (lf 29140078370853) (lf 6912794631) (lf 15638257893) (lf 3187075)))) (node (node (node (node (lf 106662426886276) (lf 105562780467216) (lf 106662426886276) (lf 106662426886276)) (lf 1368103) (lf 1477237857080344584) (lf 13429788191944845393964)) (node (node (lf 9961593105863934074886) (lf 15033172003) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1433647) (lf 1728595) (lf 2023607)) (node (node (lf 47832447000599) (lf 16912449603) (lf 47832447000599) (lf 47832447000599)) (lf 1499191) (lf 9224371956933029675162) (lf 3277083)) (node (lf 51129237069845) (lf 4228309023) (lf 1013431976714764496) (lf 3359063))) (node (node (node (lf 4764803079) (lf 105563317338136) (lf 4764803079) (lf 4764803079)) (lf 127005338427527) (lf 1925339) (lf 15906709713)) (node (node (lf 10403094675) (lf 15771959336) (lf 10403094675) (lf 10403094675)) (lf 16040452239) (lf 12544200348022960848916) (lf 2072701)) (node (node (lf 118209782161559) (lf 126458870415456) (lf 118209782161559) (lf 118209782161559)) (lf 1107989974220062870) (lf 123709890978005) (lf 3457321)) (node (lf 855771350710796430) (lf 12953575601) (lf 130307766132933) (lf 3342691))) (node (node (node (lf 22541666164743) (lf 105563585773596) (lf 22541666164743) (lf 22541666164743)) (lf 89464347790445215167578120) (lf 8707854109071898083468) (lf 1007699)) (node (node (lf 46732801155093) (lf 13087719478) (lf 46732801155093) (lf 46732801155093)) (lf 106114751766673) (lf 52232641372183) (lf 8389402689)) (node (lf 31338296188937) (lf 12819325083) (lf 9298154428528259072156) (lf 3473719)) (node (lf 35736342732817) (lf 6778560517) (lf 128108608643239) (lf 3342701))) (node (node (node (lf 92919001325701) (lf 10603749406) (lf 92919001325701) (lf 92919001325701)) (lf 1925293) (lf 8781650092566125265038) (lf 1126035161941164210)) (node (node (lf 117110136316053) (lf 12885778496) (lf 117110136316053) (lf 117110136316053)) (lf 12148170899) (lf 15101272279) (lf 3547567)) (node (lf 32437673631771) (lf 16980025501) (lf 123710025195679) (lf 3162443)) (node (lf 55528088969221) (lf 127008023044231) (lf 15638257833) (lf 3441021)))) (node (node (node (node (lf 2483134469) (lf 117657408552976) (lf 2483134469) (lf 2483134469)) (lf 56628540153895) (lf 876621) (lf 16980484301)) (node (node (lf 113810124955783) (lf 16912449571) (lf 113810124955783) (lf 113810124955783)) (lf 4228243495) (lf 6107619411) (lf 16577798361)) (node (node (lf 47830836371463) (lf 125358553464916) (lf 47830836371463) (lf 47830836371463)) (lf 34638307581975) (lf 68725718605909) (lf 3522845)) (node (lf 10478164982626875768844) (lf 106115691372719) (lf 123709823844560) (lf 3490135))) (node (node (node (lf 4765048839) (lf 117657945423896) (lf 4765048839) (lf 4765048839)) (lf 1035923583082487942) (lf 7315529805) (lf 1071986469257216176)) (node (node (lf 12013756563) (lf 12080144436) (lf 12013756563) (lf 12013756563)) (lf 35737416605737) (lf 12544308438262509764628) (lf 16980599021)) (node (node (lf 118209782210711) (lf 126459138850916) (lf 118209782210711) (lf 118209782210711)) (lf 31339772813337) (lf 139103053766813) (lf 3244331)) (node (lf 18144022470681) (lf 581699) (lf 1044961022799544484) (lf 3457381))) (node (node (node (lf 22541666164741) (lf 117658213859356) (lf 22541666164741) (lf 22541666164741)) (lf 128104984289447) (lf 7449747535) (lf 679987)) (node (node (lf 46732801122309) (lf 125356540198966) (lf 46732801122309) (lf 46732801122309)) (lf 11879653521) (lf 12618104419007622332438) (lf 3195139)) (node (lf 10330428896601853558792) (lf 16980123835) (lf 53332690001999) (lf 3506491)) (node (lf 53328528744465) (lf 125908377182341) (lf 8781695141208057757862) (lf 3482023))) (node (node (node (lf 1155085) (lf 125354929586206) (lf 1155085) (lf 1155085)) (lf 128655344124076) (lf 6510223437) (lf 7852564565)) (node (node (lf 6641530511650192507012) (lf 14228676692) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1482805) (lf 123709622493337) (lf 3326221)) (node (lf 10404369013426501148690) (lf 1135009372759752860) (lf 122610245099679) (lf 3293515)) (node (lf 55528894275589) (lf 1035945575395639430) (lf 1908905) (lf 3383707)))) (node (node (node (node (lf 10000343173) (lf 15771762704) (lf 10000343173) (lf 10000343173)) (lf 88858040197222780681601030) (lf 1695949) (lf 1957999)) (node (node (lf 936845489248256140) (lf 11274838056) (lf 936845489248256140) (lf 936845489248256140)) (lf 11879702695) (lf 14295916691) (lf 16510681304)) (node (node (lf 87421443301523) (lf 138552693194836) (lf 87421443301523) (lf 87421443301523)) (lf 93696104703966975552176150) (lf 68725987057749) (lf 3244321)) (node (lf 10537312397) (lf 105015642808479) (lf 15504023779) (lf 3178845))) (node (node (node (lf 11208302727) (lf 10201423896) (lf 11208302727) (lf 11208302727)) (lf 22542605918217) (lf 14027432133) (lf 974965)) (node (node (lf 46730922074131) (lf 123157382692916) (lf 46730922074131) (lf 46730922074131)) (lf 106114751783081) (lf 121510330671253) (lf 909407)) (node (node (lf 7896026205551489900690) (lf 15435915366) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 35737953542185) (lf 139103322218701) (lf 3375413)) (node (lf 18144022437905) (lf 1630403) (lf 57731273482279) (lf 3408231))) (node (node (node (lf 1677860873) (lf 10469859356) (lf 1677860873) (lf 1677860873)) (lf 8560081976655523119240) (lf 14027448519) (lf 2023635)) (node (node (lf 99516071190675) (lf 138550679928886) (lf 99516071190675) (lf 99516071190675)) (lf 3691421747) (lf 8191327264458147414166) (lf 3293443)) (node (lf 84122707067016) (lf 12953493677) (lf 6510338079) (lf 3522881)) (node (lf 319523) (lf 5839118407) (lf 7047274597) (lf 3506547))) (node (node (node (lf 9887797121270329483268) (lf 138549069316126) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7315234829) (lf 15101206735) (lf 974951)) (node (node (lf 17044108140563) (lf 15033983072) (lf 17044108140563) (lf 17044108140563)) (lf 11363716797751741530148) (lf 1794139) (lf 3277077)) (node (lf 120407060603027) (lf 35738356211759) (lf 1843297) (lf 3293521)) (node (lf 125905692598437) (lf 7047094343) (lf 1007723) (lf 3211649))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a4a4c3e309a1 0xcba4a5c06500d6 0xcaa193c3270cc2 0x124426a432f85d6) (w 0x253e3f687b2929b 0x134e26c864909a5 0x56438186f10f1e 0xc024a8c55b09b3)) (q (w 0x254e16f867b019e 0x1d944aac7f70f1d 0x178c20784d312af 0x195418f495987c6) (w 0x1bb43e187510b92 0x134c3ca87970dd6 0x1a241f185e3042e 0x256e3fb874a8dd7))) (q (q (w 0x55418e895d8e06 0x2586067895f85be 0x9a41c682110635 0x1b6c390873703f6) (w 0x436986d90daa 0x43c0aa41fb8d06 0x258e01383da8e43 0x1af426084c30c22)) (q (w 0x62a4b2c49d0d56 0x25543814967869a 0x17c0ac84d512d3 0x15d42b7843092d7) (w 0x192c32b84d492db 0x1af433284c292df 0x46416f831c92e3 0x25d624884b092e7)))) (q (q (q (w 0x25de06f80eb001d 0x3a3fac7f70fe9 0x135a4bcc11f024a 0x25ee24886890232) (w 0x137e26f865f09c9 0xd04272c0c70601 0x1b1a4bec6570c86 0x1844460497f8c9a)) (q (w 0x196c35e49819192 0x9da4c2c69d1307 0x17121cac3950736 0x3bc26149878b36) (w 0x1e3c3fb87829313 0x263626884af1317 0x26324bfc97f0b89 0x13dc453498d8922))) (q (q (w 0x1fdc3d3498f9146 0x264e4c584b29323 0x265637887d90cb1 0x1e523a1c7e50e85) (w 0x26663e189978fae 0x16aa4cdc95b0e7d 0x1fb43c2499d8ca6 0x22742fa88ea933f)) (q (w 0x268e30885b29343 0x26462c389910f1d 0x1c4c4d2c7e50f0d 0x13824d3c197096a) (w 0x24ec13b49a98ae6 0x4720fec1fd0406 0x3bc42a411d8e02 0xb2c13b47019096))))) (q (q (q (q (w 0xc1c32282fc9357 0x228c077889885fb 0x22cc07788d0860f 0x1bb63768714935b) (w 0x1c5648f80ef1191 0x107439c87a50eed 0x1a3434e49af84d2 0x26ce347869c9363)) (q (w 0x12da4dac0e3001d 0x1e1c257c4af0c86 0x14840c887130dd2 0x9a4371873a8323) (w 0x1ba6346869e896f 0x16aa39dc49b0985 0x3a445d47878caa 0x130a380c70101ce))) (q (q (w 0x1fb43a049b78a8e 0x26ee3d587469373 0x12cc18189bd8f16 0x19ec16f8333137f) (w 0x1edc3eb87889383 0x27162d584b31387 0x271e18286570969 0x26fa4e4c7ab0f15)) (q (w 0x15cc26f49cb8cf6 0x273e3fb87bc939b 0x14fc2c749d18f62 0x275632b84b293a7) (w 0x165a4ebc73904d1 0x111c21849d98a22 0x5fc28749db8a0a 0xb541d844a5894a)))) (q (q (q (w 0x23dc4bc887093bb 0x27863f287ee93bf 0x1a624dac0f51369 0x276c26149e38d16) (w 0xe0c18d49db898a 0x1d043f6872a93cb 0x1cb43f2875c93cf 0x1d762ac84d08e5b)) (q (w 0xbf24f4c6570601 0x1b9e37381e50e82 0x27ae3fc87e50f25 0xe2e1c5839104d1) (w 0x1b624f6c0611005 0x439b89ef8fc6 0xd6c1b6827693e3 0x44f7877293e7))) (q (q (w 0x1a2c34d49ef883a 0xbfa2e8c5d113eb 0xbac18649f785be 0x27ee340875c93f3) (w 0x1d9a4fec6f10f1e 0x143a4ffc7850fda 0xc6a500c17d0a6e 0x1a0c1998a0385be)) (q (w 0xd741b88276940b 0x6c41a783a0940f 0x1b8c37043a1836a 0x1bd43f3876e8dc3) (w 0xa1c13b46e3883a 0xcbc186839d1413 0x1eac3cb4a0b85d6 0x932507c751141b)))))) (q (q (q (q (q (w 0xe0c5024a1183da 0x148406a84b0940b 0x17942d54a138cf6 0xf2c4754a1583da) (w 0x124434484d0942f 0x18ec14286329433 0x286e2758698850b 0x25ca50eca0f09a5)) (q (w 0x287e19b89738d12 0x134c510ca0f063d 0x2542511c10f05be 0x1eac3b549518212) (w 0x1c2e377870a944b 0xd941ca4a2782b6 0xf2c2564a298762 0x28b6064884a9457))) (q (q (w 0x24d2c9a50fdd 0x103236dc6db0db2 0x56a517c4af13fe 0x262c3ae4a318e0a) (w 0x1d7624886810962 0x18ca246c48d0c65 0x110c30e4a3388e2 0x28ba51ac6350c76)) (q (w 0x17942074a3788e2 0x28ee238863a9473 0x5620bdc17b0365 0x157c4394a3d80ba) (w 0x18c51c4a3f8ab2 0x29061e588c09473 0x1cc2521c3cb11ad 0x1bbc3a947318dde)))) (q (q (q (w 0x291611482768ea7 0x33c19b82df0605 0x1bbe3778748948f 0x9a23a4c9f104d1) (w 0x18c20749f18e6e 0x1dce3b9841c9493 0x9da525c35304ed 0x143a1acc36b06b2)) (q (w 0x1340ad4a4d82fa 0x1d043f68704949f 0x1d9a528c15b0e83 0x253c3954a53929e) (w 0xd0419d88b294ab 0x232c19b88b494af 0x33c1814a5794ae 0xe3c4b04a598cf6))) (q (q (w 0x22d252dc683020e 0xdac13b4a5d8d9a 0x29863eb876894bf 0x33c5164a638e0e) (w 0x2de05b82f4945b 0x202217ac9ff0965 0x16d2532c06300be 0x41c190461b8c36)) (q (w 0x1b3444e4a678d06 0x7640e6884e94d3 0x29b64ae815894d7 0x12b2537c99f0e09) (w 0x1b4c0004a718a3a 0xe3c53346d38daa 0x218c29084b08dab 0x29d64aa873e94e7))))) (q (q (q (q (w 0x1c1c53bc7d70e5d 0x29ee4b484d694f3 0x1a240878a7d8e42 0x12444fd4a7f8922) (w 0x2a0e51084d69503 0x2962542c6cd11e5 0x78452c4a878dde 0x42c0ac4a8983ba)) (q (w 0x232c1a2889a9517 0xcec19e889c951b 0x16dc4754a8d951a 0x2542547c1e503da) (w 0x192c18c49518386 0x42443543198642 0x2a463a083028643 0x1b344724a9382b6))) (q (q (w 0x288e3448a22952b 0x237a54bc3d70b6d 0x1b2448f4a998d92 0x7b42f282509537) (w 0x1bc43a5831e953b 0x1c244dd83008de3 0x298c0ac49bb8c7e 0x2a7e07e81b494c7)) (q (w 0x219a550c5591149 0x1d92551c86b0672 0x14843ae4aa58fee 0x1ee42d64aa78cf6) (w 0x129c3374aa98f56 0x2a9e06a8aa69557 0x1ca234fc4f90d3d 0x2abe3a58aad8fee)))) (q (q (q (w 0x2a0a558c0710141 0x1342084a838d12 0xc8c50784d69567 0xd7c5254ab58d12) (w 0x2ac616b8ab09497 0xc0205ac0b5094d 0xcdc5114ab79336 0x2ae61e284c89447)) (q (w 0x2aee06481cb14fd 0x16a255ec7f70f61 0x2ad255fc3030caa 0x299a560c38f0232) (w 0xe0c19d810714da 0x2b0e53c815a94db 0x1722562c06304a5 0x1ee43e285ab047a))) (q (q (w 0x166c33b876b0f56 0x178c52088c1081e 0xc9c1cc8868958f 0x2b1a564c0fd0212) (w 0x1a14565c3e30be2 0x13bc27a88bd1176 0x230c031869d0d36 0x19ba566c68f0686)) (q (w 0x10bc302890d016a 0x13d452580b58c0e 0x1a3c1cb869d09de 0x17c450b4acf85d6) (w 0x1e3c3fb8765081e 0x1a1424883e309ae 0x13bc27a88e711ca 0x3f4347869b0d3a))))))) (q (q (q (q (q (q (w 0xf8c2b484d295a3 0x135c32985c495a7 0x178c0318ad095ab 0xcb41948acf11da) (w 0x2b463478acd05d6 0x14e4297847f0861 0x234427a85950b22 0x135c26984910aa2)) (q (w 0xf8c34288dd119e 0xec41628a4a95af 0x2b6e064884c95b3 0x32456ec52b12e9) (w 0x2b7c1b0884c95bf 0x1a8427a88d115c3 0x19042cd88d70be2 0x2b963398ae095c7))) (q (q (w 0x10c218896d08dd 0x26d429c852f027e 0x197c26284c1015a 0x2b9446884f50d3a) (w 0x50c57185c50c3e 0x1a1426588dd119e 0x10e23883c507c6 0x14ec34e865f0981)) (q (w 0x17c434d413f89ea 0x2b8e1b188de936b 0x1f1420784110086 0x1fdc3d587650f06) (w 0x3f456b878f0f2e 0x13bc4d8404387c6 0x2b96288859295af 0x234434d85f11485)))) (q (q (q (w 0x135a573c69d09ea 0x1e243ca84b3028e 0x2b9c20787690fae 0x12441f186850ce6) (w 0x234c34e84f511a2 0x2b82571cae315ae 0x135c3c787f70f06 0x19cc24883e30d0a)) (q (w 0xec2570cad711a6 0x292c1cd8ae7858e 0x2b84084886b15d3 0x2b8656b88d311ba) (w 0x15bc0c480e313b5 0xa8c0da81af0aea 0x54a1cdc39b0762 0x131438189db817a))) (q (q (w 0x25643c783c50fee 0x4240db856915a6 0xe6c4354aeb80c6 0x292c1a9884d15d6) (w 0x13d446e88cf06c2 0xd8c46f8ae111a2 0x234c0218ae30cbe 0x23642f1806315ae)) (q (w 0x8ec56888b3151a 0x282021c33d0686 0x14ac258439b8126 0x5bc0b889ae95a3) (w 0x2bbe537815295db 0xca4578c3971495 0x25344f586c695e7 0x2bd6567832893d7))))) (q (q (q (q (w 0x1a6a57bc4f50d39 0x2bee3458af98bd6 0x1a2c2f4859f0bb1 0x14001813c95fb) (w 0x1fb4382815295ff 0x2c0e14183b09603 0x12ca582c9ff0825 0x2c1e0db80c915de)) (q (w 0xcb2584cad711a5 0x1ed257ac2eb15ea 0x2b5c47349e193c2 0x10e57d80429617) (w 0x292a586cad71179 0x24a419283b1053e 0xa9c525432595ae 0x2b5c4948325065e))) (q (q (w 0x1cc412743258d1e 0x2c341928b0a961f 0x1372588c0430686 0xec2589c4a10ada) (w 0x19cc56f4b15853e 0x2c5e15383b095bf 0x2c42534b19853e 0x181c217890d0cde)) (q (w 0xbac34789f91496 0xd8c4a38a4a8163 0x292a58ecadf1637 0x1f5c3c48b1d10c2) (w 0x83c031824f0e5e 0x2c40f283610bba 0x1a6c11d82370b9e 0x1a3c34e84f51632)))) (q (q (q (w 0x247452540b18996 0x1a7427a8b190162 0x181455540b18d1e 0x8ac5258607085e) (w 0x13d405880090016 0x1a3c26582eb0d3a 0x8ae3d587c48163 0x13d445d80631595)) (q (w 0x1a14347869b0d3a 0xd0c11885cf9186 0xd541b282768463 0x8ec57d82368e5f) (w 0x8c658c80b10462 0x285c555c6770965 0x2c762f88acb91d6 0x1daa58fc99909ad))) (q (q (w 0xf8c20785c90456 0x23ac50b859b00c6 0x1a6c47685dd0be2 0x83c115c68f15f6) (w 0x23923b5c6810462 0x1a3c118876b15ee 0x8d23b5c0431622 0x2bec11d8a8d1632)) (q (w 0x2bd2021c0430ed6 0x2c4192476b8d1e 0x2b8c46c40b18ed6 0x135a192c69b0bba) (w 0xc923b4c769132e 0x2342192c06315f6 0x236432f8aeb15c2 0x237a4cbc6970d16)))))) (q (q (q (q (q (w 0x2364468836315c2 0x1a6c350868b09ea 0x119422f859495c3 0x1a5c26583bf07e2) (w 0x1efa1f8c68b15c2 0xfc41924ae38fda 0xcf41a188b31612 0x124025832c864b)) (q (w 0x2bae529840e87e3 0x2bd63108623135d 0x1722058c0b10649 0x2c40214b118ca6) (w 0x2c86014820a8163 0x2c40218acd0649 0x12443b4840e959b 0x2b2446088bb0796))) (q (q (w 0x8c42ee85e909ea 0xf74586869b0d3a 0x2c402183250d1e 0x1a040318acd0686) (w 0x2c61a180b1161a 0xfda118c957081d 0x2bec34e83bf09de 0x2a3434782eb07e2)) (q (w 0xd0c02180b1116a 0x141c0c440438476 0x25d44c584d68163 0xc96248868507c6) (w 0x20bc3b4c4fb0d39 0x17c41054ac98086 0xc340108287159b 0x8ec07381691647)))) (q (q (q (w 0x841864b2589f6 0x25e4593c0eb02d2 0xc8c32b84da92f3 0x1f5c594c74f0f2a) (w 0xf8c2cd85c90f86 0x15a42ee85f111d6 0x25e4436838f1657 0x2cb627d88e301fa)) (q (w 0x2cae1c781191655 0x2c258ec7831639 0x16440da81b1069e 0x1fdc3c784d10aa2) (w 0x239424883e3163a 0x25dc06f80ef0076 0x21b40b38163017a 0x22d45928b2d1656))) (q (q (w 0x239c4658217066a 0x198433e868d0d1e 0x13ec47688e31592 0x1a82058c043105e) (w 0x2c43504ac989f6 0x2c6021882f09f6 0x19543d587c50b91 0x25ec56087978f2e)) (q (w 0xcd44158ae9104a 0x2104347882d042e 0x124434283e30bc6 0x13bc41b84f5106a) (w 0x90c2e44b2589f6 0x1fb43b387bf081e 0x1a6a121ca150f66 0x90a592c6a1164a))))) (q (q (q (q (w 0x90e342859b0796 0x271e06a852b138d 0x2cbe1d883970e5d 0x2cc659782c70e5d) (w 0x1ec420782470b55 0x91e3de87f70eca 0x20ac3b5820f0b92 0x166c33b83cb0486)) (q (w 0x20ea3b5c68507c6 0x17743b58b338be2 0x20d456b8837164a 0x292a3b5c69d09ea) (w 0x21041d88b35858e 0x17242cd8b32966f 0x135c3cb8ab49667 0xd7c1ca47978d0a))) (q (q (w 0x1e5c08c88251673 0xcd44158b3706f2 0x12443b5882d042e 0x13d441b883507c6) (w 0x2c942ee869d15ae 0x1774599476b9082 0x4642b48b289667 0x2ba44124b29871e)) (q (w 0x2ccc3e187d71652 0xf8c41682171082 0x20dc41683351056 0x1dac33e868d0d1e) (w 0x15bc0c4476b964a 0x37c15181b5035e 0x5c428142a38762 0x26964d286b48a07)))) (q (q (q (w 0xf443058b33896a 0x1f943da4b378ce2 0x1ad44f085a89677 0x2cf6338860d03d2) (w 0x12d400c81b900fd 0x1c443c181950326 0x1e6c3f387f70dea 0x9a40b885030e66)) (q (w 0x122c40b401995ea 0x64c30481b90c72 0x1fdc3f587110d6a 0xb940b783490eaa) (w 0x182c2498af4832b 0x1fac3c186b5096a 0x93a37ac6710d4a 0x7bc30585a914aa))) (q (q (w 0x59c0008af5009a 0x196407e81110926 0xe3c2cd82170646 0x62088c6710d4a) (w 0x195c59b8af50aca 0x1fdc3a587d90222 0x1f8c36c86710dea 0x14ac59e82690e6e)) (q (w 0x107200cc59b0d4a 0x1ad425a860b0926 0x1ef43fb87eb0f06 0x1e943bb80190b8e) (w 0x2cf40ca82690e72 0xab4489852b0796 0xc341d880bd01de 0xa3c16386a50ce2)))))))) (q (q (q (q (q (q (q (w 0x166c1c7892b0416 0xd8c1af8a4b10ae 0x248c43983e107ce 0x8ec2f88ae906c2) (w 0x85c1db867d0bba 0x1a34493888d1252 0x44627d8661164e 0x22f2127c5b10619)) (q (w 0x44634683e30222 0x442191c9c30b4d 0x10c3b58b25066a 0x4441f188d28223) (w 0x22ca088c68f0d1a 0x19e446f856586c6 0x15a44c646d98ce2 0x2ba42958a4310d6))) (q (q (w 0x82c18680bd135a 0xd8c1af884d11be 0x8ec4598b2706c2 0x1bd62d188dd09f6) (w 0x195c170850315e9 0x171435a83050c16 0x1efc3f7879d0e8a 0x1edc3f687e50fae)) (q (w 0x1a942cd87b30f6a 0x1e6c3fb87108e6f 0x125c0b885030326 0x1fe41c586c68a07) (w 0x1f043d287e50e72 0x2bd420e85c50eee 0x20341a381b90a06 0x18e416882d906ee)))) (q (q (q (w 0x114423f859508d2 0x130429c852f0862 0x16ac304860b078a 0x233c59e87370b52) (w 0x236c466888511ba 0x1abc0f682f70b36 0x6362b4818d0d4a 0x1304261848512c5)) (q (w 0xf6a1c5c65f0b2e 0x197c0b484c50046 0x6840c6884c8e6f 0x16544b6886b0a22) (w 0x233c297843108fe 0x63605e853911ba 0x23441c585390e6e 0x197c27d85dd0486))) (q (q (w 0x1bd436c85a3119e 0x19f4347868d11a6 0x14ec1c541a18cc2 0x234c2ee824311a2) (w 0x168c34788cf0d1a 0x1bd40d088df0e6f 0x1dac27d8b250db2 0x44433e86610086)) (q (w 0x1a3c34688d30162 0x1b662f888d68343 0x1a3c0218b250342 0x2ca443441a18162) (w 0x231c4b688688deb 0x2b9c13b474b9172 0x21a41b38357072a 0x17243e187d71652))))) (q (q (q (q (w 0x2c342f888c10b36 0x19f42ee8363118e 0x1e6e3eb87c28eab 0x1e762cd8b290b92) (w 0x17c4574893d10fe 0x1d5449588c9128e 0x1d56346867d0bba 0x172432a86531581)) (q (w 0x177459487d70f86 0x10723dac2170cfa 0x1b1c30584930ad6 0x1fe43bb86b5096a) (w 0x1f943d287eb0f06 0x1ef43e087390fee 0x2cf42e482690032 0xf2c2cd802b032a))) (q (q (w 0x248c4bb86730a56 0x249c47d891310ae 0x1a943da888d11f2 0x85c346867d0bba) (w 0xc3407780bd06c2 0x17c411d835f0416 0xa3c33084fb164e 0xb1c1d882ad06f2)) (q (w 0x15ae29583248033 0x1ed400c89291495 0xa8c52540198d1a 0x2ce40b1836106a6) (w 0x2b8c3c242a392f2 0x166c4ba85c90e73 0x21c443b86730a56 0x26323bbc873108a)))) (q (q (q (w 0x14ac1e585910aa2 0x2474430893b0a9e 0x2ba4212842f1252 0xc3405e80ef0eee) (w 0x17c41b0835f0416 0x19f42ee823b0032 0x2c9c35782170d1a 0x12ca00cc4fb0cc2)) (q (w 0x16523ecc4911482 0x10c44b687eb88fe 0x1fe61c585390a5e 0x124432c831309ad) (w 0x2ca443487f91176 0x1f0c3eb87950fba 0x23042cd86710b92 0x231c58686a50be2))) (q (q (w 0xcd43aa80191172 0x19f408881a1042e 0x1dac27d8b250bba 0x165200cc0b10086) (w 0xf8c12141118ae6 0x11fc2b885948343 0x1d5629985908487 0x2ab43de47dd8ada)) (q (w 0x25b653a830492c7 0x25de46b83351181 0x1dac27d80190d39 0xf6a00cc0b10086) (w 0xc3426285390b62 0x230c59380ef1312 0x198434788d9066a 0x1a84483869d0cbe)))))) (q (q (q (q (q (w 0x262c256476b89f6 0x464295894d131b 0xd8443c885d0ad2 0x124419a88c30546) (w 0x1a34347892511b2 0xf2c3b486610cfa 0x241c4a085f1126e 0x246433984fb0d42)) (q (w 0xcd446c42a38ed6 0x1a7434783631186 0x20f427d82a31286 0x6602180b10032) (w 0x1e2a021c52b1319 0x278435a40b19552 0x1d144e3476b8b5a 0x26f425a498d8f12))) (q (q (w 0x2aa607e832c938f 0x1a2c34e4aad841e 0x1eda574c4fb15c7 0x7c0b14b258fae) (w 0x2ba400c4b3782ce 0x58c06f894a967f 0xe5458a494b82ce 0xac258ac35f1496)) (q (w 0xe5416282b18126 0x2c561af8a4b162a 0x2d0610783dd0bb1 0x1eac32a87470609) (w 0x12b43db878b142a 0x263429580d50fae 0xca23c5c1ed0796 0x2bec00c47b7845a)))) (q (q (q (w 0x263655e878e8033 0xf8c1e584d70b56 0x3bc2624abd8b36 0x25d44c5894c9687) (w 0x2d1e335830c968b 0x18e42cb844b0c39 0x2d2424580749693 0x2d2e16383b1055a)) (q (w 0x27c31c844d010d 0xaac15680750916 0x2226c2c70762 0x1e457646e18dc2) (w 0x1e60dc8193032e 0xb1c1d882ad0c71 0x2340458078969b 0x6e438987190352))) (q (q (w 0x23603084128117 0xec2389c3a70031 0x13ec4d94af195e2 0x504002844c969f) (w 0xd7c1b08a4b072a 0x19844bc444d807a 0x9cc48683a50d3a 0xd4c1d88ad7089a)) (q (w 0xf8c3cb444d82d2 0x2d3c11d844c96a3 0x171a226c7130566 0x1ecc57a87ed0f7e) (w 0x6543b585ab0c16 0x14ac1e5859b0572 0x23e44938923102e 0x234c4398857111a))))) (q (q (q (q (w 0x65633986a50566 0x2d44339856b1099 0xec41bc81950922 0xae62f8867d0566) (w 0x277c3b5c3e30f69 0xae23d9c8d11226 0x11fc245843109fe 0x5045a4800b090a)) (q (w 0xec45258395055a 0xacc1af836106c6 0x1ed635085f101fa 0x9cc48689790749) (w 0x1a843da87b2921b 0x1a74486868b0546 0x37c077830915ae 0x91422680bd01d6))) (q (q (w 0xd4c5a782410496 0xc2638982b30762 0x290c29583e3145d 0xf8c3bb444d909a) (w 0xae40ca844d0232 0x17c415983b106f2 0x1dac43841958cfa 0x13fc0ca88d11226)) (q (w 0x11c4242847f0862 0x2d2c5a4800b00ca 0x8ec5258395055a 0xd7c1b083630762) (w 0x17c456b80ef017a 0x656159869d0d42 0x14ac1f183cb146d 0x24a448e893b0c72)))) (q (q (q (w 0x654301860110c2 0x2b5c57d85f10546 0x92c12282490d42 0x59c1b08b4f0482) (w 0x58c07780bd166e 0x65638982b30612 0x1a2c43f876b1285 0x2b5c34e83951256)) (q (w 0x65446f89470d42 0xacc1d8836306be 0x6d20cacb4f0e26 0x13ec0ca42a38126) (w 0xae61a583a2832b 0x69a184c2070619 0x1c6425984ad031e 0x1e4c3fb87e50f06))) (q (q (w 0x12441e584d50f1e 0xaa4194418f8cee 0xcbc153832c8747 0x166c2e3444d85d6) (w 0xcbc22682b88e27 0x1c66143830c8573 0x23b446582411659 0x5023b5cb3f11ce)) (q (w 0x2b320a0c0050006 0x235a3bbc30d0e32 0x21340dd85f1031e 0x5043bb80e7135a) (w 0x25e45518569070e 0x1dac19c88cf11a6 0x65417b823b01fa 0x19f43308ad70d42))))))) (q (q (q (q (q (q (w 0x50634e868f0d16 0x12442e489cf1639 0x23ac472859b07c6 0x58c2f887f9017a) (w 0x232c1208b2b10da 0x23c459f88e711da 0x177456b819511c6 0x1a3c345867d0d42)) (q (w 0x5920cac1410d3a 0xbd420741659646 0x19dc1f180610ed7 0x17742f888d71486) (w 0x59405e89ad0922 0x234c46c894b101a 0x5040ca8339119e 0x1a74330868b0d1e))) (q (q (w 0xbdc11d86a115ae 0x5963b0875e8283 0x27ca0cac29f064d 0x166c2e4475f889a) (w 0x6ec0c7477787c6 0x1e4e35d86388f1f 0xae20a0c4fb0281 0x1dda15cc44d1416)) (q (w 0x1a0411547778d0a 0x50441780190482 0x13bc47384f511ca 0xacc1d8422b9366) (w 0x1ed6064856a8f67 0x641598acf0761 0x424577490d8456 0x21f456f81b70192)))) (q (q (q (w 0x21044308929123a 0xe641b08a4b1636 0x2b5c197844d09ea 0x2434115868f1366) (w 0x8ae0a080190492 0xec2486ca8d105d 0x2af441d494b872a 0x124457d85f1107a)) (q (w 0x1a6c27a88350ce6 0xd8c42186890d3a 0xd7c4a588250232 0x2b5c41b82b31082) (w 0x20ec1f1879c92f3 0x1e5a3cec6890be2 0x13d441a83e30922 0x20f41c7879d0d42))) (q (q (w 0x209408c89790d16 0x2104159835f1296 0x1e764168ad7106e 0x1e1408481b71601) (w 0x252c0648adf10d6 0xd841af88df109a 0x13d446888dd06c6 0x21aa3c2c2b30d3a)) (q (w 0xd7c426894b132e 0xd8c46f88dd06c2 0xcf4584878515c2 0x904115890d0f3a) (w 0xacc12482450496 0x8ae0a0823b0032 0x9163de8aa5081d 0x1ddc1e58677048d))))) (q (q (q (q (w 0x20f441d83e30b36 0x91e2ee8afb0be2 0x1e16411878f1075 0x1e3e004800301f1) (w 0x2af23cec0470651 0x8f434286771552 0x91c41e883b041e 0x17743478afb0be2)) (q (w 0x1a7427a88350922 0x20b4175868f0d36 0x50411583450672 0x1f063f287c092f3) (w 0x25e43f2cad7106d 0x5060a0822b068a 0x2b9a115c53b0985 0xd9c1ab8277072e))) (q (q (w 0x265e2a8859092f3 0x26b61b3835704ed 0x277e33d80d515a1 0xdde135827106ed) (w 0x6561cb81950761 0x5a4517c0230989 0xc9a51bc65f01da 0xf8c5634aa38732)) (q (w 0x1d8438e4aa58d0a 0x1a743fc86f48e3b 0x1ddc45d87c30fae 0x230c4bb8aa507c6) (w 0x231c45c8ae30be2 0x50445986890d42 0x2c605884ac8deb 0x92c12484fb0de9)))) (q (q (q (w 0x22cc19c8b3f0482 0x5045868141169e 0x237c0c684c48493 0x197c39b838b078a) (w 0x1fdc3d8869d142a 0x1ddc0d087bd11a2 0x166c467868507c6 0x25dc33c8ae311b2)) (q (w 0xcd446586a10be2 0x92c5848141067e 0xcfc19a8b3f0482 0x14444cb418d89f6) (w 0x9245a7818c8343 0x22cc57d85ce831b 0x5040c6882b067a 0x1a6a0a0c141161a))) (q (q (w 0x20d400c8241048e 0xcd4416868f15ee 0x6340a08343067e 0x6340a083430fca) (w 0x1844590830c8033 0x13244b8866d0c32 0x3bc27b853b1312 0x21fc08c88de8283)) (q (w 0x90659a8af0831b 0x91e35e86630b71 0x92643c811911b1 0x18b2125c3cb1279) (w 0xefc1fa438b8c06 0x16861e185a087eb 0x129a1f9c3bf07e5 0xef41ec44a78782)))))) (q (q (q (q (q (w 0xf6e1de83da87b3 0x18721fbc3bf07ed 0x1a3c19745cf8c02 0x18b63468a1a8c3b) (w 0x1a6a05bc351016d 0x17e430743518d1e 0x87e0ef821e8c1f 0x882111c1df0445)) (q (w 0xedc1f6422183be 0x7e60ee81f887db 0x1672312c5fb0c49 0xcdc4a9459d8bfa) (w 0x1cde33d8a468deb 0x25223bbc5df0eed 0x1a0c4f247bd8d0a 0x1f9633c8a148f87))) (q (q (w 0x2b423fbc10915a5 0x1a0c59447f98ce6 0x254e19b8a5a9293 0x25924bbc1c114d9) (w 0xcdc4b04965885a 0x25fe33f897e92c3 0x2bd2281c5630a05 0x113450549898bf6)) (q (w 0x1e2e33a878a93cb 0x7ea505c6851579 0x1b7c00041fb83ba 0x1b5e36b80008dbf) (w 0x72000c6dd0001 0x1bcc01c401d8dca 0x2ae37d80aa8073 0x9a236ec73304d1)))) (q (q (q (w 0x1d5c1a442698e6a 0x1b963b7841c8693 0x1072379c7710839 0x1de420e46fb8eea) (w 0x16763d7859c883b 0x1962399c7db0cb1 0x1f7c32c47358fc2 0x763f6801c8cb3)) (q (w 0xe2399c7ed0e65 0x1eac38440398fae 0x1c6e3d5871a8e13 0x2aa38bc7610e2d) (w 0x1f9c36e40ab8ec2 0x1b963f386e48dbb 0x9a236bc7e90dad 0x1fa437942698fd2))) (q (q (w 0x1c963f187248de7 0x1bea000c7d50001 0x1e943bf46fb8faa 0x1b7e3d286de8eaf) (w 0x3a37bc7590ded 0xf040074427884e 0xef61de800e8783 0x3a3acc889001d)) (q (w 0xecc00747619216 0xefe1df800e8767 0x3a1e1c3c3001d 0x10b400744218842) (w 0x1dbe450800e885b 0x3a3b8c903001d 0x238c007477591ee 0x1dfe488800e8ef3))))) (q (q (q (q (w 0x3a3d2c8fb001d 0x241c00747ab919e 0x1f56419800e8f5f 0x3a3ebc8ff001d) (w 0x204c00747db9172 0x3e429800e8fbf 0x10c2006c00d0861 0x2c2184007800e)) (q (w 0x10c60f1859c8017 0x282a2cec42312c9 0x7b455f47e18bbe 0x1f9e0f685ac8fc7) (w 0x1e1e0f6878705fd 0x1fa617182e10e91 0x1fb617e830103d6 0xc3438c80210415))) (q (q (w 0x26e44a787869027 0x46418e47878cf2 0x1d4c18e48338702 0x1ab4166837290a7) (w 0x17cc30886bd0c7a 0xbb430a83749113 0x80c5a3830d0b6a 0xbbc18642ed8be6)) (q (w 0x3b43b743758406 0xf8c46148a181c2 0x12641f286da9173 0xc32467c4d509a6) (w 0x11fc2c748e38402 0x23ee24f83bc91ef 0x23fe16f8ab712e5 0x240e09581210edd)))) (q (q (q (w 0x241e3a28b250b51 0xb14485c3970761 0xf142634911935a 0xa84155809c92cb) (w 0x125424989ee813b 0x282e06484ae93df 0x56c50aca6f095d 0x291e29080c91437)) (q (w 0x26e44cf89d50601 0x296e275869c93ab 0x8643a44a6d8d1a 0xb1413b47498426) (w 0x40436d42cf859e 0x2aa610b8712954b 0x2af60ef81dd0499 0x1aac2bb84a11401))) (q (q (w 0x2afe173831c9403 0xe6419541018202 0x195c324831c958f 0x1c0c4cf895b0962) (w 0x2b3e08381550e0a 0x172237fc0010dfd 0x3d41d94ad1842e 0x343bc4ad381c6)) (q (w 0x104a570c0070016 0xc7a573c0630796 0x42c5524aef842a 0x2bc60318158954b) (w 0x12b257ac71d034d 0x18e2580c3b9076a 0x1f243074b098c3e 0x2c762fc86e5161b))))))))) (q (q (q (q (q (q (q (q (w 0xaf615e86dd0e79 0x183a39ec6e50ef5 0xe7c158477b84f2 0xedc1da8a388563) (w 0x2c8e2fe85a89643 0x942594c6550b91 0x372595c1df03ba 0xd42e440dd8dfe)) (q (w 0x2cb61b088628dff 0xcc37f4b3586c6 0x2cfe2cd85a68dff 0x169a5a4c06304a1) (w 0x182435e4b4b8876 0x2d56031841096a7 0xef2591c5f91645 0x18c0ad4b578052))) (q (q (w 0x2d6e23d841296b3 0x1dc2545c04f1515 0x2d76003800d0016 0x9525afc0f50efd) (w 0x131a5b0c15b14f2 0x2b825b1c49b01e6 0x17f42d34ae191e2 0x41c18f4b658bf2)) (q (w 0x1314223854c96cf 0x2dae304863c96d3 0x2db615a82b713ad 0x2dbe314822d0ba9) (w 0x34003800b0f49 0x8642e44b719252 0x2dd624984ac96e7 0x2aa2047c6f9011d)))) (q (q (q (w 0x258c12946f98d0e 0x1c1c53084129553 0x2de61e7840e96ef 0x85c2d58a5504a1) (w 0x85c1284b7b8b36 0x2dfe13c85a896fb 0x1b525c0c3dd09bd 0x2e0e083815912ba)) (q (w 0x130c262844707b5 0x2e1e31485da970b 0x1c1c53b83a904a5 0x1b241b788f28753) (w 0x285c523884f1713 0x18c3668a6d11ca 0x2e360058b569717 0x232a5c7c00707b5))) (q (q (w 0x1d4c3e34b918d9a 0xc625cac31b1727 0x1dca5cbc15912ba 0x12ca2aac55d0aaa) (w 0x1cb41d6455d933e 0x16aa5ccc2530e5b 0x7740f18b2b14aa 0x126c27584c29737)) (q (w 0x2e7e4a78b64973b 0x1a1c10b8aa90b91 0x562554c5e10b36 0x2e8e1298ba194f2) (w 0x2c5456c82ad1495 0xb441638276962b 0x2e963648b3485a3 0x2e9e03183cb148e))))) (q (q (q (q (w 0x2e9c5d4c6c91279 0x2e2c53683631536 0x2e9e07c830c9717 0x169a5d5c51f11bd) (w 0x2e245354bad929e 0x7345d24b8983b2 0x8ca5c4cb8b1712 0x8ce2ec85d30552)) (q (w 0x23ca2d0c6050b41 0x3f418c4b8b8d92 0x128e25183c0974b 0x27a5d7c7170325) (w 0x1eda5d8c2c90126 0x1b3447347b7873e 0x41c4394bb39712 0x2ede5578250976b))) (q (q (w 0x2e2436483631255 0x1d8c1f64b899766 0x1d8e02f8b5a87db 0x19c41e4860b0b4d) (w 0x2ece58088f496b7 0x2ee608383810639 0x12b25ddc44907b5 0xc6a5dec7b91392)) (q (w 0x86e343837f0436 0x1b7c552821d063d 0x17125dfc9d713e2 0x1de222bc45708a6) (w 0x102a036c06700da 0xca25e0c3b7076a 0x1a1c5df4bc3844a 0x2f16279869c977f)))) (q (q (q (w 0x2c9c3b74bc78d1a 0x2d325e4c11f024a 0x3f41934bcb88e2 0xaac04c4bcd841e) (w 0x10a42b781b30362 0x2f3e4d9889a8133 0x63a5e8c3770749 0x19ba5e9c5690d02)) (q (w 0x1a3c19644a7894e 0x2f5e29d84c897ab 0x1d25ecc6110d79 0x59c5edc0fb0012) (w 0x22a25eecb3702c6 0x273c3bb8bdf8be2 0x25d41928783062a 0x2b5c34588a51156))) (q (q (w 0x35427d869d0d42 0x21241b188990cf6 0x2d3c44d85110a86 0x2f8e317859697c3) (w 0x13ec4c2c6a1130a 0x2f9e1b1889897cb 0x26125f0cbe117c9 0x2f84451898f0a76)) (q (w 0x18bc35e49858afe 0xc543bb4be18b2e 0x1e0c4aa89cf09ae 0x22a41e58677095a) (w 0xf8c5f085110be2 0x229445588a30922 0x1a2c0a0865b0cfa 0x13ec34e86a115ae)))))) (q (q (q (q (q (w 0x261444e83331132 0x22c24c2cb4f1136 0x2f964c28be18d96 0xc1c409c81302d1) (w 0x68435a4be99132 0x169c323864d129a 0x27244aa8b250fe2 0x124425987830f12)) (q (w 0x2cca323c3cb0ce2 0x12d2599c64d0ca6 0x169c32787b91392 0x2fae3388b330d6a) (w 0x22925f6c5dd1591 0x1cbc09488490ad6 0x3f41a588af074a 0x191c35983248ad7))) (q (q (w 0x3943b7812d114a 0x2614458856b06ee 0x2f9444e83b117da 0x59c05680fd017a) (w 0x4945e840e582d2 0xd2c07788a101d2 0x14ac1b088488ad7 0x15ac451832501ca)) (q (w 0x22ac45488a50ce2 0x1a3c34680bd01fa 0x5a40b38ae30be2 0xec427d8ac90ed2) (w 0x2f9444e89851162 0x15ae56b88a481cb 0x22ac2cb8511064a 0x2f45648ae30c62)))) (q (q (q (w 0x2614458867301fa 0x191e0b3816901ca 0xc145ad81f31311 0x1f043a18b3b0b8a) (w 0x1ad23a1c59b0cea 0x1d0c3f7808b0c16 0x165c1f185110a06 0x17c431888ab1152)) (q (w 0xe3c2b48ac915c6 0x22940dc868305be 0x4b4424889b10ce 0x3a433a8903024a) (w 0x228c18380ed1142 0x59c05e80fd0c8e 0x22b444f888102d2 0x261445886a517da))) (q (q (w 0xb441a382d91012 0x2f9444e88af01ca 0x276435a40e589f6 0xc1420985a508e2) (w 0x1bbc4ca8a610fe2 0x1e343c187891392 0x2f7c33983cb0966 0x1a944d9889b05be)) (q (w 0x191e02684910d02 0x15bc3e0c34d0311 0xec59c81b5035e 0x39c58a80df00ea) (w 0x2f456486471132 0x22c44578163166e 0x3945f2889d130a 0x198434e464789f6))))) (q (q (q (q (w 0x2f7a59ccbc913b3 0x135c3c887330b36 0x2b8c4554b3b87c6 0x2ce444c82df1676) (w 0x22c435286731592 0x13ec2488681130a 0x191c093889b01fa 0x2ce627d8bce8c8f)) (q (w 0x29841f183cb081d 0x17c43ca88ab1152 0x2ce408c894d15c6 0x219c2b484fb1592) (w 0x39402686810c8e 0x1c03a46478ad6 0x2cee24584850016 0x2d0a323cbed0c8d))) (q (q (w 0x22641838be9049e 0x17c41ed424f9146 0x2f262618539060f 0x12fc2cb843f060d) (w 0x2bdc51b865f1792 0x1d0c0b781a6897f 0x1fbe3f987ef0e3a 0x22c16883470e85)) (q (w 0x1ad4304860b0c72 0x4640dc85030fde 0x11a42ba8867071e 0x11fc45485950aa2) (w 0x212403288090be2 0x14f405e88a10016 0x1314288852f0a72 0x19d416f84bf0982)))) (q (q (q (w 0x22ac35283e3049e 0x1a3c34588a51136 0x177432f86610cfa 0x263c5648af714da) (w 0x227407286471146 0x15fc4c288b117ca 0x22b444f8881115e 0x194c18a85c88117)) (q (w 0x25544e784d109a6 0x104423d880881cb 0x2622127c04d00ca 0x5bc0b8827b08ee) (w 0x6f40c981970b0e 0x2bb40f886e084f7 0x148c28a816d083a 0xa7413d81a708ba))) (q (q (w 0x1e6c3fd81a912fe 0x28341c781bd0e3a 0x134c43387990f2a 0x93c0b380fd024a) (w 0x1cfc3b287a7060a 0x22041f180e50e22 0x22c45388ad113e 0x39634182df0056)) (q (w 0x22ac072867917bd 0x1a744528aa10d16 0x2f404588a714da 0x177407488491142) (w 0x59c01f8bd481cb 0x276445080ed1206 0x39635080e51136 0xc1a0f8ca370d39))))))) (q (q (q (q (q (q (w 0x127c26284c3088e 0xf435081f10ede 0x396072816902c6 0xda442483e3154d) (w 0x22c434e868b1156 0x229c199889d0d92 0x229407288a30116 0x3964d889b31136)) (q (w 0x7c604586cd114d 0x11941fa424f913a 0x4940b3427b89c2 0xd8c458430780ca) (w 0x22640f8889d0d92 0x39604588a701ca 0x7c601485b10415 0xf60b1803d02d1))) (q (q (w 0x12fe18687190415 0x22bc36489791161 0x148e58887bc8a07 0x140e0458503114d) (w 0x22c45384f31541 0x21c04f464781ca 0x62420f8461000a 0x6d40d785090af6)) (q (w 0x15ee16283950126 0x22c404586c9114d 0x7442c3471186c6 0x219c2bd880908f6) (w 0x267c07e81190f52 0x148406a8a13168a 0x26b41ab83691092 0x19ec36488b106ce)))) (q (q (q (w 0x229445186890922 0x1c4444c84f309f2 0x39404588a7115e 0x22e32385031136) (w 0x93a072c1191299 0xf2c058408b8116 0x12cc17d85aa8163 0x174c2e885d4849f)) (q (w 0x267c4a7824e85f7 0x19dc515424f8cee 0x17a42cf85b28a07 0xe8e15683a28af7) (w 0x25322e8c49b09c5 0x1e7430e46478d0a 0x1dda388c2eb0d1e 0x11c431c4743939e))) (q (q (w 0x282a3f7c6090f3b 0x11c11b47f38796 0xd541678a289143 0x17a42cf82fa86ab) (w 0x17a434d49038d16 0x2c724c7c68b130b 0x4343704a0b84fa 0x1dcc20e88cf0206)) (q (w 0x134c4cc85c49457 0x18444c189b49793 0x199e33386bc9307 0x17225e8c9791135) (w 0x83c2698bd59332 0x2f96195832901fa 0x2f9a5f4c61f0f39 0x22740458829066e))))) (q (q (q (q (w 0x2f4436488b10d9a 0x22c4366889d115e 0x1a045a24bd18d92 0x7c638c81f097db) (w 0x177c5f7c3cb1389 0x219a5f8c6770b36 0x273c56a4bf38fee 0x31400e4ad592aa)) (q (w 0x7d403e8059079e 0x107410e89af0dc2 0x5b40b8816f08ba 0x6a45ad85c50eee) (w 0x1c744a7879b034e 0xe3c3cc87910f2a 0x219c0db87f70ad2 0xb1c454894b0b36))) (q (q (w 0x22ac08783e30be2 0x19f434585dd1136 0x13d457b86a11366 0x20a4456889f1102) (w 0xd84424835f0116 0x22c44578a4b051e 0x229c56b88a506c6 0x252c5f9401d97a2)) (q (w 0x22bc57d82c71156 0x1244258878312aa 0x20a433980c90a56 0x229c56b88a50116) (w 0x22c400e88a317a2 0x292c1af83631092 0x26ca00ec8af06c2 0xc8c259407d89ea)))) (q (q (q (w 0x7d6277869c818b 0x7444c8337179d 0x135a22ec08b1052 0x1e440a4c40f0292) (w 0x1a141f1824f0ece 0x22a445583cb0b36 0x12442ee85f10bd6 0x2bdc45184ef114a)) (q (w 0x229c19b889b0d1e 0x20a400e889917a2 0x226c347869b0116 0x20a400e8899066e) (w 0x52200ec45d0116 0x1e0c3c4895514c2 0x1f820a4c4910966 0x2f40a389f903ca))) (q (q (w 0x124433b83cb0292 0x228c5ef83e30d0a 0x2b5c452868f15ee 0xd442ee8bd1114e) (w 0x22741a08899151a 0x760458829003a 0x74045cafb1155 0x51e09c85d0803b)) (q (w 0x68a127c3cb095d 0x78418d445d835a 0x43c26b4bcf83be 0x103402f881097a3) (w 0xed41db84710916 0x2fd62cf866e97e7 0x1cca5fbc3830639 0x18c5234bf98d4a)))))) (q (q (q (q (q (w 0x13bc27588fd11ea 0x214443784e1036e 0xed425281830166 0x141c284850b0a1a) (w 0x9c26144a58d1a 0x18a452f4bfb8982 0x24045fa8903016e 0xfd43838a611472)) (q (w 0x41c0e184e702b2 0x5f40c0886f0276 0x23341da8909076e 0x1424285850d0852) (w 0x18c27788fd0d1a 0x2de2798831094a 0x21440c0c1cd148d 0x20c447a8063016e))) (q (q (w 0x13bc27984eb11fa 0x28540aa40b7876a 0x129606481cd0a42 0x2de34680b70d39) (w 0x2dc19e8bc51061 0x1e3205bc68d119a 0x1484257850d975e 0x5f442880c9039a)) (q (w 0x5ac1da80b30276 0x17bc34d413b9062 0x23d409d84e707ea 0x13bc27984eb11fa) (w 0x142428584291362 0x2de05b889f0d1a 0x238209dc6c911f9 0x19cc58044e78d9a)))) (q (q (q (w 0x13f434e4a158a3e 0x50c52fc4a9148f 0xdd41ed4baf8afe 0x17dc1324bf5800a) (w 0x27cc1608bf516ae 0x21ba160c4231212 0x20cc5fec85102fa 0xcec34482df018e)) (q (w 0x20cc16088b69067 0x2f444f8811098e 0x554026806300be 0x142c19d81d902b2) (w 0x1c2c3a9810f0a0e 0xedc1dc8bd10f32 0x31c0aa42c18d12 0x214419b81cd1067))) (q (q (w 0x23841b18369116e 0x1e64385810f0582 0x1a241db83b917a2 0xb7c33a8bf88583) (w 0xee45e887910776 0x2ff25ffc689076e 0x2fe25fec1c3039a 0xc3448082dd0ce2)) (q (w 0x2fd41d98b5707ae 0xeec0ac8063113e 0x1e643858ad30f22 0x1a241db83b917a2) (w 0x17742074bf9821e 0x8c0c98265029a 0xafc1d98b570a4a 0xd845258bf510a2))))) (q (q (q (q (w 0xcec19e88e1113e 0x2ff456984c717f2 0xb044878bff116e 0xed44848baf11ea) (w 0x141c285842302d6 0x1e5453087990e2e 0x1a241db83b917a2 0x2b4c26142c191f2)) (q (w 0x11c42064baf89ea 0x2ffe0318bf98b26 0x2ffa600c4710b25 0x2fe25ffc3b5076e) (w 0x9825fcc3b5076e 0x240410782030bea 0x12cc32286771506 0x2fe4026814f0296))) (q (q (w 0x43c1da8bff113e 0x1e545308791133e 0x1a241db83b917a2 0xb745dc88e08297) (w 0xecc100830d06c2 0x21440be817f10de 0x243a0a7c1550192 0x12cc339817f86c6)) (q (w 0x53c19d814d11c2 0xed41dc8063113e 0x142c2838baf11ea 0x53e2ee869a829b) (w 0x2ee61da83b7081e 0xcec339817f11c1 0x53405e8a7f0966 0x2ebc47a814b1772)))) (q (q (q (w 0x141c284850b076a 0x1e643858753021e 0x1e545308791133e 0x1a241db83b917a2) (w 0x13d4261414b91fa 0x53605e80cf11ea 0x13d447a867b0965 0x52c45b814d0b22)) (q (w 0x1e444cf82c111fa 0xed41dc83b717a2 0x1a2428385090a16 0x1484257414b91f2) (w 0x2bc1d9414d8192 0x2414568889e82ff 0xedc2ee85eb0bee 0x1a6c160c79b0776))) (q (q (w 0xedc4fd86890f2a 0x2dc47c8baf8772 0x2fec0bf4bb9919a 0x141c28584f90986) (w 0x13ec5dc88fc82ff 0x233405b814b1062 0xedc5e8414b8d3a 0x16425dcc6890772)) (q (w 0x2ffe4188bf989f6 0xedc54088fd1772 0x72c06487209807 0x23f45fc88310676) (w 0x300c3cc870b0d9a 0x141c284817d10a2 0x7045ff88fc9807 0x1e6438e81a7038e)))))))) (q (q (q (q (q (q (q (w 0x21bc08c856909b6 0x5ac1dc83b71806 0xe0c34485070a12 0xc345fa8b569807) (w 0x22dc44f8ad3098e 0xc6416f821715a7 0x1e643a98b57863a 0x20c4087833b17a2)) (q (w 0xe0c60188f502fe 0x142c21183b9076e 0x2b4a5fac6890a0e 0x2b4e330833d066e) (w 0x31c4088b15116d 0x2ff42ac815512d6 0xecc5fd84f511fa 0x21bc0be818310a2))) (q (q (w 0x1c2c5698b57071e 0x43c5e887990ea6 0x24241db817f1062 0x141c28584230772) (w 0x24145fa88e10d12 0x22da0bfc6610d16 0x12cc487867b06c6 0xed41dc80c90ff2)) (q (w 0xd8445b418391c2 0x5f4437838f143e 0x1d4c4cf818310a2 0x23845dc87990f22) (w 0x19cc2958b008307 0x22dc55388508847 0x2854487836306d2 0x23f44fd8791133e)))) (q (q (q (w 0x23d40c1883117f2 0x24145fa88e102fe 0x23e40a586610d16 0x23341dc83b7016e) (w 0xc0205bc5070a12 0x6dc567414b937a 0x60e37786f482ff 0xee406784b30f1a)) (q (w 0x2f4447c450b876a 0x2b3e2458592943f 0x2e3a569caf50f31 0x2b4c26d4af587ae) (w 0xeca569c3b9076e 0x11fc5abc00d000e 0x2fd64848441171f 0x26525fec0fd02bd))) (q (q (w 0x30163c18c038d4a 0x822603c0d50601 0x5e44284c098512 0xeec1db8ad09817) (w 0x13b6276873a95a3 0x252a39dc485171d 0xd7c5258187057e 0x2e3e484834d06c2)) (q (w 0xeca606c1990f81 0x1e62078c0af01e2 0x302c437485390a6 0x303e37783009817) (w 0x2f5c2ba844315e9 0x62407885910b2e 0x199435e834d0316 0x242427a853b17f6))))) (q (q (q (q (w 0x156c56940f18766 0x1b3447e44438232 0x2a02078c0f115a7 0x12b447c878312aa) (w 0xed41dc83b709e6 0x142e33d850a95eb 0x165c2ba8485000d 0x142c41884fb17f2)) (q (w 0x6242a1836f116e 0x62e484834d0316 0x23f25facbf50b29 0x3c447a84e70316) (w 0x23841d980b7119a 0x1bbc3dd40f186d2 0x304632f84c48317 0x3c605b80f10f81))) (q (q (w 0x304e270846509c5 0x135a60ac4fb02c5 0x305e1dc83b70d12 0x306634684eb09c1) (w 0x71e0e381d31815 0x23d2221c6890885 0x13ec27a88311576 0x1cfc1804c0b876e)) (q (w 0x165a60ec9951837 0x13bc4d44c1f89f6 0x30862a28b9c9353 0xb7c08383370639) (w 0x309627c869c9847 0x57c16782bf00e9 0x26b40c383950762 0xd34484836906ce)))) (q (q (q (w 0x58c27d8ad280eb 0xc02613c0b3015e 0xee433d80d5138e 0x309c47049c7876a) (w 0x61c4d48ad2984f 0x1d46134c298d1a 0x1d605980af000a 0x1bd40d3871b0e8d)) (q (w 0x22dc1c081070382 0x30a40bc836f10de 0x11940068c2111ea 0x242427084e30aa2) (w 0x2cc05c80af02d6 0x22da232c68d069a 0x1432285c36f0a16 0x2144064814d0a42))) (q (q (w 0x23f447a81c70a16 0xed423284ef09d6 0x2aec42841c782d6 0x1bbc37a88b706de) (w 0xcec1db8bb90f32 0x2b4c605822a88cb 0x119447a833b10a2 0x13d422188fc8a17)) (q (w 0x21bc26183810382 0x23d42858179033a 0x5ac0e388f908ca 0x29f20b5c0b9015e) (w 0x1a241dc83b7039a 0x13d4115419d821e 0x19ec4ea8790838f 0x23f40e388f51772)))))) (q (q (q (q (q (w 0x31c19b83b5033a 0x71e29089c6833b 0x306461085790019 0x26a447e81c711ea) (w 0xcdc0ce88f90d1a 0x21440c388b705be 0x5ac470836906c6 0x2cc1a680751062)) (q (w 0x242407880af0172 0x131203ac0b7119a 0x130a05cc4c3088e 0x4ec48740f196d2) (w 0x5ae03781688277 0x2b4209dc0750275 0x1cea0c3c6870bc6 0x2cc60a419d9212))) (q (q (w 0xeca059c967015e 0x6b460a80af166e 0x103a057c4fb0166 0x2fd45fc40b394c2) (w 0xec2057c0af09f6 0x2dc05741ad86f2 0x289451c40af8276 0x240456881c78f8a)) (q (w 0xedc2fb85f1113e 0x2382115c683076a 0x1b2c45b889f171e 0x1ccc3cd82df15a2) (w 0x134433987910f2a 0x13bc27a88f911ea 0xee41db822b0d42 0x154435286830776)))) (q (q (q (w 0xece57d89048457 0x2b945d9422b8456 0x2f443398791133e 0x13bc27a88f911ea) (w 0x912221c3b9076e 0x241444f8ad100c6 0x110c3508ae30bee 0x67411583b5076e)) (q (w 0x4ec05788310d06 0x233403a890f016e 0x110e08784da8457 0xee41db84ef143d) (w 0xee41db844288cb 0x142e1c78c228887 0x110c47c857310de 0x196439a8a0d0ea6))) (q (q (w 0xeec1dc82df0cea 0x110e2a886a50d06 0x24142f18b8f113d 0x22dc36588e115f6) (w 0x2b9458044438886 0x13d40ce88f50ce6 0x1e444cf85dd0d42 0x13d435044438886)) (q (w 0x110c23286a08a1b 0x2334341822b0bba 0x4ec03a890f016e 0x264a03ac0af1062) (w 0x23e447a8bb9019e 0xed41dc84ef09ea 0x137402484e0815f 0x4ee2fb889e816f))))) (q (q (q (q (w 0x26c42798a491061 0x227c56887c5144a 0x8ae2ee83b5076e 0x8aa221c36f10a1) (w 0x23342f589050bee 0x1196346869a8457 0x2da39dc67b116d 0x259e346849b09d6)) (q (w 0x11924d4c71b0ea1 0x13bc34c422b8456 0x18442da49c78d1a 0x2334341822a943f) (w 0x13ec05788308457 0x29f633986c911fa 0x1c642f785e90415 0xb7405e869b061a))) (q (q (w 0x1e444cf87330966 0xee427d88311772 0x1a2c34483bb076a 0x29f445b86730d4a) (w 0x13f428f8af494fb 0x23e43398a7d11fa 0x1a2c5d74a7d91ea 0x3242214ad391f2)) (q (w 0xee405788b70966 0x1e444cf890f076a 0x23f427d88311772 0x19dc4c28900815f) (w 0x23d453e8ad3015e 0x23f2221c8f90d16 0x1a2c22184f5175e 0x33c259444391f2)))) (q (q (q (w 0x29f61da83b90cf6 0x1d457180030885 0x2402221c8cd0456 0xc340f282030fc2) (w 0x2f42fb869b0cc2 0xed41dc86730966 0x1e6c0c3889f021e 0x267c53e88b70f2a)) (q (w 0x13d447a8bb90f22 0x2e9a569c4fb1062 0x80c34d866106de 0x2bc33b89010bea) (w 0x22dc44f8ad3121e 0x267c3cd8a7d030e 0x20c45dc87910f2a 0x2427a84fb11ea))) (q (q (w 0x1a825b4c8fd0006 0x15442c74b8f8be2 0x102c50c851108e2 0x267c5128a0d095a) (w 0x227c56887bf0f8a 0xedc33b86a10bee 0x177c34483b50772 0x1f02568cb8f1202)) (q (w 0x2f8c29d897101e6 0x1a8429d80090b3a 0x23f45b48ad111ea 0x184430b83da81e7) (w 0x303429d897117ae 0xc004853b0b3a 0x1f0648288fd16d2 0x2a07dc19901f5))))))) (q (q (q (q (q (w 0x165c2848461090a 0x15445ff41998b22 0x14261db8a191772 0x20c444f806902d1) (w 0x267c3cd8a7d030e 0x3ec28487910f2a 0x23f45b480030012 0x3ee07988b711ea)) (q (w 0x3542ba8a9f0649 0x21440058097069e 0x150c29f81850312 0x19ec07d85110a0e) (w 0x3cc45b87c111ea 0x23f448280091212 0x227c034816681e7 0x305c0c3883101fa))) (q (q (w 0x1e0c4aa89cf1772 0x2da425486731766 0x142602f815881f7 0x6143e0c5750fd5) (w 0x23d429c853d0016 0x2424288850701f6 0x3ee47e8b690012 0x243c07d89090331)) (q (w 0x24145b488fd01e6 0x1d4115844311f2 0xedc4fd40f3919a 0x28344fd40fb8772) (w 0xee41db81870f8a 0x204416b863a830b 0x1714238847b0c3e 0xeec1da83b70816)))) (q (q (q (w 0x173410782628333 0xb5c033863b0c3e 0xedc238847b1022 0x1e543cd82c10776) (w 0x139a283c68901f6 0xd3413b44e785aa 0x98c132822703fe 0x139c2ef89011212)) (q (w 0x664283840d009a 0x1e54530879b0582 0xedc0c2889f01f6 0x23e43448075076a) (w 0x110c48288cd0456 0x3a44db407581e6 0x69c4d4831c81e7 0x61616f873281f7))) (q (q (w 0x672115c2a50c65 0x2c5ab419d8016 0xb0c58b825c869b 0x11fc484819c8887) (w 0x136a273c441033b 0x15d447c886f0232 0x15441dc83b70486 0xd36484834c8a0f)) (q (w 0x139c1a685070b29 0x141e05e816089cf 0x173607e804d02c1 0xd32408c14b0965) (w 0x108a4b8c56d0ae2 0x23e433e84d11316 0x243c4288ad70d3a 0x14e429f854111ea))))) (q (q (w 0x16542a883b9076e 0x4ec35049a98b2e 0x17ac0c389048277 0x165c2b784e6936f) (w 0x23e44a4886f0b2a 0x1f143cd8a0d15ae 0x17dc44f8187042e 0x2b8c48286870d42)) (w 0x139e4d488cd076e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372529668),(3,1053962173398220933),(5,1053962173398220935),(6,1053962173398220947),(7,702641815212294172),(12,15099961385),(14,11274756136),(28,128450951049373550557331463),(30,118757524668551),(33,103670001240437170641600541),(54,7084310912915574169664),(58,12215083075),(60,3166850113202627131669032778891504861430579217),(62,15101239479),(69,11275124776),(70,12101532530699741241361),(71,14462598659849064669190),(76,68010157743384189075587206),(78,860283745827127432),(85,130869245464505973024653331),(87,537303458030340111309939957815),(88,287234733948715500241504845860),(89,1914087020935282696),(90,9076856547839504171159),(91,9076798002144061571207),(92,972894631594926228),(98,2353026940507877405000005461770260),(110,1703885830509216145507382959587332),(114,103367511432038389324898335),(120,623989487689483388551901184148),(121,9335025395928627650713),(125,19608019637851744244579809760379093014),(128,93696104730989123407650835),(136,1013428677844271263),(142,118476722705714804257079302),(157,14496063528),(159,139103322153156),(160,9335065928323327918233),(163,74356907868130567932797063),(164,19608465954859358163297829275612422164),(165,12581201906616571936788),(166,12544222866020157857817),(167,2015337),(178,3547457),(181,972870438513442949),(189,8191210155471250104470),(191,19275672131033363205785930285594124308),(192,29319587378422851043532808),(193,1950105371587026969),(194,1032478869355459468289500438581),(195,1612345295944212521),(197,2924853),(198,9297978755151536250903),(199,19608161693956502602497815978887585814),(200,240186059803931909357631078412),(202,106115154436246),(204,7261914796897002289860793294659651),(206,1013429776953212995),(208,123709554417757),(214,12953452607),(227,13245217146973293191193),(248,70427197824966591354544276),(250,16510623959),(252,10773132750418941878276),(253,28317776298905680239081928889019472716925268705284),(254,6863004042621361627236),(269,93695551342177711003418671),(271,10846928735012546469894),(272,10847144907794660253702),(273,10847144912193109417990),(277,1062977069368352943),(280,1544791851490902024),(281,609136625549358428175966994566),(288,128655813959861),(289,123709555400911),(290,1616849445528829960),(291,9335115476717939490980),(292,8486322015906839584791),(293,1135032458745126981),(295,1531279404817883156),(308,14499618255385133416482),(317,609136020532996765652402487430),(322,130857454665901),(337,8191210148874180280465),(344,71937838568131166416920721),(348,74357571847317936231596180),(350,262462633281657466569179283472),(352,1914157942656491575),(359,1053948428160475281),(360,128655813984433),(374,76170776109298042581254292),(378,12138480064792407605268),(381,1108016365787996386),(382,1387139475112755220),(387,972864940955279495),(388,1031423832416747653),(396,11437260579666835849238),(400,6715326459403781218327),(401,103065206253218178899132484),(402,35062649212482430412439572),(403,104465886920854),(407,1107989974220185750),(420,15790962400338735677466),(422,119860593524803),(424,1900727),(426,1053948426348372113),(428,128655008579741),(442,1031423831812767891),(443,138550546129052),(453,131407076245678),(458,1053948428495978655),(461,7674638264415529607304),(464,67102467358087024028598414),(465,1108016912255041711),(468,695753736548054181999693578248),(473,835651),(478,108311694327940),(479,109411205955716),(480,116008275722372),(481,124804368744580),(492,116561924366468),(493,125358017388676),(502,15053002578593220976646),(504,1107994922022486151),(505,117661570228358),(506,126457663250566),(507,126458200121478),(526,15053020595190753755202),(528,112709740839044),(529,1531292598487506973),(531,113809252466820),(534,120406322233476),(536,1837524729771876418),(545,1044941228167471268),(550,1107986125795221654),(555,108203214755541699263078479),(558,67405731727066671241920652),(562,1900759),(582,71939794175231499481743504),(593,118211661054084),(594,29319587378422851043532822),(595,619044376919506660841263349906),(599,1531274456545656852),(603,15089914065743839068194),(607,8412530547011919970436),(617,1540282755446259734),(620,232759024105024499357919133704),(623,999917878962077846),(626,93091568007182266614915097),(627,1013428677374296131),(630,990910129816936596),(641,1531279404817883218),(643,972861642218995733),(644,10330428900450345598993),(645,11437512780696078508057),(646,15571099861),(657,7261949424761318277202483706642470),(682,14610298741271156064322),(686,15385107021765288689684),(690,1139516820811071540),(693,123706333118504),(701,129757876101316),(718,1139531666702401749),(720,15436906723),(742,972861642083852297),(743,1135037413527748780),(744,9076770979996407218326),(775,1639378441399271468),(781,9335097462319832473764),(782,104465887043734),(786,1648378493358686254),(790,15571017941),(803,12618036868861838139414),(812,129359564235807841105625138),(819,139104060407987),(847,135255501217945),(873,14351864145614343290884),(874,11437233557518174904345),(875,14499438098204019703812),(876,128105319268406),(877,14647012050793696116740),(878,14352044302795457003554),(879,14942159955973048942596),(880,15089733908562725355524),(881,9924825742699498405954),(882,14352044320389790793794),(883,1878091758081318932),(884,15571026135),(885,31133308234806516242522134),(886,3514653),(887,3547445),(888,124825944559043676800860182),(889,14499618272979467206722),(890,1387155418165714969),(891,3350797),(892,108202919607636520111366185),(893,14794766178158820032578),(895,108203214755541699262603271),(896,689132662241525788),(900,3514649),(901,3547417),(904,104465887043719),(905,108203214782563847118823462),(906,9297848145814540156980),(907,3547421),(908,99517749108884),(909,3514655),(910,3547423),(912,84628017358724685541613588),(914,3252519),(918,10957658747847871692832),(919,128655813886109),(920,3547433),(921,126035018231867610875183154),(922,130568490055422470280331314),(923,11363577185613537116185),(924,2941269),(925,98963898933315),(926,12433582936723997425730),(928,2531609),(929,1860043277731553318),(932,17614360195764927671581866039235985412),(933,8302039248048467902494),(937,3547447),(938,1013431976647655581),(939,3318097),(940,80273342496803),(942,35062427851553545898213396),(943,9335160515460509114518),(944,80273342496875),(945,12101532540045589946385),(948,16510623897),(949,287233524321834030322677874696),(951,756685010740740136),(952,1026900988382969956),(953,14610298737421724516418),(954,954843394345042004),(955,1612345298226176038),(956,864771401797632064),(957,1639378441399271473),(959,1134987379439861884),(962,2542497314087175180741930169586681014953115670),(963,126034354072493372568150057),(965,37782658488111102899331101),(967,954848893111279751),(969,1139541562441203888),(971,2109625640725028670359478737354774),(973,3481959),(974,130857722839121),(978,963850593599782998),(981,819735405523927094),(983,1035908187637710950),(985,12953567281),(986,309520072470535032053786943510),(987,9076838516396282732703),(990,1540287703718486098),(992,123709555335327),(993,11437274090465718059046),(1002,684627416702812184),(1003,1008886589873487968),(1004,841868142127126952721036771348),(1005,810728206269186100),(1006,1013430327178879133),(1007,657604719426961424),(1008,287233222680697463269503565846),(1009,59156893081821415007425470384019152916),(1010,13134536697924198768681),(1011,881448370804924729786653646889),(1012,2150098842092411620113824656441348),(1013,123709958062287),(1014,3434472669205577001092828310400240412090597382),(1015,130853695758417),(1017,12544240884268098887705),(1018,3383679),(1019,1540287703248265241),(1020,12544348966810663755796),(1032,287227781813447338299469742100),(1033,68916741526723105849024660),(1049,84626873647068672082255894),(1065,103669742742809814099181590),(1092,626466878999079603339101806748),(1104,1035923583082487959),(1116,1035926876180766772),(1127,8052963399303364416781961557884932),(1137,815249400431542405),(1147,1013431976714764495),(1149,959382732328190084),(1151,287228385538433338920390615060),(1153,15973802213),(1155,93393799696301145501483044),(1157,106115154444463),(1158,7084369471805827055673),(1160,1139539361538695313),(1188,15643230826159879274527),(1189,1053948427489345695),(1190,12618104422856248696854),(1191,3416421),(1192,29319661174406345270697992),(1193,3136194219649335025689),(1194,3383639),(1195,2810185),(1196,31133308234813112372609032),(1197,3383607),(1198,2547993),(1199,2393477854722759352341153754300436),(1200,292179541232660548004851425302),(1201,2941225),(1202,990909030103941189),(1203,122060220833927),(1204,2810137),(1205,2393557092255444856382902600122385),(1206,12654988881261941260308),(1207,1540282755446104086),(1208,1013432526134935619),(1209,93694961032856553415680031),(1210,12544308438262644121620),(1211,2398324448454548594696),(1212,139103925969079),(1213,12617964806318856790047),(1214,11363568183911840456729),(1215,945894392933638166542572634174),(1216,1067452076055625780),(1217,16980418780),(1218,16510673125),(1219,108203214782563847118823494),(1220,274853821881965740856030101538),(1221,2810197),(1222,2924887),(1223,1892581),(1224,12654903335411828523040),(1225,12654988898856275050516),(1226,124826092412252981700476978),(1227,123709823844447),(1228,2941271),(1229,2548021),(1230,107598678058756989319151652),(1231,3416405),(1232,1049444273005002792),(1233,1139538264443338948),(1234,12581242475301330321500),(1235,2352987320683521518249789710565388),(1237,8633945523490613739689),(1238,139103925969070),(1239,2150158270771006118241827568320546),(1240,1769687),(1241,1769655),(1242,2015461),(1243,1612416764200017961),(1244,3416373),(1245,10367606128570307854356),(1246,2793781),(1247,2352969988615760595349256127414292),(1248,210474592166866704871337525268),(1249,2924885),(1250,2353017036080758018233946767392788),(1251,15571099863),(1252,3514709),(1253,210474592166826171374978236436),(1254,8302007728899599098006),(1255,3383655),(1256,2941285),(1257,9335065933273479381197),(1258,126034796722293547559460884),(1259,14905446625006743552034),(1260,1769651),(1261,10330847735215691055112),(1262,12953567401),(1263,12544348966810663952413),(1264,3121509),(1265,15571149016),(1266,74357571806784438597238932),(1267,2531625),(1268,11363716812595349856276),(1269,302093036956018501051574894614),(1270,684626310949175305),(1271,2150145892881844370974053398265860),(1272,14610298719827390726178),(1273,139103925870766),(1274,1900775),(1275,11363716797751875772452),(1276,100617461989524),(1277,1540284404713799750),(1278,1860039978257104966),(1279,2793801),(1280,1139531116677685405),(1281,93696104730989123407880230),(1282,1396151622304178214),(1283,139103925813405),(1284,128655344124069),(1285,37480722203628425615786021),(1286,3514711),(1287,2810167),(1288,732891939054749636707565772838),(1289,12544222866021097578525),(1290,1531292599292960835),(1291,1026926273861558336),(1292,12617996332616766767159),(1293,227806659411186194648897060872),(1294,1400671166997774358),(1295,1139538264443338916),(1296,103669742715787666243502102),(1297,28412966809694825110355993),(1298,3514697),(1299,15975132587005468377096),(1300,1053948427489239197),(1301,3813588059840100953665745196412325225381961732),(1302,810733700538114069),(1303,7969952822021810364549),(1304,15347943288499343622152),(1305,130857723297873),(1306,76171108339870595208839340),(1307,1112507869511753861),(1308,12101519014403300991001),(1309,130857454403665),(1310,84626873593025476285349905),(1311,117658348167263),(1312,1026919676791791668),(1313,1026920776303419446),(1314,8634116660276118233255),(1315,1108008667998486680),(1316,12101532525202183102489),(1317,128655813943470),(1318,75566055071195379098968221),(1319,10330793705214771929108),(1320,11400340056725499576328),(1321,2924873),(1322,2924841),(1323,864791196093325337),(1324,93090424309049696622772249),(1325,16510542037),(1326,105565196656692),(1327,1108008667997995093),(1328,3481929),(1329,12138209819673881657352),(1330,92368640614409),(1331,93694038668630719277031449),(1332,105564391350312),(1333,864776896871931929),(1334,1761493),(1335,2793753),(1336,102762974748764479068676164),(1337,6896643234174050055772321172045844),(1338,2810165),(1339,3481897),(1340,2433305),(1341,10367601642015057035286),(1342,1531270607046877209),(1343,215427259092119380839597547540),(1344,1540284404713824326),(1345,215426352397754669868924583958),(1346,138551351017569),(1347,130869356172006858332340249),(1348,11363577186163292921881),(1349,84626873656080819340648455),(1350,864791195288018969),(1351,574472489769213077312093102117),(1352,84931318724783519685705748),(1353,2352898179328105678217057820377096),(1354,116561118240852),(1355,8560320698775009263749),(1356,138550679707702),(1357,138552692973652),(1358,89464237146016167200342024),(1359,999903581552361495),(1360,963862685744357416),(1361,869295344537821334),(1362,119988322814686348131360772),(1363,3579060210201176481821),(1364,255046176052530008154142220296),(1365,12544240880419607183380),(1366,1107986125592780823),(1367,2548009),(1368,936841641494454414),(1369,1477256001304002630),(1370,215426352397781691466688806934),(1371,11474397262193998839828),(1372,990910679572709445),(1373,215427259092159913787543232537),(1374,10920940896786848227363),(1375,93696104730989123407626259),(1376,26297162157928486757777439),(1377,10957618198956470337544),(1378,89464347826477860678582297),(1379,9076667379610442522774),(1380,15571099801),(1381,102767107247278954608328724),(1382,1049433282452955268),(1383,123709958094993),(1385,68010083803257465131786295),(1386,1022574139820154865835366203414),(1387,1843415),(1388,1053948428428943505),(1389,6715317451105014849557),(1390,102763306875727298473205780),(1391,12544348967910376710169),(1392,981897982156210240),(1393,1892568),(1394,123709957996637),(1395,99135754586077220890288153),(1396,15503990937),(1397,1607842246274088968),(1398,17613853160286055090968586459025743899),(1399,767558489734897463723628347399),(1400,10330428905398617710614),(1401,74357571851821535859196070),(1402,65589870940251077114241091),(1403,16510623957),(1404,2015463),(1405,231),(1406,127008962560166),(1407,963857191877664901),(1408,1531287651155091523),(1409,12953567405),(1410,1535784652907249672),(1411,2352969988615760482746069625782280),(1412,129756332163183),(1413,123707943731264),(1414,1747464832456163372),(1415,130870057112246264401264648),(1416,108203214755541698256355366),(1417,9076811514592278274246),(1418,1053948427824783505),(1420,12953444519),(1421,106115020210300),(1422,37480722203628425615786028),(1423,13245293717513747087382),(1424,1477236207611355161),(1425,13134604256868827963428),(1426,3481957),(1427,972877037260972165),(1428,108203214755541697383784486),(1429,10920940896786378416136),(1430,1135013221117165596),(1431,1053948427959140509),(1432,128655813959837),(1433,309520072655056519838460051476),(1434,106115019800604),(1435,118757524684933),(1436,1013402285403193384),(1437,70730462464188607576211593),(1438,309521885896220999690804895785),(1439,107598678076773038438522948),(1440,9076843046387409543207),(1441,7969952822025031950489),(1442,292188911588520833979833827348),(1443,124806717800596),(1444,89464347826474012186542105),(1445,881448370657337264750505599044),(1446,129756332302511),(1447,15100993689),(1448,257522661221316971963724644374),(1449,139104999932013),(1450,12101532530699875459097),(1452,10330428905398617710612),(1453,13134644787616005505101),(1454,8634103167071704154212),(1455,76170185763930494244798588),(1456,2109509262572796317218077564633096),(1457,8117535783463230546077),(1458,13134604256868827963460),(1459,767558489734897463723427094553),(1461,127557308907629),(1462,122105418783587037975224354),(1463,9076843046387410460847),(1464,981902380337037398),(1465,886400735277397600362400391175),(1466,12544308438262912557124),(1467,1265568675265019912),(1468,12101532542244747280389),(1469,19275915564526235909572324747032952840),(1470,732891939128536614101445804040),(1471,881448370657337264747552546852),(1472,999917878961684551),(1473,16926990787607296603267080),(1474,8412688192243149996164),(1475,9076843046385531347110),(1476,68915449876284992429301785),(1477,138551350796352),(1478,70730204155725630730969234),(1479,1876184),(1480,105565330874422),(1481,2941239),(1482,108505446021268330798006310),(1483,153521491862174761383691993096),(1484,2109531549725297279084583350173704),(1485,287233524912066782588207128584),(1486,120960709206164),(1487,15385107033861393260612),(1488,10957618198956470353928),(1489,2109509262572796326225276819390472),(1490,11437661403332273954854),(1492,138553766740065),(1493,9297978721614351212598),(1494,126034796825896133218549828),(1496,936844940431990924),(1498,7895918079571503816727),(1499,93997819650028871591690248),(1500,1540278905813262361),(1501,130307430326404),(1502,13171497736768634634308),(1503,231979223474086450316355096171151171724534633090662404),(1504,180326886932547),(1505,9076653868811560542377),(1506,16510541977),(1507,1761433),(1508,2393596711475411674350242536931350),(1509,129755325522001),(1510,104465885880343),(1511,11437512784544570728483),(1512,103367511400510442147602457),(1513,250090185208449167015960354838),(1514,103669742931986839857840166),(1516,139105000005852),(1517,524940984517692547101650657412),(1518,534854176681308411147693768848),(1519,128104379744296),(1520,138549739921448),(1522,334869421927225039589332427414288890257478),(1523,1139516819871531048),(1524,129754184147025),(1525,7707625167042290613445145177653268),(1526,35062317171089103640510484),(1527,287233524912201906522698317844),(1528,3800484189481279455252),(1529,1477304386861948953),(1531,93696104744499922289967126),(1533,990910679573217413),(1534,84122572750871),(1536,123709958094929),(1537,124826203092717423957786674),(1538,103065538339654098813075506),(1539,93091568137788305277599773),(1540,1067452079008948356),(1543,15975402816179129434132),(1544,1112507869512106132),(1545,9076770979996205965462),(1546,123705327009940),(1548,999917329072144534),(1549,15200639565083328266260),(1550,2474746160557239841455093315944468),(1551,123709823778969),(1554,16510525593)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2677568,get4 s2677568 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2677568 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x61c3df899f0845 0x14bc29988f510a2 0x197c345850f120a 0x1a7403a88cd0cb6) (w 0x672211c4e7033a 0x67203ac0750a1e 0x196c32f80750a62 0x139c211890f0d3a)) (q (w 0x1a2c4db869880eb 0x1e6c18c8217120a 0x136c3cc87950ea6 0x15bc4378119071e) (w 0x118447c834d0d12 0x6403a855112e2 0x139c46683b9076e 0x6762fb86a080eb))) (q (q (w 0x139c24280750275 0x243c56983b280eb 0x1d446684ef11f2 0x18f415289f28277) (w 0x2fcc30885f10c66 0x2bc33b89011212 0x29f445b813b0d5e 0x1e443ca899f14c2)) (q (w 0x23d4418868917a2 0x13bc27a84fb11f2 0xee41db857f00ea 0x15643de4075919a) (w 0x1f145068bc711f2 0x17ac44f8905136e 0x23341dc86a10bee 0x2e72057c07511fa)))) (q (q (q (w 0x16045e0413b81d2 0x1f143de8503144a 0x241448087890f2a 0x17ac2f882c1136e) (w 0x23f41dc869b0bba 0x1a2427c88f500ea 0x233405784f311f2 0xd362fb869a854b)) (q (w 0x1cea152c2a5113e 0x14442da8af50406 0x177c48089830c22 0x61c487889f0332) (w 0x267c530879b142a 0x24144fd87910f2a 0xa9432e868b0d2e 0x13e447c88f50d12))) (q (q (w 0xee41db80af09e6 0x2be03a88fd119a 0x12a4152c4fd0d41 0x16dc25e830c8767) (w 0x240425ec2030847 0x1a8448281990bbe 0x1a6c32e86610d16 0x1b344ee88e08333)) (q (w 0x1d4c16f831d06f2 0x66445b83370f32 0xb0426583b311ea 0x2ee43ca8a610f36) (w 0x43c344807511fa 0x6660578831119a 0xb0624480830145 0x238442886290e5d))))) (q (q (q (q (w 0x24040ec81cd1206 0x61c5908159120a 0x66444f8063067a 0x1e543858a610f36) (w 0x24245dc810f0f32 0x23f40578831119a 0x29bc0ab407580ea 0x1d423288f8830f)) (q (w 0x177412289b68333 0xed41db80630332 0x2be0578831119a 0x23e40ccc68d0699) (w 0x1d6057889f00ea 0x16ea057c1e504c9 0x18ac31a424583ca 0x139e07784ec8767))) (q (q (w 0x16ca276c4a109c1 0x30022c0c5b71812 0x1a3c4da46978aa2 0x2d4a428c0750e77) (w 0x25c62d388cd8a22 0x1a8c4d4c2f90e65 0x7944fc86bd116e 0x144405e890f0c12)) (q (w 0x12cc50a85a70b56 0x309447a86771602 0x1a3c1dd83b50772 0x1ec44fd879100ea) (w 0x1a141dc83b70f06 0x177c1dc83b713fa 0x26dc57c8904936f 0x214448080750d1e)))) (q (q (q (w 0x1d434a869c90a3 0x214642888f909e6 0x1d44288b4f11f9 0x26de29d84c090a3) (w 0x30924fec0ef0619 0xaec1d64a158d1e 0x80c06f830c95a3 0x88e392822295a7)) (q (w 0x1dd257ac96f063d 0x24740058007001a 0x37c07587749603 0x13841f784a2962f) (w 0x26aa1f7c69109be 0xb0c31a44a3857e 0x103a270ca070c52 0x1ddc1f18691847e))) (q (q (w 0x10ec280841c9357 0xe241c689ae8877 0x2d5e27a86989643 0x111c35e86ad1411) (w 0x16d4154802907b2 0x2bf430885d30b66 0x17ac3458b570b3e 0x213c1b788b48ba7)) (q (w 0x822504c0c9019e 0x16cc1438b698052 0x1af43318ba78b6a 0x177c4754baf8c22) (w 0xc3453082030822 0x295c48680bd0f2a 0xf8c0ac815309a6 0x43c0a1805f08f6)))))) (q (q (q (q (q (w 0x9825d9c1d71196 0x87a5dcc265053e 0x87e2e285c90532 0x18fe322863f0639) (w 0x191606180d70dc1 0x1c005800d0fa9 0xd3c0c44bc19082 0x1a244b7831c8313)) (q (w 0xd3e4aa895b021e 0x20ca5ebc34b04ed 0x1fa41804be3836e 0x6260c481b08fd3) (w 0x197c27c80e10989 0x2fd6341888497e7 0x222c506849117a1 0x13ec27a8751104e))) (q (q (w 0x224c44787c307c6 0x7840ef868b0d9a 0x225415c4bf98d12 0x2b5c4474bff8d1e) (w 0x8044408b891803 0x4e409987590612 0x4e617589f9111a 0x222c3f0c4910fc1)) (q (w 0x134a604c1dd15ee 0x302e1f187771332 0x30244478c0d8ab2 0x3f45ff4c0983be) (w 0x2ffe0ad8159017a 0x2254194822513e5 0x224a60bc68f05d6 0x30860ef85ef1816)))) (q (q (q (w 0x2232184c0eb0611 0x13d456b888b17a6 0x1b344474bd38d3a 0x211c0dd8bd31847) (w 0x219439d889106de 0x11341cf888701fa 0x27cc1bc868f072e 0x29e45ff4bd3912a)) (q (w 0x22041a280631656 0xd442ee8bd3182e 0x157c6054a79910e 0x4bc432888f111a) (w 0x3f40ef8127169e 0x209c0e58a7897ff 0x8b4423889317fe 0xd8c4f9836f110e))) (q (q (w 0x224417583290c3a 0x1a3c5e988950e76 0x187436588968c3b 0x18c1e58b9a94f3) (w 0x17a44408891068a 0x17225cdc5dd0bde 0x1a141f18b1f963e 0x19cc2488b9b1126)) (q (w 0x2bdc2ee888d1116 0x78c0ef835115ae 0x308c30e88970d1e 0x2e845954b9b81fa) (w 0x19c46044ba180c6 0x187444b868f1122 0x292c116889301fa 0x17745d04bd3912a))))) (q (q (q (q (w 0x18c1f189509743 0x6dc5d0869a92a3 0x81c3ac813110ca 0x3f4347813917a6) (w 0x221c1b08847008e 0x223a09cc9f91736 0x4e400c88658d92 0x1fe209cc61d112e)) (q (w 0x7843428491180a 0x26ca3fcc67303c6 0x22344328ba189de 0x1d6407a888b0ff2) (w 0x224c09c80bd015a 0xd845258847045a 0x221c30e8897112a 0x225457980471736))) (q (q (w 0x2e6c443868f05d6 0x292c1cb8bc28273 0x2e6c44381391102 0x4e634782eb112a) (w 0x22545258a79110d 0x4e63478139089a 0x1a3c34e84fb10c9 0x4e4413861d112e)) (q (w 0x1a141f185c88273 0x2d0a30ec1e303be 0xf2c445875989f2 0x1ccc2d5848f078a) (w 0x78c0ee81e1129e 0x219607a88e28ff3 0x77444ac3cb0b55 0x1740ad48e383c6)))) (q (q (q (w 0x7840ef87c294f3 0x2e6e2ee861c95e7 0x2244445867711c5 0x17742fb85f10282) (w 0x224c5cd87bf129e 0x223434e86a10d16 0x1345954141978e 0x2f0e1b188869737)) (q (w 0x22320a0c4fb0281 0x2b5c350869b17f2 0x2f4e1b188870676 0x209c09c88850bba) (w 0x2f4c4424bf98282 0x2f4e0a088270272 0x1a245ffc10f063d 0x1ca44ad8ad7111a))) (q (q (w 0x77c19e806304a2 0x4e444281dd03c2 0x30165fc8141104e 0x16ac44583c5027d) (w 0x28345e886430922 0xf8c3df87c5129e 0x224c44686870eee 0x17d42f78ad71122)) (q (w 0x2fe45e98c051102 0x7740ef8141104e 0x4fe09c888503c6 0x77c3458c0d1125) (w 0x1a6c2ac8c208283 0x108c27e4bd38282 0x1a6c350865d0cc2 0x2f4c44885f50406))))))) (q (q (q (q (q (q (w 0x4e444284cb021e 0x108e09f888f0286 0x108c5e9c1991119 0x2fe61018a1e8847) (w 0x1e543cd87771122 0x222c2ac83e31432 0x197434584f91126 0x22342fb869b0d42)) (q (w 0x77c2118827178e 0x4fc4478139110a 0x43c27c88268847 0x283454084d31116) (w 0x178c1f1861d0f8a 0x1a2c44688930ab2 0x3016350869b0d1a 0x4fc4478139110a))) (q (q (w 0x224a604c4231102 0x1d3c3cd85eb0c3a 0x2f0a606cc090bba 0x4e44428c0d15e6) (w 0x303419c8bc2981b 0x108c4408139110a 0xcf42f88b889787 0x4e44428bc7104e)) (q (w 0x108c440813f111e 0x4fe5e1888d1812 0x2fd2211c64309a9 0x11241ec4bc38272) (w 0x4fc364889697eb 0x1e445e84c019802 0x1a9433984910e66 0x1a8441384f51116)))) (q (q (q (w 0x22140f181e11592 0x2f0c09f88970272 0x223457d889307c6 0xde43d94c099802) (w 0x1d4c3988bcf157a 0x187444087c70032 0x224c60485dd0bee 0x2f0c09c888515f6)) (q (w 0x221a3d9cc01111a 0x4fc44b87b30d96 0x19cc24887328f67 0x2f3a604c1e303c2) (w 0x267c4ba4c0d835a 0x2af4339851f0e56 0x13e405e82b31116 0x225c0b3815f181a))) (q (q (w 0x17743d9888f027e 0xc7c087882701fa 0x22140f081df1786 0x2e6c600888d0272) (w 0x18743e387530e62 0x300444685eb1126 0x1a943fc4b9b8bba 0x224430e86710f7e)) (q (w 0x225c2f585f11126 0x30044468bc3027e 0x2e6c19e88270bba 0x221a3fcc139110a) (w 0x223c3fc8b9b8d9a 0x17dc44047f98f66 0x27f23fcc7f9181b 0x224260bc69f0cc2))))) (q (q (q (q (w 0x43c27e8141097a 0x1a84600888d0286 0x220434d86610cba 0x1fe43d9888f180a) (w 0x28620a0c139110a 0x13e44458c090f22 0x15641f18141104e 0x1a8434588930d4a)) (q (w 0x225c09c88850d36 0x223c3fc8bc3027e 0x4e6600888d0f66 0x56a09fc229170d) (w 0x2f418241418392 0x220c33a81dd03c2 0x177435044bd8272 0x1fe62f888908f67))) (q (q (w 0xf143d986a10b56 0x78c0ee84f9098a 0x253c09c88830cea 0x123c44589b9097a) (w 0x4e444186750e66 0xbfa247c1e103c6 0x220c33a89b903ba 0x220225ec1e10272)) (q (w 0x2e1e1a187b3869a 0x1a3c09c8883097a 0x2d2225ec48f104e 0x1ecc5a4c1dd03be) (w 0x29dc30e88930d16 0x43c18f874f0f36 0x77c09c8883066e 0x143444747b383c2)))) (q (q (q (w 0x22143d985dd0d92 0x222c2478827097a 0x2bec449448f8d4a 0x12f624787bf0c3a) (w 0x7840ef833717fd 0x22123d9c1391106 0x123c3a687b306a2 0x1a82247c4bd0bba)) (q (w 0x123c4138bc389f2 0x123e44584bd0bba 0x12f63648ac9111d 0x224c3bb89d111c5) (w 0x77c2f885eb1122 0x19d425e8bff8bba 0x12f624781391106 0x77439b899b0f65))) (q (q (w 0x123c4cdc1391106 0x2a22600c4bd104e 0x4e4441873f170e 0x19d40f181e11806) (w 0x209c09c88830922 0x2214347848f097a 0x1bbc17f448f9802 0x220c33d8bfe897b)) (q (w 0xda44234b878272 0x13ec44783e3154e 0x1a6c350868b1126 0x225c09c8883170e) (w 0x123e4cd8827091e 0x19ec27d8bff0d41 0x266c41381391106 0x223c2478b9a908f)))))) (q (q (q (q (q (w 0x2ffc34d448f908e 0x1a3c09c88830cf6 0x222a247c48f110a 0x288a423c48f0a1a) (w 0x209c2ac889787c6 0x1a2c27c88851126 0x77c34d86a10d1e 0x123c44581391106)) (q (w 0x15ea423c847111e 0x2f455c488f8976 0x123c612888a9337 0x12f43e34ab98d1e) (w 0x224444986790eee 0x7840ef85f50bde 0x211c09c888303ba 0x2e6e33c82fe970f))) (q (q (w 0x187444985e91122 0x1cac39489b9139e 0x7845c388811692 0x177409c888303ba) (w 0x187655c8827108e 0x209c30e83431819 0x211c09c88831572 0x220c19a8c0c8c3b)) (q (w 0x304461248938272 0x22144498b869573 0x141a5a4c8470c3a 0x2cac18180fd009a) (w 0x1d4c39886ef063e 0x220c0ee81e103be 0x221444985dd0272 0x2d2444088470c3a)))) (q (q (q (w 0x77e247888b09f2 0x123c445865f1849 0x2bcc1d888868a0f 0x2f3c55e83790566) (w 0x1cfc3a2895b14ee 0x141c26280bd0606 0x77c3dd85ab078a 0x78c0ee81e109f2)) (q (w 0x2204247888b1126 0x177430e88851692 0x4e44418679108e 0x1d344dc82fe83bf) (w 0x19e40ef88270f66 0x4e444181dd03c2 0x211c30e88851126 0x165a0eec8470ff2))) (q (q (w 0x1cca0efc59108c2 0x1a040ee41e18d4e 0x78e2f288e283bb 0x209a230c1dd17a5) (w 0x29b4445448f978e 0x774232888c8a0f 0x220c1a18a888c3b 0x1eec377848f0272)) (q (w 0x18742f8889103c6 0x223409c88830cf6 0x141c230888103ba 0xe2a09cc1dd111a) (w 0x77631a863d08c6 0x18f20f1c02907b1 0x1722230c617090a 0x122c2ca448f9702))))) (q (q (q (q (w 0x187624285968a0f 0x214441847b38a7e 0xeee1dd84308ff3 0x1fe2218c49b1831) (w 0x3bc58b482794fa 0xbee34582fa9063 0x51a3dbc6930f6d 0x17e421d41478d2a)) (q (w 0x4fe2f6813e8877 0x1f9a2cec5350b39 0xcf454547e78cf2 0x21463448bd0908f) (w 0x2b9a440c67b13a9 0x11fc59d48838bca 0x221e3208b32910b 0x1f8a445c68515a9))) (q (q (w 0x17845bd47e38cf2 0x22463448af4911b 0x176a270c5ed09c1 0x2b4a2ebc5d70cba) (w 0x178437c45db85de 0x1be633b87e08bdb 0x10723f0c5f1175d 0x16aa449c5130a3a)) (q (w 0x238e2cd81ed0cf2 0x27b24eac00d1719 0x26a425949ed80c6 0x12f616f84bc94fb) (w 0x12f43dd83fd0b55 0x17842e482510cf2 0x12f62cd8687042e 0xc0a544c3bb1329)))) (q (q (q (w 0x2c142564a8b83ee 0x2b4e24883cb157b 0x144425889bd05f9 0x19844094ad58d7a) (w 0x1a742fb85f115cf 0x2bce47484fb0d42 0x20ba57ac543109d 0x282605e8af31412)) (q (w 0x183c23e87570f99 0x16ac2d3843703d2 0x298459281c91106 0x1fcc03187891436) (w 0x1ce43bb47578cee 0x239c10b89750e73 0x20bc5a78bc71196 0x15fc00c8a090eae))) (q (q (w 0x107c21484510a96 0x17741b7884f0d5e 0x23b42cd85f7113a 0x239433b8a170bd6) (w 0x1d5e28885f111d6 0x2c943e6c9ab0b55 0x1e0c3c489cf14c2 0x19dc2cd84910a06)) (q (w 0x1d8c03f819095e7 0x14fc0b988e914d6 0x1f3c57086d30dee 0x2c7430784ff0f92) (w 0x114c1f381ef03d2 0x28e42d585a7086e 0x1e245308b251106 0x2f1c41787f30192)))))))) (q (q (q (q (q (q (q (w 0x14443ab8af311ce 0xdbc42786af11c2 0x166c2fb889d0bba 0x19dc50b85eb11da) (w 0x4e42f888eb11ca 0x1b74174865882e7 0x27cc369828f0cfe 0x27bc35e87c90d46)) (q (w 0x7bc0f486090c1e 0x169c21b845307ce 0x2c944418a390b56 0x1fcc3c489c914c2) (w 0x2bcc4738bc7105e 0x1abc47088ef11e2 0x64609c86770b36 0xf8433f86210b89))) (q (q (w 0x16ac2d381e9163a 0x1abc4708b250f36 0x124458542e98b36 0x282417487891596) (w 0x1464290852911d2 0x285c33b81730322 0x17741b7884f11ca 0x17ac47685f7113a)) (q (w 0x239a0b9c5f111d6 0x11c4208419194da 0x1544512858f05d3 0x43c3bb86eb0f8a) (w 0x163e03183e3042e 0x14ec2c789b31195 0x1a3c3af458f89ea 0x136407e810f1196)))) (q (q (q (w 0x163c4748a6b0ab2 0x23ac2ee836f11e2 0x17c40b9819107c6 0x227403185eb11da) (w 0x1c2c4ed458f8bee 0x134c105879913f2 0x11341cf80fd15fe 0x1a3c26589f306da)) (q (w 0x23a4535855917ca 0x243400c868f05d6 0x23c441780630b1e 0x23ac2cd85dd06de) (w 0x5cc0c883e30d0a 0x23b42f885f7113a 0x7c44fe41918bd6 0x1a7432f86611686))) (q (q (w 0x6440f8c4f901de 0x27ca0b9c5f702e6 0x224410785d70c52 0xf74381895b12aa) (w 0x1bac26c815911da 0xdbc53588f100c6 0x43c28688e90ab2 0xd44465862d11ce)) (q (w 0x2554448419182e6 0x24340c8458f92b6 0x5cc1a8882f113a 0x80c3bb88ea8323) (w 0x183e1318265041e 0x2f24208861f1475 0xdd4475859b0bbe 0x183c026806d01c6))))) (q (q (q (q (w 0x1e6c5d9880f05ae 0x1e643ca870b14c2 0x1a2c47683e309a6 0x43c0c8869b0cc2) (w 0x23a447385590d12 0xd44465850d0c5a 0x2b2a036c82f02e6 0x21443c8899f17f2)) (q (w 0x23b447383e30922 0x1a6c32e868b0d1a 0x3240b983511196 0xdbc427806d11ca) (w 0x25a44284191905e 0x18c1f1815706eb 0x213c064860f821e 0x644486889d06de))) (q (q (w 0x5cc1a888cb0922 0x1966417806d11ca 0x2b2c42883dd0ba5 0x1c14381899f12aa) (w 0x1a6427e806302ae 0x43c32c88ed0d16 0x232c47884cb0922 0x213c03688e50192)) (q (w 0x243444e882f06de 0x1b60b983510322 0x5cc036846511cd 0x16d422381e280db) (w 0x18444c185b30323 0x267c28188eb0ba7 0x148424889fb0f22 0x23b447488e507c6)))) (q (q (q (w 0x197434584fb09f2 0x2f1c34d86a111ce 0xdbc427817300da 0x12cc322889280db) (w 0x5ce09c867b0a06 0xf8c24c810309ad 0xacc3f746598d0a 0x1bde2fb83508dbb)) (q (w 0x19e4181818b0b55 0x5544b4894c8317 0x1d7e08783248eaf 0x16c601485b107b5) (w 0x166c2e2c3e30b89 0x1f3e08781568f93 0x13523f7c93b16b9 0x14f42cb48918206))) (q (q (w 0x1a141f184d6921b 0x1ddc5c9831e93b7 0xb9c18f49fd8d12 0x1bf406c4a09822a) (w 0x104206cc1390da6 0x28ee1ef8a1908aa 0x24aa0b5c0ef02d5 0x1b244a14b0b8d92)) (q (w 0x5ae27c816a962f 0x10b41de854d098d 0x89c12d454d8842 0x96612c8168844f) (w 0x13e435084f901de 0x128c11382769657 0x3c42a6842f00d2 0x2cac186866d05de)))))) (q (q (q (q (q (w 0xd7c1b1835306c2 0x3c627c816b01de 0x2c003800d0fbd 0x46c06c416b903e) (w 0x26da113c10f022a 0xa2c5eb454d89d2 0x6cc0d881a30556 0xe3c08c83188363)) (q (w 0x4242b184d48367 0x121c24080068ac7 0x26de33484c68fbf 0x2cae08481c102b1) (w 0x1e2576c13915d9 0x4e44c440798272 0x1fb609c87ec9313 0x1b4a3a4c1390e91))) (q (q (w 0x4e400046d38272 0x1b5e09c86d68003 0x1b824f7c13913dd 0x4e436d46e18272) (w 0x1b7e09c86de8db7 0x12da4ebc13913ad 0x4e44f844b78272 0x9a609c826893e3)) (q (w 0x26ba467c139119d 0x4e45b649af8272 0xaf609c82bc9667 0x2a9206ec13901b9) (w 0x4e45df4aa58272 0x28ae09c8a2a9677 0x1fa2590c1391641 0x4e432247e98272)))) (q (q (q (w 0x1916238863c8273 0x2d0e27584f9106d 0x2d262f785f5126d 0x2d7648984f31069) (w 0x8825b6c6f71059 0x72110c6df0e4e 0x2a40d34b7b867e 0xd4441640a9814e)) (q (w 0x2d0e5a18b5c9703 0x2d7649181ed1149 0x10725c3c47b1041 0x18da5c6c4b30272) (w 0x1b7c39146378716 0x2ebe2cd8bee8e47 0x2ece344810f0ead 0x34003800b0fad))) (q (q (w 0x1b8420e4bbf9266 0x11cc1ef840a979f 0xc142d2888697a3 0x1e0c37789950b4b) (w 0x221e33a84b50f1a 0x169633a86550b49 0x9725e9c1ed0605 0x21525ebc2630042)) (q (w 0x169a5f2c0cf018e 0x4bc1954aeb95d6 0x137a5f7c66d0cbe 0xeea1f7c3ef07ea) (w 0x137e1f183e50272 0x1d5a08ec6d70239 0xdca5fcc1c10212 0x1dca138c26b04e2))))) (q (q (q (q (w 0x301a2a9c5570aa6 0xf1c5e745578cf6 0x300619e8b8897ff 0x13cc2778bc1177e) (w 0x10bc21584250996 0xcdc087831c9807 0x1352602c2df0d12 0x301e34085690212)) (q (w 0x301446e839910fa 0x1e343c1875312aa 0x78c2da487d86f2 0x181430084250b66) (w 0x13e437c891c83c7 0x303608c87969813 0x304627d86c9177d 0x123260cc2171405))) (q (q (w 0x10ac212860305b2 0x85c533448d8c02 0x308656b893294cf 0x1a8424684f503c5) (w 0x33c0ab41e38be2 0x308e3858156891b 0x17120f1c1e31275 0x8dc1944c278caa)) (q (w 0x1cac4dc89f69853 0x22841954c2b83da 0xbfc16e88a18652 0x1cac4dc8c2b11ba) (w 0x1a342de83af04e6 0x1094215842f16e2 0x30b60f188af03da 0xc9c09780631781)))) (q (q (q (w 0x934107821711ba 0xacc0f68c2d04aa 0x22bc0f185e1075e 0x1094215842f16e2) (w 0x2f045c48bbe985b 0x2dc42d18bc715ae 0x30be212842b085e 0x30bc46386791859)) (q (w 0x8da616c1e3115e 0x2fbc19384e30096 0x210446e84f3025e 0x22bc1398343066a) (w 0xbac614412f8d1a 0x300c46e84e38e22 0x30b409788c70d3a 0x10941398b710d1a))) (q (q (w 0x16f41d7842f0856 0x4be0f185a3115e 0x2bca271c68f09c5 0x247429087118796) (w 0x251a5f7c5e109f2 0x152c35e8c038d92 0x2fbc35081f11853 0xcf4420836110c2)) (q (w 0x10943038019177e 0x22bc300842f0856 0x181c6148bbe97df 0x1804217842b084a) (w 0x153c31885969853 0x7c41b08c2906c6 0x30a6350842f084a 0x2aa258dc2731635))))))) (q (q (q (q (q (q (w 0x30a45e083e300c6 0x2fbc217842b084a 0x16f427188dd025e 0xacc4578273075e) (w 0x1b143894c2983c6 0x256c4e7858f0632 0x43c02e82530e52 0x30b610b867f0bc2)) (q (w 0x30a46168c111081 0x2fbc58d82d902d6 0x9cc15984e311ba 0xebc217842b084a) (w 0x4bc0f188af0b7a 0x2fbe3848be289c7 0x1d1453b806304a9 0x30245e0834305fe))) (q (q (w 0x10bc215842501fa 0x30260f686790bc2 0x5ac3e38061161d 0x109415982d90eee) (w 0x78c2f0842f0856 0xc9c107812f115e 0x228416e869d1812 0xebc13982b30d1e)) (q (w 0x231c0f6812f0b7a 0x4be0f188af09c6 0xcd40b5cc2b0499 0x7b409788dd042e) (w 0xacc27188c70cf2 0xb5445781e30bc2 0x78e1ee85d6825f 0x134a215c10f0b1d)))) (q (q (q (w 0x17ac17d44e3821e 0x250417dc6050c06 0x2da42d9412f825e 0x45426a48a18b6a) (w 0x2da600c801c961f 0x11602480450741 0x36428c85290ee5 0x8fc3e140498db6)) (q (w 0x302636688f081b3 0x30a64998c11825e 0x9cc49d81fd0b69 0x7f6302860104ea) (w 0x153213ac5ef13e9 0x2d4196454d8936 0x102a05ac68f05d6 0x7f42ef83cb1466))) (q (q (w 0x1d4c5308c05118e 0xe0c42887990f2a 0x12441f1835111ba 0x13bc48e88411252) (w 0x180430184f509f6 0xbec4a0812f11e2 0x30b6366893283fb 0x1a8409788f103fa)) (q (w 0x7b433c816a83fb 0x30b20b5c5e1042e 0x180c616c6330916 0x9cc13782db0c02) (w 0x1d22617c12f11e2 0x30ba3a4c2e105c6 0x1b6c2aa4c2f83fa 0x30c61e588e28aab))))) (q (q (q (q (w 0xc6a291c3e30a45 0x1d4c4e78b299652 0x13444c68c309867 0x247405a8491118e) (w 0x24a41f1868515ee 0x70408484d8986b 0xf2c5728af2986f 0x30d457b8551123a)) (q (w 0x59a572c4cb0d1e 0x21043a984fb174a 0x1ddc02680630f8e 0x237410b83831552) (w 0x23c41598b6915ca 0x24ec31888af0bba 0x30bc09783e30be2 0x18c661482fb1282))) (q (q (w 0x1a3460881f51265 0x30bc2fb86311252 0x8d4025814683eb 0x273c291404b846e) (w 0x95c0fe452392aa 0x295450841fd83ea 0x17742f8893b1862 0x83c17d89410566)) (q (w 0x7f45bd88af03ea 0x2bca12bc12f11e2 0x13ac02546318bc6 0x28461a28ac48097) (w 0x231c1758bc7094d 0x181c612891d04ae 0x8dc0048605085e 0x9cc0fe82350d1e)))) (q (q (q (w 0x308211ac2fb03ea 0x247412b88c71712 0x273c3bb89290096 0x21041a28a110e52) (w 0x17742f8893b046a 0x83c4a088f10566 0x7f417d81f5115e 0xb6c6168273025e)) (q (w 0x9bc09788f103fa 0x12e30082730c06 0x18d2097c3e31575 0x7d602586010c06) (w 0x7f610f86df0e4d 0x31c48e8c251081 0x13ec2a5423581aa 0x95e2178425184a))) (q (q (w 0x24740e68af71265 0x210403187f302b6 0x1d1c38489c904ae 0x24ec0f6823505fa) (w 0x17bc2f4869d115e 0x218428881f50d16 0x18c08781fc84df 0x56c0aa805100b2)) (q (w 0x25544e787090cb2 0xb74180873f0e8e 0x24a4337868507c6 0x7342a58a6d0972) (w 0x10bc21286070afe 0x7d42ee89090c0a 0x95c4208861046a 0x25042cd86790d3a)))))) (q (q (q (q (q (w 0x21f43f9427384de 0x247449483b10922 0x9cc49984f509de 0x231c43085110096) (w 0x1a7412b884106c6 0x181c30086bd06d2 0xb6e0f282fc84e7 0x12ec38286e70b71)) (q (w 0x15fc0e6854b02b6 0x1814300842f084a 0x21f44ba44a790c2 0x24a41d884910cf6) (w 0x24cc27a84ef123a 0x17d44578063094e 0x95c42082731276 0x7d4025869d046a))) (q (q (w 0x181c30086bd0a22 0xd8c463836910c2 0x95e2fb81f4846b 0x85c17f85230e7d) (w 0x156412b88af03da 0x19e416f81f50bba 0x1d1c4e4897484e7 0x2474253c0d50602)) (q (w 0x19e413989330a76 0x9bc4a088610a22 0x181c30086bd06d2 0xb7c34689290cfa) (w 0x231c11a868f11ba 0x17c40fa423586c6 0x9bc11a893a84df 0x231a137cc03046b)))) (q (q (q (w 0x1d9c430878706c2 0x22bc5798a390a56 0x21040fa85dd0bee 0x2bdc48e83cb09f6) (w 0x251c17d894107c6 0x1a7456b8929046a 0x104211ac26f1266 0x172403087c5144a)) (q (w 0x11c42458217103e 0x17dc31c83e3115e 0x177402586010c06 0x9bc499859b03ea) (w 0x1a344a088dd1252 0x8d433e868b0d1e 0x8d42f8893a846b 0x285446e423583ea))) (q (q (w 0x152c1a183351082 0x2c6c35e8369118e 0x10bc2128607128e 0x17dc5b488af0c02) (w 0x24ca137c23503ea 0x8d42fb8b690d92 0x220211ac26f03ea 0x102a137c341019e)) (q (w 0x22ba139c5a714a6 0x8d4604425784ae 0x83c05a88c685f7 0x1cc44a782531862) (w 0xf2c205876d0ece 0x23743478af7123a 0x207c03082bb1552 0xbec4998b690916))))) (q (q (q (q (w 0x23c42ee892907c6 0x250412b823b046a 0x7d42f8893b0bd6 0x1804301863908e2) (w 0xbec610404b8096 0x7b45cd404b8096 0x7d655289f0816b 0x2ba11ac55909c5)) (q (w 0x2be20985ab009a 0x95e06783cb1101 0xbee1e5851716e9 0x10960f482b704a9) (w 0x16aa217c73d08f9 0x104a271c1ef07a6 0x85436d454b80c6 0x43437045b993e2))) (q (q (w 0xdf44eb45ef8206 0xe641d8437d870a 0x18062458638870b 0x171a301c11b0db5) (w 0xf6214bc2970536 0xf2c4ce429b8046 0x181e0f489d68c0b 0x1b9e027810d02ad)) (q (w 0xf461e88b4b0959 0x1bee37d87a10a59 0x265220cc4190a59 0x1504570473d8d4e) (w 0xdc12847a18a66 0x21061e58b64903f 0x12cc26b83fd02ad 0x7b417e48618922)))) (q (q (q (w 0x106e20d852c90fb 0x2f3a440c1f305f9 0x27c2457c3cd07be 0xe5c13b42238446) (w 0x231e025832b0726 0x34c28c8529179d 0x23c6238841291bb 0x1cf2484c1e705f9)) (q (w 0xf2c1e388af09be 0x212a26fc0c30922 0xda4411473d86d2 0x12c4bc88d6923b) (w 0xb7c0f381fa9253 0x12c4bc88d49267 0x24ce0f689329277 0x14b43cf83df0dc9))) (q (q (w 0x105c20d46e58872 0x21341b488ca882f 0x149c28b87728837 0x24b42a1885a9283) (w 0x265657a88e8928f 0x10624cec5431099 0x24a44754419882a 0x21600180849253)) (q (w 0x91e30882db048d 0x22be1e383e5115d 0x94240fc02f103d 0x207c26b8033005a) (w 0x21b41b48844805b 0x207e1b488588067 0x172a3e5c6db0f95 0x1b1610b8c190d8a))))))))) (q (q (q (q (q (q (q (q (w 0xc7410b86c31511 0x14c20746c3863e 0x85c2e54a5387ca 0x2a261b188ca94ab) (w 0x2372552c6630b65 0x45455f4abb8182 0x6c00a8250957f 0x9da00aca090dc2)) (q (w 0x12c1ca42778096 0x279602589e4872b 0x28d2514c04b1451 0x12c5034a358096) (w 0xd660258358940f 0x1cba525c04b1495 0x12c597472f8096 0x9060258240958b))) (q (q (w 0x26b24a5c04b1295 0x12c4f949ad8096 0xae602582b893e7 0x1a56cc04b15b1) (w 0x12c16740078096 0x2e025800a859f 0x2212006c04b0019 0x12c58a48858096)) (q (w 0xb4602582d095cb 0x2cc24bcc04b12f1 0x12c1aa4af58096 0x2446025891086ab) (w 0x1382251c04b0945 0x12c3ef44e18096 0x6c602581b08fbf 0x29124eac04b13a9)))) (q (q (q (w 0x29c08e404b8096 0x47c3bf40a78ff2 0x1f6e00387da823b 0x26b21bfc37f13ad) (w 0x343d54a45832a 0x18a41584b15800e 0x203258dc22d0592 0x343bf4b2f959e)) (q (w 0x2d2e36f86069663 0x1c006800b0f5d 0x2e6e16a838496eb 0x102a055c16d0155) (w 0x252a22cc45908aa 0x276a5d2c2d506be 0x2c3ed4c039316 0x18542da47db801a))) (q (q (w 0x8e2604c5f303fe 0xd5c2514c1180d2 0x1c006876e9843 0x26b4251890a8edf) (w 0x166c2d4490b86ae 0x25c0c481b49853 0x33c4164097824a 0x1bfc10f41899166)) (q (w 0xbe01784d6836b 0x1bfe003800b1661 0x2cc641c80cf117d 0x16aa616c3e509ad) (w 0x11c45594c2f8b36 0x208c06a882a9567 0x33c41d4c35945a 0x30b261dc8c11873))))) (q (q (q (q (w 0xb3413b4c2d8236 0x4245f14c3d8586 0xe7c1ce8276987f 0x31062cd821e873b) (w 0x2b82610cc210709 0x2b6c41645378a6e 0x6c60bc81b095b7 0x1dba055c2e30155)) (q (w 0x2c58a476f8016 0xe4e1c9827695c3 0x252a0d8c11f0361 0x310e1b383570946) (w 0x8321c9c3970725 0x96e12d82630be6 0x1b821cbc3cd17fd 0x7825ffc0bf019a))) (q (q (w 0x166c1e84c458776 0x1f6a623c94f133e 0x250a624c56f0aea 0x57a610c8ed1842) (w 0x11fc2c94c4b817a 0x3136026815e8b27 0x5ee1ce817b04ed 0x1342627c2d51451)) (q (w 0x2a92628c3e30462 0x2a965ec85f30c22 0x20ea5cdcb9b10fd 0x237a629c843154a) (w 0x311262ac8cb06d2 0xf341e583970dc2 0x315e1c489f0988b 0x1cba62cc3691091)))) (q (q (q (w 0x269262dcac5057e 0x1dda4d2c9df0a56 0x103a62ec9db1332 0x32441c4c5f8ece) (w 0x3244124c6190b2 0x231c15c4c63908a 0x1bea632c2eb0e32 0xe5c2594c678872)) (q (w 0x17dc1618bd698d3 0x31a64cf8c6898d7 0x31b646087390fb1 0x1752637c1ff0c35) (w 0x61c2594c718c52 0x31ce026840e830f 0x29bc3904c7594c2 0x2142390c4910966))) (q (q (w 0x122c2cb4bd597aa 0x164e2ba859298ef 0x300e2488c030a05 0x267c3848a0d10c1) (w 0x16d263cc74d0ea2 0xf6263dc6110be6 0xa7c4f94447888e 0x29fa63ec26104ca)) (q (w 0x17dc5dc4c7f87c6 0x1bc034877e9773 0x320e36d85529903 0x140c22c80110091) (w 0x28944e48a19081e 0x46c3d887b912aa 0x2ebc37c85ab022a 0x19dc248859b07c6)))))) (q (q (q (q (q (w 0x2ef42d540118796 0x80c63e40498cee 0x986107826088b3 0x2352062c6770189) (w 0x187c5194bbd8d92 0x28ce1f187c90816 0x1e6263ecbff0839 0x1c2c5274c239846)) (q (w 0x7943c681cb04ca 0x52425988cb187a 0x21341b1835b175e 0x12442fb836f15b6) (w 0x1a1441683cb0cee 0x293e13a88d907c6 0x32419d81cb0e41 0x3241b7885c8e43))) (q (q (w 0x3241b7885a990b 0xc34330834c990f 0x9c5fa4c898406 0xc34013c5b70b6a) (w 0x1e5a5fac65d0cc2 0x2142645c3eb043a 0xa1c4a54c8d87ba 0x22e411889da991f)) (q (w 0x7941304c919186 0x98624886f918ba 0x672191c3230959 0x2f444494c9389f6) (w 0x1b844cf8a610a06 0x314400987910f2a 0x1a2424880110f7a 0x16cc1028446992b)))) (q (q (q (w 0x260c4da865d18f6 0x17d42d186af1302 0x19dc4b884ac888f 0x140c4c58c2c92e3) (w 0xf94118498b8922 0x214264bc689185a 0x2ddc0ac42318462 0x32662b3839696ef)) (q (w 0x16d421f820507b1 0x17d435e86630b66 0x326e530841087b3 0x83c1ee8afd1171) (w 0x1d4c4aa831910a2 0x3276087878d0f06 0x28343cd87fb12fd 0x159c31084d10f2a))) (q (q (w 0x324c46a4c9f87d2 0x21aa5b6cb6d0dee 0x14ac1928109174a 0x50c1b08adb109a) (w 0x236436588cb0ce6 0x1a6a650c2750dee 0x328e2fa820317ea 0x1bdc46f8a4f11ae)) (q (w 0x12a45b681431942 0x237c3668a88949f 0x293e52786f70d92 0xc8a544c6b31759) (w 0xf2c2cd8a330c12 0x1e245308783139e 0xf0a191c4910a06 0x116463d806f00d2))))) (q (q (q (q (w 0x116610185db0be6 0x176e3658c931269 0x24f41258c7304c1 0x276c3ca8a6107c6) (w 0x9c6444bad8922 0x17dc32e8bad0406 0x210c4a1834d021e 0x176c13a84a90d96)) (q (w 0x176e35985a6804f 0x2ee2544ca890f21 0x7944f9830d02ba 0x1984497892d0022) (w 0x6741a6845909f6 0x9d4527830f00ea 0x57652780270286 0x322c3c88abb0ab9))) (q (q (w 0x208c64f832313b6 0x1d43448491107a 0x11661e58677061e 0x276c1308c750f29) (w 0x1164390885d07c6 0xf2c33b83830922 0x14445a980c488b3 0x327c2cd832311ba)) (q (w 0x45408d883d1046 0x12441e58459021e 0xe0c18780750d12 0xdbc2fb82750cee) (w 0x4ba22cc34d0cb6 0x20ec49b885b0676 0x4be13a836f08b2 0x4bc22cc20318f5)))) (q (q (q (w 0x9c0ae834d0cba 0x72c63f4027949e 0xc8c2958858825f 0x328c3398361125a) (w 0x13ec497893511d2 0x17dc35082750952 0x15a45d2887882bb 0x217429580c917da)) (q (w 0x250c476810f06c2 0xd84411455d907a 0x2376421882f0a56 0x43c4288a891759) (w 0xf8c2cd832311ba 0x124433b83cb0aba 0x1ed442d455d8d12 0x24dc3398361021e))) (q (q (w 0x157449e88eb1076 0x17dc13a84a91946 0x293c013868902ba 0x15761b1806c82bb) (w 0x23b20aec02702ba 0x17c58347b586c6 0x45408d8c9491bb 0x2eb449e824b1513)) (q (w 0x1d425481431946 0x250c2ac8a4f061e 0x57436485f704ea 0x12a42fb86a109fa) (w 0x293e0ae857f0996 0x293c583c6cd0ab9 0x134130415d82ba 0x230424888c31922))))))) (q (q (q (q (q (q (w 0x2acc31d42619482 0xa9c635825b149f 0x1cbc1d8826b055a 0x267c5308adf1096) (w 0x22e44ed87910f2a 0x22cc08782751186 0x17dc564882b0dee 0x1b2c45f88b505aa)) (q (w 0x57446484910d92 0x2e96087826096a7 0xf74238859904e5 0x18a409f863b18e2) (w 0xd745038c3d0096 0xc72025c68b0bee 0x1e543a9879b184e 0x9ce34489db0f32))) (q (q (w 0x20aa5d6c6cd117d 0x2a225d2cc93174a 0x13f41308a410286 0x230c45b84cb0952) (w 0x2e9445f85591182 0x1bdc4598275033a 0x12a4223815d0bee 0x1f6a0aec15d16a6)) (q (w 0x29f2130c5310a7e 0x276c37c8791133e 0x166c1e5867b0922 0x12cc17c85aa888f) (w 0x19ec4cf894f0e66 0x27060fb89c085f3 0x2f2208ec1250239 0x29f6340856707d2)))) (q (q (q (w 0x2182544c3e5179d 0x1d1c4aa87091392 0x2d4e37a88618e7e 0x2d4a5d2c7330f7d) (w 0x19742db4bb9821e 0x31ae3a08154984f 0xefa63ac3831809 0x26f42ab43f187e2)) (q (w 0xf2c4c987bc98ff 0x83c18f4c898922 0x328644984ac992b 0x26ba652c7531809) (w 0x169a4d7c5270a2e 0xf2c2238c030d62 0x1e444a7867b0b36 0x2042653c49113b6))) (q (q (w 0x1b2c41748118cf6 0x1a0433d8b529953 0x43c0ae8b53819e 0xbdc52b86cb1196) (w 0x1bdc6498ca902ba 0x2d4e0878b529953 0x1e32655c1c102a9 0x18240624a27944e)) (q (w 0x3012519c59b1466 0x43c1c18cad98f2 0x19ec34086f711be 0x324c42180cf0682) (w 0x32a665488f302ba 0x2362657c5f506a1 0x312a658c6850d12 0x32ce0628aeb009a))))) (q (q (q (q (w 0x2ee6067867b1771 0x258265ac34116a5 0x23a24b0c1c10702 0x32a465bc6cb0d92) (w 0x32ee2fa869a9973 0x32a465ec6cd1269 0x20f2654ccb911e6 0xc8a65cc92f1926)) (q (w 0x208c65fc52b0bee 0x330633d8b4f18b6 0x330465f8c5b10b1 0x9d465c4cbf8cf6) (w 0x32e265fccbf1973 0x221a65fccbf0d0a 0xab451a48878a56 0xd961d883650e5e))) (q (q (w 0x2162660c0d510b2 0xb546608365110e 0x1343b548878b46 0x13ec60a8167017a) (w 0x330e29588229983 0x20942fb8323189e 0x1244660882d0232 0xf8c1e58cbf0cf6)) (q (w 0x32e43428ca701fa 0xf2c33d8cb2998b 0xc8c35888869967 0x235416f8cb30bee) (w 0x329c07e8cc51072 0x19ec24883cb07c6 0x32e42cd8685197e 0x1912191cca902ba)))) (q (q (q (w 0x2be05786458c12 0x154a191c6c90645 0x169405747258e4a 0x1e34377852b134a) (w 0x12cc3c48b2514c2 0x2172057c67b0796 0x21722d2c27518b6 0x124435280af04ea)) (q (w 0x2be2fb82d5019e 0xd9405786851465 0x273c2d185f705aa 0x12cc3c48a610f06) (w 0x33c33d84910796 0x2be0ae83231952 0xc8e4968c931075 0x1e5402684711935))) (q (q (w 0x25ec1b2c2630c76 0x209415382ad110f 0xb54627872f0762 0x16d40f283049467) (w 0x26943c686090dde 0x30d44118ca793be 0x20f416f83e31466 0xbdc2488c93105a)) (q (w 0x197413a8caf0cf6 0x21d2519c5f70d36 0x28a415682a7110e 0x35442c83b10e5e) (w 0x25b44bd488785aa 0x28a4221887503ca 0x25b616f867b0e5e 0x221c4b68ca710b1)))))) (q (q (q (q (q (w 0x235449782df07c6 0xb5433d84911466 0x1a6c32e8275195e 0x221e19186a50bee) (w 0x221a4b6cc5b10b5 0x2bc654815d0d92 0x24b4564883a910f 0x316e2fa86a09467)) (q (w 0x2d4a4b6c96d11ad 0x1bdc46b8ca7866e 0xab41b287f69967 0x1cbc1d8886b054e) (w 0xd961f182d5189e 0x4242da8c8f10d5 0x14ac4d283250c12 0x124446c8365109a))) (q (q (w 0xb5435280cf0cf6 0x1a6c32e815d194e 0x32cc2fa8caf04ea 0x57444380af1952) (w 0xab45278262815f 0x298439783b1054e 0x1ef4553879510c6 0xb5413a894307c6)) (q (w 0x324c49a85590bee 0x32a40ae84911086 0x1fdc5cd4365815e 0x237a443c2751286) (w 0x1bbc4aa88870dea 0x2962443c78d0f06 0x43c19b81e510c2 0x1a6c46f8c2705be)))) (q (q (q (w 0xf1412585f5195e 0x19ec24888870966 0x33c34080af1952 0x672057c15d06ca) (w 0xd9626584a909fa 0xfa61f583e9179d 0x221e19982df1021 0x12cc25886e509ad)) (q (w 0x26e44cf8a0d0aae 0x124418e874d0ea2 0x2702372c2df0cf6 0x214c4a649a587a6) (w 0x1e44017815690a7 0x2a0a017c10d0e0a 0x2fda4e0c21d07d6 0xdfa527c2df0666))) (q (q (w 0xe0c372437b86f6 0xdfe19986890ac2 0x1b965ec866318f5 0xd745038c3d0765) (w 0x2fe21aec5f30c22 0x28c25cdc6810ad2 0x33c1e5826f00be 0x9da5fbc1cb0682)) (q (w 0xcc433582f118e2 0x27525fcc693073a 0x2a94355847f090a 0x1b965ec86e51112) (w 0x1a244a681830f31 0x144455e4183821e 0x2756087837e9113 0x6aa55ec6a7072d))))) (q (q (q (q (w 0x324c416417582ea 0x13ec49741ab91aa 0x281a654c2750d42 0x208c41e868b027e) (w 0x276c1ee85f71952 0x293c3a88a0d09ae 0x6ac06a86810922 0x6c2659c0cf0dee)) (q (w 0x216443a84791112 0x1c427d87d71032 0x58c026806f00d2 0x35405e867b1896) (w 0x68c1b880848363 0x2b3c5e0817d0132 0x208c41285430b26 0x107421981b11662))) (q (q (w 0x32cc07e811b0272 0x35405e82f70922 0x159c2b485510ff2 0x2bc37b81ab0ac2) (w 0x2160ae80cf0ab2 0x46c3cc8753149d 0x12440428397185a 0x159c3fc80c30d02)) (q (w 0x156437b81ab0ac2 0x24ba042c15d019e 0x165204cc8d9169e 0x198405d41a389f6) (w 0x21d40bc834d0cbe 0x1a427d87d710b2 0x2f4625816300de 0x12c191406981aa)))) (q (q (q (w 0x1384304828d0c22 0x170c0f086fa8097 0x12b4205897f086a 0x29843cd87fb140a) (w 0x1e545068753133e 0x327c50c87990f22 0x1244025883d07c6 0x208c3fc86af0cf6)) (q (w 0x214c07e811900d2 0x1a0416f80850706 0x2bc37b81ab0666 0x12e0ae80cf01aa) (w 0x12c1e283cb18a5 0x35441185430d5e 0x3f408c80691662 0xb7c042838310a6))) (q (q (w 0x1bdc0d583330d02 0x57417b80af019e 0x17dc1a888d88097 0x12e366804a80d3) (w 0x2163fc8397110d 0x15841bf811b022a 0x1abc0ae84910ace 0x2ee3fc804b015e)) (q (w 0x28120bcc5f71951 0x1fec39986c70b86 0x1e4450686a70ea6 0x327c50c80850f32) (w 0x2ec0d541b187c6 0x267459740bb8dee 0x55c0aa805f0396 0x290c288824683c3)))))))) (q (q (q (q (q (q (w 0x267c25984b1078a 0x2c52123c67b1372 0x118429886270122 0xb5c567863b0142) (w 0x11c4026805f101a 0x133c1cb840b081e 0x1d9c01781e10206 0x235443582470e0a)) (q (w 0x17dc034835100ea 0x12c34080af0922 0x15842b385690aa2 0x7860ae80bb0682) (w 0x209c25981cb18cd 0x1e44385899f02aa 0x12444ed83250f32 0xc02219c3410cf6))) (q (q (w 0x1b7c393821f0caa 0x273c530840f00b2 0x1e343c187890dde 0xd0433d83970966) (w 0x209e37b8074843f 0x10cc081810d043d 0x8ec24881e107c6 0x12c34086af02ba)) (q (w 0x15842b380af104e 0x57405d89d50176 0x2bc413804b0d5e 0xf2c37083ba8177) (w 0x19ec4088c1d079a 0x1e7a10fc6a703c3 0x12c4296801b0da6 0x267c2ab83030966)))) (q (q (q (w 0x28643cc87910dde 0x87c042841507be 0x2bc357867b0922 0x214c08a811b0096) (w 0xccc1c1868105be 0x46c08a81b102ba 0xb7c199838310a6 0x19ec24886f70356)) (q (w 0x209c025868102ba 0x5dc0c9401b8176 0x20441708a2b0a52 0x22bc259878d0e2e) (w 0x1c3c26883df0cf6 0x72c0ad80590002 0x2534081802f0e0a 0xd040c182470f22))) (q (q (w 0x1dc4d340018922 0x28c000851907fa 0x17c40682d70916 0x21340e5815b009a) (w 0x13441ee813f140e 0x235412387050f22 0x17dc03483510d16 0xd04413867b0922)) (q (w 0x1bdc12340018306 0x41f184d10f22 0x6c1a081831736 0x2bc0ae84910176) (w 0x6366804b0d02 0x6e4cf894f12e1 0x276c22387910d46 0x166c1e586850922))))) (q (q (q (q (w 0xbe435189708097 0x6d203bc99f129e 0x43436f87bf0e4e 0x12c0fb80770206) (w 0x12445d783cb0b36 0xf8c34280cf0cf6 0x2be0848caa810b 0x3f43b38c7302bd)) (q (w 0x166c1e5804b00ee 0x26ca05dc3e30922 0x25b4475413f89fa 0x166c1e5807682ef) (w 0x6ae62a884c80ef 0x1e4403b8177195e 0x12441f187bd154e 0x1a434085590d5e))) (q (q (w 0x11dc392406984ea 0x1efc20587bd036a 0x5de03b87670f22 0x1a60ae806916d9) (w 0x6c6475836910b5 0x224c3998abd0959 0x25fc64f81390b86 0x19ec560838f043a)) (q (w 0x267c2ac82df0d12 0x1fec3ca879b0f22 0xf8c24889fb141a 0xda443641b58186) (w 0xd742a48536843b 0x260a10fcc431306 0x4640da8b450a22 0x1fe433d821f043a)))) (q (q (q (w 0x1e4403b81b10ab2 0x574553868913f6 0x876248806907c6 0x21140f281b50609) (w 0x8744278c4318f6 0x1dc0d88cbb0cba 0x27ec3cc87910dde 0x1fe433d8491154e)) (q (w 0x57403482df0d12 0xda442e41b587c6 0x1e444cf8a13043b 0x92443c855b09aa) (w 0x12440da88ed1886 0x1a24187827502ba 0x2ac63441b580d2 0x327c3cc87910a32))) (q (q (w 0xe3c4bd83251916 0x310c41280ab8232 0xbdc2488823186a 0x1a243fc815d0cf6) (w 0xda413a883d07c6 0x12a10fc069105e 0x324c19188750232 0x2ac43a42f99886)) (q (w 0x2b2442c8c4301aa 0x19ec24882f90bea 0xf8c34487f902ba 0xbe664988e88157) (w 0x1a40da821f0156 0x1a41b482f880d3 0x24ba034c21f036a 0x6d413a80691926)))))) (q (q (q (q (q (w 0x5746538069843e 0x21ac65788768157 0x242c4c188d6836b 0x1e444cf84b10a22) (w 0x124434083e309a2 0x1e4403b80cf0cf6 0x124434083e309a2 0x21bc04281b4843f)) (q (w 0x87c2b48c430476 0x6d6034815d0156 0x23841a880851341 0x2ac11d81b51196) (w 0x23720dac06902ba 0x2d2440e81090796 0x16941a8891110f2 0x124447688d91842))) (q (q (w 0x2ac0da82750d5e 0x1a60ae80690cf6 0x24ca055c9cf0979 0x288426a41b583d6) (w 0xbe608d89c0843f 0xcd452a86c11831 0x1e543a9879b18b2 0x124455389fb0f32)) (q (w 0x33021ddc3e30d02 0x124402583cb01fa 0x2f6a1fec3e30cf6 0xd5c1b4894b059e) (w 0xff45ef441586ce 0xff641488a71592 0x25544e786c509a1 0x10ce19a868112b6)))) (q (q (q (w 0x207a223c67b0601 0x247406a80bd182a 0x10cc39f844701aa 0x85c19a8a8301fa) (w 0x12441f183bb07fa 0x229a1ddc2df00d2 0xff6455882915d2 0x59c59b84150491)) (q (w 0x1da427d8c150d16 0xf2c4df441581fa 0x24b2223c67b03da 0x12c229bc92f131e) (w 0x25544e484d50342 0xc04248873f0e8e 0xbdc25484fb082a 0xcd416f830f0cf6))) (q (q (w 0x263c41e41a187fa 0x111c29b81a11076 0xff419a82df0922 0x1da4345821c8343) (w 0xff657d892e843b 0x20f210ec0d5043a 0x68410e841595f6 0x255445789fa8343)) (q (w 0x20440f0873f0d4e 0x1a0433d84910602 0xb7c19a81150236 0x2534607879883c3) (w 0xb7c340867b03c2 0x32820f0c3350ab2 0x27244fd8a3b09be 0x1d143a3895514c2))))) (q (q (q (q (w 0x1a0433d84910e7e 0x216a10ec13905be 0x3541b4885d131e 0x13410e82fe89bf) (w 0xcd416f867b02be 0x20f210ec1ed017a 0x137a29bc4fd15c6 0x1fe407e811b043a)) (q (w 0x12a4265857f0a6e 0x137e0da82fe843b 0x1e6410a87530dde 0x214c4a6821f0712) (w 0xcd40f080c3043a 0x12440d085590116 0x1a0433d87f900d2 0x2a0a045c3bb05be))) (q (q (w 0x137a0d0c21507ca 0x1d4c3778c190712 0x1e1c3c841e185be 0xf2c19a8681129a) (w 0x2f444e48172843b 0x1e1c17f87670e8e 0x7b41e5821d0236 0xcd416f867b0922)) (q (w 0x23ac2ac8069113a 0x27d43b485e911d2 0x1ef20b9c8ed0d16 0x19ec2ac81e10f32) (w 0xcd417c87f90d02 0x30c24882df113a 0x1e641f18a18843b 0x13ec2c8855103c2)))) (q (w 0x30c10e88e9132a 0xbe4340867b01aa 0x5cc24882df066a 0x22c44e87f9105e) (w 0x1e180d2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6235476935654773530689),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(8,144297005627761391776149103903480511496216),(10,37363092622690908750083621025418102599588860182534),(12,15099961385),(13,8458391277944326072804201888104516),(14,11274756136),(19,3671534594034602380215771791368244),(22,56830500705233119013845760232084766727),(23,1030001779207217815059635011591),(25,1139497571438542876),(28,128450951049373550557331463),(30,118757524668551),(33,103670001240437170641600541),(34,67102725657544451289243783),(36,257522057164280582913217036324),(37,626429095750196590038491766806),(52,76470793567560950073696320),(54,139101107298368),(58,1491011),(59,8458391238049774034530287644983349),(60,386578382959305069783817477890380000296977),(62,15101239479),(66,344383037377273208292613373072810531160089),(69,42040750134226192862901628719872778264),(70,12101532530699741241361),(71,14462598659849064669190),(75,549711271537546043973914738823),(76,1035912033780629558),(78,860283745827127432),(83,16321605477540953281576964),(84,86441664369572614550757395),(85,8377368057944963179824364900392996),(87,84628017399257631876653076),(88,287234733948715500241504845860),(89,1914087020935282696),(90,11363649243757330972713),(91,9076798002144061571207),(92,972894631594926228),(93,42039938941833241963695648765989527605),(98,267426484283635822124312592404),(108,767542471467787569887063613449),(110,207993875794555023565875363844),(114,103367511432038389324898335),(120,8265100717857529208985),(121,9335025395928627650713),(125,19608019637851744244579809760379093014),(128,93696104730989123407650835),(136,1013428677844271263),(142,9297875169613139968124),(151,2089303616435029705606669183164436),(156,15089819494550180372486),(157,990910129816969369),(159,1008923978503741592),(160,84626873538978432130621448),(163,7969961830873688367239),(164,19608465954859358163297829275612422164),(165,12581201906616571936788),(166,12544222866020157857817),(167,2015337),(174,6235476935654773530676),(178,3547457),(181,31133566349611409837785129),(185,2821305629895554720471070369414355069931282485),(186,389329884951174371177438964367626783047694),(187,852656861056699825920470589452414127642271510848135691310957821493271),(188,92919001038944),(189,67102135280663800726134934),(191,19275672131033363205785930285594124308),(192,29319587378422851043532808),(193,3468379745757912539161),(194,1032478869355459468289500438581),(195,2352969988615760595333861085446152),(196,6715425574331791884309),(197,2109620692288900960889202582781972),(198,9297978755151536250903),(199,19608161693956502602497815978887585814),(200,71335183677961896854192325),(202,106115154436246),(204,1761449),(206,1769641),(208,215426351881241329456046587911),(209,123709957996697),(213,819723306197762076),(214,12953452607),(216,1139536056761712668),(217,11437373169657520111647),(218,421967748591690496642458695917587398803462),(227,13245217146973293191193),(238,1062977070844739758),(239,123709823844559),(240,42038985559633777001818305200472129557),(241,1071984270166507591),(248,1049455823313764505),(250,2150098843603716468584700197396484),(252,10773132750418941878276),(253,28317776298905680239081928889019472716925268705284),(254,3991994021096221501340137090413146846458331140),(269,93695551342177711003418671),(271,2393557092255444856395548661694486),(272,252559716987521837668862312452),(273,262474118076966323544475885574),(275,215421516141055859897210675204),(277,1062977069368352943),(280,257517825333517032812936634376),(281,609136625549358428175966994566),(282,12618009843414642122777),(288,12953510069),(289,123709555400911),(290,1062977070777794597),(291,8458391257391886077489220210302996),(292,8486322015906839584791),(293,1135032458745126981),(295,1531279404817883156),(299,15385039467769133178905),(300,8597155608787969843348),(301,54408155911284314405404804),(304,9335065932723052249140),(308,1769972931565568044),(311,15384967400829850394649),(312,105565197295772),(313,2231322579062905063606161433354262),(314,1892521),(315,12483674284),(317,609136020532996765652402487430),(322,130857454665901),(331,108203214755541699262930991),(333,116561924366473),(337,8191210148874180280465),(338,1044958273215299736),(344,71937838568131166416920721),(348,9076662876011016405140),(350,32038895664264827462058000),(352,923334691171475592),(359,106115355779217),(360,12953534641),(365,1387199398697934868),(372,1477295583722520584),(374,76170776109298042581254292),(378,12138480064792407605268),(380,31133049957871486172020743),(381,12544348983854369562709),(382,1387139475112755220),(387,972864940955279495),(388,1031423832416788613),(396,11437260579666835849238),(400,6715326459403781218327),(401,1026913630484693016),(402,35062649212482430412439572),(403,104465886920854),(407,1107989974220185750),(420,15790962400338735677466),(422,2015401),(423,124825059254943575884357657),(424,1900727),(426,106113543676049),(428,12148129949),(430,1139536613699035293),(434,1008899235464798293),(442,10367462027677024051225),(443,138550546129052),(445,14905446628856175190060),(446,1819512527936544812),(447,1382790497985136106442319331859669843305480212),(450,106115154444447),(453,131407076245678),(457,106115691372716),(458,106115691282591),(459,262470492295739758674184388614),(461,7674638264415529607304),(462,105015642783903),(464,67102467358087024028598414),(465,1108016912255041711),(468,695753736548054181999693578248),(473,1062977069301235887),(478,108311694327940),(479,109411205955716),(480,116008275722372),(481,124804368744580),(488,7221379653189394876021174654615629),(492,76473265985273361384218793),(493,125358017388676),(500,2150190460839210870385628521054212),(502,15053002578593220976646),(503,67103352950438941372235908),(504,9076694401208206639236),(505,117661570228358),(506,126457663250566),(507,126458200121478),(510,15033221216),(522,10201382936),(523,12839492380485957165084),(524,12839492374438441771036),(525,1139510765578272796),(526,15053020595190753755202),(528,112709740839044),(529,12618104435501102194710),(530,732891939054790170753278222344),(531,113809252466820),(533,124825059254940277282226201),(534,120406322233476),(535,262472305868950137102397882384),(536,122060220833942),(537,8376892688969361202066576552402985),(541,15053034108739421585474),(545,1044941228167471268),(547,250089580634831885207498727444),(550,1107986125795221654),(555,108203214755541699263078479),(556,1139536614974202025),(558,67405731727066671241920652),(560,1139538264174731440),(562,1900759),(582,84627943571747290721992712),(583,59487456041162078251922751362305900582),(593,106115355779241),(594,29319587378422851043532822),(595,287229897618175665831286292509),(599,1531274456545656852),(603,1842030525603495980),(606,7261835529744121306507266079662116),(607,8412530547011919970436),(617,1540282755446259734),(620,232759024105024499357919133704),(624,1139540463600345245),(625,881448370657337264749968433157),(626,93091568007182266614915097),(627,990910129817165977),(630,9076798003793396162710),(641,1531279404817883218),(643,123709958062225),(644,10330428900450345598993),(645,11437512780696078508057),(646,15571099861),(657,124825944775242850146902054),(677,12101532530699741241369),(678,1139534415213011140),(681,119687567288493311217205314),(682,262472608284849956897687650308),(683,11363577186163293044765),(686,16980025408),(689,103367511418527590241263641),(690,1139516820811071540),(693,123706333118504),(701,129757876101316),(704,70126147164355531113824388),(711,124825059254940277282226198),(713,123709823770783),(718,139102919524565),(720,15436906723),(728,128106796458149),(732,17613609726801645310645872814238875652),(738,108203214782563847118798935),(742,972861642083852297),(743,1135037413527748780),(744,9076770979996407218326),(745,1139538264443338964),(747,1071984270166769830),(749,881451091183166767883663155268),(758,13208364209366676987945),(759,15089828501747556081668),(768,1071986468787191953),(769,119989097627488584571437060),(770,107598678058756989453492260),(771,122105418945716624359235621),(775,255041945254883214720590094356),(781,9335097462319832473764),(782,123709823844557),(786,1648378493358686254),(790,15571017941),(792,31133566511758590756814889),(795,71335183682455599869984942),(799,11437508280944943357974),(802,127555160875089),(803,12618036868861838139414),(812,1540287703248216083),(819,139104060407987),(840,99135754446456283975704613),(843,123709822853201),(847,135255501217945),(865,37729560787594175271162140981191099420358994108438),(873,1751936540138848260),(874,11437233557518174904345),(875,1769950938648330244),(876,128105319268406),(877,1787965337157812228),(878,130849199235121),(879,1823994134176776196),(880,1842008532686258180),(881,9924825742699498405954),(882,626466879183601087271725768860),(883,84628017358716988490416135),(884,15571026135),(885,31133308234806516242522134),(886,3514653),(887,3547445),(888,124825944559043676800860182),(889,14499618272979467206722),(890,1387155418165714969),(891,1499305),(892,3800484190580992409622),(893,2515281263158786803703400460992540),(895,1135026966690889852),(896,689132662241525788),(900,3514649),(901,3547417),(904,31435871794173688448458793),(905,108203214782563847118823462),(906,9297848145814540156980),(907,3547421),(908,99517749108884),(909,3514655),(910,3547423),(912,287228386387037615004250775577),(913,1319590975911280644),(918,10957658747847871692832),(919,12953436317),(920,3547433),(921,126035018231867610875183154),(922,130568490055422470280331314),(923,11363577185613537116185),(924,1535784104560877606),(925,1876151),(926,1139516820676837404),(928,2531609),(929,1860043277731553318),(932,2150190453584401461496005454520324),(933,8302039248048467902494),(937,3547447),(938,1013431976647655581),(939,2393557092255555536847344857432084),(940,959382182505652377),(942,35062427851553545898213396),(943,287233222348656069940919607316),(944,80273342496875),(945,12101532540045589946385),(948,16510623897),(949,287233524321834030322677874696),(951,981897982156013608),(952,1026900988382969956),(953,14610298737421724516418),(954,954843394345042004),(955,1612345298226176038),(956,864771401797632064),(957,1639378441399271473),(959,1134987379439861884),(962,2542497314087175180741930169586681014953115670),(963,126034354072493372568150057),(965,37782658488111102899331101),(967,954848893111279751),(969,1139541562441203888),(971,2109625640725028670359478737354774),(973,3481959),(974,130857722839121),(976,8302030241949530955840),(978,963850593599782998),(981,819735405523927094),(983,1035908187637710950),(985,139103322177741),(986,1139537161709469760),(987,1040432131183337631),(990,1540287703718486098),(992,123709555335327),(993,11437274090465718059046),(996,108203214782563847118823511),(997,1643850149081956356),(998,487343506729513891958630558711936555974697),(999,84628017358724685071810568),(1002,684627416702812184),(1003,1008886589873487968),(1004,841868142127126952721036771348),(1005,981897982156111924),(1006,1013430327178879133),(1007,1013429776952729733),(1008,1139536614571540648),(1009,7221300422609028972431230869250068),(1010,13134536697924198768681),(1011,107598382910851808959569961),(1012,419247152002633911266214393359402937663492),(1013,123709958062287),(1014,419247152002633911266214393359404347064326),(1015,1026940575633997924),(1017,12544240884268098887705),(1018,3383679),(1019,1540287703248265241),(1020,548888),(1032,25692699239114522872922132),(1033,68916741526723105849024660),(1039,1139533863979843612),(1048,815235655193903188),(1049,84626873647068672082255894),(1056,13134604256868827963477),(1059,10330424401798990340103),(1064,12617964804669589348377),(1065,2393557092255555563882138774683670),(1072,6267556756439696395874404699127828),(1074,959366238378991749),(1086,11363649243757330898964),(1088,11363649243757330931732),(1089,12101519022650443505689),(1090,1013429776952918153),(1093,124825649627337670324174870),(1094,2353014560199572512209739983388680),(1095,8707903660213745164501),(1096,103367511432038389123325971),(1098,107598678058756990325923876),(1099,31133308234805966352465945),(1104,71335183677961894102401192),(1111,262470492369558261266127536146),(1116,1035926876180766772),(1123,9076667379610442629270),(1126,139104999022685),(1127,983027758704023976657954193412),(1137,107598235332395619655786537),(1144,1477295583722504200),(1147,1013431976714764495),(1149,959382732328190084),(1151,287228385538433338920390615060),(1153,15973802213),(1155,93393799696301145501483044),(1156,11363446580124294914068),(1158,1013428677710053533),(1172,1139536056761712694),(1181,1139533863979843638),(1184,119688268305299409180672066),(1187,9335079443514820132892),(1188,15643230826159879274527),(1189,106114684649631),(1190,12618104422856248696854),(1191,3416421),(1192,31133418915270957560225817),(1193,3136194219649335025689),(1194,3383639),(1195,2810185),(1196,31133308234813112372609032),(1197,3383607),(1198,2547993),(1199,2393477854722759352341153754300436),(1200,292179541343341012447041626134),(1201,2941225),(1202,990909030103941189),(1203,122060220833927),(1204,2810137),(1205,2393557092255444856382902600122385),(1207,1540282755446104086),(1209,93694961032856553415680031),(1210,12544308438262644121620),(1211,2398324448454548594696),(1212,16980123831),(1214,11363568183911840456729),(1215,945894392933638166542572634174),(1216,1067452076055625780),(1217,16980418780),(1218,16510673125),(1219,108203214782563847118823494),(1220,33551491928950896100589612),(1221,35667038335313450161856519),(1222,2924887),(1223,1892581),(1224,12654903335411828523040),(1225,12654988898856275050516),(1227,123709823844447),(1228,2941271),(1229,990910679572062229),(1231,3416405),(1233,1139538264443338948),(1234,250089580634872418703857844229),(1236,8458066897759923964227587458506773),(1237,7261914758208941015404388179845157),(1238,16980123822),(1239,2535563671855448907461402672087084),(1240,1769687),(1241,1769655),(1242,2015461),(1243,1022438075987951764),(1244,3416373),(1245,10367606128570307854356),(1246,2793781),(1247,2352969988615760595349256127414292),(1249,2924885),(1250,2353017036080758018233946767392788),(1251,15571099863),(1252,3514709),(1253,210474592166826171374978236436),(1254,8302007728899599098006),(1255,3383655),(1256,2941285),(1257,9335065933273479381197),(1259,1819512527466643500),(1260,1769651),(1261,1540287703248683030),(1262,12953567401),(1263,12544348966810663952413),(1264,3121509),(1265,15571149016),(1266,9076622342513382047892),(1267,2531625),(1268,11363716812595349856276),(1269,302093036956018501051574894614),(1270,83572547723273),(1271,262468981064678267941168398340),(1272,1783483730447679532),(1273,16980025518),(1274,1900775),(1275,11363716797751875772452),(1276,100617461989524),(1277,1540284404713799750),(1278,255046176679719306660401168406),(1279,2793801),(1280,1139531116677685405),(1281,93696104730989123407880230),(1282,1396151622304178214),(1283,16979968157),(1284,93696104843579114092019731),(1285,37480722203628425615786021),(1286,3514711),(1287,2810167),(1288,89464347867010257324916761),(1290,14295687321),(1291,1026926273861558336),(1292,12617996332616766767159),(1293,227806659411186194648897060872),(1294,1400671166997774358),(1295,1139538264443338916),(1297,28412966809694825110355993),(1298,3514697),(1299,12580931677442910879752),(1300,106114684543133),(1302,810733700538114069),(1303,7969952822021810364549),(1304,15347943288499343622152),(1305,1044960464587194392),(1306,9298230997419579277484),(1307,1112507869511753861),(1308,12101519014403300991001),(1310,84626873593025476285349905),(1311,117658348167263),(1312,1026919676791791668),(1313,1026920776303419446),(1314,139101174423702),(1315,1108008667998486680),(1316,12101532525202183102489),(1317,12953493678),(1318,75566055071195379098968221),(1319,11437512786193771044886),(1320,11400340056725499576328),(1321,12101532534548031938567),(1322,886400735498763035595321565225),(1323,864791196093325337),(1324,93090424309049696622772249),(1325,16510542037),(1326,105565196656692),(1327,1108008667997995093),(1328,3481929),(1329,12138209819673881657352),(1330,92368640614409),(1331,767553956484439344097144332313),(1332,105564391350312),(1333,864776896871931929),(1334,1761493),(1335,2793753),(1336,102762974748764479068676164),(1337,6896643234174050055772321172045844),(1338,2810165),(1339,3481897),(1340,84626873593025476285333521),(1341,10367601642015057035286),(1342,33249297426094277419196438),(1343,215427259092119380839597547540),(1344,1540284404713824326),(1345,215426352397754669868924583958),(1346,138551351017569),(1347,130869356172006858332340249),(1348,2150158273491163044394182490865668),(1349,762606126775057607192802918405),(1350,864791195288018969),(1351,574472489769213077312093102117),(1352,84931318724783519685705748),(1353,2352898179328105678217057820377096),(1354,116561118240852),(1355,8560320698775009263749),(1356,138550679707702),(1357,138552692973652),(1358,89464237146016167200342024),(1359,999903581552361495),(1360,963862685744357416),(1361,869295344537821334),(1362,1139536614571671721),(1363,3579060210201176481821),(1364,255046176052530008154142220296),(1365,12544240880419607183380),(1366,1107986125592780823),(1367,2548009),(1368,936841641494454414),(1369,1477295585937391686),(1370,215426352397781691466688806934),(1371,11474397262193998839828),(1372,972894630654976148),(1373,262471398990104467994314973190),(1375,93696104843582412694151187),(1376,26297162157928486757777439),(1377,10957618198956470337544),(1378,106115154444445),(1379,9076667379610442522774),(1380,15571099801),(1381,102767107247278954608328724),(1382,1049433282452955268),(1383,123709958094993),(1384,96716463925153882192478225),(1385,287233524912174886024647409672),(1386,42041906553441637925973017582591311892),(1387,1843415),(1388,106115624247441),(1389,6715317487940734992405),(1390,102763306875727298473205780),(1391,12544348967910376710169),(1392,981897982156128310),(1393,1892568),(1394,106115020087441),(1395,74659582049377999683526804),(1396,15503990937),(1397,287234733948715503539032981512),(1398,2150128559605231334346751075393563),(1399,767558489734897463723628347399),(1400,10330428905398617710614),(1401,257522661737870855769774653481),(1402,12953510045),(1403,16510623957),(1404,2015463),(1405,231),(1406,127008962560166),(1407,963857191877664901),(1408,981901280825409620),(1409,12953567405),(1410,1535784652907249672),(1411,16980025441),(1412,129756332163183),(1413,138552827191382),(1414,1747464832456163372),(1415,103367511432038389123571731),(1416,108203214755541698256355366),(1417,9076811514592278274246),(1419,138553900974177),(1420,12953444519),(1421,1040432130981879953),(1422,37480722203628425615786028),(1423,2393581855892524277896355246293014),(1424,262470492037476332793527459884),(1425,13134604256868827963428),(1426,3481957),(1427,972877037260972165),(1428,59489240650537402473281080076882337830),(1429,84628017399257631876653064),(1430,1135013221117165596),(1432,8264952076524132671509),(1433,14905446628855839596585),(1434,106115019800604),(1435,118757524684933),(1436,1013402285403193384),(1437,28317776302989068642133190450579977017154502541316),(1438,309521885896220999690804895785),(1439,107598678076773038438522948),(1440,9076843046387409543207),(1441,119302783664152),(1442,292188911588520833979833827348),(1443,124806717800596),(1445,17614319630945720442027993338986151940),(1446,129756332302511),(1447,15100993689),(1448,257522661221316971963724644374),(1449,3210116305583805472793),(1450,12101532530699875459097),(1451,135255501316309),(1452,10330428905398617710612),(1453,13134644787616005505101),(1454,8412679160296561352741),(1455,76170185763930494244798588),(1456,2109509262572796317218077564633096),(1457,8117535783463230546077),(1458,13134604256868827963460),(1459,767558489734897463723427094553),(1460,15100870713),(1461,127557308907629),(1463,9076843046387410460847),(1464,981902380337037398),(1465,886400735277397600362400391175),(1466,1035947774888738918),(1467,257515709196760802960007675912),(1468,12101532542244747280389),(1469,92363339276341),(1470,732891939128536614101445804040),(1471,881448370657337264747552546852),(1472,127553549811736),(1473,16926990787607296603267080),(1474,8412688192243149996164),(1475,1134986279256858705),(1476,68915449876284992429301785),(1477,138551350796352),(1478,3791284592382553820997175614332801686924861446),(1479,1876184),(1480,105565330874422),(1481,2941239),(1482,108505446021268330798006310),(1483,153521491862174761383691993096),(1484,2109531549725297279084583350173704),(1485,26297272815875479358873620),(1486,120960709206164),(1487,15385107033861393260612),(1488,15101255863),(1489,2109509262572796326225276819390472),(1490,108505593847455487841943602),(1491,8707908163813707776168),(1492,138553766740065),(1493,9297978721614351212598),(1494,123157382438964),(1495,287233524986002393616418635796),(1496,936844940431990924),(1497,232759024658426834214059188244),(1498,7895918079571503816727),(1499,93997819650028871591690248),(1500,35666521794937144459304985),(1501,130307430326404),(1502,123157517148214),(1503,1008926177124515936),(1504,981897982155882520),(1505,15571001497),(1506,16510541977),(1507,1761433),(1508,2393596711475411674350242536931350),(1509,129755325522001),(1510,104465885880343),(1511,262470492037476332790507159556),(1513,762606126775057607192803090452),(1514,19608222563471558884526942178773352473),(1515,1044931881915957381),(1516,139105000005852),(1518,534854176681308411147693768848),(1520,138549739921448),(1521,84626873647068122326442006),(1522,954848886466486293),(1523,1139516819871531048),(1524,129754184147025),(1525,7707625167042290613445145177653268),(1526,35062317171089103640510484),(1527,129659360427713059084247062),(1528,3800484189481279455252),(1529,1112506219103461523),(1530,9113736533434378395812),(1531,30528513184525032068685841),(1532,70126220757663846895968406),(1533,990910679573217413),(1534,84122572750871),(1535,15089819494548301324294),(1536,68915449876284992362192921),(1537,3800484193329906098198),(1538,11437373172956055117849),(1539,1540278906819698713),(1540,125909249401001),(1541,3800484194429417340950),(1542,2109625640725028670359478737354783),(1544,69519950026403262925840521),(1545,9076770979996205965462),(1546,123705327009940),(1547,1044952223686361241),(1548,767558491468922935149192454185),(1549,15200639565083328266260),(1551,123709823778969),(1553,12654718649889257062408),(1554,16510525593),(1555,1112516666678870180),(1556,107598678076773038438522916),(1557,89767022205905669219328041),(1558,12618104419007622209543),(1559,107598678058758090038738980),(1560,107598235332395620796637225),(1561,71952842199210164903807937833893027878),(1562,810733705034899477),(1563,232759024105065044949107679240),(1564,8412399899736201928725),(1565,8412526029114077519893),(1566,12483698857),(1567,84628017358723585962909721),(1568,59488916131983744046693912907222417414),(1569,139101174309023),(1570,38091702324812003203724737907374208594411541118982),(1571,1032477055450162667136184107085),(1572,8302039248048468779060),(1574,84122707066889),(1575,106114214781085),(1576,292185285143112390618135429128),(1579,14610298722576773791788),(1581,15369699497),(1582,3800484190580791099414),(1583,1873554624288948232),(1584,8264843990133075779605),(1585,5829873772402676318229),(1586,1107986125795016852),(1589,11400340056725499592724),(1590,4624835083109372783522267527430164),(1591,9335097462319832473769),(1592,9076843046387410395302),(1594,11437373174605322559513),(1595,123709823844497),(1596,6308121575646999736722299201699860),(1598,2150158272886700134584116373004294),(1599,12581062295028123451421),(1600,9297920205609078169724),(1601,2150175607069896720337864199553028),(1602,76473044408106815045443605),(1603,76472970621129420695609365),(1604,35062649253018675484205076),(1605,257522661221316971963724513287),(1606,12618469210577439219737),(1607,106114684592287),(1608,4665399898689308347188571814412296),(1609,15100879001),(1610,93697912764109926076661782),(1611,31435281412781740535119879),(1612,2150170653798582344832527269773318),(1613,1914087021606387720),(1614,56662988437815986619910659068509192217),(1615,35667149065317488119111742),(1617,125908309942441),(1618,15975272215088604815385),(1619,391859900516835353),(1620,1044928032550994016),(1622,160632552757401940099660248530438292946964),(1623,15369429161),(1624,126456051982423),(1626,3210116310531607797785),(1627,15033958525),(1629,16510656681),(1630,138553498501185),(1633,5756068766866458976280)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2677568 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7841f184331835 0x20bc44e833502e6 0x1a424882df0116 0x20f2045c67b0ff2) (w 0x5ce347869b0bd6 0x78617b83691869 0x87633d81ed175d 0x78410e89b51075)) (q (w 0x20a4416868f02e6 0x1a3c46c41738922 0x23620f0c69b13ea 0x22c4bc81e10bd6) (w 0x23623d808c8777 0x137e2f585f1126d 0x12443de80770f21 0x1526347841a8a6f))) (q (q (w 0x152434d85f11251 0x1a042ac85370ab7 0x14de06a83bb0116 0x14dc2a48769103d) (w 0x1a4045817301aa 0x3224553855a8a6f 0x22c33d855907c6 0x2b222adc5370776)) (q (w 0x226c46a821d0db2 0x17c449645a58922 0x1a3c453869b043a 0x14dc2ad85a5169e) (w 0x1a424881730776 0x17c447541738116 0x12443de879100ee 0x23b210ec5590d02)))) (q (q (q (w 0x23a434d821d0bd6 0x20bc4658b4f0d1e 0x2aa045c08b02e6 0x16a43dd87b10e62) (w 0x20aa055c59b03da 0x1e6c3e6417386c6 0x1e443ca894f14c2 0x29044fd86770b36)) (q (w 0x124444c88bf1182 0x17ac461421d87c6 0x1da41b189b5043a 0x290457943bb8d36) (w 0x3f460a45379182 0x1244460821d18ba 0x168c4c088a0843b 0x85c10e855b8be2))) (q (q (w 0xd8c44c88c31166 0x1974345868f06ce 0x87635781730776 0x1696460867718d9) (w 0x230c45982170ab6 0x1a3c1b383631132 0x5cc1dd865d0d16 0x1a4357821d017a)) (q (w 0x1b445a41738116 0x22e045817300db 0x43c5d9858317d9 0x5ce067867b0ab2) (w 0x5ca10ec1d71479 0x75c53c4173866e 0x21dc1aa885a8777 0xd0c00e43559036))))) (q (q (q (q (w 0x50c2658a5e8ab7 0x1baa2c1c57f0116 0x19544e246a3821e 0x43c65646a7888e) (w 0x111a362c0cf0cf6 0x111e16f80cf0922 0x1cdc385823f02ad 0x2534430821f0f32)) (q (w 0x19ec248810f05be 0x308c4a6470f819e 0x55c36187028e4b 0x1cdc0f3823f096e) (w 0x21841c4838d063e 0x43c16f86c518f2 0x33c33d86810922 0x7b41e586a6896f))) (q (q (w 0x12dc38746a78cf6 0x91c3c844b78d02 0x33c340849109a2 0x308c4ed424787c6) (w 0x91e25b82468d87 0x91c2b38561072d 0x1b0c08681030ed6 0x2364123c3e300c6)) (q (w 0x19ec24886a7096e 0x1d457c855b019e 0x1b145a9889a8d8b 0xd5c16746c58ab6) (w 0x1c92167c3990762 0x1c3e34081090ad2 0x1b123cfc3b5072d 0x43c62e46c592f2)))) (q (q (q (w 0x1f3646188b3042e 0xd8c40fc3691459 0x230c30788b2904f 0x2bec413836310df) (w 0x1b145f386c50922 0x2da419e88d4904f 0x209e413801d110f 0x1cf606483630e79)) (q (w 0x230c36180fd1489 0x12440318afb06c6 0x291c5f38b690e7a 0x12a42c186c5104e) (w 0x22c0a180690996 0xf8c55385488b07 0x1a2c045817311b2 0x22ca0b9c5830d1e))) (q (q (w 0xd8c2ac88c30d46 0x15922a4c68f0d16 0x1a3c0458549067a 0x5cc5f381730b06) (w 0x111c25b417380d2 0xbf22a4c55b088f 0x16a42b2c7bb0dde 0x7b42cd8ad50c12)) (q (w 0x12442a488d911ae 0x15262ad80cf0cf6 0x4242b481b70ead 0x124412346a38d02) (w 0x236403a80cf0cf6 0x196c2a485a3096e 0x156c2c1868f0d16 0x226a123c0690116)))))) (q (q (q (q (q (w 0x1a42ad82471772 0x160c34786810116 0x15a41c78852848f 0x124440f886e8a93) (w 0x22c347868b06c6 0x1a444382470b06 0x5cc2c1868f0116 0x5ce034824717ce)) (q (w 0xc7a123c9090fd9 0x43c33d82df18f2 0x227424886a68b07 0x1a4045855b019e) (w 0x18c39246c582e6 0xb8c52c473d8d02 0x135c1e288af151e 0x25542f4859f0966))) (q (q (w 0x1c1438188ed133e 0x1cf42b081570d86 0x19ec470849110c2 0x18c4758681019e) (w 0xf8c4c288ec8e7b 0x12c43c1895509a2 0xbdc3f084910a22 0x1b1447586810cf6)) (q (w 0x5cc04580cf00d2 0x133c1cb876a8eaf 0x40c3ab85670ac2 0x1b14031873d021a) (w 0x19ec470889d0922 0x1a4045855b019e 0xe5e0b9806d02e6 0x85c03680cf0b05)))) (q (q (q (w 0x1a3c47688cb151a 0x22741cb867d0d16 0x1a6034808b02e6 0x22e06a836910bd) (w 0x24e4062c3cb0189 0x124404589b502e7 0x1a447785fd0bf2 0xe5e1b188c48117)) (q (w 0x22e03488ef0116 0x6122c1c6850b89 0x1efc2e241858cf6 0x17ec2ff8491030a) (w 0x24fc46d83970bfa 0x22c33e868b0d1e 0x53c034c06911de 0x55c20188508117))) (q (q (w 0x17163a08156872f 0xe3c42e81bd031d 0x310c43c824906d2 0x23642ac85e51156) (w 0x1b16347868b0cfa 0x1b1239ec3670419 0x1b1604580690bbe 0x177c4978ac91079)) (q (w 0x1a2c03485dd0d8a 0x174c49b46c58116 0x1a2c32e85dd0952 0x157455388c08eaf) (w 0x1d5c2e981b107c6 0x197403485dd0952 0x28ca0d8c6c50116 0x12a436281b10ba6))))) (q (q (q (q (w 0x22c32e80690bba 0x255419b83968363 0x1e343c188c30e16 0x3241e584b30f6a) (w 0x2364087836910ba 0x1a3c34580690922 0x177c33b81b10116 0x174c46b439780d2)) (q (w 0x1a3c32e84a9194e 0x22c0d883970bba 0xd8c46041b180d2 0x1a42ee84a90ba6) (w 0x22c1cb81b10cba 0x23ac2ee85d28363 0x197403484a90bbe 0x22c0d8868b11da))) (q (q (w 0x103c4ab8a1880d3 0x6c631386328117 0xb7c1cbc1190a91 0x1762362c6890a93) (w 0x128c1314047808e 0x1d5e15683b08947 0x1d3c53b879b0979 0x1ec03c47b583da)) (q (w 0x614462407b832e 0x209e3a082fc903f 0x21b2430c6291359 0x21be07e810917f2) (w 0x18f2443c2d70c79 0x1b3403448898c2e 0xe6e164839a9127 0xfca46ec6cd1259)))) (q (q (q (w 0x164c2eb8bf9026a 0x18d2485ca07045a 0x18a4638829f853e 0xe0c3da8c189223) (w 0xcfc416883d123b 0x24ce2f08c289253 0xa7a4abc62b0c65 0x6442bd429f8552)) (q (w 0x2e9a0c8c5f10b3e 0xaa62f886110cba 0x26d24b6c1cb10b1 0x1c4442d49718552) (w 0x7b4058471190ba 0x20f2058c5e50cf6 0x72c51340998132 0x1a4288894712ea))) (q (q (w 0x18421a847c92f7 0x2bcc207840b0832 0x17ac04c841987c6 0x4e43c087a306a2) (w 0x3543b387f914a6 0x1a9c1e58787019e 0xcfc35784910bca 0x281a4c2c30f00d2)) (q (w 0x1fb442d8995851e 0xbc0ad89090396 0x1e344cf870b0dde 0x1fb64808939067e) (w 0x281c1b886291215 0x13440868c989217 0x22bc340849109ae 0x26e44aa830105c6))))))) (q (q (q (q (q (q (w 0x14640ad87050e06 0x8aa26bc67b0396 0x1fbc30b8461090a 0x17bc3d1852d09fe) (w 0x132c48589370d86 0x164c50389010d5e 0xcaa115c92d10b6 0x13fc3f786170cce)) (q (w 0x3f42f787a30a5a 0x164c11584df0d86 0x135c42d8a07073e 0x12c42598439079a) (w 0x18c43b897b0fda 0x20ec61d86811736 0x24e4480892d169e 0x1abc248868f130a))) (q (q (w 0x8ae034833f0cf6 0x1c4221cc9f51251 0x31c2230c5110a86 0x1a2c2f587e50b32) (w 0x83c3a2892f164a 0x281450382ff097a 0x7b446a885905be 0x1e1c3df872b0e9a)) (q (w 0x12a26bc5e5067e 0x2ccc46c82550b9a 0x1bbc17f82e105be 0x2c43f384170f76) (w 0x118432d86bd0c12 0x10e427d89e30d32 0x2f40f6867b0d5e 0x1b7c39580d5019e)))) (q (q (q (w 0x4e43d180d70186 0xf2c3c3876714a6 0xcfc2f286a700ea 0x2c6340849100d2) (w 0x16440b0856f1109 0x293c43c80fd0b2e 0x106434088d90a92 0x17ac494846109f6)) (q (w 0x1e8c34084d70162 0x1d9c52981390f02 0x33c06a87870e9a 0x179435383cb017a) (w 0xcfc33d86af0922 0x224c115807500d2 0x13444a389968163 0x1d4439f8a0d0aae))) (q (q (w 0x5861f18c190866 0xcfc24885dd09be 0x24b41c182df0d12 0x178c0b0441780d2) (w 0x13ec20b89e3126e 0xb7c25b83831076 0x24e446b892d0d12 0x124419f822b0162)) (q (w 0x212a058c89300d2 0x6c413041618396 0x56a0d8c6bb0b1a 0x21a4385890b02c2) (w 0x132c3ec870f0f1a 0x586460867700d2 0x704115c3dd09b1 0x21a42eb85690212))))) (q (q (q (q (w 0x281c485822d0c52 0x278c0d88161145a 0x20ac03484cb0bd6 0x2ffc21d4161969e) (w 0x1dac575810d0ace 0x324429b859b18a2 0x1a040b088c31172 0x12445a7882b00c6)) (q (w 0x19dc45f8a41116e 0x169a0b0c8c10bca 0x14a44a786d3161a 0x89c3df811b022a) (w 0x7bc2d2877718ba 0x442cd821703d2 0x2bec46187cd0a6e 0x17945b481611166))) (q (q (w 0x230452088bf0cee 0x224c05888c5116e 0x464b886af0922 0xf8c025859b02ed) (w 0x17742f588ab0d0a 0x227c456849106a2 0x2a7a025c30f0796 0x20240aa839d012a)) (q (w 0x189c5fb81cb050a 0x16342c4876f1092 0x7429f85310a86 0xa5436340b1819e) (w 0x2b3c1be8551075a 0x7dc40486df0fd2 0x2fdc0e5865105c6 0x242c424881105fa)))) (q (q (q (w 0x227c45684cb0162 0x22043c187f502ca 0x1a0401788670dde 0x1a43c6870b015e) (w 0x19ec06784b3133e 0xbe248801d0796 0x278a042c5df0109 0x21445585eb005e)) (q (w 0x12c4538b4f1052 0x68a017c89f061e 0x102c26884710aa2 0xf8c03b87670f22) (w 0x229c57d88ab0bbe 0x1a2465a88291126 0x12441e5802f1136 0x22a2017c89900d2))) (q (q (w 0x46008802f12e2 0xbe304890705fd 0xdca025ca0f09a9 0xa1c30d40778696) (w 0x2be1a78702810b 0x214c3c886550035 0x1a241e58491129a 0x2c60f382fe8037)) (q (w 0xc220b0c11b0341 0x1784471417785d6 0x9863448a088343 0x293a142c689157d) (w 0x1a4c5b742958d06 0xc261dc89ee85ff 0x2a2a1b9c4970ac5 0x1a143e4437d8cf2)))))) (q (q (q (q (q (w 0x10662f28c30882f 0x3062219c33d14cd 0xcd40b544398d0e 0x10ee33b84e282d7) (w 0x30b217dc67705f5 0x19dc56944b78d12 0x138e342852289af 0x22ba291c3351855)) (q (w 0x2404b452d876e 0x14de344898a812f 0x25821f4c3b707d1 0x46c6454549820e) (w 0x162633f8c9e8ac7 0xe5a2c6c5f10ba5 0xcd43da43978d12 0x17363428bc88b4b))) (q (q (w 0xf422e9c6771389 0x178405543d18cee 0x87e344821e8157 0x12f22f7c5df1355) (w 0xcd40da44bd83da 0x186e1da8c44836b 0x1a842d78bfb07b5 0x13d432f84c10892)) (q (w 0x2bdc32d853b0d7a 0x105e2ef84168b5f 0x18c221cc3350871 0x19e429146318796) (w 0x25e21480968a47 0x2aa351c0c90d45 0xcd425e40ab8cf2 0x1a9e03187ce897b)))) (q (q (q (w 0x1132387c3cb1555 0x8fc3a1471181fa 0x1c3c5f8876b0f06 0x19742c647438cee) (w 0x1ce4387458d936a 0xe0460647398922 0x140628086fa8f03 0x24ba37dc6cd1071)) (q (w 0xaec5cc47a38d9a 0x1c440c347b5839e 0x137c1e5867713e6 0x27ca388c3510d1e) (w 0x1c4436180fd089a 0x1daa388c4910d1e 0x1f2646b8a430cee 0x23641f185e30b1a))) (q (q (w 0x1244254871115f6 0x1c460318069068a 0x14b449c8afd127d 0x214410784b307ba) (w 0x1c3c18c82850c7e 0x15844cf895b12aa 0x183c39287050e06 0x1c441c1810f0d4e)) (q (w 0x1a4248834500c6 0x8fc39c452d8d02 0x1d0a11fc49117e2 0x1e8c1f188dd0796) (w 0x1a424883510bba 0x183e57d84a90b1a 0x15642f2823f18a1 0x235446b8a4311b2))))) (q (q (q (q (w 0x12a42c68afb0c1e 0x1daa307c6810922 0xf2c33b823f07c6 0x163457d883b0132) (w 0xd442ee84910952 0x183c2bf852d169e 0x1b6411f87c88e23 0x177424884a90b1a)) (q (w 0x1a2c35088d907c6 0x1c44416876909f6 0x237211fc52d0c1e 0x2bec3d182170e72) (w 0x8fc03484a90b1a 0x174c1088b4a8e23 0x193435487c30876 0x195406c464d8ca2))) (q (q (w 0x107421b80c50b5a 0x1dac205805b0dc2 0x1d4c33b85e50796 0x1e245928a610f1a) (w 0x85c39c405b8e1e 0x207206cc83d1076 0x21743d781cf060e 0x9263de84d50492)) (q (w 0x105c40e81cf08c1 0x154435f85070b22 0x82c18680df0492 0x1a424883ad164e) (w 0x31da124c36f0d02 0x207430f848b0f26 0x118634087bd0d8e 0x141c02d83e31039)))) (q (q (q (w 0x11842a885610ace 0x193412482b30576 0x2c9414284b716ca 0x1d4c4aa89cf0fea) (w 0x1e343c1878902ca 0x12441e586770e1e 0xdb40348383061e 0xc1c3da881a80b7)) (q (w 0x2c9c02680df0ee2 0x21dc07e816702c6 0x85c1f187810f2e 0x177402d84df10b6) (w 0x13ec1b786610d42 0x1fe424880d90ed2 0x1c4457d80690706 0x12a42c6852d047e))) (q (q (w 0xce45b4860e80b7 0xca202dc06900b6 0x1ce4107836d073a 0x22ac175868f1152) (w 0x20a45cd88670b1a 0x2bec44988a7169e 0x7403484a91136 0xdbc42440d980b6)) (q (w 0x36400e8a7f0396 0x2bec45583e300d2 0x1c8c0fc423f80b6 0x3143a9827d050a) (w 0x166c3b5878d0026 0xf2c33b870f17e2 0x4e248856307c6 0x1774009858d1151)))))))) (q (q (q (q (q (q (q (w 0x8fc41484fb0d42 0x2bec4558893114e 0x7444f80d90706 0x12a400882f700b6) (w 0x17f439a401380d2 0x30141bf87530bfe 0x124416f867b0306 0xc3c03a83830d02)) (q (w 0x5ca02dc10f0d9a 0x31600085f90bfa 0x100c06ccb650001 0x1e244aa8b2510a2) (w 0x19dc38781870f06 0xcec08784910796 0x75402f815a82e7 0x61e2ef81e08307))) (q (q (w 0x18f20fcc0690002 0x221a11fc3d90586 0x163446b42498916 0x7e625481f906a2) (w 0x7e60fc835111b5 0x12442ee85f50189 0x6c427086e4818b 0x18fc25941b193c6)) (q (w 0x1b0c3cc84070ea6 0x9f6087849113b6 0x230435789810361 0x22fc64e827d1186) (w 0x2974462815d1182 0xcec02d81730706 0xe9c24886af03f2 0x61a02dc069018a)))) (q (q (q (w 0x23720c3c069018a 0x1a425481b18b1a 0x13ec5c041f9830e 0x1a4062819d03f2) (w 0x1bdc46d41f980b6 0x7e603481f90002 0x5e213ecafb1185 0x16c37d85df0d9a)) (q (w 0x1e2459280d900d2 0x12441e586770e1e 0x1b34191417980d2 0x5e403484a90b1a) (w 0x208a0bcc01300b6 0x4542ab8221132a 0x12dc16f8333134a 0x25544158295140a))) (q (q (w 0x1e0c65487530dde 0x124438785df0f1a 0x1fe403480c50476 0x8862bf81f900b6) (w 0x2724552851112e9 0xc044088747078a 0x20ec16f83330cf6 0x88403484911056)) (q (w 0x5e4564883f0002 0x4c062805b03f2 0x224c1fe405b80d2 0x1e2459280d90bbe) (w 0x12441e586770e1e 0x12a465188dd00d2 0x5cc41e417980d2 0x36403481870bbe))))) (q (q (q (q (w 0x19dc3878789164a 0x36603484910796 0x24dc42d833b025d 0xdbc06c88d71076) (w 0x5e41a88ac904ea 0x4c062805b1946 0x12f2009c4a900d2 0x25ca02dc9cf14ee)) (q (w 0xaa434e40c5871e 0x4be3ad83ac81b3 0x5ce1ce82a302f5 0x5e63c68c330f05) (w 0x5520bdcb930b91 0x1bc438141878396 0x74c0ec882283f3 0xfa42b084d483b3))) (q (q (w 0x1d343a88c47141a 0x85c2f087970632 0x2f5432a8a828443 0x3182142c10f0d12) (w 0x4c008889306de 0xe1c0c7892c8547 0x1a040dd81770ad2 0x224c42c87d710ea)) (q (w 0x3f4090812b024e 0x441d3836f0572 0x1a3c00980bd00d2 0x162455d41218546) (w 0x49e2f186310ac6 0xdbc497892d10b2 0x12442548afb0b1a 0xe0c49881430ff2)))) (q (q (q (w 0x224c45388d500d2 0x4c15180110242 0x4ae32085c88243 0x20ea04ccc850131) (w 0x26462e8177990e 0xe743db8329041e 0x82c07e827715fe 0x27e4632835b0e32)) (q (w 0x1244265868f05d6 0x4842bf8013017a 0x441b78adb0022 0x2b9c34e40998026) (w 0xb24402418f89f6 0x82e23884790c76 0x14440ea8acf1009 0x18a410584d716ee))) (q (q (w 0x159c2b0877313e6 0xc3c03a801b0aa2 0x43c2f580690706 0x2442105c3cb10be) (w 0x198c4f982a38d6e 0xf2c64b86db0416 0x2fc031885b0bca 0x1d424880cd0192)) (q (w 0x82e2f5868b061e 0x195417286070091 0xf7434880488593 0x83c63885d70b32) (w 0x1d4c53082c90636 0x1794281878d0f12 0x126314828f0796 0x1344f6848b0735)))))) (q (q (q (q (q (w 0x2aec1ef85670116 0x46c36f89f30092 0xc3c03a86890922 0x17ac34580690706) (w 0x20ec1e585e5107e 0x82c41180c101a6 0x2f40c7836f16d2 0x14dc36f80488117)) (q (w 0xc3c03a86890922 0x14e0298c968093 0x159c00d86630545 0x27cc02480531576) (w 0xf2c06980c10116 0x20fc41d88230bca 0x2da424885eb0416 0x1a41c1830f00ea))) (q (q (w 0x2f41b7818f0d16 0x20a406488488037 0x46410587848093 0x2da400d8c630ad2) (w 0x12403483830d12 0x6e05e836f031e 0x216c42e86770441 0x32405f810f10be)) (q (w 0x14e3448491019a 0x15a408c804b0365 0x49c41e404b8d12 0x14c41f883b1046) (w 0x1d41c180490036 0xdbc0c78099061e 0x2da400980bd0922 0x4600880690242)))) (q (q (q (w 0x2d4200dcbb70631 0x1632024c2170bc6 0x2ca2008c0110952 0x1e643ca87530f36) (w 0x4c3668b3080a7 0x177c13e408b80d2 0x44462815d1876 0x8fa04cc013019e)) (q (w 0x150c25486af1302 0x26461a8a070b46 0x33c462815d0bba 0x266009808b0022) (w 0x19a42c58a4d1781 0x31c431d85930cc6 0x2b8c1148629104a 0x138430b82c30d16))) (q (q (w 0x177c41e86c5140e 0x20ac1998c350a86 0x42ee83510312 0x22c0088069107e) (w 0x8fa060c0990026 0x30441d8a070c22 0x26441f80010bba 0x12a4034808b0a86)) (q (w 0x22e0098c350022 0x4c05e85df0175 0x1a434084a90362 0x4404582750f46) (w 0x324c0348bad00d2 0x42045c0110116 0x177c013409986ca 0x1b344988ca9125a))))) (q (q (q (q (w 0x22c2548ca305ee 0x17dc04c80690022 0x32442e40278022 0x43c41f4099907a) (w 0x5dc2ef86f90002 0xc3456d81e50132 0x1a6c1a8866106de 0x1a400980bd1592)) (q (w 0x9c13a84a91946 0x1efa009c0110116 0x105c33b83cb173e 0x42fd893f1272) (w 0x328c13a80130bba 0x4404584a900d2 0x22642f288c08023 0x122c5b587e28027))) (q (q (w 0x1c1440a89b9129e 0x2d840ad82b30576 0x24542f281ed00c6 0x9e48b88bb1146) (w 0x2a7401682e10445 0x26e44aa8a770606 0x1c0c38382b5056e 0x7b40ad8b610e0a)) (q (w 0x24b449880630bca 0x26e417e402d914e 0x1a4c5ab406983da 0x24b433c802c8117) (w 0xb634085bd0116 0x9c0168b57117d 0x242a016c6930022 0x245443888550a86)))) (q (q (q (w 0x2ee58d8a068117 0x30643a881910b2 0x7540e5808b16ae 0x2a4a069c6930382) (w 0x24b445f806303da 0x195c3218b57114e 0x132c0698027005a 0xc0a013c6930022)) (q (w 0xb6171810318d6 0x18c12a80690e55 0x223c27e412183da 0x49e57186110fc2) (w 0x1f840938b570321 0x49e2f4868b0c22 0x5de29a85450edd 0x29ac43680bb101d))) (q (q (w 0x2ee0eb81c31196 0x9da0c4c0691461 0x326c38341918542 0x14ec2a188548363) (w 0x88621f83da8417 0xa52111c2e10601 0x2f4a114c70312b6 0x43c114423f8cf2)) (q (w 0xa8615d82548453 0xf54005800d0779 0x8b450342a387ae 0x10441e48a88845b) (w 0x127452642b58826 0x252a15bc5470d56 0xb261b3835705a2 0x15a426c862903c5))))))) (q (q (q (q (q (q (w 0x18c503822d0212 0x215426580d30116 0x754284408b8022 0x78e087832081a7) (w 0x1fe436986fd01b5 0x1b6c08b88ce81b7 0xc8624c8b0e822f 0xc8e1c682111405)) (q (w 0x25921b2c11b15dd 0x1a60348787017a 0x184449681ed0b51 0x266c17e436d8c12) (w 0xa9c4d6437f8f0e 0x7c4350439b8762 0xf5624e84c083e3 0xb7c10b81f902a9))) (q (q (w 0x29dc00a43d7821e 0x3441be818b0e8a 0x16941b282610dae 0xb7c0f685e10b36) (w 0x161a00ac335042e 0xdf628886bb0f3a 0xd5e1ab82d10761 0x26e44aa84230601)) (q (w 0x31c0aa87050e06 0xb7c0878337039a 0x25bc321830087b3 0x1c0c4dc895509aa) (w 0x2f3426943e98e0a 0x29843b2879509c6 0x13045fd8bba8807 0xfa61f481548847)))) (q (q (q (w 0x255412386430f79 0x56c38287031372 0x11860e680c700c6 0xf3c1ef85150569) (w 0x11ec04684110b0e 0x242215ac5e500c2 0x1f4436b826901a2 0x193c363829d0c4a)) (q (w 0x134c26a845b0062 0x1c6c50687fd0352 0x1d4c0b6816f1372 0x25cc07d874d0ea2) (w 0xb7c1c78119066a 0x29843d682b48063 0x1d4207dc7070e16 0x464602833717de))) (q (q (w 0x31c0e683d682db 0x46450e897282df 0x6f40184269871e 0x138c39f40318ab2) (w 0x177c16f8217016a 0x876087821c87af 0x6a43118621011d 0x1c6c3fe86c70dae)) (q (w 0x126402b804f00ba 0x2e0c3a887530c9e 0xcf410b84330096 0x2bc2027c109071e) (w 0xe9202ec34f0e06 0x1baa047c26b04da 0x1220d4c10f067a 0xf64414426d8232))))) (q (q (q (q (w 0xcd400e43a59092 0x464087882487b3 0x55432589ba88b7 0x108c35e43e987d2) (w 0x11e61f182688847 0xf5a25ec3d910ce 0xc445543d787b2 0x19f443c885d127e)) (q (w 0xf5c23c887689ab 0x28fc1ec84d5097a 0x1c5c03d43d78996 0x131440687ad017a) (w 0xab41ed848306fa 0x26b451b8b4d051e 0x50c3fc86bb075e 0x2b8422888db0a22))) (q (q (w 0x196c21185450b3a 0x3cc4d9884d037a 0x21ac27c8c250cbe 0x132c51f835707ae) (w 0x26cc57181430ff2 0x13e4612865f01e6 0xdf62d2843881e7 0x309415482c901e5)) (q (w 0xebe2d281b281e7 0xfa20b6c38f02d9 0xfa620d83d7818e 0xc2062c95b0189) (w 0x20a220dc85b1272 0x5b6433884902da 0xebe10b83af1049 0x5bc42281c3009d)))) (q (q (q (w 0x1d434484cb147e 0xebc41d404f861e 0xc4411404f809e 0x1d4344883f104a) (w 0x1d0411f4031861e 0x11e60638be3075f 0x43c0e1838f00b9 0x7341d7815880bb)) (q (w 0x21141d7c063018e 0xb7c2658a3f00ba 0x106c43b405d821e 0x5b4027803100ba) (w 0xc3c03a83d90d12 0x1fdc455403186d2 0x2f8c3818afb12aa 0x7442488290212))) (q (q (w 0x195c4fd404f90ce 0x83c07e8c0a80bb 0x20b20b6c3290656 0x25544b7441b92f2) (w 0x30fc084870308f2 0x255402e823e88f3 0x56c38287031372 0x31c0e683e300c6)) (q (w 0x12f64a8884500bb 0x106c25e895110ed 0x12f42ad841a897b 0x2172018c031009e) (w 0x106e57d887908f2 0x106c23ccafb126d 0x13c01884150ab6 0x25c41b484cb147e)))))) (q (q (q (q (q (w 0x2a841d2403181e6 0x1b6a027c6890996 0xe244f882bd00aa 0x9841b2832304f2) (w 0x16940558a0304a2 0x85c291816b0bc2 0xc3c03a82df0d12 0x20ec20a805583da)) (q (w 0x216a0b5c3a7107e 0x85c0b7831f0b4a 0x5be08782df0d12 0x2bec49b83af10b9) (w 0x13c0b5810f02de 0x13e1b483d905be 0xf8c0b5c1b102b5 0x22ac2ee805f08f6))) (q (q (w 0xb3c57d869b1012 0x20a406381cd0d1e 0x5be00e88491136 0x1db4130c6ef0169) (w 0x5b420882dd04f3 0x200c4f6847b07c6 0x17843478399059e 0xd9641d882d0ab2)) (q (w 0xfa4147810d08c1 0x236c03a83a7135a 0x1a3c42681cd0ab2 0x1d1c3848b58874b) (w 0x9e420843af85fa 0x5b440282dd08f6 0xe6416783e300c6 0xe9402e884d0ab2)))) (q (q (q (w 0x6c202ec16f0bc2 0x177423d83bb07c6 0xb3c34d881b00c6 0x216c46b80c70d1e) (w 0x13c0b7836500ba 0xb8414882bc80bb 0x8fc4848251056a 0x26e453b8a610f5a)) (q (w 0x6c638287070e16 0x1794031815b16c2 0xb403a88db0ab2 0x7b433c81cd018e) (w 0x56c2ac80fa84f3 0x18c40e8905127e 0xb413c82cf15f6 0x10541d380c7039a))) (q (q (w 0x217207dc1ed0cf2 0x3ec23c427995f6 0x13c0b7805d04f2 0x86406880a680bb) (w 0x2554271830509a6 0x10443b687650dde 0x200c4f682dd08f6 0xe6416783e302da)) (q (w 0x156433c81ed0d1e 0x20ec41684150bba 0x1742ad8b811046 0xda402781a502de) (w 0xc64b880f30062 0x26b435d8bcb0821 0x3f43b28167009a 0x85c2118c0b09c6))))) (q (q (q (q (w 0x197c2ef83e31166 0x30944d9827d0cb6 0x13e2ac88c109f2 0x2a406e8171179d) (w 0x1c2c38e8153034e 0x1b0431083c9079e 0x17344ac87990432 0x178403187f71816)) (q (w 0x2bec13e88b90b36 0x231400881090386 0x175a02ec559116e 0x1c0c2c7820f10c2) (w 0x73426c815907ba 0x17ac1b4884b00c6 0xcf408781a91186 0x11ec2018b54814f))) (q (q (w 0xb3c45c85e11016 0x22cc57d827d0732 0x20ac02e8869014e 0x22644608559009e) (w 0x23aa018c9710062 0x1b34476404f8d9a 0x29e16f826080bb 0x2ac2fc86cd00a9)) (q (w 0x2a627c89b31722 0xf6405480d9009d 0x2b8c4d9805d1722 0x2a60188a6909f2) (w 0x1b342ac8897105d 0x29a457d805d042e 0x20ba055c0a90062 0x346366886d12a2)))) (q (q (q (w 0xcc416e802f0ccd 0x258c54e402f8cf2 0x118442740d98eee 0x84c10c88e111de) (w 0x2d5206ec06301b2 0x134c2c2879514c2 0xe7c01780fd09b2 0x83c06e8547140e)) (q (w 0x20bc1f1806301b2 0x1a3c06886cd0ab2 0x3462f0859b03da 0x3762ad8b7b105d) (w 0x20bc4278a6b07ad 0xcc407e86cd0ab2 0x1dc1048003046e 0x16ec3358271050e))) (q (q (w 0x151c34c84bb0b66 0x13c3f086110be2 0x1a3c53485bd01a2 0x2a406e80ab1722) (w 0x209c0ad40778062 0xb40d840d1818e 0x19e4063815b16c2 0xb603185e503da)) (q (w 0x18a4437822b0bad 0x213c503822d04d6 0x20bc05d8063005a 0x1b342ac88ef11c2) (w 0x1742f58127009e 0x2ac5c880dd00ee 0xc453484cb0152 0x1cf2016c03114ba))))))))) (q (q (q (q (q (q (q (q (w 0x16ca018c25d17ae 0x1de30889830976 0x197403b839b0061 0xb542fb834d033a) (w 0x2a627c819c80ef 0x3292055ca630821 0x8d42e687990d82 0x15642cd85df07c6)) (q (w 0x13c366882f021e 0x2a437b80771722 0x190c1ba404f805a 0x213c53588328177) (w 0x2a9435582a281bb 0x151c1ae80f397b2 0x8d43cc870b01ba 0x20bc52b810f07c6))) (q (q (w 0x1dc5c8804f0d9a 0x13e01680a90dee 0x12ec15186ab17b1 0x1844481857b0c4e) (w 0x2bec02e40dd95c6 0x29740168077009e 0x5ea016c02d00ee 0x13e541831f0ca6)) (q (w 0x7c202ecc950bb1 0xea45cb407789f2 0x13a07dc33d02b2 0xb2093c2850cae) (w 0x85c3bb402d960e 0x7bc1e785aa82db 0x134c556877682df 0x5ee1f18955139e)))) (q (q (q (w 0x69e29a8545177d 0xecc13b41a981e6 0x198c3568c6f187a 0x26b20d8c5f30c22) (w 0x9a20f8c2d50766 0xfdc237422b8ad2 0x1ef435f898684d3 0x222a13cc5df07c6)) (q (w 0x56426c87030d7e 0x2f640d880f2850b 0x49e087812681e7 0x9720d8c21707c6) (w 0x2b407b42878616 0xa8e55b8c048523 0x23541fe83d900a9 0x229c1b188bf12f2))) (q (q (w 0x1561d3892d1262 0xf8c093820f0061 0x20e449788bf066e 0x2a413a836311aa) (w 0xb1c02a85f70dee 0x156340802d135a 0x309432d865f0845 0x1c0c59542b589f2)) (q (w 0x1f1c0b642bd869e 0x22fc49782cf814e 0xce427c807715c6 0x24ba16ec02d114e) (w 0x7b457d801b042e 0x23a44538339117e 0x175c32b8c8c8037 0x25542f58629063a))))) (q (q (q (q (w 0x85c381892f12b6 0x72c07d8159041e 0x6c1b789f310b2 0xb7441c810f00c6) (w 0x24b445383390706 0x6e344802d11d2 0xf8c20b86bf09a5 0x1d44506874f0f36)) (q (w 0x22fc60283fd05c3 0xe0c0168839021e 0x83c14384c68617 0x21941f1812707b6) (w 0x197c33082c3125e 0xc2c34d89f315f6 0xcec344892d0bee 0x6c15a883911d2))) (q (q (w 0x9e200dc02d00aa 0x25544e780b50cae 0xdb43dd87b10dde 0x19e4340802d0d7a) (w 0xacc5f442798b36 0x1efc12a8b55082e 0x1adc034872b0ece 0x19941f181ed00c6)) (q (w 0xf1462f427984f2 0x19a44db83dd00d2 0x8b431482ff0bae 0x2f40638859140e) (w 0x9e449785eb004e 0x20e40318345117e 0x235437b88a7142a 0x24b402a88e90036)))) (q (q (q (w 0xf8c142422d805a 0x11340e5892f01fa 0xd444f988590bd6 0x18c116828786de) (w 0x229c50a8839068a 0x6c46a86f70d1e 0x6e016805511d2 0x85c49785eb18e1)) (q (w 0x21640e58b97041e 0xc2c087836f13e6 0x20e403183450706 0x302116c02d184a) (w 0x2cac12a80c70576 0x1c1439585eb004e 0x7b413c8069125e 0x18c1a28665117e))) (q (q (w 0x8b446a8c251072 0x1af432d8663114e 0x154474801b0c2e 0x2354143802d125a) (w 0x229c1a28063045a 0x196c61288390cc6 0x23a400d86170d7a 0xd34016892d00aa)) (q (w 0x6c30b86bd0cb6 0x31c11481548037 0x9e087833b0396 0x229c45f8015125d) (w 0x13e4054807715c6 0x1a2440087ff11fa 0x31c54886a6802b 0x22fc33c82df03da)))))) (q (q (q (q (q (w 0x156453855d067a 0xb7c19b820f009d 0xf8c1b188bf0062 0x9d42fb82d5125e) (w 0x5441c810f00aa 0x24ec474892d0d12 0xb435788e90da2 0x15605482dc802b)) (q (w 0x125c1e48b210639 0xf744288a390cae 0x17ac31384250bae 0x256c4aa8a7714c2) (w 0x85c3818707125e 0x18c07d8159041e 0x1a24228893111fa 0x15441c810f0676))) (q (q (w 0x1541854069805a 0x1aec16183b28183 0x229c2fb80c113e6 0x15441c81cb00d2) (w 0xb42a38859034e 0xd140f680d080ab 0x1ae433740698396 0xbac2f584b90b42)) (q (w 0x1a445f83511366 0x2854453883900c6 0x15446a86f70d1e 0x151c42c892d002a) (w 0x25c200ac01b005a 0x260c0d381f10aba 0x6e2f8861111d2 0x18c2dd81e501a1)))) (q (q (q (w 0x1a6441c84bb0396 0x22fc1548b7b0d3e 0x229c00d85f10c22 0x1564c1854710b2) (w 0x85c497888f15c5 0x72c031810f01f6 0x1dc1a8883911aa 0x260c2a3885900aa)) (q (w 0x6c2f88611114e 0x1a6a02ac02d002a 0x9c45f84590cba 0xd7441c802790b2) (w 0x1bdc0d480a911aa 0xb42f8801b00aa 0x177c1fe4015802a 0x24ba02ac015005a))) (q (q (w 0x30645385e301ba 0x6a200dc01b1259 0x6c01380c106ba 0x32bc46a8bc31072) (w 0xb402a892d0182 0x232a00ac0150bba 0x252200dc82f142a 0x85c0b680278f36)) (q (w 0x2f6432d8b56805b 0x5202ac53b0be2 0x29c3e340158b5e 0x246445d816d07b2) (w 0x1a3c345836311a2 0x5400888a3122e 0x25241648870814f 0xf8c0b682170f36))))) (q (q (q (q (w 0x4448b88a31232 0x25e446840c1802a 0x5457d80c101a3 0x245454a80c18022) (w 0x302a06ec011002a 0xc4438820f0232 0x24642ac855d1886 0x17dc1d382d504ea)) (q (w 0x245406e86f711a2 0x2a5400a8011122e 0x3760088015122a 0x276a07dc3631175) (w 0x1a240d841a78cae 0x6c657d89188353 0x442f288350352 0x245c0538769002a))) (q (q (w 0x2da400a80111146 0x228c16781b0814f 0x7c600a801116d2 0xc1c40a81cf15a1) (w 0x63c41888710e02 0x20d40b2894909f6 0x85c0d487c70f36 0x17945b483e302da)) (q (w 0x7c445d83831146 0x5448b80a711ca 0x15a415e40a78022 0x29c0d8418f8706) (w 0x29e06e80150022 0x2aa0e7c569186d 0x11720f8c4d90d2e 0x205405e8acf0102)))) (q (q (q (w 0x7c41d581d50242 0x3f409881350eea 0x73c438839d005e 0xf8c2cd80d9041e) (w 0x7b434785e516d2 0x21541058a0704d6 0x2394451806300d2 0x23445a788350182)) (q (w 0x5448b80dd014e 0x17ac045402f8022 0x2da42bf802f1232 0x2394451806300d2) (w 0x23445a788350182 0x5448b80dd014e 0x3f4142402f8022 0x24641f189f3089a))) (q (q (w 0xdbc42a81cb15f6 0x304472802f1176 0x2d3c347883500c6 0x2da42f280a711a2) (w 0x4400a89171146 0xb54018402f81ba 0xb8414a40318bee 0x27f4107803111ca)) (q (w 0x234416f82f7122e 0x6c400a80110dee 0x324c4688835021e 0xc600880150dee) (w 0x2054034c2d704c5 0x1afc26c896b009a 0x72c18e865704e6 0x21541b188e50706))))))) (q (q (q (q (q (q (w 0x49c1b782e1041e 0x324c4688835021e 0x177c34285f70dee 0x4413a891907c6) (w 0x245c01888bb002a 0x2392018c011002a 0x20d419d833701f6 0xc437b8c9311a2)) (q (w 0x4400a80dd005e 0xc62f181a8805f 0x5600a858d005d 0x20f2017c2c71359) (w 0xa82040c85d039a 0xee4268408b80c2 0x44c08b40a7876e 0xa2c13b40c1919e))) (q (q (w 0x3ee08a860281bb 0x1761ee84cf00b9 0x2de2089c3e31491 0x1264448411780b2) (w 0xf8c32c81fc8243 0x3ce29d80f2824f 0x273c44583170b95 0x4d60db81588263)) (q (w 0x49e4aa89cf024d 0x174a0d4c3451711 0x17941e5818b0cae 0x270c59f41f183da) (w 0x1b344bc88ee83fb 0x24c2105cad71262 0x82c4a286c91742 0x12c2105c8db124e)))) (q (q (q (w 0x2744591422993d2 0x19e42f081ed130e 0x1b2448a422d8bf6 0x16e213ac91f04e7) (w 0x146c06d42118422 0x1fe436d87731282 0x1fe21e807e81b7 0x115c22a865309a1)) (q (w 0xa16341850a84f3 0x396341856901c9 0x252c143c35305a1 0x52c4ef429586be) (w 0x26fa0a5c67301aa 0x1642150c1eb079a 0x5448942b58a62 0x7540e088068587))) (q (q (w 0x21b40df880e8383 0x4445e41c18382 0xf2c59f42cf9176 0x2dc40088b0085a3) (w 0xb8624287da85bb 0x2c00683bd0a99 0xbfe24387df1602 0x1ef215ac56d0569)) (q (w 0xc1e24882d1131a 0x2a5a185c3670729 0x3a18bc207168e 0x147c292877516c6) (w 0x44468400f8a22 0x5448f433191a6 0x24540a18b430d92 0x9521a9c9b309f6))))) (q (q (q (q (w 0xd7615d80610e5a 0x109405a816f0e91 0x166c394873f0f62 0x15fc09f43658bbe) (w 0x1b7209fc3530996 0x9545aa89330c3e 0x29dc5308b25082e 0xbf439f8745139e)) (q (w 0x6403181ed018e 0xdb633883e30bca 0x21541b682411175 0x2bec48c8835122e) (w 0x4fc48a8979123e 0x1ef21b6caf506a6 0x10741bac4970ac2 0x105c1e486e10c42))) (q (q (w 0x273c0d0816f0cb2 0x1cac394894f12aa 0x5be33c859b0bca 0xf3c3dd874904c1) (w 0x166c2f28aeb1266 0x3640f6867907c6 0x273c1b2426180c6 0x182431c861f082e)) (q (w 0xaec40a848b04c2 0x5bc21282550566 0x19e40f680d90432 0x64031891b11ea) (w 0xdac1ce416f8bca 0x2ec2130c2eb0652 0x27e40cf83590916 0x94415d81e5102a)))) (q (q (q (w 0xd4c41a80631422 0x1a3c130820f0032 0x83c3bb87c70e62 0x67e2f2868f04c2) (w 0x56c07e80bd13c9 0x1afc20b426182b2 0x98438189cf02f6 0xbac0cf88550396)) (q (w 0x73c438816f1176 0x24641f1836d11ca 0x1a3c031801915f6 0x24541a98835122e) (w 0x1bdc451413f827e 0x10fc31b413f827e 0xb7c151416f883e 0x25544be89da82f7))) (q (q (w 0x61c38287031372 0x152a0c3c341018e 0x22ec52088990026 0x7c4329870e833f) (w 0x9862f88580839f 0x102a151cb9302d9 0xf6a194c45707c2 0x33c0e743658172)) (q (w 0x1cfc02d8744839f 0xdb653a885080b7 0x7b40e789bd0e6d 0xe9629e84c8872b) (w 0x123a1d4c4410b21 0xeae07e86550ae6 0x15b41d9c52f0b21 0xee60ea8a78876f)))))) (q (q (q (q (q (w 0x27320b9c13702e5 0x13121ddc4f10252 0x18c24643cf89d6 0xfa629e84c087af) (w 0x12443538a6f0e1d 0xf5e1a183d687ef 0x25a1d2c4f70749 0x15b405b40978aea)) (q (w 0x37c07587a4816f 0x1ac03287a48807 0x12441b686f480cb 0x2e42d884c480d7) (w 0x253c30284ac8173 0x1d621b6c677133e 0x49a1b2c4f906ca 0x49e02c80510d0a))) (q (q (w 0x9ac140828903b9 0xa06162872e83bb 0x1a2410b83e3009d 0x106e1698c8e858b) (w 0xf3a211c49b079d 0x9624d8029004a 0xbc646382f104ed 0x8ca1e7c06316f9)) (q (w 0x14e430e4047808e 0xb7c02d80b4887b 0xe9607483a48883 0x136a1f7c57307dd) (w 0x2524029879b1622 0x2da445882170bc6 0xf8c08c85690d02 0x115e4d988de88ab)))) (q (q (q (w 0x85c06c8b8f1279 0x22c434e868b1286 0x38438a8c8116d2 0x13ec0b38163009a) (w 0x115222cc4a90b5e 0x21fc6498455871e 0x1a2c22c8943024a 0x13ec5e3869d1256)) (q (w 0x16bc07680e10efe 0x130c01188fa81c3 0x14f41d2803d02d2 0x17d422a887e824b) (w 0xf41de8b85023e 0x38422c84c51286 0x237c51b865f0d16 0x26cc564869d1256))) (q (q (w 0xf627d85af178e 0x25542158b4109a5 0x14bc3ed40e1821e 0x31240d1859108fe) (w 0x1d2a08fc4fb087a 0x10ae2c88597090a 0x230400984d71179 0x47c45d8b8f178e)) (q (w 0x13ec0d2842b0a22 0x122c405806108e2 0x230a009cc931132 0x2ba446084558c62) (w 0x4c08888bd171e 0x10ac44c88bb0a22 0x69427d8c93023e 0x47e36588b48027))))) (q (q (q (q (w 0x23220d2c5f11591 0xabc04d442b802a 0xabe2f584548137 0x6410b82a30365) (w 0x2f1c45e89b31166 0x230427d8ae91186 0x21a46498899034a 0xab413b40138026)) (q (w 0xa8e2448bb08367 0x1fca22ac4891111 0x290433b85df03fa 0x232430486111302) (w 0x10ac0cc88bc83fb 0x1c4c16c8b088333 0x1d8c238823d1016 0x67c33b859b112a))) (q (q (w 0x26d445a88c11482 0x2984592815b068a 0x1e0c3c4870b139e 0x10ac45e868d0f1a) (w 0x178c33f84a900c6 0x29020ccc1991132 0x7f40cc814d0b1a 0x12a40e688c904fa)) (q (w 0x212c2908143186a 0x66600180f6829b 0x1a340a68a5b1175 0x20aa0a6c42b117a) (w 0x22f4346814d178a 0x297446483690856 0x178c0e385c8829b 0x11fc170419f8b36)))) (q (q (q (w 0x12a456b82ce838f 0x7f60a688bf1192 0x22fc0fe85af1175 0xaba0a6c8c9029a) (w 0x2bdc42588bb0a56 0xc4459868f15ea 0x17c444c8b691182 0x4c415814d0bee)) (q (w 0x7f656b88bd1186 0x13fc173802b0f3d 0x71c560840d00e6 0x170431084710916) (w 0x96c363863b009a 0xe3c2b482ad040a 0xec413584431632 0x212c627872f10d2))) (q (q (w 0x29843fd82d515be 0x1e5450688c1133e 0x57442885df0f22 0x22cc27a88bb0922) (w 0x23141a888b90d42 0x53435288c30cfe 0x2b5c45e80131056 0xd44459402b83fa)) (q (w 0xac44c8b690062 0x20ac56b88bd03fa 0x6ca009c8c30026 0xd2c31e863b051a) (w 0x1ce1f3840e8057 0x6ce31982c70715 0x4a0e3caaf0da9 0x1b240a6401395f6)))))))) (q (q (q (q (q (q (w 0xe12009c013117e 0x8540fc41fd85b2 0x192432b88470216 0x8162f8869883f3) (w 0x1cba0d9c1b30c79 0x2b1210aca29058e 0x13bc571423d8502 0x1a9c537897484b7)) (q (w 0x26e236809a84fb 0x14602c80510db5 0x13b2009c013023d 0x47e34684f30252) (w 0x1a34275849b09b9 0xab61e38a708503 0xabe06683090959 0x1a5417981330659))) (q (q (w 0xb3e16c8600858f 0x532170c0ed145d 0x2b41df40138026 0x2b614089670862) (w 0x2e720ccc0090331 0x126c2758bfb015a 0x9e62298278815b 0x6461a582830321)) (q (w 0xa0641b80c710ad 0x62a034c07100d1 0x179c1a842838ca6 0x20d40088836870b) (w 0x228c00888a4877f 0x10c6248814a8857 0x116629785390edd 0x8720a0c0c70281)))) (q (q (q (w 0xabc257421d867a 0x1fe13f807e855f 0xc8208fc577023d 0xcf4018427f8d12) (w 0xc5e07a83168063 0x2b1a190c6771081 0x128405b445d8d1e 0xfa627a83e8816f)) (q (w 0xc8a034c5f700d1 0xcfc43e4323866a 0xe5619e839488c3 0x73a168c67705a1) (w 0x120417f41cf8686 0x11b633b889485ff 0x44a058c6750161 0x64401541138bc6))) (q (q (w 0xee61a283b88057 0x29f20fcc33d03f1 0x1a1c029446f8c42 0x5e6343817880a7) (w 0x5ea0c7c33b031d 0x19dc183417b866e 0x5be224816e860f 0xd9213cc68504f1)) (q (w 0xcd4220436581de 0xf3e2f183ce8893 0xfda1b6c3cb06d9 0x1a1c48e43f7867a) (w 0x29e05380c088f3 0xb12060c6870261 0x1a1402741318bc6 0xa8606b82a0809f))))) (q (q (q (q (w 0x1ea093c063024d 0x133402e407b8372 0x17f440f88da80bb 0x33c46441b98bfe) (w 0x107c2a742c59086 0x248c008891688f7 0xcdc33a83008903 0x19d4272448d85be)) (q (w 0x7b402d89f6891f 0x12662f889c6892f 0x15e02b80cd02ad 0xea62b983a90221) (w 0x2cdc0b3804107dd 0x10609483bb09e2 0x150c2cb87dd05fd 0x2b5c00a89248253))) (q (q (w 0xfbe2b888f685ff 0x21fa1d9c56f0765 0x31d4142892b0ae6 0x12e627a819c8943) (w 0x1a0c087894d123e 0x12ee3a88a0d0aa2 0x24f225ecae31285 0x12ec4588b8f016a)) (q (w 0x43c4a6891f09ea 0xb7c2a886830676 0x1d44506874d1372 0x2d642188c90942) (w 0x1dcc184805100e5 0x192424984950652 0x12444c989da80e7 0x38402e88508943)))) (q (q (q (w 0x1244387405d92aa 0x43c1a888de81c3 0x17dc4958ac91086 0x324c45844bb9162) (w 0x128420381568987 0x2324162867b066e 0x210c2ef893d1946 0x12444ed87990e16)) (q (w 0x1bd40ae44c9923e 0x276c3cc86ef0992 0x1bdc57d88df1286 0x247c24884c31086) (w 0x12ec49588b1128a 0x12ee56b88b10972 0xaf61c080630579 0xe0624880490979))) (q (q (w 0x1e0c4aa87bd0979 0x58c05e84b30987 0x92c33b838101fa 0x154425d8b8f127a) (w 0x132624884fb0706 0x178c1f180530f79 0x247a266c491042e 0xd62264c4c9007a)) (q (w 0x218c24380831762 0x7540e586ff1042 0x21fc0ac856f0aea 0x18c1a782bd0e06) (w 0x132442180b5021e 0x12ec00c85510706 0x140c3908500816b 0x251449e824b0cee)))))) (q (q (q (q (w 0x2aa215ec491121e 0x17c44a1893d07c6 0xaec34e86a10d16 0x13ec25d801900c2) (w 0x132428388208993 0x12f2264c0b509f6 0x132442184bb0062 0x29843cf840e8993)) (q (w 0x24411783a0899f 0x2084119804715fa 0x56442881d507ba 0xe9c1878709141a) (w 0x17a42cf868b021e 0xfcc6388044808f 0x83c57e85d508ce 0x17a402387510632))) (q (q (w 0xe9c18784cb0b3e 0x21fc345810f0706 0x253c2364045831e 0x84421281e90e56) (w 0xc7418c865505ca 0x10d415e40478bca 0x28342818883129a 0x1d3c3a8899f14c2)) (q (w 0x2fc1ef80470e9a 0x17941fb8231019a 0x250c022893d0496 0x43c01880630922) (w 0x13ec27a8843123e 0x243c4a283830992 0x12ec00c823b0afe 0x272a022c0b50d12)))) (q (w 0x1bfa023c1f10caa 0x47c1d4811108be 0x23ca048c4fb0776 0x1bfa05ac8df008a) (w 0x24f208fc48508fe 0x20840308b8f09ae 0x30c4710976 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6235476935654773530689),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,4361203391989789400602839052197981),(8,16979255381),(9,1474612),(10,2072663),(12,15099961385),(13,959372278041591832),(14,11274756136),(18,118211795525765),(19,13245154096577637564447),(21,15570960575),(22,31133566489231244757639199),(23,16980123825),(24,463918594066292761),(25,1139497571438542876),(28,128450951049373550557331463),(30,123709353566332),(32,1013428127484076185),(33,103670001240437170641600541),(34,9298172391241332301879),(35,2048733844560985538990046754144276),(36,31133049957874784706830358),(37,3210102794784923238431),(39,2109625640724585885447466298687510),(40,1787965337627672585),(41,849258302821425414186044153894),(42,139103590686933),(43,84627943571740693652226053),(45,11400551763843150684201),(46,4605525874510022603832636355902233246175739929),(48,41875245944238940280895250424094449749),(50,7895895594564756512854),(52,92919873872017),(53,3210116313280386867225),(54,139101106339892),(57,32704756601788517444756623521200286777454201348100),(58,1491011),(59,117110136438937),(60,386578382959305069783817477890380000296977),(61,47189744013587044282319945255830585361),(62,15101239479),(63,1207024624592855044),(64,8486204919017993150497),(66,1139538264443338925),(69,89464347867014655371411473),(70,12101532540045590077457),(71,105015575683230),(72,9298172441273943924860),(75,8301967165713808564359),(76,8486204919017993052181),(77,131402243891334),(78,860283745827127432),(83,119998505701174801837842436),(84,14295572633),(85,257515709270547779254845882376),(86,122060556394709),(87,84930507207660813119053849),(88,93091900048575593386975273),(89,1914087020935282696),(90,9298172428631103471703),(91,9076811514592278274183),(92,8597155632980245651604),(93,10367597138414624235545),(96,1022571721747150195295640870967),(98,15237402448841687867423),(104,1139527266909978678),(105,10330469446041131466769),(108,255046176679719305560285560840),(109,20771337599837721755763337266649415684),(110,12483674253),(112,1531279404482338836),(114,1540278907021221919),(120,8265100717857529208985),(121,1139536614907355305),(125,14647106643980540108804),(128,93696104730989123407650835),(136,1013428677844271263),(137,12101528030948404568089),(139,12101532542244747419653),(142,9297875169613139968124),(143,1135030815786934396),(144,12618104422856248205331),(146,8302007727797335957652),(147,8376892688969767052951997208797193),(148,76472860098354192147685460),(149,108203214814089044510162982),(151,15200409884801068564512),(152,31133049840777345768955926),(154,84626873547987830744203272),(156,15089819494550180372486),(157,990910129816969369),(159,1026937275554652244),(160,84626873647067022546313224),(163,7969961830873688367239),(164,19608465954859358163297829275612422164),(165,37782068178775651660480541),(166,12080611380),(167,2015337),(174,6235476935654773530676),(176,26297162094878091974615047),(178,3547457),(181,257515709270547779254845865992),(182,13208332683068834242601),(183,8560325190828690899118),(185,67103315912816914783772817),(186,389329884951174371177438964367626783047694),(187,9335047913926496157736),(188,844306542664283893086447656998),(189,35062058781546488552169492),(191,19275672131033363205785930285594124308),(192,29319587378422851043532808),(193,10330469446041131450385),(194,1032478869355378396349382189109),(195,31133049881308641494245398),(196,250080814852660957329867571208),(197,2109620692288900960889202582781972),(198,9297978755151536250903),(200,1564849),(202,106115154436246),(204,810733705035423879),(206,1769641),(207,292184982837762413826834481177),(208,13134545706772720951337),(209,123709957996697),(210,15369773209),(211,1540287703248429078),(212,68915449876284993033281561),(213,819723306197762076),(214,12953452607),(216,14227914836),(217,8707908164362255843521),(218,51509734935509093791522631834990166022),(220,126037232120380733033979986),(224,864777999537676313),(227,10957618211601726562329),(231,12544240880417660805145),(236,702645111263600673),(238,127558785278117),(239,123709823844559),(240,15570092086),(241,819741999438700567),(248,30528992889944591942623252),(250,2150098843603716468584700197396484),(252,3062407236757427003399),(253,28317776298905680239081928889019472716925268705284),(254,106115154305169),(258,16510656728),(261,7181353014),(266,12953313437),(269,93695551342177711003418671),(270,84628386433217748785111057),(271,232759024547746369773009944598),(272,125358352932996),(273,11363716799401210322964),(275,215421516141055859897210675204),(276,841892318282227916377193619476),(277,3210048751589394915359),(278,35667259745789626152296489),(282,12618009843414642122777),(286,106115154288785),(287,93091014604860055328464916),(288,12953510069),(289,123709555400911),(290,1062977070777794597),(291,51177630859696522371364061689178914822),(292,1062977070509138065),(293,1135032458745126981),(295,1531279404817883156),(299,15385039467769133178905),(300,8597155608787969843348),(301,15503990999),(304,8449626707038980866180),(308,589328980125787105439928926342),(310,31133049957874784706830367),(311,15384967400829850394649),(312,105565197295772),(313,123159530414164),(314,138553499222100),(315,12483674284),(316,108211478896886720404004943),(317,609136020532996765652402487430),(318,2352987321288095054490996215848980),(319,1540282755446136851),(320,7895909108658213396501),(321,2109620687755429137334343177633812),(322,1396146124611641369),(323,12953493681),(328,6641530511650326749316),(330,12953493663),(331,108203214755541699262930991),(333,116561924366473),(335,129757942767783),(336,287227781813393293454472454149),(337,923334141549879436),(338,1044958273215299736),(340,1139546510780170408),(342,12544308441011288948813),(343,56494542842844044950830547780260536326),(344,71937838568131166416920721),(346,1139534415481471191),(347,9335052420825128099997),(348,9076662876011016405140),(352,923334691171475592),(353,139102583947348),(354,9297969744653746610197),(355,118209782268051),(356,16980123807),(359,1071986468787331217),(360,13134568226422474448981),(365,1387199398697934868),(366,9335034403677772824780),(368,7969952822022145908869),(372,1477295583722520584),(374,76170776109298042581254292),(376,9076667379610174193814),(378,12138480064792407605268),(380,31133049957871486172020743),(381,1531292599561445461),(382,1387139475112755220),(383,139103657795686),(387,32644834516288612569112661),(388,32039670540121858879045636),(389,139101174489247),(395,1044961021927006341),(396,11437260579666835849238),(400,1603340298196131925),(401,11437512780696078639145),(402,35062649212482430412439572),(403,104465886920854),(404,886464204399440708808225710148),(407,1107989974220185750),(408,1139528367697477686),(420,15790962400338735677466),(422,2015401),(423,124825059254943575884357657),(424,1900727),(425,116560514719828),(426,8412584547317232926736),(427,16980123838),(428,12148129949),(430,257511175503576324164628512785),(434,8412674679793054326916),(438,15385052987366524493860),(441,12618104421206980812825),(442,188023401308247),(443,138550546129052),(445,14905446628856175190060),(446,3800484176835083935785),(447,567642167764628043597491691455849261506596),(448,5111702047697102755475850501890070),(450,15504023735),(453,131407076245678),(457,106115691372716),(458,3726625139097782788121),(459,3210116305583805448223),(461,139101174366375),(462,105015642783903),(465,1108016912255041711),(466,1013427027301343385),(469,487321738349698167103286612220570031669271),(471,16926917014143999737536532),(473,1013430327178862751),(475,1013430327178879189),(476,10330469437794794242065),(478,108311694327940),(479,1139528367697231896),(480,116008275722372),(481,124804368744580),(487,89464310932993561550159897),(488,881516070503235683983752314957),(490,990912329042010308),(491,10330559516385485201430),(492,92362802389045),(493,125358017388676),(500,1013427028241186973),(502,15053002578593220976646),(503,1013430876934693071),(504,9076694401208206639236),(506,126457663250566),(507,30528587061574419771236372),(510,15033221216),(513,7896021699202881994838),(522,10201382936),(523,1612349146651205719),(524,13134545706773861802025),(525,869287647889318033),(526,15053020595190753755202),(528,112709740839044),(529,118211795779732),(530,732891939054790170753278222344),(531,113809252466820),(533,1139528367697362984),(534,120406322233476),(535,262472305868950137102397882384),(536,37782141979262745380798493),(537,93695551328666361425813529),(540,11437445230550093045801),(541,107598235323386772274356229),(542,123709555384525),(544,3800484173536549052457),(545,1044941228167471268),(547,262469585601275960813047586841),(548,463926290647785513),(550,1107986125795221654),(554,1139538262832316561),(555,138552961630262),(556,8302030245798761267240),(557,711652309847171095),(558,869295345343127702),(560,11363649248705133223956),(562,1900759),(566,13134550210374361849892),(567,3837386691975114776598),(572,31133566390144356374192169),(573,9298154428528259096732),(576,1139536064413335652),(582,11363757329598631845908),(583,93091900048575593386844185),(587,35062649252997782615531561),(588,15369773271),(592,35062649189963331623108628),(593,8560158547195238596744),(594,29319587378422851043532822),(595,287229897618175665831286292509),(599,1531274456545656852),(603,1540278906819895303),(604,15101239465),(605,138553565610024),(606,138552961630310),(607,8412530547011919970436),(609,103070224254005982299611218),(614,255044061059665589297232666665),(615,70617387469010374963677926607152021510),(617,1540282755446259734),(620,232759024105024499357919133704),(623,15637200996),(625,15237479035876493942822),(627,990910129817165977),(641,1531279404817883218),(646,15571099861),(676,35666447917888307183476761),(677,12101532530699741241369),(681,119687567288493311217205314),(682,262472608284849956897687650308),(685,92362802372633),(689,31435871731117794429165575),(690,1607815856853909524),(693,123706333118504),(705,13208364209916567371863),(708,3837386685927465279550),(710,16980418772),(711,124825059254940277282226198),(713,123709823770783),(718,139102919524565),(722,11474338740137988890665),(727,16980386005),(738,11400340052877007552520),(742,272378244514564324466885181462),(743,1135037413527748780),(744,9076770979996407218326),(745,257522057164249056065618214932),(749,881451091183166767883663155268),(758,13208364209366676987945),(759,886464203846024866999950450725),(781,4649866006446777734829679920333765696485998598),(786,1648378493358686254),(790,15571017941),(792,3800484193329906098217),(795,71335183682455599869984942),(802,127555160875089),(803,12618036868861838139414),(812,1540287703248216083),(847,135255501217945),(849,3210116305582194663449),(866,3210116305583805472799),(876,128105319268406),(877,1787965337157812228),(879,1823994134176776196),(880,1842008532686258180),(881,9924825742699498405954),(883,84628017358716988490416135),(884,15571026135),(885,31133308234806516242522134),(886,3514653),(887,3547445),(889,14499618272979467206722),(890,1387155418165714969),(891,1499305),(892,3800484190580992409622),(895,1135026966690889852),(900,3514649),(901,3547417),(903,1531279404348096532),(907,3547421),(908,99517749108884),(909,3514655),(919,12953436317),(920,3547433),(921,126035018231867610875183154),(923,11363577185613537116185),(925,1876151),(928,2531609),(937,3547447),(938,1013431976647655581),(939,131404592971951),(942,35062427851553545898213396),(943,287233222348656069940919607316),(944,80273342496875),(951,981897982156013608),(952,1026900988382969956),(953,14610298737421724516418),(954,954843394345042004),(955,1612345298226176038),(956,864771401797632064),(957,1639378441399271473),(959,1134987379439861884),(965,37782658488111102899331101),(967,954848893111279751),(973,3481959),(975,32039855016569794759639046),(976,8302030241949530955840),(978,963850593599782998),(981,819735405523927094),(983,1035908187637710950),(985,139103322177741),(987,1040432131183337631),(990,1540287703718486098),(992,123709555335327),(993,11437274090465718059046),(997,1643850149081956356),(1002,684627416702812184),(1003,1008886589873487968),(1012,419247152002633911266214393359402937663492),(1013,123709958062287),(1017,12544240884268098887705),(1019,1540287703248265241),(1020,548888),(1033,68916741526723105849024660),(1089,12101519022650443505689),(1093,124825649627337670324174870),(1094,2353014560199572512209739983388680),(1104,71335183677961894102401192),(1126,139104999022685),(1144,1477295583722504200),(1151,287228385538433338920390615060),(1156,11363446580124294914068),(1158,1013428677710053533),(1177,107598678076772488547999780),(1184,119688268305299409180672066),(1189,106114684649631),(1191,3416421),(1192,31133418915270957560225817),(1193,3136194219649335025689),(1194,3383639),(1195,1062977069368598703),(1197,3383607),(1198,2547993),(1199,2393477854722759352341153754300436),(1204,2810137),(1206,8264843959344669401113),(1210,12544308438262644121620),(1211,2398324448454548594696),(1212,16980123831),(1215,945894392933638166542572634174),(1217,16980418780),(1219,108203214782563847118823494),(1220,33551491928950896100589612),(1223,1892581),(1224,12654903335411828523040),(1228,2941271),(1231,3416405),(1233,1139538264443338948),(1236,8458066897759923964227587458506773),(1238,16980123822),(1239,2535563671855448907461402672087084),(1240,1769687),(1241,1769655),(1242,2015461),(1244,3416373),(1251,15571099863),(1252,3514709),(1253,210474592166826171374978236436),(1255,3383655),(1256,2941285),(1257,9335065933273479381197),(1259,1819512527466643500),(1260,1769651),(1261,1540287703248683030),(1262,12953567401),(1264,3121509),(1266,9076622342513382047892),(1267,2531625),(1269,302093036956018501051574894614),(1273,16980025518),(1275,11363716797751875772452),(1276,100617461989524),(1279,2793801),(1280,1139531116677685405),(1281,93696104730989123407880230),(1283,16979968157),(1285,37480722203628425615786021),(1286,3514711),(1290,14295687321),(1291,1026926273861558336),(1293,227806659411186194648897060872),(1295,1139538264443338916),(1297,28412966809694825110355993),(1298,3514697),(1300,106114684543133),(1306,9298230997419579277484),(1307,1112507869511753861),(1308,12101519014403300991001),(1313,1026920776303419446),(1317,12953493678),(1320,11400340056725499576328),(1322,886400735498763035595321565225),(1328,3481929),(1330,92368640614409),(1332,105564391350312),(1333,864776896871931929),(1334,1761493),(1337,6896643234174050055772321172045844),(1339,3481897),(1341,10367601642015057035286),(1344,1540284404713824326),(1346,138551351017569),(1347,130869356172006858332340249),(1356,138550679707702),(1357,138552692973652),(1358,89464237146016167200342024),(1361,869295344537821334),(1366,1107986125592780823),(1368,936841641494454414),(1369,1477295585937391686),(1370,215426352397781691466688806934),(1371,11474397262193998839828),(1372,972894630654976148),(1376,26297162157928486757777439),(1377,10957618198956470337544),(1378,106115154444445),(1380,15571099801),(1381,102767107247278954608328724),(1382,1049433282452955268),(1383,123709958094993),(1387,1843415),(1388,106115624247441),(1390,102763306875727298473205780),(1391,12544348967910376710169),(1393,1892568),(1394,106115020087441),(1397,287234733948715503539032981512),(1398,2150128559605231334346751075393563),(1402,12953510045),(1403,16510623957),(1405,231),(1409,12953567405),(1410,1535784652907249672),(1413,138552827191382),(1417,9076811514592278274246),(1419,138553900974177),(1420,12953444519),(1422,37480722203628425615786028),(1423,2393581855892524277896355246293014),(1426,3481957),(1427,972877037260972165),(1429,84628017399257631876653064),(1430,1135013221117165596),(1432,8264952076524132671509),(1434,106115019800604),(1435,118757524684933),(1436,1013402285403193384),(1437,28317776302989068642133190450579977017154502541316),(1438,309521885896220999690804895785),(1439,107598678076773038438522948),(1441,119302783664152),(1442,292188911588520833979833827348),(1447,15100993689),(1450,12101532530699875459097),(1451,135255501316309),(1453,13134644787616005505101),(1454,8412679160296561352741),(1455,76170185763930494244798588),(1459,767558489734897463723427094553),(1460,15100870713),(1464,981902380337037398),(1465,886400735277397600362400391175),(1466,1035947774888738918),(1471,881448370657337264747552546852),(1472,127553549811736),(1474,8412688192243149996164),(1475,1134986279256858705),(1476,68915449876284992429301785),(1477,138551350796352),(1478,3791284592382553820997175614332801686924861446),(1479,1876184),(1482,108505446021268330798006310),(1486,120960709206164),(1489,2109509262572796326225276819390472),(1490,108505593847455487841943602),(1492,138553766740065),(1493,9297978721614351212598),(1496,936844940431990924),(1498,7895918079571503816727),(1502,123157517148214),(1503,1008926177124515936),(1505,15571001497),(1507,1761433),(1515,1044931881915957381),(1516,139105000005852),(1518,534854176681308411147693768848),(1520,138549739921448),(1522,954848886466486293),(1525,7707625167042290613445145177653268),(1526,35062317171089103640510484),(1529,1112506219103461523),(1530,9113736533434378395812),(1533,990910679573217413),(1534,84122572750871),(1535,15089819494548301324294),(1536,68915449876284992362192921),(1537,3800484193329906098198),(1539,1540278906819698713),(1540,125909249401001),(1541,3800484194429417340950),(1544,69519950026403262925840521),(1545,9076770979996205965462),(1546,123705327009940),(1547,1044952223686361241),(1551,123709823778969),(1554,16510525593),(1555,1112516666678870180),(1559,107598678058758090038738980),(1562,810733705034899477),(1564,8412399899736201928725),(1566,12483698857),(1568,59488916131983744046693912907222417414),(1569,139101174309023),(1574,84122707066889),(1575,106114214781085),(1579,14610298722576773791788),(1581,15369699497),(1584,8264843990133075779605),(1594,11437373174605322559513),(1595,123709823844497),(1596,6308121575646999736722299201699860),(1598,2150158272886700134584116373004294),(1599,12581062295028123451421),(1600,9297920205609078169724),(1601,2150175607069896720337864199553028),(1607,106114684592287),(1609,15100879001),(1617,125908309942441),(1624,126456051982423),(1627,15033958525),(1629,16510656681),(1630,138553498501185),(1633,5756068766866458976280)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2677568 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x232433d82df094d 0x23cc2ee806115ca 0x12ec00c80450d42 0x1d5443180911256) (w 0x164428883b3123e 0x115c27d811f0ade 0x3f45ee406189f6 0x232433d80d5168a)) (q (w 0x24ac34084bb0476 0x247c28885510122 0x1bfc2a088630a72 0x165c0d1856f0aea) (w 0x23ca08fc4fb00c2 0x2444958045052a 0x47e08f8b4f11be 0x19ec06a84c312e9))) (q (q (w 0x150443185110aa2 0x244495891f0922 0x15bc2ba86ff0a72 0x13ec03085970346) (w 0x26cc57280b480c3 0x24ac27d8061029a 0x15f2030c11f0122 0x68c2cb850508f6)) (q (w 0xe3c1c0409189f6 0x2d3c43f88df031a 0x18425d8ad71256 0xf627d803d123e) (w 0x1860228a6d1255 0x25dc238811110fd 0x177412582170a96 0x2b8c4e384991286)))) (q (q (q (w 0xf442184bb00c6 0x247c022892b09de 0x24aa030ca2500c2 0x21fa05ac04504b6) (w 0x10cc18c831b0756 0x2d44a182170bc6 0xe0c03087510f8a 0x11449584ef0d06)) (q (w 0xf442184bb0032 0xc456b892a808b 0x18625d803d1086 0x167c02e40b5897a) (w 0x24f463c87030bd2 0xe54067867b07ae 0x43c344868b05be 0x32459a405d8922))) (q (q (w 0x5344c7893d07ee 0x13d4495891f00ba 0x1844a180b509de 0x12ec00c804511e6) (w 0x250a022c03d1086 0x3f409e86f90f6e 0xc59a83590572 0x12fc43181e5000a)) (q (w 0x210c05e80c913f2 0x534175892b0d1e 0x2bec4a14005927a 0x1e24530811300bb) (w 0x24f4125800501c2 0xf442184bb0476 0x13d448f84ef1256 0x1e3a002c04511be))))) (q (q (q (q (w 0x8dc4f2839d06d6 0xcbc226832d10fe 0xbac42180fd0212 0xac443f4061870a) (w 0xaec1078b2b1042 0x94447983a30566 0x79459a835904aa 0x2f406489f910c6)) (q (w 0x2554381872902ae 0x250c2f1806113b6 0x5341758005070a 0x237c34780190476) (w 0x210c25d8063008a 0x13bc4958491007a 0xf5a002c4f5123e 0x18624889db12d2))) (q (q (w 0x2d624882f50225 0x237a088c5670f3d 0x44208fc0450e76 0x7b402341118ac2) (w 0x33c08f893d0496 0x24ac48f8491000a 0x12ec00c84ef09ea 0x2a1a002c03d1086)) (q (w 0x73c0f8878d0caa 0x115a01ec0cf03da 0x2432002c005008a 0x19542e940458916) (w 0x14cc28740479396 0xe3c43f411f82fa 0x5662ac821e827b 0x32f20bec1d71041)))) (q (q (q (w 0x1a2c0a7418f800a 0x53e45885e11286 0x24f20e7c5e31285 0x22c40e7814f131e) (w 0x8745728820829f 0x5620e7c70310fe 0x85c00289350922 0x10e41c481fa82b3)) (q (w 0x7b40f382df128a 0x1ef20fdc90f03d6 0x267c50682ad0aa6 0x3ec0fd874d0ea2) (w 0x243c4a28159022a 0x24d416f82f90cf6 0x22c40f58491000a 0x5620fdc8c907b2))) (q (q (w 0x210c05e804d17fa 0x29dc39b830304a2 0x53c3a6874f1372 0xf6445882170cf6) (w 0x5660fd88c905be 0x1d1453b8c4d04a1 0x84633d80bd13ee 0xf341e38c8309c5)) (q (w 0x8444e583030e7e 0xc7c07e810f1086 0x53c487894502b2 0x22c410b867b0d12) (w 0x232416f83d905f2 0x7ec2488005126a 0x56408a813082b3 0x232416f83d91162)))))) (q (q (q (q (q (w 0x1484596415980ba 0x163c0e788f283f7 0x12442ac86cd0096 0x85c0ac8005126a) (w 0x174458833d021e 0x16a43bd824c8097 0xc6414b89d703d2 0xb943a9879b0dbe)) (q (w 0x87c3cc879505ce 0x1a2448789450c8e 0xf443948677042e 0x1ec421d84910f06) (w 0x1742cd814f1162 0x315c0f48b7e839f 0x18c2108c9450526 0xdec0fdc8f303f6))) (q (q (w 0x2514108824d03d2 0x85c0a78005126a 0x166c33b81591162 0x1ec4394805d127a) (w 0x2f40738a728423 0x1b7c10884cc843b 0x10ec487811501f6 0x166c0a788b10f62)) (q (w 0x1f2a108c93d00ba 0x84410f81cf05ce 0x10ec10b8491121e 0x166c0a788b10f62) (w 0x2c7a0e7c05d127a 0x84634483eb0236 0x166c10884e3039d 0x1744588217127a)))) (q (q (q (w 0x7ea0e7c491029e 0x24d449e81cf0672 0x564458805d000a 0x10445728b86839f) (w 0x23cc0afc15f009a 0x1724320821d031e 0x1d943c187950f36 0x6341f184e30f7a)) (q (w 0x1449a849101fa 0x85c344830f029e 0x12c42188b100ba 0x57c09e418d82b2) (w 0x4741038bf4827b 0x2b0443f85f1136a 0xf8c0248311027a 0x53c24884a90dd6))) (q (q (w 0x12c42188b1042e 0x1e5453081cf02b2 0x24d402e818d0c8e 0x87208ec8f3000a) (w 0x124408e83e30256 0x22c410b8689029e 0x267c0ac804b1086 0x191c3ca879b0f22)) (q (w 0x1449a805d031a 0x156400289350d9a 0x172025c005126a 0x2bd443185210c62) (w 0x24f44588005126a 0x12c46f868f136a 0x1bdc025c18f11e6 0x16242b184ce823b))))) (q (q (q (q (w 0x250c3ca80a507c6 0x2bec072804d1902 0x28a458c887f0946 0x144c29088630e5e) (w 0xd2c1bc85f70922 0x447989dd05aa 0x12c0028935128a 0xf7c30d40a59086)) (q (w 0x2a0425b87bd04fe 0x1e9c4cf8955095a 0x11c405285870f52 0x447989dd0056) (w 0x12c2fb8491128a 0x1449a85590d02 0x2a041ff85868003 0x1e0c4cf89550f52))) (q (q (w 0x2644540402b8ab2 0xac25683fb080a 0x1032015c5590922 0x128c182804d0956) (w 0xd2c2218b1903ca 0x1b3447989dd0e5e 0x1bbc29088630cf6 0x2963ca8a610f32)) (q (w 0x4e4107811b0071 0x107425980690112 0x10242028b871562 0x2514052847108e6) (w 0x144c2fb8491121e 0xb7c000802b0a3a 0x210c025811d11be 0x1e5400289350cf6)))) (q (q (q (w 0x2e3201cc791133e 0xe41f283df07f6 0x243c4a28791133e 0xac28e85130922) (w 0x47446f82df0002 0x600289350cf6 0x156400087bd00b9 0x600289350922)) (q (w 0x992015c5f70095 0x1c4169802b0836 0x744479887f1042 0x210c00081d3037a) (w 0xe600289350096 0x2c640e280691041 0x23cc627872f10fe 0x210c0028935031e))) (q (q (w 0xe443180010096 0x98c58c872e8003 0x50c01582a48073 0x1425484cb0002) (w 0x328c2ef893c8003 0x12a41a6868b1286 0x12c000815d029a 0x8041b24001928a)) (q (w 0xbb434f8c170cbe 0x247c00280f10bee 0x19b4593402b8002 0x1dc48f405d85c2) (w 0x1dfa015c02b0002 0xaa034c12d0246 0x24ac27b80ef024a 0x24aa038c93509ce))))))) (q (q (q (q (q (q (w 0x5a402e80690056 0x14f427b80ef02c6 0x2a12015c93500e2 0xac2bf807701e2) (w 0x124c24a879e8057 0x24aa02ec4af0962 0xac48f8001178e 0x1a636588e68057)) (q (w 0x1c601e88bd06c2 0x194c2298b1d0b4d 0x1c3c21288831472 0x267c4a78a7714c2) (w 0x1c1438385290a32 0x239c0e5815b1436 0x179447c892b06c6 0x22f403183cb0cee))) (q (q (w 0x50c27e8b69007a 0x21ca044c23b0952 0x6dc47380a5852a 0x2242958a1b0396) (w 0xf445e80630796 0x12a40a184fd16d2 0x2da403840898476 0x12a40a1823b09fa)) (q (w 0x1c41b7892a80e3 0x13f45b4803d117a 0x1c611d84a90286 0x1c6038808910ad) (w 0x114c044c43b0611 0x220c51c865303f2 0x267c4a78a610e1e 0x286c38287070a52)))) (q (q (q (w 0xf2c2f281cb02b6 0x194c2ed411b80c6 0x22f208ec4af0e1e 0x32442b80cf06c2) (w 0x150c63b412391ce 0xee40e5881710ae 0x2484031807102b6 0xd1401e88bd0352)) (q (w 0x1b2c495870b0b46 0x4ae1b78856824b 0x1b2c49581250192 0x4961a2803d117a) (w 0x33c064812b1179 0xf41b788bc8257 0x4b6495823b16d2 0xcf409cc9b311a5))) (q (q (w 0xf20a6cb89027b 0x22f201ec23b0ab6 0x53e495803d06c6 0x53c473811b0271) (w 0x24845b4812d10ae 0x24ac0958071029a 0x22f42d1823b124e 0x1eec08e411b807a)) (q (w 0x179433b81250f1a 0x215a08ec11b0796 0xf2c257852b06c2 0x239c01e88bd0236) (w 0x2d6c044412b823a 0x292044c5e50ca6 0x55c12088d3020e 0x239c095878d0e16))))) (q (q (q (q (w 0xf445e8063023a 0x1b6c4a08502814b 0x28e422980350112 0x1db43c687bb1106) (w 0x2fc0668123024a 0x46c1e5892711f2 0x1c409e80a4806b 0xf9c5ad8c7c80e3)) (q (w 0x2ffc1f640898b36 0x149c3298502814b 0xaec5d140bf96b6 0x1bcc3be847d03aa) (w 0x2240528037017e 0x220c51c82fb08a6 0x6a43b6878d0f76 0x48c01a8345024a))) (q (q (w 0xf445e811b00e2 0x168c49388f900c6 0x8e201ac3cb0bca 0x1642094037807e) (w 0x284222808680e3 0xd7c0c882ab013a 0x3ac06f80651496 0xec2032cad901ce)) (q (w 0x1d5c51a4087850e 0x324c2fb80f11946 0xd8c525835f05aa 0x27652580128113) (w 0x2dc2052c3630025 0x12d205fc5310a7e 0xd448940cd933e 0x37e0718b5e806b)))) (q (q (q (w 0x247a075c4e9076d 0x1b24000411b8a42 0x448f411d8022 0x16c11f41239256) (w 0x1a34102405b85be 0x4ae0678bec824b 0x2482096cafb1249 0x14ac42641398d92)) (q (w 0x47e2b7811e827b 0x4a0a6c44b0b9d 0xb64050414f8482 0x57e1b0801282b3) (w 0x210a0b1c9f30025 0x149442a418d8056 0x5449141918a3e 0x7164ff84ae837b))) (q (q (w 0x24d20e7c4ef0569 0x4449041d1800a 0x7e6243859683a7 0x23920fdc0e71025) (w 0xdfa100c8eb007a 0x216a102c1ed1372 0xf449e4207807a 0x876364887e8423)) (q (w 0x4a10fca51047d 0x194c02341a98352 0x5449a404783e2 0x8be36581d083e3) (w 0x81c4114231802a 0x806100882e840f 0xd7209fc13f1225 0x19c448b4233870e)))))) (q (q (q (q (q (w 0x1b2c00242398ce6 0x17940f680468483 0x13ac26040478796 0x2b24490424b8936) (w 0x2b5c41c424d906e 0x74e0e9891484ab 0x236046836d0ecd 0x228a12dc0fd1825)) (q (w 0x43c5da42638796 0xa1e00383c084ff 0x8c647482311241 0x9f201ac0351245) (w 0x239a13ec0c90a56 0xa1a149c8e50022 0x70c4a942878016 0xa0e14189ca852f))) (q (q (w 0xaae3a8870902ad 0xc7a10fc063043d 0x26e44ad823f028a 0xb7c54e872b0e52) (w 0x1dca0a2c063066e 0x257a156c6db0792 0x25741eb42b1866e 0x24aa15ac107050a)) (q (w 0x14f442742b98d96 0x5543a0848c8577 0x17142474155866e 0x6dc0aa42bd818e) (w 0xb8629783d485a7 0x382173ccb711e5 0x2b7400042ed81aa 0x1a3458942f58022)))) (q (q (q (w 0x227410a886685f3 0x74400e86cb0456 0x22ac1f1857f0022 0x7ea17dcb3915f6) (w 0x4c34e8661171e 0x7e217dc4fb05f6 0x2c0c17841f98a82 0x3f43478399032a)) (q (w 0x33c3af83251136 0xec418588b0832b 0x60453282d90d92 0xb6600e82151092) (w 0x1c9c2c384011881 0x16436f89cf0f52 0x3fc0828783133e 0x129429087f30302))) (q (q (w 0x212207fc1c30bbe 0x157c44d80ff15ea 0x227c16c8867052e 0x2bec455867f003a) (w 0x22840ee85b481ff 0x2bec4da85f10cba 0x98c07f80a4820b 0x229207fc8291146)) (q (w 0x606458801514da 0x6042158bc701fd 0x163207fc8b1114e 0x18f431a846302ee) (w 0x17c44c18611005e 0x1b2445880ff1152 0x1f043b7402f914e 0x3fe43383b3087a))))) (q (q (q (q (w 0x1364026815914c9 0x2f447f4159836e 0x1dc51b8013170a 0x11ac42481591052) (w 0x11fc0ef85950a7a 0xe3c57b865f003a 0x15a457d88ab07c6 0x226c53688a50232)) (q (w 0x22a433880ff00fa 0x16bc45884f5171e 0x88426040ff805e 0x3fc22c859717f6) (w 0x13d45c78af70cbe 0x2b5c01740ff805e 0x26bc172889a82b3 0x11bc14c8af50e66))) (q (q (w 0x18343c88c030b9a 0x42460586a51092 0x1a8c24883070fee 0x10ac1f1804b0ad2) (w 0x7444f8159114a 0x1a842ee867f115a 0x19dc57d88ab0b36 0x3fc4518b8f1152)) (q (w 0x212402187bc82b3 0x12c17d85690922 0xf2c57d88ab0022 0x20a42b580438cee) (w 0xbc5c788a902b2 0x1020acc0ff1146 0x272417688a50486 0x226c16f83010e8e)))) (q (q (q (w 0x35433b801d169e 0xa5400982151092 0x2e3c454815910ce 0x10607f88a3005e) (w 0x12c0bbc52b0329 0x20a456b88a50856 0xa5442480130082 0x19dc0ac8867042a)) (q (w 0x2bec4558b8f1152 0x10607f88a3005e 0xa5442481770025 0x20a457d88ab042a) (w 0x2294025867309f6 0xbc02084ef0856 0x57a025c0ff1146 0x212457a889b0d8a))) (q (q (w 0x3fc451801d0d46 0x13bc45284fb1052 0x219a00ec02f0082 0x4a00ec01d0096) (w 0x7dc0c5402f80ee 0x32c0ab404187a6 0x144174404b80b2 0x90c3d9876e80a3)) (q (w 0x22745f081cf09de 0x545f04077803a 0x1dc00e889d114a 0x32e24289d280ef) (w 0x1dc453801d14d1 0x1de0738012803b 0x4c2073c2ef0025 0xc3400940ff8232)))))))) (q (q (q (q (q (q (q (w 0x5de1af801282b3 0x3da077c0ef0025 0x38c00940f785ee 0x3d607a801281c7) (w 0x4a0c0c2eb0025 0x80c009418b86b6 0x77617b8208832b 0x4a0fbc2f70419)) (q (w 0x27e4009420386de 0x83638c80128413 0x4a110c2f706ed 0x3c4009426395ca) (w 0x9c617b827081e3 0x30d214cc2f71661 0x2fd400942d985ee 0xbae651801285d3))) (q (q (w 0x4a154c2f70551 0xa5400942ed862e 0x3e0078012852b 0xa42130c2f704c1) (w 0x12fc009429185ee 0xb1617b82c485df 0x6620dcc2f70371 0xac009419985ee)) (q (w 0xbc660080128057 0x4a0c6c18d0025 0x100c0094087810e 0x196032801285f7) (w 0x4a044c0890025 0x7ec00940df81be 0x41617b81048027 0x7d20a0c05f0281)))) (q (q (q (w 0x7d616f831f0646 0x7ee25886530b8d 0xc7a0dac3890369 0xe240fa42ab8556) (w 0x7ac0f383371406 0x244c27a892083cf 0x85443982b50d92 0x1a84495848f10ae)) (q (w 0x2d744da85f10552 0x7ae11d833705be 0x7d649182a91369 0xa04247823f1256) (w 0x2d9c439821510ae 0x50c1e7872912b6 0x8ec19b82df0d0e 0x7ac57d8925042e))) (q (q (w 0x29dc0f383ce83d7 0x7ac39f874512b6 0x1a1c47c8927042e 0xaa619b8afb124a) (w 0x1a1c501837913b9 0x229419b8afb124a 0xbde39f895b0552 0x50412e841b102d)) (q (w 0x1d1c17b8709041e 0x22942fb82d5066e 0x310c49542f78552 0xcdc16f82f7091e) (w 0xbde42b82a9114a 0x9fc1c781b70561 0x215c14082f710e6 0x2bec49286870286))))) (q (q (q (q (w 0x55c02680388563 0x13d409c892a8073 0xe4067891306d2 0x1a8414287510e12) (w 0x17dc16a887304fe 0xaa415888a5042a 0x2d3c4904039866e 0x85c5ca85ec8553)) (q (w 0x4449242b18d0e 0x27845f542f78362 0x250a183c671167e 0x2f1c16143098d96) (w 0xc3600880008587 0x562188c66102b1 0x267c1144317817a 0x972114c67b1372))) (q (q (w 0x77a18cc2651822 0xc6e20f84290a9e 0x2482188c3110d39 0x2adc18f431d834a) (w 0x1a1c62d88a5042e 0xc7e16f8afb124a 0x248c02d8c931149 0x13ec57d8925063e)) (q (w 0x19ec2bf82a911a6 0x16c64983d880b7 0x2f407682fb1226 0x2cdc469816901fa) (w 0xc27d857f0552 0x16e5a788d28007 0x2d7433c83cb1119 0x234c55c83111226)))) (q (q (q (w 0x13ec57d8925169e 0x8c010801f009a 0x248c0378b69114a 0xe2bf8003063a) (w 0x2494452844100b5 0x7e649892315f6 0xb42011c4fb13b1 0x267c4a784b5119a)) (q (w 0x1b2c3df86571256 0x17841c185ed0562 0xeb2037c3cb0cee 0x21cc0b282b30376) (w 0x11fc04b878d0c72 0x1af428880bf096a 0x1aec2cb40ed90ae 0x6ec09741658c5e))) (q (q (w 0x18e4439895b0566 0x195c23f80970f86 0x59435e80ed017e 0x215c33b82170706) (w 0x196c037861f0796 0x1a7415c8923114a 0xbbc05e82fb0d42 0xbc48980230026)) (q (w 0x13ec57d89251926 0x4e00f805b0006 0x4e0098c9316d1 0xac43df86570199) (w 0x1bb41a4401f8bda 0x2624576807b05ca 0x182c27f801f0c42 0xc1c59e8b71051e)))))) (q (q (q (q (q (w 0x14ac2428817013a 0x24405e80650796 0x21cc1bc89130636 0x22945b4802f05de) (w 0x215c0448295010e 0x198433886a502be 0x249c052869d1256 0x166c00184fb11f2)) (q (w 0x234c57d89251246 0x15fc12685dd0552 0x2da424b40038286 0xc6498679114a) (w 0x234c4918afb124a 0x15fc00988e70552 0x197c05c4003834a 0x1b3449040138622))) (q (q (w 0x239c011c003003f 0x1965928c2e80b7 0x1be49580030271 0x7da03dc4430631) (w 0x23c1cd807b17ae 0xd5c16a85f70b1a 0x2bec62180890152 0x1bc1a6868f00b6)) (q (w 0x10e42d281f480df 0x229457d8925014a 0x79418b406f80de 0x1ee4cf836d049e) (w 0xd5c469837900dd 0x2484364892b12f2 0x8e01188e70006 0x9fc469406f802a)))) (q (q (q (w 0x5f4421408983c6 0x127c24e8286811f 0x27608781548123 0x272054c95702c5) (w 0x91a04ec1cd018e 0x33c0c140b98426 0xbe405b83f4819b 0xc3205bc68d09de)) (q (w 0x10a405b40ed8d96 0x2f1c03740b795f6 0x5560f38736825f 0x540018039106d) (w 0xb6441a416595ae 0xc8449c417d97ca 0x6ee0b280a48307 0x1c3c02c852900e5))) (q (q (w 0x28944e4815b0fe6 0x1ec43dc870b139e 0xf2c2cd85df0f76 0xa7c12e40598192) (w 0x18240f28c3d0bee 0x166c02c82d108da 0x16bc49289130bbe 0x249c187807515f6)) (q (w 0x6ec47381cb0676 0x248c42b883702c6 0x16c101818b002a 0xa4a02dc0150376) (w 0x15bc5b840738b5e 0x30f456784550b26 0x2cec0668347102e 0x1d34382821b0202))))) (q (q (q (q (w 0x249c187807504de 0x1524439859b0082 0xf2c14181f30d0e 0x33c2ef833305be) (w 0x12bc63f88568083 0xe0c02085110a86 0x5448983cb019e 0xbdc64985f7077e)) (q (w 0xccc25c848115f6 0x16c16f81bb00e6 0x2bec01882f68083 0x742d783bf006a) (w 0x54001405b8082 0xf8c52a400380b6 0x177c032878880b7 0x19633b824f0796))) (q (q (w 0x2bec2fb8bc31079 0x4062ef82d080e7 0x218a0b1cbab11a1 0x120208dc1910236) (w 0x2a20c5c37d0b1a 0x17c44c180bf08fe 0x24940c580030c22 0x17c400140a995f6)) (q (w 0x260c29d80a8817f 0x6ec47383830006 0x33412488168153 0xbac37a87470e12) (w 0x10430880f31226 0x239c19d80a9003a 0x8c41b81bb017e 0x1041a888d28083)))) (q (q (q (w 0x17c42d780348153 0x234c37b801d0152 0x10601188370082 0x2b0c1e7401f803e) (w 0x156c1d740a980c6 0x234a05fc01d16ba 0x73405f86f70072 0x2941b4828110ae)) (q (w 0x248400f88e71306 0x33601188370082 0x1bdc46980390149 0x7c4738023106e) (w 0xa0408280be8073 0x7c47380a50d76 0x215c0e68039019a 0x8c41b80411242))) (q (q (w 0x151c2c68034803f 0x33401c801d003e 0xaa00fc023106e 0x99400e4039814a) (w 0x2fe5e380228083 0x562066c1950039 0x1b2401c40f381ce 0x17941e5808c8073)) (q (w 0x41608e892c811b 0x5a418880211599 0x860bb8ac909f6 0x2b2427d82590621) (w 0x1b2401540218042 0xbe078802e82d3 0x12408282eb0039 0x12441c781191806))))))) (q (q (q (q (q (q (w 0x245443a892f0a56 0xbc36488d510b2 0x57c05f829515f6 0x53c01080a50056) (w 0x1b6408c88768043 0x2112017c631064a 0xbc295884d04da 0xb448b402f8922)) (q (w 0x8e401788d110e2 0x6745c78379003a 0x141f18295010e 0x2945a78ac909f6) (w 0x3bc03b80bd017e 0xe448a402d8042 0xbe01080ef005a 0xc3433981910eb9))) (q (q (w 0x15a414a88748073 0xbd43c189550f7a 0x1dc05e803910b2 0x19cc248802101de) (w 0xf8c016802f061a 0xa5443c402d817e 0x25545a788d901ca 0x19cc05e82f50f06)) (q (w 0x3bc17b802b1232 0x1dc57d885d0996 0xbe05f802d0042 0x132c07782f702d1) (w 0xbc49780bf0042 0x4c2010cafb005a 0xb616f801d07b2 0x10a017cb4f1099)))) (q (q (q (w 0x253c36c8c930832 0x12442b487bd0f22 0x21aa01ccafb11b2 0x2b240108039042a) (w 0xbe27d802f1366 0x235401ccaf510b1 0x59a017c6c9005e 0x13ec0d185dd1566)) (q (w 0x1cec49640439592 0x1afc20b804311aa 0xc943de80fd0aa2 0x1244010867b07c6) (w 0x137c3c5801c8087 0x10c4978ac91926 0x1e244aa89cf14c2 0x19ec57d82f50f06))) (q (q (w 0x14ac01080d50922 0xc62017c6c9005e 0x16fc4bf404383ca 0x6143cd87fb0b86) (w 0x1263c88795141a 0x3942b4838f1582 0xf8c34482df0922 0xc14110804280ef)) (q (w 0x1e3437785f705aa 0x313c42c80d505ea 0x324c497807710ea 0xc3c357867b15f6) (w 0x474010802f05be 0x85442c40438d4a 0xe5c08e807790ea 0x124402183d90296))))) (q (q (q (q (w 0x21e010802f05be 0x256c18181b50871 0x1cac39489b90372 0x59c05e804d04a6) (w 0xb407e8115182a 0x19ec0a187f9042e 0x177427d8689061e 0xf6424881611592)) (q (w 0x3c600e802105be 0x16240bc894112e9 0x30541d880bd06f2 0x3c407e80fb0566) (w 0xb610b802d07c6 0x50c3fc885d10be 0x2b242ee814b15f6 0xb7c00e82a1010e))) (q (q (w 0x19ec017804307b2 0xb2078c0210922 0x3c410a887910f6 0x2bec0a187f90542) (w 0xe5c00e84910cf6 0x8416f804307b2 0x21c56485dd005e 0xbe0f6808c805b)) (q (w 0x2fa016c02d017d 0xb60168043861a 0x17c400e84491279 0x28545e188df033a) (w 0x84091894309f2 0x21e0978bc715f6 0xb40438c9304e5 0x234224801c811b)))) (q (q (q (w 0xd4c46881b10042 0x2b24139408d805a 0x21c04689170be2 0x1b24043402d805a) (w 0x1cfc0628878811b 0x2dd43d7823f012e 0xe941708bf3017a 0x10f451b83db170a)) (q (w 0x50c039801d066a 0x309432f8a6d0046 0xb7c5e184df0be2 0xb427c89b311b2) (w 0x24ba039c02115f6 0x21c57d80730d92 0x3a451b8b8480e7 0x17c4612865f09f2))) (q (q (w 0x216a05fc02d1786 0x1dc2062c84d0892 0x206a074c7ab0892 0x2a078c80d0892) (w 0x25e21e83b3012e 0x41646a84491259 0x1b6443b838f11fd 0x1e416780f08233)) (q (w 0x24cc5ad82130c12 0x273c59286ed0eee 0xbf439f87450e8e 0x125c0f6822d10d6) (w 0x68c23481190b36 0x25c005845108fe 0x130405e80e90a22 0xf6c5c282e117e6)))))) (q (q (q (q (q (w 0x41421e8b69146e 0x19d40a187f9018a 0x23433f8021010e 0x67400e80bf1366) (w 0x1774612865f09f2 0x8c1f18bc30be2 0xb6039802d14da 0x2efa013c0270eed)) (q (w 0x20e2039c5790aee 0x10ba03cc1d912da 0x5242058141086e 0x159c352879f0d6a) (w 0x43408187bd0ac2 0x1c2c4aa8a610fe2 0x1e0c3c489c9064a 0x213456f852b0f1a))) (q (q (w 0x12441f188db00ea 0x21e06780010ce6 0x1e7c62781130039 0x255453087bd0ac2) (w 0x236446d87830f12 0x40c086849115f6 0x12cc28b879e811b 0x434081808d12ea)) (q (w 0x236339849111b6 0x2340308c4f0039 0x23641bc886b0b12 0x236067849115f6) (w 0xb5431d82e300a1 0x25fc4a0861f060a 0x309c0f285690b12 0x1bbc530879b0ff6)))) (q (q (q (w 0xf1452185f51976 0x743cc8795141a 0x1844ed83250942 0x1d4043808d0212) (w 0x32c41bc857f11b6 0x124457d88d907c6 0x14606780010ce6 0x187c406848b0c75)) (q (w 0x1fec0a986c7037e 0x1e6450684070e16 0x2242b487f70942 0x3024352894b10d6) (w 0x7465d82d50cba 0x17742ef85e311ae 0x433980cf00a2 0x234c19888d11962))) (q (q (w 0x13bc27a88d9105a 0x61bc8afb09f6 0x18ca028c5f31345 0x543d240878716) (w 0x982046c77f14da 0xd3400e405180a2 0x2f1c3ea803d012f 0xf0c34680510ee2)) (q (w 0x23416e8775077a 0x109c210877f085a 0x6a4052877880a3 0x1dd41868ad70fae) (w 0xd3400e8bc70faa 0x10b404682dd0d1a 0x1dfc02884270842 0x23600a801e80a3))))) (q (q (q (q (w 0x1ca05fcadf0619 0xcf41e740738ae6 0x3a619a8478818b 0x4aa007c3bd001d) (w 0xf8c01340f18cf6 0x46633d82a0804f 0x87a08ec335088d 0x9f4186412b8686)) (q (w 0x2a619e80a8825f 0x300c08086b11351 0x740ae859b0d0a 0x1e543cd8a610bde) (w 0x30bc25085a30306 0x12444ed8791129e 0xf2c18686730bbe 0xc3433984b08283))) (q (q (w 0x17dc00e41498922 0x59e165801c82bb 0x720b4c2cd0039 0xb5400e4183857e) (w 0x62e2fa801c830b 0x720c8c2d70039 0x89400e406780ce 0x6760ff801c832b)) (q (w 0x720d1c25d0039 0x8ec11b401d84be 0x6e611d81dc836b 0xef430885f10b65) (w 0x146028877f0786 0x3342db41cb8d92 0x7762f8846483b3 0x16cc2db82890371)))) (q (q (q (w 0x1ddc4e8846c83e7 0x62c0ec41f58b36 0x7de0ae8ac883b3 0xb43bc86cb00a1) (w 0x7fc01e87d483ff 0x7ce2f881f28427 0xf0c1de82130ee2 0x109c47886368427)) (q (w 0x29840ca804d0c12 0x1e240d18041060e 0x147c032824f03ca 0x13bc2ef83cb0fae) (w 0x1eac3bc86a1030a 0x33c02883370682 0x7743b881ff0faa 0x2bec3d7821302ba))) (q (q (w 0x4043228412832b 0x1e240208b25009a 0x194127876703ca 0x6142ef83cb04ae) (w 0x144367851f0ef2 0x5740ff87d5019e 0x1f5a10dcafb0f5e 0x1dc40ca821b138e)) (q (w 0x656109815d03ba 0x6543ba815d0c59 0x85c0a280a88427 0x7b44d987ab0d0e) (w 0x2f410981f30ee2 0x2bec27584230f5e 0x7fc3ea83c3077a 0xfa20a2c1950eea))))))))) (q (q (q (q (q (q (q (q (w 0x14f421e81df0122 0xc40ae4091877a 0x1ebc32f87ab0d32 0xef457d84c500fa) (w 0x24407b81ff0faa 0x13d40a287a503fe 0x3de0e587d68123 0x1ac3d540918122)) (q (w 0x5143d283e306a2 0x7fc3ea80910eea 0x51657d87af02ba 0x5140f9803d0ee1) (w 0xf0c1de80910eea 0x67a048c1ff0faa 0x1dc41e58141155a 0x1eac0c0868f136a))) (q (q (w 0x1f5434280910062 0x2bec3d783e303fe 0x6560878140828b 0x7641a887710f56) (w 0xf0c1de814502ba 0x1ebc04881ff0faa 0xa240d1414595f6 0x187c1078635146a)) (q (w 0x7ce0ae86a083b3 0x72c3eb84f50062 0x2bec3d781ff0faa 0x3da0e5c1450eea) (w 0x72c3d5868f15ee 0x25a07bc1450eea 0x3dc3d281458d1a 0x3dc0ee87a48397)))) (q (q (q (w 0x5640af80f88427 0x1e24592846d03ca 0x11cc23b83e7055e 0x1ec3b388831472) (w 0x1d843ba86730796 0x1ebc3b8859b0bc2 0x144007818115f6 0x2b5c3eb81a90ef2)) (q (w 0x2440ff87d50f4a 0x29b410981cb01ee 0x1f5a007c0f70f4a 0x3c3d582f115ae) (w 0x7fc3ea82130396 0x3e04880f70f4a 0x23b2028c621130d 0x1ee57d883d005a))) (q (q (w 0x24629583cb060d 0x340058007001d 0x2e27783ee800f 0x36489857310e1) (w 0xee051803b013d 0x1a82051c27b0ba1 0x4e34e80ef0026 0x3be1f88147001d)) (q (w 0x9607a80250411 0x28a07aca6d1229 0xa9c0da40a38936 0xbcc09982c70656) (w 0x3e6016823081ef 0x273c512832901b5 0xfac53d86e681b7 0x282a099c685021a))))) (q (q (q (q (w 0x166c0808c2f0652 0x23940dd80d0828f 0xa601481b881a3 0x5c400b86e300fd) (w 0x2a200bc193032e 0x247c42188df058a 0x844421407f9286 0xc446f40a9923e)) (q (w 0x16c41e41719286 0x64e21e800680b7 0x64a0cbc243000d 0x3ae274824301d6) (w 0x64e1d98575000d 0x1cba04ac095000d 0x20e20d4c3b10306 0x121400340f981f2))) (q (q (w 0x232c010882c836b 0x2c616f80b08043 0x282083c1070269 0x1a04ac2c1012a) (w 0x64416080950906 0x200c01e881a812b 0x66c15180068143 0x24c0b981af0af2)) (q (w 0x4dc5038371073e 0x57437441359402 0xa440cc80a2826f 0x5ce0c5869a8147) (w 0x6660f685650341 0x198c50f80290b65 0x2fec051402997b2 0x28e24d84eb173a)))) (q (q (q (w 0x9da0cdc68d15f6 0x9c433186ad010a 0x66c48b85f117b2 0x684051891e8343) (w 0x18b2051c68d15f6 0x184401441a18be2 0x13cc09240298be2 0x24b40758916824b)) (q (w 0xf1405e8198835f 0x320dcc24b173a 0x205406581d50466 0x13bc0058129000e) (w 0x6e448a8835016e 0x7b419f84cb0bc2 0x281c1358029035e 0x32e17f892e801b))) (q (q (w 0x2452094c13b0585 0x340ae862d138e 0x144457d80cb0252 0x36366822f0d9a) (w 0xa4094c03d1259 0x9ac34680970277 0x3a449641af940e 0x26cc09b88d50052)) (q (w 0x32c0d7883909e6 0x2b5c503826b15f6 0x36366800d0a22 0x20c3098bb1010d) (w 0x2407b40838912 0x8ba004c68d15f6 0x372006c6cd001a 0x1af4138844f0d5a)))))) (q (q (q (q (q (w 0x66430b8485078a 0x73c00580a3000e 0xe9c0cd883517ca 0x4dc0cd88350682) (w 0x66c0d8891509de 0x212005c6cb03a2 0x24b435e85f10cc6 0x21609d803d0c32)) (q (w 0x20e429581d1028a 0x2c56b851110b2 0x2e00686cd0a22 0x2b5c48a868d1849) (w 0x17c4023892c810f 0x354279833f0dd2 0x2b5c2798859026e 0x1b34006800b010e))) (q (q (w 0x23a428f88f28017 0x147c0948838801b 0xa410040878152 0x213c503826b012e) (w 0x144447488e50a42 0x148410340a38d1a 0x18c0e6818881ab 0x245c42a80c70686)) (q (w 0xa41b480d51686 0x14441b384cb09d6 0x20e404289148053 0x144405180970052) (w 0x26c4275868d0016 0x3600688e48053 0x1fa042c4eb1535 0x6cc047843f048a)))) (q (q (q (w 0x15e400386130106 0x58c14b887f0aee 0x210c05485f10e76 0x2bec08d80850a3e) (w 0x279c062407f89d6 0x10fc2dd81e50e6e 0x1cc2bc86130366 0x1cec46a82b510ea)) (q (w 0x245401e892d0be2 0x2bec03f8839125e 0x26c42758029001a 0x2e34680970016) (w 0x256c53b81e70189 0x85c33f873f0e8a 0x9d44da8086801b 0x2c0568029012e))) (q (q (w 0x1c2005c68d0a22 0x59c1c94029879a 0x2b5c0054071958a 0x1ce66188348017) (w 0xa2005cbc70015 0xb3a014c3cd038a 0xa3401d809f0136 0xec41cc83930516)) (q (w 0xf9c2aa403b8916 0x12c45aa8587092a 0x1c2c4cf8a610f5a 0x56c1e387050e0e) (w 0xa601480631436 0x12c402e865316e5 0x1c0c239899f139e 0x56c01483f90e0a))))) (q (q (q (q (w 0xa633f80631436 0x55203fcb05095d 0x1bbc3a9867f042e 0x216085805c8107) (w 0x7ea038c0710351 0x20c10b878d0f8e 0x245c043c67b0cfe 0x23e18780751272)) (q (w 0x1042dd816f0535 0x9ac0b48615033a 0x68c01b80408137 0x2174063812a806f) (w 0xda458b40818102 0x2bec03d89370102 0xaaa040c2df0be2 0x1514063800704b6))) (q (q (w 0xda40cd859d10b6 0x1a3441d893d00c6 0x126c0a2833505be 0x85c19a844109d6) (w 0x2043648687028a 0x2462040c1450be2 0x1ec04fc937007a 0x188404240a395f6)) (q (w 0x20c04782ab0f1a 0x245c03180cf0cf6 0xcd416f883b1272 0x1a1c10b830f00ea) (w 0x20405180858892 0x17c42ee81450016 0x7340eb83548103 0x19ec61c80290386)))) (q (q (q (w 0x20ec48089170686 0x18c1a18188811f 0x1b244bc80a8815b 0x82c047803d11a2) (w 0x28411e82d88153 0x20d4416802f00ca 0xbe04781ed0152 0x2041058a6d0146)) (q (w 0x2c26585dd0be2 0x1e3402e4065828a 0x1d404380830c42 0xaac08585e3061e) (w 0xcd410b82df00c6 0x21202ec67b0d0e 0x18b40ee80a30bc6 0x28c2f1802e8103))) (q (q (w 0x18b4040820b136a 0x1a3400584cb00ca 0x414497402f828a 0x2bec27589b301d6) (w 0x24b401e891480cb 0x194040cad7007b 0x172032c2550be2 0x24c448a88d50532)) (q (w 0x2bec24c873b125e 0x20c4e3803c8107 0x271c41c403d8c5a 0x2c0178065007a) (w 0x4d45c5402f828a 0x75c535886d101e 0x17401488cb0386 0x29b4472867b019e))))))) (q (q (q (q (q (q (w 0xd0c47788e10016 0x23b40a285e3105e 0x802005cafb005e 0x2c474849914da) (w 0x1b34005c145005e 0x5140ee80808053 0x20e2017c02914da 0xa6017802901d6)) (q (w 0x65a01ec17d08c1 0x13bc05b803d03f2 0x22c40186cd1072 0x10643dd87310dde) (w 0x178c0f68029106a 0xcfc017883d1076 0x2c57d81dd028a 0xa65a788ca8017))) (q (q (w 0xb4a005cbc70015 0x2e42e4402f818e 0x1e3432a87bf0dde 0x14ac05f814b0452) (w 0xc3424880cf0cf6 0x99c14e8174807b 0x29c38687d30c4a 0x12c1b981210d8e)) (q (w 0x1c0c38d8a0d0ffa 0xf7c1a787510ea6 0x8ac017838f050a 0x15a43528109066e) (w 0x1b1c1c887e8805f 0x15c48482231312 0x283438586ef0ff6 0x301c29385170f32)))) (q (q (q (w 0x424352856901e2 0x33c24881330cea 0x25540d383008097 0x55c38287031372) (w 0xcd410b804e80af 0x60c4d6404f85be 0xdd43cf405d8762 0x12440bc8053095a)) (q (w 0x43c46c405387c6 0x232032cafb00f6 0xc2c02e40818016 0x20f404e894280bb) (w 0xd0c031816a8107 0x2c00f8b0a810b 0x20fc01688ee810f 0x210c01688f28117))) (q (q (w 0x20ec01688ea811f 0x20d401688e4813b 0x2c04681d08143 0x342053c57f0147) (w 0x8c41b40a98b5e 0x2de00f892a8047 0x2e657d808d1285 0x2e206ac08d11e5)) (q (w 0xcd407f40b98016 0x62c35040dd85be 0x3600681ea81d3 0x2c493892511ce) (w 0x3ae187807515f6 0x236207bc07d11a5 0x21b207fcafb00fa 0x4c406e845b005a))))) (q (q (q (q (w 0xb441240dd85be 0x1f4416410590da 0x144156410b805a 0x44c08b865906ea) (w 0x44e27a813880a3 0x45e00580b703e6 0x244a08dc6cb016d 0x3da08bc00b022e)) (q (w 0x244c043892101d6 0x64a043c1170016 0x46c04340eb887a 0x9ac01b40878016) (w 0x21cc01bcc8f1296 0x1bd439f895b050a 0x6140ae8afb061e 0x234c043800b11ce))) (q (q (w 0x191403f40f78016 0x177c048852b00be 0x248c42b88170796 0x3dc39d80710076) (w 0x239c0f9818509fa 0x2dc57d89250286 0x21c06784a90016 0x2c05b86cb02ba)) (q (w 0x1cec00688d28077 0x249c47c88e7006a 0x12a40058afb124a 0x2dc365803b010e) (w 0x2ec0ab400d8016 0xee08783e300ae 0x208440782c9100d 0x1bbc16d801c80e3)))) (q (q (q (w 0x8d45118799041e 0x17443a401d8ab2 0x64400e81d111d2 0xec026805f00e2) (w 0x2e41f1815d0456 0x23446f401d801a 0x74026c00b0077 0x85402e8862803b)) (q (w 0x21fa02ec00b01aa 0xf8c115805d0066 0x31c0d580c7001a 0x2e40ae8351003a) (w 0x7419b803a803b 0x76005815d06a2 0x7600e80a90009 0x20c43c821510b9))) (q (q (w 0x50c57d892f005e 0xce00686810d5e 0xee33a81ad02f5 0xec06386c900ed) (w 0x3401983e30456 0x5741a88bbd030a 0xcdc5de4033996e 0x740ae83510066)) (q (w 0xec10a8be48067 0x61419b822b10e2 0x3457d891907c6 0x1c639d813e80bb) (w 0x13d4038805d11a1 0x164202ec00b03e6 0x213c03bc53d01d6 0x1434472407f90da)))))) (q (q (q (q (q (w 0x57400e803300ba 0x33c01d830c803b 0x3c40d4813c8067 0x21ac0f185690002) (w 0xc340ae8afb006e 0x12a40a181f309fa 0x340c280330016 0x1aa000c15d06a2)) (q (w 0x232c57d88ed07c6 0xce00e8001001a 0x1e241f181270165 0x2b2c2cd85df0f06) (w 0x1a3c0b988eb142e 0x23844768033061e 0x33c2488afb0002 0x9a2000c00d003a))) (q (q (w 0x24c033862b0906 0xadc5038095000e 0x15440e8819108aa 0x1b2c42c88751032) (w 0x61c3fb80d309a6 0xd040ae800b07c6 0x2bec4978709021e 0x31d43a88a0d0d9a)) (q (w 0x1b3448a8001001a 0xce026801d8002 0x235401986cf0001 0x1b2c000401d803a) (w 0xcc053801c8067 0xce040822e803b 0x760ae83510039 0x7400680ed0001)))) (q (q (q (w 0x2c04681708003 0x1b24006800115f6 0x23b40b288d8803b 0xcc201dcafb125e) (w 0xec01888d50b5e 0xee000800d0016 0x21e442e84f500ed 0x47401782bd1232)) (q (w 0x24bc46c806505be 0x18c6588343127e 0x3400e803b02e2 0x1652017c00115f6) (w 0x23442a8847109ea 0xd0c03084d90156 0x23541f185e300c6 0x1fac003404d8062))) (q (q (w 0x13d421e83b30326 0x52413c8940800f 0x1b6c4cf8955139e 0x5ac1e687050e06) (w 0x234406780b502b6 0x40c0868089000e 0x1d41a1800b009a 0xf8c2f1867500c6)) (q (w 0x401888d511b6 0x114406404d801a 0x21ac0db81bf109a 0x2502022c4f5000e) (w 0x29840a48b5508ea 0x1763c88795133e 0x1c7c0ed81110f7a 0x40c1e6803d0db6))))) (q (q (q (q (w 0x18405a804b0266 0x1144688491019e 0xf8c46d88d5009a 0x19d401785e30062) (w 0x41a1803b02e2 0x2bec0068cb100ea 0x32c184401d803a 0xbe57d801d0d9a)) (q (w 0xc340e885af11a1 0xc4365803b91aa 0x7400686cd005e 0x20458b401d8002) (w 0x7418780ff125e 0xe6410e402f95f6 0x156426c80fd064e 0x36410783e312a2))) (q (q (w 0x2112025c34300c6 0x73457a880503fa 0x1cec5d4804b03ae 0x41a18951003a) (w 0xbc0408b8b001a 0x1364bc801c8097 0x1d9c3c887bf00a1 0x23ac06c8219040a)) (q (w 0x2d5c27a853b0be2 0x13447088ef11d2 0x1a0400e868f0686 0xf8c00085e300c6) (w 0x136025802f001a 0x424028c56909b1 0x2b4063803880cb 0x7439d892d0002)))) (q (q (q (w 0x21d407e8aa28073 0x216406381b700ae 0x364107803915ea 0xd0c03e873b125a) (w 0x18c006802f003a 0x1340e886750002 0x19403f40398096 0x18c1a180ad018e)) (q (w 0xaec63b404d87c6 0x1c43681c1036e 0x13d42f888eb009a 0x12c01c88e916ae) (w 0x743478001001a 0x1b34019402f805e 0x1cec04f402f805e 0xce00e800115f6))) (q (q (w 0x50c27e89b30039 0xe62bf800b005e 0x4600880d103a5 0x262420e85fd0b05) (w 0x88c484837504f2 0x1c0c4dc8955139e 0xd0c042815b0e0a 0xf8c2f180630cea)) (q (w 0x1ef402e81da8097 0x178c3408111007a 0x1b6c38f810907c6 0x4cc1e686e10096) (w 0x18408184910686 0x33c33a80b5078e 0x12e39d8938807b 0x2d402583b50079)))))))) (q (q (q (q (q (q (w 0xcc03880cf008e 0x19d400e80010686 0x3401c80110246 0x48a000c02f0016) (w 0xbc00580810d96 0x23404740018002 0x1b3400580010d92 0x3e427a81f2801b)) (q (w 0x372008c00b0002 0x4011807b000e 0x7636580190016 0x408586cb0035) (w 0x3e400880a3003a 0x460058001001a 0x28441a82c3045d 0x46000800d0022))) (q (q (w 0xe3c07280491569 0x209422d82df0ad2 0x1cec4a5882d0d4a 0x124418684a90136) (w 0xf8c342815d0022 0x6140118afb107a 0x3407c81f7105e 0x116a00dc0010016)) (q (w 0x5045c0830f006e 0x20bc0c2801b1076 0x20f40ae80110046 0x2c00680f903ee) (w 0x44076800115f6 0x6e00580010046 0x18843de899900b5 0x762f186850ace)))) (q (q (q (w 0x2c439f86c10181 0x14c1c4838d13ae 0x19ec57d801d1282 0x3ec10b808b061a) (w 0xf8c02781150dbe 0x1fe408c807b0bc6 0x3407c801902c2 0x8c008849105be)) (q (w 0x7600d800b0002 0x13ec60f81df0369 0xbc3e087a0805f 0x1a6432d865f023e) (w 0x7401684fb109e 0xc3416f80dd0862 0x6c00c80230022 0x1ec005800d01f2))) (q (q (w 0x20b200ec5f10002 0xb4014402f8e76 0x3407c801d005e 0x36a00ec00b0002) (w 0x7d43d887b90432 0x166c29380c301ae 0x11c1e581ed0832 0x178c00e809d0c62)) (q (w 0xc34045807b0d0a 0x6c00c80230022 0x2c000800d01f2 0x40768022801b) (w 0x6008800d0016 0xa003c0070209 0x1bc015400b80aa 0x3a006c001178e))))) (q (q (q (q (w 0x10401f80df01e6 0x62c0c282ed0346 0x292008c001019a 0x44479401b8002) (w 0x1cec0b84011831e 0x34421801115f6 0x232006ca6d016e 0x1b2c006c00d14da)) (q (w 0x76364800c8023 0x407380e302b1 0x15a405781068053 0xfc007402b871e) (w 0x61402081a305da 0x406680290316 0xa6000814e801f 0x17c40d081130d41))) (q (q (w 0x195c58f400d801a 0xf8c10b81310caa 0x3a427a88e8805f 0x13d45c7400f801e) (w 0x24ba01bc0f90067 0x3c01b80310066 0x3400e84cb15f6 0xcc46a400d8022)) (q (w 0x3639d800d003a 0x247a007c00102bd 0x2da008c00d0b1a 0x17c4008830d08ca) (w 0x1a3415240118d92 0x69441a401d8d36 0x340088915001a 0xde00081588067)))) (q (q (q (w 0x60201cc00102ed 0x4101403d8002 0x106000820c807f 0x1b2023c001044d) (w 0x417440498002 0x13600082f08097 0x98a027c0010319 0x414a40538002)) (q (w 0x15e00080cc80ab 0x92009c0010025 0x401040258002 0x8602180328003) (w 0x8441c8499077d 0x860278011001a 0x15c0c5804b02e5 0x49407c4033801a))) (q (q (w 0x20e2021c1a50022 0x15e00880430932 0x116c3658055105d 0x20dc2f1802f00b7) (w 0x10c41c801900ae 0x8434380110066 0x8400883fc8043 0x860108415034a)) (q (w 0x50c00685f10039 0xbe24c801d8042 0x1b2c006808d0245 0xe3c0bf4043805e) (w 0x239c018803280af 0x3140e3887280bb 0x12c01881e500aa 0xcf410b85f10d36)))))) (q (q (q (w 0xbc006805d0066 0x23b2025c0210086 0x3c42e405d95f6 0x2bec492812f00c3) (w 0x48c3398033067a 0x12c0d8805d0376 0x74021802f001a 0x126446a401d8042)) (q (w 0x2132010c011003a 0x15443586a3001e 0x20b400c86cb1196 0x234c46f81a50066) (w 0x3446880210662 0x1cec008801d11aa 0x46364804e801b 0x273c53085df028d))) (q (w 0x8609c80b6803b 0x94077402f828a 0x96275868d007a 0xce366804905cd) (w 0xcc364801b009d 0x1340148a988087 0xcc021800d005e 0x21c0330036))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,100059853537304),(1,1139536065151549495),(2,16913277052),(3,1013427018441932824),(4,118209782112297),(5,1139534415145902135),(6,229),(7,1581213),(8,16912228376),(9,14497259673),(10,2072663),(11,25942869597531857995722190437812007971596433260560),(12,15099961385),(13,2072769),(14,38825742830068301261426710116302840588377606619202),(15,16980295766),(16,15034138710),(17,14362001432),(18,118211795673234),(19,3800484190578979160095),(20,1581239),(21,26296202859669463901609992),(22,1581209),(23,15033090088),(24,463918594066292761),(25,15033958497),(26,8412679184485817065497),(27,11946721428),(28,1581229),(29,819723308345516086),(30,1499315),(31,2072733),(32,11946795156),(33,15033180246),(34,8301994199949110419481),(35,26296571794549288422514692),(40,215422725103678892330658742280),(41,12953313425),(42,1581215),(43,2352987320682562229010611902291988),(44,59318949502366034511374695384031141913),(45,5608373196193571995671),(46,12885737536),(48,126456790040604),(52,117660630098006),(57,7822122132365992763416),(58,1491011),(60,1008892088639037473),(61,6845628440),(62,15101239479),(68,963870386418819095),(70,2072790),(75,2015272),(76,8486204919017993052181),(78,125351036977176),(80,116553870213144),(91,14362312790),(95,1531271707766267929),(112,1531279404482338836),(118,5839167553),(122,123159731503188),(124,123159664394264),(128,1603340847884836949),(150,14362132566),(159,1026938377013223508),(160,463926292795531286),(166,1135037413527888044),(174,1908776),(182,13208332683068834242601),(184,76170812957718852141391897),(194,12953460776),(202,3800484190580992565273),(207,292184982837762413826834481177),(216,14227914836),(222,139103523487844),(232,16912449632),(236,76170886951889318751567911),(240,15570092086),(241,819741999438700567),(248,123153624596567),(249,1769512),(250,31435871794170939534786596),(251,15100747816),(288,16913276993),(390,8322211925),(404,886464204399440708808225710148),(408,1139528367697477686),(423,124825059254943575884357657),(424,1900727),(507,30528587061574419771236372),(537,93695551328666361425813529),(558,869295345343127702),(566,13134550210374361849892),(599,1531274456545656852),(727,16980386005),(742,272378244514564324466885181462),(792,3800484193329906098217),(849,3210116305582194663449),(900,3514649),(901,3547417),(907,3547421),(955,1612345298226176038),(1093,124825649627337670324174870),(1094,2353014560199572512209739983388680),(1231,3416405),(1255,3383655),(1261,1540287703248683030),(1269,302093036956018501051574894614),(1286,3514711),(1293,227806659411186194648897060872),(1306,9298230997419579277484),(1328,3481929),(1334,1761493),(1339,3481897),(1387,1843415),(1397,287234733948715503539032981512),(1402,12953510045),(1403,16510623957),(1405,231),(1422,37480722203628425615786028),(1426,3481957),(1447,15100993689),(1453,13134644787616005505101),(1490,108505593847455487841943602),(1507,1761433),(1541,3800484194429417340950),(1584,8264843990133075779605),(1627,15033958525)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2677568 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x23a4365803f1269 0xf8458e403f8086 0x4040f485190a52 0x1644468a1b033e) (w 0x24b433b8c610796 0x85c42c893111fa 0x3d4006883900c6 0x2bec497867f0d96)) (q (w 0x20e41a2803f00f2 0xbc02188e9178e 0x1464294801c8093 0x56c50d87030e0e) (w 0xf2c02c80630d96 0x9448a867718c2 0xd1402488d50012 0x21645e3883900f2))) (q (q (w 0x24b401788e9007e 0x24bc33f893111fa 0x260068afb0086 0x14c40c401d801e) (w 0x15c50d88750392 0x24b433b802d1072 0x6c49a4025801a 0x18c19e80250a56)) (q (w 0x216449683cb1072 0x96006802d18c2 0x94016c02911a9 0x245368915003a) (w 0x26010802f0086 0x1732008c0150021 0x6140ae801d83b2 0xf8c2cd85df1816)))) (q (q (q (w 0x23449e894302e2 0x43c1878afb0996 0x240088559001a 0x7460540218066) (w 0x341f1859b0bbe 0x863648020803b 0x25c347801b11bd 0x23401481708037)) (q (w 0x4400d8afb0996 0x1b2401080090066 0x340de893c8023 0x440f880088037) (w 0x1dda012ccb70043 0xf8c4e7888b03b2 0x131a014c00d0bbe 0xf14020863d029a))) (q (q (w 0x104420780bd08e2 0xa4381876502a6 0x14c40c81c900be 0x3c2b4885910ea) (w 0x57432f8661003a 0x43c0188097030a 0x8435784cb01f2 0x24bc2ef800907c6)) (q (w 0x94008892d15f6 0x117443a4021801a 0x132c07c80fd0212 0x840164029807a) (w 0x24ba010c011004a 0x3e40878afb0282 0x8448a892d0996 0xb600680090022))))) (q (q (q (q (w 0x24bc01280290281 0x2401688d515f6 0x440108915125a 0x2b5c4914009801a) (w 0x6a008c00d0012 0x27200dc0110996 0x6a010c00d0d96 0xc446b40258d96)) (q (w 0x24dc27a807d03e6 0x216a014c00d15f6 0xa448b86a3001e 0x94475805510ee) (w 0x24008801b0042 0xe451a4021801a 0x15a41c786c70c3e 0x61450688770ff6))) (q (q (w 0x124447589db00aa 0x235c48b833b021e 0x7cc41d835109ea 0x8400c81f702ba) (w 0x443408afb126e 0x2400d86af0d4a 0x2b5c0044011801a 0x7a010c0230037)) (q (w 0x242bf81d10036 0x239a012c6cb003f 0x9600d8025001e 0xd4457b803502b9) (w 0x1a2014c00d0d1e 0x32402b402d80aa 0x2427a89130a56 0x79405e8036805f)))) (q (q (q (w 0x29dc384825102a2 0x18c330874f0ea2 0x7cc34e82170866 0x2240db838f005e) (w 0x4400f867110e6 0x8401488d3025a 0x6c01288570012 0x177c00d801f005a)) (q (w 0x7e008801b025a 0x11b45ad805f002d 0x2c940a983290202 0x1c2c38b89cf14c2) (w 0x12bc3c687830f12 0x2240db80c90a56 0x3c02a885710e6 0x244c19d83cb11ce))) (q (q (w 0x19fc2cd84f511a6 0x23e449380b706a2 0x574492802303e6 0x640088afb15ae) (w 0x249200bc009003e 0x5c00d8afb0bbe 0x540e840178022 0x5c36580090afe)) (q (w 0x50402d830c802b 0x4441e8835105a 0x13d40fb8afb002e 0x240ae835103e6) (w 0xec00180048037 0x5741a884cb0afe 0x5044684005801a 0x7200fc35103c2)))))) (q (q (q (q (q (w 0x760d888e5030a 0x50405f806111d9 0x861a78783003a 0x8e438814110f1) (w 0x8c2b4838f0041 0x440f1801f0d96 0xd440f984f515f6 0x14357801b02ba)) (q (w 0x12010c009002e 0x9600480170d96 0x17447281951195 0x6c0108055004a) (w 0x5740f9835109ea 0x6e00480170022 0x4c416800b0481 0x2400b84cb09ea))) (q (q (w 0x3400183308017 0x2400580038482 0x1a005c0170996 0x2400b8011004e) (w 0x1e00d807b042e 0x7bc4cf804701c1 0x18c40fa87bf0a56 0x284186816d0282)) (q (w 0x42f08217000e 0x5c008800b00f6 0x902000c0750036 0x2400180090b5e) (w 0x21e2001c0170996 0x3c02a885d0056 0x18c57d803111da 0x78c028886a800f)))) (q (q (q (w 0x11446c83e300aa 0x5c03180071196 0x400d800915f6 0x3c04c40078006) (w 0xc40d888ed07ee 0x440a1801b15f6 0x400b8003000e 0x50402a80888017)) (q (w 0x2c46588d111b2 0x440008003000e 0x657d80170996 0x2457b80ed027d) (w 0x5c00084cb0d1e 0x2bd40394003801a 0xc3441e882f0c62 0x18c43598aea800f))) (q (q (w 0x5c186859b07c6 0x18c00883cb0cee 0x217435188788017 0x2c4768af500aa) (w 0x177409f8003000e 0x1a3c1a88b4f15ee 0x2457d801b0002 0x3400b84cb0022)) (q (w 0xc4c5d287768003 0x12442cd8141062a 0x20b441e88350007 0x232c00188e4800f) (w 0x27ac00e400380ba 0x28d42b4838f0c3e 0x78c01c801f0046 0x1c0018055030a))))) (q (w 0x1abc352867109ea 0x57400281f306a2 0x6400a8afb03ee 0x1a0400880090002) (w 0xd002e 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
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
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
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
  have u60 := (R u124 Z3052 124)
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2677568 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3892,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z923,(R u36 Z1825 36),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z284,Z3981,Z284,Z284⟩,(R u85 Z1103 85),Z2046,(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨Z515,Z4087,Z515,Z515⟩,(R Z1311 u30 30),(R u37 Z2278 37),Z3424⟩,⟨Z654,Z1559,Z2437,Z3696⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3916,(R u65 Z64 65),(R u65 Z64 65)⟩,Z959,(R u101 Z1890 101),(R u63 Z2823 63)⟩,⟨⟨(R Z404 u80 80),Z4021,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u85 Z1157 85),(R u121 Z2102 121),(R (R u124 (R (R Z3104 u92 92) u122 122) 124) u128 128)⟩,⟨⟨Z541,Z4124,Z541,Z541⟩,Z1366,Z2342,Z3488⟩,⟨(R u94 Z716 94),(R Z1601 u127 127),(R Z2537 u81 81),Z3746⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3935,(R u65 Z118 65),(R u65 Z118 65)⟩,Z994,(R u101 Z1933 101),(R u57 Z2916 57)⟩,⟨⟨Z466,Z4042,Z466,Z466⟩,Z1214,(R Z2164 u122 122),(R u64 (R u63 Z3220 63) 64)⟩,⟨⟨Z564,Z4149,Z564,Z564⟩,Z1406,Z2370,Z3564⟩,⟨Z783,(R u101 (R u65 Z1703 65) 101),Z2601,Z3787⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3956,(R u36 Z160 36),(R u36 Z160 36)⟩,(R Z1039 u92 92),(R u101 Z1986 101),(R u121 Z2938 121)⟩,⟨⟨Z489,Z4065,Z489,Z489⟩,(R u57 Z1242 57),Z2219,Z3327⟩,⟨(R Z613 u80 80),(R u94 Z1538 94),(R u63 Z2394 63),Z3620⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1771 36),Z2651,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3900,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z930 u81 81),(R u36 Z1837 36),Z2753⟩,⟨⟨Z300,Z3990,Z300,Z300⟩,(R u85 Z1109 85),(R u120 Z2053 120),(R u57 Z3015 57)⟩,⟨⟨Z519,Z4092,Z519,Z519⟩,(R u94 Z1320 94),(R u101 Z2317 101),Z3437⟩,⟨(R Z669 u69 69),(R u63 Z1566 63),Z2462,Z3712⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3922,(R u65 Z71 65),(R u65 Z71 65)⟩,Z969,(R u101 Z1895 101),(R u120 Z2839 120)⟩,⟨⟨(R u1 Z411 1),Z4026,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1168 85),Z2117,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z545,Z4128,Z545,Z545⟩,(R Z1389 u92 92),Z2347,Z3508⟩,⟨Z749,(R u64 Z1615 64),Z2563,Z3759⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3943,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1006,(R u101 Z1937 101),(R u57 Z2921 57)⟩,⟨⟨Z472,Z4048,Z472,Z472⟩,(R u120 Z1218 120),(R Z2169 u122 122),(R u64 (R u63 Z3267 63) 64)⟩,⟨Z573,(R Z1470 u30 30),Z2375,Z3570⟩,⟨Z788,(R u36 Z1724 36),Z2618,Z3810⟩⟩,⟨⟨⟨Z175,Z3964,Z175,Z175⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1998 101),(R u121 Z2942 121)⟩,⟨⟨Z498,Z4070,Z498,Z498⟩,(R u57 Z1254 57),Z2250,Z3333⟩,⟨(R (R Z617 u80 80) u92 92),(R u94 Z1542 94),(R u63 Z2401 63),Z3656⟩,⟨Z896,Z1782,(R u124 Z2675 124),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3904,(R u1 Z37 1),(R u1 Z37 1)⟩,Z941,(R (R u36 Z1843 36) u44 44),(R u120 Z2790 120)⟩,⟨⟨Z331,Z4001,Z331,Z331⟩,(R u21 Z1130 21),(R u57 Z2067 57),(R u121 Z3039 121)⟩,⟨⟨Z524,Z4100,Z524,Z524⟩,Z1342,Z2329,Z3451⟩,⟨Z693,(R u63 Z1573 63),(R (R Z2484 u80 80) u128 128),Z3718⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3926,(R u1 Z101 1),(R u1 Z101 1)⟩,Z982,(R u101 (R Z1904 u69 69) 101),(R u120 Z2904 120)⟩,⟨⟨(R u65 Z441 65),Z4032,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1180,(R Z2140 u44 44),Z3166⟩,⟨⟨Z550,Z4135,Z550,Z550⟩,Z1393,Z2358,Z3515⟩,⟨(R Z772 u80 80),(R (R (R Z1657 u80 80) u92 92) u128 128),Z2583,Z3775⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3947,(R u36 Z150 36),(R u36 Z150 36)⟩,Z1013,Z1958,(R u57 Z2925 57)⟩,⟨⟨Z476,Z4054,Z476,Z476⟩,(R u120 Z1223 120),(R Z2191 u44 44),(R u64 (R (R Z3290 u56 56) u60 60) 64)⟩,⟨Z586,(R u85 Z1490 85),Z2382,Z3578⟩,⟨Z792,Z1729,Z2630,Z3820⟩⟩,⟨⟨⟨Z184,Z3970,Z184,Z184⟩,(R u85 Z1066 85),Z2011,(R u57 Z2951 57)⟩,⟨⟨Z503,Z4074,Z503,Z503⟩,(R u121 Z1274 121),Z2256,Z3341⟩,⟨Z622,(R u94 Z1546 94),Z2413,Z3663⟩,⟨Z900,(R Z1812 u100 100),(R u124 (R u120 Z2684 120) 124),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3909,(R u1 Z42 1),(R u1 Z42 1)⟩,Z946,(R u37 Z1879 37),(R u120 Z2794 120)⟩,⟨⟨(R Z349 u69 69),Z4017,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1142 21),(R u57 Z2080 57),(R (R u124 (R Z3099 u122 122) 124) u128 128)⟩,⟨⟨Z531,Z4117,Z531,Z531⟩,Z1362,Z2336,Z3463⟩,⟨(R u94 Z703 94),Z1585,Z2488,Z3724⟩⟩,⟨⟨⟨Z113,Z3931,Z113,Z113⟩,(R Z988 u81 81),(R u37 Z1910 37),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R u65 Z450 65),Z4037,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1194,Z2144,(R u94 Z3194 94)⟩,⟨⟨Z558,Z4142,Z558,Z558⟩,Z1399,Z2366,Z3524⟩,⟨Z779,(R u37 (R u1 Z1677 1) 37),(R Z2592 u122 122),Z3782⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3952,(R u36 Z156 36),(R u36 Z156 36)⟩,Z1031,(R u37 Z1969 37),(R u57 Z2929 57)⟩,⟨⟨Z480,Z4058,Z480,Z480⟩,(R u120 Z1228 120),(R Z2195 u44 44),Z3321⟩,⟨(R Z590 u44 44),(R u94 Z1532 94),(R u63 Z2388 63),Z3613⟩,⟨Z796,(R Z1760 u100 100),Z2644,Z3833⟩⟩,⟨⟨⟨Z261,Z3974,Z261,Z261⟩,(R u21 Z1080 21),(R u36 Z2024 36),(R u57 Z2955 57)⟩,⟨⟨Z507,Z4083,Z507,Z507⟩,Z1296,(R u124 Z2265 124),Z3384⟩,⟨Z645,Z1553,Z2426,Z3670⟩,⟨Z904,(R u36 Z1819 36),(R u37 (R u21 Z2710 21) 37),Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3895,(R u65 Z19 65),(R u65 Z19 65)⟩,Z924,(R u36 Z1828 36),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z288,Z3983,Z288,Z288⟩,(R u94 (R u85 Z1104 85) 94),(R u120 Z2047 120),(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨Z516,Z4088,Z516,Z516⟩,Z1312,Z2299,Z3432⟩,⟨Z657,(R u63 Z1560 63),(R u64 Z2451 64),Z3707⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3918,(R u65 Z65 65),(R u65 Z65 65)⟩,Z962,(R u101 Z1891 101),(R u63 Z2824 63)⟩,⟨⟨(R Z405 u80 80),Z4023,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u85 Z1158 85),(R u121 Z2106 121),Z3105⟩,⟨⟨Z542,Z4125,Z542,Z542⟩,Z1367,Z2344,Z3495⟩,⟨(R Z719 u80 80),(R Z1603 u127 127),Z2541,Z3749⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3938,(R u65 Z125 65),(R u65 Z125 65)⟩,Z997,(R u101 Z1934 101),(R u57 Z2917 57)⟩,⟨⟨Z469,Z4043,Z469,Z469⟩,(R u120 Z1215 120),(R Z2166 u122 122),(R u63 Z3227 63)⟩,⟨⟨Z565,Z4152,Z565,Z565⟩,Z1408,Z2371,Z3566⟩,⟨Z784,(R u101 (R u65 Z1704 65) 101),Z2607,Z3789⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3959,(R u36 Z161 36),(R u36 Z161 36)⟩,(R Z1040 u92 92),(R u101 Z1987 101),(R u121 Z2939 121)⟩,⟨⟨Z495,Z4066,Z495,Z495⟩,(R u57 Z1245 57),Z2220,Z3328⟩,⟨(R (R Z614 u80 80) u92 92),(R u94 Z1539 94),Z2395,Z3651⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1773 36),(R u36 Z2657 36),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3901,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z932 u81 81),(R (R u36 Z1839 36) u44 44),Z2770⟩,⟨⟨Z308,Z3995,Z308,Z308⟩,(R u94 (R u85 Z1110 85) 94),(R u120 Z2057 120),(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨Z520,Z4093,Z520,Z520⟩,(R u94 Z1331 94),(R u101 Z2320 101),Z3439⟩,⟨(R Z670 u69 69),(R u63 Z1569 63),Z2466,Z3713⟩⟩,⟨⟨⟨Z88,Z3923,Z88,Z88⟩,Z979,(R u101 Z1896 101),(R u120 Z2842 120)⟩,⟨⟨Z429,Z4027,Z429,Z429⟩,(R u85 Z1169 85),Z2135,(R u121 Z3137 121)⟩,⟨⟨Z546,Z4131,Z546,Z546⟩,(R Z1390 u92 92),Z2348,Z3509⟩,⟨Z750,(R u64 Z1626 64),Z2565,Z3763⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3944,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1007,(R u101 Z1939 101),(R u57 Z2922 57)⟩,⟨⟨Z473,Z4050,Z473,Z473⟩,Z1219,Z2170,(R u64 (R u63 Z3268 63) 64)⟩,⟨Z576,(R u94 (R u85 Z1475 85) 94),Z2377,Z3572⟩,⟨Z789,(R u36 Z1726 36),Z2619,Z3813⟩⟩,⟨⟨⟨Z178,Z3965,Z178,Z178⟩,(R u85 Z1060 85),(R u101 Z1999 101),(R u121 Z2943 121)⟩,⟨⟨Z499,Z4071,Z499,Z499⟩,(R u121 Z1265 121),(R u124 Z2252 124),Z3335⟩,⟨Z618,(R u94 Z1543 94),(R u63 Z2402 63),Z3658⟩,⟨Z897,Z1785,(R u124 (R u120 Z2678 120) 124),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3905,(R u1 Z38 1),(R u1 Z38 1)⟩,Z943,(R (R u36 Z1844 36) u44 44),(R u120 Z2791 120)⟩,⟨⟨Z334,Z4003,Z334,Z334⟩,(R u21 Z1131 21),(R u57 Z2070 57),(R u121 Z3040 121)⟩,⟨⟨Z525,Z4114,Z525,Z525⟩,Z1344,Z2330,Z3454⟩,⟨(R Z694 u30 30),Z1580,(R (R Z2485 u80 80) u128 128),Z3719⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3927,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z983 u81 81),Z1905,(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R u65 Z443 65),Z4034,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1182,(R Z2141 u44 44),(R u64 Z3172 64)⟩,⟨⟨Z554,Z4136,Z554,Z554⟩,Z1395,Z2359,Z3517⟩,⟨(R Z773 u80 80),Z1659,(R Z2588 u122 122),Z3776⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3948,(R u36 Z151 36),(R u36 Z151 36)⟩,Z1014,(R u37 Z1959 37),(R u57 Z2926 57)⟩,⟨⟨Z477,Z4055,Z477,Z477⟩,Z1225,(R Z2192 u44 44),Z3317⟩,⟨(R Z587 u44 44),(R u94 Z1527 94),Z2383,Z3579⟩,⟨Z793,Z1732,Z2641,Z3821⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3971,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u85 Z1068 85),(R u36 Z2016 36),(R u57 Z2952 57)⟩,⟨⟨Z504,Z4077,Z504,Z504⟩,(R u121 Z1277 121),(R u124 Z2259 124),Z3345⟩,⟨Z625,(R u94 Z1547 94),Z2415,Z3665⟩,⟨Z901,(R Z1813 u100 100),(R u120 Z2686 120),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3910,(R u1 Z45 1),(R u1 Z45 1)⟩,Z954,(R u37 Z1885 37),Z2797⟩,⟨⟨(R Z352 u69 69),Z4018,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1144 21),(R u121 Z2093 121),(R (R u124 (R (R Z3100 u92 92) u122 122) 124) u128 128)⟩,⟨⟨Z532,Z4118,Z532,Z532⟩,Z1363,Z2339,Z3465⟩,⟨(R u94 Z705 94),Z1587,(R u57 Z2490 57),Z3733⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3932,(R u65 Z115 65),(R u65 Z115 65)⟩,Z989,(R u37 Z1913 37),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z455,Z4039,Z455,Z455⟩,Z1199,Z2154,(R u94 Z3204 94)⟩,⟨⟨Z559,Z4143,Z559,Z559⟩,Z1400,Z2367,Z3525⟩,⟨Z780,(R u37 (R u1 Z1678 1) 37),(R Z2593 u122 122),Z3783⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3953,(R u36 Z157 36),(R u36 Z157 36)⟩,(R Z1036 u92 92),(R u37 Z1971 37),(R u121 Z2935 121)⟩,⟨⟨Z481,Z4059,Z481,Z481⟩,Z1229,Z2196,Z3322⟩,⟨(R Z591 u44 44),(R u94 Z1533 94),Z2389,Z3614⟩,⟨Z801,(R Z1761 u100 100),Z2645,Z3835⟩⟩,⟨⟨⟨Z262,Z3975,Z262,Z262⟩,(R u21 Z1082 21),(R u36 Z2029 36),(R u57 Z2956 57)⟩,⟨⟨Z510,Z4084,Z510,Z510⟩,Z1302,(R u124 Z2268 124),Z3410⟩,⟨Z647,Z1554,(R Z2429 u127 127),Z3689⟩,⟨Z906,(R u36 Z1821 36),(R u37 (R u21 Z2716 21) 37),Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3896,(R u65 Z21 65),(R u65 Z21 65)⟩,Z925,(R u36 Z1830 36),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z296 u69 69),Z3985,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1106 85),(R u120 Z2051 120),(R u57 Z3013 57)⟩,⟨⟨Z517,Z4089,Z517,Z517⟩,(R Z1313 u30 30),(R u101 Z2304 101),Z3433⟩,⟨(R Z666 u69 69),(R u63 Z1562 63),(R u64 Z2455 64),Z3708⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3919,(R u65 Z69 65),(R u65 Z69 65)⟩,Z967,(R u101 Z1892 101),(R Z2829 u56 56)⟩,⟨⟨Z406,Z4024,Z406,Z406⟩,(R u85 Z1159 85),(R u121 Z2109 121),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z543,Z4126,Z543,Z543⟩,Z1384,Z2345,Z3501⟩,⟨Z724,(R Z1605 u127 127),Z2548,Z3756⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3940,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1000,(R u101 Z1935 101),(R u57 Z2918 57)⟩,⟨⟨Z470,Z4044,Z470,Z470⟩,Z1216,(R Z2167 u122 122),(R u63 Z3231 63)⟩,⟨⟨Z566,Z4158,Z566,Z566⟩,Z1411,Z2372,Z3568⟩,⟨Z786,Z1712,Z2615,Z3791⟩⟩,⟨⟨⟨Z172,Z3961,Z172,Z172⟩,(R Z1041 u92 92),(R u101 Z1995 101),(R u121 Z2940 121)⟩,⟨⟨Z496,Z4068,Z496,Z496⟩,(R u57 Z1248 57),Z2221,Z3330⟩,⟨(R Z615 u92 92),(R u94 Z1540 94),(R u63 Z2398 63),Z3652⟩,⟨Z883,(R u36 Z1774 36),(R u36 Z2663 36),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3902,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z934 u81 81),(R (R u36 Z1840 36) u44 44),Z2771⟩,⟨⟨Z309,Z3997,Z309,Z309⟩,(R u94 (R u85 Z1111 85) 94),(R Z2059 u100 100),(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨Z521,Z4094,Z521,Z521⟩,(R (R Z1338 u92 92) u122 122),(R u101 Z2322 101),Z3445⟩,⟨Z671,(R u63 Z1571 63),Z2472,Z3715⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3924,(R u1 Z90 1),(R u1 Z90 1)⟩,Z980,(R u101 Z1898 101),(R Z2858 u127 127)⟩,⟨⟨(R u65 Z434 65),Z4028,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1170 85),(R Z2138 u44 44),(R u121 Z3138 121)⟩,⟨⟨Z547,Z4133,Z547,Z547⟩,(R Z1391 u92 92),Z2353,Z3510⟩,⟨Z763,(R Z1627 u30 30),Z2567,Z3764⟩⟩,⟨⟨⟨Z141,Z3945,Z141,Z141⟩,Z1011,(R u101 Z1941 101),(R u57 Z2923 57)⟩,⟨⟨Z474,Z4051,Z474,Z474⟩,(R u120 Z1221 120),Z2187,(R u64 (R u63 Z3274 63) 64)⟩,⟨Z579,(R u94 (R u85 Z1481 85) 94),Z2379,Z3574⟩,⟨Z790,(R u36 Z1727 36),Z2620,Z3816⟩⟩,⟨⟨⟨Z179,Z3966,Z179,Z179⟩,(R u85 Z1062 85),(R u101 Z2000 101),(R u121 Z2944 121)⟩,⟨⟨Z500,Z4072,Z500,Z500⟩,(R u121 Z1268 121),Z2253,Z3337⟩,⟨Z619,(R u94 Z1544 94),Z2409,Z3660⟩,⟨Z898,Z1791,(R u120 Z2680 120),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3907,(R u1 Z39 1),(R u1 Z39 1)⟩,Z944,(R u37 Z1873 37),(R u120 Z2792 120)⟩,⟨⟨Z335,Z4006,Z335,Z335⟩,(R u21 Z1133 21),(R u57 Z2074 57),(R u121 Z3041 121)⟩,⟨⟨Z528,Z4115,Z528,Z528⟩,Z1349,Z2333,Z3456⟩,⟨(R Z696 u30 30),Z1582,(R (R Z2486 u80 80) u128 128),Z3721⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3929,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z984 u81 81),(R u37 Z1907 37),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R u65 Z447 65),Z4035,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1187,Z2142,(R Z3183 u30 30)⟩,⟨⟨Z555,Z4139,Z555,Z555⟩,Z1396,Z2361,Z3519⟩,⟨(R Z775 u80 80),(R u37 (R u1 Z1666 1) 37),(R Z2589 u122 122),Z3778⟩⟩,⟨⟨⟨Z153,Z3950,Z153,Z153⟩,Z1015,(R u37 Z1960 37),(R u57 Z2927 57)⟩,⟨⟨Z478,Z4056,Z478,Z478⟩,(R u120 Z1226 120),(R Z2193 u44 44),Z3318⟩,⟨(R Z588 u44 44),(R u94 Z1529 94),(R u63 Z2385 63),Z3589⟩,⟨Z794,Z1755,Z2642,Z3823⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3972,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u85 Z1073 85),(R u36 Z2018 36),(R u57 Z2953 57)⟩,⟨⟨Z505,Z4081,Z505,Z505⟩,(R Z1282 u81 81),(R u124 Z2261 124),Z3372⟩,⟨(R Z643 u5 5),(R u94 Z1550 94),Z2417,Z3666⟩,⟨Z902,(R Z1814 u100 100),(R u124 Z2688 124),Z3880⟩⟩⟩,⟨⟨⟨⟨Z61,Z3911,Z61,Z61⟩,Z956,(R u37 (R Z1888 u5 5) 37),Z2804⟩,⟨⟨(R Z400 u80 80),Z4019,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u21 Z1145 21),(R u121 Z2096 121),(R (R u124 (R (R Z3101 u92 92) u122 122) 124) u128 128)⟩,⟨⟨Z533,Z4119,Z533,Z533⟩,Z1364,Z2340,Z3467⟩,⟨(R u94 Z707 94),Z1591,Z2511,Z3737⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3933,(R u65 Z116 65),(R u65 Z116 65)⟩,Z991,(R u37 Z1915 37),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z459,Z4040,Z459,Z459⟩,(R Z1206 u56 56),Z2158,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z560,Z4146,Z560,Z560⟩,Z1402,Z2368,Z3545⟩,⟨Z781,(R u101 (R u65 Z1692 65) 101),Z2594,Z3784⟩⟩,⟨⟨⟨Z158,Z3954,Z158,Z158⟩,(R Z1037 u92 92),(R u37 Z1974 37),(R u121 Z2936 121)⟩,⟨⟨Z484,Z4060,Z484,Z484⟩,Z1235,Z2217,Z3323⟩,⟨Z606,(R u94 Z1536 94),(R u63 Z2390 63),Z3616⟩,⟨(R u21 (R u1 Z836 1) 21),Z1765,Z2647,Z3839⟩⟩,⟨⟨⟨Z264,Z3976,Z264,Z264⟩,(R u21 Z1083 21),(R Z2035 u56 56),Z2999⟩,⟨⟨Z512,Z4085,Z512,Z512⟩,(R Z1309 u30 30),(R Z2271 u100 100),Z3412⟩,⟨Z648,(R u63 Z1557 63),(R Z2434 u127 127),Z3690⟩,⟨Z920,(R u36 Z1822 36),(R u37 (R u21 Z2719 21) 37),Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3897,(R u65 Z23 65),(R u65 Z23 65)⟩,Z929,(R u36 Z1834 36),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z298 u69 69),Z3987,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u94 (R u85 Z1107 85) 94),Z2052,(R u57 Z3014 57)⟩,⟨⟨Z518,Z4090,Z518,Z518⟩,(R Z1314 u30 30),(R u101 Z2311 101),Z3436⟩,⟨(R Z668 u69 69),(R u63 Z1563 63),(R Z2457 u44 44),Z3710⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3920,(R u65 Z70 65),(R u65 Z70 65)⟩,Z968,(R u101 Z1894 101),(R u120 Z2838 120)⟩,⟨⟨(R u1 Z408 1),Z4025,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1166 85),Z2112,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z544,Z4127,Z544,Z544⟩,(R Z1388 u92 92),Z2346,Z3505⟩,⟨Z747,Z1606,Z2562,Z3758⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3941,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1003,(R u101 Z1936 101),(R u57 Z2920 57)⟩,⟨⟨Z471,Z4045,Z471,Z471⟩,(R u120 Z1217 120),(R Z2168 u122 122),(R u63 Z3237 63)⟩,⟨⟨Z568,Z4159,Z568,Z568⟩,Z1447,Z2374,Z3569⟩,⟨Z787,(R u36 Z1723 36),Z2616,Z3792⟩⟩,⟨⟨⟨Z173,Z3963,Z173,Z173⟩,(R u21 Z1050 21),(R u101 Z1996 101),(R u121 Z2941 121)⟩,⟨⟨Z497,Z4069,Z497,Z497⟩,(R u57 Z1251 57),Z2222,Z3331⟩,⟨(R (R Z616 u80 80) u92 92),(R u94 Z1541 94),(R u63 Z2399 63),Z3653⟩,⟨Z894,(R u36 Z1775 36),(R u120 Z2674 120),Z3866⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3903,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z936,(R (R u36 Z1842 36) u44 44),(R Z2777 u56 56)⟩,⟨⟨(R Z323 u5 5),Z3999,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1129,Z2064,(R u124 (R u121 Z3029 121) 124)⟩,⟨⟨Z522,Z4099,Z522,Z522⟩,Z1341,Z2325,Z3446⟩,⟨Z678,(R u63 Z1572 63),(R Z2482 u128 128),Z3716⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3925,(R u1 Z92 1),(R u1 Z92 1)⟩,Z981,(R u101 Z1901 101),(R u120 Z2897 120)⟩,⟨⟨(R u65 Z437 65),Z4029,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1171 85),(R Z2139 u44 44),Z3158⟩,⟨⟨Z548,Z4134,Z548,Z548⟩,(R Z1392 u92 92),Z2356,Z3512⟩,⟨(R Z771 u80 80),(R u94 Z1634 94),Z2579,Z3774⟩⟩,⟨⟨⟨Z149,Z3946,Z149,Z149⟩,Z1012,Z1957,(R u57 Z2924 57)⟩,⟨⟨Z475,Z4052,Z475,Z475⟩,Z1222,Z2188,(R u64 Z3280 64)⟩,⟨Z582,(R u85 Z1487 85),Z2380,Z3577⟩,⟨Z791,(R u36 Z1728 36),Z2624,Z3817⟩⟩,⟨⟨⟨Z181,Z3967,Z181,Z181⟩,(R u85 Z1064 85),Z2009,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z501,Z4073,Z501,Z501⟩,(R u121 Z1271 121),(R u124 Z2255 124),Z3339⟩,⟨Z621,(R u94 Z1545 94),Z2412,Z3661⟩,⟨Z899,Z1811,(R u124 Z2682 124),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3908,(R u1 Z41 1),(R u1 Z41 1)⟩,Z945,(R u37 Z1876 37),(R u120 Z2793 120)⟩,⟨⟨Z344,Z4013,Z344,Z344⟩,(R u21 Z1140 21),(R u57 Z2076 57),(R u124 Z3086 124)⟩,⟨⟨Z530,Z4116,Z530,Z530⟩,Z1358,Z2335,Z3458⟩,⟨(R Z697 u30 30),Z1584,(R (R Z2487 u80 80) u128 128),Z3722⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3930,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z985 u81 81),(R u37 Z1908 37),(R u120 Z2908 120)⟩,⟨⟨(R u65 Z449 65),Z4036,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1193,(R Z2143 u44 44),(R u94 Z3193 94)⟩,⟨⟨Z557,Z4141,Z557,Z557⟩,Z1397,Z2365,Z3521⟩,⟨Z778,(R u37 (R u1 Z1672 1) 37),(R Z2591 u122 122),Z3780⟩⟩,⟨⟨⟨Z155,Z3951,Z155,Z155⟩,Z1022,(R u37 Z1961 37),(R u57 Z2928 57)⟩,⟨⟨Z479,Z4057,Z479,Z479⟩,(R u120 Z1227 120),(R Z2194 u44 44),Z3319⟩,⟨(R Z589 u44 44),(R u94 Z1530 94),Z2387,Z3595⟩,⟨Z795,Z1758,Z2643,Z3830⟩⟩,⟨⟨⟨Z247,Z3973,Z247,Z247⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u36 Z2022 36),(R u57 Z2954 57)⟩,⟨⟨Z506,Z4082,Z506,Z506⟩,Z1288,Z2262,Z3380⟩,⟨(R Z644 u5 5),(R u94 Z1551 94),Z2421,Z3668⟩,⟨Z903,(R Z1815 u100 100),(R u124 (R u120 Z2691 120) 124),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3913,(R u65 Z63 65),(R u65 Z63 65)⟩,Z957,(R u101 Z1889 101),Z2806⟩,⟨⟨(R Z403 u80 80),Z4020,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u85 Z1156 85),(R u121 Z2100 121),(R u124 (R (R Z3102 u92 92) u122 122) 124)⟩,⟨⟨Z539,Z4122,Z539,Z539⟩,Z1365,Z2341,Z3471⟩,⟨(R u94 Z714 94),Z1596,(R u121 Z2516 121),Z3742⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3934,(R u65 Z117 65),(R u65 Z117 65)⟩,Z992,(R u101 Z1932 101),(R u57 Z2914 57)⟩,⟨⟨Z463,Z4041,Z463,Z463⟩,Z1213,Z2161,(R u64 (R u63 Z3219 63) 64)⟩,⟨⟨Z561,Z4148,Z561,Z561⟩,Z1405,Z2369,Z3563⟩,⟨Z782,(R u101 (R u65 Z1698 65) 101),Z2598,Z3786⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3955,(R u36 Z159 36),(R u36 Z159 36)⟩,Z1038,(R u101 Z1985 101),(R u121 Z2937 121)⟩,⟨⟨Z488,Z4063,Z488,Z488⟩,(R u57 Z1239 57),Z2218,Z3325⟩,⟨(R (R Z612 u80 80) u92 92),(R u94 Z1537 94),(R u63 Z2392 63),Z3619⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1770 36),(R u36 Z2650 36),Z3840⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3979,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1086 21),(R u120 Z2045 120),(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨Z513,Z4086,Z513,Z513⟩,(R Z1310 u30 30),Z2276,Z3417⟩,⟨Z651,Z1558,Z2435,Z3694⟩,⟨Z922,(R u36 Z1824 36),(R u37 (R u21 Z2720 21) 37),Z3888⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
