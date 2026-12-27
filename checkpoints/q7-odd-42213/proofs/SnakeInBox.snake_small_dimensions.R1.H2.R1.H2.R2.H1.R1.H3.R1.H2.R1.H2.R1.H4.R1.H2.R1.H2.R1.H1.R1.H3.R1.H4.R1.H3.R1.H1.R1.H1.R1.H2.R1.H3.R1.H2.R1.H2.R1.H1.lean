import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s2752789 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1335363) (lf 57349) (lf 57349)) (lf 1433763) (lf 13893165199) (lf 8255135803)) (node (node (lf 95117487743109) (lf 688195) (lf 95117487743109) (lf 95117487743109)) (lf 3691421747) (lf 53332555767837) (lf 3522833)) (node (node (lf 2214780937) (lf 16912449643) (lf 2214780937) (lf 2214780937)) (lf 68723570860061) (lf 1892581) (lf 3244363)) (node (lf 123705863938193) (lf 1859779) (lf 8855513644349823500462) (lf 3408255))) (node (node (node (lf 2483101701) (lf 16107462768) (lf 2483101701) (lf 2483101701)) (lf 11879686309) (lf 16174948557) (lf 139104127525053)) (node (node (lf 82209907429036952849072136) (lf 16912449603) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11363716799950764785684) (lf 123709890863261) (lf 3227943)) (node (lf 981886983952621714) (lf 139100905971885) (lf 1117024664420122792) (lf 3473761)) (node (lf 55528088969221) (lf 15503909063) (lf 958547) (lf 125353990062096))) (node (node (node (lf 13221798021) (lf 11275165736) (lf 13221798021) (lf 13221798021)) (lf 7449600047) (lf 6241820693) (lf 140754603163886)) (node (node (lf 3556941843) (lf 126458199326806) (lf 3556941843) (lf 3556941843)) (lf 11437512780695877238806) (lf 53332690051153) (lf 3227955)) (node (lf 8117414157133615939732) (lf 8523341855) (lf 68726792429613) (lf 3309933)) (node (lf 56628003282983) (lf 1695939) (lf 1859795) (lf 125354795368476))) (node (node (node (lf 1122313) (lf 136351522422836) (lf 1122313) (lf 1122313)) (lf 3288703017) (lf 991317) (lf 1157564759124345056)) (node (node (lf 2080563207) (lf 15301697636) (lf 2080563207) (lf 2080563207)) (lf 136351858475176) (lf 13134604253569890156580) (lf 3350935)) (node (lf 1318945) (lf 4228358177) (lf 62129856897071) (lf 3408249)) (node (lf 8486285992611741450374) (lf 14027432077) (lf 8121147447) (lf 123155906297886)))) (node (node (node (node (lf 1106053) (lf 14362001443) (lf 1106053) (lf 1106053)) (lf 1925307) (lf 62128917192783) (lf 17114816731)) (node (node (lf 918828892453707908) (lf 15033172035) (lf 918828892453707908) (lf 918828892453707908)) (lf 3691405331) (lf 68725718556749) (lf 3424537)) (node (node (lf 172041) (lf 136355548954736) (lf 172041) (lf 172041)) (lf 4094009373) (lf 2040039) (lf 3211601)) (node (lf 319523) (lf 11953868503918561476612) (lf 1657386792662171728) (lf 85771570872336))) (node (node (node (lf 2483200005) (lf 16912769148) (lf 2483200005) (lf 2483200005)) (lf 11611185293) (lf 16175079633) (lf 1139548160517701820)) (node (node (lf 7674638247921714299016) (lf 14362001492) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 103916265447589) (lf 1135028616763637916) (lf 3457321)) (node (lf 85837127663781805736280084) (lf 1135011022429913244) (lf 1007723) (lf 3391845)) (node (lf 88255274378863047984037892) (lf 127008023044231) (lf 974931) (lf 138548129792016))) (node (node (node (lf 4764803079) (lf 138549740404776) (lf 4764803079) (lf 4764803079)) (lf 11879702671) (lf 1761367) (lf 140204511707326)) (node (node (lf 3556941829) (lf 136353804124246) (lf 3556941829) (lf 3556941829)) (lf 105015642742935) (lf 140752589652176) (lf 3473717)) (node (lf 1302559) (lf 96114251522628260181950494) (lf 139104396091621) (lf 3342703)) (node (lf 56628540203047) (lf 1679437) (lf 8121131109) (lf 131951865233436))) (node (node (node (lf 2751537157) (lf 13087719478) (lf 2751537157) (lf 2751537157)) (lf 7583703081) (lf 6376104027) (lf 3227907)) (node (node (lf 5838921751) (lf 138553766936676) (lf 5838921751) (lf 5838921751)) (lf 4228341787) (lf 1892455) (lf 3473729)) (node (lf 270367) (lf 175926021685280) (lf 69826438291503) (lf 3539321)) (node (lf 1333091880732508196) (lf 15906480269) (lf 7986798647) (lf 15771877406)))) (node (node (node (node (lf 1204359) (lf 15301640227) (lf 1204359) (lf 1204359)) (lf 4094042157) (lf 12396644407632502292496) (lf 14020088513050675347516)) (node (node (lf 96217938927759) (lf 15435874371) (lf 96217938927759) (lf 96217938927759)) (lf 12148170899) (lf 105180088500219139439820828) (lf 3391773)) (node (node (lf 32437673631771) (lf 139654620758136) (lf 32437673631771) (lf 32437673631771)) (lf 68723570810925) (lf 1974501) (lf 3211609)) (node (lf 1368227) (lf 15369543813) (lf 1657386792527724592) (lf 92368640737296))) (node (node (node (lf 10000343173) (lf 100066832859176) (lf 10000343173) (lf 10000343173)) (lf 1433647) (lf 6107603027) (lf 69826438225983)) (node (node (lf 1543675923) (lf 876628) (lf 1543675923) (lf 1543675923)) (lf 828761849185206420) (lf 69825498701855) (lf 3195179)) (node (lf 103914386186381) (lf 4228341815) (lf 2056427) (lf 3539301)) (node (lf 99517145063557) (lf 1630345) (lf 1007667) (lf 10940022812))) (node (node (node (lf 10134560903) (lf 12080283700) (lf 10134560903) (lf 10134560903)) (lf 16040452263) (lf 118211594469526) (lf 141304358969585)) (node (node (lf 99516339626131) (lf 126458870415456) (lf 99516339626131) (lf 99516339626131)) (lf 855785096552431766) (lf 140752589553824) (lf 3408183)) (node (lf 105014166282391) (lf 105015642808479) (lf 139104127590605) (lf 3457393)) (node (lf 100617059377319) (lf 5436448781) (lf 8389566549) (lf 10940039198))) (node (node (node (lf 92918464454789) (lf 125356540198966) (lf 92918464454789) (lf 92918464454789)) (lf 97318524493969) (lf 1126020867820241050) (lf 3326211)) (node (node (lf 118209782145171) (lf 131956831289446) (lf 118209782145171) (lf 118209782145171)) (lf 12819325083) (lf 13208400242012120989734) (lf 3227973)) (node (lf 6509830173) (lf 1597507) (lf 140203907735759) (lf 3391869)) (node (lf 11342766245) (lf 6376005711) (lf 17249018041) (lf 139648580960286)))) (node (node (node (node (lf 1597587) (lf 1925155) (lf 1597587) (lf 1597587)) (lf 7315234853) (lf 132506252353743) (lf 14020088509751603462204)) (node (node (lf 113811198828687) (lf 16107044931) (lf 113811198828687) (lf 113811198828687)) (lf 1482805) (lf 139103322218715) (lf 3178789)) (node (lf 120407194837147) (lf 103916399665309) (lf 2040049) (lf 3293533)) (node (lf 29140078370853) (lf 56630151012359) (lf 9445818464107209818288) (lf 13087408144))) (node (node (node (lf 11074117765) (lf 117659019165736) (lf 11074117765) (lf 11074117765)) (lf 4228243495) (lf 14430134419) (lf 14093884496544365527102)) (node (node (lf 14161191059) (lf 16912449620) (lf 14161191059) (lf 14161191059)) (lf 34638307581975) (lf 69825364418591) (lf 3326251)) (node (lf 103914654638221) (lf 4228309023) (lf 62129722662957) (lf 3457383)) (node (lf 8412526040113757855906) (lf 12175328519692063703106) (lf 111830139851395718072385586) (lf 13087506460))) (node (node (node (lf 11208417415) (lf 126455917625396) (lf 11208417415) (lf 11208417415)) (lf 1450033) (lf 712789) (lf 141304224751841)) (node (node (lf 98966516703364) (lf 136354475212896) (lf 98966516703364) (lf 98966516703364)) (lf 136901614297257) (lf 1876069) (lf 3522871)) (node (lf 855771900802187414) (lf 860289795624386718) (lf 8855504637150434525356) (lf 3391859)) (node (lf 100617059360903) (lf 7315628109) (lf 7852433461) (lf 10603749406))) (node (node (node (lf 1155085) (lf 131953610063926) (lf 1155085) (lf 1155085)) (lf 1080961229026328744) (lf 68725718605909) (lf 3547567)) (node (node (lf 118209782145159) (lf 16107044971) (lf 118209782145159) (lf 118209782145159)) (lf 4094124061) (lf 131407143297191) (lf 3227975)) (node (lf 794657) (lf 811075) (lf 140203773452463) (lf 3506557)) (node (lf 1433773) (lf 7449862223) (lf 8389615707) (lf 12080930868))))) (node (node (node (node (node (lf 155653) (lf 1597603) (lf 155653) (lf 155653)) (lf 1532079) (lf 16040714383) (lf 17114833147)) (node (node (lf 95118293082253) (lf 1597524) (lf 95118293082253) (lf 95118293082253)) (lf 3959857203) (lf 68725987057741) (lf 3391763)) (node (node (lf 270359) (lf 16913358972) (lf 270359) (lf 270359)) (lf 4094074925) (lf 15504023721) (lf 3260747)) (node (lf 88521290514576) (lf 1613893) (lf 9372026984762365821102) (lf 3441023))) (node (node (node (lf 4630585349) (lf 16643981347) (lf 4630585349) (lf 4630585349)) (lf 12685025453) (lf 14027432081) (lf 1153060609606910172)) (node (node (lf 82209907429036952849055752) (lf 16913031292) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 11363716796102272647188) (lf 139103322218653) (lf 3375401)) (node (lf 1286173) (lf 139100905971869) (lf 893035) (lf 3490145)) (node (lf 55528894341157) (lf 14430036103) (lf 958515) (lf 126453501706256))) (node (node (node (lf 7231862348606289805445) (lf 15771959336) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 91277957943850287122137102) (lf 5704818709) (lf 1153061709118554302)) (node (node (lf 5704425491) (lf 14362173526) (lf 5704425491) (lf 5704425491)) (lf 11437512784544503480342) (lf 12986944728738600452128) (lf 3375413)) (node (lf 8117414157133615939724) (lf 69823216705591) (lf 110016382146554406048989228) (lf 3342701)) (node (lf 30239321546759) (lf 1794255) (lf 1728691) (lf 126454307012636))) (node (node (node (lf 1140924423) (lf 138550545711156) (lf 1140924423) (lf 1140924423)) (lf 3288702993) (lf 991329) (lf 3162371)) (node (node (lf 3691241495) (lf 15772450916) (lf 3691241495) (lf 3691241495)) (lf 136351858458792) (lf 13134604257418382180388) (lf 3375425)) (node (lf 2214846493) (lf 4228259873) (lf 69826572574799) (lf 3424633)) (node (lf 1384489) (lf 14832738501) (lf 8523800679) (lf 125354929586206)))) (node (node (node (node (lf 1204357) (lf 14362632278) (lf 1204357) (lf 1204357)) (lf 1053944579064430754) (lf 62127843434513) (lf 17114816699)) (node (node (lf 43432789811215) (lf 15033983072) (lf 43432789811215) (lf 43432789811215)) (lf 92484965266054652776169490) (lf 51132995575837) (lf 3473689)) (node (node (lf 270345) (lf 138554572243056) (lf 270345) (lf 270345)) (lf 8389107757) (lf 16711999657) (lf 3391829)) (node (lf 417827) (lf 11953940561512599404548) (lf 1657386792662171696) (lf 86871082516496))) (node (node (node (lf 4630683653) (lf 17046683683) (lf 4630683653) (lf 4630683653)) (lf 15906218149) (lf 15101206673) (lf 1153060608667254972)) (node (node (lf 7674638256168252850316) (lf 15033172052) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 103915996881045) (lf 69825498701915) (lf 3506473)) (node (lf 85837127663781805736230924) (lf 1135011022429847708) (lf 1941739) (lf 3424613)) (node (lf 88255274414894044026257412) (lf 8486466157489704943750) (lf 974899) (lf 139647641436176))) (node (node (node (lf 2617434119) (lf 139649252048936) (lf 2617434119) (lf 2617434119)) (lf 16040468655) (lf 118211661586583) (lf 141304359002361)) (node (node (lf 5704425477) (lf 138552827412566) (lf 5704425477) (lf 5704425477)) (lf 855785096552530086) (lf 123709823778976) (lf 3506485)) (node (lf 86441664369572614550798358) (lf 105015911309471) (lf 139104396091597) (lf 3375473)) (node (lf 56628540137479) (lf 5436448837) (lf 8121131093) (lf 136349911810076))) (node (node (node (lf 2751602697) (lf 12214501430) (lf 2751602697) (lf 2751602697)) (lf 62125695639569) (lf 104576584825608357357961242) (lf 3252619)) (node (node (lf 84023517546408279781031942) (lf 139653278580836) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 94905178124558541550665754) (lf 13208400242012121219142) (lf 3522881)) (node (lf 2214846481) (lf 1441185969645944864) (lf 110620845065368920025317422) (lf 3187075)) (node (lf 1333088032240467976) (lf 8707854109071898083468) (lf 7986667575) (lf 131951999451166)))) (node (node (node (node (lf 1335431) (lf 15302156388) (lf 1335431) (lf 1335431)) (lf 7315267629) (lf 15101206735) (lf 14020088513050675216444)) (node (node (lf 113810124972175) (lf 15436636262) (lf 113810124972175) (lf 113810124972175)) (lf 12550856883) (lf 105181121531399715726983196) (lf 3490077)) (node (node (lf 50029859676187) (lf 139654889193596) (lf 50029859676187) (lf 50029859676187)) (lf 68723570810909) (lf 2040037) (lf 3391835)) (node (lf 1466531) (lf 125907840311429) (lf 16175194321) (lf 98965710602256))) (node (node (node (lf 11074084997) (lf 11274838056) (lf 11074084997) (lf 11074084997)) (lf 3288719399) (lf 5704933395) (lf 14093884496544902529118)) (node (node (lf 1812127763) (lf 1925204) (lf 1812127763) (lf 1812127763)) (lf 846776247694688404) (lf 69825364451415) (lf 3244331)) (node (lf 121506572230797) (lf 4228341791) (lf 1941613) (lf 3359079)) (node (lf 99517413499013) (lf 114362498449544) (lf 811091) (lf 92369446043676))) (node (node (node (lf 11208302727) (lf 117659824472116) (lf 11208302727) (lf 11208302727)) (lf 16040583343) (lf 14430027926) (lf 141304358969569)) (node (node (lf 99516339626117) (lf 15033262176) (lf 99516339626117) (lf 99516339626117)) (lf 855784546461073558) (lf 1153045214430625952) (lf 3424567)) (node (lf 87421577519247) (lf 140200551833775) (lf 139104127590573) (lf 3482023)) (node (lf 100616656707719) (lf 6241755205) (lf 8389566517) (lf 92369580261406))) (node (node (node (lf 9731907717) (lf 126456051843126) (lf 9731907717) (lf 9731907717)) (lf 132503030849681) (lf 1810525) (lf 3350935)) (node (node (lf 100615985488007) (lf 136354877866086) (lf 100615985488007) (lf 100615985488007)) (lf 9224227824150620029082) (lf 108203214782563297027211302) (lf 3293509)) (node (lf 2214830097) (lf 565315) (lf 140203907735727) (lf 3416479)) (node (lf 6789194545579406164104) (lf 7449747535) (lf 17181909176) (lf 11274616867)))) (node (node (node (node (lf 873787397950718084) (lf 1335403) (lf 873787397950718084) (lf 873787397950718084)) (lf 7315365933) (lf 123709085573265) (lf 141304224768237)) (node (node (lf 927837190414786694) (lf 16107724912) (lf 927837190414786694) (lf 927837190414786694)) (lf 33538661720085) (lf 123709890977949) (lf 3227941)) (node (lf 102814874558611) (lf 139100906021045) (lf 16712081577) (lf 3211615)) (node (lf 55528357437477) (lf 12027664488512300269574) (lf 974965) (lf 9664364560))) (node (node (node (lf 13221601413) (lf 123156577386536) (lf 13221601413) (lf 13221601413)) (lf 3154436111) (lf 981902380672499858) (lf 14093884494345342271550)) (node (node (lf 10403111059) (lf 17046683732) (lf 10403111059) (lf 10403111059)) (lf 11437260579116744491030) (lf 69825364353055) (lf 3522861)) (node (lf 121506572181645) (lf 8523341879) (lf 68727060930637) (lf 3506535)) (node (lf 8412490009117514285188) (lf 1695949) (lf 2056419) (lf 10469670940))) (node (node (node (lf 13355901063) (lf 12080472116) (lf 13355901063) (lf 13355901063)) (lf 3288719401) (lf 794711) (lf 141304224686305)) (node (node (lf 1237015) (lf 138553498501216) (lf 1237015) (lf 1237015)) (lf 136901614280873) (lf 59930162274341) (lf 3391803)) (node (lf 855771900802187406) (lf 1144019321196298414) (lf 1957999) (lf 3539315)) (node (lf 127005875364007) (lf 6241755149) (lf 8523817079) (lf 13087522846))) (node (node (node (lf 9887797121270329483268) (lf 136351656640566) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1080961229026295952) (lf 51133398294557) (lf 3383707)) (node (node (lf 819742003734659206) (lf 16108052592) (lf 819742003734659206) (lf 819742003734659206)) (lf 8389107771) (lf 1071983720075411622) (lf 3293511)) (node (lf 88521357631633) (lf 1614019) (lf 131407143362735) (lf 3539325)) (node (lf 1417379) (lf 14027448519) (lf 8389615675) (lf 12214255651))))) (node (node (node (node (node (lf 548883) (lf 688163) (lf 548883) (lf 548883)) (lf 1925295) (lf 1071971074416623758) (lf 16980599003)) (node (node (lf 112710479126669) (lf 14362001475) (lf 112710479126669) (lf 112710479126669)) (lf 3557187603) (lf 53332555702301) (lf 3293463)) (node (node (lf 188425) (lf 17046683755) (lf 188425) (lf 188425)) (lf 4094074909) (lf 16712081639) (lf 3293515)) (node (lf 1335331) (lf 55531042086981) (lf 1974385) (lf 3473791))) (node (node (node (lf 2483134469) (lf 16644333688) (lf 2483134469) (lf 2483134469)) (lf 11879686285) (lf 132506252353741) (lf 1153060609606910140)) (node (node (lf 6493974569610265067656) (lf 17046683715) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11363716799950764670996) (lf 139103053652125) (lf 3408169)) (node (lf 51131384569883) (lf 139100905906333) (lf 909419) (lf 3514795)) (node (lf 55528894275589) (lf 127008023109831) (lf 1007735) (lf 131951059927056))) (node (node (node (lf 1105927) (lf 131952670539816) (lf 1105927) (lf 1105927)) (lf 11879702695) (lf 51132995510293) (lf 140754603163838)) (node (node (lf 3557007381) (lf 15772336214) (lf 3557007381) (lf 3557007381)) (lf 105015777091735) (lf 141302345474257) (lf 3391797)) (node (lf 8117414155484147122316) (lf 69823216672815) (lf 110016824881924623630434348) (lf 3211631)) (node (lf 56628540153895) (lf 1794243) (lf 137454121795762) (lf 10469859356))) (node (node (node (lf 2751537159) (lf 139650057355316) (lf 2751537159) (lf 2751537159)) (lf 7583703085) (lf 1549304248956272724) (lf 3187075)) (node (node (lf 5838725143) (lf 131956697071716) (lf 5838725143) (lf 5838725143)) (lf 4228358203) (lf 15906676933) (lf 3408193)) (node (lf 2214846493) (lf 1441185969645944864) (lf 69826572574767) (lf 3449251)) (node (lf 26940786663461) (lf 15906611405) (lf 8523800663) (lf 126454441230366)))) (node (node (node (node (lf 1335429) (lf 15033172003) (lf 1335429) (lf 1335429)) (lf 1417261) (lf 62128917192781) (lf 2072701)) (node (node (lf 87420906365063) (lf 15301640259) (lf 87420906365063) (lf 87420906365063)) (lf 12282405043) (lf 68725718556701) (lf 3490073)) (node (node (lf 1261025489326342152) (lf 139654083887216) (lf 1261025489326342152) (lf 1261025489326342152)) (lf 8389107741) (lf 1892521) (lf 3424597)) (node (lf 811043) (lf 15369609413) (lf 13577312605488510795824) (lf 9663963152))) (node (node (node (lf 4630814725) (lf 17046986878) (lf 4630814725) (lf 4630814725)) (lf 15906349229) (lf 132506252353681) (lf 2089087)) (node (node (lf 7674638256168252850312) (lf 15301640276) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 846777897163571364) (lf 69825498701903) (lf 3522857)) (node (lf 88521223397525) (lf 1135011022027194524) (lf 1958123) (lf 3457381)) (node (lf 99517413531813) (lf 1630405) (lf 1007715) (lf 86871887822876))) (node (node (node (lf 4764917767) (lf 12080144436) (lf 4764917767) (lf 4764917767)) (lf 12819226791) (lf 14430126278) (lf 141304359002353)) (node (node (lf 5704687637) (lf 139652339056726) (lf 5704687637) (lf 5704687637)) (lf 855785096552530070) (lf 140752589652128) (lf 3522869)) (node (lf 88521357615255) (lf 140200551866551) (lf 139104396091565) (lf 3408241)) (node (lf 88858040197222780681601030) (lf 6241787981) (lf 8121131061) (lf 139648446742556))) (node (node (node (lf 92918464454791) (lf 117659958689846) (lf 92918464454791) (lf 92918464454791)) (lf 7583703057) (lf 14832853147) (lf 3293443)) (node (node (lf 100615985488019) (lf 15435915366) (lf 100615985488019) (lf 100615985488019)) (lf 12819341499) (lf 13208400242012121219110) (lf 3547567)) (node (lf 6509830175) (lf 175926021586976) (lf 110621361574202983892762670) (lf 3219847)) (node (lf 1333091880732508168) (lf 1695823) (lf 2039929) (lf 136350046027806)))) (node (node (node (node (lf 1597575) (lf 15435874339) (lf 1597575) (lf 1597575)) (lf 4094009381) (lf 16174948559) (lf 14020088513050138345532)) (node (node (lf 113811198713999) (lf 1925187) (lf 113811198713999) (lf 113811198713999)) (lf 12282388627) (lf 105181121531399715726917660) (lf 3522845)) (node (lf 87421711769747) (lf 68723570745373) (lf 16711983273) (lf 3178845)) (node (lf 1859747) (lf 1026932878448541828) (lf 16175177937) (lf 100065222246416))) (node (node (node (lf 13221568645) (lf 13087604776) (lf 13221568645) (lf 13221568645)) (lf 4228259887) (lf 6107586579) (lf 14093884496544902529086)) (node (node (lf 82814444134824463330082835) (lf 16107044948) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 846777897163456660) (lf 69825364451359) (lf 3260715)) (node (lf 121508719730843) (lf 8523341883) (lf 68727060930661) (lf 3408231)) (node (lf 125906229502117) (lf 647245) (lf 811059) (lf 98966515908636))) (node (node (node (lf 13355786375) (lf 123157382692916) (lf 13355786375) (lf 13355786375)) (lf 16040452239) (lf 118211594469526) (lf 141304358904033)) (node (node (lf 85771907383428) (lf 15772418144) (lf 85771907383428) (lf 85771907383428)) (lf 101717107974313) (lf 6913040483) (lf 3473719)) (node (lf 105014032031887) (lf 140200551833759) (lf 139104127393965) (lf 3539313)) (node (lf 127005875314855) (lf 7315497029) (lf 7852564565) (lf 98966650126366))) (node (node (node (lf 11342520453) (lf 12214689846) (lf 11342520453) (lf 11342520453)) (lf 97318390276241) (lf 68725987057755) (lf 3416479)) (node (node (lf 118208171532423) (lf 138553901154406) (lf 118208171532423) (lf 118208171532423)) (lf 1548349) (lf 16040911047) (lf 3342661)) (node (lf 6509830173) (lf 581699) (lf 132507191861423) (lf 3441021)) (node (lf 385069) (lf 6375989319) (lf 2056315) (lf 11275624488)))) (node (node (node (node (lf 1089541) (lf 1925283) (lf 1089541) (lf 1089541)) (lf 7315234829) (lf 132505178595473) (lf 141304224768221)) (node (node (lf 927837191354310790) (lf 16643981379) (lf 927837191354310790) (lf 927837191354310790)) (lf 11363464594523139899412) (lf 139103053766813) (lf 3309861)) (node (lf 837756402579759250) (lf 139100906021021) (lf 1974441) (lf 3244383)) (node (lf 29139809902597) (lf 14430101703) (lf 1007733) (lf 117657408552976))) (node (node (node (lf 11074183301) (lf 125355600674856) (lf 11074183301) (lf 11074183301)) (lf 7449468967) (lf 5704933445) (lf 141304358985967)) (node (node (lf 7748434236364146507923) (lf 123159664394326) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11437512784544503578662) (lf 105784551419033653416149022) (lf 3457327)) (node (lf 6936696433977169445004) (lf 4228243487) (lf 68727060930605) (lf 3539303)) (node (lf 1368103) (lf 1679555) (lf 2056403) (lf 117658213859356))) (node (node (node (lf 13356032135) (lf 15772057652) (lf 13356032135) (lf 13356032135)) (lf 3288719377) (lf 991319) (lf 141303956250849)) (node (node (lf 2080563219) (lf 139653010145376) (lf 2080563219) (lf 2080563219)) (lf 101717040857256) (lf 13134604257418382426180) (lf 3277117)) (node (lf 855771900802154638) (lf 1144019321196232862) (lf 69826572574823) (lf 3252619)) (node (lf 127005875298439) (lf 14832771277) (lf 8121147495) (lf 10603888670))) (node (node (node (lf 9887797121271134789636) (lf 138550679928886) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1080961228892078224) (lf 68725718605853) (lf 3293453)) (node (node (lf 963857191810515078) (lf 16643981419) (lf 963857191810515078) (lf 963857191810515078)) (lf 33539064504349) (lf 16175128805) (lf 3162443)) (node (lf 123705863954589) (lf 1630403) (lf 140203773255855) (lf 3359103)) (node (lf 1532077) (lf 16040730831) (lf 8523833435) (lf 12215148598))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1335380) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1532067) (lf 1712209) (lf 16980598971)) (node (node (lf 112710479093893) (lf 14362894422) (lf 112710479093893) (lf 112710479093893)) (lf 3959873587) (lf 68725987057693) (lf 3408153)) (node (node (lf 270357) (lf 17047576702) (lf 270357) (lf 270357)) (lf 8389107765) (lf 1974503) (lf 3342667)) (node (lf 303139) (lf 55531042021381) (lf 62129856946225) (lf 3539327))) (node (node (node (lf 4630618117) (lf 16912449571) (lf 4630618117) (lf 4630618117)) (lf 12684992677) (lf 123709085556881) (lf 1153060609606779068)) (node (node (lf 7674566190327676371080) (lf 17047249022) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 101716973740181) (lf 1008927827197264028) (lf 3424553)) (node (lf 51131384602653) (lf 851282596235411612) (lf 876643) (lf 3375461)) (node (lf 88253503491431971867082756) (lf 118211393151111) (lf 974947) (lf 136349106503696))) (node (node (node (lf 2617319431) (lf 136350717116456) (lf 2617319431) (lf 2617319431)) (lf 12819243183) (lf 102762974726246480931749908) (lf 140754603065534)) (node (node (lf 5704491029) (lf 131955757547606) (lf 5704491029) (lf 5704491029)) (lf 101717107859607) (lf 123709890896033) (lf 3424565)) (node (lf 8117414157133615890572) (lf 69823216672799) (lf 110016824868412175078228012) (lf 3285391)) (node (lf 56627600613383) (lf 1053962173398220994) (lf 8389599349) (lf 15771861020))) (node (node (node (lf 1140924421) (lf 12214362166) (lf 1140924421) (lf 1140924421)) (lf 3288670225) (lf 1794139) (lf 3195139)) (node (node (lf 3691175943) (lf 136354743648356) (lf 3691175943) (lf 3691175943)) (lf 4094124083) (lf 1062975421309026468) (lf 3440961)) (node (lf 2214846481) (lf 175926021685296) (lf 69826438291535) (lf 3473785)) (node (lf 22542605918217) (lf 14832738445) (lf 8523800631) (lf 10604077086)))) (node (node (node (node (lf 1597573) (lf 15033720928) (lf 1597573) (lf 1597573)) (lf 3288703013) (lf 62128917192721) (lf 14020088513050675347548)) (node (node (lf 113809185431687) (lf 15302418532) (lf 113809185431687) (lf 113809185431687)) (lf 12550840499) (lf 68725718491165) (lf 3522841)) (node (node (lf 17044376608787) (lf 138555109113976) (lf 17044376608787) (lf 17044376608787)) (lf 33538661785629) (lf 16712081637) (lf 3490133)) (node (lf 1351843) (lf 13758931077) (lf 1657386792661942320) (lf 10939924496))) (node (node (node (lf 9463472261) (lf 98967321215016) (lf 9463472261) (lf 9463472261)) (lf 15906218125) (lf 1728595) (lf 69827243532351)) (node (node (lf 7674638256168252833928) (lf 15435874388) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 846777897163571348) (lf 53332689936415) (lf 3162411)) (node (lf 103914654638235) (lf 1564735) (lf 1925347) (lf 3506533)) (node (lf 95119098552453) (lf 1712327) (lf 1007699) (lf 10469269532))) (node (node (node (lf 4765048839) (lf 13087703092) (lf 4765048839) (lf 4765048839)) (lf 11745419407) (lf 14430126230) (lf 141304359002337)) (node (node (lf 46732801187861) (lf 125359358771296) (lf 46732801187861) (lf 46732801187861)) (lf 828762948696850582) (lf 1153045214430625952) (lf 3359031)) (node (lf 88521357582479) (lf 140200551866527) (lf 132507057627309) (lf 3441009)) (node (lf 88859811120685952352403462) (lf 7315529805) (lf 8389566565) (lf 10603487262))) (node (node (node (lf 9731907719) (lf 123157516910646) (lf 9731907719) (lf 9731907719)) (lf 91882494582086001678942224) (lf 14698569883) (lf 3318163)) (node (node (lf 118208171532435) (lf 15772467302) (lf 118208171532435) (lf 118208171532435)) (lf 12685107355) (lf 13208400238163494748198) (lf 3178821)) (node (lf 270365) (lf 175925887369248) (lf 140203907735783) (lf 3375485)) (node (lf 1333091880732491784) (lf 5436465223) (lf 206716307161204) (lf 138549069316126)))) (node (node (node (node (lf 1335443) (lf 15436374118) (lf 1335443) (lf 1335443)) (lf 3020201997) (lf 14027448465) (lf 114852565098911132447113276)) (node (node (lf 113810124955783) (lf 1597547) (lf 113810124955783) (lf 113810124955783)) (lf 12550824083) (lf 105181121531399715324264476) (lf 3522847)) (node (lf 102815008792731) (lf 95509714816837451367415836) (lf 1876137) (lf 3277149)) (node (lf 1351717) (lf 1630279) (lf 17248952497) (lf 9664225296))) (node (node (node (lf 10000375941) (lf 11274977320) (lf 10000375941) (lf 10000375941)) (lf 7449485359) (lf 14698602707) (lf 14093884496544902398014)) (node (node (lf 10134659219) (lf 16643981396) (lf 10134659219) (lf 10134659219)) (lf 1499191) (lf 69825364418639) (lf 3309867)) (node (lf 121506840682645) (lf 4228309039) (lf 62129722662989) (lf 3424615)) (node (lf 125906229436549) (lf 745549) (lf 679987) (lf 100066027552796))) (node (node (node (lf 11208351879) (lf 125356405981236) (lf 11208351879) (lf 11208351879)) (lf 8781505959783715618958) (lf 8120885333) (lf 141304224751857)) (node (node (lf 98966516703378) (lf 131956428636256) (lf 98966516703378) (lf 98966516703378)) (lf 136901614297269) (lf 8634112179769926238370) (lf 3506487)) (node (lf 720663361889681550) (lf 140200551768223) (lf 9298240007368016167084) (lf 3359091)) (node (lf 127004935774343) (lf 5167947789) (lf 7852564533) (lf 100066161770526))) (node (node (node (lf 11342585993) (lf 15772074038) (lf 11342585993) (lf 11342585993)) (lf 132503030833297) (lf 53332555816989) (lf 3514795)) (node (node (lf 118209782210711) (lf 139653412798566) (lf 118209782210711) (lf 118209782210711)) (lf 4094124085) (lf 16040911015) (lf 3211591)) (node (lf 270353) (lf 680003) (lf 140203773452495) (lf 3473789)) (node (lf 10994736881380318609442) (lf 7449731143) (lf 8523849851) (lf 12080021539)))) (node (node (node (node (lf 1409359877) (lf 16107044899) (lf 1409359877) (lf 1409359877)) (lf 90673421238059478307602444) (lf 15101206733) (lf 141304224768189)) (node (node (lf 82208726765350394861289480) (lf 16644595832) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 11363716799950764785700) (lf 139103322218701) (lf 3211559)) (node (lf 981886983818403986) (lf 103915996946589) (lf 2039977) (lf 3318163)) (node (lf 55528894308389) (lf 13893165191) (lf 958563) (lf 123154966773776))) (node (node (node (lf 13221666949) (lf 126455112319016) (lf 13221666949) (lf 13221666949)) (lf 4228243471) (lf 6241820741) (lf 141304358985919)) (node (node (lf 1220629) (lf 125358687682646) (lf 1220629) (lf 1220629)) (lf 11437512784544503578646) (lf 1843297) (lf 3178801)) (node (lf 8117288054694580748428) (lf 8523341871) (lf 68726792429645) (lf 3178861)) (node (lf 30239724216359) (lf 1794253) (lf 2056371) (lf 123155772080156))) (node (node (node (lf 7305658333200028598407) (lf 131953475846196) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7583703087) (lf 794709) (lf 1157564759124410608)) (node (node (lf 3691175955) (lf 126459138850916) (lf 3691175955) (lf 3691175955)) (lf 136351858475188) (lf 13134604257418382426148) (lf 3277119)) (node (lf 855771350710796430) (lf 4228358193) (lf 62129856897103) (lf 3375481)) (node (lf 6715398561535624495238) (lf 15906513101) (lf 8121147479) (lf 117658348077086))) (node (node (node (lf 86321394720901) (lf 139650191573046) (lf 86321394720901) (lf 86321394720901)) (lf 1466419) (lf 68725987057749) (lf 3326221)) (node (node (lf 2214780949) (lf 16644923512) (lf 2214780949) (lf 2214780949)) (lf 68723570860085) (lf 16711999717) (lf 3195211)) (node (lf 123705863954577) (lf 1728707) (lf 9372026984762366017710) (lf 3383707)) (node (lf 1925293) (lf 16040714439) (lf 8523833403) (lf 1597475))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24560b2833906d1 0x34c0d9831f0569 0x246614682cc922f 0x246e06981b10569) (w 0x1ca248ec5f70c6d 0x247e3a687298ee6 0x1764490c0cd0541 0x1dfc36749238502)) (q (w 0x249e3b98770924b 0x1902494c55d0c69 0xbbc090492b8b7a 0xafa09fc13f028e) (w 0xafa496c6370b62 0x180c311492f8502 0x24ce3bf877c9263 0x34409e49358ede))) (q (q (w 0xe742294937822a 0x5bc063810c9273 0x24f6493874c9277 0xa8249fc5890c1e) (w 0x16841828941818a 0x192c49845a18b6e 0x22e42a488ac9263 0x13542754943916a)) (q (w 0x1a463b98690928b 0x251e3be877f0ebd 0x1bfa4a4c7730dc9 0x180c313494b8eda) (w 0x19ec3ab85b8929b 0x1b1e3b286c68eaf 0xb424a7c9250d85 0xd54166495186aa)))) (q (q (q (w 0x1c2e3b9870a92a7 0x1b12391c7250e45 0xa741b289559292 0x1c363b2870c92af) (w 0x114a4acc6030c49 0xcec31b495b8746 0x17e0eb805e92bb 0x25320ebc77f0dc5)) (q (w 0x1dfc3b7495f8c9e 0x258e49286e292c3 0xa924b2c36d057a 0xd942d186e70d8e) (w 0x8ec15e495792ae 0x1b3c15e423b847e 0x259e14082a2847f 0xa7615285a30539))) (q (q (w 0x18aa152c77f0e95 0x19bc34245498a92 0x19de33b86928cdf 0xee435b871f0e09) (w 0xa44157468583ee 0x25a61d1801a8d27 0x1ae24b5c1ad0569 0x1d8235cc1f70ce6)) (q (w 0x13824b6c6c50ee6 0xc8c313496f8b6a 0x25ce110820a92e3 0x6a4bac7730d89) (w 0x18aa44fc825113e 0x25e625289778a96 0xaba4bdc3a308a1 0xd34105497d8646))))) (q (q (q (q (w 0x75e0eb877c92ff 0x25541b7498186da 0x1c3e392870e9307 0x11424b4c37d12d1) (w 0x14cc31549858b86 0x26263b28762930f 0x26362f7898b8dce 0x1dfc399498f86da)) (q (w 0x18da4c9c7271323 0x170c16749958bfa 0x26663028470932f 0x7da4cdc49f0991) (w 0xa943be46b78d6e 0x25c23bec635054b 0x75c494499d8946 0x1f6c00d499f8bc6))) (q (q (w 0xb3c3fe47db8fa2 0x25f24d0c1910326 0x258c1b4497d851a 0x269636387749347) (w 0x184a4d3c7650ee9 0x26ae14e89a9934a 0x67c13489830539 0x26b619d82bc9307)) (q (w 0x179c19d89a30579 0x25264a487709347 0x1dcc35249af86d2 0xa7c0f489b18d8a) (w 0x1b9a4d9c19f04d2 0xb724dac6a70eca 0x252c3a249b783c6 0x26e62b587458772)))) (q (q (q (w 0xdb24ddc19703d1 0x180c32049bd8682 0x1e0c3b286d2937f 0x27063ae86688da7) (w 0x82a4e1c0070d66 0x1d9435349c58642 0xc6e18d89c48d4f 0xee400389c10e01)) (q (w 0x2716140829e9383 0xac24e3c5ad09bd 0x19ec11f49c9851a 0x179c19d8964847f) (w 0x46424e84708cf7 0x26b62f389ac92cb 0xaf24e5c33b06d9 0xa0415e49cd8b6a))) (q (q (w 0x82a4e8c5e7139f 0x138218ec31d064a 0xbc41ad49d3833e 0x19c21adc15d02ae) (w 0x89c10546718ce6 0x246415882af0696 0x3443494673851a 0x27560cf81e88d27)) (q (w 0x183a4bec0d312f9 0xcec4e849d78bee 0x276630285c493a3 0x21e24edc3071245) (w 0x184a4eec8710a6a 0x25541b449df935e 0x182c10549e18542 0x27964a4861093c7)))))) (q (q (q (q (q (w 0x279e18385d306de 0x18424f4c26903d9 0x161c30849eb8a7a 0x1a3e33c868e93db) (w 0x27be134853513cd 0x1a386c70d0ee9 0x562334c66b0cd2 0x1ae43a4466b822e)) (q (w 0x183a4f8c30b05f6 0xa3415649f387aa 0x1ab633c86ac93eb 0x1b3236cc6790db1) (w 0x270c0fb46798cf2 0x270e0da89f48d9b 0x7da4e4c2d71391 0x16b426e46b38d66))) (q (q (w 0x1c0638083b893ef 0x27e618f83190415 0x1d424fdc9490c31 0x1c8639087518ea6) (w 0x27524fec5bf0565 0x1ca435249ff84d2 0x280e01e82ae9403 0xa8a502c227055d)) (q (w 0x1712503c5d9019a 0x27d2504c2ad0c3e 0xb5c48c4a0b85ae 0x283e2d88636941b) (w 0x198e3328663000d 0x278a332c7530d51 0x62c50346a98a62 0x182432449e3830e)))) (q (q (q (w 0x1a263b286889423 0xaea509c6030c85 0x1f5a15dc2c30b56 0xa0416040e581ca) (w 0xcec2d189de8587 0x18424efc5f71346 0x2aa50ac5d3060e 0x16c43094a178106)) (q (w 0x1b143b88a198542 0x9dc05546758cea 0x1dc61a786488d8b 0x174c3bc86cb1431) (w 0x1dfe3bf86a28ef3 0xd0431b46cf8d9e 0x287629a860e9437 0x1c6e1dc894b0e35))) (q (q (w 0x26a3b8c60b0ee1 0x99c1b7409b849e 0x89e113832a9297 0xca619481fd0659) (w 0x18cc196c2a50b15 0x214422c8852943f 0xdb44b182ba90a7 0x232c22c88b89443)) (q (w 0x22f422c88aa9447 0x289e22c88cc944b 0x7a2514c5330b15 0x5bc1b74a2b8d5a) (w 0x5841b44a2d861a 0x12e625c8a1a945f 0xa8c50dc5b509bd 0x1df63be858a9463))))) (q (q (q (q (w 0x352519c0c70f6d 0x2640ad4a35816e 0x28e62ae8632946f 0xd7251dc7650f05) (w 0x51a51ec1f903fa 0x15e41054a3f8106 0x290e4d3872a9483 0x280e1468a031415)) (q (w 0x1142522c4370899 0x227a523c0f10872 0x25843994a4981e2 0x135429a84ed0c22) (w 0x17416749618b9e 0x12a42644a4b80b6 0x159c2b48684949b 0x162c3b2874e949f))) (q (q (w 0x9340f04a518e6e 0x294e2e18997059a 0x2582528ca5109d9 0x29424b0c5f70aba) (w 0x295626a855d0a6a 0x13aa48fc91f0b15 0x107c2694a578b5a 0x1c3430b4a59893e)) (q (w 0x1d94395470d888e 0x185c52184de8e57 0x296e2e785410336 0x4a252ec51911f5) (w 0x14cc3124a5f8226 0x28ee51d873694c3 0x1ce2155c2ab09cd 0xc5452d47398ea6)))) (q (q (q (w 0x298e20c84d094b7 0x1332532c4a109a5 0x1dfc3994a678936 0x1dfe28c88b48e67) (w 0x1902534c5350c21 0x1d4c3964a6b8ab6 0xabc17682268e5b 0x76c16542278562)) (q (w 0x1d8e4d3876294db 0xad2179c11705e5 0x22e24d3c0310066 0x77a537c5c70b96) (w 0x77e12682c900b2 0x29c645a855d115d 0x16424b9c24712e5 0x1a539c60f127a))) (q (q (w 0x10ac05646718ce2 0x29de048815c94eb 0xd7253cc08d0159 0xd4c4bf4a7b85da) (w 0x29f6101832a92ff 0x134253fc1b70561 0x9441654a81880e 0x246412682ce9507)) (q (w 0x75c31d424d851a 0x82a1b5c55d06d6 0x13b2542c607049a 0x93453d4a8789aa) (w 0x28141584a7b9232 0xdae134836a940b 0x1922544c55d0b15 0x99c3d24a8b8ab6))))))) (q (q (q (q (q (q (w 0x14d44f24a8d84d2 0x1bb43754a8f8b9e 0x2a4619782ca8dd7 0x51a549c97f1231) (w 0x88413c4a958072 0x9343398a7a952f 0x184a54cc28d055e 0x24c2024a9b8bee)) (q (w 0x14c02b80a4953b 0x4400480d4953f 0x2a8e02c82ca9543 0x1a5a39bc7650e6d) (w 0x17dc31a46978dda 0x12e62fb84b88ecb 0x1eda552c98b06d9 0x1aa2553c87d061a))) (q (q (w 0x2aa632386450ae6 0x2aae47a830d0f85 0x12e625c83411301 0x1912556c5bb09cd) (w 0x2abe354820b069e 0x2ac601c82290375 0x77a04dc0570135 0x63c55841df8322)) (q (w 0xeae1be83aa9563 0x15fa2c0c52d0b01 0xe0426b457f8a5a 0x10ee1bf843a8703) (w 0x7821cac37b0729 0x14b42c141e18322 0x1566295855889af 0x6ea2abc52b0aad)))) (q (q (q (w 0x63c0dc41bb831e 0x160e0c789728373 0x15122a3c5230a8d 0x148c2a145458a46) (w 0x7360c481cc8a87 0xa2a0e7c189039d 0xdcc1c5428b8316 0xe6e1ba839a8717)) (q (w 0xe220d3c187034d 0x14942b6438986e6 0x15ae292856a8adb 0x6aa0d4c1870351) (w 0x17344b341ab830e 0x25ce07a895a92cf 0x24a2501c2d71405 0x176c31b4ab38bc6))) (q (q (w 0x25762f3895c956b 0x12e21b5c5e306d5 0x149452744b98bca 0x19ce1268672949f) (w 0x1a336c66d000d 0x1a0c05a40078cce 0x199e35781f6816b 0x7da341c6b103ed)) (q (w 0x1aec10f41f78d6a 0x90e35e8242843f 0xbaa145c6c10515 0x1bf41dc42eb8db6) (w 0x1ac637f83b88d5f 0xee235ac7030771 0x1c1c1dc46bb8e0a 0x11ae389846a8773))))) (q (q (q (q (w 0x16e235ec7590b71 0x1dcc05a45b98eb6 0xbae3b982ea816b 0x1af2235c77308d5) (w 0x1d4c12146bd8ee6 0x1a36392868c8487 0x1a0234ac6ed0d29 0x1bb410f46818dda)) (q (w 0x199e3b58666843f 0x1a357c76b0d5d 0x1db434140078eda 0x1ac63b686b08d07) (w 0x1a8234dc75d0d35 0x1d7437846a18eba 0x1b6e3ae86f88d83 0x7da145c75d0515))) (q (q (w 0x1d1c35a41f78e8e 0x19f638f867c8d6b 0x1bea376c71f0de5 0x1c7c38c46f18e3e) (w 0x19b638f866c8de7 0x19fa35dc71f0d75 0xf0400d467f8dc2 0xdfe1bf801a8783)) (q (w 0x6a1bdc37b0035 0x225c00d46e18ffe 0xdc61b8801a8df3 0x6a1bec37d0035) (w 0xf1400d43bd877a 0x1bee41a801a878b 0x6a37ec88f0035 0x228c00d46ff9106)))) (q (q (q (w 0x1c16453801a8e07 0x6a383c89b0035 0x21a400d4713910e 0x1c7e449801a8e33) (w 0x6a392c88b0035 0x1e6400d4747909e 0x6e3dc801a8ea7 0xf1a00cc019078d)) (q (w 0x3c1e347599006 0x5600a83c6801f 0xe021e3c81d0eb1 0x6143704195832a) (w 0x1b8640d86f88703 0x1bea1b8c80106e1 0x204c37e46f98fea 0x1bf640386fe8df7))) (q (q (w 0x1c1237fc8290e05 0x20843834703905a 0x1c1e40587128e0b 0x1c7a389c7fd0e31) (w 0x203c3924719902e 0x1c963fc87468e3f 0x6a3a3c78f0ea5 0x178c52a401b8f62)) (q (w 0x1d662f189608ea7 0x28c23adc5d71365 0x26341b7475d833e 0x67c4b7829e8ed7) (w 0x1dce1a0898e8edb 0x1e3e14282830d99 0x1e6614e82a1033a 0xac450280330375)))))) (q (q (q (q (q (w 0x25d4394876c8f73 0x6444f476d8bae 0x1ff647f800f002a 0x1b943ffc72909bd) (w 0x14d44f7836f0b5a 0x1b92400c5d7033e 0xc14246836f0cea 0xa7a401c0cf0bb2)) (q (w 0x1dd433c872b1436 0x67c29a86110ef6 0x173c53448178ba6 0x156411686269037) (w 0x17bc4b682a0903b 0x25fc16648358502 0x21a64c58368909f 0x17ba441c3050ed5))) (q (q (w 0x221e1a0886990d2 0x222e2e585c91159 0x148c10983d50d09 0xd62447c4df09c2) (w 0x180c4df864504a6 0x217c2ae88589127 0x226e136898e912f 0x1ed2451c98d1229)) (q (w 0x188a3dac307061a 0x1724474481d903a 0x106426448a78b8e 0x1b2439684de92c3) (w 0x175c40b829f0b5a 0x189a4b6c535033e 0xc1c400496f8b7e 0x262e0bc880184d2)))) (q (q (q (w 0x205e40b85b112d9 0x11324b6c5ff12b9 0xab24c7c4fb0b82 0x1bbc1c4403d807a) (w 0x137435781a11367 0x11fc241840909be 0x18642c885ad0bf2 0x1ca449387511036)) (q (w 0x173c1b786e50dd2 0x51a4f7c2690a6a 0x183a518c2b51562 0x1ca449384df0b5a) (w 0x10c44e04a558b9e 0x71c36649c18866 0x180c3224a698382 0x2ae60de81e8956f))) (q (q (w 0x13b255dc0df0cd1 0x2af626a855d038a 0xee24cac4ab1329 0x1bf255fc409081a) (w 0x16f42284ac181a2 0x2b160e28a869587 0x24b2179c28f05e5 0xdba563c34701c6)) (q (w 0x118c45b4ac984d2 0x148c292858a9597 0x6240c381e8959b 0x181421b8964959f) (w 0x10e407780bc92cb 0x2b4606881150522 0x2b4e35d87410a8d 0x2b5606f8289057d))))) (q (q (q (q (w 0x229426e853312b1 0x2b5e1b98379111a 0x1b7256cc3e50ab1 0x2b2a18bc31703ee) (w 0x8840dd46dd88be 0x2b2e0e284ee8443 0x179c55e4adb89aa 0xf961f28626957b)) (q (w 0x26f256ec39d0899 0xe8422649bd8dd6 0x15742f184ea95bf 0xe844798ae189aa) (w 0x16c415e4ae3872e 0x3c00a870295cb 0x1cc0574ae7920e 0x1bc53c4ae980fe))) (q (q (w 0x2bae2ae84ea94f3 0x20c0524aed89aa 0x137c4084aef811a 0x2aea0c3c187031a) (w 0xe843e140e781ce 0x2bc607182be9577 0x1372496c9331259 0x22344508af38a6a)) (q (w 0x240257ac37306f2 0x2bde29185290c22 0x25ea57cc5f71035 0x17ec309497b81ea) (w 0x2ba453c889e95f7 0x3bc07a889e94f3 0x292607c8a4895fb 0x2bfe11a82370c69)))) (q (q (q (w 0xad4159828d05c1 0x2c0e07b84509603 0x148c357873f0a89 0x2c1e1098544960b) (w 0xac1c486710de9 0x19344df46f586e6 0x2c2e1aa8ab69613 0x13ba586c52709bd)) (q (w 0x3c437f4b0f8b6a 0xbec57d4b1181f2 0xf2c4fb860e95f7 0x1342774b138a7e) (w 0x8dc1198a86809b 0x2c5e3968766962b 0xe22026c04b0099 0xcbc15e4b198796))) (q (q (w 0x2c7626a84dc9637 0x2c324b7c96f0565 0xcd41b44b0d8a46 0x2c864fb8610963f) (w 0xda21bdc04106f5 0x7aa591c2fb0666 0x1a40f74b258052 0x19940f64b278342)) (q (w 0xdea595c68b1653 0x3dc169437b831e 0x2cbe1cb8452965b 0x18d2598c19b062d) (w 0x15c44df4b338bfe 0xc842a68958966b 0x24c20e80aa966f 0x2ce600c837c883b)))))))) (q (q (q (q (q (q (q (w 0x2cee35d87410a85 0x1c0259ec7490ad5 0xbec58f4b3f8db6 0x96c13086b6963f) (w 0x3c00a87069683 0x29e25a1c8c50032 0x1b7c1a44a7982f6 0x1b7e4da81ec8693)) (q (w 0xe8c2264b4586da 0xe8c07c8450968f 0x2d2e22f88b69693 0x2ada5a6c6eb06d1) (w 0x20943268b3712fe 0x169431c4b4f91fe 0xdb40eb86398c76 0x2d4607b87ec8c77))) (q (q (w 0x24b257ecafd08a5 0xdb4371892d924a 0x2d562f48ac496a7 0x18da5abc73303d9) (w 0x290c26e46379266 0x2b141fb84ee96b3 0x2d6e0e285e909aa 0x2a6a5aec0db165d)) (q (w 0x2d7e19d89af935e 0x2adc4df8253155d 0xd741654b37966e 0x2d860c88201040e) (w 0xb5c4fa8a030375 0x113402d80fa96c7 0x19442f94b65889e 0x29ec51e8b6296cf)))) (q (q (q (w 0x1b6439e4a7b941a 0xda25b4c2bd16c7 0x12ac35d49e593ca 0x8fc3514b6b895a) (w 0x241c00c8ae6847f 0x2db62f3863495cf 0x17a40e28b5709dd 0x1a340864b5789aa)) (q (w 0x2dc607b895296df 0x2ada5b9c64b12b1 0x19044834b758c96 0x63c1564b778a62) (w 0x14b45bb4b798326 0x2dee2df82b096ef 0x2ce25bec13701a9 0x1f7259cc39d0746))) (q (q (w 0x17a45654b7f88be 0x4f25c1c4d51703 0x22ea5c2c2b31562 0x117c4354b8788be) (w 0x2e2e22f88b89713 0x1c125c6c45f1159 0x2e3e47d8019002a 0x27bc20489f10ad9)) (q (w 0x16442c581c5037e 0xaec57a8187159a 0x1ba449287290ea2 0x14d41b686e30dca) (w 0x22d24f8c5cf04d2 0xce44f88b9188be 0x2e245c68b8b01c6 0x2d4a5c9c62d0c96))))) (q (q (q (q (w 0x38c2588b9104d2 0x2e1c5c485e7068e 0x1b8c49282be96a7 0x24b62f3892c972b) (w 0x1c862c887210985 0x17a40e2855f14a1 0x11d445783b909aa 0x120e29a847f0906)) (q (w 0x249c32485f50c1d 0x13bc52887350ab6 0x173c26a85e9038a 0x117c4574b978a6a) (w 0x1ae25cdcb971733 0x2e6c23f8483100a 0x120e13489ef0616 0x2204448847f172d))) (q (q (w 0x17a40e28a50972f 0x120c292852711da 0xcbc1988337172e 0x9a4316853513e2) (w 0xcdc598448381b6 0xdb41b781e90662 0x13bc39e86eb0d5a 0x23d426a85e9038a)) (q (w 0xe842418901104e 0xa64227844d072e 0x17e4307448384d2 0x2e5e22f88b09663) (w 0x14f44fdc9fb06dd 0x25241b74b9b8616 0x121c18689fa973b 0x9a45c585cf0a6a)))) (q (q (q (w 0xe8422949fb971a 0x2e7e22f86fc9717 0x652496c33b1259 0x2e4c5bf41958a5e) (w 0x2d4e5a98b7e8a5f 0x1b725bfc6e306d9 0x7145104b938be2 0x2d125d1c3391743)) (q (w 0x9a45c84ba5838a 0x27bc17a8a02974f 0x22c444088b90dfa 0x2de417a89ee9753) (w 0xdfc37f83710dc2 0x3e422f8ba89757 0x192c28c8b91171a 0x2ea636e8453148e))) (q (q (w 0x27244ddc6a71375 0xcac1b780d30dce 0xdf40fc8a0305ea 0x3c40de819103c2) (w 0x182c31f844f0596 0x192c14681e30b8a 0x112c4d08a528c7f 0x2e9c31f49a1856e)) (q (w 0xe8c0f189a1032a 0x2e4c28485191752 0xd041b5463f8dba 0x1f7445788bb0962) (w 0x280c17a8b9108be 0x1424523844d06fe 0x3e41468b610a32 0x280a1b5c1e314f6)))))) (q (q (q (q (q (w 0x112c1be85c50c3e 0x29ec07c836b01e2 0x14240ca81e316c2 0x146425f8661051a) (w 0x187e02e845286d7 0x3dc12682cf03c2 0x78c146863f06d6 0xdae36e8b930a12)) (q (w 0x1b741b585190a5d 0x1c145d586fa8a5f 0xf601e82ae8c7f 0x268643389ef10f9) (w 0x2d8644089ef1171 0x1ba43a88acd08be 0x2e445c6826906de 0x10e431f803d05ea))) (q (q (w 0x192c28c844d0b86 0x120a5d3c6dd12e6 0x2e24325848393f6 0xdac28c8b91171a) (w 0x2e0c47a49fb8dba 0x2d842ea8af513de 0x1d445668b8d1342 0x1b9437489910e52)) (q (w 0xbd4134836f0dc6 0x10e431f803d1722 0x2e9c1cb89fb0b86 0xdac5c985090a32) (w 0x1b7429789730c96 0xbd413f803c8a5f 0x1bac36c8369135a 0x14645c8463f8676)))) (q (q (q (w 0x624fdc6dd1343 0x2ac41d683af07d6 0x14c430e86050c36 0x3bc2e28a0908a2) (w 0x2b744bd8b9f0522 0x186e25f866103c6 0x186c21c8973173d 0x18fc39e461b832a)) (q (w 0x22bc45d81c5157a 0x14245c4861b08be 0x14641b5852f16a6 0x186e4fd86dd1726) (w 0x18762d889330c69 0x7141b6867b0dc6 0x237c2f3833b0aba 0x9a430d88eb10e2))) (q (q (w 0xdac36e850913f6 0xe5c226436b8a5e 0x186e0718ba28a5f 0x26fc31fc2530b01) (w 0xf945b9497b956e 0x17cc16b8b889413 0x2e325a9c6dd06d6 0x1b7428c8b910906)) (q (w 0x36c15d448396a6 0x1cf41ce86d908a6 0x94c1978ac50b02 0x71449586450ab6) (w 0x16f447288f10bd2 0x23d44f888de958b 0x249406d82bb038a 0xdb41ce86e308a6))))) (q (q (q (q (w 0x1914129832f0b02 0x18b456282691256 0x142428c84830b7a 0x120e5a986dd06d6) (w 0x142428c8add12f5 0xe3c21183b293e3 0x38c5d04ac580e6 0x1d445148b7296c3)) (q (w 0x207425386e90646 0xcbc2ad83bb06da 0x9a455b89bf12f6 0x180c28c84bf13f6) (w 0x142424189f1086e 0xdb21b5c6dd06d6 0x2982241c5f7133e 0xdac5c3499f85ea))) (q (q (w 0x22b455e88ae86d7 0xdb4371899108be 0x27ec1b582690676 0xdae36e850916a6) (w 0x137c54381e50b15 0x3e422949f18ea2 0xdfa514c3a313f7 0xe541d94a618872)) (q (w 0x2e0e2fb863296a7 0xdaa5c9c28d16e1 0x244055436b82f2 0xd0431d4ba384e6) (w 0x1cdc37344b18962 0x2ea622f88a8974f 0x38c3ef4bab86d6 0x2ebe58a836c975b)))) (q (q (q (w 0x2ec60718339057d 0xb025d9c04f0735 0x1acc33680e70396 0xfbc2754bb58d6e) (w 0xbc0554bb787e6 0x98c1b7402f815a 0x38c19c82ba8157 0x2ed62f48bb484c7)) (q (w 0x1e025dcc41309a1 0x17dc50f4bbb8d7a 0x17ca50fc5e30aba 0x194c2f94bbd8cb2) (w 0xf9c09d8088977f 0x29c0568225006e 0x14d42fb877c806f 0x16b42d9870c8277))) (q (q (w 0x1cbc38784468e1b 0x1c3430b84dd0b5e 0x2d6430c46178b9e 0x1c362eb83070a6a) (w 0x13d61ff84f50b01 0x18e2397c3b108a1 0x28140dd477d8aba 0x9140524b598562)) (q (w 0x94c5414bc18122 0x3b407986f89507 0x2f1606886f89787 0x2a8e1468aa31419) (w 0x28e25e3c05903c1 0x173c5794a398bc6 0xeec2534af389aa 0xa961528588894f))))))) (q (q (q (q (q (q (w 0x191c3228a830d51 0x65c52a4bc992fe 0x2f36203858e9797 0x52a5e7c24503c1) (w 0x28ec31a4125824a 0x270e18f89c28297 0x27ea5e8c0d314fd 0x137a4fdc28d1496)) (q (w 0x34c5e24bd389aa 0x2f5621484d0978b 0x2f5e0c4818b0579 0x22025ecc9250ebd) (w 0xc1c40b4bdb9246 0x2f7e19c836c97bb 0x1dbc1b389ed0c69 0x1af43ab86e50f02))) (q (q (w 0xde41bb8281060e 0x13224f6c33b0bee 0x2c5c26e4be18852 0x2f8e32d8be0962f) (w 0x132a58bcb170bdd 0x2f9e0c08be58856 0x133a5f4c17f17c9 0x2fb632d8beb885a)) (q (w 0x22225f7c4611101 0x21c09f4bf188c6 0x2fce2b88646827f 0xdc600c800f06e1) (w 0xa825fac3910765 0x1d842f74bf7819e 0x2b2a35ec5f70d7a 0x2242565c37906ea)))) (q (q (q (w 0xdcc4e94bf98a12 0x28ac39849d386f2 0x180c1ab86449457 0x128c2664bfb8cb2) (w 0x5f42664bfd82fa 0x300620d84d097ff 0x2bc2601c6790e61 0x1a940f74c058502)) (q (w 0x2e565ca8368980f 0x2572604c26706d9 0x28ec2754c0b8bee 0xde41ba855d1566) (w 0x22342e78af4981b 0x2a060b08a80981f 0x58420384730995 0x1ddc1b685910c1e))) (q (q (w 0x1ca439686eb0e9a 0x173c29a8af50e62 0x3012608c8a1111a 0x264c5654c05868e) (w 0x17d45354c1395ea 0xdd44c8875709d6 0x2efa60ac37906ee 0x1c9c57a851505ba)) (q (w 0x22842e985e9182a 0x219c329884d0502 0x305e28c889895eb 0x20ca60cc17f09a1) (w 0x30544524c1b8a3e 0x307602c8450982b 0xafa4f6c5d313d9 0x191260fc2810676))))) (q (q (q (q (w 0x26b2610c6410c7e 0x16c4611c73d0db2 0xdd42ae8c0d09e6 0x13ce19d81c506f2) (w 0x226441985cf1825 0x144c28c851f111a 0x174c1504c139142 0xc141504c258502)) (q (w 0x30a62de8b46984f 0xcec559859d0bdd 0x5bc1b44c2b8bc2 0x30be14082a0985b) (w 0xda2618c41f0995 0x30d619c8c3382d2 0xdc644a801506e1 0xd9a61bc2470b31))) (q (q (w 0x25d41504c398676 0xde41bb86bc9877 0xdc6209837086ef 0x179c4f646bd8932) (w 0x3036606889893db 0x132a4f5c30b13d5 0x2b2a61ec4a102fa 0x219c5fc8c3f8bd2)) (q (w 0x31064c88bef113a 0x175c2f48aed1829 0x2134448888d0502 0x20cc16d850b0a2a) (w 0x219c1ba85f31882 0x2bb64c88bef113a 0x98c3cb8c190fb1 0x1cf40f686d900d6)))) (q (q (q (w 0x20cc0e28acb04d2 0x26dc3cbc5e905b6 0x227457686a3177e 0x2f6a4dbc86717de) (w 0x22342eb8ad705ea 0x26dc419851515ea 0x22945df8797109a 0x1c9c36186a310ce)) (q (w 0x1e5e5f7889d15da 0x1e5c60d85e909e5 0x2fe45f7889d10ce 0x227460b8bef113a) (w 0x17dc60644f397de 0x9a460847979142 0x224427f850b1066 0x179c2fb833b0f2e))) (q (q (w 0x197445288a11132 0x219c27986530cb2 0x2fe2279cbef113a 0x10dc56f47979826) (w 0x17ac4488885136f 0x227443387970bd2 0x13cc1b8860d17de 0x2b2e28985588f2f)) (q (w 0x189c311822d0b2a 0x13cc35e83710c0a 0x22743cb88a10cb2 0x303c450437197de) (w 0x13cc20f83708b2b 0x13ce2eb89d286e3 0xdc4444845b1755 0x1cd439484f3109a)))))) (q (q (q (q (q (w 0x20cc448888d187e 0x219c28f85090a26 0x1e5e134858e8d7b 0x2fc2433c64d166d) (w 0xdc635e889d06e2 0x152235ec437089d 0x192c2f945498cb6 0x2b5e0ea82ce93a7)) (q (w 0xdd61bc837515d5 0xb4a0e7c6a1039d 0xc8c159437986aa 0x3c00c86fc95d7) (w 0xbca576c8b3002a 0x1aa44fc82f3869e 0x2bd613b82730416 0x114c22783a914c1))) (q (q (w 0xea4046805e94c3 0xea601f839480bf 0x13ac277823d0399 0x2a7620b8a9c966f) (w 0x2f6e2d1859b057d 0x266624c84371331 0x5208fc2f1023d 0x18a2178c413083e)) (q (w 0xaae2e085bd0556 0x82a509c97f1425 0x189c311822d05da 0x23ec0078b8e97e3) (w 0x1e3e3c782a091f7 0x16025c7c2190c31 0xa7a5fcc2550806 0x249c4ba8311171e)))) (q (q (q (w 0x26b43678ace971f 0x303e2ad8646981b 0x2f5c543882b065e 0x1a8c4928991135a) (w 0x207c40a8269159e 0x62c0c485190a12 0x30361348c0c9823 0x2b3a609c5091029)) (q (w 0x3056134836d136a 0xdac60bc51f0fe5 0x306e5de880c86d7 0x306a61fc55d1029) (w 0x306e16b880508be 0xe0407c84591011 0x310605b80d3100a 0x207c40887591029))) (q (q (w 0x197428985091056 0x17cc621c80d0ca6 0x1ebc186880508be 0x209c16b81891882) (w 0x117c6214c419836 0x2032621c5f30312 0x310c4024c4588b6 0xa3462082af05ea)) (q (w 0x310660d882705ae 0x306c17a8c43104d 0x207a60dc80505ae 0x2a7a60ac519182a) (w 0x82c2c183810452 0x1ebc3c6834b01a2 0x5a40b781770f9e 0x61640c818502c2))))) (q (q (q (q (w 0x6140f88c150fe5 0x280c15682cf065e 0x9341468c1b055e 0x6166208a0d05ae) (w 0x61a0f8c2d70be5 0x173c29a8acf1402 0x13fc3f9881104d2 0x146440f41878a16)) (q (w 0x201423088228453 0x21a20c2c1850703 0x208a3c6c30d02ca 0x118440247af88c6) (w 0x206622e88228f9f 0x2032500c16506d1 0xcbc55b4c1588c6 0x13b42ae82289837))) (q (q (w 0xac2620c18d0312 0x30344154c438b86 0x172c4024c0d903e 0x24943af85e10bde) (w 0x20ac0c4818b135a 0x1fec32c864f1046 0x17a46084c47830a 0x142428988151022)) (q (w 0x1fec3e78823188e 0x1f3c4118c17030a 0x144c60888108f9f 0x1fec2f5851f0fe6) (w 0x9a411445eb830a 0x144c5d54229959e 0x147c3f985eb1023 0xb822f5c7cf101a)))) (q (q (q (w 0x26b44154c1183c6 0x30563e78c14988f 0x26b22f5c5eb1046 0x17a624c18b0312) (w 0x195c606405f80da 0x1ebc0c581890c96 0x1f3c40681850ff6 0x147c41145eb8bd6)) (q (w 0x17ae2f587f3182a 0x6143fd85e91825 0x14140c3881e8caf 0x14162f58827030f) (w 0x26441608b5d09dd 0x6340c58189124a 0x1ebc35182288f5f 0x6143fd8505102a))) (q (q (w 0x141616d87f30cae 0x26b419d86d30c69 0x1fec0c581890bee 0x1ebe2f58827030a) (w 0x1a8c4c884ed1825 0x143c40f8269159e 0x195c5d5818d0312 0x14541b547cf8892)) (q (w 0x19221b5c7cf0fe6 0x30361cb87cf9586 0x1924609c5bd089d 0x2f5c160832f01b6) (w 0x9a456786a3124a 0xdac2ad851f0fe6 0x6143fd818b0312 0x2d9c40f436b8cae))))))))) (q (q (q (q (q (q (q (q (w 0x2efc406850506d6 0x1464330436b8a0a 0x12fc2f585050be6 0x30fc40f466186d6) (w 0x20342f9865d030e 0xdac41587af0cc2 0x141432b85eb104e 0x6245df8c4686d7)) (q (w 0x14160c287fb0316 0x20546208bbf1055 0x141436a8739030e 0x61e32b85eb104e) (w 0x1b54114c6650451 0xb6c3f980e90582 0x1fec0c58189030e 0xdac4048657030a))) (q (q (w 0x14163ff86a4830f 0xdac40481871889 0x30321b5c819030f 0x62427684ef0ab6) (w 0x61c41185e1031a 0x20520c6c1850ff6 0xdac404818d1716 0x2f5c41580db065e)) (q (w 0x1b644c88c490582 0x62c0c487690ebe 0x1fec0c388230bc2 0x171c2f085ef030a) (w 0x61c41185eb104e 0x261a0c2c1850ff6 0x8bc2ac418785ea 0x278c3fb418987d2)))) (q (q (q (w 0x128c3134185830a 0x63633c873c8317 0x8a660b82290d91 0x61611481851009) (w 0xe02114cb2f09dd 0x28ec51c4185830a 0x6042158ae8845f 0xe061f183a886d7)) (q (w 0x17a1d4c2d71545 0x178c1ba405f81ea 0x17ae3018a0886eb 0x2b4a32bc5e11069) (w 0x5b425846618a46 0xdde2ed837682db 0x221a258c5cd1105 0x178445147af8bb6))) (q (q (w 0x1d762eb875c8fe7 0x2c823b9c5db0ee5 0x173c58947f78b9e 0x1ffe1328b9a8ff7) (w 0x9f2402c2d714f5 0x36213dc27b03f2 0x17aa06bc0d70016 0x173432b40d98c96)) (q (w 0xdde2e3837684fb 0x27ea2f5c3cd0ff5 0x1dc3d3465785ae 0x445be47fb908e) (w 0x175c27048098012 0x51a406c4d5033e 0x13436641898312 0xa7c11a82e50162))))) (q (q (q (q (w 0x273c16081e90546 0xa0436c86ad0cf2 0x1b360c281c50bd2 0x1b340f48211053d) (w 0x71414086ad0cf2 0x90411f81e88d9b 0x2d540e285e9162a 0x134058866c847f)) (q (w 0xa8c27082c10056 0x1a8c4ba8729124a 0xdc414085d70d4a 0x67c2f484d5056e) (w 0xa8a015c185038a 0xa0433c86cd003e 0x16e2366c2b706e2 0x19b41c485f90866))) (q (q (w 0x8c1ea8587160e 0x1cc427084df111e 0x7ac0f480490d9a 0x199c376873f0056) (w 0xadc1b885d70d6e 0x17a40e284ef16b6 0x67c140823f09aa 0x8e0c28b550a4a)) (q (w 0xae30084350b71 0x17ec1c489c10b71 0xf543808b050d82 0x10c44d9423f830a) (w 0x180401585b90cc6 0x161c1098023047e 0x1cc427084df07aa 0xadc1b885d70d9a)))) (q (q (q (w 0x7a45aa852516b6 0x71427781eb0092 0xae0c284d50bd2 0x7ae0e3806503d5) (w 0x2faa11fc64f137d 0x5f409044358caa 0x6ec0a281470016 0x12744b841459562)) (q (w 0x6542e245b98c0a 0xa8c60184e08c03 0xb9c15e46cd8bae 0x2734276470185ca) (w 0x206611b8235102b 0x1372023c0470399 0x271c40d44dd8a6e 0x13ec2968a40903f))) (q (q (w 0x208e32589be8a5b 0x2992413c4a30c51 0x1ca43ae482b884a 0x2ae0bb80aa906b) (w 0x187a441c357146d 0x154229461f80b2 0x251c2f7405580a2 0xf5429c8684910f)) (q (w 0x223e0c284e109be 0x228e004806f16a5 0x251e2fe84b30c65 0x1a124c3c17f02ad) (w 0x12ce0c284b3096e 0x26ce3bd86eb06cd 0x3a490c2831241 0x2c2a4e0c4270836)))))) (q (q (q (q (q (w 0x61452749c78c9e 0x1e660c28798939b 0x198a4f1c18514d1 0x6140034663830a) (w 0x19c60c28670800f 0x19b2334c1850cd1 0x61435b466d830a 0x1ae60c286b88d6f)) (q (w 0x199a359c1850d65 0x6143414667830a 0x7de0c281f68d07 0x2d02342c1850d09) (w 0x61418b49fb830a 0x1bd60c286f4862f 0x2ed2073c18501cd 0x6143c74a09830a))) (q (q (w 0x1e3e1a08c32830b 0x20da51bc1810999 0x16ac5074a3b88be 0x158c2b388f0941f) (w 0x293e33686b69483 0x1e1a534c0cd13c1 0x19b434e4a7b969a 0x1a840e6469d8352)) (q (w 0x5438f41cd8d66 0x2a8e46a8019001e 0x264416085b509d9 0x113a569c6d9159f) (w 0xa8a574c43901e2 0x14fc3424b05833e 0x176c2ee88f6960f 0x33406287ba9617)))) (q (q (q (w 0x1abc38a84909627 0xa84014869c8923 0xfc42c44029853e 0x1d7c49985630c66) (w 0xc9a34ec7670ea2 0x27d2101c1f90406 0x8dc2b546af85aa 0x12340678a188ad7)) (q (w 0x192238ac92712ea 0x258c48a4a1992fe 0x2c5619c82bf122b 0x2c862ec830517ed) (w 0x273a5a0c6cf03d9 0x38c15d4b4d838a 0x17dc4944b67838a 0x2df62ae813a9253))) (q (q (w 0x2e6e29585310c49 0x18d448e84b51399 0x2f5e59784f0976b 0x1a125f5c0650735) (w 0x7841654bf78a7a 0x30560e281ec981b 0x22ca60bc0c10de9 0x86c0114c3388c2)) (q (w 0xa045a6829f0686 0x264449289750bc6 0x1a9439484df0d46 0xb3261fc4d5033e) (w 0x137a5e3c2cb178e 0xa346064a2b9456 0x30fc0f44c0d8752 0x311603581ec9883))))) (q (q (q (q (w 0x1dca623cbab10b9 0x5a43b94c4982ca 0x31360b4836c9897 0x265c2274c4f8682) (w 0x314614682ca932f 0x314e17b83030d71 0x310262ac95506cd 0x31060e2819f0bae)) (q (w 0x315e141828513c5 0x178c0e28b0f1359 0x1d7c4c887690db2 0x31660bc836c961f) (w 0x1aca62dc5c90bdd 0x11e4307469b8d36 0xd543224c5d8bf2 0x3054085836c98bf))) (q (q (w 0x1b5449286650dc6 0x307260ac1c50576 0x1ae43a44c1d80ba 0x31862b086848e93) (w 0x2a1a631c29b06dd 0x8a399c9d50e66 0xbfc0cf8bd31326 0x174c29a88170622)) (q (w 0x264e2fb8610902f 0xa8415f80b10051 0x206c0e58281169a 0x174c18389d113d6) (w 0x1e1c33c86d90bee 0xcec4948781124e 0x264439589f08163 0x13543b787750eee)))) (q (q (q (w 0x162c1af8ab293ab 0x249c3a587851036 0x14d439a89910e72 0x210a1afc5f70aba) (w 0x262c62349f18a3e 0x3dc4cb498b91c6 0x31043998877037a 0x2eac0b6885d0fd2)) (q (w 0x1fa62f1844911c6 0x303643b8c0d10b9 0x274c483855d0fd1 0x27c4134898b1206) (w 0x1424477851314ba 0x1a123f4c45b118a 0x2352462c5390a6e 0x23524c5c7e9177e))) (q (q (w 0x3032620c7e9177a 0x2df44008abd065e 0x23bc620890306be 0x297413481e3040a) (w 0x8164c5890713e2 0x14ac29884a30c45 0x27541b0881a8a57 0x178c102855d16fa)) (q (w 0x14d42fb850911de 0x238c5de89030b9e 0x23544f88a5d04d2 0x144c4c589070fd2) (w 0x8142f88b76840b 0x1fa616b88768a63 0xa7a400c51311c5 0x2e92483c19f0bae))))))) (q (q (q (q (q (q (w 0x5e4534498b8676 0x14ac2eb88d51166 0xc9c471833b0502 0xb6c28a887710ba) (w 0x14c410481ff05b2 0x8142f88b9b05ea 0x1db40668c169167 0x14dc16b885d1306)) (q (w 0x13b42c58877009e 0x178c2ae8abd15c2 0x1d4428488ef09aa 0x1b8c37286e91322) (w 0xbd4298817906de 0x9a410285f11736 0x238e52e88b31086 0x14244c88abd11dd))) (q (q (w 0xb5c1b788770dc6 0x14ac3e3832702de 0x8240ff88e311aa 0x17c45cd82f50a62) (w 0x22cc4218269040a 0x2c20ffc80114ba 0x21dc42e80b18bc6 0x142c16c82db11de)) (q (w 0x29742988205112a 0x206a104c1ff1206 0x1fa442e452b9366 0x8141af8bdd157a) (w 0x7fc4818a5d0a62 0x142447782091086 0x24a40eb836683ff 0x7fc40042058bc6)))) (q (q (q (w 0x82614382bc83ff 0x7ba298c9e309dd 0x13823e3c19b04c2 0x23fa3f4c1a1070e) (w 0x2cca0ffc1ff1866 0x1ac2084801866a 0x1acc0e186688823 0x217613485909087)) (q (w 0x183a43bc26906cd 0x246244ac5f908d2 0x84434248b385aa 0x238e2fb8a3891ab) (w 0x171c2ed88871239 0x23fe1e6859091df 0x1622481c32f06d1 0x249c29d860f079a))) (q (q (w 0x27c63b387510ec2 0x28e619f83350d6d 0x13c252bca571565 0x2af61688a5d837a) (w 0x273a5bbc5ad09d9 0x13b25cdc36703ca 0x1ada5d2c2390482 0x163a606c6bb0336)) (q (w 0x226a1f8c3f907e2 0x193c55b4c1782ee 0x15c12781e09867 0x5f41bc835502ba) (w 0x311e32d899c9883 0x1edc3e683790f59 0x1ad438b849498cb 0xd5432a8646892b))))) (q (q (q (q (w 0x15062a086108d6b 0x184238bc06b03dd 0xc1414e4c678bf6 0x68c14e4c69833e) (w 0xc2c2a04c6b8606 0x7960f28a868a83 0x2b32636c2fb18cd 0x73c3594c6f84d2)) (q (w 0x2a160ff8a84839f 0x162200fc01f1649 0xa721fbc3ef07ee 0x18e22c4c1990606) (w 0x128c3e04b258aca 0xcf43594c71919e 0x128c3d64c738666 0x16c43074c758fde))) (q (q (w 0x31e602b81e098ef 0x23fa63dc3d50b21 0xfc4234849507b2 0x2afc63d83b891ff) (w 0x31f64f184ec98f7 0x31fe2da82850506 0x32060c981910595 0xc3e0cc830f0539)) (q (w 0x82a641c1c509e1 0x7fc339420b83fe 0xc760ff831c8ce7 0x160a4fcc1ff13f1) (w 0x7fc4bf458383fe 0xc6e0ff831a92ff 0x2a62557c1ff155d 0x7fc5494a9983fe)))) (q (q (q (w 0x213e0ff884e9527 0x52007c1ff001d 0x7fc00c401583fe 0x219e0ff88668033) (w 0x2f2259cc1ff1671 0x7fc5f84bc983fe 0x284e0ff8a1297e3 0xbc257ac1ff15e9)) (q (w 0x7fc4e042f183fe 0x7fe0ff8a189383 0x6aa3abc2870ead 0x17ec3ab4a198432) (w 0x1d5e00787248bf7 0x1bfa642c3370d6d 0xbc40078c878032 0x1c62644c41f0826))) (q (q (w 0x322e0078019002a 0x1d5e00c80150ead 0x82a646c7510b15 0xa3c4494c8f86ae) (w 0x324603f80429127 0x321e0078015190d 0x324e17b83030d6d 0x1e2264ac30d0f65)) (q (w 0x63c1584c9782ee 0x13542704c998326 0x326e2a9862489c3 0x25aa64ec0cd10bd) (w 0x25ae1a9897f13f2 0x327e1a8834b0415 0x2b5a240c4810f99 0x3cc38f4ad7851a)))))) (q (q (q (q (q (w 0x159431a4ca181da 0x18d42b583669947 0x196c20c84ce8ad7 0x327c335820a994b) (w 0x2af61978abc8cd7 0x6a2653c5650b15 0x85615182a1042a 0x32a607980ed113d)) (q (w 0x6a655c0c70f95 0xe3c1d94cad81da 0xc6c1134caf883e 0x2fe40ad4227855e) (w 0x2536325894c9963 0x206a0c5c6590315 0x126c3fe493d927a 0x106c21387fc9967))) (q (q (w 0x82c35482f2996b 0x32de2ba859885e7 0x572036c06d15dd 0x27dc50e4aef848e) (w 0x3642ac8b7293ef 0x32e657f8ca68ab3 0x17fc1438bbb1665 0xafc2d886349777)) (q (w 0x32f636c89331977 0x13b2036c27500d9 0x2fda65fc5610392 0x128400c4bf78a76) (w 0xfcc2c54cc18936 0x15f43244cc38b22 0x10ee05c843a998b 0x32ca663c577047d)))) (q (q (q (w 0x127c3ab4cb38942 0x97c6534cc98932 0x5745fc8648994f 0x333608a889e9997) (w 0x1d3a667c41f0ff9 0x292c1be46c78d8e 0x122423c868499a3 0x31ce3348c7299a7)) (q (w 0x293a66ac35105a5 0x103c2c74a4f8396 0x336604980ac99af 0x9c613a82710415) (w 0x18ea66dc4db0b15 0x127c3fe425d84ba 0x97c2c54cdd8932 0x32161988c8499bf))) (q (q (w 0xc76251831d12bd 0x492670c3410ef9 0x154c4ac4125824e 0x154e2d88ab2824f) (w 0x21c2671c9910055 0x1ab46714ce58a26 0x67c26f87310e4e 0x1e62393c28109aa)) (q (w 0x61c3ae4799861e 0x49c5574ce3853a 0x49e55b83570636 0x217a4fecab113f9) (w 0x1fa40154ce78a32 0x1b5439486650e72 0x67c26a85d50da2 0x33a619d8b4d0502))))) (q (q (q (q (w 0x1b24299872d17a5 0x33b60eb8a0e99d7 0x268e19d89a306d2 0x14c614282830a61) (w 0x257a1a7c34f191d 0x584481495f8946 0x323e20b80a69207 0x2f4a677c74d0b15)) (q (w 0x104c264491f923e 0x29c124827899e3 0x19b46494249815e 0x27fc36789ce99e7) (w 0x2072367c337037e 0xbb419343df87be 0xf7e1ef862299eb 0x324a0edc1db19a9))) (q (q (w 0x157c6304cf784be 0x108c04283ea98c3 0x33e62a8838d094a 0xa7a67dc0db05a5) (w 0x5bc4c141998332 0x33fe62a829c99fb 0xa82676cced13c1 0x3406140833b18aa)) (q (w 0x2cd256bc2d515ad 0x17944a34b358c9e 0x340e2ed8b82928f 0x10d24ebc5c713ad) (w 0x179c60f4d0582fe 0x341e32e8bd4983f 0x17ba617c5cd185d 0x17644904d098b8e)))) (q (q (q (w 0x2df62f18b7c9243 0x2d32494c5e31251 0x17a46414b4d8bd2 0x1fa62ea87e89907) (w 0x2872179c9f905e5 0x17a465f4a1d8b9e 0x19ce64c8672997f 0x1c525c7c5d3171d)) (q (w 0xa3444947158ba6 0x25ae16a896a9127 0x23125fbc52317ed 0x149463048c58a46) (w 0x2a6664c8a9898c3 0x29a240cc1c91031 0x32641134a698bb2 0x2eee1a18bba844f))) (q (q (w 0x31ea015c19f0055 0x2b3447f437386e6 0x223e586888e91ff 0x1b263dc3230d25) (w 0xc4c38a406d82f6 0x30fe2eb8c3e8e2b 0x1c9a40cc5e91031 0x179c5dd47278bae)) (q (w 0xdce56683729777 0x342e299859f14a1 0xa7255cc6ad1571 0x128c17a862319d6) (w 0x33ae301819f12be 0x62a686c51311d5 0x1994015418b85ea 0x16fc1694d0f9322)))))))) (q (q (q (q (q (q (q (w 0x86e10d858a9a23 0x29de64f8a770cd5 0x15b21f2c3e512b1 0x4640ac456d8e92) (w 0x344e0ce82a28e93 0xda21c0c3810765 0x31c3d84ced99da 0x33161ab8cc49a2b)) (q (w 0x512647c093191d 0x18ac4b786070456 0x31c3d941458b72 0x181e0be84ce8b73) (w 0xd624b7c41b099d 0x80e1018ab705da 0xc8c251814512e1 0x51c4fe8826828b))) (q (q (w 0x196c19184a30312 0x2bbc1ad4145828a 0xd6e00c87da8313 0x67c4ba872919c5) (w 0xa740d2818492e3 0x20d20d2c5d718d6 0x328a41accef12ea 0x181440e49fd8b62)) (q (w 0x2bbe0c084ca903b 0x132a671c50910c1 0x19f435b4cef8836 0x64c0c882ce9a2f) (w 0x1d763ae88e49a33 0x28e41b48cf706d9 0x346e19f8ca299ef 0x4640a989c1014d)))) (q (q (q (w 0x3476049815c82a7 0x82a0fbc1f70691 0x99451c4247848e 0x347e25187ba8693) (w 0x54e03f817d02a5 0x692690cc930349 0x1ada1b0c33f06c2 0xdba184c2f90612)) (q (w 0x324a1a4c3690692 0xd2667b834903ea 0xa82676c34119d9 0x83c1b74cf78506) (w 0x2c12691c303053a 0x116445b4b058bae 0x15ee2bd84fa9a4b 0x2fb2693c45d0f95))) (q (q (w 0x117445b4d298302 0x318e63181ee9a57 0x392696c2811761 0x1ab463140e581d2) (w 0xd40534c638dd6 0x6fc4e740358076 0x9b43c8403b868a 0x2340534d2f84d2)) (q (w 0x34ce0cf84de9a63 0xa7259ec6b91679 0x241a69ac1ef1362 0x26440114c5598aa) (w 0xa7414286f48047 0x7e40fe83588deb 0x33d667a85589a6f 0x1ab433c801f1609))))) (q (q (q (q (w 0x67c3938bd30e62 0x7e0e282810bae 0xa0400f899f120d 0xaec5b18b548e4f) (w 0x2dd4411832f0ab6 0x300c14e499f838a 0x34ee035810c9a73 0xdfa69ec41f0991)) (q (w 0x1ac5944d3f878e 0xf541c44b298daa 0xcfc12d836c9a83 0x3516139820a9a87) (w 0x1efa5bccb790ff1 0x9946424d4782de 0x1db26a4c36f06d2 0x1bd60cf89070dea))) (q (q (w 0x162a3b6cc6f11f1 0x105c66c49079516 0x2a2e007837e882f 0x2562637c0f305a5) (w 0xc145004cd985ea 0x1054210800e9403 0x10861358716882b 0x314238bc1dd18dd)) (q (w 0x23aa628c1d505aa 0x1afa00fc8f7003e 0x20c2137c26f0cce 0x238235fc84b0676) (w 0xc1c4f24c6f9a66 0x352e23088b09a67 0x16f432282c5177d 0x142447e4d4d8ca6)))) (q (q (q (w 0x247a6a7c8ed1a96 0x238413485d7033e 0x216c28c851311f2 0x23f428f88411022) (w 0x2046292852308c6 0x2c3439687771429 0x173c2948523033e 0x20464088d4e961b)) (q (w 0x23e23b1c7630bdd 0x24044f382690a32 0xb143f38b7502d2 0x14a4291844f01ee) (w 0xb5c42d82d91082 0x354628c8c208fcf 0x3534495845307fe 0x23f43f386530b7a))) (q (q (w 0x16023f3c4e91a96 0x352c47e4d4d8a32 0x204446987e7177e 0x353c48288751186) (w 0x204606688b08fcf 0x22c428c846111f9 0x9a440888349a9f 0x7c442088e110b6)) (q (w 0x23f432c851f0a26 0x23e429285231a96 0x216a408c8751a9e 0x184417a8a03161a) (w 0x21042f185cf13aa 0x147c47688e111f2 0x142428986e10a32 0x149429485231452)))))) (q (q (q (q (q (w 0x352c47e890115d2 0x21d446187e71022 0x5a41a08d328dc3 0x204607b82cc8fcf) (w 0x234a586c50911d9 0x130a370c6e1172e 0x6fc42144c3957e 0x18d42c38a149087)) (q (w 0x1b0c33c89330ef6 0x174c14082a11a02 0x31f25cbc5e70bee 0x14d42c54d0198c2) (w 0x30162f38c049a67 0x4726a5c64f12f5 0x53405d82ef025e 0x18144cc86bd0c4e))) (q (q (w 0x11644648499099a 0x144c1ef411d916e 0x47430284990852 0x1af208ec4990992) (w 0x11744548999029a 0x53624c84cd023a 0x53408ec4610239 0xbbe4a78922829b)) (q (w 0x60a4a7c3050f5d 0x1334238812f0856 0x126431384c9029a 0x34ac454412f8c0a) (w 0x4bc21b8513029b 0x1324214860507be 0x19c208ec11d0932 0x4be1dc80dd01c2)))) (q (q (q (w 0x1e2a1efcd1700f5 0xb4a4ccc17702d2 0x1174405405d80ba 0x34ae3948b1c9a2f) (w 0x2bb26a7cb770c69 0x13ea6a9cb4308b2 0x109c5764d558b82 0x168e2d18c769aaf)) (q (w 0x185630a859d0c31 0x1ca439b81e509bd 0x157450f87810f06 0x14d42e784d511c6) (w 0x666188819883cb 0x1132188c04909dd 0xdfc22646198b86 0x17dc295437f86fa))) (q (q (w 0x1164435452b8676 0x1d0c2a34a1f90da 0x19740f845478d72 0x18de31b86e298ef) (w 0x22e26acc3690b3a 0xc1c1b34d5b97ba 0x357e13482049abb 0xf1a4a5c1771295)) (q (w 0x109c61e4d618936 0x35862508d609ac7 0x176c443c8870c69 0x12426b2c5c70bee) (w 0x1c6c25e449187b2 0x30c26b3c5670e37 0x100c3e74c318942 0x2de23e7c15d0802))))) (q (q (q (q (w 0x1f425bcc2f5060e 0xcec1a08713165a 0x4c0068193002e 0x2e7a6b4c32f0322) (w 0x2e7e009800d002e 0x1fe26b5c55d02d9 0x2fc0668d1515d6 0xe6a575c18f0326)) (q (w 0x2ecc2754b3f967e 0x11d45984bb389da 0x1b0c68786c888eb 0x2dd44164b318502) (w 0xd9a687c32f0676 0x18246104d159ad2 0x107c20983c71adb 0x30826b7c6530992))) (q (q (w 0x101c2098a730bea 0x29ce23986530b0a 0x7ec19580d50565 0x63c0068193002e) (w 0x5f41ac432b840e 0x35bc539864709a2 0x1d4c2ad882d0ca6 0x9a42f481c514a2)) (q (w 0xb6c16b86f90e26 0x203c10382010b0a 0x142438c84d5173e 0x14d4009800d002e) (w 0x24f42c542018b9e 0x24f629a855d0bee 0x1fd2539cbbf101d 0x24f41348d6f8a3e)))) (q (q (q (w 0x8045bc8a73105a 0x142438c8b9f0656 0x20a4009800d002e 0x1c945ee8d6e8403) (w 0x3400b88290402 0x36c08642018026 0x29ce0ce8c568657 0x80610085131025)) (q (w 0x25d441686e51a29 0xbd4193829d19d6 0x142438c820703f6 0x2bac5cf880f0cb2) (w 0x176410084590e0e 0x1c940cf8269100e 0x81e00b800d0026 0xc1431584a30f61))) (q (q (w 0x35a441a8cff0a66 0x81c2ac882d0aba 0x7ec2c28269033e 0x203c32c85090e32) (w 0x11643838aeb173e 0x1bec3928201100e 0x35bc009800d002e 0x157419641fb8a26)) (q (w 0x18ac4168ab30a66 0xc8c251895f0bea 0x1c4c6878719133a 0x9a4284865903e2) (w 0x2ef40fd82db0df2 0x5c5cf880f0402 0x8a2103c013001a 0xaec15e80db0b6a))))))) (q (q (q (q (q (q (w 0xd9437189251322 0x3540b782b305ea 0x71413482070036 0x1c4c37c85e91a1e) (w 0x1c1c0fd81f105b6 0x2ef432c880708b2 0x5c28487190402 0x63c009800d0326)) (q (w 0x201a00dcb9f101e 0x6c44f80d588c2 0x6e00680170026 0xdba0c7c0f706f1) (w 0x29da0c9c26d02ee 0x15746b241fb81ee 0x81e00d837e8403 0x3212114c4790c25))) (q (q (w 0x2e52193cd490616 0x183a196c281060e 0x32c33643658a76 0x1b6c5d940cb8186) (w 0x1bee041813c8ab3 0xf14103c2071aa5 0x1c4e00d83bd0782 0xc0418a8cb90d09)) (q (w 0x472180c48f08fa 0x158c68143158c9e 0xc0440d471987e2 0x14d42fb89d70d3a) (w 0x1d7c4998761124e 0x2eba180c7670ea2 0x2ffa392c4d5174a 0x3c38948138ca6)))) (q (q (q (w 0xbc400c882d91f6 0x194c26648fb883e 0x26760378d3092bf 0x2b22575cba71591) (w 0x5bc5bcc6151292 0x5ac1b74b9f861a 0x13545154ba584ce 0x7141614ba7838a)) (q (w 0x2ebe13481e88587 0x206a5ffc2691ab9 0x1ddc14f8cb98b62 0x2f4c398872d0cf2) (w 0x1b3214fc5d30a6a 0xffc22946cd89aa 0x2dc05d813c99d7 0x314189829c99ff))) (q (q (w 0x11b623681209a07 0x30406482ff1085 0xb044b389c50332 0xa042e386d90cf2) (w 0xc340b9836e92cf 0x1b360cf86cc82e7 0x343e108820f0539 0xa040b780c513c1)) (q (w 0x345618685d30676 0x35264e98bbf11b5 0x2efa604c16b1811 0x1ed45bc4d5d85b2) (w 0x132429a84730942 0xebc42f875710ae 0x14641ff81690a26 0xb1407b86470faa))))) (q (q (q (q (w 0x180c227844d10c6 0x20bc32985bd0c12 0x35323abcbbf1aba 0x19041a982c519d6) (w 0x2efc28487570c8a 0xe7400747578ca6 0x117c42847b59672 0x2c542d889e49673)) (q (w 0x81619d8204962b 0x4fa6a6c9351251 0x27209fc3bf0942 0x52c5aa425584aa) (w 0xd044d7414b8bc6 0x334a6b4c30d1abb 0xd7c5704d6f8ac6 0x35ce69781729ae3))) (q (q (w 0x13426bac51f05b9 0x33ac69b8d7782a2 0xc746a58cf507fa 0xb74129850b0a36) (w 0x1fe45de823f0eae 0x144c43188530c96 0x1fe659c88548a17 0x142e4318b750a16)) (q (w 0x6f41cb898505a5 0x1aca4c2c4ed09d6 0x2b940a545598ab2 0x1cf436c81c50bce) (w 0x704462414b96aa 0x1d445438b330b16 0x12d425d89911266 0xdb431d86e30dd2)))) (q (q (q (w 0x9a42f181690682 0x33241d784c895cb 0x1f5407b893908a6 0x147c41782dd15ca) (w 0x142442b8859112e 0x215432c8bbd0a26 0x214c28c885f08be 0x142c4328863109a)) (q (w 0x3bc1bf450b90a2 0x20523eaca6101ea 0x2e7a42fc6d90e6e 0x5a44de4a61891a) (w 0x2ce61a08482937b 0x14e4544820f17a5 0x2b4c3b74cc98b92 0xa1c4214ad38ef6))) (q (q (w 0x6842828b2699eb 0x13d627a844c8343 0x3112282c6450b7a 0x217c3c1426b84d6) (w 0x217e2f386350f0e 0x2f2622c5bd0c89 0x2dc22740bd852e 0x275e3b189d6852f)) (q (w 0x214212ac40304a9 0x32c4324440388c2 0x35e6495844c9963 0x35421fdc3fd07f6) (w 0x143c6104d518742 0xcec5b644ff89fe 0x35ee1c28c6096db 0x15744c8893314ad)))))) (q (q (q (q (q (w 0x176c3b18a9a94af 0xe5c2754d7d8b8e 0x16ce21785b3089a 0x35fe285840310c1) (w 0x2a726c0c42b1831 0x21c1f54d8399d6 0x11844304d85871e 0x2c262b88b089b0f)) (q (w 0xb3a0fdc17b03f5 0x1d326c4c29501e2 0x171c4c94d2b9a56 0x2fc412989be9327) (w 0x132a4dfc6030c8a 0x1fda1f0c3e107ce 0x135a3fbc729124e 0x34ac2c544d784a6))) (q (q (w 0x1aea695c55d17e3 0x184c25b8a3907b2 0x251c5c186350c22 0x1b0c33c89330ef6) (w 0x1bf225bc5f70bca 0x179605b803100a2 0x88e1768223048d 0x1134229843901f5)) (q (w 0x27ac2d88198848f 0x249c3b486790ba6 0x108c4ce41998ec2 0x267606287bc928f) (w 0x2cb223ac5cf08e9 0x114c2e1839714ba 0x31ca52ec0f7089e 0x199a06ec0dd01c2)))) (q (q (q (w 0x2122070c33d0666 0xedc249433d8a3e 0xc343dd4493892e 0x31ce23088a8892f) (w 0x2082382c7130e09 0x10dc4ec401b8036 0x6dc1c984e68e27 0x208623088c88727)) (q (w 0xaca4c3c119130d 0x14b24ecc1b50642 0x27a44634d8b8c16 0x5a43d649e99072) (w 0x28144278a989b1b 0x34c3824d8f851a 0x116441c4d9181a2 0x135c1694d93906e))) (q (q (w 0x116446444d789f6 0x7c26cac8b709f7 0x11a44dc4d978ca6 0x18d411b858707f2) (w 0x1bac2ed8367156a 0x2bdc3af89330ed2 0x17dc50a83d90c1a 0x249c2e383071536)) (q (w 0x99c0b94ab58ec2 0x17bc5ec82ba9b33 0x2f662f085c7068e 0x18442b583d90e89) (w 0x17dc2ed85c71afa 0x1bac2fb861308d2 0x24cc3b089270ed2 0x171c2ed85ef0ebe))))) (q (q (q (q (w 0x15ae6b288ef07f2 0xda221ac1810869 0x193c4df40ff81fe 0x18426cdc4a30e8b) (w 0x84e18583670426 0x347208bc11702b5 0x128c6944d9d82fe 0x367e21b8b469a53)) (q (w 0x2c262ec5d118b9 0x106c6ab40b193da 0x151e291854693db 0x362a09fc00b027d) (w 0x149459e4d578b76 0xae140802a967b 0x2b4a53bc17b14ed 0x178c52b4ad38bd2))) (q (q (w 0x326664c8d8e94af 0x16ca674c5e919d1 0x174c3f345a98b52 0x80e10183288b67) (w 0x218a194c9750de9 0x126c30346f5819a 0x1f9e4bf8aa88c0f 0x25fa554c30b0155)) (q (w 0x45441640d581aa 0x7e453e4d8b8232 0x363e2ee876a94fb 0x107c0bf85f109a1) (w 0x368e22c88ac9b43 0xc8c0a34da5917e 0x17dc50e4da78946 0x174c18989409b53)))) (q (q (q (w 0xb9c17282be9283 0x251e042894685cf 0x2db26d5c33b10bd 0x29ee0b7833b14f6) (w 0x27b26c7c5c71b1d 0x60425184d314ce 0x36b62518be693db 0x57420282530afd)) (q (w 0x322a1d3c0f5074e 0x1164457457f8826 0x322a6d8c8c11b5f 0x128c2644c8b99e2) (w 0x107c6454db38cb2 0x196408e84a31b66 0x322c2518d3c9b67 0x22ba645c4a3023a))) (q (q (w 0x172e6d988f30b96 0x172c6d98c4b11e5 0x23c4136864f11ee 0x36b43d18c8b0cb6) (w 0x25942bf84ca8b97 0x128c2e587e502fa 0x5f4618457f9b62 0x15fe2bf85cb0fca)) (q (w 0x242a1b2c3d306c9 0x35d45df45cb8a32 0x30fc0e289fe9917 0x1424474884911ea) (w 0x146448585130a3e 0x30fc6458912987f 0x134261fc299056e 0x30643f74c8b87f6)))))))))) (q (q (q (q (q (q (w 0x1ac36c87a904c6 0xe5c2778b570e7a 0x7142de8269089a 0x308448584d50bd2) (w 0x142428c88e911ea 0xb6c42486530a26 0x12a2485c50b177e 0x131c48583bb0786)) (q (w 0x321c1d78a44898f 0xebe32984c907f6 0x202432984c9083e 0x142c16d81bb0566) (w 0xd6461f800905da 0xb1443e80fb1a6e 0x191427f825302a2 0x2efc2de84391256))) (q (q (w 0x194c229844d0c32 0x13fc3298d5089ff 0x7e40dc450b8776 0x1bfc32385050086) (w 0x7c457482c501ae 0x21f461f84c68373 0x132425083e70372 0x322428c83ad0762)) (q (w 0x2efc1df86530a26 0x30a428f85bd089e 0x6e61dd84ff0a16 0x91c028800916a5) (w 0x20a428987b51272 0x1463298c8707f6 0x24e456e82c51889 0x5f40288653177e)))) (q (q (q (w 0x126c64383fb09a2 0x1af425440518ca6 0x18243da844c875b 0x2efc16286450b7a) (w 0x14425444c78ca6 0x242c2c984f489ff 0x19043228253187e 0x13fc1e184370c12)) (q (w 0x1441d684c710fa 0x1461d786531052 0xeb626683dd09a1 0x14632980510372) (w 0x32ea0dcc4591195 0x1cf439c86d90f0a 0xa044f043af8676 0x5dc13689ca898f))) (q (q (w 0x2c9c3e3884289eb 0x144c47444ff84d2 0x142e2ae814b0a0b 0x142a2c9c55d0295) (w 0x142447a450b8676 0x6e2285c33d0a16 0x22e4285891300a2 0x32401541b98b96)) (q (w 0x19943688975160a 0xb04015c6d50e72 0x1bfe1ea85468a17 0x2fc37a82d71931) (w 0x2c143f485308f0b 0x1a8c4ba87291322 0x13542f181ef0d4a 0x24041cb83a111ea))))) (q (q (q (q (w 0x194c6c045319142 0x3dc529844e9013 0x195c2ae8ae50fde 0x142428988f511d2) (w 0x78c41488a105ae 0x172c0dc887d067a 0x1412421c0511226 0xcf44218863033e)) (q (w 0x368403587a88a0b 0x114c4cb8c870a62 0x3dc45c86bd1272 0x1ccc29c87ef037a) (w 0x23a42eb891f15ca 0x22842f1855d0a26 0x14448981b910fa 0x172c134884310c6))) (q (q (w 0x23d45118505067a 0x272437a45058a12 0xe3c1d980331172 0x1e1445c4531817e) (w 0x6e443e85051622 0x3dc57287ee8f0b 0x144c64388e91272 0x32242ae87850a62)) (q (w 0x22840288a451226 0xcf428281b910fa 0x1bd445c40518b96 0x14451145318a0a) (w 0xa342898b5880a3 0x2ae416546f585ae 0x3f44a28c9f0e7a 0x210c2f1855d11d2)))) (q (q (q (w 0x292c0cb800b04d2 0x1bd44898a990a26 0xb5c14689c9140a 0x1441cb85311b2e) (w 0x141405f850911ea 0x78c0dc887d0b96 0x1ed2028c829067a 0x126c23840bf9862)) (q (w 0x1bac5cd40fd8232 0xe1c59841b98db2 0x182408c8cb0867b 0x1416304864488e3) (w 0x22e2298c66d1a41 0xa3416745cb88c2 0x172426a8b168deb 0x20a61a38af08f0b))) (q (q (w 0x319a0b9c26d02e5 0x210e17d83351366 0x137c2d385ef19c5 0x24f44c4872b10b2) (w 0x27ac0cd830b0eea 0x169e2fb85350b9e 0x17e41208c0d09bd 0x319c40d83670b5a)) (q (w 0xfcc3b486eb0b9e 0x21742f582691a66 0x249c29a87670ea2 0x2162431c7610e52) (w 0x1c82201c40319c6 0x2afc0fb839b095e 0x1ae462c845b0de2 0x71c0e086eb0d6e)))))) (q (q (q (q (w 0x29ac69984ed0eaa 0x135450e85f50b4a 0x27bc18582fb04d2 0x12be29a847502f2) (w 0x1c866bf847f10a1 0x17d42d28a6b1289 0x100c3908a1d095e 0x35fc42d884d10ca)) (q (w 0x1bb422f8b18895f 0x217469982410d6e 0x1ab43a88c59164e 0x12bc3bd87770dd6) (w 0x5e44f782fb0616 0x35fc29a884d10b6 0x317458c44af84d2 0xf2c35b86850dda))) (q (q (w 0x13b2390cc6d0797 0x214a42cc5610382 0x12bc3abc8550eae 0x1aea257c2b710ca) (w 0x28e444a83f506ca 0x2df42f181e513aa 0x17dc2d38ae1112e 0x173c2c2884d10b6)) (q (w 0x35fc20184e90a6a 0x12be257836584d2 0x66c2af85610e41 0x1d2c5e9885d1a66) (w 0x1cd44c88729124e 0x169e13485350b9e 0x169c0f184af05b9 0x14d426a82690342)))) (q (q (q (w 0x21346bf84030b9e 0x194c3fc44af90b6 0x169c1b28865095e 0x9a40d0884d10b6) (w 0x173c29a840309aa 0x11d455f44af9afe 0x216c35c87570a6a 0x11d66bf8865109a)) (q (w 0x1e4c03081610491 0x2ac3e38ac900f2 0x8340cd830b043e 0x21742038c6d08ea) (w 0x1bac356874d0eee 0x1cc4394872d0ac2 0x12bc58e8bf11a56 0x100c29a85cf0b0a))) (w 0x9a46bf81e305ba 0xd92055c1e305c6 0x14d42e78d2b06be 0x87e13484031afe)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1769950938648330244),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,1966243),(15,628943061603883831368224251945),(17,1022569606016082725675769102377),(20,419247151880939454853230208444748456411142),(21,93997782959210404992401449),(23,7674638256168252850309),(26,7674732831760427630725),(27,66800826099900788803485832),(29,93696437024583479422476329),(30,846777897163571333),(35,10846928735012546469897),(38,13208400238163494363143),(40,138555177050236),(42,14429528199),(46,7342659925882862485639),(47,8523364128893101547655),(54,6383334645262242160775),(77,113260906021007),(85,6826106017334646177833),(88,4686036006804967055413),(90,126033542186047456325828627),(94,7748474768760792842387),(95,68010121102122360606294173),(101,1824004582758588422),(106,1148522920622260345),(107,12080873621),(108,1148557009912176828),(110,32038969473756370651242500),(112,1751958533391613983),(114,100066162040855),(115,1787965339640979460),(126,9224385467181551575197),(127,1441185969645740053),(139,7010605009111549714574),(142,140754468741339),(143,981889732597473426),(146,708130115659372115451963482134),(147,77380661434350471006666911),(151,262470492037476332791379714052),(157,314474553264290115619352199216),(159,68009641239055924328562821),(162,626466576951970530033482834068),(165,38387453520386983515840553),(166,16644751444),(169,557121078272726585324201902213),(182,572017632325533727),(185,1441220607818833937),(194,419247152002633912475140212974032112369668),(195,1153060607592603709),(196,76773504957596888516968590),(197,9335178538108174180413),(198,2941237),(199,9408807852129016660127),(201,175929444237329),(202,15436906723),(204,13909408043656387338281),(208,35062833720461608985370629),(210,6247244631740855176926266120110086),(211,10773132750418941878276),(212,10773348923201055662084),(213,10773348927599370608644),(220,1072091739620484460981048909861),(221,1026915284316102788),(230,262460819745340580137078677510),(231,262474118076966323544475885574),(235,3137857),(237,8523220018653901873302),(239,105014636109975),(240,1035923583082487942),(242,314474553264290111771061764137),(245,1333122117302255623),(248,140754199961781),(251,311992928758686608703401328670),(253,64986515087325502857519249),(255,9408965508352879984802),(256,4686036011203685048382),(257,77380661146094256264560796),(258,38388006967746290453504048),(259,65894058146370255682830449),(260,11437512784544772055078),(261,102266259734690),(265,114859759342613977125863469),(266,6247705149970195509013553187291140),(269,13577312605485356417069),(271,6641399885817300025385),(272,1026918033095172228),(273,105016045478050),(275,57732997103667068974366868),(276,114852565098911131306205244),(279,13245334269153927553118),(285,11437512780695877312527),(287,140204713033953),(289,128452426897000134244352014),(291,968382783750914182),(292,594274089346039146732810502280),(294,828762948898250902),(298,131402243891334),(302,38387453479833145385943057),(305,170427993604127),(309,1333127614860410897),(311,277330607474187983474303238160),(312,837766848812695697),(317,131953274978448),(318,544968543952085012),(325,14646976032994075500562),(331,118211594068115),(334,1387141674136010772),(335,37783101291044111051563044),(338,1724940787072729168),(341,626468994951359375908892221589),(349,1396149973036613654),(353,93696104915636158239940630),(371,11437512783995016241174),(373,126035017979635242799349786),(375,1400666217383387189),(376,123709689569415),(377,77075699505508196780597405),(384,62642445476905408454064726708182335517),(388,1819512527667970077),(391,11363433064927097757716),(392,108203214751035346829516807),(394,140204712927451),(395,307041168527758110209454997532),(397,1139514621721690274),(398,9408979012004332454045),(403,1000352270420351415916094218272),(404,1032472521240347729596321701894),(405,1261090910939283464),(406,37783285573811974187515926),(414,765078077844845233383405953065),(420,122113314269304002955354144),(423,1148522919883980959),(429,65894058146376852752597022),(431,13245334270803194994789),(432,51177853966212741009640274432440303622),(437,1013406683718885509),(440,1491011),(441,1010270297401675909507230244912),(442,1612358493171146819),(443,572025880273510450),(444,9408663734191356371094),(445,108312969494662),(446,896305396087570564),(447,968362990125498500),(448,8412710707491702481032),(452,1459212463857246212),(453,1459221259950268420),(457,8707894651364148945029),(458,125358017388676),(461,1468220762757849094),(467,42207857213993360874454702033588043911),(468,1121500773102297223),(469,1035945575865442438),(470,140752589529248),(471,13245334266954702577686),(476,15053020595190753755202),(478,923326993851793540),(480,932334193106534532),(482,986377388634980484),(483,119860593524899),(485,4237311746851006945207732484035279731477020676),(495,262466260059102798556430442500),(496,123708816752781),(498,9445881522749269713084),(504,1657386791655301168),(507,1657386792527716423),(509,1153061706769506511),(513,12080431156),(520,101553310987325458780332041),(522,132505782591621),(523,7637744768021773295752),(526,72845418376549429549342860),(528,1333127614860394513),(538,9408924968811890974865),(541,119861130453141),(565,126035018123768025208995866),(566,995397782834733202),(568,631421964071209484638166966429),(576,9371648620262064889941),(577,38388006967746290587664416),(584,2211045119104011747347490360803356),(585,12839492374438441811996),(586,2515281263158786803703400460992540),(587,85770296262717),(595,1008927827197288604),(600,4464643519734020833309),(601,2576128491667288936085707345477676),(603,51344007512732112081928407584877281324),(604,4686035992507624718367),(609,67797767473017683897890858555283095584),(611,35061136435335603819905044),(619,42207857216472565425201906767791177878),(622,107598678099289386972192836),(624,13134604254669603110948),(633,1603336997177827369),(634,1441221707330674705),(637,136353804124245),(639,402913099930017104501769106902332083421192),(642,140754602909886),(645,2393579379406396224198170376454166),(661,38388006967745190941876272),(662,631419243840446821342454792354),(663,14430126151),(664,51177428023221085351094015532831129604),(672,14020088513050675290157),(673,13429734148748914294828),(674,13429788193594314162220),(675,37480722248663321169739820),(676,9335137994716412084412),(681,14093884491596093177907),(683,1135039063399366828),(684,487303957775049238012145820516508590522412),(693,2576175541247722080362709192785980),(694,311994441502579288907440308268),(701,8523413689382341042342),(703,1139537164662710374),(704,1080995317645164718),(705,105015844151461),(708,1387137825308483604),(713,38387564200851425773150249),(714,1603420021110743107),(720,169330361147421),(721,1711436585126035507),(724,1612406871481442387),(729,4686036011753104908319),(732,756690505009790997),(741,16912449657),(754,83023128240212),(757,14021128846212858519629),(765,1022576255735541137062188507191),(768,1126026365982359730),(771,9445746396065931976861),(778,1711436585126035516),(779,7707625167042179892444456842395668),(780,14430027955),(781,3800277003554703802399),(782,15237582626915334209587),(783,14429773959),(795,11843381719552337100862),(796,1720444884026638398),(797,4685968442362444513312),(799,1080995317645164735),(811,1121514516997644423),(816,307042076661112988414421516332),(817,1751936540138848260),(818,3481897),(819,1751958533056086060),(820,1787965337157812228),(821,453138648998012049449500778646),(822,1823994134176776196),(823,3318039),(824,1842008532686258180),(825,6789226077373397647508),(826,126035128903311657187844116),(827,3514653),(828,3547445),(829,4685720720192743718944),(830,3318029),(831,3350797),(832,3547409),(833,1769972931565568044),(834,262470492037476332793191841836),(836,3449113),(838,3514649),(839,3547417),(840,3416349),(841,846777897163399315),(842,3547421),(843,3547423),(845,1319612968828518444),(846,113945944521177555251593295),(848,3252519),(851,3449129),(852,1148555905367113890),(854,3547433),(855,846777347407683748),(856,14499618272979467206722),(857,1783483730447679532),(858,9408924975959052312735),(859,1819512527466643500),(860,1842030525603495980),(861,14942340130748496445506),(862,14698602646),(863,1144014372185038888),(864,3252549),(866,72845455256526777146785932),(867,3023157),(870,31133566403653505653219348),(871,35667481097686021503836201),(873,3137847),(876,3547447),(877,3252551),(878,2031713),(879,1445681871416770568),(880,7181353014),(885,3547457),(886,3318085),(888,3318087),(889,3318109),(890,828762948898177174),(892,756685010740740136),(893,56825896815999337094086801),(894,80273342496852),(895,37480722248659472879042604),(896,11437512783995016241190),(897,1143994578694602878),(898,131951194325124),(899,963850593599782998),(901,3416405),(902,37783101282035264676986933),(903,3514709),(905,1139534965237276850),(906,1878069769794920477),(907,8523251546600273862791),(908,945897415875471087110688727088),(909,2150173131189928875084353894891550),(911,1008886589873487968),(913,3514721),(914,108210667303197872906166304),(915,6247616059698610531864942471454761),(916,3416421),(917,3449189),(918,3481957),(919,118211594076297),(921,292187098531873319065309487142),(923,3449191),(924,3481959),(930,1148557008301686946),(931,657604719426961424),(932,8080529676185585819798),(936,3481969),(937,38388006967746293204910118),(940,38388006967746293205008422),(941,34155880916661281571020838),(942,7221300462508155861812456806752276),(945,209465086230644),(946,14093884498194169970750),(949,4464643554369442545696),(950,202326246514729),(952,140203705983135),(953,4686017994052033839135),(956,15790975927630359339028),(958,14093884491596093440062),(959,16711024724),(962,4464643549974282149956),(966,37783396506511531286192157),(967,175930383761439),(971,1657386792661942313),(972,419247152002633912475140212972383449022470),(983,4686017994052839145503),(986,981902929958592674),(988,68915560935102388437680265),(995,1333121018059104264),(999,77076954032733892203765910),(1002,1040449722295509124),(1005,711649014467035166),(1011,9445881516147703382178),(1012,13134536697925339521029),(1017,4464634516383526543389),(1019,15385147566807593812028),(1020,15033860148),(1021,1116968032187777040),(1022,1117012568181407864),(1023,4612208498112744235040),(1024,1720444884563640379),(1025,4612068853535994019869),(1026,628948804001783746175322800278),(1028,1148554809277931665),(1030,13134545706772720951337),(1032,7932955736791659724959),(1033,9408960997608909955229),(1034,886458764233279464572287639590),(1035,37783101291044110716018729),(1036,13209264929289064030255),(1037,14020088513050473963580),(1038,77380587588826833874542796),(1039,7708197100478817968404084289929252),(1040,136353803845717),(1041,140204713124078),(1043,9335178530961348853917),(1044,11437553347727475490847),(1045,9445818456958303469725),(1046,8855419053362740609158),(1050,279807698323486957053413761044),(1057,4686036008454570074160),(1063,77075810226508334890238102),(1068,108203214796074095909134377),(1070,1657386792527724585),(1071,38387896273771049448300582),(1073,933444572722481282184276049961),(1075,9408979020800895238303),(1076,4464643554369576861728),(1083,1441214007326769193),(1089,9408771818932743168154),(1091,38387896323318895310913598),(1093,15301812341),(1095,484581366593517631974580296715522227421220),(1097,9445881522744638988446),(1098,14020088509751603486811),(1101,36574359997423611332001809),(1103,1116972980930379896),(1105,8412652158497523376263),(1107,138553766912117),(1113,855784546662424726),(1122,279807395833728110513388732462),(1130,2150158270771006118243477641109550),(1137,14093884498193834369118),(1143,572025880273731646),(1149,1080987620258488526),(1151,7464233777429254097189286195888156),(1153,175934679556156),(1155,111230584370027843975741488),(1162,1400652473152299037),(1163,828761848849604741),(1164,855785096552554646),(1165,6936804533563372576901),(1166,14093884498194169839678),(1167,287236245327382478658266857508),(1168,1387155418501308469),(1169,1387155418501275701),(1170,3383607),(1171,3416445),(1172,14093884498193834369086),(1173,140754603065555),(1174,1860056471401062422),(1175,11437512784544503603222),(1176,1148557009912430812),(1177,3383679),(1178,3137917),(1179,56826191963905616159858828),(1180,14430101654),(1181,1261054626854256648),(1182,38388006967746293205008432),(1183,309521886338996907253506474064),(1184,1387177408264028189),(1185,1067421288924741716),(1186,13208400242012121243718),(1187,7563885733583007129735),(1188,3121473),(1189,175925887311889),(1190,1148557009912299708),(1191,38387859407277009989263389),(1192,9408668240539762811030),(1193,9408668240540568117398),(1194,2629941),(1195,18740564052032768300023828),(1196,1153061709319864508),(1197,14429634695),(1198,1720444884831944759),(1199,1148554809278431392),(1200,1153054010859290831),(1201,2629943),(1202,1139531116677685405),(1203,589389831148963305959171850832155127349270),(1204,968383332164452484),(1205,631407152995754114171500994708),(1206,1720444882952609847),(1207,9445746396615620690065),(1208,1032519373351505834276999733268),(1209,14429708423),(1210,3416373),(1211,9445872508950931939516),(1212,9445872508949925167261),(1213,9445881522748598829262),(1214,9334881264245931221125),(1215,1148522920622260386),(1216,210560637861920),(1217,34155880916661280966967316),(1218,7261635009754919340922008752676962),(1219,68010157743385838343037070),(1220,3449209),(1221,38387195049768031000723464),(1222,176479737397364),(1223,1071983719337214118),(1224,3383655),(1225,14020097521899533074492),(1226,14093884494344469831742),(1227,968375087236694166),(1228,10604380193),(1229,1153060607928959181),(1230,963856087936049173),(1231,631425893780577040491857911830),(1232,16711024737),(1233,4685896366076239069216),(1234,3121461),(1235,846777897163235461),(1236,11400650854583918886972),(1237,309521886338902304169849552916),(1238,1396185707164614694),(1239,38388006981251042155921440),(1240,2531625),(1242,2629929),(1243,15503941847),(1244,2271904730338006202848682145497134),(1245,1896106156053831718),(1246,238052790632479),(1247,1153061709319733410),(1248,1013429776952729733),(1249,8449437548707872874653),(1250,11363716799950899028004),(1251,1148557008301383839),(1252,1121496924677243028),(1253,1441221703438303264),(1254,314470321470415540720478142508),(1255,11437512784544503603238),(1256,1396185707164639270),(1257,140204713124024),(1259,38388007003783337568206940),(1260,9335083925129450070164),(1261,1387177410411552821),(1262,8855464076159572877366),(1263,38388006873147058443042848),(1264,35061136435334504106950676),(1265,2150190453584585897409895756611588),(1266,37783433390988081404280864),(1267,4612235516959112167456),(1268,89469366052500624518725640),(1269,14020088513050675388461),(1270,9445872500150610567252),(1272,113945870734200160901775437),(1273,114852565098911131373248581),(1274,846777897297813668),(1275,7708197100478817968404084290191428),(1276,851279847053607069),(1277,1819512527466668073),(1278,115457101777678691008405551),(1279,10920981453922841731110),(1280,1441185969176043549),(1281,1121499673590669445),(1282,828761849185280148),(1283,1387155418031472676),(1284,421967749342159459622661963987299036446724),(1285,1121499673590669476),(1286,1121500773102297238),(1287,1720444882952634419),(1288,140203706245310),(1289,77380661434355418943291554),(1290,1711436586065690677),(1291,62870636653085369849487502),(1292,10773389486384832880644),(1293,13134604257418382041124),(1294,14020088513050473963612),(1295,14362787894),(1296,2287643989510319243286),(1297,16913186940),(1298,15034138720),(1299,139652339056725),(1300,14429905031),(1301,287234733838021500808156463140),(1302,175930249445405),(1303,175932665479228),(1304,4624934140076169162931527503552660),(1305,819740899793092629),(1306,85772041625732),(1307,1153045214430208145),(1308,1819524075560099884),(1309,11275083816),(1310,139650795937950),(1311,66497856833787026402869393),(1312,1080990362929848399),(1313,3121509),(1314,14698602694),(1315,118210789040275),(1316,9150553435095270719608),(1318,77380550627779193681313948),(1319,17614360195764928077432756408097587204),(1320,292188005484523999757662027814),(1322,15385147566807594008612),(1323,15237582624166085443646),(1324,1153060607928934560),(1325,309521885785527021147976441885),(1326,886430054901723557306445971559),(1327,703177750965524787600768081940),(1328,4612194984564613259293),(1329,1153054010859184288),(1330,9445746390018416705693),(1331,1153045214363123869),(1332,3136225748696426758176),(1334,8523251547150365376687),(1335,16912425077),(1336,1080990362929848404),(1337,2150190453584401461496005454520357),(1338,8301827554674377605256),(1339,55314702657001202174312593),(1340,614081130122138649675026276472),(1341,4686022494353931821085),(1342,138551150108828),(1343,8449437547608159715461),(1344,140752588513313),(1345,1076461478293684399),(1346,626473526762809314453939830934),(1347,13208400242012121243686),(1348,13577375657532561612848),(1349,65894242622850079749456006),(1350,131951059410985),(1351,11843372712352746872892),(1352,828762948696850495),(1353,77075810226509984157679766),(1354,66497856797758229383905413),(1355,1080961229026295973),(1356,9371774752393350267028),(1357,14020097521899197399100),(1358,1071970524056510609),(1359,6494006103054195196039),(1360,10470203527),(1361,1008926177124515936),(1362,207262102978592),(1363,1135007172124975158),(1364,175930249420817),(1365,1135033560404377661),(1366,1130533264211607716),(1367,9445881479313325572255),(1368,125355601207437),(1369,14093884496544566927422),(1370,933445177628180501812059029557),(1371,140754603188414),(1373,968383331761438748),(1374,7261558255355645833790912528433215),(1376,6678428501746964791380),(1377,138003139313814),(1378,112713230590085),(1379,115463853326544816277217311),(1380,1441214007192395808),(1381,1121528264517058732),(1382,202317723689008),(1383,1022632168554671294810721402902),(1384,968373436358566035),(1385,14056914436754229215254),(1386,1396180759832092691),(1387,1040432131384615062),(1388,1080994217999442092),(1389,108203214751036998244818985),(1390,14430126287),(1391,15503909074),(1392,13208440776058035019846),(1393,886440029462144621684601004133),(1394,314470926191638325606050242591),(1395,1144034165945630846),(1396,14429905043),(1397,1616854392659845152),(1398,119860593524820),(1399,1013430876397346961),(1401,13134644792563942072388),(1402,631422264494694302494345109649),(1403,1711506404651393084),(1404,14020097521898996146236),(1405,1711436585662906427),(1406,9150553443342144798840),(1407,14093884496544902029359),(1408,9150431836806961201300),(1409,968389381894627487),(1410,11363649242107862130708),(1411,20771398479259925572409333558976823340),(1412,140204713058511),(1413,139653412757623),(1414,16710983782),(1415,13909417045359224873001),(1417,10469416981),(1418,170160791926433987053456107218453726994454),(1421,11437841578103627202598),(1422,13134604257418516668484),(1423,1441221708136013856),(1424,1387155418031472669),(1425,1441220604194979871),(1426,14093884491595489198127),(1427,1333121018260430853),(1428,1400645875143065617),(1429,1265537886321950728),(1430,7932955736241568268447),(1431,14429634631),(1433,14093884494345342009403),(1434,1148557009375469775),(1435,7261830582517509964676751480389638),(1436,38388006967746289648009247),(1437,2271899778577775274351287710793772),(1438,33854018585804027250196524),(1439,262470492332633250670230126598),(1440,1400645875143065608),(1441,981902380337037398),(1442,2287612460464636952584),(1443,14430126215),(1444,118211594346631),(1445,16643981409),(1446,11437445230550093045801),(1447,77078356169959117942071416),(1448,9150553435095270621214),(1449,8412652158497523302532),(1450,13208364209366676987945),(1451,31133566412661804285370376),(1452,68915560935102388437680260),(1453,13208332683068297371689),(1454,14428987415),(1455,38388006981251042021662752),(1456,31132127499066211769253919),(1457,2941239),(1458,968389380820680850),(1459,11437445230550092947487),(1460,13245293703768039637030),(1461,122408425186410819356295234),(1462,1720444884832075831),(1463,1932061833804546056),(1464,9408807852679108116639),(1465,1148557009912430780),(1466,140204713124030),(1467,13208422764408774385702),(1468,37783101313557161385992224),(1469,1130504673687797908),(1470,38388006967746293205024816),(1471,226503556464672),(1472,13208332681418425950249),(1473,14093884498194169970782),(1474,4624854909797813294788254985568404),(1475,17046683745),(1476,12214607926),(1477,15503909014),(1478,15301640289),(1479,15385147558008279416877),(1480,16107044961),(1481,9408807852679108141215),(1482,35665599345142918205931542),(1483,314474553079592963810383011860),(1484,15435874401),(1486,209460992016416),(1487,4612194984565083021341),(1488,31132127499066211769253910),(1489,72845455265533977341075596),(1490,1441184868859109393),(1491,287234733911821991750637264932),(1492,14362091606),(1493,1026920227353051177),(1494,963857187447693335),(1495,1333127614860410916),(1496,1396180759362289695),(1497,886463599936557923091402637390),(1498,4259615217133407037068699517697311712884391967),(1499,13208400238163494838351),(1500,140752589545632),(1501,38387674912839417496821815),(1502,139104932864184),(1503,140204444491960),(1504,52896666541324006669254792),(1505,6752265023136403062824),(1506,6678478045741919027240),(1507,69520245219352135872135336),(1508,77380661123576807749419170),(1509,15385327720139007500380),(1510,1657439569421647920),(1511,1035925232349929606),(1512,8449437547608159789189),(1513,13134604257418516668452),(1514,140753663434912),(1515,108206793631065828917829670),(1516,38388007003748697716809750),(1517,1396180210076278806),(1518,563012082606710825),(1519,1441182120549810207),(1520,140753663434972),(1521,139104395993308),(1522,123709823385745),(1523,123709823361169),(1524,123709823377553),(1525,12027664488512300064777),(1526,9335137992517052792977),(1527,991299),(1529,1153061708514320574),(1530,1031438677165801605),(1531,309519165997544756919495245870),(1532,131957436235919),(1533,9408979025201894645919),(1534,1153060607928557725),(1535,11806479219254102499369),(1536,1153045213557817489),(1537,2924853),(1538,1396185707164639263),(1539,1873523836016951304),(1540,1441185968370737169),(1541,1720444885033271351),(1542,17614319690372888063741565640026431525),(1543,140754602672239),(1544,136351858475049),(1545,16846086294),(1546,3800308532600855928854),(1547,4464643554372999430161),(1548,1153045213624918161),(1549,140754603188287),(1550,118211594215559),(1551,1396185707164639254),(1552,9445881521099331387598),(1553,1616862088905768998),(1554,11363757332347545362452),(1555,11363716796102272589844),(1556,16846086279),(1557,115466288296764196480933943),(1558,175926021685277),(1559,11363739317949035880468),(1560,123708816752797),(1561,140204712927422),(1562,175925887426591),(1563,77380144857966262831538351),(1564,1441221703773904944),(1565,15385107008019447037972),(1566,1013424279126270109),(1568,5172583969358076896419974768468118),(1569,950360688592978068),(1571,9335178533710127866013),(1572,4686017994052033830941),(1573,572023680914554911),(1574,175926021586975),(1575,175930383663135),(1576,1040435979809628329),(1577,1842030525804879918),(1578,30527664611779644701933609),(1579,2150190453584401461496005454520324),(1580,175928370511920),(1581,206716307161189),(1582,1711436585126027349),(1583,1153061709118103711),(1584,279808000370424893023302664236),(1585,130868175544350745624223752),(1586,440756830163169145189180882972),(1587,14020088509751603200059),(1588,11363649242107258052628),(1589,1387164214124453908),(1590,1711436585663037499),(1591,881482221023039862281955876905),(1592,9335079443514820132892),(1593,14362288214),(1594,8302030215556687446044),(1595,1121528813467394229),(1596,1035923583082487951),(1597,1139511872942481555),(1598,3991994022093203357795497823711395735712972804),(1599,487303957775049238010965080262159129452548),(1600,104465954168995),(1601,13208364209364596613161),(1602,1819512527802261548),(1605,9445881507353758130336),(1606,1914091971422289968),(1607,7637672709877039988872),(1608,59243416400319521383055493),(1609,1819512527668027438),(1610,756690507694317608),(1611,85771570913308),(1613,9445872513899338105005),(1614,1080962874132307989),(1615,860288145685758111),(1616,8264965591174996852832),(1617,115457101795695841719599151),(1618,9335137992517053178016),(1619,1657394489444892719),(1620,9150409306713055330424),(1621,1116978477548609557),(1622,55314223014629288371585052),(1623,1013422629388877957),(1625,9150598491985956544632),(1626,9150598490336890331256),(1627,77380144848943670346776751),(1628,14020088508101865996339),(1630,1072180900298019008480486547478),(1631,13208377720165357772847),(1632,1013431426018943123),(1633,1657386792527716400),(1634,1148555357825917087),(1635,1148557008704381135),(1636,911231467998003576728762228781),(1637,631424986754742942281195839638),(1638,74959267587872811111186552),(1639,9150598490336890830968),(1640,60150848751903525773131908),(1641,2535563671855448907461402672087084),(1642,6752310067929776644246),(1643,13577312605487772336145),(1644,1153061709319864381),(1645,111225344864158031410495525),(1646,9335169517714511872120),(1647,1657386792662171695),(1648,14093884491596093440031),(1650,136901412290614),(1651,136901278171188),(1652,38387195256953955764576297),(1653,131406069620886),(1654,314471832295513545044687839252),(1655,1013430876330262673),(1656,140752589652175),(1657,262463237855265752722788368388),(1658,2150098842696874520912291057254404),(1659,11363716799951167463444),(1660,1139536613564719249),(1661,855784546461073431),(1662,34155880916661280966942740),(1663,6936696433976968110220),(1664,267898183950916897260437397402610472706948136662351876),(1665,1387177408263913501),(1666,9408924968811890991249),(1667,136905372737696),(1668,206716575621238),(1669,586819246249995962348818792486),(1670,139654687866980),(1671,1387137825576951828),(1672,1130507972356915350),(1673,93091567993669817861308421),(1674,572025875844210717),(1675,14362632313),(1676,101167352012950),(1677,14093884496544902553647),(1678,7637807818416556523665),(1679,1139534415614607388),(1681,11807303344999421444116),(1682,16643981399),(1683,136349911539740),(1684,1139543211976663185),(1686,1396180759362314271),(1687,92368641335345),(1688,62870046294216368882516103),(1689,13577366650333441073200),(1690,18135842865286575351300104),(1691,105015575683230),(1692,1607818055877165076),(1693,10330361346455733698577),(1695,65894242622850078675615876),(1696,1459226208289464324),(1697,1441221702901375008),(1698,8892168410377017901201),(1699,123155772080161),(1700,1148554806526181472),(1701,9408979020254428274894),(1702,14056991010046415265854),(1703,945894393560890519292375187494),(1705,119861130412236),(1706,1071983719068778662),(1707,77078282306397989200248994),(1708,38387748731338709361197088),(1709,9297667975438481661993),(1710,38388006981251042021474335),(1711,38388006967746290587762729),(1712,1013431426018992285),(1713,1013422626771804305),(1714,572025880273862718),(1715,172881887584468717800025651669693069017118),(1716,38388006981251040142417949),(1717,4685981958111477760031),(1718,9445881515601102069966),(1719,172884213875458018691234231915361341915180),(1720,4686036006804967432262),(1721,96720264323766173787463697),(1723,9445746390017477173399),(1724,1153061708313059526),(1725,18777597042974118830713716060860137516),(1726,572025880273715260),(1727,12080611380),(1728,140752589152401),(1729,7933032305680295575697),(1730,8707854109071897763973),(1731,136351522136116),(1732,968375087236694163),(1733,72543150154257864512987270),(1734,86871887847452),(1735,4612231010611175489568),(1736,1080963426908545158),(1737,14362673192),(1738,16644751480),(1739,1148554809278128309),(1740,1441220602986995729),(1741,1148557008301211805),(1742,8301967182756440096913),(1743,14698602631),(1745,15301640279),(1746,15302574180),(1747,76472859940697968619978892),(1748,14020097521898996146268),(1749,4686022494356817502246),(1751,15435874391),(1752,15436791910)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752789,get4 s2752789 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752789 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc2c1b2c3cb10b9 0x218c493875105f6 0x34243c287610ece 0x15842af85350bba) (w 0xf2c5df88608797 0x684055884d10b6 0x14d420184d504d2 0x35fc10f88650b9e)) (q (w 0x21940558bbe8797 0x177468440ab843e 0x1d3c4c480ab10c2 0x35fc20183cb1a66) (w 0x144c42b87f904d2 0xa1c5ca40ab99ce 0x147c417421f85f6 0x2a0c5e340ab8156))) (q (q (w 0x100e13b8d448797 0x1ada23ac17d14c9 0x12345af44af8196 0x9845ce85408b4f) (w 0x1b12390c5cf0616 0x13e432446c58106 0x2ac6c344f988aa 0x10440f640ab90a2)) (q (w 0x1d3e19b86668823 0xaea1c5c6c10715 0xcec0e28b0f16ba 0x226a360c7690db2) (w 0x1d5e2f0833902d6 0x1ed23c9c3c31ad9 0x100620083c7878e 0x13aa3fcc0c70f91)))) (q (q (q (w 0x127c5a1482f87ea 0xf4c4f9484d8932 0xa1c1a182ea87a7 0x4c45d142878bfe) (w 0x4c6048817b02b6 0x266a175c56f0d69 0x328c59d43438cb6 0x247431a83f90d0a)) (q (w 0xfe42c38b3a8adf 0x247431a8367142a 0x19e449986e50ef6 0x27122c3c6c312ea) (w 0xdfa0dcc6790372 0x291c1d98a2900e6 0x33d21bfc3a10856 0xcf436645ff8512))) (q (q (w 0x142a19ec281160a 0x33419e450b838a 0xa040158b4c8d6b 0x59e0b3810c90a3) (w 0x142e14085e90a15 0x90a429c9730e09 0x8ec2b481c91032 0x67c4b3423b868a)) (q (w 0x8e452742438bc2 0xa042f0892f0582 0x1ed46758d788583 0x206601983b2868b) (w 0x1cc648485586f6 0x3e4078870490af 0x1d8e3b1899290b7 0x1012430c4a919e1))))) (q (q (q (q (w 0x118445d4863873a 0x225e23087ba90cb 0x226e2e683130ec5 0xf0e1dd83c310c1) (w 0x1eea430c45d18e5 0x1ed2450c7bd08ae 0x24060788a470d7a 0x3e46cf89390029)) (q (w 0x244e10c829c9217 0x24824b3c45d1179 0x304014499385ee 0x196408e40298542) (w 0x22a453087bc9337 0x30ea4d9c8c71072 0x27564f386e50b62 0x22d24f7c459106d))) (q (q (w 0x16c450a49f388b2 0x294e02888da9497 0x134a2d9c5f70b65 0x128c3154a65884e) (w 0xb7614c82dc94d7 0xa8255cc30b0d71 0x2f743e04a4b9496 0x1eec22c87bc957f)) (q (w 0x29b61a98a6c95e3 0x117c587cd5b1159 0x2c5e5d580aa9623 0xa0c17b833518a9) (w 0x1ca4493881e9633 0x4f240fc5350b9e 0x31467e4b3188da 0x255414e4b3b860a)))) (q (q (q (w 0x3a4a5c0cd1296 0x22b24aac4a10936 0x1f7a5a1c5d10b9e 0x289c45d4b5f88b2) (w 0x2e6e0b48cec944f 0x2b063dd80d31581 0x1c0a5cec2691a65 0x1aea381c07300de)) (q (w 0x249c4fb4ba38792 0x27de29a85cf0e52 0x2e5210fc331043d 0xcec5cb4bab8672) (w 0xcec19b856c972f 0xafc2ff82ba97e3 0x150a2ffc2b706e2 0x1d040fa825b18aa))) (q (q (w 0xf641fc86bb1372 0x7d6605863508d2 0x3c00a8019040d 0x7d450a4207893e) (w 0x1dec3c38a9b15ee 0xdc42f385f70372 0x174c1838281056e 0x14d441e41f58676)) (q (w 0x7d630681f484b7 0x26fa12dc25b13c9 0x103460645438c96 0x16742d6859109be) (w 0x26544ae896d118a 0x158c49987290ea2 0x1b9437485250aca 0xdc41b6863b0dc6)))))) (q (q (q (q (q (w 0xcec2f38269056e 0x2441ab815a881b 0xbcc4fc86fa86af 0x1bee068811506ae) (w 0xd5c09e808305e5 0x2554660837c8e83 0x25b66c283bc92bb 0x2a2a4cac0e91759)) (q (w 0x26e620f841305e2 0x2122545c00f1a7d 0x9a45164af7992a 0x302e18687bc975b) (w 0x2b405382250111 0x89600a882c8113 0x5840b7814515e1 0x39e07385fe905b))) (q (q (w 0x286a606c6ad164d 0x1eea50dc1e70a72 0x2bb429a84a1173e 0x89261dc473115a) (w 0x30fe2508cc10936 0x2992112c0190449 0x30041124a658302 0x31160c08a6514ce)) (q (w 0x2db2577c42715dd 0x16dc2d782bf0da6 0x2a2a369c33b0bce 0x158c5fb4c73802a) (w 0x12742528224990f 0x322617b89e0893b 0x231a64acb0f1169 0x2e5a64cc8b508b2)))) (q (q (q (w 0x1dec1094b97860e 0x25d433c85870dca 0xdc4491848908f2 0x179c18385d3056e) (w 0x3092109c33b0bee 0x161e2e98611134a 0x194c4af8bb9187d 0xfec6bb8cea92bf)) (q (w 0x29321fdcd4b047e 0x308432083bb07fa 0xb6c0554a4d8f26 0x24d649a8af885b7) (w 0x1fdc15084450c29 0x11162e98975124e 0x334c63083f71289 0x18546368c5d0912))) (q (q (w 0xf3463043f78a6a 0x279a57cc58b0b22 0x83c51c4c218bee 0x24a45e9858b0de2) (w 0x24cc39587511766 0x1dbc3ba8777176e 0x13542f18da9127e 0x17dc29a855d06be)) (q (w 0x1c3626a870c927f 0x14d44938cb90889 0x1e3c0eb8928888b 0x3bc22741d78682) (w 0x26a44a04cb18872 0x32e62ec848d0626 0xcb265dc65917f9 0x5bc64b432d8676))))) (q (q (q (q (w 0xa0419d89e0992f 0x14e40d1891e9983 0x1ed46c14ce384ca 0x2ebe0e28bae99cf) (w 0x29923a7c3310e9d 0xd440f04ced8942 0x1be414a82cd059e 0x100c01746f99786)) (q (w 0x20761df881c8807 0x2aa5e1c5090f25 0x72c257403d807a 0x29743e944af8392) (w 0x1da465e875e99e3 0x169a65ec5e70676 0x33d630687b315ee 0x33d267ec461106d))) (q (q (w 0x5962e887b302ca 0xecc04285130729 0x9640378181015e 0x29142418d2f05e2) (w 0x20e428c83a3108a 0x20fc22f84591076 0x34c23088470a12 0x5a419680ab178a)) (q (w 0x5941a385e701c6 0xe042644085906e 0x367c1d1805505e2 0xc1c177892e82cb) (w 0x17a40b28bc50156 0x1424329883f0a26 0x118422c88471072 0x117c41d80e31096)))) (q (q (q (w 0x2c52042c0850672 0x211441e81658a6a 0x20fc28c85130bd2 0x2bdc23088470a12) (w 0x38c0b480850f66 0x21619c860d0ba2 0x38c19c81651089 0x20da0b2c5cf02d2)) (q (w 0x142441f4085810a 0x212c422865f0aba 0x60c451824685df 0xcb6212834285e3) (w 0xd1e2b98c370c85 0x19d21c0c4450dc9 0x283405543a38ba6 0x57c096815c8ae7))) (q (q (w 0x2b742de8cc4825b 0xa4614880aa82bf 0xa20b5c16b1671 0x1d6441c853d096e) (w 0x307418385d313ce 0x2ac13f85c3037a 0x3cc1d482cd05a2 0x17dc4208833008a)) (q (w 0xa6241832f0aba 0xbd4022ca030155 0x20f429a893d1842 0x1f4c01486f90a26) (w 0x113a014c83f02d6 0x2ba407b86bd1372 0x12cc23984cb1072 0x24cc49388e31536))))))) (q (q (q (q (q (q (w 0x14f429d86e30dca 0xc1c2e989e706de 0x20cc01482d70156 0x1f4c2fb87f51082) (w 0x120c19f833502d6 0x2346c54029907e 0x36740ac815d1ac6 0x5bc0628d2282d7)) (q (w 0x12de4158aec8967 0x1eec2f6865f1889 0x347c5f246438c5a 0xa5a33ac12302fe) (w 0x26e46c240b98172 0x1af461f8705044a 0x6c49c895b089e 0xc7e18f80aa852f))) (q (q (w 0x2aa0d9c1b30155 0xab405541ad835a 0xac615880aa855b 0x2aa37cc9170155) (w 0xabc05548a39232 0xb5e16b80aa855f 0x2aa159c2b30155 0x24dc05542b5856a)) (q (w 0x245e48d80aa91c7 0x2aa069c0d30155 0x6c405540d181a2 0xb5616a80aa8363) (w 0x2aa146c28d0155 0xa3c05542a7854e 0xc6618c80aa851f 0x2aa0dac1b50155)))) (q (q (q (w 0xa6417141b7836e 0xb7e14c82de85c7 0x2aa154c2a90155 0xc8405543238646) (w 0x24664fa80aa8643 0x2aa48dca0b0155 0x25f405546738ce6 0x25f64fc80aa926f)) (q (w 0x2aa4dcc9c90155 0x281405549a7934e 0xc6e18d80aa9393 0x2aa4f3ca990155) (w 0x93405549f59526 0x27e653f80aa849b 0x2aa501cad10155 0x219c05547b98f72))) (q (q (w 0x281658080aa90cf 0x2aa1d4c3a90155 0x28c40554805900a 0x28365c280aa9417) (w 0x2aa518cb930155 0x270c05546578cae 0x29fe5e880aa9387 0x2aa155c2ab0155)) (q (w 0xa6406b4a9395ea 0x1abe35780aa81af 0x2aa459c8b30155 0x311c0554a85950a) (w 0x224e44980aa9533 0x2aa568cad70155 0x89c05542f385e6 0x2b5e14c8c9c844f))))) (q (q (q (q (w 0x2aa349c6930155 0x2d3c055496b92d6 0x5160a280aa95eb 0x2aa093c1270155) (w 0xa641014b0198f6 0xa6662880aa8407 0x2aa0f8c1f10155 0x2d640554b1598ee)) (q (w 0x2d3e6cb80aa9673 0x2aa1c9c3930155 0x364405549d993b2 0x2e166d380aa96b3) (w 0x2aa37ac6f50155 0x310c0554b7b96f6 0x2b0656080aa9727 0x2aa37dc6fb0155))) (q (q (w 0x20b405547418e82 0x22dc28488ae8157 0xcbc24b8868905b 0x5842de895d0c8a) (w 0x256c49c844f08a6 0x19544038be117aa 0x22bc2ee895d8b8e 0x14bc4a24bc5916e)) (q (w 0x2bb42a78393115a 0x16f4304855b1322 0x1914323875f0b76 0xb142f786fd17e6) (w 0xb8407880f90fce 0x201c0f18bc505c6 0x22dc2ee85c70caa 0x15745d9454f915e)))) (q (q (q (w 0xfe438d45bb89aa 0x25162fb8635123a 0x1d443af89330e31 0x3b438347198ece) (w 0x8c3514bc581e6 0x2f460648d128047 0x19ee0e4825f0cf5 0x22541728aff11a9)) (q (w 0x249c3b1869d0b16 0x35943b387510ec2 0x27c43af89331706 0x17dc2e385db0bde) (w 0x22562e6894e85cb 0xd6e00a800f06b5 0xbc246ac30d16f1 0x104c5dc83ff063a))) (q (q (w 0xfec11f82530776 0x287c178cc331a96 0xb1449c494f8036 0x32624f8cc331a96) (w 0x5bc0cf895704d2 0x62c4ab4b83860a 0x2e0c0b4826915e2 0x116406687df118e)) (q (w 0x3364194418b833e 0x2f4c0f583d50a66 0x1b9c39486a7101a 0x5a4134836d0dca) (w 0x62c3ee877f105a 0x67c2eb86030ca6 0x369460d851f1b26 0x14240f88c5f13e2)))))) (q (q (q (q (q (w 0x180c5de86530a26 0xca65af87dc8317 0xf56284899f1181 0x20b44cfc2691741) (w 0xce41ea84590efe 0x147c6c982dd0156 0x2ae19489951b4a 0x17a40e28b6916a9)) (q (w 0x20b422c88c087ab 0x8ac159827f07aa 0x208c1978b730ab6 0x2fec3228aaf0636) (w 0x364c6d282dd0156 0x147c32985090036 0xbc40288603177a 0x144c028818b129e))) (q (q (w 0x2ae00d85090ca6 0x8fc2bb8cdd0e89 0x2564101831a8457 0x1541d9839509ca) (w 0xeec1fd82470012 0xc746a583ff0826 0x8fc129801b0c9e 0x9c429042039866)) (q (w 0x2041d980a90722 0xd344bf818300e6 0x24e418e820310b6 0x2fe42098bb907fe) (w 0x94c1158d4b07f6 0x6c6ca8c33047e 0x2ae055890f0c9e 0x2352115cac9108d)))) (q (q (q (w 0x1e843c882478a6a 0xbc64ee8b9e84e3 0x2bcc3e081730f41 0x1a9433287290dd2) (w 0x1f0a18ec1c503da 0x1e22123c8df048e 0xbc43db427184e2 0x91c546806b063a)) (q (w 0x2b241d186e4848f 0x20346018d0285e3 0x239447887c9033e 0xc4c178431d908a) (w 0xe8a1fdcb13157e 0x32621ffc60d15ee 0x43434383ff07f6 0x18403980db10b6))) (q (q (w 0x92c12880a905a6 0x2c4c5fc863f0b02 0xfec57b825a8497 0xcbc162844f1932) (w 0x147c5a1824b0c8e 0x17d42df85bd03e2 0x11cc2848a4d177e 0x13440b083e70776)) (q (w 0x18345e184a9083e 0x104c47d424b8ca6 0xc7426d875c84b7 0x2a341fd81ef11ca) (w 0x25d439483ff0cca 0x18408686870d16 0x36c07983ab0766 0x16041288b2d06f2))))) (q (q (q (q (w 0xf8c0c183550c8e 0x12a412581610776 0x16fc26484d108e6 0x147c284860d149a) (w 0x7c45898bc304b6 0x14d44d9424b8ca6 0x22d218ec8bf118e 0x11641d5c8371876)) (q (w 0xc7426484a90776 0x2f0c12d851f0c1a 0x2dba18ec0ab0ca6 0x65c21086ab0886) (w 0xef403582470086 0x6c40480ef04e2 0xf8c239851f0a12 0x89412d84c907ce))) (q (q (w 0x194c5e1860d0786 0xce43d6424781b6 0x2b241b68a2d154e 0x1f021ddc2690c1a) (w 0x249c50e8613061a 0x11cc12383bb0dca 0x194c5e1825b0992 0x1ac33e807a848f)) (q (w 0x43409587e9190a 0x1a3c34a87290576 0x13bc39e87350db2 0x17a40e2830d14b6) (w 0x23e443c87c909aa 0x91c3fc88e511e2 0x96c26484730a12 0x18341e182250792)))) (q (q (q (w 0x91e06d86531786 0x1f4c0b9880904e1 0x17a43bd81650dd6 0x20f43d98831143a) (w 0x91c57b883f108a 0x113c1cb83b10756 0x17d46148473089a 0xf0c52684c90b7a)) (q (w 0x14245a1860d063a 0x194c5e1825b0a3e 0x13420b2c0ab0496 0x2f0c12d816502c2) (w 0x29cc0f641658ca6 0x1ac4a585890542 0x237c3d089750d4e 0x1b94373888d11c2))) (q (q (w 0x3341838ac917ba 0x67c0358d34848f 0x2a3412388e50f4a 0x64a123c0cd060e) (w 0x211441e87910702 0x20da123c307048e 0x2d0c3068247192a 0x1ac19c8b44848f)) (q (w 0x1e6c3ee8a8d038a 0x9c641b882d10d6 0x2bcc5ce8c5d1af5 0xc761b88ce513ba) (w 0x2bcc5ad81a106c9 0xcdc3f1853509aa 0x2b3417d831d04c6 0x1ba43aa8aa91592)))))))) (q (q (q (q (q (q (q (w 0x1ca449389251322 0x1a9435186650d5a 0x1ac1b881ed168a 0x1d5434080a086cb) (w 0x1a1418e840b0116 0x2f4c62e83850336 0xdc4394892715e6 0x2864ee887519ca)) (q (w 0x278c061c0c30219 0x1b943438aa901ba 0x1ac1b883330142 0x27740d088750382) (w 0x3760e28ce509aa 0x1b944938c6d0141 0x27743eb80dd06da 0x1ac1b281c50382))) (q (q (w 0x1e5430d878a8143 0x30c27f40a18142 0x249c353868918da 0xdb451086e50dce) (w 0x30e035833901c6 0x21cc3d187e50a6a 0x142405088ed11be 0x2d0413140a186e2)) (q (w 0x1fac3d281c500d6 0x2a3405088f110f2 0x27ac66940a18a12 0x162c2d885a30abe) (w 0x249449387511762 0x72437186e50dd2 0x38c10f8a2106da 0x34bc29a85e90672)))) (q (q (q (w 0x211441e88310fa6 0x9c40508841107e 0x5f41238b4f06e2 0x5944af81610302) (w 0x2ac5a185090a3e 0x1e9c06187ec8143 0x227447e818102fa 0x211c53087cb04d2)) (q (w 0xfcc2b640c38a6a 0x31b43e38b9d10ba 0x1ba449386a70ea2 0x37629a86e50dce) (w 0x11cc0cb8a550d0d 0x32c50582b5021a 0xdb419382f50572 0x6fc0e180dd0456))) (q (q (w 0x9a444e88fd038a 0x211c53087cb17ba 0x32e47380c30a6a 0x282c15a84731795) (w 0x2de421f87f681bb 0x2f7406e82f502cb 0x14d44238a610f96 0x65c15a424791ce)) (q (w 0x1a9411581e905ea 0x91c42382690dca 0x91e473884717ba 0x14d406e82f5103d) (w 0xc2c1f98bf084e3 0xdb45ce885d05f6 0x9c4372874d0456 0x91c0e280cb03ce))))) (q (q (q (q (w 0x18b443d82e10186 0x1f2c5ee826911fa 0x239c29a884714c2 0x15b427485208187) (w 0xbec185824107e6 0x8ac1b68b9d10ba 0x23f431686e50e9a 0x239c29a884704d2)) (q (w 0x32e05580a11212 0x9041f985eb0d09 0x8ae29a8b9d10ba 0x334c342838513ed) (w 0x90629a892718ba 0x8e40f481971409 0x7a6484884704d2 0x1e9c035808b013d))) (q (q (w 0xed4659807d17ce 0x1adc120867d07da 0x1a0459381e903ee 0x18b411587550d5a) (w 0x2f74134889d11fa 0xadc4238a610f96 0x2d0c63687290186 0x22dc065892718ba)) (q (w 0xbd448488e70a6a 0x22e05580a10616 0x1ac411e87090821 0x21741f985eb0482) (w 0x1ba43538751173a 0xc2c045836d0dce 0x9a444e88fd097e 0x2d0c6368729108e)))) (q (q (q (w 0x22dc065892718ba 0x28448488e70a6a 0x22dc06581650156 0x211c05588e70a6a) (w 0xbca045c0a11212 0x185204fc97d147e 0x249c29a87f7087e 0x1fc6548a768187)) (q (w 0x32e04f814703f2 0x24c05380731951 0x32c61f81331a3a 0x1d0406e82e106aa) (w 0x2f7400d80c305ea 0x14d44238a610f96 0x22dc055890911ce 0x10ac0b487ed02c2))) (q (q (w 0x28404581770f4e 0x1fc03980a68187 0x24c54e839f113e 0x1ff44a3896c814f) (w 0x7e41ab85570232 0x156c0538cb3013e 0x10ac061874d173a 0x5dc3f687a70df6)) (q (w 0x1f2c045816102d2 0x6c4238bdd14c2 0x239c29a860d116e 0x22e05580a11212) (w 0x1c1204fc96b0531 0xb2c48b80bb00b2 0x25ac14682d51166 0x27540c940598036)))))) (q (q (q (q (q (w 0x29e183817704da 0x169415089a507ed 0x1cd414f81a30b62 0x2ae18384450e9a) (w 0x1a8408680470621 0x6942d586b3009a 0x1dec33c82a11242 0x97c0558587142a)) (q (w 0x1354066853506de 0x1a1c372829f0346 0x11e18384450e6a 0x2ae14783190565) (w 0x98a05dca0310a5 0x26dc3c940c392c6 0x32e2688bd504b6 0x32cc5338ccf09a5))) (q (q (w 0x16945bb40dd9772 0x4ce17d8ab88233 0x14344c781df0c91 0x11342de84530aee) (w 0x13dc32441658742 0x11342de845303be 0xd5c4be41a38742 0x1a6c50c41a58e82)) (q (w 0x277a0efc5350a7a 0x290c30b41e9838a 0x184a0fbc5cf163a 0x292a11cc30d0ba2) (w 0x8f62e98975124e 0x1142123c1631129 0x2d1c07d86bd078e 0xe8c3b040fb95ba)))) (q (q (q (w 0x31418982718bde 0xa7e1cd8b80851f 0x1ed215cc5f71769 0x30b2170c499093e) (w 0x20da188c7bb092e 0x22bc28e85ef0d82 0x114c07b886b0a0e 0x22ec05f85c70bb6)) (q (w 0x196c32a849b1172 0x341c26884cb116e 0xc66214880702fa 0x1e6c45d86551831) (w 0x363c2f782670d82 0x22dc45788a70bc2 0x10a428c85070a22 0xc6424b860d106e))) (q (q (w 0xc7618c87bb02de 0x22bc03582671315 0x2c24283879b1176 0xd0c2688aed02fe) (w 0xc7445c865b023a 0xc643dd842902de 0x2fa43cd431d906e 0xc9e6be8d9908e6)) (q (w 0x25743b488bb0dd6 0x125c2e385dd0bde 0xd0c28c88b9116e 0x1af41d087b5115e) (w 0xc7443580f708a6 0x1eec2148807106e 0x11f46b3431d8632 0x35f46b288ef0687))))) (q (q (q (q (w 0xd5c2478d7c86af 0xc645384357861a 0x22041ab87bb09d2 0x52422484bf1162) (w 0x20aa1abc33b1aca 0x454382436582fa 0xaf42da8b808703 0x1da43af86d91322)) (q (w 0x195430384b6857b 0x170c14880fa873f 0x22bc0e28bd881f7 0x38c28e88370a0e) (w 0x118c45542918fba 0x21841abc3570757 0xed627e88ae8763 0xed458b831d1155))) (q (q (w 0x161441b83b103ea 0x22aa0fac8610892 0x1bac18888610632 0x118c2e385ef0ed2) (w 0x324218cc5e10676 0x106c0d88071006a 0x30fc37e8ac10126 0x305c3cd864300be)) (q (w 0x5f45018319116a 0x22ac37583110246 0x17bc2318769156a 0x171c30685e11102) (w 0xd6457833b10c2 0x275c45584730c85 0x305c29a8b170f36 0x22d42f78b0f0602)))) (q (q (q (w 0x22c401a883703ea 0x171c30685e11102 0x22b419d88610892 0x17e2398be6806b) (w 0x21a43cd89d7092e 0xa4445a87570a6a 0x1f740b484631156 0x171c2f088ad006a)) (q (w 0xd645785010676 0xa442748a711ac9 0xd41ab833b006a 0x474112403590c2) (w 0x135a0facbb914b2 0x17a415e42918b82 0x303c64142bd838a 0x1d7c15e8991065e))) (q (q (w 0xc4645087ca857b 0x134a18ccb31028d 0xc5a18eca6319ba 0x1b641b48c1f05ce) (w 0xb9e19d85e70dd6 0x179c5ca85b114f5 0xcec2c943178676 0x1ef453588ca86af)) (q (w 0xec617a8305060e 0x27441978ab71199 0x2c843618925169a 0x23040e286590502) (w 0x353450a43b58a12 0xb3c168828d065e 0x17dc1af8a87037a 0xeee29a85e30aba))))))) (q (q (q (q (q (q (w 0x4621e3c9351251 0x217c1f3c5b11846 0x217c39c811887e7 0xcec4e8855d0daa) (w 0xfee0e28daa87ef 0x396072899510d9 0x164202dc05b00b9 0x1404479405d8cc2)) (q (w 0x36469b8aca87ff 0x6cc502440b96e6 0x19545f9441192fa 0x10fe6b98790883f) (w 0xaca221c1b30565 0x173461341b5836a 0x114632e8be0888b 0x266c25bc25b0991))) (q (q (w 0x144c42344d78cb2 0x1f4c6978c4e89cb 0x732277c17d0302 0xbdc67b404f809e) (w 0x13f651d883a89ef 0x211a27fc45f1075 0x123411c455788c2 0x160667e88468473)) (q (w 0x9941a785f5120d 0x83610689eb0a7a 0x51a2c3c33f1649 0x27122c8c07f01a6) (w 0xbd4517420f841e 0x17d432c8627099a 0x178c49486351092 0x24cc3aa86eb0aba)))) (q (q (q (w 0x33c435f45938e96 0x26442c9832f0682 0x15742f1862d0e96 0x16b437b8bb28b27) (w 0x178c59986350d06 0x2bfc11981188bd7 0x33f427242338bc6 0x9b40bb802889cb)) (q (w 0x341c5f388450f22 0x6dc15940298a12 0x273c025892e8c2f 0x16a62ae85a88097) (w 0x186e41b85190aad 0x15c63da85711af1 0x17b44af81370115 0x139461f81650a42))) (q (q (w 0x194c2ab463f8c36 0x20dc31f84c90c87 0x26dc32187928c7f 0x186c41b863f04b6) (w 0x155a27fc83709fe 0x2be231fc83f0a12 0x20cc284883f0b26 0x31b45f38d2f0aae)) (q (w 0x17546d489eb18ba 0x14d451d883b106e 0x186c42284e5107a 0x164e27f884b0bee) (w 0xbbc5b680291061 0x13bc23084cd108e 0x1dec3b786eb1266 0x186c42288370b26))))) (q (q (q (q (w 0x21242fb8a3b1076 0x18fa014c4ff1096 0x21240148473127e 0x139441e85d51082) (w 0x186c4228449106e 0x135a014c4ff1096 0x20ec01484a30c36 0xa641b85571476)) (q (w 0xbbe32d83230c55 0x12da014c0291b25 0x194c09b84d79786 0x212a277c0a112be) (w 0x2104246893f0496 0x20dc272883d0baa 0x20fc4f780290f66 0x2782125c8450a12))) (q (q (w 0x1e3c1a086e30c3a 0xb8422980f70fa6 0x15742f183050992 0x266c42582d704b6) (w 0x21240c58bbd0cb2 0x20f42ea87f50496 0x142441f85ed09ca 0x16e44f78839108a)) (q (w 0xa43d9816f106e 0x32fc37883088497 0x36c1d783170b76 0xb84103845307da) (w 0x17a40b784d50992 0x19644cd825b0aba 0x21044258cf51092 0x139441e85d50fea)))) (q (q (q (w 0x2114284883f106e 0x1ecc0b789ef1072 0xc2612588310052 0x1dec40486eb087d) (w 0x14d404286150fa6 0x80c4248af7091a 0x92c41883090142 0x1ecc272883d106e)) (q (w 0x14244f788390052 0x150a014c8450bda 0x192c3c9897b094e 0xa427e40858a12) (w 0x16dc2d78cb88053 0x92e3bc870f088e 0xa62c085190051 0xc263278315096d))) (q (q (w 0x25da103c499040d 0x29645734317893e 0x13c21f6c11d1772 0x8bc570443f96ba) (w 0x129e4bf8ab6845f 0x12de3128ad90c4d 0x76607c81d919a9 0x264449981191565)) (q (w 0x2fc22944e58aba 0x13ac12f804e89e3 0x17e411444fd89da 0x13fe2e3878c8453) (w 0x155e14080c50889 0xeba2c0c4e50d45 0x4644e589e90202 0x13941fd86e30d46)))))) (q (q (q (q (q (w 0x17a446382690aba 0x78c19d85091182 0x164e28d80288233 0x2ea445e85190315) (w 0x144c45f418b8bda 0x186e06689830b73 0xec429988350b71 0x62c466855d0c36)) (q (w 0x9a428488c1019a 0x19640148519118e 0x62e4548ba9117a 0x2ea445e865903e1) (w 0x2994112418b8316 0x128c4b78513103a 0x5dc0b7879d0f7a 0x22f432c818b02c2))) (q (q (w 0x150a0c5c5191752 0x71408c88cd1016 0xa428c85091182 0x2ada1d8c18b10da) (w 0x19042be831b0816 0x46446686030c96 0x146428488c1038a 0x22a41da880b109a)) (q (w 0x21b41d884a30f7a 0x1712205c0290316 0x9fc045843b8876 0x49c45f819507aa) (w 0x1904197855b0816 0x22a43de8ab7076a 0x202c5e183b10946 0x233432586030bda)))) (q (q (q (w 0x142446081c50232 0x62c43680290a32 0x1c9c4d889fe824f 0x180c46388bf162e) (w 0x71408c88cd0c96 0xa428c85091182 0x49c45e818b10da 0x18d208cc51f0a26)) (q (w 0x15c0964127854a 0x62e067824a825b 0x92e2cc855b110d 0x2e02152c4150765) (w 0x145401443b196c6 0xf562e788e6876b 0xa7a205c1ad0d5d 0x1ae214fc4d516b6))) (q (q (w 0xda41b7833504c2 0x333219acd4318a6 0x10560ae8159011a 0x151a2ccc3f91679) (w 0x142446045c5879e 0xb2c0e8897c8c37 0x187616a828d1902 0x78231fc9331289)) (q (w 0x7ec0ae81f9011a 0x29f45e3464186aa 0xc62321c28d007a 0x7f418f808319fe) (w 0x22cc0488c7883fb 0x1eb4632835502ba 0x58414682b7192e 0xc660b781690c5a))))) (q (q (q (q (w 0x1ab40f6806114e9 0x17bc3f5876904d2 0x191c3f786550b8e 0x15cc3f685dd047e) (w 0x2f3c1a9824f04a2 0x1f9401481bd03c2 0x2d62330c28d1882 0x1f7a34dc147086a)) (q (w 0xd6c3ee84571272 0x20c34d849b0942 0xb5c4bf87ed063e 0x58433082cf05a6) (w 0xc6462087d11332 0xda1adc169051a 0x4f420d808f00de 0x126c250846d002a))) (q (q (w 0xde041831f0022 0x1fb422b8b470fbd 0x10d43c9846f0ca6 0xdc0a187dd0242) (w 0x25fc1a6831f0106 0x441468c410fa2 0x115c30f87de806f 0xb4c2b987ed0fba)) (q (w 0x31044cc835b006e 0xc640b48161051a 0x1be406887da806f 0xb3c4fa896b03a6) (w 0xb5445989531a32 0x5a41468319006e 0x23e4b388d8806f 0xde42b988b30c82)))) (q (q (q (w 0x203c3cf87e106aa 0x58414680370f7e 0x5bc0b4817902ee 0x24403980a4806f) (w 0x1fc0798bcf03c2 0x25f422140a59942 0xb5c047412185e6 0xd5414680a50596)) (q (w 0x187448b40a581ee 0x32841aa80a505aa 0x2963df879f0fc2 0xb2c0e8840b05e5) (w 0xa3416a861d1902 0xb5c53c431986aa 0xe7c1e58a9308ae 0x341421686471ac2))) (q (q (w 0x1c143838655083e 0xc641aa828d0e8e 0xd94282800e86b7 0x3a1b2c655083e) (w 0x15f4090439f875a 0x34c0068647073e 0x95c0a9827a8243 0x6dc1798a0d0132)) (q (w 0x3415981b30066 0x4d4677439f81a6 0x26412b888304f6 0x3431e839f12fa) (w 0x331420882f28133 0x484069800d0132 0x2660b0836508e2 0x1e743d384570f35))))))))) (q (q (q (q (q (q (q (q (w 0xe3c02180730243 0x255404381470552 0xb5c1638099001e 0x11c40698319051a) (w 0x3cc076835b06ca 0x5bc01b80a501ee 0x5840bb817902d2 0x54c090408786aa)) (q (w 0x93c329815b0f72 0xf2c5e38a7f0c8e 0xd6c06980870596 0x3dc07980ed0632) (w 0xdc052828d06aa 0x5dc0bc816902de 0x2d3c3f6408782c2 0x2663ef87dd08ae))) (q (q (w 0x25604a857d10c5 0x16412a8279005d 0x25f4354813d0c92 0x25544e0841f012a) (w 0x7f44bf8be70936 0x3e43ed80d300fe 0x26643e8809901e2 0x5bc01b80a5010e)) (q (w 0x5840bb817902d2 0x1ef45a78d2680b3 0x29402c87ad01ee 0x5e40b4816f006e) (w 0xc4201bc16102ee 0x16601b850902de 0x1dc411884110415 0x31b4661855b0ada)))) (q (q (q (w 0x9a43168535173a 0x1db4456820d0052 0x1d843b389270ea2 0x13a422b85df1a12) (w 0xa4284801b0a02 0x1c5c1758b590532 0x1404045828d06aa 0x1c5c1758b590532)) (q (w 0x22d2043c28d06aa 0x22e284890908ae 0x142404388a707a9 0xbac04589c70a02) (w 0x54a043c9c71446 0x21c3ce81a500e6 0x1c1402c8b5902ee 0x3dc07682eb0036))) (q (q (w 0x58414683550e2e 0x11743ef4059806e 0xdc28481690fda 0x5bc6c6408780b2) (w 0x269c26282488117 0x2f244be86551416 0x27c280828d14da 0x182c324409580fe)) (q (w 0x4f44aa846d0aee 0x89204cc07f0b22 0x18246ab8655074a 0x25f42bc86490c8e) (w 0x25fc04a82c70132 0x2664069813f03fa 0x22c0b487d10fb6 0x16404380f101f2))))) (q (q (q (q (w 0x1f8202cc03702c2 0x3dc043c17902d2 0x14240bc808e812b 0x16601b8059012a) (w 0x1f2a047c1791a8d 0x142404cc16f112e 0x110c382409f806e 0x19ac4be8b59022a)) (q (w 0xde40c882eb02b2 0xa341aa871703b6 0x115c0d187de814b 0x45628487ed0fba) (w 0x115c1ca837f0fbd 0x128423687dd0016 0x1fb43e8813d028e 0x1f7a09ac5010a12))) (q (q (w 0x2d643ee845712b6 0x25fc4be8083026a 0x454169834d06a6 0x1f444cc8ad1051a) (w 0x16405285090fda 0x141c01b816902c2 0x215a052c09f006e 0x34c2c881b307c6)) (q (w 0x20c55188e30e3e 0x5dc0bc879f1a3a 0x1d240c882f312fa 0xd5438b81db06f2) (w 0xa3404f80a5010e 0xde01b805902c2 0x5a402cc4610fb9 0x269c0a9813c813f)))) (q (q (q (w 0x14c69840a580fe 0x1be46688452822b 0x280c68c88a3193e 0xa3404f886101ee) (w 0x4d60bc879e813f 0x2a7a09ec4611155 0x20c38f891b0b06 0xd2c06980d112fa)) (q (w 0x279c167824d193e 0xa3440788d90ae6 0x27c01b816102f2 0x4fe0bb8135010e) (w 0x25f40198bc10595 0xabc158807f193e 0x203c65080d31392 0x5dc09a813f02f2))) (q (q (w 0x4d60b0828d010e 0x24409fc42b005d 0x54e28c8704828f 0x3cc12281471952) (w 0xa341a882cb01da 0x29606980a4828f 0xf141de83c11aa5 0x3cc07b897d014a)) (q (w 0x146441240a581da 0x2960a380a50036 0x1fb20a3c1690fa1 0x3e4194415982d2) (w 0x5a402286930fb6 0x58409a80a502b2 0x14543f1415b813e 0x1f9428d87eb078e)))))) (q (q (q (q (q (w 0x14643f541918a12 0xcbc0c880291abe 0x14243f280370fe2 0x2dc2898b388323) (w 0x93c09f828d0fb6 0xea4165861d048a 0x25f419180510322 0xa340b4815b05ea)) (q (w 0x4d40528159028e 0x1e92052c09f02c2 0xb2c0de87590a32 0x1e840288c9f05ea) (w 0x27e449b86f9007a 0x1d1c3d1800d01a6 0x1eac07980ed0a12 0x2940bb89990f4e))) (q (q (w 0x4d404f8037051a 0x195c22c879c814b 0x34c068879b0e8e 0xdc0bb87a713ce) (w 0x29d205bc0a5013e 0x14c02b81d3152e 0x34406981610e0a 0x45202bc97d1236)) (q (w 0x143c0f088051562 0x246c02b842d0a36 0x3464167824d12fa 0x584146850913ce) (w 0x2dc0528135006e 0x1be4349889e80af 0x20941a88c9f12fa 0x88415641159146)))) (q (q (q (w 0x25f44e1806d142e 0x32d44518351193e 0x454004808d130e 0x5a402b87ed104a) (w 0x27c09a80a5016e 0x1f2a02bc161051a 0x47c0ab406d82de 0x4604680f30022)) (q (w 0xefc0448053059d 0x3cc004828d0022 0x58464b842b011a 0x228c02b808b011e) (w 0x2602b808b01e6 0x4602b816f112d 0xc4057842d0f91 0x89c1118d5f0102))) (q (q (w 0xbd453e832f193e 0x1ec4146803d0c86 0x782018c0290f86 0x14e14682cf049a) (w 0x32b4284803100a1 0x2ef428f850900a6 0x1b40b78c970f9a 0x22c04780090022)) (q (w 0x2601b816100ae 0x4600482d70131 0xc6251854d05dd 0x14e00482c51825) (w 0x209c2aa89390449 0xb14018832300a6 0x14e00889650012 0xb5c02988611b29))))) (q (q (q (q (w 0x118445a40538012 0x3cc09682d280af 0xa340a2808996b2 0x2244ec408b8062) (w 0xa3401880530116 0x4400482d502c2 0x365423086748063 0xe41c040538242)) (q (w 0x2d645c28a050282 0x19aa044c4a30646 0x224079805303b2 0xdf45814053851a) (w 0x3c6a98019002a 0x32942de86050a96 0xc40298a9905de 0x2416b82d502c2))) (q (q (w 0xc600884a302ee 0x4c00d8d290e8d 0x440188017001a 0x2a2c227401b82ee) (w 0x25cc49c8c310d7a 0x440b080f71406 0x29dc18f85908063 0x14e6ce8cb3082a)) (q (w 0x10740aa8cb30285 0x25f404182770d8a 0x20e2168351193e 0x20c2c88ca900a5) (w 0x10b4098897c80a7 0x32a408b84028113 0x10b46598d9d0126 0x1e9c041808900a6)))) (q (q (q (w 0xb5c008817710c2 0x14e01881610012 0xc40298d171049 0x1332018c00905ae) (w 0x440b08c01187e 0x6c01880370cbe 0x1e82008c00905ae 0x157429a87a30a02)) (q (w 0x1d44540879710ba 0x171c2ed85ef0ece 0x1e9c3d287ab0f52 0x6c018865f0022) (w 0xb5401482d7006e 0x2362008c1770012 0x2416b801108c2 0x5e400888ab02f2))) (q (q (w 0xb5c23081588023 0x5a43ee80110012 0x1643f640098022 0x4200dc2d70023) (w 0x463f7801b177a 0x6e2248513162d 0x6c018c51f0051 0x443f084630fda)) (q (w 0x2ef422d87e08023 0x1f7c22e87ed05ae 0xc5a008c7ef0022 0x180c1f2401b8cb6) (w 0x227c23086fc806f 0x1322029c7050a32 0x147401440598caa 0x22600c8c728107))))))) (q (q (q (q (q (q (w 0x14a045c42904b5 0x194c5e1408f802e 0x27e07b8bc48133 0x218a01dc5e70075) (w 0x5c48040a58826 0x2de2508aee802f 0x792079c5d10451 0x173c2a041158bc6)) (q (w 0x47e2ee8784822f 0x12a090c6550fcd 0x2f540fa404b8bc2 0x4c60b48bde825b) (w 0x275a09ac5e7075d 0x176c44d413f8bb6 0x50e2ed87628283 0x8ca0a2c5d719c5))) (q (q (w 0x15946434147846e 0x55e183823c82ab 0xc020adc52303bd 0x179c56341918bb6) (w 0x2862f680a08347 0x8ea04bc097074d 0xc4c0c541a58bc6 0x6ce2ae8ae48317)) (q (w 0xa20ecc2750051 0x6b401441af835e 0x76e2818028835b 0xa20efc5170051) (w 0xb6401441e58a1a 0x1de03b802883eb 0xa2038c0710051 0xb5401441b18362)))) (q (q (q (w 0x7460e8802883fb 0xa20eac1d50051 0x74c014407580ea 0x83616d802883a7) (w 0x782014c1f30051 0x78c0dd41e183c6 0x7ce0f185208377 0xb72110c1e305c5)) (q (w 0x178c15c41e383c6 0x8a62ed824a844f 0x1c12119c5230add 0x54c44f42378106) (w 0x8ee57f826e82a7 0x2040ec8071015d 0x2dec66282f280e3 0x297a11ec0d30df2))) (q (q (w 0x23f2122c7cb1956 0x1340864249961a 0xcec2f382be8497 0x31a41c586b2849f) (w 0x2340f042558b12 0xfa401c84e6811b 0x30414282a28073 0x2f608d80bc84af)) (q (w 0x236208dc339098d 0x233a12dc13d0062 0x2344285826f8a26 0x2dec32442758a12) (w 0xce43f0897316b2 0x30544684279865e 0x146446b82690a12 0x96c09e88d901b6))))) (q (q (q (q (w 0xa7c03281ec84f7 0x90437886a50e6a 0x29440cd855f190a 0x17a426a8535174e) (w 0xcc419b8269038a 0x22ac46d826f0ba2 0x235c13d832f16ea 0x112446988890a32)) (q (w 0x4f446c850911a2 0x2f7446b427b84b6 0x274c14cc8db0a32 0x235a14fc513119e) (w 0x2dd414c42a98a32 0x7c4467829f058a 0x33445542998a26 0x65c40f86e4855b))) (q (q (w 0x2d6417a82b11592 0x233c5ee828d008a 0x236c46b85f10a26 0x25414c864b0ca2) (w 0x21bc07880f902a6 0x4f446c825b04f6 0x93451481e084b7 0xc42848bdd0dea)) (q (w 0x144c467865111ae 0xc213dc9d311b6 0x9ee13d81f1053e 0x21e3f0808716c1) (w 0x25cc5ac8b93089d 0x65c2ad8279010e 0x2f740e28ba714a2 0x235c29a803104d2)))) (q (q (q (w 0x173c26a85f30ca2 0x274c46d8513119e 0x234413d886f0bd2 0xc9425340878a12) (w 0x424298427992b2 0x1ab433c81ef04ae 0x28ac39881c70382 0x9e429981a117a6)) (q (w 0x67c2eb8bdd14a6 0x222428988cf09aa 0x142446888d3101e 0x17c4134813d11b2) (w 0x236412d808703c6 0x4f446c82a9027a 0x6861918b728213 0xcbc13ccc131995))) (q (q (w 0x2b2443b87e102c2 0x199449286e904c6 0x142446881c50d46 0x1d3c5d0427b91ae) (w 0x6ac082810b0d32 0x7145d781ed0042 0xe4c3da41ab84d2 0x113c22981530b82)) (q (w 0x98c3f089731406 0x233c0d586a3124a 0x68446d85350a7a 0x1af4469880f0a66) (w 0x21bc0e2851911ae 0x96c043810905ae 0x4f446c850911a2 0x1ed462e8ba282a7)))))) (q (q (q (q (q (w 0x158435b84531156 0xbec185858b1986 0x1ab413d89270eaa 0x234c40788890d4a) (w 0x9a428488d10d7a 0x5ec13c41a191ae 0x2e8419783390fc2 0x1ac082810b0f3e)) (q (w 0x21bc0e281a103da 0x9a428488d105ae 0x21c084851911ae 0x54c09e88d904b6) (w 0x3641a2849c810f 0x294c191864b129a 0x203c0848519010e 0x96c35e813d11b2))) (q (q (w 0x289409e88d90062 0x3663728ac8810f 0x1922082c5cd04e1 0x2e042ad85b51636) (w 0x17a449289911906 0x66c57c4109838a 0x207c5cf8c670bf2 0x9a42e785351036)) (q (w 0x1ba43a886e5124e 0x54e186816f1592 0x144c6a488cf0062 0x235c28488d11112) (w 0x203c042417b8a32 0x1b9c35381aa8343 0xc3456487ff02a6 0x68446d85d1091a)))) (q (q (q (w 0x5ec16b820d10de 0x222428c88d702de 0x234404387bf11a6 0x22ac23088d90a12) (w 0x200c04288da82f7 0x1efc455880f04d2 0x21628c803111ae 0x212023cbdd008d)) (q (w 0x23640bd87bf02de 0x21604388ab08c2 0x25cc22980ef0e3d 0x3be29a8140810f) (w 0x26444cb81bd17ad 0x2cbc52b41418aba 0x68618685a682f7 0x2dfa0d5c0db049d))) (q (q (w 0x3dc2b98141065e 0x50616b80090bc6 0x6cc13487e1144a 0xc428c88cf11ae) (w 0x21446e88890a26 0xaa2106c50911a2 0x234404288dd06ae 0x834437826f0a12)) (q (w 0x4f446c425b8062 0x22aa12dc25b04e3 0x21446e833b14d2 0x25a213cc25b0502) (w 0x74043844f0872 0x2b5450487e101b6 0x203c4448d2d183e 0x237419d85e711a6))))) (q (q (q (q (w 0x234412d8281010a 0x9a401840878a12 0x21c49286e31396 0xbdc28c88d70cf6) (w 0x21446e82790606 0x1424468825b0502 0x9d4018408791b2 0x96c46c80870206)) (q (w 0x11c1374087827a 0x174c469888911ae 0x1424468825b11b6 0x4f446c88ab0a32) (w 0x9d628c82708207 0x6cc22980f70fc1 0x203c44487b50062 0x21c437808511ba))) (q (q (w 0x261213cc50911a2 0xdb43f0832f01ee 0x1d2c3758991189e 0x1e7c136858f0eaa) (w 0x15742f184070846 0x9d446b808511ba 0x236428488d109aa 0x21c43788ab08c2)) (q (w 0x17c44cb427b919e 0x1cd407b84a512e2 0x2b843f087bf037a 0x6cc1348b3b0e66) (w 0x9ec1d98031072e 0x178c12d80cd1112 0x234404288dd0aba 0x22ac23088d90a12)))) (q (q (q (w 0x235c467808710de 0x2b8213dc10304ea 0xc41cb8b05031a 0x1b1c3cb418d8766) (w 0x9fc0c68407160a 0x33413d82790e26 0x23742ae819504b6 0x233c28488d1010a)) (q (w 0x2364018827511ae 0x40e08188ab08c2 0x1b343988c0d18ad 0x1ccc0818383101a) (w 0x15740a2803104d2 0x236428488d10bc6 0x233c4558461019a 0x21446e88d31112))) (q (q (w 0x40e13a88d704b6 0x1b8a0c6c9810c69 0x144c081427982f6 0xd840bd410384e2) (w 0x7bc35286a312ea 0x178c399819f038e 0xc413782690aba 0x2374469888911ae)) (q (w 0x41c085825b010a 0x21c4378103012a 0x4f446c850911a2 0x289409e88d90a32) (w 0x1cba02ac055010f 0x21c38f843901e2 0x25d412b405580aa 0x5140f789e30d4a)))))))) (q (q (q (q (q (q (w 0x233c0cf8b190e66 0x9d446b855d0a26 0x74039879f04ce 0x222410685d900aa) (w 0x178c043806111a6 0x118446c850911a2 0x15604288dd1156 0xaa4134858103d9)) (q (w 0x154437833b038a 0x21c030850911a2 0x118446c808511ba 0x118446c80311156) (w 0x21651280559156 0xa4c16881d10415 0x295a043c84f12fe 0x2562ae8991157a))) (q (q (w 0x822081c2ff19ed 0x41e13089fb190a 0x1a6034819d1a69 0xd1a085c1c507ed) (w 0xdc311831b07ba 0x23a01bc6030a96 0x12da006c00d0026 0x4e1ac8d3705da)) (q (w 0x1da436c81c51029 0x14a047c75f1322 0x3e00780150032 0x3a00ac49f0932) (w 0x6620f86450c12 0x156c06d892b08a9 0xaf404782bb072e 0x4f63b486d9038a)))) (q (q (q (w 0x2462046c0910119 0xd546654091835a 0x74c07c86f48413 0xc8404841d383fa) (w 0xff4267409183fa 0x193c6a5823f0946 0x96e1cc84ea841b 0x9860c0817d0f15)) (q (w 0x352c61989031915 0x207c456426f8c9e 0x9d6196800e84e3 0x3f213dcb350029) (w 0x26fa07ec609086e 0x16f42264293802a 0xa7e1368cd68533 0x273c0ec81bd0051))) (q (q (w 0xaa6006832f069e 0xeaa15cc08b0995 0x7ec3ee42d188c2 0x5bc0b480710f76) (w 0x96c5fb407182c2 0x11f424785b518c2 0x25040818157030a 0xdac3dd8b13051e)) (q (w 0x1dac11a825904ca 0x14c00e807110d2 0x22c40068a2915d2 0x264433c87611102) (w 0x64c3cd842b0ebe 0x17342f787690dd6 0x2e3c16040718bba 0x5ac23980db15f6))))) (q (q (q (q (w 0x3040cb8be70552 0x1eec3ee82610192 0x155c5d8827d138a 0x1c443582df0502) (w 0x64c45c879b00ee 0x220445885ed04de 0x1da433c86d90dd6 0x17342f78761124e)) (q (w 0x22bc2ee82d1116a 0x347c184407188c2 0x1c418383051172 0x62038c2d108c2) (w 0x21a43dd832f0942 0x11cc32a85cd051e 0x58413d88b9060e 0x10a432a80590196))) (q (q (w 0x22bc2ee82d100e2 0x324200cc86108c2 0x74418d40718722 0x35442d82cb007a) (w 0xa340fe8091109e 0x3c449871281ab 0x19342888037032a 0x13720b5c8671612)) (q (w 0x3541014185870a 0x2a0c4be40d5801a 0x1be45bd82b503fe 0x18520fdc28d16b2) (w 0x1f8c3c5853500be 0x57c4be82b280bf 0x2fc00781b10c32 0x25cc07e80bb16b2)))) (q (q (q (w 0x64c1308c3100be 0xaca02fc585001a 0x2d6405f81b10c32 0x25cc07e817d0176) (w 0x5ac06a41ff801a 0x7ea06ac00d0032 0x7f457482370362 0x15c4007416b83a6)) (q (w 0x2f8400684a10936 0xa2452741fb8caa 0x30d45d882630616 0x17c17a81fe846b) (w 0x31b401682350fba 0x14d45798cbf09be 0x21ac0ef88ad09aa 0x2204458880702d6))) (q (q (w 0x1da436c86eb1172 0x26443b089270e52 0x177453785ef0ebe 0x2844254402d916a) (w 0x2bc05683e117f2 0x17e215817f17d2 0x740ef81a704e1 0x1a640e98ae900a6)) (q (w 0x1f743f980e110d6 0x1e6c197807700be 0x5cc434825904ca 0x1eec24b816f145a) (w 0x1da43b086eb005a 0x35453788b90bde 0x22c400c88b505a2 0x20c23088af0bba)))))) (q (q (q (q (q (w 0xb2411180288033 0x6600c8860805b 0xa4a02fc64f0525 0x62057c64f198e) (w 0x23404d401983ca 0x8243e7815d1a22 0xe5c084409b81ee 0x35622784530b7a)) (q (w 0x78204dc3550135 0x16c32482d304a2 0x5ae0be809a80b7 0x35616180db01a9) (w 0x5ce3278c8b1a95 0x7fe4a885c309f1 0x9a443b81870b15 0x3dc2df81fe830f))) (q (q (w 0x2a5415941ff96e2 0xc7c0da420981a6 0x88e35e84f0836b 0x113c22985bd00b5) (w 0x6dc039807080b7 0xc5404584d080e3 0x2b0430b42358c9e 0x8de14680f910b6)) (q (w 0x94611f8ceb00bd 0x9a41978c4d0fb9 0x5aa12dcc33138e 0x2b240b487dd03fe) (w 0x8845ff8307065e 0x22e451687bb0bda 0x9a443582d104b6 0x5ae2308019116a)))) (q (q (q (w 0x60c0f9807317e9 0x5425182e1198e 0xc5411a83090116 0x2ba45148705138e) (w 0x177428088ae83ff 0x1b9c45689891a12 0x22e445a816b17ba 0x6443582d103fe)) (q (w 0x5ae23085ed001a 0x17741978aa51a11 0x114c1d088af00b6 0x7fc45c88b504d2) (w 0x17b4006801905a2 0x21ac0b58009051a 0xedc1c4423588c2 0x3841158af30dde))) (q (q (w 0x1d4411b836d115a 0xbec3758729124e 0x1d9c17a830d0616 0x34243b587690ec2) (w 0x9a444088b10bba 0x3dc3ee8009116a 0x1ba43a88b9c81c3 0xbd44c78ac90ab6)) (q (w 0xcc15882b3058e 0x22b40078caf0bca 0x14040b283a1136e 0x2411a80e1115e) (w 0x29bc45c816b051a 0x28a4382801d03fe 0x6445a800d0bda 0x118443582d115d2))))) (w 0x1c3 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,1769950938648330244),(4,12281348129),(6,163),(7,14631420108),(8,824245601549320222),(9,5192923331761425220945029906153630),(10,139103322218702),(11,118211191693459),(12,17113751592),(13,1139543211977056444),(15,628943061603883831368224251945),(17,735367516901874501899172282409),(20,6789194543930004275240),(21,93997782959210404992401449),(22,3874408231249658874001166062125096),(23,7674638256168252850309),(24,2039848),(26,572025880273649719),(27,77380661434357069687046196),(28,8449626711987856711813),(29,11437553313092724973609),(30,846777896961876020),(34,1121499673590276148),(35,20771540473459823321091082478567202848),(37,11437526295343385714695),(38,13208400238163494363143),(39,262464748901864310168371920935),(40,138555177050236),(41,9798992004),(42,15034146912),(43,16107118704),(44,1148550411231920336),(45,631418941203127517617667096617),(46,500916249433715984838396036813523138248748),(47,1148557008301572258),(52,2213848006016427524101),(54,136349911810081),(56,8449315932274064138292),(58,9195003944),(59,9731907624),(65,1974312),(66,1835104),(67,77075810226505035684167720),(68,119860929085644),(69,15101280465),(70,8486254462465070981161),(71,113945612425732783191023657),(72,1139511322648936488),(74,8377090783556487747644806713368646),(75,5152326320067548934869958744334471),(76,1148554810285105371),(77,631421964071191466391366787113),(79,824246153117728854),(80,9408961005855784575124),(82,1071980420802404494),(83,37783212016548397403242513),(85,842263300809064500),(87,1148557008704381090),(88,4686036006804967055413),(90,126033542186047456325828627),(91,123708816728209),(92,14429626515),(93,8855405516722181013556),(94,7748474770410060284051),(95,68010121102122360606294173),(97,176475307556895),(101,1153061707440644256),(104,86321663205428),(105,86321663090740),(106,8377402766209450452726341802827817),(107,10470203445),(108,1873559571419963424),(110,9445849982152675139704),(112,1148549860804206646),(114,117659959279639),(115,65969227129989470451501852709714468868),(119,38388007003780587782053917),(121,1711436583985127484),(125,7933018786086662684724),(126,9408852907918982635677),(127,1441185969645740053),(129,11363757363134139375636),(130,37783396506498337012621332),(131,1000349247847516409075345989670),(132,124830999840644590549262377),(133,4685981958108659228713),(138,38388006967746293205286953),(139,1711436586065633325),(140,139104932773974),(141,35061062625840209923923988),(142,140754468741339),(143,544994935452770372),(144,9408924968809408069794),(146,708130115659372115451963482134),(147,314473646569925404647941079102),(150,140754468741280),(151,262470492037476332791379714052),(152,175925551824927),(153,1842040974185308206),(154,1616862092596797462),(157,314474553264290115619352199216),(158,7647102322953747496394552120893481),(159,4686036011203886415964),(160,5050852360840381533085078569517104),(161,4686036011203886415932),(162,4169459613248996679725),(163,14094924830806597050415),(165,38387453520386983515840553),(166,16644751444),(169,37783101291044111454117917),(170,314474553079813667132507963450),(171,1878069771338424340),(172,136350046027809),(173,309519165997400627436425879556),(175,1148536116372431007),(178,140203236450511),(179,10330316304961767612424),(182,572017632325533727),(185,77078356133924276428005536),(189,124829523650771928073691198),(194,107598678099289386972258381),(195,7464719093149544858080135938031657),(196,76773504957596888516968590),(197,37783211921960161851645981),(198,38387896309803694757904416),(199,9408807852129016660127),(200,7646782895130054720405976321114141),(201,175929444237329),(202,15436906723),(204,13909408043656387338281),(208,38388006981247193395232797),(209,14094708658023879335967),(210,1052357243690982082456530075695),(211,10773132750418941878276),(212,10773348923201055662084),(213,1396198906136027186),(214,95118829191208),(215,95118829854760),(216,90718635196456),(217,38387564200851426041471007),(218,8449410521610939695156),(219,125905155432500),(220,1072091741612741830889848610857),(221,1026915284114505769),(230,262460819745340580137078677510),(231,262474118076966323544475885574),(232,100617059360808),(233,968374534258720808),(234,127005875298344),(235,4686036006804967096351),(236,97318390079528),(237,15504023592),(239,1876008),(240,1035923583015108649),(241,101717039816745),(242,1892392),(244,314474552710793190325012996128),(245,1333122117302255623),(248,140754199961652),(249,1117024664420122665),(250,136901614297128),(251,2535568626638510956890274725855252),(253,1148550411231879325),(254,101717106917416),(255,5172640921553310627216163391946793),(256,4686036011203685048382),(257,77078356133924276428005558),(258,38388006967746290453504048),(259,1139534415615606897),(260,66497856856305024539598900),(261,102266259734690),(262,77078356133924276427554973),(263,93091568025197764837515309),(265,314474552821509701708244508725),(266,6247705149970195509013553187291140),(269,13577312605485356417069),(271,4612217475622701891606),(272,136351857418281),(273,8302003196160363438230),(274,131956026753228),(275,63473212974265539158703144723340951583),(276,42540184510202357164639385862770950206),(279,38387896287281850947977286),(281,34894767858756870447681648983888226573354873077804),(284,1711436586065502237),(285,519972560624373217060127809748227319988240),(286,5172527011724079069540037430386740),(287,140204713033953),(288,567611759503734255396903468784800263159852),(289,71947000872672557847542935447664926742),(290,47192624274219782528588158063958294559),(291,572023676686557213),(292,8053940326),(293,7261795920196409974008161302020103),(294,828762948495392820),(295,1396185707164614678),(296,9408979012007083917462),(298,419245489859174320256521772969475367403524),(299,1387172460461588499),(302,38387453479833145385943057),(305,170427993604127),(309,1333127614860410897),(314,1139543211977162958),(316,97024229799635457055449150),(323,15385156547615750807578),(325,14646976032994075500562),(326,12282388532),(328,42207857216468031953378351908386029718),(331,72544257053508665586401426),(332,16846086342),(334,1387141674136010772),(335,1657386792662081553),(338,8892312537111576248453),(339,101716839276596),(341,626468994951359375908891959348),(342,123151745196053),(343,846777896961998900),(344,828760198978109492),(345,846774597487591476),(346,846777896022474804),(348,123709823860896),(349,1396149973036613654),(350,113950704380119073532862505),(353,93696104915636158239940630),(360,1835129),(363,136901614297140),(368,9335065932723656384674),(370,314474553374970580062079631426),(371,71947041444919403689405532169012740118),(376,309519165370220336678976094228),(377,77075441242078467832651828),(388,1148557009308360924),(391,11363433064927097757716),(397,1139514621251829812),(398,633901773822875877822803738744),(401,139100905775156),(403,53173683767260777041752362602786529309),(405,1261090910939283464),(406,139104395993293),(410,123624471543818437576171552),(414,31133566480215799031472148),(417,11602063193991935350354824634216382410221104119837),(420,122113314269304002955354144),(431,13245334270803194994789),(437,1013406683718885509),(440,1491011),(441,1010270297401675909507230244912),(442,1612358493171146819),(443,572025880273510450),(445,108312969494662),(452,1459212463857246212),(457,8707894651364148551732),(461,1468220762757849094),(465,15385147558008749203476),(468,1121500773101920308),(469,15033376852),(472,11474338738489728098345),(474,16711983144),(476,15053020595190753755202),(477,455617248347862558440222941285),(481,1153060058173137052),(483,38388006967746293205024828),(489,14020088513050675093573),(495,262466260059102798556430442500),(499,4686026997956444872742),(502,9445877019147964252286),(504,1657386791655301168),(505,4685968447310246895654),(509,4686022494356817502249),(511,136354810757222),(512,981902929958592655),(518,314470925859569906832485195808),(523,7637744768021773295752),(528,1333127614860394513),(541,9224389970231691722901),(543,108206793486946242325168151),(546,11363739314100409442324),(552,136905372737756),(565,126035018123768025208995866),(570,9445746390018416697501),(576,9371648620262064889941),(577,38388006967746290587664416),(584,2211045119104011747347490360803356),(585,12839492374438441811996),(586,2515281263158786803703400460992540),(599,2150190459327278751542655389589525),(600,4464643519734020833309),(601,1441321209106374685),(604,4686035992507624718367),(609,67797767473017683897890858555283095584),(619,9445881520549575532764),(624,13134604254669603110948),(626,15237582624166085378086),(631,77078208559970587239489656),(633,1603336997177827369),(634,1441221707330674705),(635,1387172460864380948),(637,136353804124245),(638,3991994022591744993282408456310445323692900392),(639,4612231018857646776349),(645,3800484172986658922518),(661,38388006967745190941876272),(662,631419243840446821342454792354),(663,14430126151),(673,1148557009912299682),(674,13429788193594314162220),(675,37480722248663321169739820),(676,9335137994716412084412),(679,42374172999982519535258331446076145705),(681,14093884491596093177907),(683,1387175209375014941),(684,487303957775049238012145820516508590522412),(693,2576175541247722080362709192785980),(697,1121500773102043188),(701,8523413689382341042342),(703,1139537164662710374),(707,1720444884227964975),(708,1387137825308483604),(713,16712081448),(714,1603420021110743107),(716,33854018585813373099032620),(720,169330361147421),(721,1711436585126035507),(724,13208837100522496122963),(729,572025879400980511),(732,136903559774294),(733,7261909813400660793041611460886606),(738,37480722248666069948809260),(741,16912449657),(757,520010942184143745670088409442778458996780),(765,1022576255735541137062188507191),(767,6287839163020111044943508718927876),(768,1126026365982359730),(771,9445746396065931976861),(778,1711436585126035516),(780,14430027955),(781,136903559790678),(795,11843381719552337100862),(796,1720444884026638398),(797,4685968442362444513312),(799,4605276767710550536411412497807127082120495134),(817,1751936540138848260),(818,3481897),(819,1751958533056086060),(820,1787965337157812228),(822,1823994134176776196),(823,3318039),(824,1842008532686258180),(825,6789226065278165745716),(826,9335065898634903167060),(827,3514653),(828,3547445),(829,38387564200826136200339488),(830,3318029),(831,3350797),(832,3547409),(833,1769972931565568044),(834,262470492037476332793191841836),(836,3449113),(838,3514649),(839,3547417),(840,3416349),(842,3547421),(843,3547423),(846,113945944521177555251593295),(851,3449129),(854,3547433),(857,1783483730447679532),(858,3800484189479467655209),(859,1819512527466643500),(860,1842030525603495980),(861,14942340130748496445506),(862,14698602646),(864,13909813375322787602473),(871,35667481097686021503836201),(873,572017631386066966),(876,3547447),(877,3252551),(878,2031713),(879,1445681871416770568),(880,7181353014),(885,3547457),(886,3318085),(888,3318087),(889,3318109),(892,828757449729155124),(895,37480722248659472879042604),(896,11437512783995016241190),(897,1143994579432841342),(901,3416405),(902,37783101291044113199169589),(905,1139534965237276850),(906,1878069769794920477),(908,113945944534690003400908848),(909,2150173131189928875084353894891550),(912,4612235513110284541984),(913,3514721),(914,108210667303197872906166304),(916,3416421),(917,3449189),(918,3481957),(921,292187098531873319065309487142),(923,3449191),(924,3481959),(936,3481969),(937,38388006967746293204910118),(941,34155880916661281571020838),(946,14093884498194169970750),(949,4464643554369442545696),(953,4686017994052033839135),(956,15790975927630359339028),(958,14093884491596093440062),(959,16711024724),(967,175930383761439),(971,1657386792661942313),(972,419247152002633912475140212972383449022470),(983,4686017994052839145503),(986,981902929958592674),(1002,1040449722295509124),(1012,13134536697925339521029),(1021,1116968032187777040),(1022,1117012568181407864),(1023,4612208498112744235040),(1024,1720444884563640379),(1025,4612068853535994019869),(1028,1148554809277931665),(1030,13134545706772720951337),(1032,7932955736791659724959),(1033,9408960997608909955229),(1035,37783101291044110716018729),(1036,936857587298902149),(1038,9445872508401713119451),(1039,15385147569556372815908),(1040,136353803845717),(1043,9335178530961348853917),(1044,11437553347727475490847),(1046,8053899348),(1047,108203214782563297027416143),(1050,279807698323486957053413761044),(1057,4686036008454570074160),(1064,3800484176835083935785),(1066,7674737338108901113989),(1068,108203214796074095909134377),(1069,1080982120351064196),(1072,1753209),(1074,17046683769),(1075,9408979020799620145204),(1083,1441214007326769193),(1093,15301812341),(1095,484581366593517631974580296715522227421220),(1097,9445881522744504598580),(1122,279807395833728110513388732462),(1143,572025880273731646),(1151,7464233777429254097189286195888156),(1157,118211191693447),(1161,11363685274753373151252),(1162,1400652473152299037),(1165,1121499673590530100),(1166,14093884498194169839678),(1167,287236245327382478658266857508),(1169,1387155418501275701),(1170,3383607),(1171,3416445),(1174,1860056471401062422),(1176,1148557009912430812),(1177,3383679),(1179,9334881264244320411700),(1180,14430101654),(1181,1261054626854256648),(1182,38388006967746293205008432),(1183,2576175539736601699333122248376406),(1185,1067421288924741716),(1186,4259615217133325877717608864581077478777798686),(1188,3121473),(1189,3136216737648075898897),(1190,1148557009912299708),(1194,1013431426018943109),(1195,18740564052032768300023828),(1196,1153061709319864508),(1200,1153054010859290831),(1201,2629943),(1202,1139531116677685405),(1204,968383332164452484),(1208,1032519373351505834276999733268),(1209,14429708423),(1210,3416373),(1212,9445872508949925167261),(1213,9445881522748598829262),(1214,851275997957562420),(1215,1148522920622260386),(1217,34155880916661280966967316),(1218,7261635009754919340922008752676962),(1220,3449209),(1222,176479737397364),(1224,3383655),(1225,169330495414325),(1227,968375087236694166),(1229,139104932864219),(1230,963856087936049173),(1231,34155954712645874571542550),(1232,16711024737),(1233,4685896366076239069216),(1236,11400650854583918886972),(1237,309521886338902304169849552916),(1238,1396185707164614694),(1239,38388006981251042155921440),(1242,2629929),(1243,15503941847),(1244,1121496923536261172),(1245,1896106156053831718),(1246,238052790632479),(1251,1148557008301383839),(1253,1441221703438303264),(1254,314470321470415540720478142508),(1256,1396185707164639270),(1257,140204713124024),(1261,1387177410411552821),(1262,8855464076159572877366),(1265,2150190453584585897409895756611588),(1266,37783433390988081404280864),(1269,14020088513050675388461),(1270,9445872500150610567252),(1272,631425893449107672498221555895),(1273,16107044951),(1278,115457101777678691008405551),(1279,10920981453922841731110),(1280,1441185969176043549),(1281,968361341596360756),(1283,1387155418031472676),(1287,1720444882952634419),(1289,77380661434355418943291554),(1293,7220825055144989755273484328820745),(1295,14362787894),(1296,2287643989510319243286),(1299,17047404670),(1300,14429905031),(1302,175930249445405),(1304,9408807852679107960884),(1305,819740899793092629),(1306,85772041625732),(1307,1153045214430208145),(1308,1819524075560099884),(1310,139650795937950),(1312,1080990362929848399),(1314,14698602694),(1315,118210789040275),(1316,9150553435095270719608),(1318,633902378433400178371527975068),(1320,292188005484523999757662027814),(1321,138555176222816),(1323,15237582624166085443646),(1326,886430054901723557306445971559),(1328,4612194984564613259293),(1332,3136225748696426758176),(1335,16912425077),(1336,1080990362929848404),(1342,138551150108828),(1346,626473526762809309505466318900),(1347,13208400242012121243686),(1348,13577375657532561612848),(1350,131951059410985),(1351,11843372712352746872892),(1352,828762948696850495),(1357,14020097521899197399100),(1360,10470203527),(1363,1135007172124975158),(1365,1135033560404377661),(1366,1130533264211607716),(1369,14093884496544566927422),(1371,140754603188414),(1373,968383331761438748),(1377,138003139313814),(1378,112713230590085),(1380,1441214007192395808),(1383,1022632168554671294810721402902),(1385,14056914436754229215254),(1386,1396180759832092691),(1387,1080925488924762133),(1389,108203214751036998244818985),(1390,14430126287),(1391,15503909074),(1392,13208440776058035019846),(1393,886440029462144621684601004133),(1396,14429905043),(1397,1616854392659845152),(1400,14362574876),(1402,77078356169959117941571636),(1405,1711436585662906427),(1406,9150553443342144798840),(1407,14093884496544902029359),(1408,1139511871331786804),(1410,11363649242107862130708),(1411,20771398479259925572409333558976823340),(1412,140204713058511),(1413,139653412757623),(1416,9298185895993571450921),(1417,10469416981),(1418,1121528813467394100),(1419,1026874047126208553),(1420,4685927890723740713001),(1422,13134604257418516668484),(1423,1441221708136013856),(1424,1387155418031472669),(1425,1441220604194979871),(1427,1333121018260430853),(1428,1400645875143065617),(1429,1265537886321950728),(1430,7932955736241568268447),(1434,1148557009375469775),(1435,7261830582517509964676751480389638),(1437,508962286787174429),(1439,262470492332633250670230126598),(1441,15301845109),(1442,2287612460464636952584),(1444,118211594346631),(1445,16643981409),(1447,1148554809278128180),(1448,9150553435095270621214),(1449,8412652158497523302532),(1451,31133566412661804285370376),(1452,1080950232232017972),(1453,13208332683068297371689),(1454,14428987415),(1458,968389380820680850),(1459,11437445230550092947487),(1461,122408425186410819356295234),(1462,1720444884832075831),(1468,37783101313557161385992224),(1470,38388006967746293205024816),(1475,17046683745),(1476,12214607926),(1477,15503909014),(1478,15301640289),(1480,16107044961),(1483,4686036006801745813524),(1484,15435874401),(1485,38387674840760930791579668),(1486,13577366650333441073193),(1490,1441184868859109393),(1491,287234733911821991750637264932),(1493,35665525535645875243835414),(1494,1441220607818932253),(1496,1396180759362289695),(1497,886463599936557923091402637390),(1499,13208400238163494838351),(1500,140752589545632),(1501,38387674912839417496821815),(1502,139104932864184),(1503,140204444491960),(1510,1657439569421647920),(1512,11363716796102272688133),(1513,13134604257418516668452),(1514,140753663434912),(1517,1396180210076278806),(1518,563012082606710825),(1520,140753663434972),(1521,139104395993308),(1523,123709823361169),(1524,123709823377553),(1525,12027664488512300064777),(1526,9335137992517052792977),(1527,991299),(1534,1153060607928557725),(1535,11806479219254102499369),(1538,1396185707164639263),(1539,1873523836016951304),(1540,1441185968370737169),(1541,963856090553565245),(1544,136351858475049),(1545,16846086294),(1547,4464643554372999430161),(1551,1396185707164639254),(1552,4686036004052832485408),(1554,11363757332347545362452),(1557,115466288296764196480933943),(1559,11363739317949035880468),(1560,123708816752797),(1561,140204712927422),(1564,1441221703773904944),(1566,1013424279126270109),(1567,1080987620459790493),(1570,9445813953359682707601),(1572,4686017994052033830941),(1573,572023680914554911),(1575,175930383663135),(1577,1842030525804879918),(1578,30527664611779644701933609),(1580,175928370511920),(1581,206716307161189),(1584,279808000370424893023302664236),(1585,130868175544350745624223752),(1588,11363649242107258052628),(1589,1387164214124453908),(1590,1711436585663037499),(1591,881482221023039862281955876905),(1592,9335079443514820132892),(1594,8302030215556687446044),(1598,3991994022093203357795497823711395735712972804),(1599,487303957775049238010965080262159129452548),(1602,1819512527802261548),(1604,35061136430830904479580180),(1606,1914091971422289968),(1607,7637672709877039988872),(1609,1819512527668027438),(1612,16107880560),(1613,9445872513899338105005),(1615,860288145685758111),(1617,115457101795695841719599151),(1619,1657394489444892719),(1621,1116978477548609557),(1623,1013422629388877957),(1624,14429708435),(1625,9150598491985956544632),(1627,77380144848943670346776751),(1628,4612235504314728464413),(1629,1139547610023190685),(1630,1697926885889466390),(1631,13208377720165357772847),(1632,38387674687635794681921556),(1633,1657386792527716400),(1636,911231467998003576728762228781),(1641,2535563671855448907461402672087084),(1645,111225344864158031410495525),(1646,9335169517714511872120),(1647,1657386792662171695),(1648,14093884491596093440031),(1651,539806844529100956085009957009),(1652,38387195256953955764576297),(1654,1153045213423575185),(1657,262463237855265752722788368388),(1660,1139536613564719249),(1661,855784546461073431),(1664,267898183950916897260437397402610472706948136662351876),(1667,136905372737696),(1668,206716575621238),(1669,586819246249995962348818792486),(1670,139654687866980),(1671,1387137825576951828),(1674,572025875844210717),(1677,14093884496544902553647),(1679,1139534415614607388),(1681,11807303344999421444116),(1682,16643981399),(1689,13577366650333441073200),(1692,1607818055877165076),(1693,10330361346455733698577),(1696,1459226208289464324),(1697,1441221702901375008),(1701,9408979020254428274894),(1703,945894393560890519292375187494),(1706,1071983719068778662),(1708,38387748731338709361197088),(1710,38388006981251042021474335),(1711,38388006967746290587762729),(1714,572025880273862718),(1716,38388006981251040142417949),(1717,4685981958111477760031),(1719,172884213875458018691234231915361341915180),(1720,4686036006804967432262),(1728,140752589152401),(1730,8707854109071897763973),(1732,968375087236694163),(1738,16644751480),(1740,1441220602986995729),(1741,1148557008301211805),(1745,15301640279),(1746,15302574180),(1748,14020097521898996146268),(1751,15435874391),(1752,15436791910)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752789 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x156c1978d1f030d 0x193c11f8c330aae 0x1da433c86eb05a2 0x17342f787670ea2) (w 0x3842f08019116a 0x90c456416b88c2 0xe84229850101b6 0x5ac45c80d5115e)) (q (w 0x17bc3b4875f0db2 0x118444088b10b9a 0x35600c80e10bc2 0x7142f78d0b12b1) (w 0x94c457808f0636 0x2bc134855b065e 0x22e4327823f1866 0x178423088b5001a))) (q (q (w 0x354168801901c2 0x2be1348130811f 0x23c68487690dd6 0x6445a80e10bc2) (w 0x57c179416b88c2 0x2ec61886f9044a 0x30443dd80fd02fa 0x342f68269145a)) (q (w 0x1bac06a82d1056e 0x17840478d090ed2 0x1f7400c88b501c2 0x23e430846102d6) (w 0x66418580091591 0xdb206ac7690dd6 0x9d2070cbff0012 0x5ae32a8b35023a)))) (q (q (q (w 0x4120c3c08f05a2 0x1640fd84731626 0x10b423088af0bba 0x2e943cd8861011e) (w 0x1bac45c82d1060e 0x61c53785ef0ed2 0x118445785dd0032 0x78454884fe80b3)) (q (w 0x153c0fd8a290f76 0x342f6812103f2 0x22e41688019011e 0x118445785dd030e) (w 0x1664308059051a 0x191c2ad8a5d10c1 0x264402c87dd06aa 0x61c53785ef0ebe))) (q (q (w 0x195423088af0bba 0x23c283808f05a2 0xe5c14c864480b3 0x17bc09e82bd065e) (w 0x195400c816b14de 0xb4443085e1011e 0x66230805910d6 0x6402cc507115d)) (q (w 0x22ea00cc08f08c2 0x2db437041058902 0x33ca09ec5290a4a 0x173419d81b90096) (w 0xee36c803b0bc2 0x3aa0c3c2831911 0x19e4691404d809a 0xc45a541998dd6))))) (q (q (q (q (w 0x8ae00685428373 0x203211ac0e31755 0x268211bc19f1a72 0x144c456424397ba) (w 0x2612121c24304b7 0x22da130c7830e6e 0x90e0dc847f0486 0x25d43a8858900b9)) (q (w 0x17613486e50dd2 0x1e5a137c50111cd 0x1ba402e87510abe 0x9c622f882c80bb) (w 0x9d600685431175 0x2c640a289e30e65 0x9ee2ae85e304d2 0x259467c8ce7001d))) (q (q (w 0x318c3aa427d801a 0x9f43cd806b053e 0x324060827b115a 0x21ac3ee80f702f2) (w 0x9d4085855d1ad6 0x22d413488811162 0x6e423988b91626 0xa3e13886dd0486)) (q (w 0x2b0c5b58397045d 0x7043148c930bea 0x1ccc17a853307b2 0x178c2398983106a) (w 0xf6c03e422f84d2 0x1084051867d033a 0x1ab434081990692 0x103c14f87550dd6)))) (q (q (q (w 0x22b413e879b00d6 0x1f7407b8179045e 0x9a4085816d10d6 0x22c444088b514e2) (w 0x11cc09188b904ea 0xc3c342407d8a12 0x102426085871002 0x1b9402e893312ea)) (q (w 0x5d41b789830dc6 0x9a42428477060a 0x220445a8a710f76 0x8ac08285e31162) (w 0x11cc147807d1172 0x1b7428482430372 0x1b7428c845f04e2 0x28e0e289d080fb))) (q (q (w 0xd22082c57f11a1 0x5dc21088bb136a 0x27b40f1879b13e2 0x22d44558bbd0cb2) (w 0x142412d819f1162 0x124c37985190062 0x5b6091807d0c1a 0x5d607b86bd0571)) (q (w 0x21ac3ee819d82fa 0xc1c05881d70373 0x8be04584c88457 0x22ec121c65309ad) (w 0x20b445a88ab0456 0x11cc0b68a530a32 0x1f402a416d80fa 0x67c4b88c068457)))))) (q (q (q (q (q (w 0x2b5c035851311ca 0x19646228a8d0f4a 0x19644cd822e84b7 0x9d6239822b04e3) (w 0x1b0a109cce90425 0x18dc1b4427d8c7e 0xa4e2398450851f 0xa6620d8427001d)) (q (w 0x1d2c14fc99114b9 0x178c3cb832f10e2 0x9a42ae8d5f040a 0x1e92102c8e511be) (w 0x67c5ee894b17ce 0x144c10242a9860e 0x132c20383070a12 0x204c0be82a91a1a))) (q (q (w 0x16ac4998232840b 0x2392119c6e30a7a 0xc1c15487e303ae 0x237c5ee88f08553) (w 0x81428485130552 0x31842d58c7e8553 0x25d44c985890542 0x1a437186e51322)) (q (w 0x24140b4826906de 0x17643f8890d114a 0x144c27742bd819a 0x8161028307057a) (w 0x23c42898bdd11bd 0x11cc14982a9040a 0x294c24484790a12 0x8ac0b6807d04ea)))) (q (q (q (w 0xcec13e8922840b 0xdc418388f910f2 0x29c1da89dc84fb 0x2c40668be70f2a) (w 0x176422485e304fa 0x5f40ba81490b26 0x21cc0668b96814f 0x5f40ba80a711e2)) (q (w 0x89a053c5930a12 0x1b9449989751226 0x16cc3c781870dc6 0x2b5c3f581690682) (w 0x9f618385d91132 0xf1c49e8363008d 0x17640eb87d90fc6 0x2c437083b5060e))) (q (q (w 0x14d411940b184fa 0x16cc3c78a69030e 0x1f9406681690682 0x29c058889111e2) (w 0x176428484490bee 0x1eaa053c593060e 0x25d437281930856 0x5d4265887f1246)) (q (w 0xc1c409817d121a 0x11c47540b18b26 0x24140b483b511ee 0x90c48688a50fe2) (w 0x14242c980a70162 0x122411582050bb2 0x5b413a8a5308f2 0x22aa053c07d08e6))))) (q (q (q (q (w 0x1f72058ca5304e2 0x21ac197899114ba 0x1b8c2f18a7103ae 0x2b2445d8cc10906) (w 0x114445a824304d2 0x5bc2e983070a12 0xed41dd88ac82db 0x21ac3ee81f501ee)) (q (w 0x90c45d8d1503ae 0x2c4c0b68593116a 0xc1c41688ab0f76 0x11cc11740b18162) (w 0x154529899b0cb2 0x29740b08aea82db 0x15743d6832f02ea 0x14643e481d71abe))) (q (q (w 0x11cc2f182130f6e 0x1f1428487c3060e 0x11441214175891a 0x12340ba87cc83af) (w 0x11cc02a81d702da 0x1f423980b10062 0x29e45b8055814e 0x255c0cf838d11cd)) (q (w 0x1e9c09c826707d6 0x109467682f5063a 0x1ff41a089790a96 0x4744b087ed02b2) (w 0x20c32d80cd17fa 0x5f44b282b88163 0x9a447f8ce08273 0x2c1447f8a0e82db)))) (q (q (q (w 0x1d440b688f304de 0x1b94374893312ea 0x1fb41a08c4f0dc6 0x334091889d0272) (w 0x2c448482690c1a 0x11cc03e88d9014e 0xf642c6416d80aa 0x12ec3a88495079a)) (q (w 0x313c31d86e908d2 0x11cc5f387a704da 0x48c44e88fd11b2 0x79447941238682) (w 0x564091855d02eb 0x242430681390fda 0x1f446c80a70162 0x48e0b6805508e6))) (q (q (w 0x11cc0be84290995 0x5b602a807d11b2 0x27340fac50711e5 0x25d43b2829d0432) (w 0x1b8c37285ab1266 0x16cc3c7818714d2 0x5b43f681590682 0xc1c06685d9113a)) (q (w 0x243c053848908f2 0x3720b6c0550246 0x197c03e88d902fa 0x18b402a812302da) (w 0x16ac4998764840b 0x61c53486e302aa 0x5641a085b30f1e 0x5b448482050fda))))))) (q (q (q (q (q (q (w 0x48c487830708f2 0x29c06685d9113a 0x404564412380aa 0x199437282c303da) (w 0x1b0c3648975124a 0x17a40e289db060e 0x26c106887b121e 0x2424134817d11e6)) (q (w 0x3f40be82b88137 0x2364091891108e6 0xcaa080c07d00aa 0x2ba43d3829700d6) (w 0x55c344853317ce 0x46c37286e710f6 0xc2448783071592 0x46e48480cd0bb2))) (q (q (w 0x48c48881fb0611 0x154239807d11b2 0x11c0ef88e682af 0x55c48781e511e6) (w 0x5640fd89090236 0x48c48881010fda 0x236423980a70bb2 0x15444e88fd00fa)) (q (w 0x2e6c2cd8d58808f 0x123445b40a78682 0x2f8c08dc90f0203 0x1f446c80470f96) (w 0x23ca091c47300aa 0x119c4db848b00ba 0x132c20382b9116e 0x1f446c80c5113a)))) (q (q (q (w 0x1b45648b3b08e6 0x1f2c18281231212 0x1763068055008e 0x178c085809510f5) (w 0x114c5c5839711e6 0x1b8c035810d01b6 0x25656486e70d12 0x2543d3817f00b9)) (q (w 0x236409189090442 0xc1403680c500fa 0x17602a80470f96 0x264c34285ab13f9) (w 0x12ec45b848b1642 0x1fb41a080a708d2 0x24cc44e88fd00ba 0x1b944ba830f0dc6))) (q (q (w 0x48c484806d1592 0x11c3e580c5060a 0x5545e6405d80aa 0x11f461081030992) (w 0x174487865f0ba6 0x1b9437489750ea2 0xc1444e862d1592 0x11c3e580c500da)) (q (w 0x9a4239807d11b2 0x17602a81231212 0x25648883090235 0x236402387cb00ba) (w 0x154091847300fa 0x10c01c88e680bb 0x23cc1c7807515c2 0x65c1d089690f6a))))) (q (q (q (q (w 0x1b944c88975053a 0x5fc3d381930dc6 0x1af41cb85c10572 0x3dc5748453089e) (w 0x35c2ec8cc110f6 0x3140368305116e 0x239a01cc00d0f96 0x1a144798c6b03b6)) (q (w 0x16ac2d88ca31566 0x22dc2458a691326 0x11a425d893312ea 0x1e3c05386e30dca) (w 0x23f401c87ed0682 0x3140368305113a 0x1f446c80470f96 0x48c484805d08e6))) (q (q (w 0x11cc091809500aa 0x11c3e5807d11b2 0x1574093404380aa 0x15946b740478bc6) (w 0x17a465f855880ab 0x174c4d48c2480bb 0x1f636e88d880eb 0x25649c86bd0ff9)) (q (w 0x40e49c86bd001d 0x25f208dc00d0415 0x344bf4123801a 0x556006831a824f) (w 0x1ed20abc00d10cd 0x34509416d801a 0x816006852c83b7 0x327a105c00d1509)))) (q (q (q (w 0x343ea420d801a 0x2fe00680be8427 0xb82090c00d0241 0x344b44219801a) (w 0xde00680368457 0xb2117c00d1b35 0x3411e402d801a 0x21e00680868467)) (q (w 0x88a02fc00d00bd 0x341284223801a 0x3600681fe847b 0x31f20b3c06b02cd) (w 0x13542f189cd004e 0x29a445b41ff901a 0x1f2c182806d0676 0x79410142438502))) (q (q (w 0x1f443d82431222 0x111c1c286848487 0x25d43858ca318d6 0x16ac2d885b71266) (w 0x1b8c37284b50976 0x1e3c053818714d2 0x29e06685d90682 0xe407b893919b9)) (q (w 0x23f402180a70fda 0x1b403e88b7113a 0x239c48487cb060a 0xa201cc24303be) (w 0x7640d780770592 0x27c40c1893900a6 0x271c5148ae9024e 0x30cc0f280cb1a96)))))) (q (q (q (q (q (w 0x90c01c89110c9e 0xf7a014c08300fa 0x4ac174802707ae 0x1b9433b83690252) (w 0x1c543bc826d04be 0x24243ff88030316 0x243c18285d911fa 0x1f2c03680290106)) (q (w 0x9e45b80cd0086 0x1d445038cdb088d 0x1b9437489750e16 0x6341b685b10b5e) (w 0x178c5f387a704da 0x10c0f288f30aba 0x1f445b80cd0bb2 0xd040ef88e7004e))) (q (q (w 0x244409c87ed02b2 0x9c03e84a30612 0xe0c38640299212 0x77c1ce88e70766) (w 0x7945f388f31966 0x64c3d387fb0856 0x243c18383a30dca 0x33402189090052)) (q (w 0x20c013807d116e 0x95442c88f2804f 0x16ac2da83d70a02 0x264c14e8025088e) (w 0x1c2c09585a11642 0x1b944c8869112ea 0x176447e8ac90dc6 0x1b44848305004e)))) (q (q (q (w 0x10c45b80cd0f96 0x9459d88e6804b 0x963e580271212 0x34ec03d40298a22) (w 0x1d0c331867f0166 0xe1c10e85450e7e 0x20340f58bd3070a 0x176444e850711e6)) (q (w 0x4ac0cf8585019a 0x1cb434686770252 0x31a436486cb0cca 0x10c306802911ce) (w 0x1b401388b7019a 0xe601287cb060a 0xcbc3f6827f1021 0x26bc6ae8cb910f6))) (q (q (w 0x176402185f71a2a 0x1b40138221116e 0xe448787cb060a 0x1ee13b80a880ef) (w 0x4340c1809d00c2 0x1e44cb80db01ee 0x28a409581f903c2 0x21ec34686770242)) (q (w 0x23cc634833d0d96 0xf0c014850711ce 0x1dc48886550196 0xc1401284290072) (w 0x33402187cb00da 0x9c110807d116e 0x70437f8446804b 0x23cc27285a91512))))) (q (q (q (q (w 0x264426c82690a02 0x25d438587510b12 0x61c37186e50dd2 0x1fb40ac8341189e) (w 0x128c11789110272 0x3342ec80430c1a 0x9a4012807d116e 0x32ca014c0271212)) (q (w 0x197c5f3809b02ca 0x5640bb80dd0f4e 0x243c18382f102c2 0x1f445b80cd0086) (w 0xe64848025004e 0x16c40328ca3039d 0x2c144ff81ef0b56 0x24cc4ba86a7180a))) (q (q (w 0x1b8c37286e7124a 0x6cc0538c4f0606 0x2c643f681590682 0x239c488819f0272) (w 0xe425180290612 0x23f4021890904d2 0x1f445b80cd113a 0x2c2013c025004e)) (q (w 0x7ec48888b70946 0xa603e8025004e 0x1fb461e80f70129 0x1dec43d86eb0f1e) (w 0xc1c2fb8a9b00ea 0x7ec4888029121e 0x33401280270852 0x10c03e88b70bb2)))) (q (q (q (w 0x44408781fe804b 0x4a4095821d0226 0x2644396867717a6 0x1b0c36486cb070a) (w 0x1764067829d046e 0x25245ff4027833e 0xa618383411536 0x8f412981510025)) (q (w 0x180c0b98c33047e 0x16d442c85468027 0x16243cb858b07a2 0x1d44400812b1642) (w 0x2644499869112ea 0x2b2437186e50dd2 0x178c2ae830502de 0x9c201cc269019a))) (q (q (w 0x9e41b640758946 0x1e6018802480ef 0x1d44462837309c5 0x12b42558c530e52) (w 0x2c6462a86e50dd2 0x67c2eb86cf081a 0x23b446f817918b2 0xdc414082690216)) (q (w 0x1f619d85e7056e 0x26e478885111c9 0x8a03ec33b00fa 0x14e44ff875b0e02) (w 0x7c01581c50bd2 0xa0447b890d11d6 0x142011c07d003f 0x237c015cbbd17ba)))))))) (q (q (q (q (q (q (q (w 0x26c284810b11a2 0x144c00f833b0046 0x7e28482b703c6 0x8e2ae85e3053d) (w 0x1bac39183350985 0x18bc4c2873d0e76 0x15742f185ad0bfa 0x1de1348077065e)) (q (w 0x18ca03ec5091731 0x18ec03b832f04c2 0x22043ee8b6b01ee 0x1ccc29b81c10d6e) (w 0x135458c891f028a 0x117c456819f0bae 0x35ac2ae85e302f2 0x1b84289807d04d2))) (q (q (w 0x2e4400f8b890892 0x2e1c01280790086 0x21bc015887080ef 0x2cec3e1402b83c6) (w 0x1f646888df0afe 0x22b401c8c7104e1 0x1f43068043119e 0x1e5a01cc0250a12)) (q (w 0x1cd43a685bb176e 0x26e26a855d0bc6 0x13cc13d87e908c9 0x26c4ba872904ae) (w 0x70434186f70e22 0x135458c81450e66 0x157401c819f0bae 0x1b84284807d0bc6)))) (q (q (q (w 0x144c1348449003e 0xe6012807900ee 0x1dbc03ec32f0045 0x237c54d8d5f0fc6) (w 0x174c5ee83070052 0x144c015803914a6 0x1e400f85090086 0x114a014c077004a)) (q (w 0xae13880f70432 0x96a013c305004d 0x5a401387c90946 0x1424478802b0fd6) (w 0x26aa013c8b51132 0x9c52983070bee 0x2b5c28988e5033e 0x235c43c88b50bb2))) (q (q (w 0x7c37080430052 0x1dc224802500f2 0xa603a8024804f 0x4a429c810f13c5) (w 0x1cb433b89ff17a6 0x1b2436583330cca 0xc14634806912ae 0x1fc40b080290f9a)) (q (w 0x294c32c802b07da 0x144c475819f17ba 0x9a445d85d9019a 0x229448688dd10fe) (w 0x1b8403b802711ee 0x14240218449003e 0x22e200fc079004a 0x21f447a88e90d6a))))) (q (q (q (q (w 0xa60f189d2804f 0x194c065813701ad 0x2e32015c0a103ae 0x274c5c8802717ba) (w 0x9e289850903c6 0xe7455b82c508a5 0x142432589d312f6 0x2c445c84027804e)) (q (w 0x233a013c513004e 0x234443788d7102e 0x78c5298513177e 0x212014c5090052) (w 0xa428489d313e2 0xac4674029804e 0x9c0148a5317ba 0xac46b40298a26))) (q (q (w 0x7c01385130052 0x9428c802500f2 0xb1c046815c803f 0x22dc00f84fa804b) (w 0x2a6c2488610804f 0x15a412e40298bee 0x19a433686b31472 0xc2015c06300ce)) (q (w 0x7c08c88cb05e2 0x5c41898487004e 0x231c4ce81191196 0xe622d8027003e) (w 0x23c448681e910f1 0x7c22d87bc8087 0x366201cc0850072 0xc401340638dbe)))) (q (q (q (w 0xc459d8da480d3 0x22d4013801f0a26 0x7c529811908b2 0xe601c8027097e) (w 0x7c454816f1005 0x1de00f85b880eb 0x1e65ee85131b45 0x1a401c826900ea)) (q (w 0xe600f8c99004e 0xe601c801f15e1 0x21203ac1191195 0x116c03a408d88b6) (w 0x26e0428027003e 0x36c428585131b49 0x29e00f80270a12 0x76c374855b1919))) (q (q (w 0xbd419285331592 0x192c134894d1262 0x29e07480a68153 0x2a43ee81b3144d) (w 0x22c269816102fa 0x287c2898da5103a 0x22d44408069014e 0x128c00f807508b2)) (q (w 0xe428484bf020a 0x26c01380510cb2 0x1a45ee80768073 0x1a403c80270072) (w 0x7c64c80270072 0xa8200fc0270a32 0x9e00f85cd01fe 0x1e6a01cc2110435)))))) (q (q (q (q (q (w 0x1a63dd87dd0cea 0x7c60f80df0075 0x13c276403b8db2 0x744165404f89d6) (w 0x16d468d804e80ef 0x1e62ae85dd0b62 0x31ba04dc01911ed 0x7c2e685230a4e)) (q (w 0xee5e8803a814f 0x22e2054c01911b9 0x33cc013406980d2 0x69419d824f0096) (w 0x304064801f0502 0x7c2e684f6804f 0x17341078c388097 0x1f0a058c303003e))) (q (q (w 0xa82059c8f5020a 0x7c2e6828305fa 0x33e097871a8183 0x23aa034c0691155) (w 0x3dc22940d78032 0x21ac3ee83a101bf 0x22ba074c46110c2 0x3fe00f846103ca)) (q (w 0x22ba082c463003d 0x4be00f810b88c2 0xea09bc20d1659 0xa0400f85cd0cf2) (w 0x29a01dc2b706e2 0x1d8401d87290a02 0x17842e685ef0ed2 0x219407f812f003e)))) (q (q (q (w 0x22d201dc01f0032 0x6046278bed04d2 0x22ac3cd80691a3e 0xd046048a010f76) (w 0x42c074898d014f 0x17342ed846308c2 0x219401d80ff003e 0x7c2e5801f0032)) (q (w 0x3fe00c88cc8077 0x289a097c45d0dc1 0x118400f41458032 0x70419f8d4e82bb) (w 0x4320b8c5dd0ad2 0x19bc318802b009a 0x51c51c823b009e 0x16c42da828500f2))) (q (q (w 0x91c06084b106d2 0x5bc2ab84b3088a 0x1a3c37580c5060a 0x4f44c887690cf2) (w 0x17342f7875f1266 0x20ba015c01f0bba 0x2db42f586390b5a 0x189a026c33b027a)) (q (w 0x347c060c8b50cb6 0x1342ae80851826 0x30bc0d280db05ea 0xa0460f80b1004e) (w 0x19e436c86eb0ece 0x112409e89910ed2 0x17342f7875f1266 0xe6a013c01f0bba))))) (q (q (q (q (w 0x1360278b370ace 0xd042728c130181 0xbd408680db01d6 0x1a3c15182a10042) (w 0x17bc3af87690cf2 0x112400f85dd0b9a 0x132001c0010006 0x1a0c34f86b70de2)) (q (w 0x1360bb80688043 0x842da800302d2 0x347c4c88001039a 0x19e402586b70cde) (w 0x24cc224813d0ed2 0x17742e685ef0ebe 0x250c3154003803e 0xa7445a82f50cb6))) (q (q (w 0xc10a81a900f2 0x4f44c886670d32 0x12c3af89330892 0x17342f787690cf2) (w 0xe68f801f0bba 0x343c0cc8c4b0099 0x1da433c80850006 0x7c2ee85cd0bde)) (q (w 0xe224802b004e 0x338425d83030bd5 0xbd42a488b514e2 0x6743ee83410f1e) (w 0x347c43587bb115a 0x1bac2748003055a 0x24cc09e89910ed2 0x17742e685ef0ebe)))) (q (q (q (w 0x11240158027003e 0xe242a2811e8007 0x4744b0800f0792 0x21468f88b50cb6) (w 0x1bb43a1855d0002 0x1adc35c804f0042 0x1da433c804b18d6 0x24cc224813d1322)) (q (w 0x17742e685ef0ebe 0x137a000c4d5003e 0xa6c37684e11a82 0x135400f85cd1926) (w 0x347c0dc8b128043 0x324010878f1156 0x1da437580030002 0x24cc09e87610e52))) (q (q (w 0x17742e685ef0ebe 0x11240158027003e 0x1c72000c03b020a 0xfd45d984bd0db6) (w 0x312c2d685fd09d6 0x51c19f86350c72 0x1d7c49989910ad2 0x7c2ee85cd0bde)) (q (w 0xc23080008007 0x7c01d81050892 0x7c22e88a88003 0x600f800108c2) (w 0x92a010cbef003d 0x11143cc85b500ca 0x1a3c062830502de 0x1d7c4c887690cf2))))))) (q (q (q (q (q (q (w 0x7c2ee85cd0bde 0x1f7409c87ba804f 0x1bac0428d1f014e 0x1b64051812f004e) (w 0x264449981710ed2 0x842e685ef0ebe 0x7c230801f0bba 0x84000801f10c2)) (q (w 0x22ea000c03b020a 0x118400f80218032 0x118445c801f0002 0x14fc58e4001803e) (w 0x3bc00f402b87a6 0x12e22e801e8077 0x249c25a84bb0051 0xd043728523051e))) (q (q (w 0x17340b4878f0b66 0x176c06280cd060e 0x88a026c5f7003e 0x21ac032c17d01ee) (w 0xd43dd88a90fba 0x134062801f00d3 0x41402580cd1102 0x33400f80210002)) (q (w 0xa203cc105010a 0x12ec23089271102 0x2e6c3728523096a 0x7c2e6878f0b66) (w 0x7c0348029860e 0x91c00f40a382ba 0xec04188b4814f 0x41405181df115a)))) (q (q (q (w 0x403c804b02ba 0x219201dc105010a 0x28e00f80798032 0xc013403b8076) (w 0x7c44080e9115e 0x57405386e1097e 0x1734062816f1982 0xa2001c307003e)) (q (w 0x5744408069009a 0xec25f801f0006 0x12c00f82d10002 0x3dc08140018146) (w 0xb340e8835c8007 0xa5421c8d89017a 0x32f406d817a803f 0x9e2ae833b0ebe))) (q (q (w 0x1cdc5ed8b5d09d5 0x167c3c387830db2 0xee2ae83fa8053 0x2b3a025c91504c5) (w 0x27c3ef404d924a 0x120c19783410ae6 0x2428488c1119a 0x7141f3409f8002)) (q (w 0x1b72051c55d0076 0x403840a78a26 0x2c622c807480e3 0x1be037807300a5) (w 0x1be205ec0010561 0x415740c18002 0x32600082b2818b 0x69a066c0010569))))) (q (q (q (q (w 0x414640e98002 0x3be00082a681d7 0xc8a082c001036d 0x448d412f8002) (w 0x51e0008572827b 0x24da0aec0010ce5 0x409141718002 0x5ce00089b88247)) (q (w 0x552022c0010089 0x412641558002 0x61e0008a0282f3 0x55a0c5c0010515) (w 0x458b41578002 0x66600083a88327 0x28c201ec0010079 0x4155419d8002))) (q (q (w 0x696000820a833f 0x2bd20d3c0011125 0x458041a98002 0x6de00081f0835f) (w 0x2d3a0dcc0011629 0x41c941cd8002 0x34600080d0839f 0x2d620ebc00105ad)) (q (w 0x406941d98002 0x3ee00080fa81a7 0x56a055c0010155 0x405d415b8002) (w 0x4600080108177 0x220d8c0010361 0x40fe40098002 0x6b600081ac83b7)))) (q (q (q (w 0x24201bc001006d 0x40a040918002 0x78e00082328283 0x6d20e9c00103a5) (w 0x410441b58002 0xbec18585988003 0x7ae2b588ef1aca 0xcec3c7896316cd)) (q (w 0x1b64083836683df 0x7bc4a287870dd6 0x159c35d83b90266 0xcec0e285e90ad2) (w 0x682083c48908f2 0x162099c7cb00da 0x34c029405988c2 0x4ce2e881328343))) (q (q (w 0x4e20f8cbb9001d 0x144402b41398946 0x7f4289890883fb 0x179c41441fd8a22) (w 0x826230887a83ff 0x7c60be860703e1 0x9c2f780291855 0x42c19d85e70aba)) (q (w 0xe2014c1fd004f 0x19ec2f586d50ea2 0x16c425d8bb1046a 0xcec2f38ab30efa) (w 0x1574071813502d2 0x24940d5817a8217 0x105c103417b8676 0x1e9c12c8be902fe)))))) (q (q (q (q (q (w 0x1b427a89cb0ff6 0x144c47941ab8272 0xa40ef81fd0146 0x81e529890e8053) (w 0x26b2105c111050d 0x179c0df8ca30b62 0x6fe49989250676 0xa2105c2f90415)) (q (w 0x44c23540298a02 0x17f425a847b0862 0x264421f804c8227 0x83e0148860809b) (w 0x13ea108c513116d 0x144c10782110052 0x83e30d88c88053 0x2362108c021116d))) (q (q (w 0x5f43f640a98152 0x85606d80e30446 0x12bc33680670219 0x2b542d889eb0d6e) (w 0x24944938689057e 0x1b9437381c90396 0x17441b68a210dc6 0x17a40bb821f04da)) (q (w 0x3fe07f88c880cf 0x23e46e808f11b1 0xa4086c4610421 0x30e06180ae8397) (w 0x3f40f18c31001d 0x25cc658805302fa 0x1704297810883c7 0x14cc37184e7155a)))) (q (q (q (w 0x78c3e58a61175a 0x304402981050722 0x30c3f689731962 0x13a40e28203040e) (w 0x8440e5891107fe 0x1614014808f03be 0x13ea053c0a703fa 0xa410880a7028a)) (q (w 0x144c10440298a26 0x7c2014c02910d6 0x9a462740a788ea 0x51628889088213) (w 0xb320e5c45f0109 0x7c6197834116a2 0x22d2012c17f0049 0xeac45b41fd8a22))) (q (q (w 0x1d544de87dc8413 0x14cc2a88a890006 0x8440ef82691172 0xa428088af03fa) (w 0x209c2de8b488437 0x63210ec02903b2 0x8861a08c490b3a 0x113c24f838d033d)) (q (w 0x8843ee80f70006 0x22e4004821d0f76 0x6458582690b0a 0x77c104821b0aba) (w 0x140445781fd0422 0x18a20cfc8b70052 0x216c081849f1826 0x86c0cf80c9020a))))) (q (q (q (q (w 0x8242c288b901d6 0x17120cfc02903fa 0x20042c78a890072 0x24cc3a88ac91a86) (w 0x1da43af87670dd6 0x2c2c134800909b2 0x77c00c80290a02 0x8c37140398aba)) (q (w 0xcbc1a0836f0fba 0x16740cf818d05ea 0x2c2c2ae80390bde 0x2445b82110032) (w 0x140445781fd04d2 0xe628981df0052 0x424100807d0fb9 0x1da43af86eb03fa))) (q (q (w 0x645858a6f0bde 0x22bc0ef88b70422 0xe430680290a02 0x1f60e580398a26) (w 0x8aa0cfc5f50451 0x2ba42a885c1039e 0x3dc001844f08a6 0x118401c41cf8052)) (q (w 0x2cfa0a2c14503fb 0x71c544858f079e 0x12ec2728a570ea2 0x18ec37186e90bfa) (w 0x9a41a08c4f031a 0x1fb20e3c55d0bc6 0x23cc48781c7039e 0x2428081fd113a)))) (q (q (q (w 0xa415b84490dc2 0x1e40e7c1df028a 0x161436e808e80f3 0x326a047c1cf028a) (w 0x30cc1a9812702aa 0x2444301808f0c9e 0xa40e78079121e 0x140c5837680f3)) (q (w 0xa42808024800b 0x8c351408f83be 0x72c04787a704d6 0x3dc59682cd037a) (w 0x71c24187ed065e 0x77c075814504d2 0xadc22486e10012 0x23cc44e80790072))) (q (q (w 0x8e014850103fa 0x9ac0b381bd19f5 0x2f9c0da87a7024e 0x123422087cb03b2) (w 0x77c2c280eb08e6 0xa451486890d4e 0x10840ad8b78824f 0x46c3d382f50462)) (q (w 0x2ac0da80710192 0x161400480eb03b2 0x41400e81df0052 0x16b40878d0080e3) (w 0x4a4079853b0b4a 0x1f2c1868a610472 0x1ffc57d80711956 0x2ba4029801d024e))))))))) (q (q (q (q (q (q (q (q (w 0x112437080091452 0x227401c85d1056e 0x1404479814500f2 0x2444014807d03be) (w 0x1b8c4c881fd0046 0x1a9c37289270d22 0x1e407080398dce 0x77c0a282690052)) (q (w 0x23c13587a680e3 0x6741aa818f037a 0x1b9c35380710fda 0x1e413480eb01c2) (w 0xa403e81df028a 0x1c60fe80231222 0x1f2c08280d30191 0x2b245d6805305ea))) (q (q (w 0x3ac01c8a2915d2 0x77c03c81450012 0x16a01cc1fd0052 0xcbc01c87ed01ee) (w 0x7f4011891100e2 0xa40ef850101d6 0x53441080238a26 0x8c0a684590046)) (q (w 0x179c43d40238a26 0x72c10440298bb6 0x14c060820c8073 0x3ac07b8187059a) (w 0x14a02dc1d303b6 0x7c2038c1af02e2 0x6c4066407981d6 0x68203ec1d900a6)))) (q (q (q (w 0xc401c408f81a2 0xe5c1d882ba8073 0x714227844d01b6 0x5e455081e08183) (w 0x3d404780c881a3 0xd0a070c4530c32 0x7bc1f989a30a7e 0x173c18689e503d2)) (q (w 0x3ce0e2833b0bee 0x21401181930071 0x11844564039811a 0x1464473408d8046) (w 0x3d601188e5011a 0x1892015c5c90055 0x41601c865b033e 0x12d40f5802b0d09))) (q (q (w 0x35944778aff07f2 0x24cc39483410ee6 0x1da43758b1f0ebe 0x17bc3b08927022e) (w 0x3d42fb85db0b92 0x188420c8cb68057 0x9cc0aa865b002a 0x1b0402c411b82aa)) (q (w 0x3d42e480830bde 0x99c4e540598bb6 0x118401a412782ee 0x1bc1c182a4806b) (w 0x5c0b6811f00a6 0x41400d85331216 0x1e3c12c879b05ea 0x1bac1a08c4b1812))))) (q (q (q (q (w 0x176c2e485ef0ed2 0x47428388af0852 0xa00bc0390cb6 0x5c0088003865a) (w 0xe443588b90106 0x754300401788c2 0x10e40788d89034a 0x74c048803d00a6)) (q (w 0x3c601180eb03b6 0x3c409b81d102a9 0x24607580910022 0x5e02c801701e9) (w 0xac57f80050d65 0x1bac0b48c4b1646 0x45c3af89330ed2 0x17242f78761124e))) (q (q (w 0x1607a85f70bb6 0x1a43ee830d064d 0x1bac230802b8072 0x176c2e485ef0ed2) (w 0x1b8407a80050106 0x15c430801700b2 0x5e2518be2800b 0x31401e8a3508a5)) (q (w 0x47400d80fb02da 0x12fc10380170cb6 0x16608d8be280af 0xc7400b818300ae) (w 0x196c28c84291822 0xe425f8207056e 0x29202bc0830292 0xf40a781550aea)))) (q (q (q (w 0x86457e89390c32 0x1fb42688be1002a 0x196c28c84291822 0x15c25f8207056e) (w 0x15e01c80050106 0x322052c32d0205 0x5b41d98041007e 0x196c08e84290036)) (q (w 0x294524807300b2 0x10a418e80170306 0x12fc103865b0a32 0x146443d800301d6) (w 0x15c01c84bf040e 0x4644644003800a 0xe425f82070006 0x14fc1134003800a))) (q (q (w 0x41c49387870c1e 0x2d9c1fd86d10db2 0x173c2fb8039097e 0x5e19d82b706e2) (w 0x38c390821f03ea 0x179c2fb87ed02b2 0x6e04188b711fa 0x1e9c49286e3024d)) (q (w 0x7141b580db0576 0x14c5ea8597012a 0x61c0be8c3d11e6 0x20c00d89730a0e) (w 0x22dc214833b0266 0xc07a80050072 0x38c10f80168037 0x6e28c801a80af)))))) (q (q (q (q (q (w 0x76c524801f00a5 0x206200fc1d3011e 0xe7417a80c90082 0xe42398cb3135e) (w 0x33c22081668083 0x302437386890912 0x2bec583860e80b3 0x249c48e84b500b2)) (q (w 0x1b940e085671266 0x30245a2818d0dc6 0x2f9c3d3806b04ce 0x23c029801d0082) (w 0x173c25f8a2915d2 0xe445b80eb113a 0xd042fb87210bc6 0xe4214850711e6))) (q (q (w 0xc07a81590106 0x1fb400d887b0dc2 0x4046b44041800a 0x1043e581630b9e) (w 0xc00280f50fda 0x19401c40418a32 0x141c012409590f6 0x76c3758d990f4e)) (q (w 0xcbc03c877b165a 0xc3424689af1536 0x22dc00480950f96 0xe42e7887b01d6) (w 0x184c246886a804b 0x1e546cc86e5124e 0x5f40bf8aa70f6e 0x19742c98d07036e)))) (q (q (q (w 0xe400d8041004a 0x173c2fb860d000a 0x232200dc0f50006 0x96002801b0b26) (w 0x9439080171151 0x17dc07a8169043e 0x83c2f188c30006 0x21b407280050036)) (q (w 0x29a00bc01b0fbe 0x6e400b865d0852 0xe400d80051192 0x12fc0b780f2802f) (w 0x5c3de85930072 0x230c44280f50006 0x23240dc886d041e 0xe00d8039000a))) (q (q (w 0xc00280311211 0x7145948b66802f 0x311443c8a8d0f4a 0x23c432c84a3036e) (w 0x178c02b401b8a12 0x960b485f70e42 0x1ca414787e900b1 0x29044e686e505f6)) (q (w 0x2a343d2818d189e 0x178c47c8899097e 0x1c8428488f109aa 0x11e407a81690bee) (w 0x6c02888b50912 0x242401c8341002e 0x11cc5f380050006 0x28f40a340418072))))) (q (q (q (q (w 0x11409e885b0376 0x21e40208d5d05ea 0x175400d8051004a 0x23e407a862d116a) (w 0xd040b4850911e2 0x231c01c80051212 0x8c00187eb002e 0x10cc08780b48037)) (q (w 0xe6c37b80070512 0x2d6c56d893b0092 0x1ca439c868d0fd2 0x1b4436a86d7018e) (w 0x21e40718b67116a 0x135444c8659036e 0x22d2003c50911e2 0x1442e78d69091a))) (q (q (w 0x5c00d87c9000e 0x3d43f581690682 0x142447885e30072 0x1e00180051212) (w 0x2ec26885f10079 0x10dc2e1817d0116 0x144316804305ea 0x6e28480391976)) (q (w 0x1014017844b0311 0x89404b809300a6 0x5dc3d28299016e 0x156c08384370036) (w 0x21e419d814b0182 0x23e444c84bf0c5a 0x3d428488f109aa 0x14445a817d1962)))) (q (q (q (w 0x1448480071976 0x5c00188c70072 0xe400188c700ca 0x2cac49d401b800e) (w 0x1e9449c806b01b6 0x13240bf8015151a 0x22c09681c5116a 0x19644cd81b710f2)) (q (w 0x96463850911e2 0x3dc0ae80d1059d 0x3cc43c80eb03ae 0x5bc00b802500a2) (w 0x12fc003801b0f92 0x23c447c889901ea 0xe400289090a12 0x1174001c003118e))) (q (q (w 0x27cc28c80031a4a 0x1605180038006 0x1e011888b0bdd 0x8c438800511bd) (w 0xc0f28026802f 0x96230886a8037 0x2f9c3c5401b8036 0x9e01c8c750f5a)) (q (w 0x9c10986190079 0xbd40b780b30742 0x1da4375887706da 0x172462d8c4b182e) (w 0x12fc19d8005011a 0xc13480290072 0x6e012801b1822 0xe0c25d8125088d))))))) (q (q (q (q (q (q (w 0x1c2c1d9805d095e 0x2b8c5dd869705ce 0x4d436987870f02 0x1e3c085842b04ca) (w 0x1e9c3fd813101c6 0x6ac27a87ed02b2 0x175425f820711fa 0x239c26a8039116e)) (q (w 0xcec2ae83f30392 0x5ea012c0230006 0x9437189330aa6 0xdc40ba833b0006) (w 0x1b2012c01b10f6 0x4244e587ed0272 0x9e00182690072 0x12d433881850771))) (q (q (w 0x68c0e185b50976 0x175400180c303fe 0x288450d824e805f 0x1b406d893b0bfe) (w 0x1fb409c84530f96 0x1a2456a8b27005e 0x249449987290d4e 0x9c37186e50dce)) (q (w 0xe41d088b70baa 0x23f4473802906e2 0x1447982690676 0x94011887b0006) (w 0xe425f801b040e 0x21aa012c0350037 0x159417d830b0482 0xb940a1869d0ec2)))) (q (q (q (w 0x1b8443889dd18b6 0x17dc1b880030b0a 0xa401280230b8e 0x60406e40258036) (w 0x197c01c88b70266 0x18b400185850c1a 0x9e00184f50f4e 0x27ac6d48c6d00a9)) (q (w 0x1b9449989270eca 0x14d42e785f70dc6 0xcec45b80270006 0x9447388fd10f6) (w 0x8c1b880290036 0x24417a878e8037 0x2004027402581e2 0x157426a87251992))) (q (q (w 0x24cc4c887610e52 0x316c3b387510ebe 0x172a013c0030bb6 0xe840f94029804a) (w 0x3dc001858508a6 0x424008802f8046 0x4600d80030052 0x443738989000d)) (q (w 0xbc3f640118bb6 0x6c00180250212 0xe425f8011040e 0x6c4030802c804b) (w 0xb2c06d8a491276 0x5543e581d102f2 0x74c0788071116e 0xa42014c0eb03b6))))) (q (q (q (q (w 0x3e45a481dd1272 0x3ac00185850c5a 0x65c21087a6805b 0x23c00080c90302) (w 0x600180390946 0xbe0b380db08a5 0x15ea000c12f0001 0x2f42e08155058e)) (q (w 0xdec01f844d0192 0x2b141d98103044a 0x3ac001858500e6 0xb40298a450116) (w 0x1e9a01ac039148e 0x46558035005e 0x71c479802d00a6 0xadc370800901d6))) (q (q (w 0x291c45b86a7113a 0x1b8c4c888e715c6 0x9437386890052 0x4400184bf040e) (w 0x601180390036 0x2b8c00080df0fd9 0x94371899111ce 0x8c001801b0022)) (q (w 0x1f0412087ba8003 0x2ba4394807d0b2a 0xbd417d830b0ec2 0x1c27f84bb0aca) (w 0x16144778d650f5e 0x176c30680090006 0xd040e981db0b8e 0x334c03440118046)))) (q (q (q (w 0x6446d4869d194e 0x16544f5808d0a6a 0x1ca44938751163e 0x1da43b087670dd6) (w 0xc01c80070022 0x183415b86e10012 0x42e385db0bee 0x1f02003c0230036)) (q (w 0xac12087e300ca 0x312c15b86e10072 0xbec18680d50e32 0x350c2e382690ed6) (w 0x6c00487690dd6 0x34243b087290b2a 0x1c000860d0bb6 0x1f2003c0230006))) (q (q (w 0x1f2c02d801f0016 0x1e44f282f5061a 0x161431681db03a6 0x14d42e785f70012) (w 0x2e011800311ce 0x36a46538cc319a5 0x1b9437489270ea2 0x1f2c03287ed0212)) (q (w 0x227401c88b714c2 0x210c2fb80090e42 0x14d42e7800b04d2 0x1c011800311ce) (w 0x6c15b86e10002 0x16d41f8888e8003 0x24ec127892d03ce 0x249439486890ea2)))))) (q (q (q (q (q (w 0x30c2ea820b0226 0x1b9c37481bf01c6 0x22bc05986e30dca 0x12fc0d9810910e6) (w 0xdc400182690072 0x144164007802e 0x36c49d400b90d6 0x24e403586890023)) (q (w 0x272c00a87a30dce 0x13440b784c902fe 0x12fc00287e50166 0x6e00182690072) (w 0x111c21084db1511 0x1a2c38586650ea2 0x10bc06d893b0d0e 0x1e5456e893900d6))) (q (q (w 0x28cc0bf8473002a 0x4e426884c90f6e 0x175400d88730fae 0x5c04580070016) (w 0xc44cd81b704d2 0x142400180510cb2 0x2003c0390bda 0x2c9c2ff40158062)) (q (w 0x1a9c2f380e30e42 0x21cc12488df124a 0x42424186e30dce 0x9a42fb81690682) (w 0x237a00bc0230006 0x8c00188710076 0x1a9459380e68037 0x29c435982410da2)))) (q (q (q (w 0x92418585650ac6 0xcec002852b0276 0x14d442185850bce 0x1600182690b9e) (w 0xe5c17a819701c1 0x35c449e891f0f6e 0x21cc3eb855d02a6 0x6c2e78535000a)) (q (w 0xdc400a8269002e 0x17dc2f685090006 0x1f8a002c001000e 0x223446f81c70282) (w 0xc413480090a12 0x400282b70dc2 0x34ca00ac0230006 0x249c3a88da900aa))) (q (q (w 0x1b943748891115e 0x210c1a0810916fa 0xc1348b430a6a 0x334c3ee40178046) (w 0x50449f885907ea 0x35c41af811506ea 0x14d442185e309aa 0x1c8400b82691686)) (q (w 0x542fb80090006 0x1415b86e10062 0x8c0008509000e 0x298455d84528037) (w 0x1f9445780f700ca 0x14d439080170036 0x243708031002a 0x1c2fb8005056e))))) (q (q (q (q (w 0xc01c80010a12 0x1d443088c88003 0x28dc60540058002 0x4fc0a1879d08e6) (w 0x18b4464865f182e 0xcec2f385850072 0x1429a85cf0c1a 0x8c00088bf0006)) (q (w 0xbec1f7805c800f 0x2df41e3804704ca 0x157426a8d7106be 0x14d400385091182) (w 0x22fc00180050bee 0x8c19d80011186 0x2302003c00110da 0x1da4375802703ca))) (q (q (w 0x23242ed85c90bde 0x446188bf00ea 0x8c0038009056e 0xc2c12088a8802b) (w 0x1d8434e856505f6 0x176c2f782e50286 0x173c2fb88c3110a 0x22fc00180150a6a)) (q (w 0x13f200bc0230002 0x27945be82fb0616 0x2a1c0de82cb065e 0x178c2ae84d506be) (w 0x173c29a8017041e 0xc0ed80150bee 0xadc00088c3117e 0x8c003800901d6)))) (q (q (q (w 0x4fc02a88a8802b 0x1c84461888505ca 0x210c2fb80070012 0x445f85cf0a6a) (w 0x14001801504d2 0xbd402240178046 0x2324107809f127a 0x541348005002e)) (q (w 0x18b400088bf000e 0x3a2000c0230006 0x2002c6670d32 0x3494000400788ba) (w 0x5e0188015800e 0x400384590015 0x30c45a9400b802e 0x2ef4103401b8046))) (q (q (w 0x75c0038039097e 0x5ca003c00b002a 0x2b2404786e71376 0x14c02282f514fa) (w 0x7843a987e301da 0x51c0cc82cb037a 0x14240758483065e 0x12e4306801503ae)) (q (w 0x400b800304d2 0x8c0058009000e 0x5428480011b5e 0x8c06b88e68003) (w 0x69c38940038002 0x19345848037001e 0x2e000810c800f 0x1c00ac2030395)))))))) (q (q (q (q (w 0x243c48884e9032a 0x8c00082111192 0x1c0ab8014800f 0x2324487891109d2) (w 0x349400082110016 0x126c20040078016 0x2dc5f380ad0036 0x1fec1b581810856)) (q (w 0x4c403382590f4e 0x84447e83710672 0x7ec484887b042a 0x232448886dd0152) (w 0x5600080070016 0x6c40af812301c1 0x2ec61880bf001e 0x5e0fd817d01fa))) (q (q (w 0x2f9c5d884730b45 0x1b943d38925124e 0xce400a80670dc6 0x242429a80170fda) (w 0x1b7405481fb042a 0x232448888fd06e2 0x2c43d85e90422 0x560008003000e)) (q (w 0x17ec65f800517a5 0x1dbc3ba89910e56 0x7dc30a8387087a 0x20c48485350ffe) (w 0x1b4655830d091a 0x135410880150f96 0x23f400180070b9e 0x4005887b0bd2)))) (w 0x7 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,127),(1,1116992770058928168),(2,32038674249289998237212676),(4,1499169),(5,2031737),(6,631425893744300613673848070185),(7,14631420108),(8,1261090914496126984),(9,5192928284428276736204644489552054),(12,2089081),(16,8456708180),(17,229),(24,2039848),(28,224),(37,270246216762384413),(38,124829523506647393477517350),(40,138555177050236),(41,9798992004),(47,140204712927438),(49,37780702935056715215937544),(50,1013428125940572317),(55,9799082121),(59,7010591510958326538280),(61,72845455256518530608234632),(65,1974312),(66,1835104),(67,9408668240540165390376),(68,119860929085644),(69,15101280465),(71,10537312390),(76,1148554810285105371),(77,126452293902438),(80,9408961005855784575124),(83,1153045213624918173),(85,102815344337044),(87,1441214006856851487),(88,136903559970901),(92,14429626515),(93,1080982118740500612),(94,101167016476820),(95,8302016736098920956061),(97,508936997214404639),(98,103366442500244),(100,103366039732372),(101,1153061707440644256),(102,103366442385556),(105,10537312389),(108,1873559571419963424),(117,1499315),(119,12416606357),(120,1139528915842687016),(126,9408852907918982635677),(127,136353804173398),(129,14430077078),(144,1148550411231617196),(145,12685000861),(158,136901815623844),(169,37783101291044111454117917),(170,16980091054),(178,140203236450511),(181,140204713058529),(185,136901479923860),(186,136347495743528),(188,101167352111254),(199,9408807852129016660127),(201,125350835830825),(202,15436906723),(204,136901949841543),(206,1148536114828992671),(212,9408979024653212639352),(214,11611185192),(216,11074052136),(221,1026915284114505769),(230,140204444491959),(233,118209782013992),(235,16711622839),(237,12416639016),(240,1035923583015108649),(241,77077323003640865147314333),(242,1892392),(249,1117024664420122665),(251,2535568626638510956890274725855252),(253,1148550411231879325),(257,77078356133924276428005558),(258,77077544414117043620905126),(259,138546787582048),(263,117655798071382),(264,16644030548),(268,1139534415615680711),(271,4612217475622701891606),(284,1711436586065502237),(287,140204713033953),(288,567611759503734255396903468784800263159852),(290,47192624274219782528588158063958294559),(309,1333127614860410897),(440,1491011),(481,1153060058173137052),(502,9445877019147964252286),(541,9224389970231691722901),(631,77078208559970587239489656),(778,1711436585126035516),(838,3514649),(842,3547421),(888,3318087),(897,1143994579432841342),(917,3449189),(936,3481969),(959,16711024724),(1028,1148554809277931665),(1039,15385147569556372815908),(1046,8053899348),(1066,7674737338108901113989),(1074,17046683769),(1194,1013431426018943109),(1209,14429708423),(1229,139104932864219),(1231,34155954712645874571542550),(1243,15503941847),(1300,14429905031),(1310,139650795937950),(1316,9150553435095270719608),(1318,633902378433400178371527975068),(1320,292188005484523999757662027814),(1321,138555176222816),(1328,4612194984564613259293),(1350,131951059410985),(1351,11843372712352746872892),(1365,1135033560404377661),(1380,1441214007192395808),(1385,14056914436754229215254),(1389,108203214751036998244818985),(1391,15503909074),(1396,14429905043),(1451,31133566412661804285370376),(1458,968389380820680850),(1486,13577366650333441073193),(1491,287234733911821991750637264932),(1500,140752589545632),(1502,139104932864184),(1503,140204444491960),(1524,123709823377553),(1525,12027664488512300064777),(1544,136351858475049),(1560,123708816752797),(1567,1080987620459790493),(1584,279808000370424893023302664236),(1602,1819512527802261548),(1607,7637672709877039988872),(1621,1116978477548609557),(1623,1013422629388877957),(1624,14429708435),(1647,1657386792662171695),(1706,1071983719068778662),(1728,140752589152401),(1730,8707854109071897763973),(1738,16644751480)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2752789 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x400184590421 0x3ac1a980768007 0x554078400783b6 0x6c45248086802b) (w 0x448881db035a 0x23c09180cc802f 0x14c21c844e8037 0x2c07f81d31492)) (q (w 0x337a00fc0010006 0x44410b800518c2 0x914094812b09be 0xe1434a872b0ea2) (w 0x7dc3bd87750eee 0x2448485350c2a 0x175426a889d11fa 0x32ac0ce87ed11ce))) (q (q (w 0x6c3e5848d061a 0x243c0ed81d3002e 0x84400380ff002a 0x74001800b1222) (w 0x20c0118001003e 0xe000821108b2 0x400181e50135 0x140018174800b)) (q (w 0x1dfc10840038062 0x207c06c40058002 0x21c40a98872800f 0x2e011800306e2) (w 0x65410186030875 0x29c3ee40158046 0x22e40a980c30f76 0x22c43581c5002a)))) (q (q (q (w 0x2645df81cd01de 0x142401c86530142 0x22ec41688ad1102 0x142c282110042) (w 0x1600080230006 0x565dc89550999 0x5e00088651221 0x1e9c035826700c5)) (q (w 0x71402587ed1b02 0x1f2c10388f3061a 0x7ec0b586550a0e 0x6e00184bf0032) (w 0x8fc02f85770025 0xe400c890f0c9e 0x22200ec023002e 0xe844db8165195e))) (q (q (w 0x156c6aa401f95be 0x23cc5ce8adf0742 0x1ba40de81c50ea2 0x242447380af0186) (w 0x8c00180190036 0x22c05f88548043 0x32c40f1817d0176 0x843f680fd12e6)) (q (w 0x14d46088a610f96 0x21ec00d8909003a 0x5c00c803911ce 0x6e0118003000a) (w 0x274040806f00f5 0x32c0f0818f0306 0x48432a83c303f2 0x10a40d4850703f6))))) (q (q (q (q (w 0x2ba402980eb0032 0xc01c80171452 0x8c0f98002803b 0x32411682048043) (w 0x2f405582c71b0a 0x22c00789550066 0x59400f85c108a6 0x8456f83a1136e)) (q (w 0x14d453087cb011e 0x74484800d040e 0x3ac5148ae900a6 0xe425f88e70036) (w 0xc00280170032 0x5c00c8d950046 0xc5478ac8801b 0x11240c988dc801f))) (q (q (w 0x5e00080230006 0x560be80150175 0x243400a80c30fe1 0x23dc43f81c50a32) (w 0x5600080030a12 0x1aac229868d0021 0x1324035826b0432 0xfb40bf808b0f56)) (q (w 0x30c52987f11336 0x243447588a502a6 0x23dc0e284bf0a32 0x400180050a12) (w 0x5c00a87cd0046 0x46000800d10fe 0x1cd40f68beb15b5 0x321412086f10d4a)))) (q (q (q (w 0x2e9c0cd899f043e 0x29442b0855f0baa 0x135413485e90a6a 0x560028003038a) (w 0x1c0c03f8c8f187d 0x540bb87ab17d2 0x5f4618810301b6 0x25cc65887cd00a6)) (q (w 0x30c02887f102a6 0x241422480110cb2 0x146448688eb114a 0x23dc43f81c5002e) (w 0xc000800d0a12 0xbd400340118046 0x3ac0b980c5032e 0x1e00181d70012))) (q (q (w 0x28f409181bb0279 0x34c07c819902f2 0x1f340328007011e 0x75c5de805102a6) (w 0x146448680170022 0x142445288eb11ee 0x40118003001a 0x2628c800c800f)) (q (w 0x8c00184490325 0x7145694011810a 0x21c446f87c10472 0x5601180050006) (w 0x1d2c5ce806b0f49 0x17a40e28b57009a 0x2aac00740178006 0x2c3db400f91e2)))))) (q (q (q (w 0x54007801710f2 0x54454686470ab6 0x2d941cb80db1012 0x16f42fa844d089e) (w 0x32c52680b902c2 0x4c02884ef0142 0x194c2f685090012 0x1c0088bbf03ae)) (q (w 0x1e0118003001a 0x30c3de80a70fbd 0x714045853514c2 0x14644368099118e) (w 0x22fc3298bbf03ae 0x2c42f688cd041e 0xc01c800d000e 0x11640008023000a))) (w 0xa 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h28 h32 h44 h64 h76 h100 h106 h111 h116 h122 h123
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2752789 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3991,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1065 85),(R u101 Z1997 101),(R u57 Z3124 57)⟩,⟨⟨Z285,(R Z4081 u106 106),Z285,Z285⟩,(R u57 Z1239 57),Z2342,Z3399⟩,⟨⟨(R u12 Z570 12),Z4158,(R u12 Z570 12),(R u12 Z570 12)⟩,Z1510,(R u116 (R u100 Z2676 100) 116),Z3665⟩,⟨Z818,(R u101 (R u65 Z1704 65) 101),Z2855,Z3882⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4010,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1103 85),(R u100 Z2049 100),Z3204⟩,⟨⟨Z378,Z4099,Z378,Z378⟩,(R Z1311 u28 28),Z2370,Z3501⟩,⟨(R Z670 u69 69),Z1544,(R u116 Z2695 116),Z3761⟩,⟨Z899,(R u100 Z1799 100),(R u57 Z2917 57),Z3910⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4028,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1144 21),(R u44 Z2130 44),(R (R Z3258 u111 111) u123 123)⟩,⟨⟨(R u12 Z462 12),Z4126,(R u12 Z462 12),(R u12 Z462 12)⟩,(R Z1365 u28 28),Z2437,Z3557⟩,⟨Z720,(R u32 Z1563 32),Z2771,Z3816⟩,⟨Z943,(R u101 Z1894 101),(R u121 Z2942 121),Z3953⟩⟩,⟨⟨⟨Z141,Z4047,Z141,Z141⟩,(R u32 Z1193 32),(R u44 (R u12 Z2239 12) 44),(R Z3314 u96 96)⟩,⟨⟨(R u12 Z517 12),Z4142,(R u12 Z517 12),(R u12 Z517 12)⟩,(R (R Z1445 u76 76) u96 96),(R Z2565 u52 52),Z3613⟩,⟨Z777,(R u32 Z1609 32),Z2813,Z3859⟩,⟨Z985,(R u101 Z1935 101),(R u57 Z3003 57),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3997,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1073 85),Z2019,(R u121 Z3143 121)⟩,⟨⟨(R Z298 u69 69),Z4085,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u57 Z1251 57),Z2346,Z3434⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z4162,(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,(R u32 Z1514 32),(R u116 (R u100 Z2681 100) 116),Z3690⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1734 u36 36),(R (R Z2880 u52 52) u64 64),Z3896⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4014,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1108 85),(R u100 Z2054 100),(R Z3209 u122 122)⟩,⟨⟨Z402,(R Z4114 u106 106),Z402,Z402⟩,Z1325,(R Z2380 u106 106),Z3512⟩,⟨Z694,(R Z1549 u96 96),(R u37 (R u21 Z2720 21) 37),Z3776⟩,⟨Z906,Z1811,(R u57 Z2921 57),Z3916⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4032,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1158 85),Z2170,(R (R Z3263 u111 111) u123 123)⟩,⟨⟨(R u12 Z473 12),Z4130,(R u12 Z473 12),(R u12 Z473 12)⟩,Z1384,(R (R Z2482 u108 108) u111 111),Z3568⟩,⟨Z724,Z1579,Z2790,Z3825⟩,⟨Z954,Z1905,(R u57 Z2948 57),Z3957⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4052,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u32 Z1200 32),(R u37 Z2278 37),Z3321⟩,⟨⟨(R u12 Z522 12),Z4146,(R u12 Z522 12),(R u12 Z522 12)⟩,(R u21 Z1461 21),Z2594,Z3617⟩,⟨(R u32 (R u12 Z783 12) 32),(R (R u32 (R Z1629 u28 28) 32) u64 64),Z2824,Z3864⟩,⟨(R (R Z1011 u28 28) u52 52),(R u101 Z1941 101),(R u57 Z3014 57),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4001,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1078 21),(R Z2033 u36 36),(R Z3180 u64 64)⟩,⟨⟨Z334,Z4089,Z334,Z334⟩,(R u121 Z1271 121),Z2351,Z3452⟩,⟨⟨Z621,Z4166,Z621,Z621⟩,Z1518,(R u116 (R u100 Z2685 100) 116),Z3726⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z1754 100),(R (R Z2885 u52 52) u64 64),Z3900⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4018,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1129,(R u57 Z2070 57),Z3231⟩,⟨⟨(R u1 Z408 1),(R Z4118 u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1338 u122 122),Z2392,Z3519⟩,⟨Z705,(R u32 Z1554 32),(R u101 (R u85 Z2746 85) 101),Z3783⟩,⟨Z923,(R u116 (R u100 Z1854 100) 116),(R u57 Z2925 57),Z3942⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4039 u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1168 85),(R (R Z2220 u108 108) u123 123),Z3295⟩,⟨⟨Z491,Z4134,Z491,Z491⟩,(R Z1392 u123 123),(R (R Z2486 u108 108) u111 111),Z3574⟩,⟨Z756,Z1596,Z2796,Z3829⟩,⟨Z967,(R u37 Z1909 37),(R u57 Z2952 57),Z3962⟩⟩,⟨⟨⟨Z179,Z4057,Z179,Z179⟩,Z1214,(R Z2325 u111 111),Z3327⟩,⟨⟨Z554,Z4150,Z554,Z554⟩,(R u85 Z1487 85),(R Z2619 u52 52),Z3635⟩,⟨(R u12 Z790 12),Z1659,Z2840,Z3874⟩,⟨(R u116 Z1019 116),(R u37 Z1960 37),(R u116 Z3096 116),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4006,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1083 21),Z2045,(R Z3184 u64 64)⟩,⟨⟨Z346,Z4095,Z346,Z346⟩,Z1288,Z2358,Z3488⟩,⟨Z648,Z1532,(R u116 (R u100 Z2690 100) 116),Z3747⟩,⟨Z894,Z1784,Z2909,Z3905⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4024,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1140 21),(R u121 Z2106 121),(R Z3235 u64 64)⟩,⟨⟨(R u65 Z441 65),(R Z4122 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1358,Z2401,Z3525⟩,⟨Z711,(R u32 Z1559 32),Z2766,Z3789⟩,⟨Z931,(R u37 (R Z1888 u5 5) 37),(R u57 Z2929 57),Z3948⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4043,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1182,(R u44 (R u12 Z2227 12) 44),Z3302⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4138,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,Z1429,Z2541,Z3579⟩,⟨(R Z773 u111 111),(R Z1600 u96 96),Z2802,Z3835⟩,⟨Z979,(R u37 Z1913 37),(R u57 Z2956 57),Z3967⟩⟩,⟨⟨⟨Z247,Z4061,Z247,Z247⟩,(R Z1230 u96 96),Z2335,Z3339⟩,⟨⟨Z558,Z4154,Z558,Z558⟩,(R u32 Z1503 32),Z2639,Z3645⟩,⟨(R u32 (R u12 Z796 12) 32),(R u37 (R u1 Z1678 1) 37),Z2850,Z3878⟩,⟨(R u85 Z1060 85),(R u37 Z1972 37),(R u57 Z3111 57),Z3984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3992,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1066 85),(R u101 Z2000 101),(R u121 Z3132 121)⟩,⟨⟨Z287,(R Z4082 u106 106),Z287,Z287⟩,(R u57 Z1242 57),Z2343,Z3403⟩,⟨⟨(R u44 (R u12 Z572 12) 44),Z4159,(R u44 (R u12 Z572 12) 44),(R u44 (R u12 Z572 12) 44)⟩,(R u32 Z1511 32),(R u116 Z2677 116),Z3666⟩,⟨(R (R Z824 u76 76) u96 96),Z1712,Z2856,Z3883⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4011,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1104 85),(R u100 Z2050 100),(R Z3205 u122 122)⟩,⟨⟨Z379,Z4100,Z379,Z379⟩,(R Z1312 u28 28),Z2371,Z3508⟩,⟨Z671,Z1545,(R u37 (R u21 Z2710 21) 37),Z3762⟩,⟨Z901,(R u100 Z1800 100),(R u57 Z2918 57),Z3911⟩⟩,⟨⟨⟨Z87,Z4029,Z87,Z87⟩,Z1154,(R u44 Z2132 44),(R Z3259 u123 123)⟩,⟨⟨(R u12 Z463 12),Z4127,(R u12 Z463 12),(R u12 Z463 12)⟩,(R Z1366 u28 28),(R Z2459 u64 64),Z3563⟩,⟨Z721,Z1566,Z2776,Z3817⟩,⟨Z944,(R u101 Z1895 101),(R u121 Z2944 121),Z3954⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4048,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u32 Z1196 32),(R u44 (R u12 Z2242 12) 44),Z3317⟩,⟨⟨(R u12 Z518 12),Z4143,(R u12 Z518 12),(R u12 Z518 12)⟩,(R (R Z1446 u76 76) u96 96),(R Z2567 u52 52),Z3614⟩,⟨(R u12 Z778 12),(R u32 Z1614 32),Z2814,Z3860⟩,⟨Z989,(R u101 Z1936 101),(R u57 Z3010 57),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3998,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2021,(R u121 Z3144 121)⟩,⟨⟨Z309,Z4086,Z309,Z309⟩,Z1256,Z2347,Z3436⟩,⟨⟨(R u44 (R u12 Z583 12) 44),Z4163,(R u44 (R u12 Z583 12) 44),(R u44 (R u12 Z583 12) 44)⟩,(R u32 Z1515 32),(R u116 Z2682 116),Z3708⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1735 u36 36),(R (R Z2881 u52 52) u64 64),Z3897⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4015,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1109 85),(R u100 Z2055 100),(R Z3210 u122 122)⟩,⟨⟨Z403,(R Z4115 u106 106),Z403,Z403⟩,Z1331,Z2385,Z3514⟩,⟨Z697,(R Z1550 u96 96),(R u101 (R u85 Z2736 85) 101),Z3778⟩,⟨Z908,Z1817,(R u57 Z2922 57),Z3917⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4033,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1159 85),Z2211,Z3291⟩,⟨⟨(R u12 Z474 12),Z4131,(R u12 Z474 12),(R u12 Z474 12)⟩,(R Z1389 u123 123),(R (R Z2483 u108 108) u111 111),Z3569⟩,⟨Z747,Z1591,Z2793,Z3826⟩,⟨Z956,(R u37 Z1906 37),(R u57 Z2949 57),Z3958⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4054 u106 106),(R u12 Z158 12),(R u12 Z158 12)⟩,Z1201,Z2299,Z3322⟩,⟨⟨Z538,Z4147,Z538,Z538⟩,Z1470,(R Z2615 u52 52),Z3619⟩,⟨(R u32 Z785 32),(R (R u32 Z1630 32) u64 64),Z2829,Z3866⟩,⟨(R (R Z1013 u28 28) u52 52),Z1957,(R u57 Z3015 57),Z3977⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4002,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1080 21),(R u100 Z2042 100),(R Z3181 u64 64)⟩,⟨⟨Z335,Z4090,Z335,Z335⟩,(R u121 Z1274 121),Z2352,Z3456⟩,⟨⟨Z622,Z4167,Z622,Z622⟩,Z1519,(R u116 (R u100 Z2687 100) 116),Z3735⟩,⟨(R u85 (R u65 Z873 65) 85),Z1757,(R u116 Z2891 116),Z3901⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4020,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1130 21),(R u57 Z2074 57),(R Z3232 u64 64)⟩,⟨⟨(R u1 Z417 1),(R Z4119 u106 106),(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1339 u122 122),Z2394,Z3521⟩,⟨Z706,(R u32 Z1556 32),Z2753,Z3784⟩,⟨Z926,(R (R u100 Z1866 100) u108 108),(R u57 Z2926 57),Z3943⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4040,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1170 85),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3296⟩,⟨⟨Z502,Z4135,Z502,Z502⟩,(R Z1393 u123 123),(R Z2487 u108 108),Z3575⟩,⟨Z761,Z1597,Z2797,Z3830⟩,⟨Z970,(R u37 Z1910 37),(R u57 Z2953 57),Z3963⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4058,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1218,Z2329,Z3328⟩,⟨⟨Z555,Z4151,Z555,Z555⟩,Z1496,Z2620,Z3639⟩,⟨(R u32 Z791 32),(R u37 (R u1 Z1666 1) 37),Z2841,Z3875⟩,⟨Z1036,(R u37 Z1961 37),(R (R (R Z3101 u108 108) u122 122) u123 123),Z3981⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4007,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1085 21),Z2046,Z3186⟩,⟨⟨(R Z349 u69 69),Z4096,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1305,Z2359,Z3491⟩,⟨Z650,Z1533,(R u116 Z2691 116),Z3752⟩,⟨Z896,(R Z1787 u36 36),(R u57 Z2914 57),(R Z3907 u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4025,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1141 21),(R Z2112 u106 106),(R Z3236 u64 64)⟩,⟨⟨(R u65 Z443 65),(R Z4123 u106 106),(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1362 u28 28),Z2402,Z3534⟩,⟨Z715,(R u32 Z1560 32),Z2767,Z3791⟩,⟨Z932,(R u101 Z1889 101),(R u121 Z2939 121),(R Z3950 u106 106)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4044,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u32 Z1187 32),(R u44 (R u12 Z2230 12) 44),Z3304⟩,⟨⟨Z512,Z4139,Z512,Z512⟩,Z1435,Z2560,Z3591⟩,⟨(R Z774 u111 111),(R Z1601 u96 96),Z2806,Z3841⟩,⟨Z980,(R u37 Z1914 37),(R u57 Z3000 57),Z3968⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4062,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1233 u96 96),Z2336,Z3341⟩,⟨⟨(R Z559 u76 76),Z4155,(R Z559 u76 76),(R Z559 u76 76)⟩,(R u32 Z1504 32),(R Z2646 u123 123),Z3649⟩,⟨Z805,(R u101 (R u65 Z1692 65) 101),Z2851,Z3879⟩,⟨(R u85 Z1061 85),(R u101 Z1985 101),(R u57 Z3112 57),Z3985⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z3995 u106 106),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 Z1068 85),(R Z2009 u111 111),(R u121 Z3137 121)⟩,⟨⟨Z288,Z4083,Z288,Z288⟩,(R u57 Z1245 57),Z2344,Z3428⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z4160,(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,(R u32 Z1512 32),(R u116 Z2678 116),Z3668⟩,⟨Z830,Z1729,Z2859,Z3884⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4012,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1105 85),Z2051,(R Z3206 u122 122)⟩,⟨⟨Z400,Z4101,Z400,Z400⟩,(R Z1314 u28 28),Z2375,Z3509⟩,⟨Z681,Z1546,(R u37 (R u21 Z2716 21) 37),Z3763⟩,⟨Z903,Z1808,(R u57 Z2919 57),Z3914⟩⟩,⟨⟨⟨Z88,Z4030,Z88,Z88⟩,(R u85 Z1156 85),Z2135,(R (R Z3260 u111 111) u123 123)⟩,⟨⟨(R u12 Z471 12),Z4128,(R u12 Z471 12),(R u12 Z471 12)⟩,Z1373,Z2475,Z3564⟩,⟨Z722,Z1571,Z2777,Z3820⟩,⟨Z945,(R u101 Z1898 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3955⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4049,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u32 Z1197 32),(R u44 (R Z2244 u36 36) 44),Z3318⟩,⟨⟨(R u12 Z519 12),Z4144,(R u12 Z519 12),(R u12 Z519 12)⟩,(R u21 Z1449 21),(R u116 Z2579 116),Z3615⟩,⟨(R u32 Z780 32),(R u32 (R Z1627 u28 28) 32),Z2815,Z3861⟩,⟨Z990,(R u101 Z1939 101),(R u57 Z3011 57),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3999,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1076,Z2025,Z3158⟩,⟨⟨Z331,Z4087,Z331,Z331⟩,(R u121 Z1265 121),Z2348,Z3437⟩,⟨⟨(R (R u12 Z586 12) u28 28),Z4164,(R (R u12 Z586 12) u28 28),(R (R u12 Z586 12) u28 28)⟩,(R u32 Z1516 32),(R u116 (R u100 Z2683 100) 116),Z3710⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1750 100),(R Z2883 u64 64),Z3898⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4016,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1111 85),Z2057,Z3211⟩,⟨⟨Z404,(R Z4116 u106 106),Z404,Z404⟩,(R Z1336 u122 122),Z2390,Z3515⟩,⟨Z698,(R Z1552 u96 96),(R u101 (R u85 Z2742 85) 101),Z3780⟩,⟨Z920,(R u116 (R u100 Z1847 100) 116),(R u57 Z2923 57),Z3940⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4036,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1166 85),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3292⟩,⟨⟨(R u12 Z475 12),Z4132,(R u12 Z475 12),(R u12 Z475 12)⟩,(R Z1390 u123 123),(R (R Z2484 u108 108) u111 111),Z3570⟩,⟨Z751,Z1592,Z2794,Z3827⟩,⟨Z957,(R u37 Z1907 37),(R u57 Z2950 57),Z3960⟩⟩,⟨⟨⟨Z173,Z4055,Z173,Z173⟩,(R u32 Z1202 32),(R u101 Z2311 101),Z3325⟩,⟨⟨Z550,Z4148,Z550,Z550⟩,(R u85 Z1475 85),(R Z2616 u52 52),Z3620⟩,⟨(R u32 Z787 32),(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2832,Z3868⟩,⟨(R (R Z1014 u28 28) u52 52),Z1958,Z3052,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4003,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1081 21),(R u100 Z2043 100),(R Z3182 u64 64)⟩,⟨⟨Z336,Z4092,Z336,Z336⟩,(R u121 Z1277 121),Z2353,Z3458⟩,⟨Z645,Z1520,(R u116 Z2688 116),Z3742⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1763 u106 106),(R u116 Z2897 116),Z3902⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4021,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1131 21),(R u57 Z2083 57),(R Z3233 u64 64)⟩,⟨⟨Z429,(R Z4120 u106 106),Z429,Z429⟩,(R Z1340 u122 122),Z2398,Z3522⟩,⟨Z707,(R u32 Z1557 32),Z2764,Z3786⟩,⟨Z927,(R u37 Z1873 37),(R u57 Z2927 57),Z3944⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4041,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1171 85),(R (R Z2222 u111 111) u123 123),Z3298⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4136,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,Z1422,(R u57 Z2490 57),Z3577⟩,⟨Z764,Z1598,Z2799,Z3832⟩,⟨Z971,(R u37 Z1911 37),(R u57 Z2954 57),Z3964⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4059,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1220,Z2332,Z3331⟩,⟨⟨Z556,Z4152,Z556,Z556⟩,Z1500,(R u116 Z2626 116),Z3641⟩,⟨(R u32 Z793 32),(R u37 (R u1 Z1672 1) 37),Z2842,Z3876⟩,⟨(R u21 Z1044 21),(R u37 Z1969 37),Z3105,Z3982⟩⟩⟩,⟨⟨⟨⟨Z35,Z4008,Z35,Z35⟩,(R u21 Z1086 21),Z2047,Z3187⟩,⟨⟨(R Z352 u69 69),Z4097,(R Z352 u69 69),(R Z352 u69 69)⟩,(R Z1309 u28 28),Z2365,Z3495⟩,⟨(R Z665 u69 69),Z1536,(R u116 (R u100 Z2692 100) 116),Z3753⟩,⟨Z897,(R u100 Z1796 100),(R u57 Z2915 57),Z3908⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4026,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1142 21),(R u44 Z2119 44),Z3239⟩,⟨⟨Z455,Z4124,Z455,Z455⟩,(R Z1363 u28 28),Z2404,Z3540⟩,⟨Z718,(R u32 Z1561 32),Z2768,Z3792⟩,⟨Z936,(R u101 Z1890 101),(R u121 Z2940 121),Z3951⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4045,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u32 Z1190 32),(R u44 (R u12 Z2233 12) 44),Z3307⟩,⟨⟨(R u12 Z513 12),Z4140,(R u12 Z513 12),(R u12 Z513 12)⟩,(R (R Z1441 u76 76) u96 96),(R Z2562 u52 52),Z3602⟩,⟨(R Z775 u111 111),(R Z1603 u96 96),Z2811,Z3854⟩,⟨Z982,(R u101 Z1933 101),(R u57 Z3001 57),(R Z3970 u106 106)⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4063,(R Z272 u5 5),(R Z272 u5 5)⟩,(R Z1234 u96 96),Z2339,Z3378⟩,⟨⟨(R Z560 u76 76),Z4156,(R Z560 u76 76),(R Z560 u76 76)⟩,Z1506,(R u116 Z2674 116),Z3661⟩,⟨Z807,(R u101 (R u65 Z1698 65) 101),Z2852,Z3880⟩,⟨(R u85 Z1062 85),(R u101 Z1987 101),(R u57 Z3117 57),Z3986⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3996 u106 106),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1069 85),Z2011,(R u121 Z3138 121)⟩,⟨⟨Z291,Z4084,Z291,Z291⟩,(R u57 Z1248 57),Z2345,Z3433⟩,⟨⟨(R u44 (R u12 Z578 12) 44),Z4161,(R u44 (R u12 Z578 12) 44),(R u44 (R u12 Z578 12) 44)⟩,(R u32 Z1513 32),(R u116 (R u100 Z2679 100) 116),Z3670⟩,⟨(R u21 (R u1 Z836 1) 21),Z1732,Z2863,Z3886⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4013,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1107 85),Z2052,(R Z3207 u122 122)⟩,⟨⟨Z401,Z4102,Z401,Z401⟩,Z1317,(R Z2377 u106 106),Z3510⟩,⟨Z687,(R Z1547 u96 96),(R u37 (R u21 Z2719 21) 37),Z3775⟩,⟨Z904,Z1809,(R u57 Z2920 57),Z3915⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4031,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1157 85),Z2142,(R (R Z3262 u111 111) u123 123)⟩,⟨⟨(R u12 Z472 12),Z4129,(R u12 Z472 12),(R u12 Z472 12)⟩,Z1375,Z2476,Z3566⟩,⟨Z723,Z1572,Z2778,Z3823⟩,⟨Z946,(R u101 (R Z1904 u69 69) 101),(R u57 Z2947 57),Z3956⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4051,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u32 Z1199 32),Z2276,Z3319⟩,⟨⟨(R u12 Z520 12),Z4145,(R u12 Z520 12),(R u12 Z520 12)⟩,(R u21 Z1452 21),(R Z2592 u122 122),Z3616⟩,⟨(R u12 Z782 12),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2823,Z3862⟩,⟨Z992,(R u101 Z1940 101),(R u57 Z3012 57),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4000,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1077 21),Z2031,(R Z3179 u64 64)⟩,⟨⟨Z333,Z4088,Z333,Z333⟩,(R u121 Z1268 121),Z2349,Z3439⟩,⟨⟨Z619,Z4165,Z619,Z619⟩,Z1517,(R u116 Z2684 116),Z3713⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z1751 100),(R (R Z2884 u52 52) u64 64),Z3899⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4017,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1112 85),Z2064,Z3227⟩,⟨⟨Z405,(R Z4117 u106 106),Z405,Z405⟩,(R Z1337 u122 122),Z2391,Z3517⟩,⟨Z700,Z1553,(R u101 (R u85 Z2745 85) 101),Z3782⟩,⟨Z921,(R u116 (R u100 Z1850 100) 116),(R u57 Z2924 57),Z3941⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4037,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1167 85),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3293⟩,⟨⟨Z478,Z4133,Z478,Z478⟩,(R Z1391 u123 123),(R Z2485 u111 111),Z3572⟩,⟨Z755,Z1595,Z2795,Z3828⟩,⟨Z962,(R u37 Z1908 37),(R u57 Z2951 57),Z3961⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4056,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1205,(R u101 Z2320 101),Z3326⟩,⟨⟨Z551,Z4149,Z551,Z551⟩,(R u85 Z1481 85),(R Z2618 u52 52),Z3632⟩,⟨(R u32 (R u12 Z789 12) 32),(R (R u32 (R Z1632 u28 28) 32) u64 64),Z2837,Z3873⟩,⟨(R (R Z1015 u28 28) u52 52),(R u37 Z1959 37),(R (R (R Z3074 u28 28) u52 52) u64 64),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4004,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1082 21),(R u100 Z2044 100),Z3183⟩,⟨⟨Z344,Z4093,Z344,Z344⟩,(R u121 Z1280 121),Z2355,Z3467⟩,⟨Z647,Z1525,(R u116 (R u100 Z2689 100) 116),Z3746⟩,⟨Z883,Z1765,(R u116 Z2903 116),Z3904⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4023 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1133 21),(R u121 Z2102 121),(R Z3234 u64 64)⟩,⟨⟨(R u65 Z434 65),(R Z4121 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1341,Z2399,Z3524⟩,⟨Z710,(R u32 Z1558 32),Z2765,Z3787⟩,⟨Z929,(R u37 Z1875 37),(R u57 Z2928 57),Z3945⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4042,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1180,(R u44 Z2226 44),Z3301⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4137,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,Z1424,Z2537,Z3578⟩,⟨(R Z772 u111 111),Z1599,Z2801,Z3833⟩,⟨Z972,(R u37 Z1912 37),(R u57 Z2955 57),Z3965⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4060,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1224,Z2333,Z3337⟩,⟨⟨Z557,Z4153,Z557,Z557⟩,(R u32 Z1501 32),(R u116 Z2627 116),Z3644⟩,⟨(R u32 (R u12 Z794 12) 32),(R u37 (R u1 Z1677 1) 37),Z2849,Z3877⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1970 37),(R u57 Z3106 57),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4009,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1102,(R u100 Z2048 100),Z3188⟩,⟨⟨Z374,Z4098,Z374,Z374⟩,(R Z1310 u28 28),Z2369,Z3500⟩,⟨(R Z669 u69 69),Z1543,(R u116 (R u100 Z2693 100) 116),Z3756⟩,⟨Z898,(R u100 Z1798 100),(R u57 Z2916 57),Z3909⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4027,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1143 21),(R u44 Z2128 44),Z3241⟩,⟨⟨Z459,Z4125,Z459,Z459⟩,(R Z1364 u28 28),Z2435,Z3545⟩,⟨Z719,(R u32 Z1562 32),Z2770,Z3810⟩,⟨Z941,(R u101 Z1891 101),(R u121 Z2941 121),Z3952⟩⟩,⟨⟨⟨Z139,Z4046,Z139,Z139⟩,(R u32 Z1191 32),(R u44 (R u12 Z2236 12) 44),(R Z3312 u96 96)⟩,⟨⟨(R u12 Z515 12),Z4141,(R u12 Z515 12),(R u12 Z515 12)⟩,(R (R Z1443 u76 76) u96 96),(R Z2563 u52 52),Z3610⟩,⟨(R Z776 u111 111),(R u32 Z1608 32),Z2812,Z3858⟩,⟨Z983,(R u101 Z1934 101),(R u57 Z3002 57),Z3971⟩⟩,⟨⟨⟨Z284,Z4064,Z284,Z284⟩,Z1235,Z2341,Z3380⟩,⟨⟨(R u12 Z566 12),Z4157,(R u12 Z566 12),(R u12 Z566 12)⟩,Z1507,(R u116 Z2675 116),Z3663⟩,⟨Z812,(R u101 (R u65 Z1703 65) 101),Z2854,Z3881⟩,⟨(R u85 Z1064 85),(R u101 Z1996 101),(R u57 Z3118 57),Z3990⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
