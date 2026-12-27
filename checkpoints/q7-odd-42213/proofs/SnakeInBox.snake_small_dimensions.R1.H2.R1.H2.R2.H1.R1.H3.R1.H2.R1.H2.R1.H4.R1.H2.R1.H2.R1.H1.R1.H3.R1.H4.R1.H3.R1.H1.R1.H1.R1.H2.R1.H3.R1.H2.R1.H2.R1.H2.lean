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
private def s2737666 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3441023) (lf 155653) (lf 155653)) (lf 88858040197222780681601030) (lf 13356277897) (lf 62129856716849)) (node (node (lf 86321394720901) (lf 1597603) (lf 86321394720901) (lf 86321394720901)) (lf 3154436111) (lf 132505178595473) (lf 17114816699)) (node (node (lf 100615985488019) (lf 15301640259) (lf 100615985488019) (lf 100615985488019)) (lf 828761849185206420) (lf 123709890977949) (lf 3522841)) (node (lf 105014166282383) (lf 4228341791) (lf 1974503) (lf 3293521))) (node (node (node (lf 4630585349) (lf 15771762704) (lf 4630585349) (lf 4630585349)) (lf 22542605918217) (lf 1794255) (lf 958515)) (node (node (lf 927837191354310790) (lf 16644333688) (lf 927837191354310790) (lf 927837191354310790)) (lf 7583703087) (lf 14698602707) (lf 1153060608667254972)) (node (node (lf 270357) (lf 123159664394326) (lf 270357) (lf 270357)) (lf 855785096552431766) (lf 69825498701911) (lf 3457321)) (node (lf 270365) (lf 140200551866527) (lf 1925227) (lf 3408225))) (node (node (node (lf 2617319431) (lf 126454307012636) (lf 2617319431) (lf 2617319431)) (lf 1433773) (lf 14832738501) (lf 137454121795762)) (node (node (lf 10403111059) (lf 136350717116456) (lf 10403111059) (lf 10403111059)) (lf 1080961229026295952) (lf 47834326425623) (lf 141304359002337)) (node (node (lf 837756402579759250) (lf 139653010145376) (lf 837756402579759250) (lf 837756402579759250)) (lf 12819325083) (lf 123709890896033) (lf 3506485)) (node (lf 811043) (lf 565315) (lf 68726792429613) (lf 3211631))) (node (node (node (lf 1122313) (lf 125354929586206) (lf 1122313) (lf 1122313)) (lf 7315234829) (lf 14027448519) (lf 7986667575)) (node (node (lf 12147990677) (lf 12214362166) (lf 12147990677) (lf 12147990677)) (lf 33538661720085) (lf 14698569883) (lf 3326211)) (node (node (lf 121506840682645) (lf 16643981419) (lf 121506840682645) (lf 121506840682645)) (lf 68723570810925) (lf 15906676933) (lf 3178821)) (node (lf 99517145063557) (lf 56630687948871) (lf 69826572574767) (lf 3424633)))) (node (node (node (node (lf 1106053) (lf 85771570872336) (lf 1106053) (lf 1106053)) (lf 96218610196615) (lf 1613961) (lf 1657386792661942320)) (node (node (lf 112710479093893) (lf 15033720928) (lf 112710479093893) (lf 112710479093893)) (lf 11879702695) (lf 123709085556881) (lf 68726792364093)) (node (node (lf 118208171532423) (lf 876611) (lf 118208171532423) (lf 118208171532423)) (lf 11437260579116744491030) (lf 15101305037) (lf 3490077)) (node (lf 855771900802187414) (lf 8523341879) (lf 1892521) (lf 3539287))) (node (node (node (lf 4630814725) (lf 139647641436176) (lf 4630814725) (lf 4630814725)) (lf 1333091880732508196) (lf 1053962173398220994) (lf 974899)) (node (node (lf 114908697043081) (lf 17046986878) (lf 114908697043081) (lf 114908697043081)) (lf 3288670225) (lf 14161584277) (lf 14093884496544902529086)) (node (node (lf 1269787) (lf 15772336214) (lf 1269787) (lf 1269787)) (lf 136901614297257) (lf 69825498701855) (lf 3195179)) (node (lf 270353) (lf 140200551768223) (lf 1007723) (lf 3375461))) (node (node (node (lf 4765048839) (lf 136349911810076) (lf 4765048839) (lf 4765048839)) (lf 1433763) (lf 14832738445) (lf 8389566565)) (node (node (lf 7748434236364146507923) (lf 12080144436) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3959857203) (lf 118211594469526) (lf 141304224751857)) (node (node (lf 981886983952621714) (lf 131956697071716) (lf 981886983952621714) (lf 981886983952621714)) (lf 4094124085) (lf 140752589652128) (lf 3424567)) (node (lf 1859747) (lf 1614019) (lf 139104396091565) (lf 3375473))) (node (node (node (lf 2751537157) (lf 136350046027806) (lf 2751537157) (lf 2751537157)) (lf 11879686285) (lf 16040714383) (lf 17181909176)) (node (node (lf 2080563219) (lf 125356540198966) (lf 2080563219) (lf 2080563219)) (lf 11363716796102272647188) (lf 68725987057755) (lf 3547567)) (node (node (lf 8117414157133615939732) (lf 17047576702) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139100906021045) (lf 1892455) (lf 3342661)) (node (lf 125906229436549) (lf 12027736546106338197510) (lf 110621361578709332567638062) (lf 3187075)))) (node (node (node (node (lf 1204359) (lf 92368640737296) (lf 1204359) (lf 1204359)) (lf 127005875364007) (lf 745549) (lf 17248952557)) (node (node (lf 87420906365063) (lf 15436374118) (lf 87420906365063) (lf 87420906365063)) (lf 12819226791) (lf 132506252353681) (lf 14020088513050138345532)) (node (node (lf 963857191810515078) (lf 16107044931) (lf 963857191810515078) (lf 963857191810515078)) (lf 11437512784544503480342) (lf 123709890863261) (lf 3522847)) (node (lf 2214846493) (lf 69823216705591) (lf 2040037) (lf 3195229))) (node (node (node (lf 10000375941) (lf 92369446043676) (lf 10000375941) (lf 10000375941)) (lf 11342766245) (lf 7315529805) (lf 811059)) (node (node (lf 7674638247921714299016) (lf 13087604776) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 91882494582086001678942224) (lf 14094467220) (lf 141304358985919)) (node (node (lf 10404369013426366930962) (lf 139652339056726) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 136351858458792) (lf 69825364418591) (lf 3326251)) (node (lf 123705863954589) (lf 4228358177) (lf 2056427) (lf 3539301))) (node (node (node (lf 13355786375) (lf 10940039198) (lf 13355786375) (lf 13355786375)) (lf 1925307) (lf 5436465223) (lf 8121147495)) (node (node (lf 1946329093) (lf 125356405981236) (lf 1946329093) (lf 1946329093)) (lf 92484965266054652776169490) (lf 991329) (lf 1157564759124410608)) (node (node (lf 85837127663781805736280084) (lf 15435915366) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723570860085) (lf 6913040483) (lf 3277119)) (node (lf 29139809902597) (lf 1613893) (lf 9298240007368016167116) (lf 3482023))) (node (node (node (lf 9731907719) (lf 11275624488) (lf 9731907719) (lf 9731907719)) (lf 15906349229) (lf 62128917192781) (lf 8389615675)) (node (node (lf 5838725143) (lf 131953610063926) (lf 5838725143) (lf 5838725143)) (lf 101716973740181) (lf 68725718491165) (lf 3293453)) (node (node (lf 52229017165847) (lf 138555109113976) (lf 52229017165847) (lf 52229017165847)) (lf 139100905971869) (lf 13208400242012120989734) (lf 3342663)) (node (lf 1368103) (lf 15503909063) (lf 140203907735727) (lf 3416479)))) (node (node (node (node (lf 1597587) (lf 117657408552976) (lf 1597587) (lf 1597587)) (lf 8486322024707362447522) (lf 1679555) (lf 9445818464107209818288)) (node (node (lf 113810124972175) (lf 1925283) (lf 113810124972175) (lf 113810124972175)) (lf 16040452239) (lf 12470404365078690807826) (lf 1153060609606910172)) (node (node (lf 2214780937) (lf 16912449603) (lf 2214780937) (lf 2214780937)) (lf 105015642742935) (lf 16980353181) (lf 3227943)) (node (lf 6509830175) (lf 69823216607263) (lf 16712081577) (lf 3211615))) (node (node (node (lf 13221666949) (lf 13087506460) (lf 13221666949) (lf 13221666949)) (lf 12416524425) (lf 7315628109) (lf 2056403)) (node (node (lf 1543675923) (lf 126455112319016) (lf 1543675923) (lf 1543675923)) (lf 132503030800529) (lf 5839151175) (lf 140754603065534)) (node (node (lf 120407194837147) (lf 15772418144) (lf 120407194837147) (lf 120407194837147)) (lf 8254906427) (lf 1843297) (lf 3375413)) (node (lf 1335331) (lf 1441185969645944864) (lf 62129722662957) (lf 3457383))) (node (node (node (lf 11208417415) (lf 10603749406) (lf 11208417415) (lf 11208417415)) (lf 4094042157) (lf 7449731143) (lf 8523800663)) (node (node (lf 10537312403) (lf 131953475846196) (lf 10537312403) (lf 10537312403)) (lf 12282388627) (lf 6241869907) (lf 3227907)) (node (node (lf 103914386186389) (lf 138553901154406) (lf 103914386186389) (lf 103914386186389)) (lf 8389107765) (lf 13134604257418382426180) (lf 3473729)) (node (lf 55528894275589) (lf 1613957) (lf 69826572574823) (lf 3539315))) (node (node (node (lf 11342520453) (lf 12215148598) (lf 11342520453) (lf 11342520453)) (lf 3288719399) (lf 15101206735) (lf 17114833147)) (node (node (lf 47832446984211) (lf 14362001475) (lf 47832446984211) (lf 47832446984211)) (lf 101716973625493) (lf 12839492372788972978204) (lf 3408153)) (node (lf 86441664369572614550798358) (lf 1135011022429847708) (lf 16711999717) (lf 3260747)) (node (lf 56628540153895) (lf 118211393151111) (lf 140203773255855) (lf 3539325))))) (node (node (node (node (node (lf 286739) (lf 3473791) (lf 286739) (lf 286739)) (lf 88859811084653856798556166) (lf 1712327) (lf 1657386792662171728)) (node (node (lf 95117487743109) (lf 14362001443) (lf 95117487743109) (lf 95117487743109)) (lf 7449468967) (lf 15101206733) (lf 9372081034554964132026)) (node (node (lf 118208171532435) (lf 15302418532) (lf 118208171532435) (lf 118208171532435)) (lf 846776247694688404) (lf 16980353243) (lf 3277083)) (node (lf 105014032031895) (lf 8523341883) (lf 16175128745) (lf 3227987))) (node (node (node (lf 4630618117) (lf 131951059927056) (lf 4630618117) (lf 4630618117)) (lf 26940786663433) (lf 1925327) (lf 1007735)) (node (node (lf 1187857) (lf 16912449571) (lf 1187857) (lf 1187857)) (lf 3288703017) (lf 14430134419) (lf 2089087)) (node (node (lf 172041) (lf 125358687682646) (lf 172041) (lf 172041)) (lf 855784546461073558) (lf 53332690001951) (lf 3506473)) (node (lf 6509830173) (lf 105015642808479) (lf 893035) (lf 3473761))) (node (node (node (lf 4764803079) (lf 10469859356) (lf 4764803079) (lf 4764803079)) (lf 1417379) (lf 15906480325) (lf 8389599349)) (node (node (lf 12013723795) (lf 138549740404776) (lf 12013723795) (lf 12013723795)) (lf 1080961228892078224) (lf 103367511432038389123694614) (lf 141304358969585)) (node (node (lf 981871590655615122) (lf 126459138850916) (lf 981871590655615122) (lf 981871590655615122)) (lf 16845889723) (lf 141302345474209) (lf 3522869)) (node (lf 1351843) (lf 581699) (lf 110016824881924623630434348) (lf 3244399))) (node (node (node (lf 1140924423) (lf 126454441230366) (lf 1140924423) (lf 1140924423)) (lf 90673421238059478307602444) (lf 16040730831) (lf 2039929)) (node (node (lf 12147925125) (lf 13087719478) (lf 12147925125) (lf 12147925125)) (lf 11363464594523139899412) (lf 16846119067) (lf 3350935)) (node (node (lf 121506572181645) (lf 16644923512) (lf 121506572181645) (lf 121506572181645)) (lf 68723570810909) (lf 15906676901) (lf 3195205)) (node (lf 125906229469349) (lf 47834057990151) (lf 69826438291535) (lf 3449251)))) (node (node (node (node (lf 1204357) (lf 86871082516496) (lf 1204357) (lf 1204357)) (lf 100616656707719) (lf 1712265) (lf 1657386792527724592)) (node (node (lf 918820095555379332) (lf 15301640227) (lf 918820095555379332) (lf 918820095555379332)) (lf 12819243183) (lf 16175079633) (lf 14020088513050675347548)) (node (node (lf 118209782210711) (lf 1925187) (lf 118209782210711) (lf 118209782210711)) (lf 11437512784544503578662) (lf 16980386013) (lf 3522845)) (node (lf 855771900802187406) (lf 4228243487) (lf 16712081637) (lf 3227993))) (node (node (node (lf 9463472261) (lf 86871887822876) (lf 9463472261) (lf 9463472261)) (lf 1333088032240467976) (lf 1679437) (lf 1007715)) (node (node (lf 114910844559501) (lf 98967321215016) (lf 114910844559501) (lf 114910844559501)) (lf 7583703081) (lf 14832672917) (lf 14093884496544902398014)) (node (node (lf 17044376608787) (lf 131955757547606) (lf 17044376608787) (lf 17044376608787)) (lf 136901614280873) (lf 69825364451415) (lf 3244331)) (node (lf 794657) (lf 1144019321196298414) (lf 1941739) (lf 3391845))) (node (node (node (lf 9597689991) (lf 138548935098396) (lf 9597689991) (lf 9597689991)) (lf 1532079) (lf 15906480269) (lf 8389566517)) (node (node (lf 1220629) (lf 13087703092) (lf 1220629) (lf 1220629)) (lf 3557187603) (lf 14430027926) (lf 141304224751841)) (node (node (lf 1286173) (lf 136354743648356) (lf 1286173) (lf 1286173)) (lf 4094124061) (lf 1153045214430625952) (lf 3473719)) (node (lf 1351717) (lf 1630403) (lf 139104127590605) (lf 3408241))) (node (node (node (lf 2751602697) (lf 138549069316126) (lf 2751602697) (lf 2751602697)) (lf 12684992677) (lf 1071971074416623758) (lf 2056315)) (node (node (lf 3691175955) (lf 126456051843126) (lf 3691175955) (lf 3691175955)) (lf 93091568025196665124454420) (lf 68725718605853) (lf 3383707)) (node (node (lf 8117414157133615939724) (lf 136355548954736) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 139100906021021) (lf 13208400242012121219142) (lf 3211591)) (node (lf 6641602578041397330052) (lf 14430101703) (lf 110621361574202983892762670) (lf 3219847)))) (node (node (node (node (lf 1335431) (lf 98965710602256) (lf 1335431) (lf 1335431)) (lf 127005338427527) (lf 745551) (lf 16175177937)) (node (node (lf 96216999387271) (lf 876579) (lf 96216999387271) (lf 96216999387271)) (lf 11745419407) (lf 6107619411) (lf 14020088509751603462204)) (node (node (lf 963870386419851410) (lf 16107724912) (lf 963870386419851410) (lf 963870386419851410)) (lf 105015777091763) (lf 139103322218653) (lf 3227941)) (node (lf 2214846493) (lf 69823216705567) (lf 16711983273) (lf 3244381))) (node (node (node (lf 11074117765) (lf 98966515908636) (lf 11074117765) (lf 11074117765)) (lf 11879653543) (lf 6241755205) (lf 679987)) (node (node (lf 7674638256168252850316) (lf 117659019165736) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 97318524493969) (lf 120960373522580) (lf 140754603163886)) (node (node (lf 10404369013426501148690) (lf 125359358771296) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 4228358203) (lf 69825364353055) (lf 3522861)) (node (lf 123705863954577) (lf 1441185969645944864) (lf 1941613) (lf 3359079))) (node (node (node (lf 10134610055) (lf 92369580261406) (lf 10134610055) (lf 10134610055)) (lf 1053944579064430754) (lf 6376005711) (lf 8121147479)) (node (node (lf 3557007381) (lf 126455917625396) (lf 3557007381) (lf 3557007381)) (lf 12282405043) (lf 189124053827670) (lf 1157564759124345056)) (node (node (lf 85837127663781805736230924) (lf 15772467302) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 68723570860061) (lf 8634112179769926238370) (lf 3375425)) (node (lf 55528894308389) (lf 1459208065340948484) (lf 8855504637150434525356) (lf 3539313))) (node (node (node (lf 11342520455) (lf 12080021539) (lf 11342520455) (lf 11342520455)) (lf 15906218125) (lf 62127843418129) (lf 8523833435)) (node (node (lf 3691175943) (lf 136351656640566) (lf 3691175943) (lf 3691175943)) (lf 103915996995749) (lf 12839492374438441861196) (lf 3457297)) (node (node (lf 34636696870935) (lf 139654620758136) (lf 34636696870935) (lf 34636696870935)) (lf 139100905906333) (lf 108203214782563297027211302) (lf 3162443)) (node (lf 30239724216359) (lf 14430036103) (lf 140203773452495) (lf 3441021)))) (node (node (node (node (lf 873787397950718084) (lf 123154966773776) (lf 873787397950718084) (lf 873787397950718084)) (lf 8486285992611741450374) (lf 1794253) (lf 974965)) (node (node (lf 113811198713999) (lf 16107044899) (lf 113811198713999) (lf 113811198713999)) (lf 1450033) (lf 1761491) (lf 1153060609606910140)) (node (node (lf 270359) (lf 16913031292) (lf 270359) (lf 270359)) (lf 855785096552530086) (lf 139103053652125) (lf 3375401)) (node (lf 2214846481) (lf 96114251522628260181950494) (lf 1974441) (lf 3244383))) (node (node (node (lf 13221798021) (lf 117658213859356) (lf 13221798021) (lf 13221798021)) (lf 6789194545579406164104) (lf 7315496973) (lf 2056371)) (node (node (lf 10134659219) (lf 11275165736) (lf 10134659219) (lf 10134659219)) (lf 1080961229026328744) (lf 6376054855) (lf 140204511707326)) (node (node (lf 102814874558611) (lf 131956428636256) (lf 102814874558611) (lf 102814874558611)) (lf 12819341499) (lf 6510321745) (lf 3391797)) (node (lf 303139) (lf 175926021586976) (lf 68727060930637) (lf 3506535))) (node (node (node (lf 13355901063) (lf 13087522846) (lf 13355901063) (lf 13355901063)) (lf 7315267629) (lf 5302181903) (lf 8523800631)) (node (node (lf 12147925139) (lf 136351522422836) (lf 12147925139) (lf 12147925139)) (lf 12550824083) (lf 14832853203) (lf 3252619)) (node (node (lf 103914386186381) (lf 139653412798566) (lf 103914386186381) (lf 103914386186381)) (lf 8389107757) (lf 13134604257418382426148) (lf 3506497)) (node (lf 88253503491431971867082756) (lf 15369609413) (lf 62129856897103) (lf 3252619))) (node (node (node (lf 11342585993) (lf 548899) (lf 11342585993) (lf 11342585993)) (lf 4228259887) (lf 14027448465) (lf 16980599003)) (node (node (lf 47832447049751) (lf 14362894422) (lf 47832447049751) (lf 47832447049751)) (lf 103915996881045) (lf 12839492374438441746460) (lf 3424537)) (node (lf 86441664369572614550765582) (lf 1135011022027194524) (lf 1892581) (lf 3293515)) (node (lf 56627600613383) (lf 127007486173319) (lf 8855513644349823500462) (lf 3359103))))) (node (node (node (node (node (lf 548883) (lf 3506559) (lf 548883) (lf 548883)) (lf 88859811120685952352403462) (lf 1630345) (lf 1657386792662171696)) (node (node (lf 95118293082253) (lf 14362632278) (lf 95118293082253) (lf 95118293082253)) (lf 7449600047) (lf 14027432081) (lf 2072701)) (node (node (lf 118209782145171) (lf 15435874371) (lf 118209782145171) (lf 118209782145171)) (lf 846777897163456660) (lf 14832853149) (lf 3293467)) (node (lf 105014032031887) (lf 4228309039) (lf 2040039) (lf 3359063))) (node (node (node (lf 2483200005) (lf 136349106503696) (lf 2483200005) (lf 2483200005)) (lf 26940786647049) (lf 1794243) (lf 974947)) (node (node (lf 82209907429036952849072136) (lf 16912769148) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 3288702993) (lf 14698569875) (lf 69826438225983)) (node (node (lf 270345) (lf 126458199326806) (lf 270345) (lf 270345)) (lf 101717107974313) (lf 69825498701903) (lf 3522857)) (node (lf 2214830097) (lf 140200551833775) (lf 909419) (lf 3490145))) (node (node (node (lf 2617434119) (lf 15771861020) (lf 2617434119) (lf 2617434119)) (lf 1532077) (lf 13758931085) (lf 8121131109)) (node (node (lf 14161207443) (lf 139649252048936) (lf 14161207443) (lf 14161207443)) (lf 1466419) (lf 14430126278) (lf 141304358969569)) (node (node (lf 981886983952629915) (lf 15301697636) (lf 981886983952629915) (lf 981886983952629915)) (lf 9224227824150620029082) (lf 140752589652176) (lf 3359031)) (node (lf 1368227) (lf 680003) (lf 110016824868412175078228012) (lf 3285391))) (node (node (node (lf 2751537159) (lf 15771877406) (lf 2751537159) (lf 2751537159)) (lf 11879686309) (lf 16040714439) (lf 206716307161204)) (node (node (lf 810733704834072708) (lf 117659958689846) (lf 810733704834072708) (lf 810733704834072708)) (lf 11363716799950764785700) (lf 1126020867820241050) (lf 3416479)) (node (node (lf 6936696433977169445004) (lf 16912449643) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 68723570745373) (lf 15369543845) (lf 3227973)) (node (lf 99517413499013) (lf 56630687883271) (lf 69826438291503) (lf 3473785)))) (node (node (node (node (lf 1335429) (lf 9663963152) (lf 1335429) (lf 1335429)) (lf 127005875314855) (lf 114362498449544) (lf 16175194349)) (node (node (lf 918828892453707908) (lf 15302156388) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879702671) (lf 15101206673) (lf 14020088513050675347516)) (node (node (lf 118209782145159) (lf 1597547) (lf 118209782145159) (lf 118209782145159)) (lf 11437512784544503578646) (lf 15101304989) (lf 3359007)) (node (lf 855771900802154638) (lf 8523341871) (lf 1974501) (lf 3293529))) (node (node (node (lf 10000343173) (lf 10469269532) (lf 10000343173) (lf 10000343173)) (lf 1333091880732508168) (lf 5436448837) (lf 1007699)) (node (node (lf 6493974569610265067656) (lf 100066832859176) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 62125695639569) (lf 14765670596) (lf 14093884496544365527102)) (node (node (lf 32437673631771) (lf 136353804124246) (lf 32437673631771) (lf 32437673631771)) (lf 101717040857256) (lf 69825364451359) (lf 3260715)) (node (lf 6509830161) (lf 1144019321196232862) (lf 1958123) (lf 3424613))) (node (node (node (lf 10134560903) (lf 139648446742556) (lf 10134560903) (lf 10134560903)) (lf 1925295) (lf 8707854109071898083468) (lf 7852564533)) (node (node (lf 1946329107) (lf 117659824472116) (lf 1946329107) (lf 1946329107)) (lf 3959873587) (lf 794711) (lf 141304224686305)) (node (node (lf 51131384602653) (lf 138553766936676) (lf 51131384602653) (lf 51131384602653)) (lf 8389107771) (lf 140752589553824) (lf 3506487)) (node (lf 29140078370853) (lf 1728707) (lf 139104127590573) (lf 3441009))) (node (node (node (lf 9740061023700435124228) (lf 139648580960286) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 11611185293) (lf 1712209) (lf 8523849851)) (node (node (lf 2080563207) (lf 12214689846) (lf 2080563207) (lf 2080563207)) (lf 11363716799950764670996) (lf 68725987057741) (lf 3227913)) (node (node (lf 8117414157133615890572) (lf 138554572243056) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 103915996946589) (lf 13208400242012121219110) (lf 3227975)) (node (lf 8412490009117514285188) (lf 15503843527) (lf 140203907735783) (lf 3375485)))) (node (node (node (node (lf 1597575) (lf 9664225296) (lf 1597575) (lf 1597575)) (lf 127005875298439) (lf 12175328519692063703106) (lf 17248952497)) (node (node (lf 113809185431687) (lf 1925155) (lf 113809185431687) (lf 113809185431687)) (lf 16040452263) (lf 5839151123) (lf 141304224768221)) (node (node (lf 963870386419851398) (lf 16643981379) (lf 963870386419851398) (lf 963870386419851398)) (lf 105015777091735) (lf 16980353229) (lf 3309861)) (node (lf 2214846481) (lf 69823216672815) (lf 1876137) (lf 3277149))) (node (node (node (lf 13221601413) (lf 100066027552796) (lf 13221601413) (lf 13221601413)) (lf 12416524453) (lf 7315497029) (lf 111830139851395718072385586)) (node (node (lf 7674638256168252850312) (lf 123156577386536) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132503030849681) (lf 14765555860) (lf 1153061709118554302)) (node (node (lf 87421711769747) (lf 126458870415456) (lf 87421711769747) (lf 87421711769747)) (lf 4094124083) (lf 105784551419033653416149022) (lf 3178801)) (node (lf 123705863938193) (lf 175926021685296) (lf 68727060930661) (lf 3408231))) (node (node (node (lf 11208351879) (lf 98966650126366) (lf 11208351879) (lf 11208351879)) (lf 1417261) (lf 7449747535) (lf 8121147447)) (node (node (lf 3556941829) (lf 12080472116) (lf 3556941829) (lf 3556941829)) (lf 12550840499) (lf 1794139) (lf 1157564758855909600)) (node (node (lf 121506840682651) (lf 131956831289446) (lf 121506840682651) (lf 121506840682651)) (lf 4094074925) (lf 1876069) (lf 3408193)) (node (lf 55528088969221) (lf 1679557) (lf 9298240007368015970476) (lf 3359091))) (node (node (node (lf 92918464454789) (lf 12080930868) (lf 92918464454789) (lf 92918464454789)) (lf 8707709976289488437388) (lf 12396716473473078771788) (lf 8523833403)) (node (node (lf 5838659591) (lf 138550679928886) (lf 5838659591) (lf 5838659591)) (lf 103916265447589) (lf 12839366271999406604316) (lf 3293463)) (node (node (lf 52231030431771) (lf 139654889193596) (lf 52231030431771) (lf 52231030431771)) (lf 851282596235411612) (lf 1071983720075411622) (lf 3195211)) (node (lf 56628003282983) (lf 15503777927) (lf 140203773452463) (lf 3473789)))) (node (node (node (node (lf 1089541) (lf 125353990062096) (lf 1089541) (lf 1089541)) (lf 1384489) (lf 1925325) (lf 1007733)) (node (node (lf 113810124955783) (lf 16107462768) (lf 113810124955783) (lf 113810124955783)) (lf 3288719401) (lf 1794259) (lf 1153060609606779068)) (node (node (lf 188425) (lf 17046683715) (lf 188425) (lf 188425)) (lf 855785096552530070) (lf 9298167940976811278492) (lf 3408169)) (node (lf 6509830175) (lf 105015911309471) (lf 2039977) (lf 3318163))) (node (node (node (lf 7231862348606289805445) (lf 123155772080156) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 385069) (lf 14832771277) (lf 1859795)) (node (node (lf 10403094675) (lf 15771959336) (lf 10403094675) (lf 10403094675)) (lf 8855234388183685070992) (lf 6376054807) (lf 141304359002361)) (node (node (lf 120407060603027) (lf 136354475212896) (lf 120407060603027) (lf 120407060603027)) (lf 12685107355) (lf 12986944728738600452128) (lf 3424565)) (node (lf 319523) (lf 175925887369248) (lf 68727060930605) (lf 3539303))) (node (node (node (lf 13356032135) (lf 117658348077086) (lf 13356032135) (lf 13356032135)) (lf 7315234853) (lf 7449862223) (lf 7986798679)) (node (node (lf 99516339626117) (lf 138550545711156) (lf 99516339626117) (lf 99516339626117)) (lf 1482805) (lf 16846135515) (lf 3293443)) (node (node (lf 121506572230797) (lf 16107044971) (lf 121506572230797) (lf 121506572230797)) (lf 8389107741) (lf 13134604253569890156580) (lf 3522881)) (node (lf 88255274378863047984037892) (lf 15369543813) (lf 62129856897071) (lf 3375481))) (node (node (node (lf 1155085) (lf 1597475) (lf 1155085) (lf 1155085)) (lf 7449485359) (lf 132506252353743) (lf 16980598971)) (node (node (lf 47832446984199) (lf 15033172035) (lf 47832446984199) (lf 47832446984199)) (lf 846777897163571364) (lf 15101305051) (lf 3473689)) (node (lf 105014166282395) (lf 1564735) (lf 15504023721) (lf 3342667)) (node (lf 56628540203047) (lf 8486466157489704943750) (lf 1974385) (lf 3383707))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3539327) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 100617059377319) (lf 1712325) (lf 13577312605488510795824)) (node (node (lf 112710479126669) (lf 15033172003) (lf 112710479126669) (lf 112710479126669)) (lf 7449468943) (lf 132506252353741) (lf 68727732019261)) (node (node (lf 100615985488007) (lf 15436636262) (lf 100615985488007) (lf 100615985488007)) (lf 1499191) (lf 139103053766813) (lf 3440925)) (node (lf 720663361889681550) (lf 4228309023) (lf 16711999657) (lf 3490135))) (node (node (node (lf 4630683653) (lf 138548129792016) (lf 4630683653) (lf 4630683653)) (lf 10920688686960707141640) (lf 1925339) (lf 974931)) (node (node (lf 82209907429036952849055752) (lf 17046683683) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 7583703085) (lf 14832787653) (lf 14093884496544902529118)) (node (node (lf 1261025489326342152) (lf 14362173526) (lf 1261025489326342152) (lf 1261025489326342152)) (lf 136901614297269) (lf 53332689936415) (lf 3162411)) (node (lf 6509830173) (lf 140200551833759) (lf 876643) (lf 3514795))) (node (node (node (lf 4764917767) (lf 131951865233436) (lf 4764917767) (lf 4764917767)) (lf 1925293) (lf 15906611405) (lf 8121131061)) (node (node (lf 14161240211) (lf 100067638165556) (lf 14161240211) (lf 14161240211)) (lf 3691421747) (lf 14430126230) (lf 141304358904033)) (node (node (lf 981886983818403986) (lf 15772450916) (lf 981886983818403986) (lf 981886983818403986)) (lf 1548349) (lf 123709823778976) (lf 3408183)) (node (lf 1466531) (lf 811075) (lf 139104396091597) (lf 3342703))) (node (node (node (lf 1140924421) (lf 131951999451166) (lf 1140924421) (lf 1140924421)) (lf 12685025453) (lf 13893165199) (lf 17249018041)) (node (node (lf 1237015) (lf 123157516910646) (lf 1237015) (lf 1237015)) (lf 11363716799950764785684) (lf 1810525) (lf 3514795)) (node (node (lf 8117288054694580748428) (lf 16913358972) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 103916399665309) (lf 1062975421309026468) (lf 3293509)) (node (lf 125906229502117) (lf 12027664488512300269574) (lf 110620845065368920025317422) (lf 3539321)))) (node (node (node (node (lf 1597573) (lf 10939924496) (lf 1597573) (lf 1597573)) (lf 100617059360903) (lf 647245) (lf 17248952559)) (node (node (lf 1171471) (lf 15435874339) (lf 1171471) (lf 1171471)) (lf 16040468655) (lf 16174948497) (lf 14020088513050675216444)) (node (node (lf 819742003734659206) (lf 1925315) (lf 819742003734659206) (lf 819742003734659206)) (lf 11437512780695877238806) (lf 139103322218701) (lf 3490079)) (node (lf 1318945) (lf 8523341855) (lf 16175112361) (lf 3178845))) (node (node (node (lf 11074084997) (lf 10940022812) (lf 11074084997) (lf 11074084997)) (lf 1333091880732491784) (lf 6241787981) (lf 1007667)) (node (node (lf 7674566190327676371080) (lf 11274838056) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7583703057) (lf 14765670548) (lf 14093884494345342271550)) (node (node (lf 50029859676187) (lf 138552827412566) (lf 50029859676187) (lf 50029859676187)) (lf 136351858475176) (lf 69825364418639) (lf 3309867)) (node (lf 88521357631633) (lf 4228358193) (lf 1925347) (lf 3457381))) (node (node (node (lf 11208302727) (lf 10603487262) (lf 11208302727) (lf 11208302727)) (lf 1532067) (lf 1695823) (lf 8523817079)) (node (node (lf 3556941843) (lf 123157382692916) (lf 3556941843) (lf 3556941843)) (lf 3691405331) (lf 991319) (lf 141303956250849)) (node (node (lf 51129237020685) (lf 139653278580836) (lf 51129237020685) (lf 51129237020685)) (lf 33539064504349) (lf 1153045214430625952) (lf 3522871)) (node (lf 55528357437477) (lf 1859779) (lf 130307497500845) (lf 3457393))) (node (node (node (lf 92918464454791) (lf 11274616867) (lf 92918464454791) (lf 92918464454791)) (lf 15906218149) (lf 62128917192783) (lf 8389615707)) (node (node (lf 3691241495) (lf 15772074038) (lf 3691241495) (lf 3691241495)) (lf 103916265447603) (lf 68725987057693) (lf 3178765)) (node (node (lf 1302559) (lf 139654083887216) (lf 1302559) (lf 1302559)) (lf 139100905971885) (lf 13208400238163494748198) (lf 3293511)) (node (lf 8412526037914533249156) (lf 13893165191) (lf 140203907735759) (lf 3391869)))) (node (node (node (node (lf 1335443) (lf 13087408144) (lf 1335443) (lf 1335443)) (lf 6715398561535624495238) (lf 1695949) (lf 16174948529)) (node (node (lf 96217938927759) (lf 1335403) (lf 96217938927759) (lf 96217938927759)) (lf 16040583343) (lf 6107586579) (lf 141304224522429)) (node (node (lf 188437) (lf 16644595832) (lf 188437) (lf 188437)) (lf 101717107859607) (lf 14832738461) (lf 3211559)) (node (lf 270367) (lf 69823216672799) (lf 2040049) (lf 3293533))) (node (node (node (lf 11074183301) (lf 10469531676) (lf 11074183301) (lf 11074183301)) (lf 12416589993) (lf 5167947789) (lf 2056419)) (node (node (lf 7674638256168252833928) (lf 125355600674856) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030833297) (lf 1761367) (lf 140754603163838)) (node (node (lf 102815008792731) (lf 15033262176) (lf 102815008792731) (lf 102815008792731)) (lf 4228341787) (lf 105785658223678075989245982) (lf 3227955)) (node (lf 88521290514576) (lf 175926021685280) (lf 62129722662989) (lf 3424615))) (node (node (node (lf 13355835527) (lf 100066161770526) (lf 13355835527) (lf 13355835527)) (lf 3288703013) (lf 6375989319) (lf 8523800679)) (node (node (lf 99516339626131) (lf 15772057652) (lf 99516339626131) (lf 99516339626131)) (lf 12148170899) (lf 6376104027) (lf 3195139)) (node (node (lf 86322065875085) (lf 136354877866086) (lf 86322065875085) (lf 86322065875085)) (lf 4094074909) (lf 59930162274341) (lf 3440961)) (node (lf 55528894341157) (lf 1876165) (lf 1957999) (lf 3391859))) (node (node (node (lf 9731907717) (lf 12214255651) (lf 9731907717) (lf 9731907717)) (lf 1433647) (lf 12396644407632502292496) (lf 8255135803)) (node (node (lf 5838921751) (lf 139650191573046) (lf 5838921751) (lf 5838921751)) (lf 103916265447573) (lf 12839492374438441861148) (lf 3375385)) (node (lf 86440483642843358226989070) (lf 1135011022429913244) (lf 16175128805) (lf 3244363)) (node (lf 30239321546759) (lf 127008023109831) (lf 131407143362735) (lf 3506557)))) (node (node (node (node (lf 1409359877) (lf 126453501706256) (lf 1409359877) (lf 1409359877)) (lf 26940786663461) (lf 1695939) (lf 958547)) (node (node (lf 113811198828687) (lf 16643981347) (lf 113811198828687) (lf 113811198828687)) (lf 3288719377) (lf 1728659) (lf 1139548160517701820)) (node (node (lf 2214764553) (lf 17047249022) (lf 2214764553) (lf 2214764553)) (lf 828762948696850582) (lf 69825498701915) (lf 3424553)) (node (lf 2214830097) (lf 140200551866551) (lf 1117024664420122792) (lf 3342687))) (node (node (node (lf 1105927) (lf 125354795368476) (lf 1105927) (lf 1105927)) (lf 10994736881380318609442) (lf 15906513101) (lf 1728691)) (node (node (lf 14161191059) (lf 131952670539816) (lf 14161191059) (lf 14161191059)) (lf 1080961229026328720) (lf 5839052823) (lf 141304359002353)) (node (node (lf 102815008776339) (lf 138553498501216) (lf 102815008776339) (lf 102815008776339)) (lf 16845873339) (lf 141302345474257) (lf 3473717)) (node (lf 417827) (lf 1597507) (lf 68726792429645) (lf 3342701))) (node (node (node (lf 7305658333200028598407) (lf 123155906297886) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7315365933) (lf 7449731087) (lf 7986798647)) (node (node (lf 10537312389) (lf 139650057355316) (lf 10537312389) (lf 10537312389)) (lf 33538661834789) (lf 14832853147) (lf 3318163)) (node (node (lf 103914654638229) (lf 16108052592) (lf 103914654638229) (lf 103914654638229)) (lf 33538661785629) (lf 13134604257418382180388) (lf 3547567)) (node (lf 99517413531813) (lf 1630279) (lf 69826572574799) (lf 3408249))) (node (node (node (lf 9887797121270329483268) (lf 1335363) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 4228243495) (lf 123709085573265) (lf 17114816731)) (node (node (lf 84023517546408279781031942) (lf 15033983072) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 846777897163571348) (lf 139103322218715) (lf 3490073)) (node (lf 105014166282391) (lf 4228341815) (lf 16712081639) (lf 3211601)) (node (lf 56628540137479) (lf 1630405) (lf 62129856946225) (lf 3408255))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25de0c98387076d 0xd5c34f85191091 0xdb41824979868e 0xc724bdc0dd03ca) (w 0x784182497d85a6 0x19b4355497f81ba 0x189c31686aa9303 0x63402d846a8c4f)) (q (w 0x92c145828f0292 0x1eae3f887aa9307 0x1ff43c249858f96 0x26263fe8744930f) (w 0x1aa24c5c7f10fdd 0x18e4359498d8bb2 0x5b419e8148931f 0x18bc186499182ce))) (q (q (w 0x18e425749938d56 0xc324cbc699132b 0x19e434c4999858e 0x26763fe87fa9337) (w 0x1a3c355899f8fda 0x268633686590a62 0x268e09a80d702c9 0x12c24d2c3eb0995)) (q (w 0x26a607189a787b2 0x1a2c4d5c98b0f95 0x34c17349ad8c06 0x18cc30f8357135f) (w 0x18ce35e899a8c3f 0x1f724d8c5510ad5 0x1c1a4d9c7fb0ffa 0x1d52383c73d0fc6)))) (q (q (q (w 0x1fac3ba49b58fe2 0x26e633c869c936f 0x1f5637587d50c69 0x1b0433c836f0d39) (w 0x1cf63f1873c9377 0x1ad24dec9890e71 0xe9c18e49bf8bda 0x1e963d387a49383)) (q (w 0xecc4e1c9b50e75 0x1cec17449c585c6 0xfc426449c78dca 0x272e1ea84ac9393) (w 0x132a4e6c6790d35 0xe2435549cf87e6 0x274e3fe875293a3 0x1fb24eac6c11371))) (q (q (w 0x26243a949d78ffa 0x276e1dd830b13b3 0x18843ab873d05d9 0x12d24e2c9c50766) (w 0x1d1418549dd87aa 0x2786245854e93bf 0xb8e176862105c5 0x1bd2176c7fd0f91)) (q (w 0x1b9c38446df8dbe 0x1cbc3ce877a8dcf 0xbfa37ac23f082a 0x278e06d870985ae) (w 0xc124f2c3f30035 0x1b8c39849e783be 0x1fc43ef4731847e 0x126c25749e98e76))))) (q (q (q (q (w 0x27b6318855c93d7 0x25ca4f7c3710d39 0x146425749f18cb2 0x996132825293e7) (w 0x6a4fac7f10e75 0x1a8248bc8a1122e 0x13224fbc51b0b8e 0x36425a49f987e6)) (q (w 0xbfa4fdc3d50a2e 0xe7c12949fd86e2 0x28064e987fa93ff 0x270c1de4a038776) (w 0x27961e589e4940b 0x1f82503c5b30d41 0x282e3ab8a098fc6 0x283e1dd8a0d8cca))) (q (q (w 0x1ea4508c7fd0f65 0x285633986aa9427 0x139250bc63f063d 0x1cbc11f4a198cf6) (w 0x286e28589d48e5f 0x1aa4176c2ed0ff5 0x287628989ee8ff7 0x139250fc0e105fd)) (q (w 0x263209ec4a5027a 0x6a510c6571402 0x54a42dc85110b6 0xc7c43c4a2389de) (w 0x27f2512c1c5038e 0x27641db49fd85a6 0x1cf639e87f2944f 0x13bc1b1868f05ce)))) (q (q (q (w 0x1fca514c64b01a6 0x1cf43474a2b8fc6 0xb8a517c2e3145b 0x28160e982ab140a) (w 0x1902518c4ef0d1d 0x145c4ee4a3389ba 0x28de1c4830a946b 0xc2a51cc753076d)) (q (w 0x28ee32d8389144e 0xedc4dac9b50fdd 0x1cec3f8871c947b 0xaac1728229147f) (w 0x1f8c3ab4a4183a6 0x1a542574a438e3e 0x87419646958c82 0x10544db87c0948b))) (q (q (w 0x29260e58228948f 0x292e0ce838f0775 0x1d22526c6790d65 0x1b623a4c8010fc6) (w 0x293e003872b0fb6 0x1c7a528c36f04a5 0xda4528471f8fc6 0x1a3a528c2ff06d3)) (q (w 0xc3a529c6e50fde 0xb9252ac6eb0e8a 0x1fbc3464a57858e 0x296e3ed877694b3) (w 0xc0252ec62b0ab5 0x1bac4ef4a5f85a6 0x196c1c489da8dd7 0x4e428384e493b7)))))) (q (q (q (q (q (w 0x277e32d8a368a0f 0xc2a51bc3890775 0xb1c1854a618c62 0x94a532c65b14c7) (w 0x15721b5c36b06e6 0x1b8c3704a6783a6 0x1b8e16b80c88dc3 0xbfc1ce826b04a5)) (q (w 0x29a6169897d0602 0x1c223c3c7a70f0d 0x74c114470981ae 0x29b606e89fc94d7) (w 0x2992537c66d0d15 0x19ec3204a658712 0x23a42da88f094e3 0x29d62da892a94e7))) (q (q (w 0xeda53bca3d0d1d 0x29ee1738a799386 0x1a3253ec68104a5 0x192c1de8a7f936a) (w 0xaac1164a8186b2 0x2a162de868c9507 0x1b9452c4a8786b2 0x2a262ff868c94b3)) (q (w 0x2a02380c6e90e01 0x2d2545c2ab0b6a 0x1b640034a8d8142 0x4dc0c446d98db6) (w 0x2a3e39887c68db7 0x1a2a548c35b069a 0xa6c1dd4a93886a 0x2a5e16982fc952b)))) (q (q (q (w 0x1d3a392c6e90e49 0x2a66185874f8dd2 0x8fa3a1c6e90e85 0xc9c52f4a4f949e) (w 0x1cae395823e94bf 0x156254dc37d0d75 0x1ddc20a4a9d8c56 0xdb41b382528eef)) (q (w 0x2a7e4da869286cf 0x1e8c3e7c7d10f9d 0x1af4361896c8f47 0x25d4364896e9543) (w 0x4e42724aa19542 0x29aa552c67f1547 0x1eac38e4aa78556 0x182c37487d29553))) (q (q (w 0xdc17f46e98eba 0x2ab613582fe9557 0x25f2557c327152d 0x3bc1884ab1864e) (w 0x18bc3554ab38cb6 0x2ace1cb8ab2956b 0x29f255bc7d10e41 0x1f8c37d4a7d8b62)) (q (w 0x2ae633c86b48df7 0xc2618886290611 0x1e12188c0f110ad 0xb4c528478593a6) (w 0x29da4e9c1c5042e 0x19b451d83890c42 0x192c1ac868c94a3 0x2af61d386ba9577))))) (q (q (q (q (w 0x5a254dc66b1535 0x18bc3474abf826a 0x1fbc561c2e71583 0x2ca372c6e50e76) (w 0xf7425a473b856e 0x127c16c86408fdf 0x36409a80c8958b 0x2b261d086ba958f)) (q (w 0x192c3fb87411585 0x2b2e3fe871a9587 0x4e40b447458e8a 0x2b3e53c82e4959b) (w 0x1a2a568c38f0d55 0x126c2634ad38b6a 0x10544db879895ab 0x26de3408ac88f33))) (q (q (w 0x1fd2564c2a90779 0x18bc390868d0fa2 0xd643258a41154e 0x9ac1bc47218b6a) (w 0xddc122837a95af 0x1a9c176860486ef 0xeec4ec830886f7 0x2b6e1e884b495b3)) (q (w 0x12c256ec7250451 0x6841de4adf8936 0x18942ac4ae186ba 0x2b462988ad095c7) (w 0xba4572c6310ab5 0x1fee3fd860495cf 0x2ba600b80130221 0x1032575c5d90d4d)))) (q (q (q (w 0x4bc37a4aed891a 0xbb43044aef825a 0x2bce3f1880095e3 0x2bd612082450759) (w 0x2bde00580090221 0xbfc16b82d30225 0x2ba40f781ed04d6 0x17d41294ae995ee)) (q (w 0x2bee51587ac95f3 0x2aac5574afd8d1a 0x12842624aab85a6 0x2c0625184c895ff) (w 0x41448b4b03820a 0x1a344eb87b2960b 0x275e2a885b50ada 0x275a3b1c7eb0ec5))) (q (q (w 0x7b417e49d78c92 0xc7a583c24505aa 0x1bd2584c05b00ba 0x1f32585c5e30bca) (w 0x2c363db86050fc6 0x285c18e82910435 0x2c342b64b0f8c7e 0x19b42ec89d6961b)) (q (w 0x17642da8b0c93af 0x26143024b118aa2 0x2c56315856a9627 0x2c5e28784830a9d) (w 0x257a3d6c7e30f59 0x16cc34d4b198b2e 0x2bce57987b69637 0x1ee258ec2fb0acd))))))) (q (q (q (q (q (q (w 0x14442a747b98fa2 0x1ece56587b2963f 0x1aca565c5b50d19 0x14c44354b218bae) (w 0x1eba591c92f12ea 0xcec56b47af8fa2 0xc7256bc30105fe 0xc6a592c37d01ce)) (q (w 0x28ac3f04b278422 0xd1609b83448fc3 0xc12515c3d10ab9 0x5a2594c02d005e) (w 0x1a6c4b34b2b826e 0x9961458264965b 0x2cbe34589ab0c15 0x255a370c6e1000d))) (q (q (w 0x123405a4b3183f2 0x2cd604b818c9667 0xeb259bc65915a1 0xe3c4d04b398676) (w 0x27fe1d289fe9343 0xc02125c24b06f1 0x11b42a64b3b83d2 0x2cfe14a831a967b)) (q (w 0x2d0633c83a50d6a 0xb4c4be8291063d 0xee450086ae9687 0x15442b64b458bb2) (w 0x25f45a18b38968f 0x2ab655683009673 0x2d2640287870985 0x2d125a5c2ab1689)))) (q (q (q (w 0xc825a6c531071e 0x18125a7c1f106fa 0x175c35d4b518bb2 0xaac154882296a7) (w 0x1d763af875c96ab 0x5b25abc9ff12f9 0x15442b74b598066 0x2d0c5348b3896b7)) (q (w 0x1a3a59cc2d305fe 0x2d041b44b5d8cda 0xf5c0f64b4185a6 0x2b25afc3010962) (w 0x19025b0c04f00aa 0xab440e4b63817e 0x440894b659292 0x16418d4113822a))) (q (q (w 0x1ede3f187b6822b 0x2bb23f1c50b095d 0x1d7c3884aed87be 0x27c632989f08e23) (w 0x20d2568c66d15a1 0x29f25b3c8f506ba 0x2da635c86b70be2 0x2dae4ac835d1081)) (q (w 0xc345b6c37d0d6d 0x1d925b7c62f0cd6 0xeea52dc41514b6 0xe3c5014b718eba) (w 0xe8435b4a0395a2 0x26025b9ca7d04a6 0x9b40f64b758a62 0x8625bbc1c30066))))) (q (q (q (q (w 0x16c43414219838a 0xff61e583fc8d07 0x154a2fdc5ad0bf5 0x71410b4553879e) (w 0x86e0e2821a842f 0x174a2e8c5ab0ba1 0x16ac2ea45d38b56 0x7b60e181ec8bab)) (q (w 0x7ba0f5c1c303d5 0x70c13241ef8386 0x17162d185c484cb 0x8022e1c5a30b85) (w 0x6f41024201837a 0x80e0de8202840b 0x1262168c1bf05a1 0xf0c1f34499878a))) (q (q (w 0xfa61e183e887cf 0x17a20edc1bb03b5 0xf041e945e98b4a 0x17ae2d285ea87a7) (w 0x7722f3c5a50bcd 0x4244e741dd8376 0x2aae1938aaa939f 0x27425bcc6571319)) (q (w 0x196456849d18cb6 0x2dd632c8b7495a3 0x2d32583c24f160d 0x195c5a54b4d8cba) (w 0x2d1632b8b449697 0x2c2a501c6591405 0x188c5b74b0b8b4a 0x260e146898296df)))) (q (q (q (w 0x1a534cb4314d1 0x1b5c00346dd8dba 0x1b5e393823e800f 0x8fa393c729047d) (w 0x1ccc131423f8e5a 0xb4639b82d084c7 0x1052394c7730829 0x1de420a472d8eea)) (q (w 0x1cde3bd84148e67 0x126220ac77d0829 0x1f5c31a44998f06 0x18d63ec86348ee7) (w 0x1dca386c7fd0e19 0x1f4437947738fe2 0x1bfe3d386fe8de7 0x1c2a387c7a70e1d))) (q (q (w 0x1d7c131470b8ebe 0x1b5e3f486d684c7 0x1e42394c7e90e51 0x1fac003475f8fd6) (w 0x1c9e3f58726800f 0x1bb2396c7eb0e59 0x1f6c38946ed8fb6 0x1c663ed87188e27)) (q (w 0x1db23b2c7db0ec9 0x1f6c3c5476d8fb6 0xb463ed82d08eeb 0x8fa24cc7db0931) (w 0x1f14399423f8f8a 0x1bc63ce86f08e67 0x1d9a382c79d0e09 0x1e743b747678f3a)))))) (q (q (q (q (q (w 0x1de63ce87808edf 0x1e5a3bdc79d0f19 0x1e7436e477d8f3a 0x1cde3ce87368dbb) (w 0x6a3c0c90f0035 0xf3400d441f883e 0xf261e4801a879b 0x6a3c1c87d0035)) (q (w 0xefc00d478b921a 0xf2e1e5801a877f 0x6a1e7c3cf0035 0x109400d44198832) (w 0x1e36458801a884b 0x6a3c8c9030035 0x247c00d47979236 0x1e9e489801a8f3b))) (q (q (w 0x6a3e2c8fb0035 0x241c00d47d191c6 0x1f6647f801a8faf 0x6a3edc8cb0035) (w 0x20e400d47e9902e 0x6600c84288037 0x10a23f5c8810851 0x54214400f801e)) (q (w 0x10a644c87ea802b 0x154a3c0c8990f01 0x6e43c145538392 0x1e2e44b878a8f07) (w 0xf3a1dfc87f077d 0x21c43c643cf8392 0x1e4644687908f1b 0x1e723cbc8a50f2d)))) (q (q (q (w 0x22743d3479d9152 0x1f1644287c48f4f 0x1f5a3e8c8790fa1 0x22243ec47d79122) (w 0x1f6e43a87da8fb3 0x6a3f4c80f0fd1 0x195c588401b905e 0x1fc632b89d68fd7)) (q (w 0x260a3fec64d1481 0x74c573480f8022 0x5400783cc902f 0x20e624f898f0bde) (w 0x18f434985b30acd 0x21f625a84b109ce 0x157a440ca0d0779 0x27b417248b183a6))) (q (q (w 0x171c41c48cb83a6 0x12bc4cb849d0b56 0xe3c50748398a16 0x127c1ec83cc91c7) (w 0x23ee28584af096a 0x23fe1ab83591095 0x240e16582c9149d 0x241e17182e703a2)) (q (w 0xc04556802f03d9 0x27d43d588ca921b 0x6448b48cb8c9a 0x243e4b1800f002a) (w 0x1d54489c7ab0ab5 0x16d454583bd0c56 0xb9248dc64d03a6 0x1fcc3a187ad15ca))))) (q (q (q (q (w 0x74c2da868d0ff2 0x1924565491f8c96 0x275e138869c9307 0x110c31c89ed8ba6) (w 0x265c25784b51483 0xde417f4a8b8a16 0x2b2e31d8681155a 0xb1c33289e905cd)) (q (w 0x2b964ff831c93d3 0xeda573c3d10961 0xd5c4404a0b9416 0x282e50586649623) (w 0x17644694b7b871e 0xe1c47b4b7d91b2 0xabc5074b7f871e 0x2e065068976941f))) (q (q (w 0x2e0e1ac835d1065 0x25324f6c9ed0d31 0x15125c2c6430c8a 0x191c4684b8788fa) (w 0x110c4f64b898c8a 0x142c4cd8679095a 0x1cfc3d7855a9717 0x193448f82e50c56)) (q (w 0x246a5c6c5b503a6 0x6ac48dc2ab06b2 0x247c3178b8c971f 0x15d42eb86a8923f) (w 0x27425c6c6370cd6 0xd1c1de4b918cea 0x2e5601b82fc9727 0xf4a583cb0705aa)))) (q (q (q (w 0x1ca40ea8b978ec2 0x13b4237855b0ab2 0x1a4c305862b0cde 0x1eac4c587cf1306) (w 0x19241de87550eb2 0x5b25ccc2ab0b6a 0x1a2a5cdc30516ee 0x1eac4c5855b0c56)) (q (w 0x9bc2e94b9d8c92 0x2e860d58b98973f 0x2e8e0fa81fb149d 0x8a25d2c6790d6d) (w 0x2c1c17f4ba783e2 0x3ac36c4b0785aa 0x17640fc856c9753 0x147c50a4bab8aa2))) (q (q (w 0x11bc2388414975b 0x2ec631d869e975f 0x2d1a5d9c6390991 0xb541a24bb583f2) (w 0x2ede15583bc868b 0x2ee62d185a50c09 0x2eee0de81bb0451 0x141e33d84a10a0d)) (q (w 0x32625181030191 0x2ef606b813505ae 0x2efe03480650dc1 0x1b8416680eb0619) (w 0x73c0fb81f30e62 0x2f06117822d03aa 0x3ac5e1c2cf0619 0x2f145df8bc0978b)))))))) (q (q (q (q (q (q (q (w 0x2f0655b87e4977f 0x2325e3c67d0d39 0x7e42b74445888a 0xefa5e5c5511793) (w 0x10325e6c0db01c6 0x196c5d54bcf87de 0x2f4607084ae9757 0x111c34e4bd38a32)) (q (w 0x2f5e1f584c497ab 0x27925ecc5151395 0x12bc26280bd01c6 0x2f64487850309ca) (w 0x19e424d88a117ae 0x2f7607184ae97b7 0x2f7e24d810b098d 0x1312066c0cd0db9))) (q (q (w 0x195c2b54be187e2 0xc2a5f1c5510bb2 0x543ce4be58c5e 0x15aa5f3c969001e) (w 0x2da5f4c5510bb2 0xe4c3554beb88f6 0x7042ad888a97db 0x3cc5d44bef8376)) (q (w 0x2ea61f8884081e7 0x5e25f8c0ef0619 0x26744c94bf38e22 0x2fd62da85589327) (w 0xf041e389011232 0x2fe6336898297ef 0x1a3a4fcc10913f1 0x245a1a9c3530ce2)))) (q (q (q (w 0x2c125fdc1030212 0x126c5e84b05821a 0x9ec13e86a897fb 0xc0c169832e97ff) (w 0x96c2e14c01860a 0xf4c37087688b87 0x30161e080271807 0x2932603cbd31099)) (q (w 0xe9c5d24c098d7e 0x169e2d3855a9817 0x1a2a606c6310add 0x16fc2168c0f953a) (w 0x11e023856e9823 0x304e13e8279168d 0x11a60ac7af0fc9 0x10b41e94047808a))) (q (q (w 0x30662a88558982f 0x168c2e187310f7d 0x2d6e3288b5a8b87 0xeda2d3c5a30b4d) (w 0x2a743464c1b8706 0x307e01d83c8983b 0xeda610cbfd1055 0x8aa611c34d0702)) (q (w 0x543c84c25804a 0x8ba613c00f0032 0x2d1a614c1d500d2 0x2ff441a4c2b8ca2) (w 0x30be0718796985b 0x1bf637e8ab70459 0x307a5e0cbc1045d 0x42c1914c1f8386))))) (q (q (q (q (w 0x30ce1ef84ca9863 0x147261ac6750d51 0x293261bc4b10882 0x1ee43f24c398bde) (w 0x5400c885a9877 0x26424080b2987b 0x30fe08487908903 0xf2a620c1f10645)) (q (w 0x1f1c2f34c438032 0x306e1a68c1a988b 0x311e14e82a30e5d 0x6400780150f89) (w 0x1d441cd4c499252 0xeec521822c8737 0x312e0f983850ea3 0x2d7a582cb05098d))) (q (q (w 0x26a416b80db155a 0x31361f984c496bf 0x2c141978b5f122e 0xfcc08684c8960b) (w 0x314624d84c4989f 0x26a45824c5387e6 0x24b4450821d0936 0x1d741db4b0589a2)) (q (w 0x1abc31186ac98ab 0x1abe1dd8a010d5b 0x1ab233ec67d0d3d 0x2fec2654c5795e6) (w 0x2cc62c08b3097f7 0x2ed24c9c9891325 0x1ecc1164c598cbe 0x197c0fc8bb518b7)))) (q (q (q (w 0x1574554822a98bb 0x1aaa62fc55103f2 0x2bec2ac4c61933a 0x16fc216868b18c7) (w 0x11642b74c658c92 0x7e432f8551176a 0x31a624d8be098cf 0x30ca635c77107cd)) (q (w 0xcfc5834c6d81ce 0x28f651e8b5c98df 0xeb418d4c718712 0x31ce0e28249049e) (w 0xc9c54b8aab03d9 0x31de361866898eb 0x1ef263cc0150fa1 0xd7453b4c7b8e9e))) (q (q (w 0x29fc1db4a7789de 0x149428f873694ff 0x312e14e8c4a98fb 0x2f9a375c6eb0e35) (w 0x1aa25f3c9690032 0x26744c04c7f8cb6 0x7e462d856e9903 0x273262dc5510cbe)) (q (w 0x307c2584c838d7a 0x321e35e8ba4990b 0x32262d886b312d1 0x322e0e381c305f9) (w 0xc02644c5ad1911 0x38c00d4c8d8c76 0x4244154c8f81c2 0x310a648c0e1191e)))))) (q (q (q (q (q (w 0x30f2621c3eb07e6 0x2f5c25884410a0a 0x126c4d480e11842 0x29da610c82b10ca) (w 0x30f6324866d0712 0xf22649c35d1741 0x325e00c8c95802a 0x38428285170962)) (q (w 0x20d44778c2d10f2 0x543d348798936 0x303a616c95f0032 0xeec3aa87ab1316) (w 0x141461682ab0b6a 0x27ac1e883d509ce 0x126c4d480e10962 0x2a3c2f54c0f8c92))) (q (q (w 0x18140fc81f308de 0x26243e783090c16 0xd6c1dd87530eb2 0x2e8415585b5069a) (w 0x210c41b882d108e 0x2a3e0778387181e 0x27ac1ea8505192d 0x212c4b380e10962)) (q (w 0x303e24d89a9114a 0x27ac1ea8505184d 0x251c41f80e10962 0x2f5c43c8c0f151e) (w 0x303e24d89a90d7a 0x14e46078c070da5 0x2ea42624c078936 0xe1c15586af0bb2)))) (q (q (q (w 0x1b4c5e98835108e 0x126c60386a30a52 0x2a442f54ba98a72 0x7e40f98b9908de) (w 0x2fbc5dc860b0c0a 0x1eac3e7830917ee 0x1d4c3aa87591312 0x192415585b50776)) (q (w 0x1d4c4c4830c9523 0x264e32d8992980f 0x23c447088ed1925 0xf2a607c8e911ea) (w 0x1e8c29e4c9781b6 0x126c4d447a38c16 0xd1c64883029933 0x2e6464981c70386))) (q (q (w 0x1e5c3c883cb0f4e 0x131408183bf0f16 0x5bc24d8ad51932 0x326e337868a9923) (w 0x16f454fca9f0779 0x26d41de4c9d86b6 0x13bc1ae8a9e993f 0x132a650c6490b6a)) (q (w 0x40c56a4ca387e2 0x32944fc87d0994b 0x323a653c49b1932 0x14142144ca981b6) (w 0x27ac1ea801b0796 0x32646288ca90962 0x32ae652849b17ae 0x1e443ce8c3d0f2d))))) (q (q (q (q (w 0x27e46558c99194a 0x29c42144c3d8936 0x29c61e783cb038e 0x131461e8bd9194a) (w 0x126c64c8bd713f2 0x264e1c48992994b 0x1b0c35e8c0f1751 0x2ea46104cab960a)) (q (w 0x16bc2a94ba98d86 0x1b0c35e8c908aa7 0x126c6538ca513f2 0x329e3a983ba994b) (w 0x324a656c6671609 0x32be3d383bf0f16 0x36c6478c2f0f22 0x313c26283ff0962))) (q (q (w 0x215a647cc990936 0x165c35e8c8f1956 0xf2c2624c8f960a 0x313c6398b5f1957) (w 0x31ce64c849b05a6 0x17645bf85290d5d 0x23ac42b88f70556 0x8746478c7311e2)) (q (w 0x2c1465685850b2e 0x28945af83ca96ff 0x32944fc810b0992 0x126c656821d16fe) (w 0x2b625afcb051932 0x31ce1c38b7f83f2 0x1e5a647c86b12b2 0x12c406d8791195e)))) (q (q (q (w 0x2ea462883f307fe 0x326424d85970d7a 0x12c25d4c307194a 0xffc5388ca581b6) (w 0x2f6462883eb07e6 0x165c29c8ba90da6 0x1d425d4cc990936 0x2ea45af4cad83f2)) (q (w 0x1c7c5244b5f960a 0x2e565ca82fe9493 0x190428182d718f1 0x303c33c8bd913da) (w 0x2f5c64c88ef10f2 0xf7c26248798936 0xc243a587b90ade 0xe1c32f81f90aa2))) (q (q (w 0x2524433895501de 0x32845478c209753 0xaac24d8bd70d46 0x21ac0778c8e951f) (w 0x12c42d58c94981f 0xb5c17782f11906 0x27b43208503038e 0x165c334867917b2)) (q (w 0x31ca177c5850aa6 0x2a3c430894301de 0x165c5d482ab181e 0x3242178c49b0b0a) (w 0x32941e54a8f939e 0x326424d83f307fe 0x165c54782f09753 0x32645eb887905de))))))) (q (q (q (q (q (q (w 0x165c33483270936 0x17ea177c5850aa6 0x2e9452682f1852e 0x2a3e5ea8c8290f3) (w 0xbba5eac04d0819 0x2b62177cb0516be 0x3bc5bf4c0f870e 0x1a2c21983d29843)) (q (w 0x1eac4c58c290ab2 0x1f4c3e587670e4a 0xd3430281f50e5e 0x29cc33687eb06b6) (w 0x2e6415585d90aa2 0x23ac47b88f50c92 0x2384476887711e2 0x5c0874c7991d2))) (q (q (w 0x2b54262805b1752 0xe1c5484c8f8936 0x30f46474c9181de 0x30f62cb858518f2) (w 0x28863368a210775 0x19a419382ef1879 0x2c6a177cb0516be 0x2ea42624b1b868e)) (q (w 0x13140818a70987b 0x27e45eb8bd915aa 0x31e664c8c8f0936 0xbba647cc7b0611) (w 0x2d7c334832718f2 0x87c30242ef960a 0x2d7e3e7855b168e 0xfcc63cc10d0995)))) (q (q (q (w 0x328633686a6992b 0x266a177c1ab05dd 0x2ca657c5c70a2a 0x31d2658c2b5012e) (w 0xbfa659c3271682 0x2aba65ac0e106ce 0x2d04659869b04de 0x32ce19386bd0cf2)) (q (w 0x41c34b8c1f0969 0x2ce417f849f15d2 0x32cc169869514be 0x1aba34ac3270cd2) (w 0x1d5a574c529071e 0xeec5a38c1f8f6e 0x2ac418f837d03e2 0x287a65bc32705a6))) (q (q (w 0x324c5cc883b068e 0x287e0d5892711f2 0x2ba465b810710b9 0x36c32b85d90f8a) (w 0x32cc34a893101c6 0x154c1558a1f125e 0x165c2c2892b124a 0x87447282d3064e)) (q (w 0x248c4428929160a 0x324234ac2ef0356 0x18fc1814a1f8356 0x3840b684af16ee) (w 0xf542278c4896ef 0x12bc25a8415093a 0x23e427384ed09d2 0xe145b844ed924e))))) (q (q (q (q (w 0x13b430587310fa6 0x13b649388830a76 0x2640c5815d015d 0x145c2828c4908f6) (w 0x2a440d7837d16ee 0x184035811d1032 0xd1c649883b043a 0x23e449381ab1732)) (q (w 0x24bc3518a1f10ba 0x14ee17789230d2a 0x8b430281f90bd5 0x1fe43fa87250f9e) (w 0x2a46597868b08de 0x1eac61483d30ab1 0x1f4c3e5840f0e4a 0x2ebc3d1860b0a6e))) (q (q (w 0x1f1c548862b0cde 0x312c39887690f3e 0x220c3518a1f0a76 0x20ec07084ed0c92) (w 0x2e641a6835b1926 0xaac2da88f9124e 0x6ac34a892f1246 0x26d41dd440f85de)) (q (w 0x24c433683890d16 0xd6c07084ed081e 0x324c5cc883b069a 0x249c47c82ab0b6a) (w 0x24bc32486950356 0x24aa207c2ef1246 0xbbc582840f0b2e 0x1d745c98c82881f)))) (q (q (q (w 0x2ed458687bd0b66 0x7e432f85510556 0x15bc5df8c6a89db 0x1944c48a110e3e) (w 0xeec3a887530eae 0x175c2ed8ab906fa 0x154415586bd09da 0xeea276c1f90cbe)) (q (w 0x24c41c48bab183e 0x24ac49282ab09da 0x1a5420785970b0a 0x23e44418b050356) (w 0x103e1778923124e 0x30f2276c0ef10b9 0x304c1dd45378936 0x3bc1c3830c8a77))) (q (q (w 0x1e7e02483e68d2b 0x287e077838702f5 0x197c1c281fd0615 0x2c160ff830e9523) (w 0x1cbc39586dd01e6 0x1154228856a81e7 0x2d401580b2965f 0xa9615283bc96e3)) (q (w 0x2dde07783870611 0xf2a079c65f01e5 0x142427e80bb001e 0x2e4e02d84ad0962) (w 0x15325dac3d703d9 0x19b41bd4bbf88f2 0x19a21bdc6570bb2 0x262c4c14c1f8d96)))))) (q (q (q (q (q (w 0x312e3628668987b 0xc422481630119 0x58e05780b504d2 0x11262da866d0ff5) (w 0x12d23fdc6cd0d31 0x15844f64c6b8a16 0x16d463186929923 0x19a2631c64d06b2)) (q (w 0x17643564c938d92 0x32e61c78529196f 0x2ed265dcafb0d25 0x2ab40f64bb587b2) (w 0x18743554cbd8602 0x25c14480ac997f 0x2cfe14b8b3e9983 0x330e08081070f19))) (q (q (w 0x12d2662c49b0991 0x36c3c64cc7976a 0x4545584cc981c6 0x16410d411585a6) (w 0x2ec02c878c9997 0x2baa666c31d0636 0x19245fa4aeb8cae 0xbb43014bf58aa2)) (q (w 0x333e24d84ac85db 0x1ae435b8b3f14f9 0xf5c2564b3f93fe 0x334e663830099a3) (w 0x1a8266ac2890435 0x2bcc3544cd78a16 0x7c4083831e99b3 0xb4c5848c7899b7)))) (q (q (q (w 0x337e2a8855a99bb 0x3216082849b1909 0x5423c8bd51349 0xfcc27e84ab0a12) (w 0x3386245854c97ab 0x338e0de81bf0615 0x247a672c3d90959 0xe1c1dd4ce786b2)) (q (w 0x12bc05e83be99d3 0x33ae26f84e119ca 0x2d22544ca890d51 0xf0c07d8ad10a62) (w 0x15125a4c661078a 0xe40724ced8916 0x12d2677c4ad017a 0x1562678c0df07b2))) (q (q (w 0x1b346764cf3982a 0x33ce679866499eb 0x33de1e383c10c8a 0x6d467cc48d0a8d) (w 0x33f60d98cf899f7 0x1b3467fc4910a95 0x33de2da8cf69a03 0x19b41c487d51471)) (q (w 0x15140c786c7123a 0xb1c1e383c50a8e 0x134447e4a3986b2 0x27e04f818c9a07) (w 0x26423c4cbf30f11 0x11e42a340898112 0xf0c3c484c297e7 0x17bc35c4789878a))))) (q (q (q (q (w 0x6400783be9a0b 0x34261eb84b09a0f 0x342e321850b1231 0x1992686cc150ab9) (w 0x19b43b98d0f8fbe 0x21f61eb887c9a23 0x2f22689c5f30ae9 0x23e25e4c3c70786)) (q (w 0x6268ac4cf1932 0x345e4d284af0a12 0x133c684849b11f1 0x346e28c869e9a33) (w 0x347605e80df077d 0x5442738cef1a11 0xb9c24d87410dce 0x4a416e82c701a6))) (q (q (w 0x68432184cf11f2 0x3462677c83706ba 0x33be67788c9179a 0x33be6778d1d1a31) (w 0x60c5b7860f0d75 0x216448e84c701ce 0x1dcc34a866b0cda 0x19943f387df0e9e)) (q (w 0xf1446482c70936 0x190c26788f9078e 0x33bc4808cf71222 0x34540c1c8e10caa) (w 0x242c68b460f9232 0x30406384cf11f2 0x33ac30783bf1a06 0x60e48c8183179a)))) (q (q (q (w 0x1992307c4cf11f1 0x1f8c47e4b6f9a1a 0x60c05e80c709a2 0x126c2858ce499df) (w 0x60c26788f91a1b 0x60e6818cef077e 0x126c5ec8bd7001d 0xefc48584cd11f2)) (q (w 0x51c68e88fa99df 0x339431c869d067a 0xefc43f86cb0a16 0x3ec2918788867b) (w 0xcf467788fc8a47 0x33be2c28904867b 0x299e1e383c114cd 0x152256ecadd0f61))) (q (q (w 0x33ac19e4d158362 0x287219ec183122a 0x11fc2a64a1d8d96 0x347e3a187b09a2f) (w 0xfac2644d2185d2 0x34964e485529a47 0x1c1e173870702a1 0x1f8a291c6610a45)) (q (w 0x23e2693c0bd018e 0x23f42668d29898e 0x349e06080c71a4e 0xcf2695c2c717e1) (w 0x34c383433d9a4e 0x1c1e163864b06c6 0x27aa693c4410961 0x12ba696c49b186e))))))))) (q (q (q (q (q (q (q (q (w 0x30dc2574d279a4e 0x34be26688f8986f 0x1c1c4648bcd1a5a 0x20dc47e84ef0346) (w 0x269a383c1291232 0xcf438383bf1a3a 0x34ba68ec8e119d6 0x347647e8d1d0936)) (q (w 0x6641c385231a51 0x31c060813510b2 0x4a447087071a3a 0x31e47e833d19d6) (w 0xeea0cccc07076d 0x175c2b545238552 0x33ae33689d08e0f 0x15aa5b6c66b16d9))) (q (q (w 0xf0c2ec8b7915e6 0x1d743d84d1d878e 0xe5c29887889a53 0x200c1c486a88f13) (w 0x24142ec856b0f72 0x19b41e383c30b0a 0x2cf2696c65b1232 0x139c2a34b3d831e)) (q (w 0x182c345818f08da 0x1d743e587f50776 0x2fdc3d887ab0f5e 0x246448086490b6a) (w 0x165c69689109a63 0x23840c18915067a 0x34ce1cb8d2a9a5b 0x2f2269ac5090969)))) (q (q (q (w 0x22bc69bcbf71426 0x16142ce8911120a 0x34e633085970b22 0x1f542b5866b1641) (w 0xf1c1e283c31422 0x164c1968c4a9a77 0x197c69d87a917ee 0x232416389190c96)) (q (w 0x27aa69ec8e10d8a 0x32c06988370a1a 0x244469e89049a7f 0x350e2c585791a83) (w 0x348653381d31a41 0x22bc2c385991a81 0x34fc6a189011a42 0xb1c3258d3911f2))) (q (q (w 0xcf448c88e11192 0x24540638d2d123a 0x165c4884d218306 0x1ed43d58bf71a73) (w 0x1614482865f1792 0x1b14334832b115e 0x2fde48c86490aaa 0x34845fb85911201)) (q (w 0xcf40638d2d123a 0x31e4708183122a 0x31a0c1c1b30a99 0x1674457433d98a6) (w 0x348622185d297ef 0x34b608483f90995 0x156269dcd3b1239 0x261430146878d0e))))) (q (q (q (q (w 0xcf46974d3f8ab2 0xb1c1c4830c9a5f 0x350e2ec891c9a83 0xbc635982f10d6d) (w 0x138c17887891239 0x120c23c848b002a 0x242c2a4818f0a8a 0x3ec47e86610252)) (q (w 0x523c4c8f910b2 0x50c2888155177e 0x44485878909be 0x2d2448c414391fa) (w 0x50c36286cb123a 0x50e47e88f910b2 0x244433683891a39 0x1b2c367891d1232))) (q (q (w 0x1d3c4ef41558d8a 0x15cc31787898f7a 0xf1c1e185d91a3a 0x22bc2b9c38903f2) (w 0x24142cb859d1222 0xcf447c86610b0a 0x2efc1784d4591c2 0x19e4643817d0b2e)) (q (w 0x22bc3248d369a8f 0x165c2ce89011222 0x351c69bc9190b22 0x50c0aa8d45123a) (w 0x23e433080c711fa 0x161448288e1067a 0x192c17341439a5e 0x86402f4155858e)))) (q (q (q (w 0x34be1ab82e6867b 0x2f626a2c3d715bd 0x18e434e4d478936 0x138426f84ae9a93) (w 0xbfc11a830289c3 0x50c2678914846b 0x199461d856a8287 0x352e62988f89877)) (q (w 0x352a6a6c6391899 0x1992063c0c70286 0x19541c48b790c3a 0x352e0d083b68287) (w 0x120c2a34d4f86ba 0x354e0cb83b69aa3 0xf5c25a4d55870e 0x356624d8cd09aaf))) (q (q (w 0x19926adc4cf11f2 0x357e5088d5d8fba 0x166c48288af1792 0x191447086550b02) (w 0x12ba6b0cd5b1202 0x546834d63893e 0x342c6af4d079216 0x133c63488f89a17)) (q (w 0x19546858bc9120a 0x166c6b088e1115e 0x358613985d49a17 0x12b26b2c49f1a11) (w 0x2f34307849b17aa 0xf5c68c8bd59216 0x359e24d860e9a33 0x359c3f18cf71231)))))) (q (q (q (q (q (w 0x359e48089110caa 0x246450c8bd70029 0x12a42678cf711f2 0x2f345ea83d50956) (w 0x1954063890b1ace 0x244468c890111c2 0xe241da44a99a16 0x2f5633f84e4979b)) (q (w 0x1ae2685c9f505cd 0x72c43e446388c6 0x1f7c3a1898b05ca 0x27a433280cb0fce) (w 0x20dc1b18647058e 0x246467b89010a1a 0x344243ec6550a16 0x1d1a688c3c7078a))) (q (q (w 0xc343358d198ee6 0x131c1be86b301ce 0xf1c1e2849b0d72 0x247436385ef0c1e) (w 0x341c43e89111a22 0x142c27e85091232 0x183e32382c70caa 0x13fc43ec4791a0d)) (q (w 0x35a624d8bd69acf 0x1a626b5c4cf11f2 0x127450c4d6d8c72 0x353447c4a199a0e) (w 0x20dc06c8425099e 0x32c39c82e706c6 0x19ac2578ce50faa 0xf1443f849d09ca)))) (q (q (q (w 0x28e21e2c647078e 0x195467b8911090e 0x356c48043c78c8e 0x35ac1e28d07078e) (w 0x12a446482c70c1e 0xf1606388e10caa 0x28642678d4711f1 0x31c6b583c51232)) (q (w 0x238425488c90c1e 0xf1e2848544878b 0x5aa254cd1d1221 0x205428881b5010e) (w 0xd1c1ae82af106e 0x24640638d550776 0xe2436789110d96 0x65c47086c5123a))) (q (q (w 0x134a063c3c5122a 0x242443d872b0eea 0x1dd61ad8a848c1f 0x188416682830c1e) (w 0x262c34a8b770d52 0x1d4c3aa8989133a 0x244429c8b49018e 0x19b41c4865b0d9e)) (q (w 0x1b1448e86cb1232 0x31e47083c5122a 0x1444307c1b10a8d 0x24142bc89009213) (w 0x26744c58b791306 0x6841db87530eaa 0x2164484883706ba 0x24441c4866d018e))))) (q (q (q (q (w 0x1b2c367891d1232 0x23841e289150d8a 0x197c5e440c7878e 0x24544708cef078f) (w 0x34ea41bca11078a 0xb1c326865f17d2 0x164c46489051202 0x20dc457832b0b0e)) (q (w 0x245447083c30cd2 0x216241bca11078a 0x1ac5bb88150306 0xaac3de822d0e9e) (w 0xcac45781f91792 0x312c52288158cbe 0xf1448a88370e36 0x142c4f6485991c2))) (q (q (w 0x22bc2c98d3d0cf2 0x2474625881510b2 0x1c6c2fe80c711c2 0x31e1e28915106e) (w 0x31c5fb865f0ae5 0x33bc1e2891511c2 0x245469c83c5122a 0x9c42ea40c7878a)) (q (w 0x246433684a88ae7 0x22bc1558d308953 0x12a448285790b0e 0x244432d866d0712) (w 0x1b2c367891d1232 0x245447080c70d8a 0x34dc67740c7878a 0x17562508be08953)))) (q (q (q (w 0x197c330890511f2 0xf1448a88e10952 0x12a6063887d0d0a 0x9c430985910ba5) (w 0x21f433d869d0d32 0x246436580c71ace 0x120c1e289150952 0x193453340c7818e)) (q (w 0x12a6266840e878b 0xf1446480c711fa 0x24041e387b50f56 0x16142c888af120a) (w 0x18221e2c8e10b3a 0xd6434943c78556 0x20de1ac82e4902b 0x340a42ccd4d09c9))) (q (q (w 0x31e1e28915018e 0x131a1e2c37d0645 0x1af4334487d8942 0x241628584ac91c3) (w 0x242628586c11335 0x7aa50cc7190409 0xe9c1914a3984da 0x299e1ac83b6948b)) (q (w 0xd12542c0770819 0x21c0b343458742 0xe5437a4b498a22 0xa0c1004bc98722) (w 0xc025f0c56b0ade 0x2fa6169832701c2 0x2d0434d8563155d 0x186c1864bf78cf2))))))) (q (q (q (q (q (q (w 0xdac33e4cef8c42 0x36c371467d84a6 0xd040a346e3893e 0x18e436086b68683) (w 0x11e4241801499ef 0x18e458e869e9a07 0x27fc55c4b1d8c7a 0x9c419d82529573)) (q (w 0x30b2683c69d0d32 0x1414616c95f001e 0xac11d4d1d8a2e 0x240c173402b8066) (w 0x19b41b18a309207 0x173e2e785669463 0x17ea698c5091395 0x2eea69bc29908d2))) (q (q (w 0x221a69cc9df0e8a 0x175c35c4d3b8952 0x338c5a388a706fa 0x1c6c4c48a1113be) (w 0x226c44782ab1776 0x6fc0de85970b0a 0x6ec0df88369a7b 0x192c1ac8a79106f)) (q (w 0xaac69c4a7990e6 0x35362c2888e9a73 0x2eea41bc64b106d 0x290e15583bb1486) (w 0x356e45387f11135 0x307c62586cf1146 0x21bc20788870cd2 0x1e0c59d81e11116)))) (q (q (q (w 0x6f4441810d020a 0xb4c17f834714be 0x16744374d67864e 0xbbe44182ef1ad7) (w 0x2aac17f80bb0f05 0x45418d820706d2 0xb4c44a81b91562 0x307c4434d6f864e)) (q (w 0xd1c5a58d4c9ae3 0x31d62c88c749697 0x226c0ce85291696 0xc9c60f8c93110e) (w 0x213c453859d10de 0xdf412083a3074a 0xeb42ce8b069697 0xbfc05d8783020e))) (q (q (w 0xda4555832705a6 0x1a8c0dc88951696 0x27fc0ef8cb2960f 0x22545a5836905fa) (w 0x32ce19382d30372 0x1e0c2a9834316c5 0x77c105820d04a6 0x2d8e16988950372)) (q (w 0x21bc19384a91ae1 0x229c583831f16c6 0xbf455582ff1966 0x6e444a8b4b06d2) (w 0x223a254c32705a6 0x15e45748b078bb2 0xd0c50e8887032e 0x27fc453839d109e))))) (q (q (q (q (w 0x21bc0f382530556 0x2d2c1b482fd03c6 0x226c16981b9112a 0xd0e19384a90b16) (w 0xd0c41681931485 0x94c437839d109e 0x162c0f381e31136 0x2d2c1b482fd0952)) (q (w 0xb4c44a81b906fa 0x38c3c141e3864e 0x2ac408a80bb0687 0x213a254c32703c6) (w 0x6840808d67169a 0x20b43c182ab111e 0x27f459d83470422 0x225425482ff13a6))) (q (q (w 0x21bc169831b022a 0x2ac42c5889b1ade 0x2fda254c32703c6 0x6e425488a70d7a) (w 0x34ea254c327112a 0x35bc254886f0d96 0x78e193866903c6 0x20b408380dd0f05)) (q (w 0x2ec0cb81a1109e 0x2b4436288a68953 0x1d4c266899d110e 0xd742548669076e) (w 0x78c45180e1105a 0x4541be8107109e 0xd0c0868883064e 0x43464243438176)))) (q (q (q (w 0x1b143678d5a8953 0x133444349d3837a 0x222c44789d313fb 0x12a444185910b0a) (w 0x2e8444d44a98cd2 0x16742cb888b10de 0x21ee449887b0b22 0x297c17f83470951)) (q (w 0x228c19382d30686 0x42c427434383c6 0x221c4e9888a8953 0x223c43d85910cd2) (w 0x36c0718783042a 0x6e41a3836715ae 0x2d0c0f188a3112a 0x2ac419382d3063e))) (q (q (w 0x290c44d41e38686 0x9b45b0487b8b2e 0x35c12982650f06 0x213c416880d073a) (w 0x63c0cb81a10352 0x21ba449c8950372 0xdf4449823110f6 0xbfc55582fd063e)) (q (w 0xc9c5a182d303c6 0x19a20f1c3431562 0x2aa45f74231864e 0xaac32485b51776) (w 0x161c2bc886f1116 0x15e62cb889a8687 0x32645818c790f05 0x6e426788831752)))))) (q (q (q (q (q (w 0x282a0dcc1e3113e 0x227a0f1c35d0326 0x133c44f487b89a2 0x274e0c983b69127) (w 0x222a50ec4d1110d 0x2d6c4474a438aba 0x2aa60de83df07e2 0x338c453837d1749)) (q (w 0x19540df81bd13be 0x2d364c48d5c9697 0x6f42b685d90af1 0x18fc1804b638382) (w 0x226c69c88a69743 0x5400c87829753 0x31a44414783801e 0x1f740a184cf111e))) (q (q (w 0x277c3a788071312 0x226c45381bd037e 0x1b2c36686c1113e 0x28aa5fbc1b910ee) (w 0x126c44589050c8a 0x142c26788831ab2 0x6ec5a587470f56 0x6e443b8bf70382)) (q (w 0x222c32f8d3c9697 0x2fdc2c28591111e 0x6e443b8b4b113e 0x2d2e5a5889f1ad6) (w 0x21bc2c88d3d1115 0x6e443b86610b3a 0x2eec155857897ef 0x32162c8840e8af3)))) (q (q (q (w 0x221c2ce886f17ee 0x8741974bf79696 0x34e64ef88a69967 0x227c50ecb4b1439) (w 0x6f44ef4bf797ee 0x1b245d44d3b837e 0x21ec0df81bd0d7a 0x2d2c44381b910ee)) (q (w 0x315c2b64b4b97ee 0x28742ce889e9753 0x353250ecb4b10de 0x2d2e0dc88770cbe) (w 0xd0e2bf83431135 0x15ba5fbca1d1146 0x2624508830f18da 0x315e0e081bf037a))) (q (q (w 0x223c62b871b0af1 0x2d2c0dc887717ee 0x1aa25fbc32b10de 0x277c1c48c578e92) (w 0x21dc0df81bd0cda 0x34f650e88a30372 0x1c6c508856d1a99 0x162c44d82ab1776)) (q (w 0x2d2c20781c1037a 0x12dc177458b896e 0xbbe2c5886f0b26 0x162e1ef8bb30d75) (w 0x1aec5d9c639098d 0x338c187837d01ce 0xaac5dd871b1312 0xbbc2eb859d10de))))) (q (q (q (q (w 0x6e443b81bf037a 0x31dc44d42ef9696 0x312c4438bf705de 0x165c36942ef97ee) (w 0x14e450e8bf70cd2 0x2c1c44d4bbb85de 0x221c33486cf0686 0xbbc4538d3d1776)) (q (w 0x2fdc5a58a1d1146 0x6f46258d3885df 0x2c1e0dc8877037e 0x223c5b18c4b114d) (w 0x2c1c3a587b90686 0xd0e5a58a1d1146 0x1d2c2bccab70af1 0xcac43780f7061e))) (q (q (w 0x21dc0df81bd0686 0xbbc4418b4b0372 0x244e489871c8687 0xbbc441834313f9) (w 0x162a1a1c89305df 0x6f42b6856f0bae 0xbbc44f86550382 0x223a2c5c1b910ee)) (q (w 0xd0c441858b1946 0x338c45380e706fa 0x1d3c5088d3b061e 0x6fc0de87e70fba) (w 0x21dc177889f0caa 0x190c32a86650372 0xbbc44f8a1d1146 0x2fba0dcc1b910ee)))) (q (q (q (w 0x21ca177c88b0b6a 0xbba1a1c1b9106e 0xbbe0dc88730c96 0x225428b85050f05) (w 0x20de1eb84b28b17 0x227a4fec3d11485 0x21ba50ec4cf0b2e 0x16442ce888b0e42)) (q (w 0x21cc0de8a1d1136 0x1c86267889f0372 0x174a503c347140d 0x2b6a139c44b04e6) (w 0x271c38e4a1d8196 0x226c5458aa70196 0x19340dd81bf037a 0x165c0dc88731116))) (q (q (w 0x164426688870d96 0x167443787211146 0x21be21784f88e43 0x29e2390c7211125) (w 0x2f5c2c548938372 0x32c06984af105a 0x220c24d81b910e6 0x1644445458b8e42)) (q (w 0x6fc2c582e90c9a 0x162e0dc88730376 0x35ac2c585790e7d 0x162e0658ae68af3) (w 0x15323c1c8950f05 0x63c0d2880d0922 0x6e44398357076e 0x21ee2bc887a901b)))))))) (q (q (q (q (q (q (q (w 0x142c2568d5913f9 0x1ebc26888870936 0x6ec0df82e90e7e 0x191c39088830382) (w 0x6e44398579113e 0x271e28c89ea912b 0x225406580d3105a 0x6e443987211106)) (q (w 0x32c24d87e2912b 0x220c0dd81bf05d2 0x15e444f86470e42 0x228a4fec1b910e6) (w 0x2db43474895912a 0x15140c784e71126 0x21cc1ac864719c2 0xd0c3a187f90372))) (q (q (w 0x122c44a8579113e 0x1992521c87b110e 0x6e443986470ca2 0x227c1a189f50fbe) (w 0x328a53cc8950af2 0x13d4406838f0952 0x10e426c84990f26 0x2d7434687d510ee)) (q (w 0x6fc327866d1a76 0x1c8444181c10006 0x6e443983590c8e 0x27d43aa87391312) (w 0x227c1a187430ff2 0x21ec44388950af2 0x229a001ca79111e 0x1e0a001c0031486)))) (q (q (q (w 0x13120e0c50909fa 0xbbc3d48a111552 0x226c39088831116 0x15e444f88950006) (w 0x35645eb81c08007 0x126c43d88870006 0x2baa001c7211106 0x2b54441449995e6)) (q (w 0x27f444344a98e42 0x1ce41a188a309a2 0x228a3c1c579113e 0xe3c0cb889313e6) (w 0x277c43b810b109e 0x126c3c189890952 0x6f406580d3105a 0x21cc3908883037e))) (q (q (w 0x27d468741bd8372 0x6ec32382e90c9e 0x227c0dc8873037e 0x220a0dcc1bd0af2) (w 0xbba0ddc7210936 0xd0c6ac873f0f5e 0x2f5c451889b0382 0x134444386c10d8e)) (q (w 0x15e444f87211106 0x6ec0dc88a70006 0x6e62258d608007 0x2e1a08ac3270229) (w 0x6d45a441bb8d8e 0x6fe32688b0837b 0x287a0e0c6791595 0x19e454742ef832e))))) (q (q (q (q (w 0x112e3258a308687 0x20e2254c421101d 0x19544f445798d8e 0x1e0e3608b8a8e43) (w 0x31923c9c1a714ed 0x674574480d885e 0x20b63278d10901f 0x2dea41cc6471621)) (q (w 0x19545c0484f8c9e 0x205e326881690e7 0x307243bc64f11c5 0x1924608487b8c92) (w 0x221e1538c9c9107 0xb0a445caad19a5 0xd0a160c2c10482 0x191c39042c38d7a))) (q (q (w 0x1c86321882c8687 0x3372416c42f1105 0x1ec4124883864e 0x1cc48b488f9182) (w 0x2ec58048939182 0x226e32b8ba8912b 0x15440e9864d0ab9 0xc06880cc913f)) (q (w 0x3844ca89ee819b 0x11c52748a38a32 0xb9413d83330172 0x298c187822905d2) (w 0xb1c3a787250e86 0x229e00181f90cbe 0x229c114825905c9 0x7e416387250e86)))) (q (q (q (w 0xa143758228914f 0x31640fc865f1826 0x11c05c86dc8dd7 0xba42ae830f004e) (w 0x1c6c4fa87ab1312 0x31c163864d0e3a 0x74c32f8551060e 0xba2013c00303f2)) (q (w 0xb1c3a188a7003e 0xf4a453c307018e 0x15742ad8021086a 0x9c11588a70f62) (w 0x7e4326872f0ece 0x74c16386eb0aa2 0x9e0018c590b4a 0x125e33b84970c69))) (q (q (w 0x18d63bb876507a5 0x125c6014677886a 0x10d412d80270cee 0x229c3d8855d0ab6) (w 0x319c18380c70c9a 0x10c1148c590b4a 0x197c0fc856f0456 0x17a224bc0030aa2)) (q (w 0x1f0c2d2872b0b72 0x19411546778006 0x1b04526422b83f6 0x1f0e3638cfe8dd7) (w 0x153a453c4430d41 0x347c2ae48b1891a 0xc2a471c64d05d2 0x15b24f4c333066a)))))) (q (q (q (q (q (w 0x19744ab49ef94c2 0x251c61349fd8ca6 0x17241b786a0943f 0x290e02082009463) (w 0x12bc527c0e3192d 0x3e4167830e94c3 0x193c32a88f694ef 0x194c32a88e494f3)) (q (w 0x23cc330892c951f 0x29744c14a8f951e 0x2b2e65d8cde9553 0x2b6e2ba85ad15f1) (w 0x1a7a573c6bd1499 0x121c58f4ae98a26 0x9e41418608890f 0x2c063d5881695f3))) (q (q (w 0xed2152c1a90549 0xe2432d82c7180e 0x13402884ca960f 0x26ce4d986649623) (w 0x1bd2578caf10d59 0x15742ad84350b72 0x3ec1844b498006 0xf6454240fb872e)) (q (w 0x19cc29586a6950b 0xfa63b883e89697 0xc295852f0de9 0x1fe43ae83b48ee3) (w 0x122423f800e96c7 0x2dee3608c0a96db 0x2c2a577c00315dd 0xc4834b0b8006)))) (q (q (q (w 0x2e060018ba2920f 0x1b82003c003000d 0xc36c46e18006 0x1b7600186dc8db3) (w 0x1cc2397c0030e5d 0xc39547318006 0x1b5e00186d68e57 0x8fa393c0030e4d)) (q (w 0xc37a423f8006 0x2e1e0018c468deb 0x170a5c5c0031809 0xc07945c38006) (w 0x2e8e0018bc881e7 0x2302001c0031205 0x195c45c864f0afe 0x2ea61c78d529207))) (q (q (w 0x339462780bb0f19 0x139c24d89eb1946 0x14a435686010a7a 0x2eee0da85488c03) (w 0x2f2645a86cb0a26 0x22fc15788110c02 0x22e446088ad1206 0x195c327865b1166)) (q (w 0x240e0cb838f0cb2 0x18045f7c4cd1165 0x65c1c78cb91172 0x180615788111792) (w 0x2f2624d83d71209 0x180446086470cc9 0x240c69588ad0fbe 0xd6446183571062))))) (q (q (q (q (w 0x65c3aa83bb1752 0xe3c3a387a10ffe 0x339406c878c8c03 0x126c3f18519189e) (w 0x133c26888b3116a 0x20c44818d2b115a 0x2ea41ac88c306ae 0x1ffc0cb87550776)) (q (w 0x2fde1c787470f42 0x144c35086130a89 0x146434e46138d92 0x22d429486ab0cd6) (w 0x2fdc46086c90c26 0x20c44818601117e 0xd1c1ac83571186 0x1e843ff8ba90776))) (q (q (w 0x18060cb838f0eaa 0x1934461835916b9 0x20c427388b70a32 0x32c06984af1a12) (w 0x22cc24d86011316 0x201c65c4613899a 0x34ac45f88b90e9e 0xcb432d8c930b0a)) (q (w 0x3643c68c4f115a 0x20c428c89f319ca 0xb741ac83571186 0x1344460849b071e) (w 0x2ad2364c4cd1166 0x186c65f49038c52 0x1d4c4ce890305ce 0xe3c30986c91752)))) (q (q (q (w 0x180630089f50a52 0x1874481819d14f5 0x184e1c785290d56 0x13344f9849b1259) (w 0x1cce39987948d93 0x1b24424479590de 0x260406984d112e2 0x184c065838f0a52)) (q (w 0x7342ce86008d93 0x4c41438703047e 0x34c08b817902f6 0x674294838f019e) (w 0xedc3a9870d0b4a 0x19d45d686ad033a 0x184c1c785290d56 0x240c0ce8acf0d92))) (q (q (w 0xe3c29486ab0c3a 0x23040e98ace8263 0x255c2bd894b0b12 0x195c327859d050f) (w 0x14a448181310c36 0x250a300c38f033a 0x22e449281d31a8a 0x248c0e988b28c27)) (q (w 0x32c2c286128d93 0xa1c3008a7b159e 0x186c32c86570c9e 0x14a41c789030262) (w 0x31544034131833a 0x6741c78131050f 0x15442ec889a8263 0x77436e8714833b))))))) (q (q (q (q (q (q (w 0x1cac38c820083bb 0x184e29786ac8c03 0x6400780150fb1 0x1b8420a47039272) (w 0x21be318856c8e2b 0x2ad62518105098d 0xba2453c441114d 0x10f42064acf83a6)) (q (w 0x349c672802d17ef 0x19444ad4c0387aa 0x1e3c27a4c058c9e 0x940ee44f58e52) (w 0x180a0eec2e505ce 0x26742ef86a708a6 0x1e3e3f287cf0fba 0x1aea2f3c27d0bcd))) (q (q (w 0x27644bb4c0793fe 0x30461c3830d1817 0x12d460ec02d0819 0x3dc1864c2787b2) (w 0x8b2623c2c70cc2 0x7e45314c558e8a 0x7e4077830898cb 0x2636336898c98ef)) (q (w 0x1a6a224c5d90891 0x2c2a34dc5ab0b62 0x325e35489810a5a 0x159a64ecc330ae1) (w 0x32e62d785ab07ae 0xc6a65dc5bd0de9 0x7e41164cbf8436 0x33760678b8a99a7)))) (q (q (q (w 0xb941c8825f004d 0x27d432b82c718ca 0x156c38d8a111312 0x15440e9871d0f56) (w 0xc6c665831c8723 0x2b7656e855a9997 0x32fe08a82d3197d 0x1902670c3910451)) (q (w 0xb4c2d785b10936 0x414542878099c7 0x16415e8217091a 0xfc42ba85890b02) (w 0x134462489391946 0x9342d68247099e 0x16bc2138423083a 0xaf651f822e842f))) (q (q (w 0xfa220ec40f11ad 0x29bc4b343e98dc2 0x1dca213c4e70a16 0x85c4b14ca3892a) (w 0xaea688c587042f 0x91c10b8d110afe 0x2f41e54217849a 0x65c43b40bd8072)) (q (w 0x16ac2d886988aff 0x259c57488449a23 0x34ae46b835906ae 0xeea69cc49b1209) (w 0x131a69dc38f032e 0xae44104d3d942e 0x26345964d4d92be 0x208415c895f0daa))))) (q (q (q (q (w 0x16ac2d88939035a 0x85c4a986510cc6 0x2a4437a42b98d46 0x19cc218825f165e) (w 0x182461a862f0c56 0x16842ec8b7916a2 0x254c328829b1216 0x26745088989042e)) (q (w 0x1aec4b44b2d8712 0x16b42d886ba9aa7 0x3576169831a9ab7 0x16c41be83891aa5) (w 0xfcc5274d538b5a 0x359e2868bfc9ac3 0x1aca6b5c4cf1251 0xc826b7c5ad0b62))) (q (q (w 0xd543984d718216 0x270c1da4d738692 0x74c3268ce09387 0xb2c5c04ce183f2) (w 0x30344ef4d758592 0x1f9c3a7865703f2 0xcc2606c7dd1422 0x6ac1dd4d7785a6)) (q (w 0x35ee26889389af3 0x258a6bec6450cc9 0xaec2ce8d7f89a2 0x35bc30a8247049a) (w 0x76c389872a9b03 0x1dfc3b18c1683b7 0xa42168b2f08ee 0x1f3c2ad85590c16)))) (q (q (q (w 0x1f743f287ab1422 0x254c2a8829b0fbe 0x251c33285b5042e 0x85c4a986510b2a) (w 0xaec4b386430146 0x1b044b1895f057e 0x93412386c50c2a 0x1ada051cd811272)) (q (w 0xdf435a42bf874e 0x35ba389c5ad0b62 0x17f458c40a38146 0x167412682470576) (w 0x21946b888ee8ec7 0x35c61be838f0712 0x1d4c66981250775 0xc243a58989156e))) (q (q (w 0x34344b34cd383f2 0x199426886431272 0x2cb40d48d4c9a1b 0x1d743e78bcd0776) (w 0x34343f387dd0fca 0x4243c08cd3117a 0xa6c56a80e70206 0xe2410b89530cae)) (q (w 0x1d8c4b180a312d2 0x185430b854c9a1b 0x2cb40c7893912be 0x1f3c5e683bb1496) (w 0x1f9c3ee87e50eba 0x28c4b483890536 0x22f2525c76312c6 0x50c0fc895f0b1e)))))) (q (q (q (q (q (w 0x1d4c4c4899d13be 0x2f4c42281930776 0x259c46b89470936 0x188432186470c8a) (w 0x195c14d8a4b0cca 0x25a41c4821712a6 0x163e3b189630146 0x163e2c78d0d10c9)) (q (w 0x18542a681ab1271 0x93412382bb0c2e 0x1d7414d83bb031e 0x35dc19146158fce) (w 0xe3c6b888650216 0x25a43b1861506fa 0x18562c788ef0146 0x16c41698d2b0571))) (q (q (w 0x25a43b189630b56 0xeb215cc3470146 0xae418f831b0216 0x8dc6b883bb076a) (w 0x1f743ae899d0c2a 0xa6c128824d0fce 0x163c47780a312d2 0x191c67188d68573)) (q (w 0x195c15c8664875b 0x28c4b4821712a6 0x258c2c788ef075a 0x133c4b140a38ec6) (w 0x28c49487630573 0xeb65c082288147 0x86c10c805d18f1 0x85c05182330433)))) (q (q (q (w 0xee2051cd6b049a 0x1cc43e3421786fa 0x163e2ee86f48467 0x28e051876312c5) (w 0x185653587b3168d 0x74c66f8a13004d 0x16d448f836106a2 0x289c62346178c96)) (q (w 0x1ece336868c8ec7 0xb9c18680b903b9 0x260c0ff82c718ca 0x192c1ac8a650eea) (w 0x201c3a1874f0cda 0xe244c687ff1316 0x28443d68b5e8173 0x15443f687f30fea))) (q (q (w 0x18141d78b7883bb 0x262c3e488031306 0x16d43da8a110f72 0x22f20ffc66d0bb2) (w 0x2e3c20e43af8b3a 0x42c69e441d928e 0x338430a88ef03e2 0x103c40788d710ca)) (q (w 0x247e32b84b7128e 0x289e4778cbf11ad 0x23844b485d9123d 0xebc155841d12ce) (w 0x16144a985911632 0x1bd220ec4cd1252 0x24e248fc5b90b6e 0x24e2525c41d1896))))) (q (q (q (q (w 0x289a596c41d183e 0x112448d8bab06fa 0x254c596896703fe 0x2c64155821d049a) (w 0x246e5258969075e 0x16ac2d885130d31 0x7741d88982944f 0x195c48d85d90892)) (q (w 0x16d4336858512a6 0x251c60f89670c92 0x24e41d78b190556 0x16445258969083a) (w 0xebc3338c88875f 0x246e19388ee883b 0xb92525c591128d 0xdd2596c1d30c9a))) (q (q (w 0x944123832b0a32 0x1a6c2d885ab0d32 0x232a5afc3af0cce 0xc9c46b8a0519ba) (w 0x181447780490b6e 0x17645d58be30ada 0x16144a985510cae 0x1d543ac8a110f9e)) (q (w 0x10740d583bd0ea6 0xebc333869b068e 0x2c645af88bd0556 0x28445d58952971f) (w 0xef447787530b0a 0x21141ba81a1064e 0x91c5c78939144e 0x1a6c1a3841d04a2)))) (q (q (q (w 0x22f415583af0cce 0x9465258b1916be 0x23bc46b86570171 0x161c194832b12a6) (w 0x2c6420e83af1216 0x260a05cc25112ce 0x246c46b458796c6 0xebc0ff8ce71756)) (q (w 0x9444b38b19083a 0x16144a980b9117a 0x263450083b48173 0x2e452542518cae) (w 0x3dc26589288173 0x33c07943af81ce 0x1a6e0e58566883b 0x159c258803703d5))) (q (w 0x16bc2d582470936 0x91e67188ee83d7 0x8ba48dc50d0a8d 0x35ea513c1cf0546) (w 0x2e46bf4a4b8916 0xd646b883b69633 0x86467188d70662 0x5afc0b9049a)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,419247152002633912475140212974032112369668),(3,1769950938648330244),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(19,886396201694690895436865437737),(21,6789194545579405975685),(35,13208400238163494363143),(68,4462669916623847844076646281920645),(79,7637807826662960914582),(81,1925297),(92,2040043),(94,7342691439533838475398),(99,1491011),(100,7932901679850289528979),(102,1823994134915096582),(121,421967749342159459622661963987299036446724),(125,11437553330685045162015),(137,117659959279767),(138,1121500773102297223),(152,572010483016966175),(158,1126020867819806867),(161,115466288296764196480933943),(170,11363757332347545362452),(177,66800826099900788803485832),(193,1153045213624918161),(204,35665599345142918205931542),(206,38387564200851427920691238),(220,138554573168781),(221,1148550411231920335),(222,8301958157414907936913),(223,13134568224770857803817),(224,9408969982265559056532),(237,262460819671553603842240454660),(238,7727890247903576009709022910128169),(241,37783396506511531286192157),(245,8671001157168811901096),(246,1026915284316102788),(247,1026919682362613892),(255,13245334270803194994789),(256,10846928735012546469894),(257,10847144907794660253702),(258,10847144912193109417990),(267,1441256888145936416),(268,1035946123473518759),(269,1035923583082487942),(277,1333122117302255623),(280,140754199961781),(281,1652879341253935148),(282,846776247694729364),(287,1806001728584532012),(291,129207046152246),(293,1135011021691650204),(296,38388006967746290587762736),(305,130870204740245898366582796),(306,1053947328648847525),(313,131957302001805),(323,210560637960224),(338,175925887344657),(348,16644923479),(350,1391638675888308232),(351,1153061709118103711),(352,131953274978448),(353,1148557009912176828),(360,14646976032994075500562),(369,1387141674136010772),(374,1724940787072729168),(375,1288081174165708814),(376,9445881521099331387598),(388,1396149973036613654),(392,819741999438938135),(414,4665444488107986224187216522969223),(416,981889732597473426),(417,544968543952085012),(418,77078245219249011094184093),(425,14020088509750529450013),(435,8633927506343123763357),(436,9335106447525834768546),(437,9335106447525364908189),(443,138551150149788),(445,38388006967749042118574128),(456,735374771010397199157640470569),(461,120897230824728158263427102),(470,402911936794586905668454704529741002719236),(471,129205904269335),(479,80273342496835),(482,824256599484973119),(483,1657386792661942313),(484,887298196832829572),(485,896305396087570564),(486,950348591616016516),(487,124804368744580),(489,178125984538628),(499,1468220762757849094),(500,30830486412040401280090116),(510,1035945575865442438),(519,1026920227353051177),(522,15053020595190753755202),(524,923326993851793540),(526,3456759802610970293228846919682433648594952196),(527,932334193106534532),(530,986377388634980484),(531,114856623846535835803353196),(532,119860593524899),(546,887303695062114436),(548,314474553264290111771061502000),(549,14020097521897922011165),(561,1153061706366836926),(576,72845418376549429549342860),(579,9445818456958303469725),(587,59488956659663841706005026728650768388),(588,13245334269153927553118),(596,62871780369240584889786503),(624,14698111124),(630,963857187447693335),(634,262472305979671133941301526556),(643,1139531116677685405),(657,1441185968370745361),(667,14429888674),(669,886461786547796974848321118240),(681,15436906723),(697,1135039063399170237),(700,9408979020803848028308),(703,572023680914554911),(707,37783433377473434231472176),(709,14093426709),(711,18777597050402363529304283675741339692),(723,1603345246199783460),(737,307042983687456031321362907180),(738,13429788191944442740780),(743,8449626711987856973988),(744,1135039063399366860),(745,1080994217999302828),(746,15503941847),(755,13503521126143398363185),(756,13503584177088541343790),(757,13503584176538181550126),(765,1080995317645164718),(768,262460819745340580137078677510),(775,1013430876397363357),(777,14093884489945752133694),(778,292187098531873319065309487142),(779,37783101291044110716018729),(783,169330361147421),(787,1720444882952806462),(793,1148557009912430812),(794,32039854985043497856811012),(827,980486596373007170792585642030),(830,626468995135826796303411855517),(833,1144052860663316666),(835,881451091441475228111125119037),(842,1396180759362289695),(845,1062975421309026341),(854,1720444884026638398),(855,4685968442362444513312),(868,8412679160296561352741),(875,1751958533056086060),(876,1787965337157812228),(877,7010605009111549714582),(878,1823994134176776196),(879,3318039),(880,1842008532686258180),(881,99516138307731),(882,126035128903311657187844116),(883,3514653),(884,1445717610041311280),(885,140204713033953),(886,3252489),(888,3318029),(889,3481873),(890,262470492037476332793191841836),(893,3449113),(894,1265537886321950728),(895,3514649),(896,3547417),(897,1008926177124515936),(898,3318043),(899,13208945181965079560262),(900,846777897163399315),(901,3547421),(902,3383583),(903,3514655),(904,3547423),(905,140754603040831),(906,262470492037476332790507159556),(908,3252519),(911,3449129),(912,572025880273510450),(914,3547433),(915,1769972931565568044),(916,14352044320389790793794),(917,1783483730447679532),(918,14499618272979467206722),(919,1819512527466643500),(920,1842030525603495980),(921,12876304794493026664514),(923,14942340130748496445506),(925,72845455256526777146785932),(926,3121461),(929,3547445),(930,2548009),(932,3137847),(935,3547447),(936,2287612460464636952584),(942,3547457),(943,3219805),(945,3210012724991399206944),(946,3252549),(947,3318085),(950,3252551),(951,3318087),(952,2576128491667288936085707345477676),(953,126035018231867610875183154),(954,14020088513050675388461),(955,14610298737421724516418),(956,3318097),(957,3318105),(958,3318109),(960,129202415255684),(961,9408979020254294057170),(962,2810177),(963,3514711),(964,1616862088905768998),(965,80273342496875),(966,756685010740740136),(967,113945944521177555251593295),(968,1026900988382969956),(969,4612235521360111583261),(970,2515281262251981717995589676318748),(971,1134987379439861884),(972,12950091770787864870978),(974,1143994578694602878),(975,1468220762757849127),(977,279807093454717276362448961568),(978,3514721),(979,1080944183911415920),(981,3416421),(982,3449189),(983,3481957),(985,14020097521899197530172),(987,3449191),(988,3481959),(993,9408924968811890999441),(994,963850593599782998),(999,3481969),(1000,819735405523927094),(1002,124826092412252981700476978),(1003,1035908187637710950),(1004,1008886589873487968),(1005,810728206269186100),(1008,3121529),(1009,139103322128532),(1012,657604719426961424),(1013,38388006967746293204910118),(1015,125908846542981),(1016,38388006967746293205008422),(1021,9335178533710866424028),(1022,34155880916661281571020838),(1030,4612235513113841639501),(1031,572017632325533727),(1034,14020088509751603462197),(1035,107605761626495690282967060),(1046,14021128846212858519629),(1051,125908847050900),(1052,4464643519734020833309),(1063,4686017994052839145503),(1068,8117553798962190958727),(1069,711649014467035166),(1079,13208400242012120834086),(1081,4464634516383526543389),(1083,4686017994052033839135),(1084,9445881522748598829262),(1085,114861087508179586625601596),(1086,14698602646),(1088,4464643554369442545696),(1089,1121514516997644423),(1091,4612208498112744235040),(1093,8117396154281387950228),(1095,1116968032187777040),(1097,9150242661430939549736),(1098,118210788761747),(1101,38387453520385336395939878),(1103,13134545706772720951337),(1105,140754468380829),(1107,1153060606586691772),(1112,1153045214430232721),(1125,15385039458423552778281),(1136,140204713124024),(1137,30528992813381748808515604),(1149,1139534411655708806),(1151,138548934582325),(1153,1720444882952634419),(1154,139103322128580),(1155,419247152002633912475140212974033521770502),(1156,140204713017569),(1158,68915560935102388437680265),(1159,1117012568181407864),(1161,10957888456720655335460),(1163,1116972980930379896),(1165,123709018079389),(1167,2292182188181463838263381710028846),(1211,1441184869798633501),(1212,76473782579684608089497653),(1213,828761848849604741),(1214,855785096552554646),(1215,6936804533563372576901),(1216,14093884498194169839678),(1217,14020088513050473963580),(1218,3023205),(1219,3383639),(1220,3383607),(1221,3416445),(1222,115457101809206640602046526),(1223,140754603065555),(1224,544759509646406076895413289100),(1225,1860056471401062422),(1226,16846127252),(1227,1153060608667254932),(1228,11437512784544503603222),(1229,1153061709319864540),(1230,3383679),(1231,3137917),(1232,38388006981251043833643039),(1233,56826191963905616159858828),(1234,14430101654),(1235,14094073989),(1236,14094344325),(1237,3121521),(1238,309521886338996907253506474064),(1239,11363716799950764785693),(1240,13208400242012121243718),(1241,210564597858420),(1242,3121473),(1243,140203705983135),(1244,1153061709319733436),(1245,9408979012007419617453),(1246,2548021),(1247,9445881521099398504638),(1248,9408668240540568117398),(1249,169878707732528),(1250,18740564052032768300023828),(1251,139102650605716),(1252,127008023134358),(1253,14765670605),(1254,1153061709319864508),(1255,14429708423),(1256,1720444884831944759),(1257,1441185969645805597),(1258,1148557008301686972),(1259,9445872513899875238061),(1260,2629943),(1261,4685720720192743718944),(1262,14765629588),(1263,1396185707164614694),(1264,1153054010859290784),(1265,103366442524819),(1266,968383332164452484),(1267,6936804533563641110676),(1268,11437512783995016241190),(1269,14765711508),(1270,77380587633869427754893516),(1271,886458764233279464572287639590),(1272,139654620700759),(1273,139102315061396),(1274,3416373),(1275,9445872508949925167261),(1276,118211594150023),(1277,13758603411),(1278,136354877857879),(1279,9408893424920318804130),(1280,3137857),(1281,4686035992507624718367),(1282,34155880916661280966967316),(1283,1153060607592603709),(1284,3449209),(1285,4464643554369576861728),(1286,176479737397364),(1287,36574359997423611332001809),(1288,3383655),(1289,2941285),(1290,14093884494344268505150),(1291,950360688727212182),(1292,14647174191377277050886),(1293,140204712927420),(1294,14764515349),(1295,1026940575633997924),(1296,38388006967746290587664416),(1297,703187724824897537175839735820),(1298,101166009729078),(1299,1333121018059104264),(1300,4612235510911798231069),(1301,13134969053386245947428),(1302,11400650854583918886972),(1303,309521886338902304169849552916),(1304,9445872508950931742893),(1305,1017935026519163058),(1306,13758603412),(1307,1441221703438303264),(1308,810740302977540228),(1309,4685743240939793858592),(1310,38388006981251042155921440),(1311,2531625),(1312,633901773527709959895014596805),(1313,10846928735012546469897),(1314,9408663734191356371094),(1315,13540387581146570522690),(1316,1896106156053831718),(1317,132506923442297),(1318,140754603188462),(1319,896315842521899142),(1320,38388006873147058443042848),(1321,15385147574505182036028),(1322,15237542059880044871702),(1323,11363716799950899028004),(1324,15385147574505182167100),(1325,11990861078954968186946),(1326,13134635787014290317348),(1327,1121496924677243028),(1328,8117513257767505510534),(1329,11437512784544503603238),(1330,1396185707164639270),(1331,1441220604396478496),(1332,579411555725583813176189960340),(1333,10920927384338698674214),(1334,9334881264245931221125),(1335,14020097521899197530204),(1336,626461136084909589234153734276),(1337,8855464076159572877366),(1338,8855400994427634491478),(1339,11437512798288398827539),(1340,139650191532151),(1341,35061136435334504106950676),(1342,1148555905367113890),(1343,37783433390988081404280864),(1344,4612235516959112167456),(1345,1333127614860410888),(1346,114362498031749),(1347,114852565098911132782338093),(1348,520014597561169297226174272228399463759921),(1349,9445872508401713160340),(1350,4219251282054889275498432847478918),(1351,136353804632183),(1352,1396172513025081391),(1353,114852565098911131373248581),(1354,175933739221024),(1355,846777897297813668),(1356,15975411826677053276198),(1357,140203705458751),(1358,13134635787014290317380),(1359,37783211994021603643359264),(1360,1157562001888608368),(1361,9224362949183414722717),(1362,9408830389920510238877),(1363,10920981453922841731110),(1364,7708197100478817968404084289929252),(1365,1121499673590669445),(1366,828761849185280148),(1367,1121499673590669476),(1368,1121500773102297238),(1369,1396185707164516383),(1370,14429905043),(1371,3481897),(1372,633902378470239620021729198242),(1373,1711436586065690677),(1374,1148555359906357407),(1375,66497856775239681491239059),(1376,14020088509750529458227),(1377,15790975927630359339028),(1378,137454121574547),(1379,7748434239113395355795),(1380,1441184868859117585),(1381,309520072655074539185241554980),(1382,66499000599473590939918484),(1383,93091568209844249846685716),(1384,1720444885033213983),(1385,114852565098911132782731356),(1386,1761430),(1387,76169374120719644240347284),(1388,2287643989510319243286),(1389,631419243840446821342454792354),(1390,287234733838021500808156463140),(1391,14430011540),(1392,175930249445405),(1393,13134617772615780835396),(1394,631420148985217471730276384918),(1395,140204713124078),(1396,9335178530961348853917),(1397,14093884496544566927454),(1398,1013417678029783111),(1399,2150128559605231334346751075393563),(1400,38387564232372776082063408),(1401,3137895),(1402,139650795937950),(1403,117658348609669),(1404,1657386790648406055),(1405,3121509),(1406,13171538285660035973180),(1407,14698602694),(1408,126041880375618785197236244),(1409,118210789040275),(1410,93696104915636158038458375),(1411,4685743240939995267094),(1412,896317493198864519),(1413,314470321470415540720478142508),(1414,292188005484523999757662027814),(1415,569516195697485668369336287366),(1416,14429528199),(1417,1607847196761096240),(1418,13208422764408774385734),(1419,1153060607928934560),(1420,1925217),(1421,1153060609605869629),(1422,626468994951359375908892221589),(1423,9445746390018416705693),(1424,140754603163759),(1425,9372081014208897974367),(1426,828762948696006679),(1427,8523251547150365376687),(1428,846777897163235461),(1429,66497856896837421320347796),(1430,11363649245956354228265),(1431,13208400238163494838351),(1432,9150670494044522881063),(1433,8301827554674377605256),(1434,7010550965916021211281),(1435,1720444884831887391),(1436,628944268906646712829074391188),(1437,8449437547608159715461),(1438,140752588513313),(1439,633902377769020122803006177442),(1440,5192928284428055190603983178080418),(1441,828762948898250902),(1442,314470925933343354736590848032),(1443,13208400242012121243686),(1444,3969690555134197860613838579173094094444806180),(1445,14093884494345342246999),(1446,170982179258484),(1447,828762946816958503),(1448,13577375657532561612848),(1449,140204511314031),(1450,131951059410985),(1451,631420148985217473379543826582),(1452,66497856797758229383905413),(1453,13208413748962578186278),(1454,14020097521899197399100),(1455,6490952974508166216436294962094112),(1456,6494006103054195196039),(1458,8855464055267173736489),(1459,1135007172124975158),(1460,9445881516148173144226),(1461,1135033560404377661),(1462,8634089656273022886021),(1463,36574359997417016678449188),(1464,7674638256168252850309),(1465,77380661348751840912883871),(1466,14093884498192089202719),(1467,170427993604127),(1468,14093884496544566927422),(1469,1148557008301383839),(1470,8855473082259450224692),(1471,31132127499066211769253910),(1472,2150190453584585897409895756611588),(1473,98966516506685),(1474,138553766912117),(1475,1819512527466668073),(1476,125356406153333),(1477,342311506240749574),(1478,945862058632498914051664822334),(1480,1720444882952609847),(1481,579423948211471653439678988439),(1482,846777897163571333),(1483,213310356627460),(1484,2535581006945598197911547837489184),(1485,4624934140076169162931527503552660),(1486,15385147566807594008612),(1487,1080994217999302821),(1488,950360688592978068),(1489,2576128490155799620174094440783916),(1490,140754603188414),(1491,1333157302144147492),(1492,175930383761439),(1493,108203546837467422882455593),(1494,14093884494344469831742),(1495,123314603042287727034376258),(1496,1139540462862303411),(1497,16846086294),(1498,108313439436965),(1499,1441214007192395808),(1500,202317723689008),(1501,1153045214430208145),(1502,968373436358566035),(1503,140752589545632),(1504,1697883450549501960),(1505,11437512784544503349267),(1506,1396180759832092691),(1507,1153060607593251003),(1508,139103590686935),(1509,108203214751036998244818985),(1510,1441221703773904944),(1511,936862535100989575),(1512,120960373399709),(1513,139102315258013),(1514,1148538865957093530),(1515,14430126287),(1516,16980263117),(1517,9408979024651467792504),(1518,120960373399685),(1519,14429905055),(1520,7261830582517509964676751480389638),(1521,13208440776058035019846),(1522,11437535333329435811878),(1523,1144034165945630846),(1524,1121496924677243037),(1525,7637744768020833730696),(1526,115457101795695840444506143),(1527,117659019255848),(1528,11437512784544503578655),(1529,123709823770784),(1530,13134644792563942072388),(1531,995408230879887496),(1532,14020097521898996146236),(1533,9150553443342144798840),(1534,120960708944029),(1535,14093884496544902029359),(1536,9150431836806961201300),(1537,115462479855749),(1538,139653412757623),(1539,77078245444454831120285858),(1540,140204713058542),(1541,1400652473152299037),(1542,13909417045359224873001),(1543,2029358041783033126934),(1544,35665525535645875176710166),(1545,13208400238163695902767),(1546,3088741),(1547,178126320082948),(1548,13134604257418516668484),(1549,1441221708136013856),(1550,936857587298771077),(1551,139104932864184),(1552,31132127499066211769253919),(1553,1441220604194979871),(1554,10920657160112907026437),(1555,120960239321221),(1556,1333121018260430853),(1557,13208413752811003355174),(1558,1080983771162443888),(1559,9297974246605583335548),(1560,7932955736241568268447),(1561,14429634631),(1562,14093884494345342009403),(1563,9298167939327006572692),(1564,1153061709319905487),(1565,36574359997421964816564294),(1566,15385147574504980783164),(1567,68916704534140921744228452),(1568,855784546460942375),(1569,70730204196258027511496836),(1570,15053047628335000698926),(1572,981902380337037398),(1573,140204444491960),(1574,14430126215),(1575,118211594346631),(1576,1761478),(1577,1761415),(1578,1400645875143065608),(1579,11474446838078146199614),(1580,13208364209366676987945),(1581,31133566412661804285370376),(1582,33249260523575288627798024),(1583,287233222680611878381157646344),(1584,15237582629114894598206),(1585,37783101282035264676986933),(1586,93696104915640006664953897),(1587,13208332683068297371689),(1588,1892567),(1589,139103322013844),(1590,14428987415),(1591,9261292448533922095272),(1592,38388006981251042021662752),(1593,31131869213120133549252630),(1594,9187325326054764413096),(1595,11437445230550092947487),(1596,118210789040263),(1597,2941239),(1598,122408425186410819356295234),(1599,14093884496544365264951),(1600,15237582630764162039870),(1601,1148557009912430780),(1602,1121495819527831593),(1603,140204713124030),(1605,103366442524835),(1606,1130504673687797908),(1607,1616826354777767958),(1608,633901773896658357115890008261),(1609,139104932995256),(1610,14429905031),(1611,4259615217133407037068699517697311712884391967),(1612,14429888645),(1613,14020088509751603462235),(1614,108206793631065828917829670),(1615,209460992016416),(1616,14093884498194169970782),(1617,1032478869355459468289835941907),(1618,115461875736723),(1619,226503556464672),(1620,99515802632220),(1621,7933045796687095840900),(1622,31132127499066211769253896),(1623,1153061709319905485),(1624,72845455265533977341075596),(1625,136351858475049),(1626,70728949664524332602507421),(1627,14093884491596093440062),(1628,15772459172),(1629,20771479616327491572077834781940203566),(1630,68915560935102388437680260),(1632,52896666541324006669254792),(1633,6752265023136403062824),(1634,14430027926),(1635,990886487297138836),(1636,815243901531111464),(1637,69520245219352135872135336),(1638,470472832268456841484048564264),(1639,14765711556),(1640,15369732306),(1641,3800308532600855928854),(1642,1035925232349929606),(1643,1153060608667295932),(1644,13245334269154263154750),(1645,6789226075724130082855),(1647,13134604257418516668452),(1649,129207046168757),(1650,14765670533),(1651,563012082606710825),(1652,1441182120549810207),(1653,1720444885033271351),(1654,140753663434972),(1655,1396180210076278806),(1656,14765236357),(1657,36574359997420865170718788),(1658,139104395993308),(1659,1148557008301613246),(1660,123709823385745),(1661,123709823361169),(1662,123709823377553),(1663,9445818456959310102673),(1664,9335137992517052792977),(1665,1053966022494265479),(1666,1153061708514320574),(1667,633901773896631326170330546338),(1668,15369650324),(1669,15385107008019447037972),(1671,228706539716724),(1672,140754468823260),(1673,9408879933364501004454),(1674,1153045214430224541),(1675,1153045213557817489),(1676,93998484012079937745469490),(1677,1139548160517439645),(1678,1080985420429500528),(1679,2924853),(1680,1080994217999245484),(1681,118211594543254),(1682,1026945524040351894),(1683,14094540948),(1684,2924865),(1686,118211392823431),(1687,11363716796102272589844),(1688,15101214925),(1689,11437553347727475515423),(1690,123708817047700),(1691,131957436235919),(1692,139103322169540),(1693,175930383663135),(1694,968375087236694166),(1695,287236245327382477558554165316),(1696,11437553347727475515414),(1697,1143976435209003075),(1698,15369691284),(1699,16980304077),(1700,1153060607593439420),(1701,175926021685277),(1703,175930249560093),(1704,123709823754400),(1705,15771099191),(1706,175925887426591),(1707,15369732244),(1708,15369732311),(1709,17114685630),(1710,855785096552554662),(1711,197370458325108),(1712,968383333439651989),(1713,14765162643),(1714,15369142419),(1715,123709488013469),(1716,1761487),(1717,15772336249),(1718,1153060608667254995),(1719,17181958379),(1720,8670938089729584783423),(1721,1842030525804879918),(1722,2150190453584401461496005454520324),(1724,175928370511920),(1725,15772418169),(1726,206716307161189)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2737666,get4 s2737666 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2737666 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x127c16c8101158d 0x68448d884485b3 0xf7c1d74ac7831e 0x7e41c48c0d0612) (w 0x24a45638b5f11de 0x1f9c3ae874f099e 0x1604327866512a6 0x24e424586c712d2)) (q (w 0x257c2cd88bd1632 0xebe05c89630c86 0x186405c8a4b12c5 0x16ac2d683af1497) (w 0x35ea1d7c95f0146 0x2e44b1895f0d9a 0x16b452583af12ce 0xebe4af80a30b56))) (q (q (w 0x2ba24afc3831869 0x235c2d585b106e2 0x1f7c0d088cb108a 0x191415586651102) (w 0x1a7c1e88947068e 0x16c42858d391ab2 0x258c1d7864f0b56 0xbe46b84a4b8172)) (q (w 0x32e410c81eb131a 0x15ec1eb8d0912a6 0x2e44b1864f049a 0x2ff442242198936) (w 0x260c46b842706ba 0x8644a38ce70b6a 0x26743ef898b0cda 0x193c32186650fba)))) (q (q (q (w 0x259c05c8963117a 0x24e426789291496 0x2e44b183af117a 0x1cac0fb86d88433) (w 0x2116155860a884f 0x2e44b184d10431 0x292e15583b48433 0x25a4563c6c11add)) (q (w 0x14dc0f54ae98432 0x2264267892907ae 0x235a0f5c0b912c6 0xaac6738cd3048e) (w 0x31a4073837d12a6 0x126c26389470d76 0x16c4267892903d6 0x8644b488bd0b5a))) (q (q (w 0x258c1d78ae912ce 0x1a2a0f5c9390172 0x7aa10cc66f09ae 0x7ae05c896309a2) (w 0x91e33883510d19 0x1c4a44cc58912a5 0x2e415c47138d82 0xe3c5ef88648573)) (q (w 0x23bc6ad88bd92d2 0x2832574c37d1aa6 0x25a432283b50c9e 0x1a7c3608947068e) (w 0x16c42858d111ab2 0x283605c89630b56 0x283258cc3470d41 0x24e415c892915d2))))) (q (q (q (q (w 0xc944be4a0d92ce 0x1c4c45e88ee95d3 0x63c2a347139aa6 0x1f9c3ae83b7117b) (w 0x251c1a386450cca 0x142c6ac848d0d3e 0x16c415788210e26 0x25a432783af0b56)) (q (w 0x16ae05c8963158e 0x24a2389c2590de9 0x24e450682b90b56 0x16c455e45ab92ce) (w 0x19b457545ad8b5a 0x267457588989273 0x193c33686650fba 0x7ac1be8d5b12d2))) (q (q (w 0x258c1d785ab0c86 0x26cc4c048998172 0x20824b3c6430c9e 0x194450784030162) (w 0x254c0cb802b00f2 0x28418c83150f02 0x131455a8c6910ca 0x25a46ad85ad098e)) (q (w 0x226424d8c4f12ce 0x7ac0518423049a 0x258c1d785ab0c86 0xae15c89290172) (w 0x39c18682c50c81 0x16bc2d8849b15aa 0x1e605c89630caa 0x28e33287e70e9e)))) (q (q (q (w 0xac47786551132 0x16ac32182b91252 0x258c26880b912c6 0x6ac533402b8172) (w 0x258c26885aa83d7 0x1c9c38b424d8172 0x1a2c21786028573 0x1f3c3ef898b0b76)) (q (w 0x35ac4b144238fca 0x354c03c45ab8172 0x1f9c3a78ce311de 0x934321864f0cca) (w 0x1e62d580b912c6 0x28a2d7cce30b55 0xdf42d788ef0caa 0x190c03c89691ab6))) (q (q (w 0x16ac05c8963049a 0x28e15c820280f3 0x251c27380cb106d 0x190c4c1868f05ce) (w 0x2e44b183af049a 0xe4c21186f48407 0x242c2d086a50732 0x2e44b183af0c86)) (q (w 0x14b4299824d0cda 0x31a44a9402b8056 0x42c432802b131a 0x258c32783af15aa) (w 0x1f744ce824d0172 0xb1c1ac82028057 0x126c543802b11de 0x1f9c3ef87431316)))))) (q (q (q (q (q (w 0x190c327866d0cca 0x2e44b183af049a 0xae03c88d70b56 0x18a4311849b0405) (w 0x27d44c58a090cca 0x258c32187550eae 0x9342d583590172 0xd0a101c07911ae)) (q (w 0x21942d688ef0242 0xd6410183b7032e 0xac4b48d5b06fa 0x258c126807911ae) (w 0xe0c397402b8172 0x2c545bc4079871a 0x80e06f87ee8173 0x15b2126c1f10ae1))) (q (q (w 0x176457582b98c56 0x3f607e86d88727 0xe661da821f14c5 0x9fe13f82850ad9) (w 0x1cba1d7c2c51881 0x18222b8c737039e 0x283a229c45d08a6 0x1b045d245a18352)) (q (w 0x154149821a8b57 0x6c452283a7031a 0x2134522882a8b5b 0x11642f445af906a) (w 0x6cc2a7445996b6 0xe9c36386b88b63 0x1fbe2e0868c8f03 0x1a9a410c06b045d)))) (q (q (q (w 0x1a3241bc69f0cd6 0xd5c17148658ce2 0x75c171489983a6 0xd6c3f748d786aa) (w 0x87e10f8b468fdf 0x1caa477c34d10c9 0x7c612490b9432 0x7c012822e9253)) (q (w 0x7341aa82e2803f 0x254e33a8bec928f 0x17a4b1c5e10d59 0xd241d649698122) (w 0xe2c39543ad86aa 0xce43ea49818702 0x15410d43398616 0x286621a860a941b))) (q (q (w 0x28e62b380331471 0x28665d78a190829 0x299e0e381c50635 0xd7e0e6835f05c5) (w 0x2a1e46786cd11b1 0x2f0a563c5f50dd5 0xac1294b5b81f2 0x29a60158a6884a7)) (q (w 0xd9a1b5c02b06d5 0xac13243678056 0x27fe01589fe84cb 0x2dca1b4c02b06d1) (w 0xac59c4b5f8056 0x2d060158b409673 0x2b925abc02b16ad 0xac0074ae58056))))) (q (q (q (q (w 0x560158014801f 0x32d200cc02b0031 0xac5c94b638056 0x2e3e0158c4296e7) (w 0x341a59fc02b167d 0xac55c4b938056 0x2f0e0158d029573 0x2db233ec02b0cf9)) (q (w 0xac6034b6d8056 0x1f5616687d48057 0x1f5219cc2cd0671 0x3c3ed47d58ce2) (w 0x301e083832097db 0x174a612c3850e5d 0x151434c848b0906 0x310636086791376))) (q (q (w 0x3c621c0190f2d 0x311e24184791786 0x3c00c80150fad 0x6400a8bec9913) (w 0x32d63e7860497db 0x32e600780190f19 0xf265fc3a904a5 0x18bc1724cdd8102)) (q (w 0x3c00a8c4299c3 0xd241aa872e9887 0x340e1ae883099c7 0x2022670cce10d1d) (w 0x70c1804d078352 0x15442ae4d0d838e 0x11e424184289a23 0x35362da855e9a57)))) (q (q (q (w 0xe944ff836713cd 0x354e67c881093cf 0x356e1d1839d04a5 0x6a6b5c55117c1) (w 0x35be0078019002a 0xee26b8c3690d39 0xa841da43b99826 0x32e600a8cb89827)) (q (w 0x2cae1b58b2b04a5 0x35de08081070fb1 0xed26bdc5e10d51 0x94a2f3c6a90bce) (w 0xed236dcd5b0db6 0x17843024d7f97fe 0x41c08089169b03 0x3616080801a9b07))) (q (q (w 0x2b5e17f836915ad 0x26e26c3cd370315 0x26ac4c149b98d7a 0x3626280890e9357) (w 0x362e23f8489121d 0xd161298a7d0689 0x2b4a58ac5d91629 0x1d743e94a9d953a)) (q (w 0x363e31786a89b1b 0x7f42b64d91861a 0x16ec65d4d938bba 0x36562e087709977) (w 0x365e28085110031 0x18126ccc62b1691 0x2d26cdc60b08aa 0x1baa11bc239046e))))))) (q (q (q (q (q (q (w 0x14446c442398be6 0x13fc2878bec9b13 0x35fe1c68d7e8a1f 0x1aea6c0c2a11b01) (w 0x245a6cec18d1a6e 0xe343004d9f826a 0x368e58483ca9b43 0x369608081070f2d)) (q (w 0xc8a6d3c47d121d 0x19844754da98746 0xf8438a4dab8cba 0xa7c3574dad87ca) (w 0x30961bf8c24853f 0x2d126d7c38f196d 0x17344e64b45855e 0xe3415386008b9b))) (q (q (w 0x284424b4db18706 0x156c3d887a90e4a 0x1ea6163855103a6 0x241a19cc9890671) (w 0x281c40b435f86be 0x17345af481785c6 0x17365d283a906d2 0x3662483c59711b1)) (q (w 0x1ab435585e10bbe 0x26741c946ab92a6 0x17c455c43939422 0x254e50089028be3) (w 0x281e1c48a3b076e 0x18362e4860d1571 0x18121d0c3a1197d 0x2c4c66f4a3b8f96)))) (q (q (q (w 0x32fe23c85449627 0x2dc057828d0575 0x366636e8ce2851b 0x1d145314db383e6) (w 0x1d161c281f3154e 0x146e2e5851b0d31 0x32da65ac5d91969 0x143c2a44db58e92)) (q (w 0x18a46854db7977e 0x10fe21f89ec9b73 0xdd26ddc1b50169 0x10fc34c43758676) (w 0x36a61088da8887f 0x338a4c2c9851089 0x176c2c74dbd8542 0xeb617083ac8b1f))) (q (q (w 0x29ea6dfc1a11409 0xd4222495392a6 0x11163608c38806b 0x29da5a5c6591695) (w 0x193c6504a778cc2 0x29be3218a6e9873 0x2d6a6e0c1b30f85 0x6c448d4b5b8cc2)) (q (w 0x350632d8d409b87 0x19922e1c25b0b85 0x195c2244dc58c86 0x263632b898c8893) (w 0xfa2632c65f18c9 0x19246a643e98786 0xd161b383449a9b 0x2b4a40ac64b1029))))) (q (q (q (q (w 0x197c6c94ad38c92 0x1836308860c9b27 0x279a308cd0d14d1 0x168c65d49e7864a) (w 0x247e2d1891e94d3 0xe4a1e1c3c31b59 0x16942c743938cae 0x2ce66868b388b1f)) (q (w 0x125a56bcd0d15ad 0xf0450c449783a6 0x2d262d38b489433 0x1c2200fc01f0759) (w 0x18fc25743ad86e2 0xdc4070851905fe 0xe4632683908e13 0x28623d4c64d0f51))) (q (q (w 0x2b1c5c94a199772 0x18c454c4ac7974a 0x176465b889b100e 0x2a663928ba69137) (w 0x253a5d3c47f1971 0x14c46d74cbb8b22 0xc2425f856e9b5b 0x371e32e87470f6a)) (q (w 0x18126e4c63b0645 0x2cd436d425f84be 0x295437b4b359ab6 0x8ce11985ea94ab) (w 0xba22f5c1390311 0x254c1db4dcb83a2 0x350425f8be292a7 0x201c400874f0f6e)))) (q (q (q (w 0x15ac63d8d40897f 0x12fc65b84bb097a 0x12fe1c485510bb2 0x2eae0fc8c8f1755) (w 0x152a647c1b10a95 0x1784357454b88fe 0x19f62e9867c9b9b 0x94a6e7c1070f39)) (q (w 0x216a5e3c369178e 0xd242e14dd18032 0x27d43d588168b87 0x3734397481783a6) (w 0x37361a4835500f2 0x235c17181d90005 0x36f46e640038c9a 0x374e03c89529b9b))) (q (q (w 0x28ec580c9f51601 0x123428588bc9477 0x1060208204917b 0x2092102c67b13d9) (w 0x209245ec1a9117a 0xd5c424806b19f6 0xb145924dd5940a 0x1d6417481270776)) (q (w 0x1c8c55b89f50dfe 0x22f46ea822f0e3a 0x19340e982ab0a16 0xcc44a5896b127a) (w 0x1c8e26685810b0a 0x1c8e391858511e5 0x236a45ec5851181 0x22f43918b258b0a)))))) (q (q (q (q (q (w 0x22f623f85468e47 0x27ca391c57b0e45 0x25a26eac0d9093e 0x8541fa810700e2) (w 0x375e01b84b492d3 0x266e33c89d71335 0x275e0e381c5063d 0xeea2d8c48d0b61)) (q (w 0x36f603c83b71b7a 0x1c8a6ecc38d1af5 0x2640c64723899e 0x339407284ae9bb7) (w 0x377633d849d158a 0x243a11fc23f0735 0x94a1cdc5030a2a 0x2f644874ddf8516))) (q (q (w 0x25ca6f0c6390cf6 0x1a744ea866b166e 0x12f409349d58a16 0x1c8e2c48722966f) (w 0xa6f1c2a700f1 0xec40014de599c6 0x378c1de43b1871a 0x18e43fd4de3876e)) (q (w 0x2b1a2e3c5c717b2 0x338a3fdc6790d82 0x8f66de8de3047a 0xe3c4a94ac78dba) (w 0x36f616482e699c7 0x2afa6f1c0d90fb5 0x36448b4abf81b2 0x22843fd89729bcf)))) (q (q (q (w 0xb8c12b83bc8ff7 0x65c3b14de986aa 0x13344674763870e 0x2b3e3268ace9bd7) (w 0x1fea6f6c57b1296 0x37b23fdc50b1a82 0x3dc3fd874713ea 0x24f23fdc8c1058e)) (q (w 0x16143fd8ded899a 0x1c8e2c484cf0e46 0x1c8e39184cf1649 0x27cc25a8a41132d) (w 0x133c49e47fb8a32 0x37be0658a8a9483 0x142c39180cb1aae 0x37ce26788489be3))) (q (q (w 0x37c652085811be1 0xf22680c1b51a01 0xf6c21480150032 0x1945634df587ba) (w 0x2b1e06780d5023e 0x19f26f8c4cd1be1 0xc6c08385f715ea 0x127450b8575121e)) (q (w 0xfd41ea863f0c7a 0x23ec25a87e3042a 0x23cc45088490af6 0x32c2c48331099e) (w 0x37c435186d50a16 0x290233ec72301a6 0x13346f8867d0d9a 0x29060738b4e8cfb))))) (q (q (q (q (w 0x19f45a7c4cf11b5 0x19ec24e8aa28cfb 0x7dc6d94df18a32 0x1d4c1708ac7044e) (w 0x1d2c4c48b07156e 0x25ac4608d410556 0x3dc2c484cf12c2 0x33c06a8307018e)) (q (w 0x19ec6d38c8e83ef 0x275434e89f710d2 0x19340e982e5068e 0x160c46085771296) (w 0x201c266893d0d9a 0x35043a3874f13ea 0x7dc26788490a32 0x2d3c07b82c701a6))) (q (q (w 0x7de2c2867d0e46 0x89e2858d571515 0xb8628c8d570ff5 0xc422bbc2c70d29) (w 0x15e4170431181ee 0x25cc424893d0d82 0x32c26784cd1142 0x161439180d303ee)) (q (w 0xe540f98a6285c3 0xaac1578810872b 0x160e04880ae8af3 0x19f64658a1d05c5) (w 0xb8a391c7311889 0x29aa3fdc22f147e 0x2cb21d7cb2d075e 0x284401349c39386)))) (q (q (q (w 0xb8c1658b8a93ab 0x287624e84ac93ef 0x18fc18d4ac78a06 0x10a424e8640960f) (w 0x12ca5a7c1c70392 0x3c00a83cd01ca 0x172c6fa84290032 0x19e41d48b929717)) (q (w 0x1d0c4948ace8753 0x1ea466f87b10e4a 0x7e4163864d03a6 0x1ea458d8b2c8f53) (w 0x31ec62c4929858e 0x2b9c1be85d70612 0x6fa573c1f9190e 0x18e425641bf87a2))) (q (q (w 0x311668f82e29637 0x11145a785f1178d 0x32bc33c850b1462 0x17c604980b0888b) (w 0x31ee28185150e05 0x1c56097812b0e29 0x17dc10983fb0ae9 0x32be05d80e48bef)) (q (w 0x24126d3c4830a89 0x1a742b08db38c72 0x24122b0c50b19ae 0x142c6fa8b8b1ada) (w 0x35b621483cc9717 0x80c31c851b002a 0x37d45c589051baa 0x101c6d9451b8a16)))))))) (q (q (q (q (q (q (q (w 0x142c58b854f13da 0x2c5e5188bc6880f 0x58a5c5c5b319bd 0xf543814df78132) (w 0x37ee15a82529bf3 0x62a6fecb4b0e6d 0x2c6c34e4dff8132 0x2c6e64588748d3b)) (q (w 0x13e2645c1a11079 0x27dc46544f98e66 0x26c24fbc1d3165a 0x1812700c5db07c2) (w 0x18f42b34b5396a6 0x38162ec8b4a9c07 0x180207cc0f901f9 0x4046e740fd8542))) (q (q (w 0x381e00783cc9b9f 0x35022e3c50b0b8d 0xea467b4e0981ee 0x18c413f43a98d82) (w 0x2a9624e8aa499ef 0x382e32288171a1d 0xc8a706ccbf1859 0xd5c4e94e0f820e)) (q (w 0x1b7407c8b0493a7 0x3e61bf8c250e56 0x26745f184bb196d 0xa9c3024b059422) (w 0x208615688209c23 0x205e2858def102d 0x2e7e34f8b9f0605 0x35726f7c2151c1d)))) (q (q (q (w 0x159a106c20d064a 0x253a1eec1e907ba 0x337a3d4c95b0f52 0x1b5c39a4985930a) (w 0x28543554d5d8562 0x23141c488ac8d57 0x346c2218b9e942b 0x2f4c25a86390c7e)) (q (w 0x2e7e28c80e106e2 0x29fa707c8a70ba5 0x31a44a84e1386b2 0x74c5894e15924e) (w 0x25744a282ab0c9a 0x321446a85970b22 0x13444b0859d1176 0x321670a85a50b46))) (q (q (w 0x2dca3f0c7e10cc9 0x32541f5878b07b2 0x2dce24d8ad5098a 0x2dca70ac5970bf5) (w 0x225c6428937156a 0x2cea44bc8ed124e 0x18342e94ab581c6 0x320c161856304de)) (q (w 0x2aea161cb41155e 0x13122b1c5a30b52 0xe3c70945d38806 0x126c4e5460d832e) (w 0x1cc45d7853c9397 0x14f6293853c96e7 0x151a213c1f3084d 0x10ec03f4c8389fa))))) (q (q (q (q (w 0x32160eb858e8877 0x34ca709c5b50c09 0x1b0443c4d338cb6 0x122c668843e90f3) (w 0x10fe24e84ff0cf6 0x213a303cd8d0c0d 0x10fc2a24e1786ae 0x724320443f89fe)) (q (w 0x65c40544ff838e 0x1741914e198352 0x387626788849c37 0x1aa270fc7ab1831) (w 0x16046444e218572 0x18743494c89985a 0x141455246918d22 0x43408283c88d27))) (q (q (w 0xd6c1a68770954b 0x2ee65dc895c9c47 0x1a8434f86790da9 0x1edc10f855a8dab) (w 0xdec3ff88010f56 0x19242a889390bb2 0x4fc1bc421f8b6a 0xf2c1e684c486f7)) (q (w 0xe2433685869273 0x1eb457186648b0f 0x343a571c6451412 0x21ec34687ab0c46) (w 0x2b8e57187f30c8a 0x343e26789eb0f89 0x171639887bf0b89 0x1d4a3dfc6cf0461)))) (q (q (q (w 0xd5c0984c6198c2 0x4c61ac81309c4b 0x389e338866f14d1 0x942714c3590769) (w 0x2ec08842518556 0x38b60d48ac89c57 0x13fa717c4cf1199 0x26cc3544e318936)) (q (w 0x26ce321866d0c9e 0x38c2719c43909e9 0x1e6429a4e358cf2 0x2d3e33f8b4e8f33) (w 0x155c25a84e70d21 0xfac538455787a2 0x38de009800d002e 0x1e622e1c2ab0b85))) (q (q (w 0x14446a84e398bc6 0x38ee22b86f49aa3 0xc02225c73d0895 0x70c00981c71952) (w 0x1f4461888509c7b 0x71c00b8389071e 0xdf40e28013001a 0x21d465483029c7f)) (q (w 0x108420d8b4e9c83 0x1674207878c969f 0x145c22380e50ace 0x12b426e8bd70852) (w 0x1f1424d84b109fe 0x4c0068017099a 0x245a0e4c1c90386 0x3400b81c909a2)))))) (q (q (q (q (q (w 0x284c5f141c98026 0x13143eb83df1832 0x3400b88a918d2 0x16d4324849b0026) (w 0x2d3c2144447914a 0x126c3c8844717ae 0x13343e283d507ae 0x3400b81c907a2)) (q (w 0x176440741c98026 0x126c71b84c4888f 0x5c26687c51a8e 0x7260e48013001a) (w 0x13762b6879f0ad5 0x326a27fc76907a5 0x143425a44e989d2 0x1e7e28680e48ed3))) (q (q (w 0x2c6c18080e106f1 0x93c0e181c70486 0x68454f424f90ea 0x139c286801b06ba) (w 0x284c69585449427 0x1fac45486c5169e 0x1e343e882ab03f2 0x2224127832b064e)) (q (w 0x5c2c287d70392 0x19242da8013001a 0xbc2127c2dd114a 0x26ac30242f18cfe) (w 0x26ae2da85d90cda 0x1f6c673859d10e1 0x3400b88a5049e 0xd74720424f8026)))) (q (q (q (w 0x4c0e3834706b2 0x39c09341c78386 0x93c2c8888c9427 0x1c7441087e8849f) (w 0x39440b81d3036a 0x1e343c88a8b0fb6 0x101c00b8013001a 0x93c36585910bfa)) (q (w 0x1a72203c1c91112 0x205e2858cd71c1e 0x205c17b859d080d 0x90c2fe85911516) (w 0x222412786cb183e 0x2f24446424f8392 0x133c3e288810c8a 0x101e0098017001a))) (q (q (w 0x2a7e69c83d7102d 0x90c2fe8407068e 0x133c3e281c91112 0x245c328801b0342) (w 0x4c00b800d049e 0x2a7e1218a9e9637 0x343c17b84090475 0x70c2858b4f9a72)) (q (w 0x245c26787c5038a 0x2a7c0098017001a 0x2c6c14d82ab10e2 0x1f140e488890bfa) (w 0x4c1278917099e 0x2e3254fc00d002e 0xedc3a9899d07e2 0x38c4454864f1c7e))))) (q (q (q (q (w 0x6c0d081c51c6a 0x93c48b84cf0f8a 0x2c6e0098017001a 0x2c6c1a38561102d) (w 0x90c2fe8a9f1122 0x1f1240bc1c91112 0x93c48b84cf1ab2 0x142c0098017001a)) (q (w 0x224254fc1c91112 0x19ac71f8b7918d2 0x1f744ce8d210d3e 0x2a7c3c886450cca) (w 0x90c2fe850b1a72 0x22a432784cf0f8a 0x205c12789170d82 0x5c00981c91112))) (q (q (w 0x70c5a74243801a 0x3426787c5038a 0xaac4388013002e 0xd1c34b84070536) (w 0x22a432781a10486 0x72444488170d82 0x4c00d824f122e 0x245a0e1c00d002e)) (q (w 0x341278243899e 0x2b8a203c013002e 0x12b43c883d10b6a 0x3412789171ab2) (w 0x205e24d8013002e 0x205c27e8bd70851 0x126c0e488891a62 0x1f140e188a506ba)))) (q (q (q (w 0x5c009801b080e 0x6a41de401b801a 0x359c44441c3855e 0x2f3200dc01b0392) (w 0x190c33683891512 0x245c00d8e1c902f 0x4c00b800d049e 0x142427e84288037)) (q (w 0x10cc3378c849513 0x91c571855b0ad6 0x262c50888151576 0x1f742da85510f56) (w 0x356433287910fbe 0x2f5c3eb8a890ca2 0x191c43f835918d2 0xf7c24d801b0fb6))) (q (q (w 0x22940e4888918a2 0x245c20387c51c6a 0x4c00b800d049e 0x15f44c687d6848f) (w 0x42c5128e3f0662 0x205c44688510fa2 0x19b41ac89831752 0x1f7c4c587e70eba)) (q (w 0x1f1433287dd133a 0x91c454864f080e 0x245c00d87db0c8e 0x4c00b800d049e) (w 0x6d45f98a8c8afb 0x21c4289848d00f6 0xa6c155882f0fd2 0x15fc1c789d3141e))))))) (q (q (q (q (q (q (w 0x2224124816f032e 0x19943f3875d0392 0x191c12388a90c9e 0x93c48b801b0fb6) (w 0x22940098017001a 0x144c2a3416f8afa 0x12340d98249905e 0x16841db87e906ae)) (q (w 0x1f9c3ae81c91112 0x91c454864f0cca 0x245c00d87db0c8e 0x4c00b800d049e) (w 0x5bc428857d114a 0x684246824882df 0x16840b787e9031e 0x193c2be88a51c7e))) (q (q (w 0x101c3e282471152 0x245c00d87db0c8e 0x4c0e48889049e 0x2cd200dc017001a) (w 0x6c49c416f8216 0xb1c1ac81988393 0x9262dd868a848f 0x1372127c5850fad)) (q (w 0x133c62444078eda 0x109420c841f0392 0xf24256457d8036 0x1c0a40bc01b079a) (w 0x724624887f899a 0x6c2128419083e 0xf341e484b10f3e 0x1e7e00d881705ba)))) (q (q (q (w 0x724624859d0485 0x6c20c841f084a 0x93e0fc824e8487 0x31642c7842d1089) (w 0x1ee43e78559039e 0x1d1c3a587ab173a 0x10b632485b5077e 0x2b740e781d501f1)) (q (w 0x29dc18582ab070a 0x312433083bf0f16 0x1f5c3c6824f0392 0x107c21282430b0a) (w 0x19c4216801b0832 0x16d4317862b0cde 0x1e342c887910c92 0x15f448785850fae))) (q (q (w 0x106420f84250486 0x130418740f98036 0x1b7439782cd0faa 0xf940e781d514ee) (w 0x1eb42ee856f0ab6 0x1fcc0ee874f1422 0x154456987f90fda 0x93c2c287d701f2)) (q (w 0x90c3c683bf0f16 0x16443c886490b6a 0x3124330857d121e 0x109420c841f0392) (w 0x62c08840f98036 0xa4c1bc815f02b2 0xc7418d8ccb0482 0x16140e486690d62))))) (q (q (q (q (w 0x90c2c88c6f0d06 0x1f6c19382d30c82 0x6c1e684250f3e 0x72c52f8aaf079e) (w 0x1eb42c287d719be 0x19043358ad30fe6 0x192407c87d105a6 0x243c2c887910b6a)) (q (w 0x10941e683cf0afa 0x1f6c00d8419083e 0x205a07cc6850f3e 0x21fa07cc0f909ce) (w 0xf2407c8797120a 0x10940e48c49079a 0x3e600d8419083e 0x280a0acc19b1405))) (q (q (w 0x1b0421f41c9832e 0x114c2ef8c388487 0x1e44b1872e849f 0xc7606780068617) (w 0x1d742a8827f0771 0xde63ee8a110fce 0xe162a8827f0a75 0x3e21dcc6c51a29)) (q (w 0x641dfcc2d001e 0x15221e7c4831786 0x1c42c144258d8a 0x32ec673896e885b) (w 0x262c34844c18b2e 0x2edc2da853b8eaa 0x6842cb8cbb12de 0x139c286884d06ba)))) (q (q (q (w 0x26d45db4559918a 0x684341c6910afb 0x262c67046b186ba 0x262c5608b2c8f17) (w 0x6b4564479f93ea 0x1e2e4fa878a835b 0x1f5623f848917cd 0x265c31c84431921)) (q (w 0x2502221c4af096a 0x13c437a47d7899a 0x205e2ce89728fb7 0x307c4ba85591115) (w 0x126c3eb89308ab3 0xbcc2ac8bb50962 0x25cc13582f505f6 0xbce6e7831e84d7))) (q (q (w 0x133420785551975 0x25cc46f8817118a 0x4e43ea854685eb 0x20a428680e102d2) (w 0x65c0d4884d10da 0x2b722aac18f0342 0x256c2acc1f90aa2 0x32ec2c286490b6a)) (q (w 0xbcc57a8c748fab 0x1d5c38f822903e2 0x1e7408a837d0776 0xbce46282d31556) (w 0xaac17987d511ed 0x25d433486cf12de 0xbce46289e3183e 0x25d432485b50ab1)))))) (q (q (q (q (q (w 0x256c4b782270556 0x23dc65d85850b2e 0xbcc19382f90cce 0x25042aa88c50396) (w 0x237c40b826b05ea 0xec0f7426b92e6 0x7ba179c4b51aae 0xbce17980370b22)) (q (w 0x142c4ba84c11189 0x2a8217ac2dd05e6 0x28144b744c1976e 0xd5c46285971976) (w 0x34c17a89410356 0x2a140f74555909a 0x133449883eb0b1a 0x38b44b78829091e))) (q (q (w 0xd643c58755176e 0x145c4ba8be70c96 0x6ac2aa85190a0a 0x250446282dd0396) (w 0xbd64b984e705ea 0xbca247c03b1bad 0xbce4b982dd05ea 0x260a17ac2ab1c51)) (q (w 0x1fd417285558c5e 0x337c3d887af0e86 0xbca3eac64b0b6a 0x9ae4b9826b0b3a) (w 0xbce08181090f39 0xde01d80370961 0x154447147d78936 0x21fe5eb8be6902f)))) (q (q (q (w 0x222e24d8d3109fa 0x222c471c4d11281 0x34e4471488b9ab2 0x222e445826a91c7) (w 0x3a4cbc4650995 0x13124e9c5170a0a 0x13f40074a0f87ee 0x34c2512c48f0a12)) (q (w 0x21643ce4a8d8936 0x12bc5fe80bb0282 0x21fc179849b09fa 0x7bc0f68245151a) (w 0xde24d80370936 0x25043eb840f03dd 0xde46284b7006e 0x2b520a0c55116dd))) (q (q (w 0x253a01bc88b006e 0x1f7c4e48c051afa 0x256c2a8855d0f56 0x191424d81cb1392) (w 0x256a3ebc3d1129e 0x253c32281cb0282 0x1f5c5528a790b12 0x9ac01d83d11152)) (q (w 0xda0a0c0371116 0x305466f47d78b36 0x19144ba85b50cca 0x256c60288e312de) (w 0x253c0e587d70b12 0x9ac44580370282 0x2ec0608164806f 0x34c1b182e28283))))) (q (q (q (q (w 0x52626f81488faf 0x1a4226fc49f1949 0x355a1b2c3650b7a 0x143466348598a1a) (w 0x222e267893090ff 0x199201bc26b006e 0x6941de426b9782 0x74c40b48a986ba)) (q (w 0x1fd42aa82ea902f 0x337c3d887af0e86 0x25ca175c5b50c96 0x12ba2aac59709a2) (w 0x165c4b948e38a0a 0x1a1e31586869393 0x29e624f80db095d 0x2a364708c4b127d))) (q (q (w 0x12bc6728caf15a9 0x312a250c4a109fa 0x2e0c34143298652 0x15142da84e70a22) (w 0x100c46c8bed11a2 0x165c23281970b22 0xc5408586b910aa 0x19e426384c511ba)) (q (w 0x22ac36286390cfe 0x3852194cc4b0652 0x1acc1d28315132e 0x312c2c283290d6e) (w 0x133446643298d8a 0x2e3c1f5800e8807 0x30443178a7e932f 0xf6e1ed8d34953f)))) (q (q (q (w 0x277a07dc74901f5 0x176432b81f910de 0x106c28880888e93 0x28614c80a08113) (w 0xa6632b8cd918b1 0x5624efc53b1151 0x7fc5f141598552 0x29dc24a8d189543)) (q (w 0x16741964495859e 0x237435e86691583 0xc5469286409593 0x19a433c8ac90626) (w 0x164424d88dd0d7a 0x2372189c8dd190e 0x142c6f54b1b990e 0xc4e46e8313119a))) (q (q (w 0xc4c4cd89ff1591 0x237435e88751636 0x101e203872a8627 0x7e432d8be50531) (w 0xa6662c87bd0e9e 0x30d430281f5123d 0x28444ce87cf168e 0x1d4c3ac852d0a66)) (q (w 0x65c1c783bb0d5e 0x2fb2564c2ab0cae 0x32fc0d88ddd1b4e 0x2374365850b1b6e) (w 0x42c2014b1b8aa6 0x2b5420188ce965b 0xcb458d88cf165a 0x2f7c4664b1b8b22))))))))) (q (q (q (q (q (q (q (q (w 0xcb446f8b1b03ee 0x23420fbc31311ba 0x234c5be8ac90b22 0x23640fb88550b0a) (w 0xc4c46f88c90b2e 0x7e444d41f79156 0x37f244dc6570712 0x1824401807908de)) (q (w 0x1f243dc85b70b72 0xe4c0ce8b47161a 0x15442ec85210cae 0xc8459688548727) (w 0x35e258dc37d071e 0x2c6c65b88070eba 0x1644468839303e2 0x2324155889b118e))) (q (q (w 0x161446988ab11aa 0x233c18988df0a42 0xe4e46e81f7183e 0xaac5ef880f10a9) (w 0xe2414c48559156 0x16444688855118e 0x23645be8393119a 0x161446788d31926)) (q (w 0x237445581f7183e 0x7de2ce831311be 0x27ba189c00901c9 0x2fb21c9c74f0f6e) (w 0x95c66f485597ae 0x226e32285b916a2 0xf7c1f88be311a5 0x109e1668426918f)))) (q (q (q (w 0x244e0ea89131851 0x1aa440383931001 0x2ec26343938cb6 0x30e061864093df) (w 0x282537c7e114dd 0x134446740a188d2 0x13f423c8bec88d3 0x1aea58dc8cf087a)) (q (w 0xe2463f4b2d9b0e 0x2c6e2668b1a969f 0x22ac2c88b9911a1 0x2e3e2308c5096df) (w 0x2e3c5f684db0ba5 0x136e21e8b1b119a 0x2e22e9c4d111b5 0x2e62ec8a11133a))) (q (q (w 0x190c32787e116b9 0x233c543843e9637 0x236c5e48e2e971f 0x236c234868503ee) (w 0x38ba5dac68503ee 0x1a140fb88db18a2 0x2f046af88c69783 0x2ed45c488d11c5e)) (q (w 0x1a140fb88db0c9e 0x2e262468182918f 0x1344467849b0f05 0x1a140fb88db1c5e) (w 0x231c46f85fd176a 0x122c2878544918f 0x231c46c88cf150e 0x1a140fb85d28a1f))))) (q (q (q (q (w 0x143e20b850e976b 0x2fb465f850b119d 0x231c5438b8f0a1e 0x3022287cbb5119e) (w 0x6bc0b748c78bde 0x153426d854882df 0x2a1e70f87ca89b7 0x26c25c7c50f11b9)) (q (w 0x2df4468865703fe 0x7dc2c2859111a6 0x165c62883df11b2 0x2f0606f8de2976b) (w 0x314c56a80bb0795 0x2ed42e943cb98a2 0x2f262848bec8ba7 0x236a09fc13f0191))) (q (q (w 0x21525f2cbb508d2 0x12bc24d8be509fa 0x2f9e4ee88558936 0x21545f3850908d1) (w 0x2f92234cbb511b6 0x2f0242ac49b1a62 0x2a8a5dac83318a6 0x441894aa38a0a)) (q (w 0x12b405e84e48627 0x32bc01c8c1c817b 0x2fb44cb89a508f2 0x174c467846910ea) (w 0x128201cc14b10aa 0x174c46780390296 0x1eca01cc469176a 0x2f0425744698c86)))) (q (q (q (w 0x2932250c49b18a6 0x19e435b8b93052e 0x33941e589ea8ba7 0x1afc2e947b38936) (w 0x21d427387b290ab 0x282c2eb8a9a949b 0x23445c189b10d1e 0xe446f8d590942)) (q (w 0x28443ef898b149a 0x237432186650fba 0x31a446986510a1e 0x2a6e27e8bc88073) (w 0x128441981a10071 0xf7c26888cf1536 0xe624d8bd7098a 0x2354464859d16dd))) (q (q (w 0x23645c1850f11ba 0x6ac28788dd0b2e 0x145c28289968943 0x1ecc54d88cf0942) (w 0x131443a803911b6 0x21ea01cc49b17ae 0x1812250c7ab1316 0x21d62ec850f950e)) (q (w 0x21ee6d78af317c5 0x14bc03c84390e6d 0x3284354868d0d1e 0x1d0c4ce87f91696) (w 0x236633686590e72 0x377a18ec0d50639 0x10b2133c33b04ce 0x28e4226442d890a)))))) (q (q (q (q (q (w 0x1216069883a889b 0x30c2274c64909d1 0x132c31f83df049a 0xf4a126c10b098e) (w 0x3b436c4a398042 0xe0436b40e981d2 0x143445840ed8716 0x4a437148b1836a)) (q (w 0x23c04a81770f2e 0x2a14628846b0226 0x31642b785d707be 0x1d2c3a687b90e1e) (w 0x21ac1c38b7701de 0x310c2a0818f0366 0x7e42a8850909fa 0x230c11888f50cbe))) (q (q (w 0x150c2ce858512b2 0xe2435c89748253 0x3dc23583090302 0x314462c892f0bae) (w 0x1c6c1ef89891422 0xaa40db822d18b6 0x4a4413806b03f2 0x8c42ce88f51186)) (q (w 0x13f462185410a1a 0x150c2c289590a12 0x1ac15e88988253 0x5de15481d301a6) (w 0x1c5215ec59d1185 0x54c0a88023086e 0x1ebc373822b113e 0x226439f8741156e)))) (q (q (q (w 0x209c0d9886b01a6 0xd5c15e81d302ee 0x1614094895911ba 0x139c0c7891912ca) (w 0x310c227850d1096 0x13da094c50909fa 0x28ca0bbc4fb0822 0x163444e44a5894a)) (q (w 0x3e43d344f78036 0x6e00d889c89f7 0xa3238ac4891b75 0xdbc18147a7811a) (w 0x1a0456d489d83ce 0x2a1e28a869e9467 0x2a0e4598a831255 0x1aba2e7c1e70b9d))) (q (q (w 0x65c4154a9b8a62 0x2ab45728b3895b7 0x37427d4ae585a6 0xfec6894af381ae) (w 0x1b1411843fb842a 0x13f42848cb896df 0x2e4e15488a89707 0x1a342f38439148d)) (q (w 0x19b432786431636 0x1d74336868f09ae 0x26743ef898b0fce 0x190c32786650fba) (w 0x179e4d9896708ba 0x174a3e1c1b50f85 0x1aea523c5130d82 0x1c1e335862b0e0e))))) (q (q (q (q (w 0x2ed627e8509121d 0x31ea5e0c1370315 0x98421d4bc98a16 0x4fe16d813e84c3) (w 0x369a16dc1b31bb5 0x144c680443b8a12 0x1586365856097cb 0x2a8a5f3c6cb044d)) (q (w 0x1afc2224aa3893a 0x1afe32e8e00888b 0x1712161c6bd0585 0x2c04445c58b46) (w 0x1a1e30e86868113 0x1c8a31bc6371465 0xb1c24b47238b4a 0x28ce0d78b34892f))) (q (q (w 0x12523c5c64b0f15 0x195c05c44958cc2 0x2b966868ae48173 0x30ea3cac42f0f29) (w 0x19243cf4b358ca2 0x277e1ae89de8f3f 0x183225fc65d097d 0x27d44fb460d8c96)) (q (w 0x169e2d386aa93ef 0x2da2355c501191d 0x11f42354b6993fe 0x92e120824a88fb) (w 0x2b445f6ca011751 0x30263678cfe980b 0x5b260ac2570ab5 0x2b4a60ec51306e2)))) (q (q (q (w 0xd8c4d74c2d8cda 0xccc18649af8c96 0xe245d54335866a 0x10b6043842c9757) (w 0xe4a1dcc50d0771 0x1b3466b4c318712 0x30ee06c8d629873 0x1eca0d2c1a50a45)) (q (w 0x10cc12445239122 0xdae1b58d1a8493 0x25b2448c38f1535 0x2b046254a9b8b2e) (w 0xe440fc8aa69583 0x16144a688c312b2 0x165c4b685910b3a 0xe4456089748723))) (q (q (w 0x14da1c8c2dd060e 0x10ea29bc1f7114a 0x265c2624ac18d8a 0x1adc31c867f18df) (w 0x31d63628c4b062a 0x31d447a83910a6d 0xe4656088a515aa 0x1ee43a788031b21)) (q (w 0x29ea29bc3890f7a 0xabc51b4ac1858e 0x143467d4c758352 0x31fe2868cf898f7) (w 0x2532642c5091885 0x25645d58c8f8b22 0x2eae15e80f70b0a 0x283c3d984fd1909))))))) (q (q (q (q (q (q (w 0x2624508874912b2 0x212c0d083bb0ea6 0x2eac497849b1ace 0xc1c19688a50556) (w 0x1d261c482bd043a 0x311c2a64a0f9536 0x25d4362842509fa 0xa646474a0f941e)) (q (w 0x16144b689590bb2 0x25d41c482bd0b2e 0x283e5078bab9896 0x1adc21d867f1885) (w 0x1512621c37d197e 0x8b40358827091a 0x310c184874b156e 0x25344ac812903f2))) (q (q (w 0x25d436285910b0a 0x283c15e82ab0e92 0x4a654d80f71756 0x165c4ba874912d9) (w 0x2eac094892f0722 0xa662ec82988253 0x27d456780d5092d 0x1d2c3dc8ab70e8e)) (q (w 0x2b923a4c30f092f 0x1b1415f4a0f864e 0x310e3628b889757 0x14341918cf11b49) (w 0x2edc1dd88ff06fa 0x2a6c09488f50556 0x3b45cb4c85857a 0x227c66f85b90b6e)))) (q (q (q (w 0x22625cbc64d03a6 0x23fc4e28b971a3e 0x161445889591096 0x21ac69d89750d8a) (w 0x7c44138125190a 0x2a9c4108c29045e 0x74c4b287550e3a 0x321615e8a9b0556)) (q (w 0xe3c4ba86c50d6d 0x3246256863906fa 0x169a649c6c50a89 0x32445918d3b1402) (w 0xaf4155891910d6 0x28746238c9312ea 0x2874623860f1536 0x212c2ae850d07a2))) (q (q (w 0x2b3c44c86290c62 0x74c64289f50f56 0x36fa2d3c64d057a 0x151c286884b11fe) (w 0xaac69d886b0366 0x183e24682bd1536 0x23fc0cb8b971389 0x1614458886b12b2)) (q (w 0x183c4ba86c51756 0x1d544108c29104e 0x1cfc4fa8ab70f5e 0x169c162863b05d2) (w 0x25940e9864d0556 0x2a6c09488f5057a 0x2c1438d45a7991e 0x25f40f8837d0452))))) (q (q (q (q (w 0x2a5c6d281cb063e 0x8a616983271556 0x332c3a9837d1609 0x8a41a3824b077a) (w 0x24bc10e884b0342 0x2b2443582ab05a6 0x24642c289590bb2 0xc9c2c8894d1536)) (q (w 0x169c0fb8b6f12ea 0x183e15e812911ea 0xdb4070887f17d1 0x21ac155821d0452) (w 0x16144ac85d91592 0x16444a68a9b1232 0x4a447a8b6f12ea 0x169c0fb860f057a))) (q (q (w 0x2c3c26341f7925e 0x1764564886b0216 0x16444ac894d1106 0x229448c83270b0a) (w 0x4a447a82bd043a 0x8a61c889751536 0x25345648bdf10d5 0x23d448c85d90b22)) (q (w 0x2a6c1c889750252 0x16144ac81f7057a 0x243401d840c83ef 0x164419382d314be) (w 0x212c2868c268077 0xec0fb88dd01a6 0x4a447a82bd043a 0x33c201dc1f70196)))) (q (q (q (w 0x34c42583918a1a 0x297a2d3c1f711ba 0xec23c85a7144a 0x7dc065812911ea) (w 0xb4c2c88cbc8077 0x1304458460f864e 0x34ec410801f104e 0x227c3d8875d0e4a)) (q (w 0x65c4a683d103a6 0x14346ab84b50556 0x237406780d31096 0xec6d2886b0c1e) (w 0x23d410e891912ca 0xaf40fb80cb0252 0x47c10b403b9536 0x1d0c117801f075e))) (q (q (w 0x227c3d8875d0e4a 0xaac4a683d103a6 0x212c2868d57096a 0x259446e80cf01a6) (w 0x32c09488f51232 0x7e54d82bd03ee 0x4a447a803b141e 0x1e5a01dc1f70196)) (q (w 0x16c425850d1876 0x23742d3801f01a6 0x16144ac803b03ee 0x1ef454c831a803f) (w 0x253408889b11ab6 0xaac11486570bb2 0x164458481cb0016 0x2ab430789751672)))))) (q (q (q (q (q (w 0x2dbc19382d314be 0x256401d83df003e 0x2a6c0fb80cb0b0a 0xaf410e812911ea) (w 0x1404272400b914a 0x13f4668401f8272 0x1d741cc403b893a 0x4e459641118e9e)) (q (w 0x73c2ac411f8cfe 0x1cbc33b85e9054e 0x1b7436c827f0f8e 0x29dc184856d0dc2) (w 0x19844c48a110672 0x1ada094c55103f2 0x1b746f241f78cfe 0x8a6169831e842f))) (q (q (w 0xaf6322855119e5 0xc041a381cb1595 0xef219cc5b505fe 0xa8c1ad85c10a76) (w 0xe601c88cc8733 0x1b1c67643af899a 0x139615788a88983 0x156c31286651649)) (q (w 0x26ac50487ad11a6 0x1dd40e7835b0fe6 0x14ee33685b50c92 0x19bc14285710ab5) (w 0x21944c183b50c56 0x11543f3875d0c92 0x211441682ab1c26 0x262c2da87e50f9e)))) (q (q (q (w 0x38ba2d3c7df0f56 0x100a307c8d318d2 0x2c944694403949a 0x149c3d1460f8c1e) (w 0x1dbc5d7823f07ce 0x1cbc3988d79099a 0x1f4c0fd81f50eba 0x188c5908e130ada)) (q (w 0xaac2a88ad30cd6 0x6ac5cc835b069a 0x26c2293c5b509d2 0x149c33586231642) (w 0x237c307840315a6 0x100e5c788d51192 0x149e3978767182d 0x30a44228e13050a))) (q (q (w 0x1d7439287cf1af2 0xd6c20187f90fea 0x23540d58b99069a 0xaac5c785b51192) (w 0xef41a685268807 0x136e0c784da8c4b 0x262c31dc8ef0a4d 0x15b2312c6250eaa)) (q (w 0x1da233bc5dd03ea 0x15ba3b4c1270196 0x1ac110881315da 0x1cac074876900c2) (w 0xef41dd834d047e 0x26143e9875d0e02 0x232446a86250c16 0xaac5c785b50c92))))) (q (q (q (q (w 0x1544466865d0cee 0x34a45db42218c1e 0x8840e7835b0ab6 0x100c467832909b6) (w 0xaac489830711be 0x19242da860f0aa2 0x92439b4221971e 0x77403c821908ae)) (q (w 0x2df42248657043e 0x2354336853b17c6 0x16d432485fd1192 0xaac5c7860f0ad2) (w 0xf4c35f8a5a8493 0x1ac427584f1119a 0x88446788330652 0x235412488df0806))) (q (q (w 0xaac48983071192 0x19242da860f0aa2 0x177431d4221971e 0x337c4228e13039e) (w 0x28443d5898b0f92 0xaac2da86490f6a 0x874110832c8653 0x154415589130652)) (q (w 0x2e3c30786490b6a 0xebc467422191aa 0x237c11086c5075f 0x244c46a83290492) (w 0x16d430785510556 0x2eba110cb8f0c92 0x11da194c5b509d2 0x1da4335806b101a)))) (q (q (q (w 0xdf411f86b501d2 0x233c36284db0776 0x1cc439587790652 0xc1c46488d50e5e) (w 0x16d430785511226 0x2b8441988df0c92 0xa32074c2ab171e 0x1f44098061031e)) (q (w 0x98c1528a27176e 0x3a412a81cf06b6 0x1fd4422846d11de 0x1d7438087250f96) (w 0x1ebc2eb85db0bba 0x143c43a87b10f56 0x19242fe82211832 0x874196860f0b6a))) (q (q (w 0x163a074c2ab171e 0x13a42388b9906b6 0x19242da88ef0356 0xeec1be86b88443) (w 0x88446786c509b6 0x1d743e587f5108a 0x1eac3d785d711be 0x306428788750f62)) (q (w 0x235415580e907a2 0x2e3c2da86491192 0x3a610e83310c1e 0x192443a81ff0491) (w 0xaac3078b8f0b6a 0xd6c29388448443 0x1f942d387cf069a 0x16d43288dc5057a)))))))) (q (q (q (q (q (q (q (w 0x312c46d42498bba 0x3a446488d50492 0x183c2a882ab1226 0x88446f86490b6a) (w 0x3a46254249971e 0x3712074c22111be 0x282407488db0ca2 0x183c1248e130f9a)) (q (w 0x23441d782ab171e 0x662074c9070b22 0x22aa110c34d059a 0x37ea074c0e90b3a) (w 0x6c458f4249856e 0xa8c64f87ee84c7 0x1cea152c64906b6 0x6cc05a4329810a))) (q (q (w 0x236c2678038875f 0x31b4184403981d2 0x1d3c1c481f9181a 0x108417840e98fce) (w 0x100e14d8b7085e3 0x10a44cb442195c2 0x136e22b856a8853 0x30ba274c4331525)) (q (w 0x56c658450f81b6 0x149e04b81af0316 0x55229dc5ed0f01 0x6643a389f50242) (w 0xb1c32a83891a82 0xcfc12945a786b2 0x26404b8a1f1546 0xcfe0438085111a)))) (q (q (q (w 0x176e08481030f21 0xcfc0c545ed9246 0x24ca0c5c15b035e 0x61c2f684cd18fe) (w 0xe8419d83ab012e 0x22340ad818b1ab6 0x56e0408085035e 0x17c054c0a908d5)) (q (w 0x6341fc8291052e 0x1e4409c8109002a 0x2040d78abf02d2 0x62e043809702b6) (w 0x62c0ae85db030d 0x57604b8081035e 0x14340c5c4cd1265 0x11fc25480b48677))) (q (q (w 0x1e4400a804d0316 0x6bc04b833b157e 0x4e4043808102b6 0x14602880a88317) (w 0x14402f84610169 0x63414882970516 0x1e4409c80150316 0x6bc19d8abf02d2)) (q (w 0x25c0ad8081010e 0x2b32028c15d1246 0x4fc61f40a98a0a 0x4dc0c384cd1246) (w 0x4dc0b4850d1266 0x214446805104a6 0x2a450f80990102 0x14604381af02b6))))) (q (q (q (q (w 0x248c2668c7b1265 0x55c0d781870212 0x14406c87910122 0x44452b40518102) (w 0x2c5457541118e86 0x4fe0e08038826f 0x13ea0abc2cf084d 0x269a0adc0df01b2)) (q (w 0x7e43a4415d81be 0xb1c24b8c648317 0x6560ca81268383 0x62a145c44b0fad) (w 0x27920c5c2c70cbe 0x12d209ec67f027a 0x6fe2738689037e 0x3372148c50913b9))) (q (q (w 0x3474678429780ee 0x2c0c63c8bd709f6 0xb2c65142cf8936 0x174027840c8677) (w 0xcfe3f0846880bb 0x24921d5c3eb08d5 0x265a1fcc6530ca2 0x109e0828b0310fa)) (q (w 0x126c5eb8a8919d9 0x97612e82e28897 0x12bc53c848f0799 0x11a6267892488c3) (w 0x248a254c4cf1241 0x181c1de45db899e 0x10fe365843e8bdb 0x2a043aa862f1a15)))) (q (q (q (w 0x192c1558bb70c0f 0x18963178aba8c1f 0x183231dc00b127d 0x32c0df460d8cda) (w 0x74c3d58b9d1602 0x33c461d80f8837f 0x1cee244854e8d13 0xcb23a4c5130d41)) (q (w 0x1894173476985ba 0x1e06673883e8c4b 0x19f60e989f50cf9 0x1e8e33e84e70f3d) (w 0x24aa3e3c3a5164d 0x103c01c47c9899a 0xd241c189c2881f 0x262c55447cd8592))) (q (q (w 0x1f862da86490f56 0x24ca409c14902c9 0x34c6df482d99ce 0x1404007483386ae) (w 0xd64602487f8a22 0x22360cb8ce29107 0x384a452c36702d9 0x36c18148ab8556)) (q (w 0x262c54e48b185ae 0x23262da86490f56 0x882466c35902a9 0x37c07c422186fe) (w 0x66207cc9c71baa 0x55c18448cf870e 0x234618380c7061a 0x1f82469c49d11c5)))))) (q (q (q (q (q (w 0x262c2da84a10aae 0x192452e8aba8aaf 0x236e35e85d291ab 0x182c2ad84710ae1) (w 0x2e4448f861d0c56 0x1eac3e78bad13a2 0x16942f085df133a 0x1abc3a987550eb2)) (q (w 0xaac18380c70776 0x20ea238c3890cb6 0x3dc27645718a32 0x2376570880889db) (w 0x120c23c8bc31c0d 0x1f263e4893a8907 0x230a46fc00f1ad9 0x234c00a48e39a06))) (q (q (w 0x241e1558ae091ff 0x9d45af490d8eba 0x38c2478ba084eb 0xd7441d491997ba) (w 0x25404e81b692cb 0x23204ec54d08d6 0x9a605a80af04d2 0x14041dfc015077d)) (q (w 0xefa4c2c5111b2e 0x6d439d43bf8032 0x1e6633987988e77 0x174a4d3c01511bd) (w 0xefa4e8c6cb110a 0x2b3a4eec5030a2a 0x23524decd33137a 0x1cfc3a187af0ff2)))) (q (q (q (w 0xb961ac864b05ca 0x192c346873d02a9 0x10945df89848e7b 0xcac01c48d58d8a) (w 0x283e4cf8bf88657 0x1814305842f0b1d 0x33445ec89ec943b 0x36d470449ed8a16)) (q (w 0x19b45404a1f8712 0x1dbc12b8078944b 0x13744c68cdf0c0a 0x2cbc4ce87ad0f9e) (w 0x26b43f687f30fea 0x7fc2a88657185a 0x26b633685b50bb2 0x30ea513c55118c5))) (q (q (w 0x28044c64a4d8a1a 0x91a500c38f1752 0x16ec5d14a5b8712 0x29de0d08d0694bb) (w 0x2a4e163838914f5 0x306254cc3e51b61 0x75c5894a9b87a2 0x2e0a54ec2a70b72)) (q (w 0x10963628425177e 0x33c2551c1b51811 0x2f42574aa98a32 0x2dc205ec67b0a06) (w 0x106c10242498492 0x19ee2c282f0840b 0xe255dc5030409 0x18e42584abf972a))))) (q (q (q (q (w 0x2b3608184ca9597 0x1e32567c8d3174d 0x126c6938c03112a 0x2bb626888b4912b) (w 0x2254256804d17ed 0x2f5c65c8cc507aa 0xf9a44acaff0936 0x164445b4b01889e)) (q (w 0x2c2626788b29607 0x238c6028c531165 0x296c01c8cc901c2 0x65c32d868501de) (w 0x2c566b38038961f 0xe1c45f85b5153d 0x165c324819701de 0x161445c865f116e))) (q (q (w 0xcb407088e31062 0x1a1418388c51896 0x3322196c591161e 0x22cc01c849b189a) (w 0x230432a84cf048e 0xe1c0778197065a 0x22546b08038848f 0x35543aa89f502aa)) (q (w 0xe2196c0cb10e2 0x238c1ac8a9f81c2 0xcb45f74b0f8d0a 0x91e5878247116a) (w 0xcb643e8d231971 0x1b442ec85851171 0xe258fc8c5117e 0x192c37243398672)))) (q (q (q (w 0x1fc00e83ca8dcb 0xcdc150872f0de2 0x1d540f581c3077a 0x1b9c51181510dca) (w 0x145c56188871062 0x192c1ea8ccf09ce 0x32c21588711176 0x6ac24d8d27161e)) (q (w 0xe407183ca80ff 0x22fc24d8d2700fe 0x2fbc46188710b2e 0x14a4640875280ff) (w 0xe219bcba9071e 0x42c66488ad14b6 0x39c19b88530212 0x161445c865715aa))) (q (q (w 0x1c1a084cb0f0356 0x1b94514837d0f6a 0x20c432f82c70332 0xf7c06f88ad0072) (w 0x39c08584e71992 0x1ecc6298c510796 0x161445c887115aa 0xcde58781ab0196)) (q (w 0xa9c1c5817516e5 0x7ac61183bd02a2 0x1d543d086e7117e 0x13543728ac30b2e) (w 0x3394418851d09ce 0x33243c6803901be 0x22ec45780bb021a 0x126c0d580cb0a72))))))) (q (q (q (q (q (q (w 0x214c12388ad161e 0x1fc08488c5066e 0x1fc24d832d1186 0x5d655880388213) (w 0x1e32084c10917dd 0xfcc33f887d0186 0xf6444a85531972 0x161424d8d4517ae)) (q (w 0x1fe0848adf00fe 0x26b4061c597117d 0x23146a288b70c92 0x12dc4f584e700fe) (w 0x161445c88c31176 0xb5c01c407f8212 0x2e842b28cbc8213 0x12bc31f84b51232))) (q (q (w 0xa9c47786f485af 0x1ebc1de83850fea 0x155c60c87550f6a 0xe2196c6490b6a) (w 0x38445243379556 0x69c3178a7a81c3 0xf2e32583570f26 0x7da215c5971181)) (q (w 0x34c6f444d5874e 0x2fc4f745658342 0xdb61b68038817f 0xe20f2c1e50071) (w 0xbf401c41df83be 0xc06180803885fb 0xe2383c97b0071 0xbfc01c478d92fa)))) (q (q (q (w 0xc9e193803885ff 0xe2181c3030071 0x268c01c4305860a 0x22964bf80388f43) (w 0xe2072c2dd01c9 0x35c01c40dd81ba 0x36e06d803881af 0xe217bc2f70071)) (q (w 0xbe401c40e381c6 0x7860f0803885f3 0xe2192c3250071 0xb5401c42d385a6) (w 0x79e0f3803885ab 0xcc20f4c1e90071 0xb740f7433185ba 0xdde16e837683df))) (q (q (w 0xe217dc2fb0071 0xdbc01c437186e2 0x25ee4dd803886df 0xe24beca970071) (w 0x184401c497f955e 0x268e53680388c23 0xe21b3c3670071 0x2ca401c49ad94be)) (q (w 0x27be55680389377 0xe21b4c3690071 0x2d0401c4a299672 0x297e5ab803894b7) (w 0xe2536cb430071 0x2f4c01c4a7b9676 0x2aae5de8038952f 0xe2556cbdb0071))))) (q (q (q (q (w 0x26a401c4aaf9802 0x2ac65b180389353 0xe2590cca90071 0x2e6c01c4115822a) (w 0x2c965fe80389647 0xe258ecb1d0071 0x326401c46e38dc6 0x2ca65f48038964f)) (q (w 0xe2518ca310071 0x228c01c4a6194c2 0x293e52780389147 0xe2574cae90071) (w 0xd1401c4b2d9882 0x2b5e56b8038868b 0xe24f3c9e70071 0x173401c47098e12))) (q (q (w 0xeb61d680388b9b 0xb82222c4450071 0x2f1c01c42e185ba 0xdd616e83749673) (w 0xe211ac2350071 0xb7428d420d841a 0xf761ee80388a37 0xe258bcb170071)) (q (w 0x35c401c42c38586 0x8c611880389677 0xe23dfc7bf0071 0xb746574b419c7a) (w 0x2d5e5cf80389687 0xe253cca790071 0x137c01c4b5f997a 0x278e4f1803889bf)))) (q (q (q (w 0xe25b1cb6f0071 0x173c01c4ae595ca 0x113616e844c8b9f 0xe244ec89d0071) (w 0xb741894af395e6 0xc4e55a803885bb 0xe255acc1d0071 0x323401c42298452)) (q (w 0x2dce5d0803896df 0xe2458c8b10071 0x143c01c4b7d97ba 0x118623080388a1f) (w 0xe248cc9190071 0xb5c01c4b8f97a2 0xe6070803885af 0x1f3c3ee899d049d))) (q (q (w 0x73417140e18fca 0x41c08087c4839b 0x141428b83be849f 0x27564ea871a9723) (w 0x276a06ac0d51b95 0x1c4a0fec1fd0542 0x181410c833317fe 0x1f7c4c5833f0f1e)) (q (w 0x32844d987e50f9e 0x199421187dd133a 0x86633686430c9e 0x3742199c6471c2d) (w 0x1a0a211c015001e 0xc544d2471386ba 0x2a2d5c5ab10f2 0x1b04113478f97ce)))))) (q (q (q (w 0x245a113c78f12e2 0x23ca3c7c071150a 0x6dc3a882bf03f2 0x25ac41282ad031e) (w 0xdf420680610f1e 0x153435986b708ca 0x35942418639077e 0x355c286803b0036)) (q (w 0x1654460857b12ae 0xa442c883d71a12 0x1843d38824857f 0x8bc41081e707ba) (w 0x159c38f81cb0f16 0x2edc2d987550eae 0x1ac41ae81a10556 0x165446082bf0a86))) (w 0x18f4241896b1092 0x35942c884e70a1a 0xec1eb8d571a12 0x79e14882270036))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,6247244631740855176926266120110086),(3,1769950938648330244),(5,138555177050236),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,1966243),(15,9224385467181551575197),(19,886396201694690895436865437737),(21,9408965508352879984802),(26,108313439338637),(27,17047003262),(28,66497340275413366634283060),(29,15369773275),(32,10847144912193109417993),(35,13208400238163494363143),(40,8412431456273702166628),(46,114362363994247),(60,1819524075560099884),(63,9298280527665604337704),(68,68009641239055924328562821),(78,633897239502353466888780218503),(79,7637807826662960914582),(80,131402243891334),(81,262474118076930293647676858374),(84,8080520668986331078804),(92,15237582624166085443646),(94,9335038905077504163974),(95,14429626515),(97,136900472864808),(99,1491011),(100,7932901679850289528979),(102,1823994134915096582),(106,11363716796102272688133),(107,86321663205428),(109,10000425012),(110,86321663090740),(112,113945944534690003400908848),(113,10000310324),(114,702643465285042229),(116,13909813375322787602473),(118,1751958533391613983),(121,421967749342159459622661963987299036446724),(124,1139528913761910897),(125,14130777965446639697951),(126,2292174746032384111996975356108806),(132,12013690932),(136,1072091741612741830889848610857),(137,117659959279767),(138,1121500773101920308),(143,631421964071209484638166966429),(148,2531776928501144835574735164617568164882401827071249661956),(152,572025878662783007),(155,945894393560890520941642891334),(158,631415919036265032420110344324),(159,9408969982263881269300),(160,6936696433976968110220),(161,115466288296764196480933943),(164,995397782834733202),(170,11363757332347545362452),(171,262463237633895815541051154436),(172,4686035992507154948113),(173,131951932645510),(174,14094147717),(177,66800826099900788803485832),(183,64986515087325502857519249),(186,1121500773102043188),(187,1567320846489067548),(193,1153045213624918161),(197,3800484172986658922518),(202,10330316304961767612424),(204,35665599345142918205931542),(206,38387564200851427920691238),(210,1441185968370720785),(214,1441205211099373585),(220,138554573168781),(221,1148550411231920335),(222,8301958157414907936913),(223,126035128867287808038314025),(224,3800484176835083935785),(225,175929444237329),(227,10939768893),(228,572025877991653407),(230,11363464594522804396052),(237,262460819671553603842240454660),(238,7727890247903576009709022910128169),(239,95119098552372),(240,92919806599220),(241,37783396506511531286192157),(242,95118829854772),(243,9408920467411622330488),(244,125905155432500),(245,1441220606745362485),(246,1026915284316102788),(247,1026913085091250229),(251,140754602909886),(254,38387564200826136200339488),(255,13245334270803194994789),(256,10846928735012546469894),(257,125908846616709),(258,9445872508401713119451),(262,1040435979809529908),(267,51177428023221085351094015532831129604),(268,314474553374970580062079631426),(269,1035923583082487942),(271,314474553264290111771061764137),(272,4612217475622701891606),(275,9408920465207431495800),(276,828762947891413044),(277,1333122117302255623),(280,140754199961652),(281,311994441502579288907440308268),(282,846774597823135796),(283,7674678793513708167310),(284,1148557008704381135),(286,122113314269304002955354144),(287,311992928758686608703401328670),(289,140204712927451),(291,6198777113834055598111),(292,596749969941091719748711989381),(293,138551150108828),(294,886430054901723557306445971559),(295,7896030709700805820502),(296,38388006967746290587762729),(297,102266259734690),(302,11363685274753373151252),(303,13577312605485356417069),(304,1207024624592855044),(305,9445746390018416697501),(306,105015844151461),(307,105016045478050),(308,515044717463179285298995593348),(309,36574359997387875794845704),(313,131957302001805),(314,42540468463930763659138940253397835916),(319,13208400238163494690863),(323,210560637960224),(325,4686035998005518434333),(326,594274089346039146732810502280),(328,15101173908),(331,7231862353554629075077),(332,38387564200851425773150249),(335,38387453479833145385943057),(338,4612235513110284541984),(348,13208422764408774385702),(350,4464643549974282149956),(352,131953274978448),(353,77078356174431381487894580),(359,8855405538164402790512),(360,14646976032994075500562),(361,12282388532),(362,12550823988),(363,990893084366766132),(364,100615985537171),(365,8301967182756440096913),(366,85771907293237),(368,139103723774005),(369,1387141674136010772),(370,4612172462716038299684),(373,309519165776233357734404456468),(374,1724940787072729168),(375,1288081174165708814),(376,1153061708447400155),(377,9371914350785645805694),(378,11806479219254102499369),(379,103916265185332),(380,101715899752500),(381,103914923008052),(382,846777896962129972),(383,846777896961998900),(384,828760198978109492),(385,846774597487591476),(386,846777896022474804),(388,1396149973036613654),(389,1000371008844342418965220769836),(392,100066162040855),(393,1031425481684066356),(398,1769950940997263366),(402,101717107875892),(403,136901614297140),(404,72845455256526777952116878),(405,136901614182452),(406,110758167367825939166366200138160564118992754280202272),(408,136351858360373),(409,4686017959416343814173),(410,11437512783995016241174),(411,1121499673590276148),(412,30575854538430549914612132019163594804),(413,1032478869355459468289835966483),(414,4665444488107986224187216522969223),(415,38388007003783337568206908),(416,981889732597473426),(417,544968543952085012),(418,77075441242078467832651828),(425,14020088509750529450013),(431,419247152002633912475140212972383449022470),(434,14020088508101261893661),(435,851275997957562420),(436,1139514621251829812),(437,9335178530957926088861),(438,103915459944500),(439,139100905906228),(440,139100905775156),(442,860291444220592181),(443,138551149953077),(444,113945612394206486153519136),(445,76169300279688057769386131),(450,108210667303197872906166304),(456,15100780677),(457,38387896273771049448300582),(458,93696437024583479422476329),(460,4612140932570307436576),(461,1139547059999326328),(464,1148522919883980959),(468,77078356066364783519350943),(469,1071974922774503566),(470,1139511871331786804),(471,68009751991578509574258824),(472,51177853966212741009640274432440303622),(476,1148554809277931677),(479,131956026753228),(481,262474421489161483201370275844),(482,824256599484973119),(483,1657386792661942313),(484,887298196832829572),(485,4612122901679660310548),(486,950348591616016516),(487,1080987620258488526),(489,178125984538628),(493,125909182554260),(499,1468220762757849094),(500,3763487110841554223108),(508,126458199482487),(509,9408879933364500881543),(510,1035945575865442438),(513,7674566190327676313649),(515,487303957775049238012145820516508590522412),(519,1026874047126208553),(522,15053020595190753755202),(524,923326993851793540),(526,3456759802610970293228846919682433648594952196),(527,932334193106534532),(528,792344495188874540259801538589),(529,981897982155931678),(530,9408960997605420302376),(531,968386082352939155),(532,981902930092851399),(533,132502426419240),(534,7563885733583007129735),(541,17181712589),(543,139104932864219),(545,1153060608935690388),(546,9408979020803848200244),(547,4685981958111477760031),(548,38388006967746293205024816),(549,1153054010859249827),(550,4787215711312213236697871265628213),(553,1657386791655301168),(556,60819442221795472521890746632105213990),(560,8117310575441093902388),(561,1153061706366836926),(564,126458199482470),(568,314470925859569906832485195808),(574,8892402623948269338766),(576,72845418376549429549342860),(577,8302016733900568805522),(578,963856087936049173),(579,9445818456958303469725),(583,14765301893),(586,36876517584271886373928979),(587,93997782959210404992401449),(588,13245334269153927553118),(592,15385147566807593812028),(594,1017935026518900883),(596,123159664599136),(607,38387564200851427450871861),(608,140203907621084),(618,1153061707037728927),(621,108203214782563297027416143),(622,886463599936557923091402637390),(623,13154541620),(624,14698111124),(626,1441220607818833937),(628,14020088513050675093573),(630,117658347823127),(634,262472305979671133941301526556),(635,1876131),(636,307041169708493860410606764060),(637,131951194325124),(639,224305472905220),(643,1139531116677685405),(647,1134989028707237940),(653,77380587539285588571701301),(657,126458602905702),(659,596749970088787277775604261009),(667,13245334266954702577686),(669,9408924972110761615519),(670,106389051208812818512216095),(677,9445746396615620690065),(681,15436906723),(682,139654150996065),(683,15385251158945677746236),(684,287234733911821991750637264932),(688,1139547610292166844),(689,208915598762037),(690,1441321209106374685),(696,1139532216121606172),(697,1135039063399170237),(699,1396180759362314271),(700,92368641335345),(702,1715933584461996064),(703,572023680914554911),(705,62870046294216368882516103),(707,38388006967745190941876272),(709,14093426709),(711,279808000370424893023302664236),(720,4464643554372999430161),(723,4686036011199792324630),(725,631425893449107672498221555895),(726,5172583969358076896419974768468118),(727,440756830163169145189180882972),(728,1153045214430224529),(737,307042075775538654741461844009),(738,37480722248663321169739820),(739,139104395993293),(742,77380661434350469731573812),(743,8449626711987856973876),(744,1135039063399366860),(745,1153061709319733410),(746,15503941847),(749,125358687854692),(755,2576175541247722080362709192785980),(756,13503584177088541343790),(757,8080529676185585819798),(758,34156213174242234534854688),(760,62870636662084321626095751),(763,1040455772629491847),(765,1080995317645164718),(768,262460819745340580137078677510),(771,6510963002844841086945077695348756),(774,572025879400980511),(775,309519165960516147037681745940),(776,6789226065278165745716),(777,14093884489945752133694),(778,292187098531873319065309487142),(779,37783101291044110716018729),(783,169330361147421),(786,940927521757207830731604533268),(787,1720444882952806462),(793,1148557009912430812),(794,32039854985043497856811012),(795,77078282306397989200248994),(797,138555176222816),(827,108203214796074095909134377),(829,1153061709051461851),(830,15385575404921151725609),(833,37783101313557161385992224),(835,13134644798061365723197),(836,120956816244849),(840,1711436585126035516),(841,140202430685341),(842,1396180759362289695),(845,1062975421309026341),(846,1153060607593316540),(853,9445746396065931976861),(854,1720444884026638398),(855,4685968442362444513312),(856,4612194984565083021341),(863,13208377720165559361615),(868,8412679160296561352741),(874,76473708756679523212951740),(875,1751958533056086060),(876,1787965337157812228),(877,453138648998012049449500778646),(878,1823994134176776196),(879,3318039),(880,1842008532686258180),(881,84672462872628),(882,15385147558008749203476),(883,3514653),(884,1445717610041311280),(885,140204713033953),(886,3252489),(888,3318029),(889,3481873),(890,262470492037476332793191841836),(893,3449113),(894,1265537886321950728),(895,3514649),(896,3547417),(897,1008926177124515936),(898,3318043),(899,828757449729155124),(900,139100570230836),(901,3547421),(902,3383583),(903,3514655),(904,3547423),(905,37783101313557160110850077),(906,68009641311112967805321352),(908,3252519),(911,3449129),(912,572025880273510450),(913,33854018585804027250196524),(914,3547433),(915,1769972931565568044),(916,14352044320389790793794),(917,1783483730447679532),(918,14499618272979467206722),(919,1819512527466643500),(920,1842030525603495980),(921,12876304794493026664514),(923,14942340130748496445506),(925,9445746396615486447761),(926,37783433354932895636430868),(929,3547445),(930,35667481097686021503836201),(932,9445872506202488275101),(935,3547447),(936,2287612460464636952584),(942,3547457),(943,3219805),(945,391846156621488159),(946,3252549),(947,3318085),(948,101717040758837),(950,3252551),(951,3318087),(952,2576128491667288936085707345477676),(953,126035018231867610875183154),(954,14020088513050675388461),(955,14610298737421724516418),(956,3318097),(957,3318105),(958,3318109),(960,68914527665196939723743260),(961,9408979020254294057170),(962,2810177),(963,3514711),(964,1616862088905768998),(965,15385147558008749203492),(966,855785096552300596),(967,74961075553434672305348728),(968,1026900988382969956),(969,4612235521360111583261),(970,307041169708493862060008423452),(971,1134987379439861884),(972,21103989431939094691250178431488901150),(974,1143994578694602878),(975,126035128835757662777286697),(976,56825417196149820548546612),(977,15385147562956551528489),(978,3514721),(980,628943061603883831368224251945),(981,3416421),(982,3449189),(983,3481957),(985,14765711522),(987,3449191),(988,3481959),(991,1121528813467394100),(993,9408924968811890974865),(994,963850593599782998),(995,9408879910273146044591),(996,131956429471856),(998,4685927890723740713001),(999,3481969),(1000,819735405523927094),(1002,37783101291044111051563044),(1003,1387177408263913501),(1004,1008886589873487968),(1005,20771337599841348607198328976205774877),(1008,15385147569556372815908),(1009,139103322128532),(1012,657604719426961424),(1013,38388006967746293204910118),(1015,14020088513050675290157),(1016,38388006967746293205008422),(1021,18135842865286575351300104),(1022,34155880916661281571020838),(1030,4612235513113841639501),(1031,572017632325533727),(1033,4482878044082744748514611005898892),(1034,1711436585126035509),(1035,31133566403653505653219348),(1040,1333127614860394513),(1046,68917036422390967108542505),(1049,508962286787174429),(1051,7748506937589557275769059312255070),(1052,4464643519734020833309),(1058,1657386792527724585),(1063,4686017994052839145503),(1066,1148557009375428770),(1068,125909182161044),(1069,711649014467035166),(1074,14020088509751603200059),(1079,13208400242012120834086),(1081,4464634516383526543389),(1082,314471832996706020120186093616),(1083,4686017994052033839135),(1085,38387564200851427920756767),(1086,14698602646),(1087,1013431426018943109),(1088,4464643554369442545696),(1089,572025877991694367),(1091,4612208498112744235040),(1093,139652339056761),(1094,38387674840760930791579668),(1095,1116968032187777040),(1096,4685968438513214160927),(1097,9150242661430939549736),(1098,118210788917288),(1099,7181353014),(1100,11363649242107258052628),(1101,911231467998003576728762228781),(1102,9335083923479846879284),(1103,13134545706772720951337),(1105,140754468184116),(1106,6936804526965497307188),(1107,1153060606586691772),(1108,1441220603456757777),(1109,13577366650333441073193),(1112,103365100068916),(1118,1013430876330262673),(1123,140204713058511),(1124,15385147569556373078084),(1125,15385039458423552778281),(1126,1387177408398270484),(1127,35665525535645875243835414),(1128,6287839163020111044943508718927876),(1129,14698127508),(1130,9408961005855582716061),(1131,1387164214124453908),(1132,51344007512732112081928407584877281324),(1133,1148557009912299682),(1134,11806618847889209032720),(1135,8043730788922128744582),(1136,140204713124024),(1137,1134999475543580712),(1143,1711436585663037499),(1149,1139534411655708806),(1151,927853683961659527),(1153,1720444882952634419),(1154,139103322128580),(1155,1441220607818932253),(1156,140204713017569),(1157,262474118076966323544475885574),(1158,1950127365711798301),(1159,1117012568181407864),(1161,35062833720461608985370629),(1163,1116972980930379896),(1164,120958628175924),(1165,123709018079389),(1167,279807395833728110513388732462),(1172,6247616059698610531864942471454761),(1180,968362990125498500),(1187,1387137825308483604),(1193,314471832295522556093642571796),(1199,1720444884563640379),(1201,14093884491595489198127),(1202,963856090553565245),(1203,572025880273731646),(1204,1040432129908023431),(1211,1441184869798633501),(1212,76473782579684608089497653),(1213,9408979012007419551796),(1214,846777897297674292),(1215,1121499673590530100),(1216,1783483730783207455),(1217,14020088513050473963580),(1218,1080987620459790493),(1219,3383639),(1220,3383607),(1221,3416445),(1222,14093884498193834369086),(1223,140754603065555),(1224,544759509646406076895413289100),(1225,1860056471401062422),(1226,16846127252),(1227,981902929958592674),(1228,11437512784544503603222),(1229,1153061709319733421),(1230,3383679),(1231,3137917),(1232,38388006981251043833643039),(1233,9334881264244320411700),(1234,14430101654),(1235,981900731069595794),(1236,14093951028),(1237,38388006967746293205008432),(1238,1121496923536261172),(1239,1387177408264028189),(1240,13208400242012121243718),(1241,572025880273862718),(1242,3121473),(1243,140203705983135),(1244,1148557009912299708),(1245,846777894210412596),(1246,314467297384812425589882609684),(1247,9445881521099398504638),(1248,9408668240540568117398),(1249,30527664611779644701933609),(1250,18740564052032768300023828),(1251,139102650605716),(1252,139654150996088),(1253,14765711565),(1254,1153061709319864508),(1255,14429708423),(1256,77078356174453923959717974),(1257,121509860581509),(1258,735367516901874501899172282409),(1259,101167352012950),(1260,2629943),(1262,139104328851662),(1263,4612172457767900258321),(1264,1153054010859290784),(1265,103366442246196),(1266,968383332164452484),(1267,631407152995700067127346233396),(1268,11437512783995016241190),(1269,14765711508),(1270,9445872513900076605650),(1271,828760199582089268),(1272,139654620700759),(1273,139102315061396),(1274,3416373),(1275,126034243279434541378641926),(1276,118211594150023),(1277,13758603411),(1278,136354877857879),(1279,1148522920622260386),(1280,4686036006804967096351),(1281,4686035992507624718367),(1282,34155880916661280966967316),(1283,4685896366076239069216),(1284,3449209),(1285,4464643554369576861728),(1286,1035923583082487951),(1287,14130777986341253455932),(1288,3383655),(1289,1261090910939283464),(1290,1144014372185038888),(1291,950360688727212182),(1292,1010270297401675909507230244912),(1293,140204712927420),(1294,61146779985817524549330004855967055916),(1295,38387564200847579160174645),(1296,38388006967746290587664416),(1297,703187724824897537175839735820),(1298,4686036004052832485408),(1299,37783101291044113199169589),(1300,9371774752391269875764),(1301,13134969053386245947428),(1302,11400650854583918886972),(1303,309521886338902304169849552916),(1304,9445872508950931677236),(1305,55314702657001202174312593),(1306,13758603412),(1307,1441221703438303264),(1308,178125984538633),(1309,279807698323486957053413761044),(1310,38388006981251042155921440),(1311,2531625),(1312,828762940978290711),(1313,10846928735012546469897),(1314,9408663734191356371094),(1315,1148557008301211805),(1316,1896106156053831718),(1317,1441214007326769193),(1318,15100780691),(1319,896305396288897076),(1320,38388006873147058443042848),(1321,15385147574505182036028),(1322,10367601624420723245078),(1323,11363716799950899028004),(1324,15385147574505182167100),(1325,633902378470018916152197267508),(1326,172884213875453066930966378404622432133164),(1327,77075810226505035684167732),(1328,8117513257766230212660),(1329,11437512784544503603238),(1330,1396185707164639270),(1331,104465954168995),(1332,309519165997544756919495245870),(1333,10920927384338698674214),(1334,828762948495392820),(1335,38388007003783337568206940),(1336,626461136084909589234153734276),(1337,8855464076159572877366),(1338,8855400994427634491478),(1339,10470162465),(1340,14765154356),(1341,8449437545956878884916),(1342,1148555905367113890),(1343,37783433390988081404280864),(1344,4612235516959112167456),(1345,89469366052500624518725640),(1346,114362498031749),(1347,1139548160517578940),(1348,123709890871459),(1349,9445872508401713160340),(1350,1148554806526181472),(1351,136353804632183),(1352,1396172513025081391),(1353,38387674687635794681921556),(1354,175933739221024),(1355,139102315061300),(1356,172882219891467661308025218158220500336679),(1357,13134969053386715750501),(1358,35063018228437495063158829),(1359,10537312308),(1360,4686036006804967432262),(1361,9187564039927376355473),(1362,7932987261437885997188),(1363,10920981453922841731110),(1364,16979828869),(1365,968361341596360756),(1366,9408979024651467292724),(1367,9150431829659867054132),(1368,6789203555527171481652),(1369,1396185707164516383),(1370,76472859846120726573711412),(1371,3481897),(1372,77380661434355418943291554),(1373,1153060608935755995),(1374,1148555359906357407),(1375,846777896961876020),(1376,35061136435335603819905044),(1377,15790975927630359339028),(1378,137454121574547),(1379,16980336836),(1380,314470926191638325606050242591),(1381,16845930644),(1382,118210788843667),(1383,557136191579524261211475681320),(1384,1720444885033213983),(1385,14020088513050473963612),(1386,1761430),(1387,57732997090154069860974644),(1388,2287643989510319243286),(1389,86871887847452),(1390,287234733838021500808156463140),(1391,14430011540),(1392,175930249445405),(1393,4612231013362706186300),(1394,828762946817654836),(1395,631425893780577040491857911830),(1396,855784545856962612),(1397,14093884496544566927454),(1398,123156577591336),(1399,2150128559605231334346751075393563),(1400,38387564232372776082063408),(1401,1080950232232017972),(1402,139650795937950),(1403,117658348609669),(1404,1657386790648406055),(1405,3121509),(1406,13171538285660035973180),(1407,14698602694),(1408,1468287283748200454),(1409,136900472766504),(1410,124826276857168574034927678),(1411,950363987329343654),(1412,117659019452456),(1413,314470321470415540720478142508),(1414,292188005484523999757662027814),(1415,756686659403620392),(1416,14429528199),(1417,287236245327382478658266857508),(1418,123709487816756),(1419,77380587593326032367927348),(1420,1153060608667254845),(1421,572025880273715260),(1422,626468994951359375908891959348),(1423,77682855991268427694989352),(1424,81922609283100),(1425,4624934140076169104380334099824692),(1426,120960708747316),(1427,14429495348),(1428,1121496923536334900),(1429,5131994375935777747448446611333268),(1430,9408979013657022922804),(1431,13208400238163494838351),(1432,9150670494044522881063),(1433,8301827554674377605256),(1434,4464634543874539012166),(1435,10330604571072852557832),(1436,77380587498725151291490356),(1437,77380587633858429014261812),(1438,140752588513313),(1439,77380661123576807749419170),(1440,101166008926236),(1441,702644564997996597),(1442,314470925933343354736590716945),(1443,13208400242012121243686),(1444,484581366593517631974580296715522227421220),(1445,1720444884026613847),(1446,170982179258484),(1447,1720444884832075831),(1448,13577375657532561612848),(1449,111230584370027843975741488),(1450,131951059410985),(1451,1139542662422175796),(1452,66497856797758229383905413),(1453,1396163717401862163),(1454,14020097521899197399100),(1455,68915560921586090655121460),(1456,6494006103054195196039),(1457,1148554809278128180),(1458,8855464055267173736489),(1459,1135007172124975158),(1460,9445881516147703382178),(1461,1135033560404377661),(1462,1013429776952729733),(1463,1130504672546816052),(1464,7674638256168252850309),(1465,950360687451996212),(1466,14093884498192089202719),(1467,170427993604127),(1468,14093884496544566927422),(1469,1148557008301383839),(1470,120960373006388),(1471,31132127499066211769253910),(1472,2150190453584585897409895756611588),(1473,1013431426019033128),(1474,138553766912117),(1475,1819512527466668073),(1476,140752589152401),(1477,13135149197371475009572),(1478,945862058632498914051664822334),(1479,120960373202996),(1480,131956228079773),(1481,1441220602986995729),(1486,15385147566807594008612),(1490,140754603188414),(1492,175930383761439),(1493,9408965514403012599967),(1496,1139540462862303411),(1497,16846086294),(1498,1117016417478754424),(1499,1441214007192395808),(1500,202326246514736),(1501,1153045214430208145),(1503,140752589545632),(1504,7010605009111549714574),(1506,1396180759832092691),(1508,139103053660256),(1509,108203214751036998244818985),(1510,1441221703773904944),(1511,936862535100989575),(1514,1148538865957093530),(1515,14430126287),(1516,16980263117),(1519,14429905055),(1520,7261830582517509964676751480389638),(1521,13208440776058035019846),(1522,1139543211976663185),(1523,1139547611030364308),(1525,7637744768020833730696),(1526,210565000036383),(1527,117659019255848),(1528,11437512784544503578655),(1529,123709823770784),(1530,13134644792563942072388),(1532,14020097521898996146236),(1533,9150553443342144798840),(1535,14093884496544902029359),(1538,572025877991751711),(1539,7010591510957521100935),(1541,1400652473152299037),(1543,2029358041783033126934),(1544,35665525535645875176710166),(1545,1441214007326769199),(1546,107598678076771388835110957),(1548,13134604257418516668484),(1549,1441221708136013856),(1551,139104932864184),(1552,31132127499066211769253919),(1553,1441220604194979871),(1554,1819512527802261548),(1556,1333121018260430853),(1557,13208413752811003355174),(1558,14020097521898996146268),(1560,4686022494356817502246),(1561,14429634631),(1562,14093884494345342009403),(1563,9298167939327006572692),(1564,1139543212715417788),(1565,14765236371),(1566,15385147574504980783164),(1569,1148554809277931665),(1570,1607818055877165076),(1572,981902380337037398),(1573,140204444491960),(1574,14430126215),(1575,118211594346631),(1576,1761478),(1577,1761415),(1578,1400645875143065608),(1579,11474446838078146199614),(1580,13208364209366676987945),(1581,31133566412661804285370376),(1582,33249260523575288627798024),(1583,287233222680611878381157646344),(1584,11843381719552337100862),(1587,13208332683068297371689),(1588,1892567),(1589,139103322013844),(1591,981902930361286818),(1592,38388006981251042021662752),(1593,31131869213120133549252630),(1594,1441221707330674705),(1595,11437445230550092947487),(1597,15100780689),(1598,122408425186410819356295234),(1601,123709756670112),(1603,140204713124030),(1604,981897982155554918),(1605,123155772080161),(1610,14429905031),(1611,4259615217133407037068699517697311712884391967),(1614,108206793631065828917829670),(1616,14093884498194169970782),(1619,226503556464672),(1621,7933045796687095840900),(1622,31132127499066211769253896),(1625,136351858475049),(1626,15680304481935450497072),(1627,14093884491596093440062),(1631,140752589652175),(1632,52896666541324006669254792),(1633,6752265023136403062824),(1637,69520245219352135872135336),(1638,470472832268456841484048564264),(1640,15369732306),(1641,3800308532600855928854),(1642,1035925232349929606),(1645,6789226075724130082855),(1647,13134604257418516668452),(1650,14765670533),(1651,563012082606710825),(1652,1441182120549810207),(1653,1720444885033271351),(1654,140753663434972),(1655,1396180210076278806),(1656,14765236357),(1658,139104395993308),(1659,13208400238161145782319),(1661,123709823361169),(1662,123709823377553),(1666,1153061708514320574),(1668,15369650324),(1672,13134604254669603110948),(1675,1153045213557817489),(1677,1139548160517439645),(1679,2924853),(1680,1080994217999245484),(1681,118211594543254),(1686,118211392823431),(1687,11363716796102272589844),(1688,15101214925),(1689,1396185707164639263),(1691,131957436235919),(1692,139103322169540),(1693,175930383663135),(1694,968375087236694166),(1695,287236245327382477558554165316),(1696,1396185707164639254),(1697,1143976435209003075),(1698,15369691284),(1699,16980304077),(1700,1153060607593439420),(1701,175926021685277),(1702,13134644792563807584292),(1703,175930249560093),(1704,123708816752797),(1705,8302025717457034215440),(1706,175925887426591),(1707,15369732244),(1708,15369732311),(1709,860288145685758111),(1710,277330607474187983474303238160),(1714,15369142419),(1716,1761487),(1717,7261830582517509978187550362501126),(1719,981897982155915292),(1721,1842030525804879918),(1722,2150190453584401461496005454520324),(1723,8264965591174996852832),(1724,175928370511920),(1725,115457101795695841719599151),(1726,206716307161189),(1727,115464222261428491102158895),(1728,1657394489444892719),(1729,9150409306713055330424),(1730,55314223014629288371585052),(1732,9150598491985956544632),(1733,9150598490336890331256),(1734,3023169),(1735,14093884494345342009395),(1737,13208377720165357772847),(1738,172884213794315999365151217887529065201710),(1740,262463237855265752722788368388),(1741,1657386792527716400),(1742,631424986754742942281195839638),(1743,74959267587872811111186552),(1744,2576128481994812368921111155761158),(1745,60150848751903525773131908),(1748,8523220018653901873302),(1749,126456051982423),(1750,14093884491596093382687),(1753,139105067081924),(1756,15385120549605124513812),(1758,11363716799951167463444),(1760,9408924968811890991249),(1761,123709018071197),(1762,206716575621238),(1763,125732085710601214736392230),(1764,1130507972356915350),(1766,1000293939306801620494789812256),(1769,67128589940392044460472240269846380564),(1770,16979828883),(1772,14093884496544902553647),(1773,7637807818416556523665),(1776,1139548711078707320),(1779,9150292207624044707960),(1782,136354475212887),(1783,8523251546600273862791),(1784,139102919057565),(1785,136349911539740),(1786,125908712800453),(1787,547232369144430752099806093448),(1788,1008926177124458592),(1791,7637807818416556556433),(1793,1062975420302393508),(1794,14093884491596093415511),(1796,1396185709312139317),(1797,5192923322690090753300322530435092),(1798,77380107905922524834791536),(1800,1657386792662171693),(1804,10604380193),(1805,7342659925882862485639),(1806,14362632313),(1808,945894393560890519292375187494),(1809,2576175536713622981926657091674158),(1810,572010482547023901),(1811,37783470270965980770877486),(1812,1441220604396478512),(1813,963857191810539654),(1814,175925887311889),(1817,269902968640626434001976442908),(1820,172881887584468717800025651669693069017118),(1821,2150170653798176453410861072367660),(1823,118208439771199)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2737666 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x167c11b8b731351 0xcc0a983ed01a6 0x2bc134807d150a 0x8de5db88c080fb) (w 0x119c4ab8a9b0819 0x21244a5807d0b12 0x1f4272882480fb 0x1d7438587ad046e)) (q (w 0x2ed434887f90fe6 0x1924148854709ce 0xd744b5894b0b6a 0x139203ec8490342) (w 0xd742ab82bf8eaa 0x8da1eec8251092 0x155c1f6c7550b12 0x119e0d0835d1296))) (q (q (w 0x2ed4487849d095d 0xcb23d3c2910d67 0x1a3427884eb0c46 0x30643d787f50d22) (w 0x6841ae85b50c92 0x11944c784b0865b 0xf4425a840d0a86 0x255c3d3844f065a)) (q (w 0x24544b0807d08ce 0x21240f3894b12d6 0x155c3aa407d844e 0xf744a5807b046e) (w 0x21240d0835d1296 0x1f423c86b287bb 0x25ac0f3829107ba 0x1d540e1407d844e)))) (q (q (q (w 0x143467d88250aae 0x17cc589895687bb 0x8d42cf44678bae 0x119c23580550aea) (w 0x5418183ef0396 0x234c31f863d0906 0xd6453c84af0d12 0x209415783dd068e)) (q (w 0x6c03e850d19f6 0x252c2da86490522 0x1f6113896b03ce 0x8d634082d50c81) (w 0x27404a85f90679 0x8d40a286e309f6 0xf6425383ff0812 0x153465f850d036e))) (q (q (w 0x1c427d409d88f2 0x263c2328a85081a 0x27425884df028b 0x16140898769036e) (w 0x15346b486690b3a 0xefc65f850d08f2 0x27636282910cf6 0x204411ac5b50e25)) (q (w 0x15e44ef42d5903a 0x2d94656433d8b6a 0xb5419e88b71286 0x29cc358433d831e) (w 0xcf619e88ad07bb 0x20c442085791959 0xcf60c7833d106a 0x23c441182a918b9))))) (q (q (q (q (w 0xcf445f894912aa 0x11941be840d00c2 0x2b2c4c786b70bae 0x15342ce85850962) (w 0x32fc28684e708f2 0x1b14148867b077e 0xf940ea8128867b 0x316c62f84b90e36)) (q (w 0x19240fc806b045a 0x23c441180f70552 0x22fc4a4895512ba 0x2072094c0c71256) (w 0x1d645fa883f09ca 0x8b438e8ab70f56 0x8d442041d583f2 0xb5440442359286))) (q (q (w 0x7541ee883485ab 0x75611a8b5500d6 0x23242bc87551151 0xb540ea88b71062) (w 0x310c19e83d10252 0x16142a986a3013a 0x139c6b4844f0b3a 0x15340c78cbf0a1a)) (q (w 0x1b1433d83bf08f2 0x7bc13a409d8522 0x1ae41ec85f90116 0xb045d583a71596) (w 0x15342ce801b036e 0xefc65f850d08f2 0x1b1411882910cf6 0x22dc19688308117)))) (q (q (q (w 0x4a645d88af1172 0x7565db86e50ea9 0x1e040f7c36301a6 0x347c3eb41298252) (w 0x255442381d3113e 0xf4409488bf1292 0x127c0a2412989ce 0xddc04581290962)) (q (w 0x14340c7809d0462 0x113c23c8cbf0a9a 0x1b142ce867b077e 0x79c2e8807d0b0a) (w 0x22e11386850522 0x31ca04ec479079d 0x279c106412981e2 0x30402c84fa828b))) (q (q (w 0xc94574831b114a 0x16600d89e705a6 0x6a415786070385 0x27645bb41e786b2) (w 0x126c6fa84ac844f 0x8d620d8417176a 0x9d632582d30645 0x3dc0fc8c55061d)) (q (w 0x49a160c61b0c42 0x1bec065886901e2 0x25cc3ab808b074e 0xdf40d48a210776) (w 0x24b416088f304ea 0x2304156857b12ae 0x243a13ac5fd0b2a 0x209413a8235134a)))))) (q (q (q (q (q (w 0x1034030878f009a 0xf5c02e864b09be 0x8d601d85fd013a 0xf425881b91c05) (w 0x137c48b81e901c6 0x6e631182b8807b 0x130448b80bb00f9 0x1f624d8ad5189a)) (q (w 0x35640f4c4cd1259 0xb066788de68573 0x118a16ac1f914a1 0x266c2e5890f06ea) (w 0x286c48482430a8a 0x262c312432d8d82 0xfb419ec64b13ea 0xdd61ab81a101a6))) (q (q (w 0xdd44b586c7137d 0xcf43aa83b706fa 0x24f433581a101a6 0x1d0c3fc869109de) (w 0x25cc1ab862f135e 0x1b1c35b43758cda 0x1f41fe43778cd6 0x90401a8031081a)) (q (w 0x1aec69b85fb0162 0x22c246888f05ba 0x2edc41286f5089e 0xddc4b581c3054e) (w 0xa6c1be814b06ea 0x1d541db8ae104f6 0x19ac0d080d3067a 0x139c338866f0b52)))) (q (q (q (w 0x19b44b9891509e2 0x1fe434884ef127a 0x18bc1ab89af0e86 0xcf43ef864b0cca) (w 0xc61ab862301a6 0xd667880d90831 0x1f648b83911091 0x126c00b8d31084d)) (q (w 0xb7624d8ce48163 0x192442781c71271 0x112c1e44375832e 0xdd43cb86cd1a72) (w 0x13043ce8597122e 0xb743c8885b09f6 0x126c6278bdf1ab2 0x17f41df40b18162))) (q (q (w 0x175429142dd9912 0xb764e58d6905ba 0x2d0a0c8c1910665 0x10a4264433399ca) (w 0x2f5c626810f10fa 0x272c058849b021f 0x269443e801886eb 0x282a1bbc9cb0176)) (q (w 0xbcc48b8e3f038e 0x165c32f819f0c92 0x1f443f4850f0982 0x2984538879109f6) (w 0x2c46ac8b271642 0x33f44e789cb05ba 0x314456a849b17ae 0x67c67280e4833f))))) (q (q (q (q (w 0x67e24d837706ea 0x13ec0e3c48b1b85 0x33c406c8c4d021e 0x272c058849b033e) (w 0x1f7a058c49b095e 0xd8c087c6650dca 0x19b464b419f81a6 0x126c5eb801885bb)) (q (w 0xbce058850909fa 0x54544800f1955 0x13f428482f31ad2 0x60a058c49b0162) (w 0x13ac71c41838d8e 0xdd60d8848685e7 0x30521bbc13509f5 0xa40ed425b84b6))) (q (q (w 0x262c5ce88c906a6 0x5340bb41db8b6a 0x5de3278d7a829b 0x24ba1e7c81302d9) (w 0xf761ac83570ae2 0x281214cc3890531 0xf761ee8519090a 0xd6441d8749125d)) (q (w 0x24aa1f6c34706ae 0x283c4c643fd8bb2 0x18bc3c481b887ff 0x6e220bc3930813) (w 0x17643a583930f72 0x30c21c9c38914ca 0x2384498441983f2 0x9e1bf8026884f)))) (q (q (q (w 0x23044b5860f12e1 0x112e0d381d48853 0x112a21ec43d0a39 0x1d52225c4ef06c6) (w 0x1b92231c1ad0f16 0x2f3a232c36309de 0x112c4b8446788f6 0x11ee28584a888f3)) (q (w 0x23920b9c173024d 0x269a188c31109da 0x386a243c49f093a 0x27fc35a449d80b6) (w 0xec04e8dc2894f 0x65c49e884910d2 0x12e62c681ab0342 0x119a06cc0d91ac9))) (q (q (w 0xd640ea446780e2 0x139c28c89710993 0x57425680cb1126 0xf5c31e80d91a12) (w 0x13b625c858d12d6 0x20942d9869b08c5 0x1014460878f0d06 0x25c41ac840b0b2a)) (q (w 0x139c2868519127a 0x12e42c6896b07ae 0x49a205c0d909da 0x3dc16381f914aa) (w 0x15ec54788f312ae 0x13c4498331063e 0x18fc065804d00e6 0x12d43448203125a))))))) (q (q (q (q (q (q (w 0x3642058d59095a 0x12e42c6896b07ae 0x14346f640d980c2 0x2a7c6a2892d096a) (w 0x230206cc3d701b2 0xe6c23c42038b2a 0xf5c26f80bb1a46 0x364424858d12d6)) (q (w 0x3514065849b1ab2 0x102e10184cd125a 0xb42058b1109f5 0x1634266892d1a8a) (w 0x7e437e81268817 0x1d64272446381ee 0x389c5294479956e 0x2e4c1ae87130eaa))) (q (q (w 0x9d423c822d03ea 0x142c5da8971089e 0x364424891509ce 0x15ec4ab896b055a) (w 0x2c42c684b900c2 0x21a213ac40b127a 0x2d440788973074e 0x1d6437d87cf024e)) (q (w 0x159c0d285b30eae 0x285c19182f906fa 0xb4c13a8cd10c7a 0x2094156846311e6) (w 0x1c4026804f12ae 0x39444984fb0af6 0x25ac1eb80cb005a 0x36442480610972)))) (q (q (q (w 0x24f4058892d0b1a 0xdf451042758816 0x11e6026804f0646 0x1f2c06983630dc9) (w 0x16cc2b98b510606 0x2d2c52e44ed8ace 0x23cc1b2868b131a 0x8d423c898b133a)) (q (w 0x208427d871d0e36 0xab427681cb005e 0x23043c785d9104a 0x15ec2ca840512ae) (w 0x18fc31e844f0cda 0xefc4b8897309ce 0x31ac0458d571a12 0x25ac1eb827507b6))) (q (q (w 0x212425c8961122a 0x163401d809d01b2 0x102c49e80b1125a 0x25ac37282be846b) (w 0x12b427380d30b1a 0x127c482897106c6 0x8d426f80d91092 0x9d6205893d07ae)) (q (w 0x25ac13a81d5111d 0x139c069858d0972 0x24144b88363095a 0x137c06c8849093e) (w 0x102c49e83d7046a 0x2c9c06d84fa81b3 0xf211ac58d1a8a 0x10342858bb507de))))) (q (q (q (q (w 0xf5c2c6803b013a 0x6cc0c6403d81b2 0x20941be838710d2 0x3dc0fc806b15b2) (w 0x15c15588f308c6 0x32c4608da300b6 0x16544ab863f079a 0x15ec6688d571232)) (q (w 0xf426f892d081a 0x13dc01d80b1013a 0x12e42c6896b07ae 0x126c0f4405781b2) (w 0x37b213ac057127a 0x303c434405780ae 0x7e426589cf01ce 0x15ec627895711e6))) (q (q (w 0x15c496823507e6 0x16344b584b90556 0x25ca02bc20304ea 0xdf44ff87530172) (w 0xf601e8dec8407 0x24b424d8c4d0469 0x9d615c803d807a 0xaac57082030939)) (q (w 0x173c2e58971065e 0x21242b388c1090e 0xf7c52783ef12ae 0x18f454f82f90b2a) (w 0x355c206857b0c7e 0x24f401d809d19a2 0x13dc02b803d04ea 0x3642c6896b07ae)))) (q (q (q (w 0x25c41ac8428807b 0x11342e585b300af 0x32d44b942038196 0x15c11b832d0eb2) (w 0x159c2d983570556 0xb0427d807d091e 0x32c101848707de 0x33446ab863d093e)) (q (w 0x103401e84b912d6 0x1654460857b12ae 0x163449e803b013a 0x25c202bc3d701b2) (w 0x1434285884903de 0x1654460805709ce 0x12e42c6896b127a 0x34c2254057807a))) (q (q (w 0x25ac2ca89711182 0x1f602b803d0b1a 0x21245c88d6903d1 0xae402b858d00fa) (w 0x35a41cd407d80ae 0x15c0f4807d1ab2 0x36619382c280af 0x7be3c683131985)) (q (w 0x11b4101c1b30a8d 0x2c458442379022 0xab63638d0484eb 0x2bb215cc1e50605) (w 0x191c697427584ea 0x2f605e8996857f 0x2f64438889507e6 0x2c445a42c38936)))))) (q (q (q (q (q (w 0x9d446082c300fe 0x28541ff8b0280ff 0x23042c288b90d46 0xa1c5bc42c384ea) (w 0x3334418837d0342 0x22e416b8919153e 0x9d446083270b0a 0x7bc45b42d785a6)) (q (w 0x262c1db8ad306fa 0xc9c40387ff0eba 0x7be16982751182 0x332c661824b066d) (w 0x7bc354837d0f1a 0x139c28688310342 0x197419382d305ae 0x19b4342807f1166))) (q (q (w 0x23042c288b90bb2 0x100c66141ef84ea 0x26423f82db0c0a 0x20441be8a690366) (w 0x35fc4af86a91c0a 0x1d744ce87cf09ca 0x20c43fc87ed0fea 0x2e0c286868f089e)) (q (w 0x22cc32e88af09ce 0x22e42ec866d00fe 0x192c13a88c10b0a 0x8dc30142d783de) (w 0x1fd43ae87cf0386 0xe34534868d0ff2 0x257c3548e050a5e 0x22cc32e88af15d6)))) (q (q (q (w 0x22e42ec866d00fe 0x192c13a88c10b0a 0x7be16182d703de 0x1ffc4c58bf91605) (w 0x7be13a88c103de 0x230411bc6cf19d9 0x9d421542c384ea 0x151a0f7c1ef117e)) (q (w 0x30ec0d88b8f0906 0x238c1ac88d30a1a 0x1a1443881ef161e 0x1514178809c83df) (w 0x1b142c282c305af 0x9d446081ef118a 0x277c2da8b0285e3 0x204413a88c10af2))) (q (q (w 0xee441881b30186 0x109413a88c1118a 0x7bc46282f109ce 0x1512061c2751182) (w 0x10fc16181ef813a 0x30c00586cb0a16 0x7ba061c2751182 0x9d446086cb087e)) (q (w 0x280436288c48587 0x33ec24688e30a8a 0xbc646185851172 0x280c46286c505ad) (w 0xb0c46182f10af2 0x1fc4598585117e 0x30c42982751182 0x9d44608237031e))))) (q (q (q (q (w 0x238c2448ace846f 0x22441db8579161e 0x2b44403875d071e 0xb0e461807f1166) (w 0x22fc161819b1aa5 0x1b143678b1f118a 0x8dc2a385490d96 0x30c42982751182)) (q (w 0x2b441c782868337 0xe1421b8aee846f 0x1c2c508815302a2 0x1fe43f68a270eba) (w 0x22b4443869116c6 0x32c12386490b6a 0x22fc2c8808b116e 0x22e432e88af1176))) (q (q (w 0x22cc11b88c50b0a 0x9d4460819300fe 0x20c447185971186 0x2e0c285850d089e) (w 0x30c429819b09ce 0x2fba061c2751182 0x1fe06188b500fe 0x36f2024c0490c01)) (q (w 0x19ac5a940c38692 0x1dd42de82a70742 0xe344b1419b84aa 0x20406e816c848f) (w 0x95e12b8a5684eb 0x1c9c315876b09b9 0xa1e32b8c350d52 0x195c5ff82790371)))) (q (q (q (w 0x298c022899884f3 0x1b341b886a0808b 0x58433d81ee8587 0x58604588d50d8a) (w 0x16dc0f7c6e109fd 0x862ae855b0042 0x2e9216bc49917c5 0x279c18d42f193fe)) (q (w 0x267c56842f985a6 0x6e45bc431397f2 0xcb62ec8a11133a 0x15b42b582a10091) (w 0x78e32181e2865f 0xd9616380d3057d 0x14da1d0cdb90ea9 0x6e451b8a830232))) (q (q (w 0xcb420c87530e36 0x197c49582ab0bb2 0x8741c48585124a 0x6e62cc807e8233) (w 0x2e0406783d3102d 0xc6c12782c5003a 0x31f4357837d0642 0x16dc36b872f0ec2)) (q (w 0x2c4c42e81f103ea 0x203c3e68a9d0c2a 0x23e449386570bb2 0x109c32681ab0556) (w 0x2494491840f0d92 0x165c495807f0b0a 0x2c64502432d8b22 0x110c58980cb0b66)))))))) (q (q (q (q (q (q (q (w 0x1b24333864d07ba 0x24942ec85911246 0x24ac03f82ab0b0a 0x28121edc1ab0b2e) (w 0x110c1a384038196 0x164449183dd1372 0xf762cb892b00fe 0xf72202c6bd0356)) (q (w 0x101449843dd8d7a 0xcb6196832707b6 0x2eda1edc5911245 0x24c41a38b511b1a) (w 0x161449289d10ac2 0x1fc2cb892b0556 0x101619689210a16 0x28ec2ec83dd1261))) (q (q (w 0x161449284051246 0x32c03f892b0556 0xcb4490859717ce 0x18e4668892287bb) (w 0x16cc1f68699140a 0x2f9c28580cb07ba 0x1b2c03f85971256 0x8c21eec32d1242)) (q (w 0xf7419689210d96 0x81439d83be87bb 0x20ec289854b0b22 0x63c0d481a11032) (w 0xcb449086cb07ba 0x221446d42058b2e 0x24940fc81191262 0x239403f85970b0a)))) (q (q (q (w 0x2a9a196c50b040a 0x248c2078929147e 0x24c435e86791256 0x161449281f90232) (w 0x814472807f0b2e 0x16742c8832d1242 0x81617686a88233 0x282a176c50b0981)) (q (w 0x248c3228389068e 0xaf42c08468865b 0x30e434e85b307a2 0x248c4f0818f065a) (w 0x198c54786cd0a16 0x163447282ed1262 0xf760f98ad8865b 0x1d54310862f14b1))) (q (q (w 0x1a421f6c3b70332 0x13bc348440595f6 0x351c05e440b86c6 0x367a05ec3f30936) (w 0x10960c681890122 0x2d3c213c45d0e45 0x1e62214c62f1206 0x104135442b8862)) (q (w 0x10632381d314d6 0x2a3c135c5851249 0xd9a21fc3070cbe 0xb4c533831b040e) (w 0x24410d444b864a 0xe9c0b7818d0482 0x2afc1258cca82df 0x11fc47f444d85a6))))) (q (q (q (q (w 0xaa23cc715016a 0x2644120828f09c6 0x44055803902ce 0x52055ca9f0a1a) (w 0xa3c235802b0cfe 0x21404387c30576 0x2a7c23c80ab015e 0x5041e7402b8a1a)) (q (w 0x2ae122836d010a 0x63457480971419 0x29dc41585af074e 0x1a8c0c782d3060e) (w 0x2cca057c1a1032e 0xaac392822d00c2 0x190c33288670fce 0x1bac35c886b0d8e))) (q (q (w 0xa540ba88690ca2 0x86c66a83a50526 0x16b4431807f03e2 0x1f0c579406185a6) (w 0xdb4042850d02da 0x63c030832313fe 0x2bc2d688511c32 0x58a030c19705a6)) (q (w 0x59423f809500e2 0x14042888149002a 0xe4042836d0022 0x27fc1cf83a5010a) (w 0xe616985ad10a2 0x127402780550055 0x214403080390646 0x63c16985ad1c32)))) (q (q (q (w 0x216a01cc0af032e 0x279c105870701ae 0x27044eb831f14be 0x2bc01c832515d2) (w 0x24f201cc19705a6 0x2ba40b780558952 0x217c1d38a4502ea 0xe441e88891036)) (q (w 0x6ac0d4818f05a6 0x2b201cc1a1032e 0x335410d809700ee 0x1866bb8081020e) (w 0x18418d832700a9 0x18608583a705a6 0x184192844b1149 0x206c42f8d77074e))) (q (q (w 0x14346e04061907a 0x3a056c7e909f6 0x1b1c156837503ee 0x47c04e891a815f) (w 0x41c08080ad015e 0x65c0d0803900c2 0xe9c0c781a90356 0x2f5445e8422815b)) (q (w 0x38ac06080c5037a 0xaa057caf710b6 0x2bc029805b009a 0x81c17c402b90a2) (w 0xac1928a9f1562 0xae42882d30a1a 0x14e04d85f90755 0x16405082bb16e1)))))) (q (q (q (q (q (w 0xd9c53e81650d76 0x21fc5b682ad00a6 0x2ac4ff8cfb0a02 0x43442d80dd0102) (w 0x3864428802b020a 0x68401c8061015a 0x63c0d481ab032e 0x35bc0a38dfe8057)) (q (w 0x14e122850909fa 0x42c41d8b631be5 0xe4030802b1056 0x6a40d581970342) (w 0x14c5be402b831e 0x2af413b82530c72 0x366c2eb8233136e 0x1f3c0cd88ef1156))) (q (q (w 0xaac3ef87e51316 0x190c3298dc50b6a 0x20fc425883b108e 0x68453b88431092) (w 0x15ec2b486a3031e 0xb4c6f784fb0036 0x1fc2c28b7b0a76 0xe4401583a7041a)) (q (w 0x42c080853b09f6 0xac16983a71bde 0x14e267885c8073 0xac2c2819710d2) (w 0x68456d40598072 0x26ec29f828c80b7 0x2cfc1b386c71646 0x5142bd82d30f8e)))) (q (q (q (w 0x1a0435d40618102 0x59443f81490be6 0xefa04dc08104ea 0x19fc31b86c707ee) (w 0xd9c2fa86bb0d72 0x27fc03083170136 0x386406e80890156 0x16c0cb885110b6)) (q (w 0xe402c8105021a 0x217a01cc02b031e 0x42c02cc1ab032e 0x16140d5805480c3) (w 0xe6015803900c2 0x20ea02ac1ab1915 0x16144248089899e 0xe456a81a10056))) (q (q (w 0x4d415c84fa8137 0x62436d836715e6 0x36a452281c50a76 0x28616983a71bde) (w 0x94c13a813b10b5 0x14340b4816d010a 0x8541088af306ce 0x14340b640ab90a2)) (q (w 0x27fc1b38085153e 0xb4c0558323074a 0xe405088511c32 0x16040158197031e) (w 0xa5a050c09b0056 0x37413a81e50882 0x21438187a10fb2 0x6a40d5881b1bb6))))) (q (q (q (q (w 0x17ac0e2834506ce 0xe9c6f78da9148a 0xb4c04d80a100b2 0xae0158039031e) (w 0x65c01ccb1500a5 0x1844083846080a7 0x143454f8b410602 0x14e029814b05a6)) (q (w 0x356c3838da30995 0x42c55589d70f1a 0x2860d5881a8137 0x14c02c82d30135) (w 0x26c0d584a88137 0x9945b0405380a6 0xd9c04287d912fe 0x356c1ce80dd01ae))) (q (q (w 0x5d4514831f14da 0x6ac1698889127a 0x164029802b031e 0xc6a04dc1a90142) (w 0x356c1b3802f1982 0x27bc17f83010102 0x6ac4448d7701ba 0x1640d480a10136)) (q (w 0x2dc2017c18f05a6 0x25e04b809b891a 0x360c050c59709f5 0x4040838289012e) (w 0x25e16983a30636 0x2282055c2d31561 0x2ac00d80ad8b2e 0x65c4284097812e)))) (q (q (q (w 0x2be0cb88688157 0x3061698a9f05fd 0x219c1ff859310c1 0x3162c288630b32) (w 0x1fc128859710cd 0xac436837d018a 0x2d7a062c58510c6 0xb4c42d80bb0b22)) (q (w 0x112c14482930136 0x2c06281150636 0x3041a3836706e2 0x2bc05582d3032e) (w 0x14c0c7802f012e 0x1fc42cb8822812f 0x356c1a3831b03e2 0x1c1c55f881d0016))) (q (q (w 0x3406e8a7b1346 0x4042c287e9103e 0x38644128829020e 0xac16980970352) (w 0x28a2017c02f00a6 0xbe017802b153e 0x61a029c1a11091 0x24408380110682)) (q (w 0x9a4027831e8023 0x2416980110836 0x29dc2468091020e 0xbc02d8055031e) (w 0xbc02d81070f1a 0x6845ef80888023 0x25e017805b009f 0xb405b8491108d))))))) (q (q (q (q (q (q (w 0x2b5c13382510106 0xd1c125837d1ab6 0x20bc1698abf089a 0x86a016c07f1082) (w 0x20e169831f14da 0x36142c2802d0015 0x307c2ce85850106 0x14c0d08a77109a)) (q (w 0x16c02a8011012e 0x46015818f005e 0x44193804f00a5 0x144c2e482c2805b) (w 0x2a7c44e8b56805f 0xbe169802d005e 0xefc6e485cb150d 0x2a4595809f041e))) (q (q (w 0x41c2898371153e 0xdda027cb571ab6 0x2ad455781690066 0x13c289837115e6) (w 0xcc36688a28067 0xc9c192818f005e 0x1fa2017c02d0022 0x34009801b17ca)) (q (w 0x6a4016802f002e 0x21f446f84c6805f 0x2aac4e789a51aa2 0xce016818f0216) (w 0x1094519836d04e9 0x5aa027c2db1b12 0xca424081851b12 0x356c1b38085056e)))) (q (q (q (w 0x13a041c4910746 0x13e04182751b06 0x25e248852706cd 0x2646c18bc10491) (w 0x26e2488d8905b6 0x27e09a80d702d1 0x20c04b809b009d 0x2a7c0b4404f904a)) (q (w 0x41c16d80148107 0xf241e684b2812f 0x2a7c0b68087012e 0x27c13a80830272) (w 0x21454f816c8107 0x149a041c0831ab6 0x12441b683671ab6 0x25c2868082812f))) (q (q (w 0x2062041c18f005a 0x63c0278083099e 0x6a40168011064e 0x3874450404f8066) (w 0x441938033009e 0x345c4c285488067 0xac368802d031e 0x44193802f0066)) (q (w 0x207c2bd881c805b 0xf1c42285d90b6a 0x19943f287cf167a 0x20a441386430c9e) (w 0x1b4401688251046 0xc9c015802f0066 0x6a4008832500fe 0xb65ef84a88057))))) (q (q (q (q (w 0xac0088327127a 0xe402c402b8356 0xac057819700b6 0x103a008c011064e) (w 0x1fa015c4b70b22 0x21a4015802f8b3a 0xae058885f09a2 0xc9c60f84cd10bd)) (q (w 0xac42e84cf10d2 0x2f4262402b90d6 0x2c44a040338936 0x2392027c4d10073) (w 0x2c43ec405b899e 0x13ec2cb891709a2 0x25e21784f48107 0x20c27d8e1d0159))) (q (q (w 0x27e2cd807e8137 0x272054c661087d 0x5c04d409d8916 0x26e362867a802f) (w 0xe52055c10b049d 0x6bc21640ad8cb6 0x30632b821e8177 0xaf2062c6490fdd)) (q (w 0x1694119411f8ca2 0x11632a8044826b 0x173209cc19719d1 0x196c29b413b8d82) (w 0x5161e086348283 0xcfa0a3c64f14dd 0x193454e41498c9e 0x58e13e82788297)))) (q (q (q (w 0x35fa0b2c3590679 0x195c09b41678cda 0x5a6331808a826f 0xce20b5c5d91591) (w 0x6fc3d1416f8c92 0x61e0ef807e830b 0x1fa0c4c59500fd 0xacc03f418d8b12)) (q (w 0x1ee03d807e8337 0x1fa03ac07500fd 0x1cc03f406f80de 0x6f60f0807e80e7) (w 0x1fa0dfc32500fd 0x82403f41c5840e 0x786105807e83bf 0x1fa0f2c32b00fd))) (q (q (w 0x87410d407f8476 0x7b610e81ec83ef 0xcc2103c21d0b3d 0x8743b44209843a) (w 0x83632b82dc8417 0x1e8a0edc64903b5 0x83e6be87df06b2 0x13ec2678597122d)) (q (w 0x245a041c0830f8a 0x2ffc6ae40a18142 0xb3414184288423 0x2d3c062830d0612) (w 0x24ba10dc66d0712 0x1eec09b421d899e 0x11bc29e421f900a 0x8ee02381268467)))))) (q (q (q (q (q (w 0x14644f98c4f0581 0x34cc47982418936 0x4c44b888070e9e 0xc32122ce251092) (w 0x2ca124c3890cb6 0x612025c0b70096 0x2b1c63740b38b6a 0x7be61481ee830b)) (q (w 0x33e06782cb05d1 0x13442678c511241 0x94e57f8702849f 0x99659384df0fb1) (w 0x22241ec8aa5098d 0x145c01a42698936 0x1a4c4e78703146a 0x33c201acd691112))) (q (q (w 0x2794127427793a6 0x24846b482771112 0x9e64fd84d1099e 0x9dc57f85050279) (w 0x9e4381413d9ad2 0x133c4908d69027a 0xe1c56042799112 0x9e4017893c84fb)) (q (w 0xa262c889328507 0xa362c289350316 0x273c5798b6f0d75 0xa3e1be838710be) (w 0xaac2c28cd31269 0x24f407385971276 0x217a149c28304f2 0xa4c1c38035806a)))) (q (q (q (w 0x165c673893a8527 0x24cc4708295927e 0x165c49d42978b22 0xc5464382948567) (w 0x16441188933052e 0x72c3f08754852b 0x2bcc1a38301176e 0x24cc67382d3066e)) (q (w 0x24fc49d86670b22 0x18414a86bd0d86 0x239c082810d0142 0x9e449e82830526) (w 0x29b464a81f68507 0xbc2c28ce70452 0x164449986c31276 0xba149c8e1127e))) (q (q (w 0xa4e1498231052e 0xa5642f80591841 0x273c5798b73098d 0x72c2eb828f052a) (w 0x339c0fc8559161a 0x24ec2da802f0556 0x19242a886690d86 0x238449f85911266)) (q (w 0x24d414988e70cbe 0xdcc178428f8b0a 0x48c10b4293939a 0x1c943a1822f019e) (w 0x2b743d881fb03ea 0xa4c2d9891319be 0x74c3268ce70c76 0x23f42c889330aa2))))) (q (q (q (q (w 0x161449a89371112 0x199c1558279127a 0x24f4141828f0416 0x9e449e82b304f2) (w 0xa4e5d98d9c842f 0x1c6c4c48b770069 0xd62c2893503f2 0xe1c42f81af0525)) (q (w 0x49440d8b7f06fa 0xd4116806b023a 0x24d419388e703f2 0x165c49d82ab0b0a) (w 0x24f4141828f042e 0x265c265403584f2 0xba08ec87d1112 0xd613c893d006a))) (q (q (w 0x32c51d85d7094d 0x16cc10582ab1266 0xbc2c888a30886 0x1af428c899b0c66) (w 0x222431d8a8d0cf2 0xba0d7c5971276 0xa242cb893b19ce 0x306210bc93d153e)) (q (w 0x22c41e88347080a 0xa0e2da864909be 0xa0c050898f1351 0x156458681cb0bae) (w 0x199c19388e703f2 0x19242c289350aa2 0xbc1558ce70b6a 0xa0e49e85971276)))) (q (q (q (w 0x18fc084815d0141 0x574141816e82bb 0x161449a868909ce 0x1644499802f19ce) (w 0x57649e85971276 0x1c740b7c1250459 0xaac2da85570d06 0xf443d586868507)) (q (w 0xc3c25884950e8e 0x1cbc162863f0dba 0x19241a3834d0606 0x1c740b78bb6851f) (w 0x177414785570eaa 0x244c58681cb039e 0xaac07b81f90ab2 0x24dc47e832711ce))) (q (q (w 0x161449a85510cba 0xa0a0b7c5b50c92 0x2dcc14784af09ce 0x2c340e581cf0bba) (w 0x197407b81f90ab2 0x15442da82ab1226 0xe9455842838c92 0xa0c47382d3022a)) (q (w 0x339c0ae803f02de 0x85c2c88933005e 0x23f42cb893b035e 0x248432e89371112) (w 0x24f42c28935006a 0x1944107403584f2 0x43e323810e82bb 0xf54256843d0819))))))))) (q (q (q (q (q (q (q (q (w 0x126c57f87031a8e 0x154c252416f9ad2 0x2f240848c3707e2 0x29844f28a4f046a) (w 0x22244d4816f07e6 0x94a0b7cd690936 0x6be6b483d50802 0x24d210bcb1104c9)) (q (w 0x1f7c6be818d0ca2 0xafa11ac5b502ca 0x67c3148623145a 0x8d44998d5909ce) (w 0xd5c069809f1276 0x24f43238035107a 0xccc4f54235805e 0x4766a38bc9023a))) (q (q (w 0x126c01a8235127e 0x6bc13242359ad2 0xd411a816f00e6 0x5bc0d78216846b) (w 0x24ec0ea893e82df 0x35642c684e71792 0x165c0ae893c835f 0x2edc49d8581126a)) (q (w 0x35a424d811c82bb 0x57449f411d82de 0x22644fa8755023a 0x34c1ab81af1266) (w 0x6846b4823502de 0x24ca08ec035107a 0x24ec2c8802f1066 0x2b9c499415d8b2e)))) (q (q (q (w 0x239c0f2859101ee 0x248444480d911c2 0x287206cc585126a 0x1ac4432866f039e) (w 0x19242da89830fc2 0x1f3c3aa898b0556 0xd740d08bb70eb2 0x24fc47e828902df)) (q (w 0xd441e815d01b2 0x161449a85971276 0x47449084cf127a 0x2484267893d005e) (w 0x40c3ec4035823a 0x2fc206cc9cf0996 0x1f743a7899d1b1e 0x33ba081c3970fce))) (q (q (w 0x40c332861d18ae 0x37e2081c39701de 0x293c08480c909c2 0x3643ec826507d6) (w 0x217c5938889139e 0x133c49086570206 0x32601a89410bb2 0x24d2081c26904c9)) (q (w 0xfac5c8411d98d2 0x67c41e415d849e 0x193c32584e702ba 0x24d20aec0351282) (w 0x8642ec824f07e2 0x5746ac89330b6a 0xd44a0893711fa 0x7c464e415d9276))))) (q (q (q (q (w 0x67e2ec8a111a7a 0x86a05ccc330171 0x1f743a7898b133a 0x329a0d7c7e70fbe) (w 0x42c0ba819f06fa 0x42e19380110cae 0x67e1dd8b050ea5 0x35dc19b86971231)) (q (w 0x24840cf837d02ea 0x5ac155885f0216 0x165c36989331276 0x8c41938591005e) (w 0xd44a088fd0022 0xaca085c585126a 0x24d401a89410532 0x42c47382890b0a))) (q (q (w 0x3a4490410b805e 0x25043278d7d099e 0x1634499809f006a 0x42c49e80c91276) (w 0x126c62781028193 0x239c064811c81d3 0x24f4267892101d2 0x39c56a40c98216)) (q (w 0xe2432d819901d3 0x32416380351282 0x131c25189e48207 0x217c073801d01b2) (w 0x15dc6a08bc501e6 0x196c49b888911fa 0xb1c01a89410712 0x762c289350192)))) (q (q (q (w 0x1d4c51b82ab005d 0x24ec0fe801d1312 0x40c1aa83490b2e 0x32416380351282) (w 0x7649e8585126a 0x7408d828d005d 0x36200ec0c9127a 0x141c6a38aa9132e)) (q (w 0x16402a85a7127e 0xd44a088890236 0x266202ac01d0192 0x2f426580e7169a) (w 0x25041c4865b1112 0x740648647006a 0x24fc1ac8a0a81b3 0x74323805501b2))) (q (q (w 0xd44a0865b0712 0x83c04f401d8192 0x193c0ae858d1266 0x15606480351282) (w 0x1d5401780b31265 0x165c49d823d0b22 0x250449b84d30ef6 0x24f406484b7006a)) (q (w 0x61202ac93f00aa 0x222424d8d4704d2 0x15602a801d11ce 0x16400e802d11cd) (w 0xec405c402d80aa 0x8bc38e871b13ea 0x195c30a81d303f6 0xbc14482ab0bb2)))))) (q (q (q (q (q (w 0x250449b88fd1276 0x48409280c9006a 0x74473805500c2 0xb449e8585126a) (w 0x76016893d0b2e 0x248426785971279 0xd1c41b402d803a 0x1c7438d867d133a)) (q (w 0xf4c091881680ab 0x154614822f1aea 0x16dc36b87710ec2 0x2c4c0fa85190b66) (w 0x18543e6893f107a 0x339c41981d30296 0x32449b88fd0c9a 0xd44a085d90cb2))) (q (q (w 0xbc016893b0556 0x133c49e8585126a 0x24f4144801d1242 0x7600e8921099e) (w 0x271c6ea80df0141 0xd61a88dbc805b 0x15603481d10ff5 0x38ea02cc1f90725)) (q (w 0x1aa44d88ca104fe 0x19b432b85511616 0x17040eb855a80c3 0x170457e80b38c96) (w 0x5a05cc64b06c2 0xb8a006c00d0026 0x1ed43a188cb0b16 0x20a009c1d30f7a)))) (q (q (q (w 0x3e0078019002a 0x27200ac1cf11a1 0x5e2a6854909fa 0x8a200cc18712f9) (w 0x3260df81e1021a 0x660df836f0031 0x2d40438095077d 0x11fc1df404b8096)) (q (w 0x202a025c04b0912 0x8fa04ac1b50362 0x36601a82e719ee 0x37e18c826700fd) (w 0x39e328865511d5 0xc0a079cd9b08ed 0x2372081c0dd16b2 0x2742a6410b96aa))) (q (q (w 0x4e2086c6c10486 0x6c019411b8556 0x1bc03a84fa8037 0x1be281800e8067) (w 0x2c403ac4d10039 0x27944fd8996823b 0x346b48277027a 0x16945a788968243)) (q (w 0x1146cc41238b52 0x195432383890222 0x3fa022c74f015a 0x3442a4047808e) (w 0x339405e8bfa815b 0x3bc30d8c10817b 0x34c1ab82c704fa 0x339405f80e481ff))))) (q (q (q (q (w 0x233a05fc49b13d6 0x28d448740e581de 0x314c5eb813d0582 0x1072088c00d0936) (w 0x23341bf82a7004a 0x7ac1de8a9114ae 0xd643ae874f0e86 0x227a012c2c70c96)) (q (w 0x1eca092c1d3188a 0x616273815d801a 0x720ccc1f914c9 0x2c449941d18162) (w 0x85e04e854483af 0x93210ccc61076d 0x6344ab421b9422 0x12c04080a08453))) (q (q (w 0x12e01981b517d6 0x12c05b8087001d 0xce01981b51b16 0x2c2c025c58112ad) (w 0x21e5ef88f28103 0x28632b85d90409 0x18205bc3610399 0x2f20e6ca11133a)) (q (w 0x101a05ec00d0936 0x1ca2102c65f1b26 0x1d844348233025e 0x23cc21b83d317be) (w 0x554511815117ea 0x1d0c38587ad0f4a 0x7643fc87f30fee 0x252c2da82eb0816)))) (q (q (q (w 0x25840c2895700ae 0xd8c06981a3122a 0x145c282800e82ab 0x4f428b800e8463) (w 0x44600681111ad2 0x20543fc80250451 0x252c00d89710b6a 0x24544b0818500ae)) (q (w 0x9649e896b0356 0x2b6463839b0159 0x4f61ac864b18e1 0x3894549808710d1) (w 0x25c40c68154810f 0x2b7a0aac96b0036 0x6344ab8a2707a2 0x25c44798c4f02b6))) (q (q (w 0x554424801b004a 0x252c24d818512d6 0x9604f893d00ae 0x6c4a58ce712e1) (w 0x556012896b00ae 0x2b44b98357010d 0x34c49e81a302aa 0x212402b894b0c9a)) (q (w 0x1a40b98132810f 0x1bc438282610002 0xf2c5c98ae1170e 0xd4c205868f0cde) (w 0x1b9c3fc815102a6 0x2b0c3aa86f90e86 0x25c41b184650fae 0x252c32681d3010e))))))) (q (q (q (q (q (q (w 0x21240d180d300ae 0x9449e8961030a 0x2f5c13b80828003 0x21e24d82d9189e) (w 0x4f44b885190179 0x2b60c2808711e6 0x90448189bd11e5 0xe3c2948971048a)) (q (w 0x25cc05688690262 0x6ac02b81111296 0x960008025127a 0x25c4056813110d1) (w 0x6ac08889f312e6 0x126c00080250196 0x344ff4001927a 0x2b60068368804b))) (q (q (w 0x23ea05ec00d14b5 0x3420f4111801a 0x4f60068ab08267 0x2ae20a8c00d132d) (w 0x346ad4153801a 0x4ee006813a82ab 0xea20adc00d1671 0x3458b4173801a)) (q (w 0x8d60068b3a8467 0x2da211ec00d0ba5 0x341b5423f801a 0x9160068a468483) (w 0x652006c00d01bd 0x2c400040df80d6 0x2d744da82f48003 0x4ca0cac359071e)))) (q (q (q (w 0x15f45ae41339a5a 0x93632581ab06b2 0x93e4238e2510cd 0x2f5c07c89dd017d) (w 0x205fc49b13f2 0x2e443444253805e 0x247c50c855e84cb 0x147c6b987ab0f9e)) (q (w 0x270c3aa87590a4a 0x19343a284710f9a 0x250c0d58d7903a6 0xb1c155805912a2) (w 0xe2432d8307018e 0x25540e0894884cf 0x99e1c4826704d3 0x2a9c3fe89e913a9))) (q (q (w 0x125c0fc865f0b72 0x256c4b7894f0f52 0x99e1338277858e 0x9e660f8ce70015) (w 0x161402c89351286 0x9dc1c4826704d2 0x1614183820b0b22 0x111c05f885680b3)) (q (w 0x23ac12682ab11ea 0x86a133c58511e2 0x57210dc5d90cae 0x20cc4ac88410a32) (w 0x5762c28943049a 0x9a643080bf1299 0x3e605f80f91055 0x3e443580871095))))) (q (q (q (q (w 0x9a4419849b189e 0x5741558447049a 0x3e602c82670b22 0x313c5ef802d049d) (w 0x21c423415d8936 0x25b4098828b10ce 0x16444a481d302ba 0x1640c2826701f2)) (q (w 0xb2043c00104a6 0x25d4426849b189e 0x16444a78ce71066 0x164043896f11ee) (w 0x23a2016c00104a6 0x21e10588e704f2 0x24d447e816b10bd 0x161405881d7017e))) (q (q (w 0x4129802d0b22 0x1fb41be821a817f 0x250c5ae825110c2 0x192c6738359032a) (w 0x164404380bf0c76 0x94c02c8585030a 0x24ea02cc02d0002 0xe401680590162)) (q (w 0x3a40c5402d805a 0x161447a8959129a 0x16610588e08073 0x34c4f58b91107d) (w 0xd6467381d50196 0xe640098026810f 0x255447889490382 0x126c01c8359010e)))) (q (q (q (w 0x82c47085851ad2 0x212a009c5910356 0x25b44a6883304ca 0xb940118260804f) (w 0x28bc373862f1446 0x6ac0698ac3024a 0x1d540d681d30c96 0xb3a011c3590f3e)) (q (w 0x1bbc01188470242 0x1e7c3aa81eb01da 0x25544a488670732 0x313c0138359010e) (w 0x35a424d801b17be 0xc1c44b81ab0b0a 0x4e2c88013096e 0x6e058882d1275))) (q (q (w 0x239c49d86171265 0x18ec2c88c4b126a 0x8e2c280590416 0x161447085ab0039) (w 0x18ea011c0130046 0x164400980230036 0x40c28253005a 0x23ac5ef88628027)) (q (w 0x42cb80128037 0x10e42198d3e8003 0x34fa009c4f90f2a 0xb5a011c433085e) (w 0x9e33683e10a5e 0x8a016c73309e5 0x148401640238872 0x34c6e9403989ae)))))) (q (q (q (q (q (w 0x1cdc01681a706ae 0x4e32680230026 0x11dc0a6875f0efd 0x2be46bc83b50352) (w 0x18041c682a1070a 0x1edc3e782c9168e 0x200c1f2875d0ee6 0xb5c40387ff1002)) (q (w 0x4c33984d91c0a 0x8c0a58039143e 0xb62ec864d0aa2 0xc2c266877d09e5) (w 0xb5c3dc86751006 0x104c1f086bf0a5e 0xcec010822e80b3 0x1ffc0fd87250f56))) (q (q (w 0x19cc7028615100e 0xb400982ab03a6 0x52c01180590072 0x15c4a5864d0aa2) (w 0x25c417089570bb2 0x24b44f88961122a 0x24f2009c9730002 0x70c41284cd0b62)) (q (w 0x252c5fc87f90eba 0x21a434284e700fa 0x24b44b98359180a 0x4c34286d10002) (w 0x142c67e401392d6 0x1484298893d10d2 0x246c6f8809c8043 0x14c449e88690362)))) (q (q (q (w 0x11cc2f640238a42 0x3682016c1a9055e 0x2c4c58686af03a6 0x154432681a9055e) (w 0x67201cc5d90296 0xe3c0b5889101fa 0x12341018869015e 0x67a02cc039104a)) (q (w 0x20940298079055e 0x14bc01080230e6e 0x15c4a58961122a 0x284435f86f48043) (w 0x2d143a9838d0706 0x2f8a03ec1a90386 0xa843db820107ca 0x67457888010556))) (q (q (w 0x1dfc03c8477196e 0x1ddc39687370e32 0x45c17340878bb2 0x18bc31687430986) (w 0x87c16b87bd0f0e 0x1f404383e10d7e 0x27c44b089150042 0x13342ec814b0c9a)) (q (w 0x15c4a58973097e 0x449682e112ae 0x21a45f68dac8043 0xb4412848d0406) (w 0x255c2ec80210b6e 0x15c4a5897305c2 0x24b4266801d0a16 0x113c6f040218002))))) (q (q (q (q (w 0x37342d9873712f2 0x258448a81a90072 0xd2402b894b13e2 0x25cc1ab88490046) (w 0x21a2016c001125a 0x12341f0887b0406 0x24540168825010e 0x15c4a5814b12c2)) (q (w 0x2124011850b0bb2 0x4496897306ae 0x16dc02c402d807e 0x8c344803f005a) (w 0x841a483571092 0x133425f801d0a16 0x245402b894b0296 0x255c2ec89f112c2))) (q (q (w 0x4496897105c2 0x304a010c97312d6 0x8e4fb8601071a 0xf4436a8db312f1) (w 0x337c68885190b66 0xd1c1ab82df1092 0x1dcc1f282c90046 0x15440a582d7168e)) (q (w 0x1edc02b894b0c9a 0x1ffc400875d0f56 0x124c7028a1f100e 0x8420886730a56) (w 0x25c417089570bb2 0x27c44b9896b12c2 0x512010c001125a 0x2e2449e40238052)))) (q (q (q (w 0x2094000892d099a 0x1fe4434875d0386 0xd645ae86d11342 0x4c01086850c96) (w 0x25ac000892d12e6 0x8600081e88027 0x2122016c09d1b85 0x79c018882518f6)) (q (w 0x252c06585b50e7a 0x192c1ac80570116 0x5cc4f6403192e2 0x142c1a3876310d2) (w 0x24b433c86c11436 0x25ac47980310002 0xc6010893d0026 0x24f4360850b0479))) (q (q (w 0x209201cc0130042 0x25ac14d82af0066 0x151c6fb8bb48067 0x1ba41de40598366) (w 0x7641f2806c80fb 0x27f42a887d50ade 0x1c64521818d12ae 0xe2c153872b0dda)) (q (w 0x308c1db83bd024e 0x16443480af01e2 0x1d5437c87b5091a 0x79c0b28825111e) (w 0x252c0658ce70b6a 0x192c1ac80570116 0xc4183803912e2 0x4c4b5892d12c2)))))))) (q (q (q (q (q (w 0x4e010893d0002 0x2d740b385650fb5 0x262c1ac852b0a5e 0x1bfc3ad86f7133a) (w 0x18a432580d3006a 0xc637c89f5135e 0x19b45ae8e330d19 0x15e2858cf48073)) (q (w 0x49451784330289 0x252c4ab806903a6 0x2cdc2c68581013e 0x25c4325866d0062) (w 0x14ac297893d00ae 0x24b44b089150a42 0xd5c02980130002 0x37b2018c84901a6))) (q (q (w 0x4c000892d00ae 0x1ebc5c5861880db 0x27144ab873f0536 0x160404f81d31132) (w 0xab44a5808786fa 0x15145da858d0bde 0x133449e848b0d8e 0x25cc03689710c96)) (q (w 0x14c1ab80d30062 0x4c000892d1092 0x24f40e388688063 0xc449685210a62) (w 0x130205fc0010026 0x8449e80e98a1a 0xc405f897301db 0xf8c26140318026)))) (q (q (q (w 0x16fc27580f50dea 0x1d6c30f85650006 0x27d40b286e5130e 0xd5c37c86f70dfe) (w 0x13ac04040bf81a6 0x32845ae80c509e2 0x1ce43a1899d0ff2 0x4c2c6894b122a)) (q (w 0x19b4000892d13e2 0x192c4b989530706 0xd5c029806d12e2 0x206018884901a6) (w 0xac4261878515c1 0x1cd409380630086 0x226400186d701ea 0x2fc040861f11ae))) (q (q (w 0x27c44a9838d0706 0x17f44b0891512e6 0x34c1ab80530062 0x1b44b8864b1092) (w 0x4496858d1296 0x21c15640038026 0x34c1ab80530bde 0x25c4325848b1092)) (q (w 0x1b1c2c6894b00da 0x8449e80130006 0xc45da8cec8063 0x8449e80030d8e) (w 0x179414f40038026 0x1b6436e872b00f2 0x25c2018c06300ce 0x370c43480571106))))) (q (q (q (q (w 0x25cc010893d0916 0xc0098001125a 0xe009800301da 0x4e52688d30065) (w 0xba010c193046d 0x408c892f03aa 0x68c1b184ef0006 0x24ac2428119125e)) (q (w 0xce26680030002 0xcc00084cd1075 0x163c4374033803a 0x251c4d780351aea) (w 0x26743b88136806b 0x1d4c2de85bb1422 0x19b41558bb71502 0x10e128838d0706))) (q (q (w 0x85a031c02f0005 0x164428580679576 0x18ec01980030d96 0x1b601980030a72) (w 0x339c001800107b5 0x16142c889428103 0x350c6ba408799ce 0xb2c1e1856f0ad6)) (q (w 0x26bc05b85630c62 0x13c450889f51316 0x7543a9875509d6 0x34c0d08ae100aa) (w 0x21c32e82ab06c6 0x13ac2788034816f 0x1d542648a1113ea 0x2edc06980550ea6)))) (q (w 0x16440c789451202 0x197405b86c5002e 0x192c0018081010e 0x339c155803306c6) (w 0x1ac06300da 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14429388853),(1,16643981365),(3,1769950938648330244),(5,138555177050236),(6,472950223541218124266982146088),(7,14631420108),(8,12281348129),(9,614090803336467473783157301288),(10,51509978423472536965222422688752123908),(11,17181712544),(12,1139511322648936488),(13,1035946118640746526),(14,1835104),(15,9224385467181551575197),(16,4686035992508430016541),(17,3911115110478942609445),(18,140200551833772),(19,38388006967746293205229647),(21,824245601549320222),(22,123709689159837),(23,2039848),(24,172881056756101831427634025307043572883465),(25,1080987066341195829),(26,8855139782900735975453),(27,17047003262),(28,517250301749847984589461162467229849583644),(29,15369773275),(30,136354810757172),(32,402943174017699983121423106850625906130985),(33,1416267480067650669641118391654495672250736672),(34,71947041437491763859562157486280687620),(35,59488591613429783203977222564698316818),(36,262464748901864310168371920935),(37,136355616063590),(39,139652406165625),(40,8412431456273702166628),(41,136349911810081),(43,16980517089),(44,614086269237463628168316387448),(45,117659958976566),(46,114362363994247),(48,4259929638372809800673419578667973449609592876),(49,8053497896),(51,9445872508401713160412),(54,1080949680798367797),(55,139103053660364),(57,9195020328),(58,1835129),(60,1819524075560099884),(61,9731907624),(62,4169450593402606714912),(63,6789194543930004275240),(64,4612226512510851129385),(65,9798992004),(68,117658214146076),(69,1148549861475516536),(74,1013398437380734992),(75,262472305979671135590703185948),(77,1148554810285105371),(78,15101280465),(79,1974312),(80,38387896287284599861149758),(81,262474118076930293647676858374),(84,14362271799),(85,824246153117728854),(86,139100905914420),(87,136350046027809),(88,1843415),(89,13134644785966536368173),(92,4612235513113841410093),(93,923325345322639495),(94,77380661434328480975609908),(96,38388006967746293205286953),(97,1387172460864380948),(98,1711436586065633325),(99,1491011),(100,968374534258720808),(102,1823994134915096582),(103,1387172460461588499),(106,11363716796102272688133),(107,86321663205428),(108,2194764098992872730424063778775275530777156015270861717524),(109,10000425012),(110,86321663090740),(111,10330361345905977884689),(112,113945944534690003400908848),(113,10000310324),(114,4353701847613021880351),(115,126456051998839),(116,140203907621021),(121,7464758664006353824780615682490384),(125,14130777965446639697951),(127,247727118711250973),(129,66497856856305024539598900),(132,12013690932),(133,96722920708966429657210896),(134,140204712927392),(135,37783396506498337012621332),(136,139103321620614),(137,117659959279767),(138,1121500773101920308),(140,139104932773974),(141,1441214006856851487),(142,1761401),(143,544994935452770372),(145,210015244607574),(146,31133566403657354145243156),(148,31133049836269897246834719),(153,968387730009636996),(154,38085258954455229361668140),(156,175925551824927),(157,9408979014206778236980),(158,828760199649271860),(159,9408969982263881269300),(160,1616862092596797462),(161,115466288296764196480933943),(162,3911115110478942609412),(163,4686036011203886415964),(164,4686036011203886415932),(168,119861197504711),(169,9445881522748464226476),(170,105015642783903),(171,262463237633895815541051154436),(172,4686035992507154948113),(173,9445872497402972569652),(176,9408961005855582691448),(177,14094924830806597050415),(178,1878069771338424340),(180,1148554810285105300),(183,37783101291044111454117917),(185,9408979012007419863199),(186,1121500773102043188),(187,115457101795697490987040815),(193,9408924968811085684881),(195,95118829191208),(196,1876008),(198,1892392),(200,572023676686557213),(204,11437553339481138307113),(205,97318524297256),(206,38387564200851427920691238),(210,1441185968370720785),(215,7646782895129944035435735413088278),(220,16712081448),(221,1148550411231920335),(222,90718635196456),(223,101717106917416),(225,175929444237329),(226,100617059360808),(228,572025877991653407),(230,562167574183387102059331005771390973853740),(232,1761376),(237,567611759503734255397161606097245829398557),(238,7727890247903576009709022910128169),(239,96218475716648),(240,100616522227752),(241,4612231018857646776349),(242,136901613223976),(246,1026915284114505769),(247,6003843329540966612928008678424582),(251,1035923583015108649),(254,38387564200826136200339488),(255,13245334270803194994789),(257,1013430876397363345),(258,487303127007551872439725255637095915380780),(259,1117024664420122665),(260,136351857418281),(262,63473212974265539158703144723340951583),(263,4612231018860264202281),(264,519972560624373217060127809748227319988240),(267,140752589652186),(268,38387896309794898664980512),(270,138552827412601),(272,4612217475622701891606),(275,176475307556895),(276,136347495743528),(277,1333122117302255623),(280,14832746653),(281,9445872508950931685428),(282,9445872513898734010420),(284,1148557008704381135),(285,7261795920196409974008161302020103),(287,1153061708514123948),(288,1139548160517324957),(289,140204712927451),(290,140204712927389),(291,1720444884227964975),(292,1396185707164614678),(293,138551150108828),(296,38388006967746290587762729),(299,93091568025197764837515309),(301,13134604253569890000941),(302,11363685274753373151252),(303,13577312605485356417069),(305,9445746390018416697501),(309,136903559790678),(313,131957302001805),(314,66497856775238581174181940),(318,35061062625840209923923988),(323,520010942184143745670088409442778458996780),(328,15101173908),(332,4685981958111746252841),(338,4612235513110284541984),(342,1148550411231813822),(345,136904230961248),(351,11363739314100409442324),(360,14646976032994075500562),(361,12282388532),(362,314474552710793190325012996128),(364,100615985537171),(365,8301967182756440096913),(368,139103723774005),(374,140204713058529),(375,1288081174165708814),(377,11602063193991935350354824634216382410221104119837),(379,103916265185332),(381,103914923008052),(382,846777896962129972),(383,846777896961998900),(384,828760198978109492),(385,846774597487591476),(386,846777896022474804),(388,1396149973036613654),(392,117659959279639),(393,38388006967745192753856543),(398,1769950940997263366),(403,136901614297140),(406,76473450434696399421382742),(407,3991994022591744993282408456310445323692900392),(410,11437512783995016241174),(411,1121499673590276148),(417,544968543952085012),(431,419247152002633912475140212972383449022470),(434,1387175209375014941),(439,139100905906228),(440,139100905775156),(444,113945612394206486153519136),(445,76169300279688057769386131),(450,108210667303197872906166304),(456,15100780677),(464,11843345687452890603540),(470,1139511871331786804),(471,68009751991578509574258824),(476,1148554809277931677),(482,824256599484973119),(489,178125984538628),(494,18740379562073483647385622),(499,1468220762757849094),(500,3763487110841554223108),(502,309520677117799676372635090966),(508,126458199482487),(509,9408879933364500881543),(510,8855400995527280353366),(511,38388006967746293205024828),(513,45036656199702146386829344),(516,4686026997956444872742),(519,1026874047126208553),(522,15053020595190753755202),(523,4685968447310246895654),(524,4686022494356817502249),(528,792344495188874540259801538589),(531,33854018585813373099032620),(533,172883881487317051625025712916627483803678),(541,17181712589),(546,9408979020803848200244),(548,38388006967746293205024816),(553,1657386791655301168),(556,60819442221795472521890746632105213990),(561,255041944258722998246069927944),(563,113812608000135),(564,126458199482470),(573,1139532216121892960),(574,8892402623948269338766),(578,963856087936049173),(579,14161658060),(592,15385147566807593812028),(594,1017935026518900883),(596,123159664599136),(608,140203907621084),(618,1153061707037728927),(621,108203214782563297027416143),(622,886463599936557923091402637390),(623,13154541620),(628,14020088513050675093573),(653,77380587539285588571701301),(681,15436906723),(682,139654150996065),(688,1139547610292166844),(689,208915598762037),(690,1441321209106374685),(703,572023680914554911),(705,62870046294216368882516103),(707,38388006967745190941876272),(711,279808000370424893023302664236),(720,4464643554372999430161),(737,307042075775538654741461844009),(738,37480722248663321169739820),(739,139104395993293),(749,125358687854692),(755,2576175541247722080362709192785980),(756,13503584177088541343790),(760,62870636662084321626095751),(763,1040455772629491847),(774,572025879400980511),(776,6789226065278165745716),(777,14093884489945752133694),(786,940927521757207830731604533268),(787,1720444882952806462),(797,138555176222816),(827,108203214796074095909134377),(830,15385575404921151725609),(836,120956816244849),(841,140202430685341),(842,1396180759362289695),(853,9445746396065931976861),(854,1720444884026638398),(855,4685968442362444513312),(856,4612194984565083021341),(879,3318039),(881,84672462872628),(889,3481873),(890,262470492037476332793191841836),(893,3449113),(895,3514649),(896,3547417),(900,139100570230836),(902,3383583),(903,3514655),(904,3547423),(908,3252519),(911,3449129),(912,572025880273510450),(914,3547433),(915,1769972931565568044),(917,1783483730447679532),(918,14499618272979467206722),(919,1819512527466643500),(920,1842030525603495980),(929,3547445),(935,3547447),(936,2287612460464636952584),(942,3547457),(946,3252549),(947,3318085),(950,3252551),(951,3318087),(952,2576128491667288936085707345477676),(956,3318097),(960,68914527665196939723743260),(961,9408979020254294057170),(969,4612235521360111583261),(977,15385147562956551528489),(981,3416421),(983,3481957),(988,3481959),(991,1121528813467394100),(996,131956429471856),(999,3481969),(1008,15385147569556372815908),(1009,139103322128532),(1013,38388006967746293204910118),(1016,38388006967746293205008422),(1030,4612235513113841639501),(1040,1333127614860394513),(1052,4464643519734020833309),(1058,1657386792527724585),(1063,4686017994052839145503),(1068,125909182161044),(1081,4464634516383526543389),(1082,314471832996706020120186093616),(1083,4686017994052033839135),(1085,38387564200851427920756767),(1088,4464643554369442545696),(1093,139652339056761),(1094,38387674840760930791579668),(1096,4685968438513214160927),(1099,7181353014),(1100,11363649242107258052628),(1101,911231467998003576728762228781),(1103,13134545706772720951337),(1107,1153060606586691772),(1109,13577366650333441073193),(1129,14698127508),(1131,1387164214124453908),(1132,51344007512732112081928407584877281324),(1155,1441220607818932253),(1156,140204713017569),(1157,262474118076966323544475885574),(1158,1950127365711798301),(1164,120958628175924),(1167,279807395833728110513388732462),(1187,1387137825308483604),(1199,1720444884563640379),(1202,963856090553565245),(1203,572025880273731646),(1204,1040432129908023431),(1211,1441184869798633501),(1213,9408979012007419551796),(1214,846777897297674292),(1216,1783483730783207455),(1219,3383639),(1220,3383607),(1221,3416445),(1223,140754603065555),(1225,1860056471401062422),(1226,16846127252),(1230,3383679),(1236,14093951028),(1237,38388006967746293205008432),(1238,1121496923536261172),(1241,572025880273862718),(1242,3121473),(1252,139654150996088),(1255,14429708423),(1260,2629943),(1263,4612172457767900258321),(1265,103366442246196),(1269,14765711508),(1271,828760199582089268),(1274,3416373),(1275,126034243279434541378641926),(1278,136354877857879),(1280,4686036006804967096351),(1281,4686035992507624718367),(1283,4685896366076239069216),(1284,3449209),(1285,4464643554369576861728),(1288,3383655),(1289,1261090910939283464),(1291,950360688727212182),(1293,140204712927420),(1296,38388006967746290587664416),(1298,4686036004052832485408),(1301,13134969053386245947428),(1303,309521886338902304169849552916),(1304,9445872508950931677236),(1306,13758603412),(1307,1441221703438303264),(1308,178125984538633),(1310,38388006981251042155921440),(1312,828762940978290711),(1316,1896106156053831718),(1317,1441214007326769193),(1318,15100780691),(1332,309519165997544756919495245870),(1338,8855400994427634491478),(1340,14765154356),(1343,37783433390988081404280864),(1349,9445872508401713160340),(1351,136353804632183),(1353,38387674687635794681921556),(1354,175933739221024),(1355,139102315061300),(1356,172882219891467661308025218158220500336679),(1359,10537312308),(1360,4686036006804967432262),(1361,9187564039927376355473),(1364,16979828869),(1365,968361341596360756),(1366,9408979024651467292724),(1369,1396185707164516383),(1373,1153060608935755995),(1375,846777896961876020),(1378,137454121574547),(1379,16980336836),(1382,118210788843667),(1388,2287643989510319243286),(1392,175930249445405),(1393,4612231013362706186300),(1394,828762946817654836),(1402,139650795937950),(1405,3121509),(1408,1468287283748200454),(1410,124826276857168574034927678),(1411,950363987329343654),(1413,314470321470415540720478142508),(1421,572025880273715260),(1422,626468994951359375908891959348),(1426,120960708747316),(1427,14429495348),(1428,1121496923536334900),(1430,9408979013657022922804),(1431,13208400238163494838351),(1432,9150670494044522881063),(1434,4464634543874539012166),(1435,10330604571072852557832),(1443,13208400242012121243686),(1444,484581366593517631974580296715522227421220),(1447,1720444884832075831),(1448,13577375657532561612848),(1450,131951059410985),(1451,1139542662422175796),(1453,1396163717401862163),(1454,14020097521899197399100),(1457,1148554809278128180),(1459,1135007172124975158),(1461,1135033560404377661),(1465,950360687451996212),(1466,14093884498192089202719),(1467,170427993604127),(1468,14093884496544566927422),(1471,31132127499066211769253910),(1474,138553766912117),(1475,1819512527466668073),(1478,945862058632498914051664822334),(1479,120960373202996),(1481,1441220602986995729),(1492,175930383761439),(1496,1139540462862303411),(1498,1117016417478754424),(1499,1441214007192395808),(1500,202326246514736),(1501,1153045214430208145),(1503,140752589545632),(1509,108203214751036998244818985),(1510,1441221703773904944),(1511,936862535100989575),(1520,7261830582517509964676751480389638),(1523,1139547611030364308),(1529,123709823770784),(1530,13134644792563942072388),(1532,14020097521898996146236),(1535,14093884496544902029359),(1538,572025877991751711),(1539,7010591510957521100935),(1541,1400652473152299037),(1548,13134604257418516668484),(1549,1441221708136013856),(1551,139104932864184),(1553,1441220604194979871),(1554,1819512527802261548),(1556,1333121018260430853),(1557,13208413752811003355174),(1558,14020097521898996146268),(1563,9298167939327006572692),(1566,15385147574504980783164),(1569,1148554809277931665),(1572,981902380337037398),(1573,140204444491960),(1577,1761415),(1580,13208364209366676987945),(1587,13208332683068297371689),(1592,38388006981251042021662752),(1594,1441221707330674705),(1595,11437445230550092947487),(1601,123709756670112),(1625,136351858475049),(1627,14093884491596093440062),(1640,15369732306),(1645,6789226075724130082855),(1647,13134604257418516668452),(1651,563012082606710825),(1653,1720444885033271351),(1655,1396180210076278806),(1677,1139548160517439645),(1680,1080994217999245484),(1686,118211392823431),(1693,175930383663135),(1696,1396185707164639254),(1698,15369691284),(1699,16980304077),(1700,1153060607593439420),(1701,175926021685277),(1702,13134644792563807584292),(1703,175930249560093),(1706,175925887426591),(1707,15369732244),(1716,1761487),(1717,7261830582517509978187550362501126),(1726,206716307161189),(1728,1657394489444892719),(1729,9150409306713055330424),(1738,172884213794315999365151217887529065201710),(1741,1657386792527716400),(1748,8523220018653901873302),(1749,126456051982423),(1750,14093884491596093382687),(1762,206716575621238),(1763,125732085710601214736392230),(1770,16979828883),(1772,14093884496544902553647),(1783,8523251546600273862791),(1794,14093884491596093415511),(1796,1396185709312139317),(1797,5192923322690090753300322530435092),(1798,77380107905922524834791536),(1800,1657386792662171693),(1808,945894393560890519292375187494),(1809,2576175536713622981926657091674158),(1812,1441220604396478512),(1814,175925887311889)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2737666 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13c43aa8c1b1615 0x28bc3d188d909d6 0x25240e98899054a 0x192c4b7866d0b22) (w 0x24442c2895506c6 0x1560d080d312ba 0x260409387651471 0xedc621886701e2)) (q (w 0x16fc4ae8e2d0216 0x1bfc3aa80b30ab6 0x1cfc3a089f50f5e 0x15440e98899024a) (w 0x68402a85911292 0x25541b1864b01a6 0x18c01a892b0b0a 0xcc001800100da))) (q (q (w 0x1b42c887808067 0xc019884700c6 0xd608c892e8067 0x1565638467001d) (w 0xd2036c4cd0039 0x740018001099a 0x15840af8548810f 0x144c03386cb0a26)) (q (w 0x21c0058be70d96 0x20a043c0030066 0x20404340b3820e 0x1f2400e8063099a) (w 0x267470240818002 0x28943a983e114d2 0xaac0d481c30086 0xd641288383071a)))) (q (q (q (w 0x1c402885828087 0x6c4021881d091a 0x25141ac8a0110c2 0x253a021cce71202) (w 0x248c4a1804302c2 0x4031859119ce 0xc34480870b0a 0x10e01980810a1a)) (q (w 0x123405d8c83001d 0x219c411809517e6 0x1462868c051c5a 0x32c41180f101bd) (w 0xee40458bbb10ce 0x1434028896f0d8a 0x1be452683910106 0x16444a4867d0eaa))) (q (q (w 0x10c4958359005e 0xc00080810a1a 0xc2cb80870066 0xe12c825e8003) (w 0x46a080eb0089 0x1242b640338e9e 0x71418d40438ad6 0xa842ff8042808b)) (q (w 0x14631880d91c52 0x18e00086470c49 0x18bc3188dd90085 0x2392040c5d90ca2) (w 0x4744924087823a 0x2de08e892e812b 0x2172019c0d50065 0x47449040bb823a))))) (q (q (q (q (w 0x35608e8926817f 0x18a06cc11d11f1 0x30a031c36104ba 0x2f32061c0010c8e) (w 0xd54000864704ae 0x2e62a880b881bf 0x182a037c51500dd 0xb9a075c5c501e6)) (q (w 0x432382c9069e 0x3ce08e892281db 0x114c0bb84d10855 0x91c1c6857f0c12) (w 0x43238d810bc2 0x2c423440f58542 0x13e027893081f3 0x134400e818d01f1))) (q (q (w 0x47449540f98002 0x42e268800081fb 0xca016c6930059 0xb1c00086470e86) (w 0x2019c307018e 0x15ec4914117823a 0xcc3f386648243 0x432789270c8e)) (q (w 0x1c6402081208067 0x30c4a380f50e56 0x1c943a1899d0f9e 0x19943f387dd0fca) (w 0x249c47c86470556 0x248a020c0010c9e 0x24ac2c686cd1c16 0x142c000864f0082)))) (q (q (q (w 0x348412040418066 0x2ac57a85810bee 0x18f450b8b07090e 0x12d44ca8aa9042a) (w 0x355c08887e30522 0x239402080cb090a 0x7428582090066 0x3e433186a309a2)) (q (w 0x408b846905c2 0x3cc2018a8a8067 0x146c0c7892b068e 0xbb436082391436) (w 0x134400e8243021a 0x3e417080331262 0x874000811708d2 0x225a019c001022e))) (q (q (w 0x133c4934041899e 0x7d41c68e2081eb 0x49a07cc6510bca 0x1b7c3528031008e) (w 0x58c03c82110086 0x18bc31882cb0102 0x6440768839076e 0x6841b28565057e)) (q (w 0x1c043ae80d306ae 0x48c50887e70e86 0x191c33287dd133a 0x136a018c0010ca2) (w 0x2d3c14386ad0c56 0xf9a023c3890246 0x1dbc0218be10bc6 0x20639387170e5e)))))) (q (q (q (q (q (w 0x137429a876d0f35 0x18ac339856b08ae 0xe3435486ad0afe 0x267450885e502c6) (w 0x194432386650fba 0x235c04040ed8002 0x11c19683fc8103 0x1d741838e0901be)) (q (w 0x28443f387430e9e 0x191c33287dd133a 0x202023c0010ca2 0x28443f387430186) (w 0x194432386650fba 0x35aa040c5510002 0x1c5c3b584871602 0x32c18e87e3146a))) (q (q (w 0xfc0c489230102 0x20ec6ea83910106 0x19943ee8a110062 0x11c07a86510c8e) (w 0x426780010952 0xc426780ec8063 0xcc08581170002 0x11e2c6892a8063)) (q (w 0x2c447c4081899e 0x426788fd01bf 0x18c4032823a81db 0xd5c0d082bf06be) (w 0x1f9c3a1870101a6 0x191c33287dd1422 0x3aa032c0010ca2 0x17645a886090862)))) (q (q (q (w 0x2062ed80810556 0x49c1168a410775 0x20403581a90552 0x251c061872f0ef2) (w 0x1d0c39287010eba 0x3e402087e50f9e 0x16c3ee8a11133a 0x1f9c3a7819903a2)) (q (w 0x432886470cca 0x2040658d568103 0x19404485130bb6 0x1f9c3a781990082) (w 0x1f74508899d01f2 0x194407686470cca 0x10600081d10952 0x10d44fb85c303dd))) (q (q (w 0x227c11580cf19be 0x1c94076804103a6 0x1f7c3d587e70e86 0x1f74508899d01f2) (w 0x432886470cca 0x3b433180310412 0xc600080330216 0x24c412186c1042d)) (q (w 0x47425484cf08f6 0xc608580310002 0x24fc00080b10439 0x20ea018c0310216) (w 0x1d0c0314033823a 0x1063ef898b0fce 0x3a00dc01b1249 0x2fcc4ca8487003e))))) (q (q (q (q (w 0x306200fc50d0522 0x2392031c4e90b7e 0x14417340658162 0x191c0b280c30082) (w 0x1f9c3a1875d06b2 0x262c2b187dd1422 0x7a028c0010fbe 0x133c000401f8362)) (q (w 0x14b429980388103 0x1d542d182191316 0x65c5d4860d071e 0x193c06983590c8e) (w 0x2172061c66d0002 0x32c0588485003e 0x20406f80c3019f 0x2b8a061c0310216))) (q (q (w 0x3cc1e884c114ea 0x14344988d57096a 0x40618033023a 0x32c040803106b2) (w 0x30e085801d01a6 0x14cc4c580df0071 0x22343aa85a30a5a 0x43238ba90c1a)) (q (w 0x27c368403986b2 0x20ec42e81b1002e 0x1a8c34286630162 0x201cc0010072) (w 0x63400d40d38322 0x432381a11526 0x42c01c80d306b2 0x6e01880c30102)))) (q (q (q (w 0x13c43ee83830399 0x199450580b909d6 0x193c1ac86471636 0x248a05cc66d0002) (w 0x2c400d80b90312 0x684549889701be 0x4323810b0072 0x20401883590186)) (q (w 0x14200dc10b003a 0x2541fc86650686 0x191c04f892b031a 0x2c4061803106b2) (w 0x6c000810b017e 0x18c402140398102 0x28442c782e700a3 0x13c413d83810e86))) (q (q (w 0x1f9c3ee804109d6 0x199408781e31102 0x24ac0c6809507f2 0x2c401c80ff013e) (w 0x30c01883590c8e 0x20405f80d901aa 0xe60d080010216 0x284417385ff00a1)) (q (w 0xa841c0874302ca 0x1f9c3ef87dd0082 0xfe433288811416 0x27c495818d012a) (w 0xb442e819704fa 0xd6432380b11262 0xe4019800101aa 0x204061801b017e))))))) (q (q (q (q (q (q (w 0x6e01880010216 0xaac440818f002d 0x248c2c6892b0da2 0x191c3318359041e) (w 0x432786a30d0a 0x1d400d80310162 0x3a01cc0810002 0x13541d3843b055a)) (q (w 0x60c40c40418d8e 0x14624580b11262 0x83c040c58107f1 0x3f408e858d01e6) (w 0x2e600d80310002 0x2b840d083a11071 0xb41ac82ab1076 0x2ec323804f023a))) (q (q (w 0xe401880cf0002 0xfe2016c01b0172 0x339c44080f30af6 0x191c1ac81970556) (w 0x6c018811d0002 0x1d401680b90002 0x600084cf0002 0x5446968acd0105)) (q (w 0x12c4281806f07b2 0x6e6a3849b13d6 0xb600083711a35 0xc0a018c4cf016d) (w 0x2a7c1b88a970c7e 0x265401640398002 0x15ec234402d8a32 0x1d5c4ce8a090286)))) (q (q (q (w 0x11c1558a370ea6 0x32cc384883b0342 0x4743318189060e 0x1be0008031099e) (w 0x16cc03e846d0a89 0x286c3608909068e 0x20ec0d0806f1262 0x198c1838cb30e12)) (q (w 0x248402382ab08f6 0x47401884cf09a2 0x355a037c0010312 0xf1205cc001153e) (w 0x1d7420681a5009a 0x1543e983ef1032 0x172c02e8b511892 0x38c58e80830b66))) (q (q (w 0x355c668809d09be 0x11c15583d70076 0x6da01dc00105a6 0x172c09d810d00aa) (w 0x38c58e89310106 0x355c668803b09be 0x11a405c883b07ae 0x11ec037805b0af6)) (q (w 0x62408e84d11242 0xf40008031099e 0xb2018c5910002 0x1062016c001153e) (w 0x2c4495403b8bb2 0x1566058b76808f 0xcc05f8a9f003d 0x20f202dc0010176))))) (q (q (q (q (w 0x46a280b1153e 0x454f885880bb 0x17441d406f80ea 0x199448687e680bb) (w 0x11c02e80950ca2 0x190c26880750b1a 0x1bc0c4857b0062 0xc6000803d099e)) (q (w 0x2e3c55581330461 0xc201ec0010936 0x14345c740318b22 0x2ac42e405d8002) (w 0x28841be838f02ea 0x442c289251262 0x7e4204406f8002 0x20a01dc5d90076))) (q (q (w 0xbf203bc07100ee 0x418040b98002 0x33e00082fe8187 0xc12069c0010605) (w 0x454f40df8002 0x36e00080da81d7 0x38a076c00105ed 0x408440e38002)) (q (w 0x3e600082d281eb 0xdba07fc00105f5 0x44bd41098002 0x436000897c8217) (w 0x1842087c00102e9 0x44d641178002 0x48e00083368243 0x2b2092c00113dd)))) (q (q (q (w 0x405e40ad8002 0x4c6000813e817b 0xb42099c0011559 0x44d441378002) (w 0x4fe000840e8277 0x45209ec0010279 0x455f41158002 0x52e0008b248287)) (q (w 0x2c9a0a6c0010dc5 0x459441518002 0x57e0008a3082bb 0x11120b0c0010759) (w 0x40ad41638002 0x596000823282b7 0x1efa0b3c0010469 0x45ab416b8002))) (q (q (w 0x5de0008a7882eb 0x2d8a0c1c00113c5 0x457241858002 0x62e0008b728313) (w 0x35a0c8c0010e11 0x459640d78002 0x65600083268327 0x3720ccc0011231)) (q (w 0x40ed40dd8002 0x68e0008274833f 0xaa0d2c00103c9 0x40de402b8002) (w 0x460008010834f 0x61a0d4c001037d 0x400c41878002 0x32600080c88033)))))) (q (q (q (q (q (w 0x2dd2000c0010205 0xd6c21340fb81f6 0x179c4b389b3069a 0x2ea44ec8c768207) (w 0x37404141ad8712 0x1aac5df800e81bb 0x1f3c00141bd8362 0x3940fe82870e96)) (q (w 0x32dc31785330d2a 0x65c1c4865b16f2 0xe2ec80ef0282 0x24b20dfc63b12e1) (w 0x89c08d41c184d6 0x6f613181bc8237 0x1c820e3c2ab1a75 0x7da002c005026e))) (q (q (w 0x196c47941378496 0x27c4b541cd8c9e 0x74018813f00ea 0x5444e7808283a3) (w 0xf60a8803c83a7 0x6e00d80db03a5 0x25c433686490f25 0x252c01e801b1092)) (q (w 0x1d4496401b8062 0x60c0a18082807b 0x36c07180828287 0x38c0d380c283a7) (w 0x784056814283ab 0x640aa8321038a 0x6220ebc1a901f2 0x75404180db020a)))) (q (q (q (w 0x32607c81a90192 0xcd40bd845b0409 0x504403874f0e22 0x17642a88cb710f6) (w 0xe244a5896112ae 0x4fc0e6818d0062 0x35540d58a37054e 0x3bc29489930ea6)) (q (w 0x6c018886911e6 0x74403a88f30712 0x32200dc01d007a 0x6c00e8031027e) (w 0x69c06f401b807a 0xf60c1808301c6 0x74a06bc0d701b9 0x2ac08b831f03c2))) (q (q (w 0x6a055c0f903aa 0x16fc179401b805e 0xb540d68417140e 0x19b4324835d14fe) (w 0x6a06ec1f90712 0x6e00e8031027e 0xc8206fc3ef0105 0x38e0d481c50746)) (q (w 0x4160d481e1180d 0x7140f080ad0079 0x17240f641178352 0xc4554802d0072) (w 0x19d41a58218805b 0x60e09281ec8073 0x252a00dc06d0035 0x36520c4c0310bb6))))) (q (q (q (q (w 0x2c400d41a789e2 0x6b601889230357 0x7a0e2c5971295 0x2cc071401f81d6) (w 0x3e40ea813d05b2 0x71426781ac8167 0x18a071c0311292 0x40c37a80638c8a)) (q (w 0x259c5ff845d0a5a 0x1eac1c788771366 0x1d7460d87dd133a 0x1f7c4c580c50fce) (w 0x19b432786450cca 0xb34106410381c6 0x5c40d7830d00c6 0x1eac3f3874f0206))) (q (q (w 0x19b43ef898b018a 0x1f744ce8ceb0712 0x193c07186450cca 0x2ffc002872a80c7) (w 0x65c2bf8c230206 0x1f744ce87e70eba 0x19943ef898b018a 0x38c336864f0c8a)) (q (w 0x6c196892e800b 0x352a081c3070356 0x1d7400f883b12ca 0x199403187e710ba) (w 0x38c322864f0036 0x40c1c4892711f2 0x74c08840638356 0x24bc02b801a8207)))) (q (q (q (w 0x7c00d41118356 0x444493800510ba 0x2492002c1ab00c6 0x13c427580610b02) (w 0x1441d89651636 0x28444ce8c1b018a 0x1f7c3ee875d1316 0x191432786650fce)) (q (w 0x4449388f901c6 0x444336806311ca 0x11c00d40058356 0x2e2002c00500c3) (w 0x464496406383da 0x6c29c81bf0356 0x6e449640b9800a 0x2a8a062c0050356))) (q (q (w 0x2dfc15488190a1a 0x24b400d8197018a 0xe5c00281ab0382 0x6ac42e88e50622) (w 0x1b3c24581bc818b 0x14496816b018a 0x372062c01b0356 0x6e400d85390342)) (q (w 0x38c05c80c51076 0x23940e0892711f2 0x6c002892d02d6 0x82002c0610356) (w 0x133c002402186ba 0x29fc0d3821880c3 0x14c1ae822118e2 0x258400286591092)))))))) (q (q (q (q (q (q (q (w 0x19243368389122a 0x360c0eb40b981c6 0x33c0758848818b 0x53206ec34706ba) (w 0x74c041812506f6 0x7b201ec1d5007a 0x5b400080d304da 0x3ea000c03101d6)) (q (w 0x25c41c488691662 0x14479809f00ae 0xf72088c0610036 0xe2402980b9053a) (w 0x15c4b88111003e 0x23cc07b809f0036 0x205cc00500c2 0x6d400041118c7e))) (q (q (w 0x30140ac8347104a 0x6c016850d12e2 0x23403b85f0805b 0x5dc00481b7056a) (w 0x40c2a7816502be 0x122c366850b0b8e 0x2401089708013 0x21a400d802d1092)) (q (w 0xc40c180c28013 0x27c0048004805b 0x2605c80f900c2 0xaa4053814f024d) (w 0x1dfc412847500d6 0x1cb437d86f30366 0x139c3ab87590a8e 0x14bc29584bd0b7e)))) (q (q (q (w 0x86453f8a3d076e 0x258432c801b0a72 0x19243368005122a 0x292046c35d01c6) (w 0x1dc4353845508be 0x1a3c27584f1082a 0x1d644ce898b0de6 0xaa45c987530eaa)) (q (w 0xd74336865900d6 0x1d7421040a58e62 0x26416d87f91b06 0x80c2738bb516ba) (w 0xe0c05288250366 0xa94046837d071a 0x25c4336864906ba 0x122c00f884900ae))) (q (q (w 0x258404f800501c6 0x6c0048011122a 0x262cb80b900c2 0x14030c4cf12d5) (w 0x229c706408d8012 0x2aec0768d49095a 0x1b2c60f8be70a16 0xc4004801b011a)) (q (w 0x1d4c6a788468133 0xc244338989003e 0x16144aa81f901f6 0x23400d80990016) (w 0xe24002800901ee 0x232052c08d005e 0x3ac06740a7805e 0x841a388470173))))) (q (q (q (q (w 0x2640058005180a 0x23c40ca80f90036 0x860468009014a 0x5dc2b78cdb0105) (w 0x139c25d8a110332 0xedc51e82190ea6 0x16144aa85510cb2 0x3e407186490cda)) (q (w 0x211c1ae8011032a 0x140108867003e 0x2c00480a511e2 0x16046801b0132) (w 0x45418d81370285 0x30e0ca80f90b0a 0x7c061837d0009 0x6c04c802110ce))) (q (q (w 0x2405288f1011a 0x2601d8005814e 0x8601888e91286 0xaac0048b6b0b0d) (w 0x257c0214009800a 0x17642a883851136 0x267450887df0f56 0x35f43f287cf0fba)) (q (w 0x40a01dc0050c9e 0xa9c19a80a3007e 0x3bc55980030542 0x249c0cb884f10ee) (w 0x1f9c3a7801b125e 0x196c33287dd133a 0x248c01a892d0c8a 0xe01880050356)))) (q (q (q (w 0x2440d08a950169 0x1234081801f0112 0x1d74001885d0366 0x199440c87e700f6) (w 0x24bc49686450b42 0x248c002801b006a 0xc41c4865b0356 0x139c5dd89648007)) (q (w 0x16840a381491032 0x6c351892d0da2 0x1a141c4865b0bfa 0x1400185b50c92) (w 0x10e01881ab1246 0xa9c1a684510409 0x7fc22483ff0142 0x24942ec85511542))) (q (q (w 0x19b42da80430b0a 0x249c49180050006 0xe01883890356 0x9cc0428bb100c5) (w 0x1dc0d180830b06 0x17f42898161091a 0xc400d81b3000a 0x211426b80968087)) (q (w 0x16d44b380e1185a 0x68441d8043125e 0x1f3c5258a37068e 0x1f7c3f2875d1316) (w 0x32cc40c885d0fce 0x19142d0857f0cca 0xa6449281c10b0a 0x196c1c480030556)))))) (q (q (q (q (q (w 0x1400d853911ca 0x6ac493892311f2 0x63449240038062 0x19943f3875d0076) (w 0xd4496864f0c8a 0xc1c0d589271246 0xee01880030022 0x5241a380b912c9)) (q (w 0x192400181a901f2 0x248c002803b0b6a 0xcba021c0310356 0x29fc224834d06b6) (w 0x2d1c0f8831b06fa 0x195c2ec855103fe 0x19242da80430382 0x140d4803b0cda))) (q (q (w 0xc1c0d589271246 0xc4001801101f2 0x1e43b784dc8077 0x2cd4304889b08a2) (w 0x1eac49385d90aa2 0x1f3c3ee8a110fbe 0x1f9c3ae83bb0fca 0x24b4322864f0cca)) (q (w 0xaac0d58923006a 0xc00880050076 0x37bc08140438062 0x15fc42e8043124a) (w 0x1f9c3ae83bb06fa 0x193c00886450cca 0xaac4978035125a 0x6c00180f9000a)))) (q (q (q (w 0xc401d81ab1246 0x139c0d88000806b 0x51c42e834712ca 0x6c327857f1102) (w 0x16d4001801101f2 0xaac0d589230c92 0xc401a80050076 0x26ac1a381228003)) (q (w 0x449681c100de 0xc01d82ab006a 0x1435181ab1246 0x177c30940018062) (w 0x2001c001000a 0x16140104035899e 0xbc01880351296 0x8601880351296))) (q (q (w 0x201c047871105dd 0x44c2988dad00be 0x425b800510d2 0xeba01dc03511e6) (w 0xa6c4128091091a 0x12ec3a986af18ea 0xd4000801b160a 0xec00285d90712)) (q (w 0x5042b581f107be 0x19642ec8551082e 0x14c07b83890042 0x40c00285fd02ea) (w 0x6c01a800111e6 0x1cc0c689570062 0xd40d2803b8206 0x307c01d40438036))))) (q (q (q (q (w 0xee01a801b0086 0x156c3bf8029000d 0x1eac23b8b5b17ea 0x1ffc157880d0e9e) (w 0x2d3c22480a1100e 0x19b400d85390712 0x176401385b50c92 0x1455083e50aa2)) (q (w 0x4c0e440078002 0xd400085fd0036 0x21a2009c0eb000a 0xd400d8013003e) (w 0x14c1ae8a7e8027 0x23cc1c480131092 0x192433681a50027 0xd401d81bf0b6a))) (q (q (w 0x84002801b0a72 0x19243368012804f 0xd401d81bf0b6a 0x84002801b0a72) (w 0x353457d8bf88027 0xf4406781cb068e 0x17425a863f0316 0x6c002850d01d6)) (q (w 0x2dac0d083ec8087 0xe2407b80071082 0x6fc2da80010cb2 0x1400d8539006a) (w 0x2a8454c83fe800f 0x23b447587f11356 0x1614021800716ce 0xec0df80270026)))) (q (q (q (w 0x4002801b0a72 0x1e01080c7006a 0x32cc009c6cb00cd 0x6c28580050bfa) (w 0x545a440278062 0x14ac6148631059a 0x1c7c67782490006 0x26244ce89930f56)) (q (w 0x1d4c3aa875703e6 0xe2407b8a3715b2 0x6444b088f300a6 0x432c8027183e) (w 0x8400d80c7006a 0xe00280070556 0x1741a381b10221 0x242c388630a1a))) (q (q (w 0x6fc00282ab0532 0x6c2c28539006a 0x19dc2748e228013 0x21d406089ab03ba) (w 0x23ac2ec855103fe 0x19642c2800911da 0x16d4324866d018e 0xc0df81c90042)) (q (w 0x141558539006a 0x2600d80070002 0xd7400ac01f1091 0x2447988690b0e) (w 0xaac00181bf0392 0x6c29c8021000e 0xe01a8001000a 0xa0448f8e110091))))))) (q (q (q (q (q (q (w 0x5e40bd812f025a 0x200c1f087110f9e 0x36b443d819d100e 0xc1c00289570bb2) (w 0x444a5891512c2 0xe3c29881911092 0x754062886901e2 0x6fc00181a901f2)) (q (w 0x401a801b0a72 0x81a003c18d0062 0xc400280070bfa 0x4ac1f484c28013) (w 0x1c7c0bc86271852 0x1d5c3868987133a 0x22440e385df0ea6 0x1964298838f01e2))) (q (q (w 0xaac00180110002 0x2cdc01c4021800a 0x34c6c080cb1216 0x208434f81cb0b66) (w 0x1c7c37d87cf171a 0x1d5c3ac8751133a 0xeec12a806b0ea6 0xdf40aa8825015a)) (q (w 0x41c6f789691b52 0x8541fa80210056 0x212401f80090ad2 0x19642fe81750206) (w 0x252c4b080f9060e 0x6fc28580030022 0xd415580010a72 0xc400280070036)))) (q (q (q (w 0x4141be83fe800f 0x360c0c6803d12ae 0x37418988690166 0xd44a58001000a) (w 0x3e40ea80070d0a 0x2601880030352 0x400282ab0391 0x2fe2010c009000e)) (q (w 0x252c1ae8907136a 0x240028007006a 0x8443480150062 0x6fa003c01b006a) (w 0xd400d8539183e 0x260018007032a 0x48200ac02f000d 0x2edc06b87571492))) (q (q (w 0x20c09183470496 0x7dc3f588610202 0x43c08a831b03e2 0x161407c8a2106fa) (w 0x280c3428007032a 0x400a80050556 0xc400180110012 0x2dac1be8a7e8003)) (q (w 0x1a140ca80430186 0xc00880150cda 0x44a185b50c92 0x2400280070b0a) (w 0x133c07940018062 0x30aa001c0311296 0x13a002c00108b2 0x35541a380751436))))) (q (q (q (q (w 0x405b80870176 0x142c0c94007899e 0x2dc08e893100ea 0x2626780010062) (w 0x25cc496813312e1 0x5626680010012 0x5cc03f819b036d 0x3b4039878303be)) (q (w 0x5c085815b01fe 0x22c3608103048a 0x5449e850b1436 0x244b88973013e) (w 0x3f2004c0010062 0x121c1e881bb17ea 0x3ac02e84b50522 0x405889310a1a))) (q (q (w 0x10cc01483d2802b 0x16d45fa8cdf033e 0x30943b3809f01fa 0x2b846a5837904b6) (w 0x5401989650342 0x35432485510162 0x1f7c3d587e70eba 0x15a407380091afa)) (q (w 0x134405f80870006 0x6e118814a802b 0x12bc61b80f50949 0x6c62981d30106) (w 0x2c40a8849b1ad2 0xfb200dc92d0d0a 0x6a010c5c106b6 0x5400485690aa6)))) (q (q (q (w 0x6e26780158062 0x9e4b585b507d9 0xae075809f0115 0x2bc1c3809f004d) (w 0xac424835d10d2 0x8a013c00112e6 0x12842398b2f09d6 0x1f44ef8a110fc2)) (q (w 0x70c15787530eaa 0x8e2da835d0aa2 0x8c412848d00b1 0x25ac04581d300e6) (w 0x21240138053013e 0x24001806d0056 0x25cc4b0856913fa 0x5400d88f301ee))) (q (q (w 0x4c456240038002 0x9418d40098106 0x2dc4988019022e 0x133c00081a901f2) (w 0x11200ac0030192 0x660d480f9074a 0x784004c1d30011 0xcc0f1837d0636)) (q (w 0x2ac05d8019027a 0x19442b485531262 0x3e40d481d50192 0x5426780310002) (w 0x3408640158006 0xc6c0268025030e 0x4f400481e1063e 0x640d480f903aa)))))) (q (q (q (q (q (w 0x154c001801512e6 0xe01880010ad2 0x133c001818d0129 0x2400182288013) (w 0x15544b74003805e 0x2f3c5da40098002 0x4a4001400d8a82 0x32cc31f802c802b)) (q (w 0xc075805d0722 0x4058888a8033 0x244a0896f1392 0xc409f40098002) (w 0x24f200dc06d0006 0x8e03a801b0566 0x2172002c3850009 0x220443982a900a2))) (q (q (w 0x20ec32280b706ba 0x194496832d1246 0xc00080b1151e 0x63c26780258062) (w 0x165c00c86c7002e 0x1a40688126804f 0x843ab81570df6 0xe1c4bb805501ca)) (q (w 0x1c9a010c00306ba 0x17a40bc87c1025a 0x2f2c62c8c670976 0x1d2c3a687b90e1e) (w 0xa742c0895718ee 0x3dc4a589610546 0xc40018001070e 0x262463b804a8057)))) (q (q (q (w 0xe1c01583b30ea6 0x1b1c00b818f10d2 0x212402b897106ba 0x37a015c0030b2e) (w 0x263c23e814d0276 0x17bc0bf818102fa 0x165c2608bb5055a 0x23cc01586c7002e)) (q (w 0x640c78025004e 0x1b1c2cb8017151e 0x6601180b10012 0xf7c1128a2b0819) (w 0x1d4c5e581270766 0x26243d587b90dfe 0x1c46e3874b0e9a 0x219c0db838716ee))) (q (q (w 0x7e44a4855101ee 0x960188003031e 0x2d54411806b08c5 0x310c01240278006) (w 0x2c324835d004e 0x2744238a1b031e 0x74c0768955002e 0x1b1404d80cb01d6)) (q (w 0x25ac04585851896 0x23c402380a9099e 0x2c400480191292 0x284a00cc0310046) (w 0x7ec1118323019a 0x24943e0800503e2 0x1c0450885810e4e 0xe041518b870eba))))) (q (q (q (q (w 0x1f9c3ee837d0716 0x3e433281e31102 0xc1c44b80d90022 0x20401880031246) (w 0x2dc4b2883b10ba 0x2c42678031170a 0x6402080e902c6 0x34a002c0090046)) (q (w 0x17bc30c826f04e2 0x130411f8bb5056e 0x122c363818501f2 0x9e25584c0804b) (w 0x1c4013800d0981 0x6dc002802503a6 0x1b1c00b80e90082 0x8c0048019030a))) (q (q (w 0x140308046800b 0x8c0048019030a 0x261428134800b 0x2da006c01b0039) (w 0x6600089311436 0x6844408347099e 0x1d74003801f0112 0x6243228d7d0fce)) (q (w 0x17a003c0b1151e 0x84c04983f500ee 0x59c10381b70226 0x19e406d801702e6) (w 0x1e0c28582450206 0x25cc0df808b0d82 0xc400180b10a72 0xaac2fe80070002)))) (q (q (q (w 0x142c00940078006 0xc42fe80070016 0x81c2fa8152800f 0x643608109015a) (w 0xc0588931016e 0x17f426780010062 0x4e0068005000e 0x1b0450d80ed0179)) (q (w 0x14e44b981bf0116 0x1c2fe80130002 0x307a009c005001a 0x1c009800b032a) (w 0x16a003c00d000a 0x1415580650272 0x241c26780030a72 0x146e287e70eba))) (q (q (w 0x366c0a2400b8006 0x12843f087cf0052 0x13ac27887550eb2 0x21241ae86b1120e) (w 0x252c04585b501d6 0x2c4b9801392c2 0x1c15585fd151e 0xc00680b1000a)) (q (w 0x20ea005c0010062 0x248c0b4816f01d6 0x2c42fe89310382 0x401880030cc6) (w 0x46c00f886c8033 0x256c0b781f9109a 0x4063894f11ee 0x202200dc0310006))))))))) (q (q (q (q (w 0x54035882b1886 0x1614420883508c6 0x844a1401d8006 0x5601880f1002a) (w 0x31c474816f11d5 0x207200fc0310006 0x8601888611886 0x366c1f681cf0011)) (q (w 0x16d40b787e11156 0x54093806b0042 0x2ee400f80f70442 0x1d5c3ac86fb0f9e) (w 0x741ae89070eaa 0x5c06580eb031e 0x36ac00d86c502d2 0x31c00585850032))) (q (q (w 0x1c00682ab0bfa 0x260018001000a 0x2c449884cf12e5 0x47c492400b8002) (w 0x18f400783d107f6 0x234c51a84b50d12 0x248c075850d00ba 0x30f2007c0310162)) (q (w 0x241c44087550c46 0x16d4007883b12ca 0xaac49689230c86 0xc008800b0162) (w 0x133c009400f8062 0xaac2fe800b001e 0x240028007001a 0x2132005c0310006)))) (q (w 0x253c01b816f02ba 0x16140c2895b123a 0x1c00680090016 0xc40018001000a) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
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
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2737666 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3883,(R u1 Z5 1),(R u1 Z5 1)⟩,Z957,(R u100 Z1848 100),Z2869⟩,⟨⟨Z284,Z3992,Z284,Z284⟩,(R u21 Z1141 21),Z2047,(R u121 Z3144 121)⟩,⟨⟨Z550,Z4087,Z550,Z550⟩,(R Z1338 u122 122),Z2359,Z3439⟩,⟨Z758,(R u32 Z1556 32),(R u116 (R u100 Z2679 100) 116),Z3694⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3913,(R u1 Z39 1),(R u1 Z39 1)⟩,Z992,(R u101 Z1895 101),(R u57 Z2918 57)⟩,⟨⟨(R Z352 u69 69),Z4012,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u32 Z1191 32),(R u121 Z2102 121),(R Z3210 u122 122)⟩,⟨⟨(R u44 (R u12 Z578 12) 44),Z4124,(R u44 (R u12 Z578 12) 44),(R u44 (R u12 Z578 12) 44)⟩,(R Z1392 u123 123),Z2388,Z3512⟩,⟨(R u32 (R u12 Z789 12) 32),Z1595,Z2700,Z3759⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3954,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1060 85),(R u101 Z1936 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u65 Z443 65),Z4031,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1233 u96 96),Z2185,Z3293⟩,⟨⟨(R Z665 u69 69),Z4140,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u85 Z1487 85),Z2476,Z3569⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 (R u1 Z1666 1) 37),Z2771,Z3820⟩⟩,⟨⟨⟨Z141,Z3973,Z141,Z141⟩,(R u21 Z1086 21),(R u101 Z1985 101),(R u57 Z3015 57)⟩,⟨⟨(R u106 Z504 106),Z4051,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1305,(R u101 Z2320 101),Z3327⟩,⟨⟨Z710,Z4156,Z710,Z710⟩,Z1518,(R u116 Z2579 116),Z3632⟩,⟨Z923,Z1782,Z2815,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3896,(R u65 Z19 65),(R u65 Z19 65)⟩,Z968,(R u116 (R u100 Z1860 100) 116),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z291,Z4000,Z291,Z291⟩,(R u85 Z1156 85),Z2052,Z3178⟩,⟨⟨Z556,Z4091,Z556,Z556⟩,(R Z1362 u28 28),(R u106 Z2366 106),Z3456⟩,⟨(R Z773 u111 111),(R u32 Z1560 32),(R u116 (R u100 Z2683 100) 116),Z3724⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3917,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1011 u28 28) u52 52),(R u101 (R Z1904 u69 69) 101),(R u57 Z2922 57)⟩,⟨⟨Z392,Z4016,Z392,Z392⟩,(R u32 Z1199 32),(R u106 Z2152 106),(R Z3233 u64 64)⟩,⟨⟨Z618,Z4128,Z618,Z618⟩,Z1429,Z2392,Z3519⟩,⟨(R u32 (R u12 Z794 12) 32),Z1599,(R u37 (R u21 Z2720 21) 37),Z3775⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3958,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1065 85),(R u101 Z1940 101),(R u57 Z2951 57)⟩,⟨⟨Z455,Z4036,Z455,Z455⟩,(R u57 Z1242 57),(R (R Z2220 u108 108) u123 123),Z3301⟩,⟨⟨(R Z670 u69 69),Z4144,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u32 Z1501 32),(R (R Z2484 u108 108) u111 111),Z3575⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 (R u65 Z1692 65) 101),Z2794,Z3826⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3978,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u85 Z1105 85),(R u101 Z2000 101),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨(R u12 Z513 12),Z4057,(R u12 Z513 12),(R u12 Z513 12)⟩,(R Z1312 u28 28),Z2332,Z3339⟩,⟨⟨Z720,Z4161,Z720,Z720⟩,Z1533,Z2594,Z3641⟩,⟨Z929,(R Z1788 u36 36),Z2830,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3900,(R u65 Z25 65),(R u65 Z25 65)⟩,Z980,(R u37 Z1875 37),(R u116 Z2896 116)⟩,⟨⟨Z331,Z4004,Z331,Z331⟩,(R u85 Z1166 85),Z2057,(R Z3182 u64 64)⟩,⟨⟨(R Z560 u76 76),Z4095,(R Z560 u76 76),(R Z560 u76 76)⟩,(R Z1366 u28 28),Z2370,Z3467⟩,⟨(R u12 Z778 12),Z1566,(R u116 (R u100 Z2687 100) 116),Z3743⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3943,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u116 Z1019 116),(R u37 Z1908 37),(R u57 Z2927 57)⟩,⟨⟨Z402,Z4021,Z402,Z402⟩,Z1205,(R (R (R u106 Z2167 106) u108 108) u122 122),Z3241⟩,⟨⟨(R Z643 u5 5),Z4132,(R Z643 u5 5),(R Z643 u5 5)⟩,(R (R Z1446 u76 76) u96 96),Z2401,Z3525⟩,⟨Z807,(R u32 Z1609 32),(R u101 (R u85 Z2746 85) 101),Z3783⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3962,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1073 85),(R u37 Z1959 37),(R u57 Z3001 57)⟩,⟨⟨(R u12 Z470 12),Z4042,(R u12 Z470 12),(R u12 Z470 12)⟩,Z1256,(R u44 (R u12 Z2242 12) 44),(R Z3312 u96 96)⟩,⟨⟨Z694,Z4148,Z694,Z694⟩,Z1507,(R u57 Z2490 57),Z3610⟩,⟨Z897,Z1712,Z2800,Z3830⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3982,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1111 85),Z2025,(R u57 Z3112 57)⟩,⟨⟨(R u12 Z519 12),Z4061,(R u12 Z519 12),(R u12 Z519 12)⟩,Z1317,Z2349,Z3378⟩,⟨⟨Z731,Z4165,Z731,Z731⟩,Z1545,(R Z2619 u52 52),Z3651⟩,⟨Z936,(R u100 Z1799 100),Z2841,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3908,(R u65 Z32 65),(R u65 Z32 65)⟩,Z984,(R u101 Z1890 101),Z2909⟩,⟨⟨Z335,Z4008,Z335,Z335⟩,(R u85 Z1171 85),(R Z2086 u42 42),(R Z3205 u122 122)⟩,⟨⟨(R u12 Z570 12),Z4099,(R u12 Z570 12),(R u12 Z570 12)⟩,Z1384,(R u106 Z2374 106),Z3501⟩,⟨(R u12 Z784 12),Z1573,(R u116 Z2691 116),Z3752⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3948,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u116 Z1035 116),(R u37 Z1913 37),(R u121 Z2940 121)⟩,⟨⟨(R u1 Z408 1),Z4027,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1227,(R u44 Z2172 44),(R (R Z3262 u111 111) u123 123)⟩,⟨⟨Z648,Z4136,Z648,Z648⟩,(R u21 Z1462 21),Z2435,Z3563⟩,⟨Z830,(R (R u32 Z1630 32) u64 64),Z2766,Z3789⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3967,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1078 21),(R u37 Z1970 37),(R u57 Z3011 57)⟩,⟨⟨(R u106 Z492 106),Z4046,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u121 Z1277 121),(R u37 Z2281 37),Z3321⟩,⟨⟨Z703,Z4152,Z703,Z703⟩,(R u32 Z1513 32),(R Z2562 u52 52),Z3617⟩,⟨Z903,(R u106 (R u100 Z1753 100) 106),Z2811,Z3841⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3986,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u21 Z1130 21),(R u100 Z2042 100),(R u121 Z3132 121)⟩,⟨⟨Z528,Z4083,Z528,Z528⟩,Z1328,(R Z2354 u42 42),Z3433⟩,⟨Z747,(R Z1550 u96 96),(R u116 Z2675 116),Z3666⟩,⟨Z945,Z1809,Z2852,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3884,(R u1 Z15 1),(R u1 Z15 1)⟩,Z959,(R u116 (R u100 Z1850 100) 116),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z285,Z3997,Z285,Z285⟩,(R u21 Z1142 21),(R u100 Z2048 100),Z3155⟩,⟨⟨Z551,Z4088,Z551,Z551⟩,(R Z1339 u122 122),(R u106 Z2361 106),Z3446⟩,⟨Z762,(R u32 Z1557 32),(R u116 Z2680 116),Z3701⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3914,(R u1 Z42 1),(R u1 Z42 1)⟩,Z995,(R u101 Z1896 101),(R u57 Z2919 57)⟩,⟨⟨Z353,Z4013,Z353,Z353⟩,(R u32 Z1193 32),(R u121 Z2106 121),Z3211⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z4125,(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,(R Z1393 u123 123),Z2389,Z3514⟩,⟨(R u12 Z790 12),Z1596,(R u37 (R u21 Z2710 21) 37),Z3761⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3955,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1061 85),(R u101 Z1937 101),(R u57 Z2947 57)⟩,⟨⟨(R u65 Z446 65),Z4032,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1234 u96 96),Z2196,Z3295⟩,⟨⟨(R Z666 u69 69),Z4141,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u85 Z1488 85),Z2477,Z3570⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 (R u1 Z1672 1) 37),Z2777,Z3821⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3974,(R u12 Z146 12),(R u12 Z146 12)⟩,Z1102,(R u101 Z1987 101),Z3052⟩,⟨⟨(R u106 Z505 106),Z4052,(R u106 Z505 106),(R u106 Z505 106)⟩,(R Z1309 u28 28),(R u101 Z2322 101),Z3328⟩,⟨⟨Z715,Z4157,Z715,Z715⟩,Z1519,(R u116 Z2580 116),Z3633⟩,⟨Z924,Z1783,Z2823,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3897,(R u65 Z21 65),(R u65 Z21 65)⟩,Z970,(R u116 (R u100 Z1863 100) 116),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R Z295 u69 69),Z4001,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u85 Z1157 85),(R u100 Z2054 100),(R Z3179 u64 64)⟩,⟨⟨Z557,Z4092,Z557,Z557⟩,(R Z1363 u28 28),(R u106 Z2367 106),Z3458⟩,⟨(R Z774 u111 111),(R u32 Z1561 32),(R u116 Z2684 116),Z3727⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3940,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1013 u28 28) u52 52),Z1905,(R u57 Z2923 57)⟩,⟨⟨Z395,Z4017,Z395,Z395⟩,(R u32 Z1200 32),(R u106 Z2161 106),(R Z3234 u64 64)⟩,⟨⟨Z619,Z4129,Z619,Z619⟩,Z1435,Z2394,Z3521⟩,⟨(R u32 (R u12 Z796 12) 32),(R Z1601 u96 96),(R u101 (R u85 Z2736 85) 101),Z3776⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3959,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1066 85),(R u101 Z1941 101),(R u57 Z2953 57)⟩,⟨⟨Z459,Z4037,Z459,Z459⟩,(R u57 Z1245 57),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3302⟩,⟨⟨Z671,Z4145,Z671,Z671⟩,(R u32 Z1503 32),(R Z2485 u111 111),Z3577⟩,⟨Z883,(R u101 (R u65 Z1698 65) 101),Z2796,Z3827⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3979,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u85 Z1107 85),(R Z2009 u111 111),Z3105⟩,⟨⟨(R u12 Z515 12),Z4058,(R u12 Z515 12),(R u12 Z515 12)⟩,Z1313,Z2339,Z3341⟩,⟨⟨Z721,Z4162,Z721,Z721⟩,Z1536,(R Z2615 u52 52),Z3644⟩,⟨Z930,(R u100 Z1796 100),Z2832,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3901,(R u65 Z26 65),(R u65 Z26 65)⟩,Z981,(R u37 Z1879 37),(R u116 Z2897 116)⟩,⟨⟨Z332,Z4005,Z332,Z332⟩,(R u85 Z1167 85),(R u57 Z2076 57),(R Z3184 u64 64)⟩,⟨⟨(R Z561 u76 76),Z4096,(R Z561 u76 76),(R Z561 u76 76)⟩,Z1368,Z2371,Z3491⟩,⟨(R u32 Z780 32),Z1569,(R u116 Z2688 116),Z3745⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3944,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u116 Z1022 116),(R u37 Z1910 37),(R u57 Z2928 57)⟩,⟨⟨Z403,Z4024,Z403,Z403⟩,Z1214,(R (R u106 Z2168 106) u122 122),(R (R Z3258 u111 111) u123 123)⟩,⟨⟨(R Z644 u5 5),Z4133,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u21 Z1449 21),Z2402,Z3534⟩,⟨Z812,(R u32 (R Z1627 u28 28) 32),Z2753,Z3784⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3963,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1960 37),(R u57 Z3002 57)⟩,⟨⟨(R u12 Z471 12),Z4043,(R u12 Z471 12),(R u12 Z471 12)⟩,(R u121 Z1265 121),(R u44 (R (R Z2244 u36 36) u42 42) 44),(R Z3314 u96 96)⟩,⟨⟨Z697,Z4149,Z697,Z697⟩,Z1510,Z2537,Z3614⟩,⟨Z898,(R (R Z1734 u36 36) u42 42),Z2802,Z3832⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3983,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1112 85),Z2027,(R u57 Z3117 57)⟩,⟨⟨(R u12 Z520 12),Z4062,(R u12 Z520 12),(R u12 Z520 12)⟩,Z1319,(R Z2350 u42 42),Z3395⟩,⟨⟨Z736,Z4166,Z736,Z736⟩,Z1546,Z2620,Z3661⟩,⟨Z941,(R u100 Z1800 100),Z2849,Z3876⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3909,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z985,(R u101 Z1891 101),(R u57 Z2914 57)⟩,⟨⟨Z336,Z4009,Z336,Z336⟩,Z1182,(R u121 (R u106 Z2093 106) 121),(R Z3206 u122 122)⟩,⟨⟨(R u44 (R u12 Z572 12) 44),Z4100,(R u44 (R u12 Z572 12) 44),(R u44 (R u12 Z572 12) 44)⟩,(R Z1389 u123 123),Z2375,Z3508⟩,⟨(R u32 Z785 32),Z1579,(R u116 (R u100 Z2692 100) 116),Z3753⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3951,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1036,(R u37 Z1915 37),(R u121 Z2941 121)⟩,⟨⟨(R u65 Z434 65),Z4028,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1230 u96 96),(R u44 Z2175 44),(R (R Z3263 u111 111) u123 123)⟩,⟨⟨Z650,Z4137,Z650,Z650⟩,(R u85 Z1475 85),(R u44 Z2446 44),Z3564⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2767,Z3791⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3968,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1080 21),(R u37 Z1971 37),(R u57 Z3012 57)⟩,⟨⟨(R u106 Z495 106),Z4047,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u121 Z1280 121),(R u101 Z2307 101),Z3322⟩,⟨⟨Z705,Z4153,Z705,Z705⟩,(R u32 Z1515 32),(R Z2563 u52 52),Z3618⟩,⟨Z904,(R u106 Z1755 106),Z2812,Z3854⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3989,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u21 Z1131 21),(R u100 Z2044 100),(R u121 Z3137 121)⟩,⟨⟨Z531,Z4084,Z531,Z531⟩,Z1331,(R Z2355 u42 42),Z3434⟩,⟨Z749,(R Z1552 u96 96),(R u116 (R u100 Z2676 100) 116),Z3668⟩,⟨Z946,Z1810,Z2855,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3885,(R u1 Z16 1),(R u1 Z16 1)⟩,Z962,(R u116 (R u100 Z1854 100) 116),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z287,Z3998,Z287,Z287⟩,(R u21 Z1144 21),(R u100 Z2050 100),Z3158⟩,⟨⟨Z554,Z4089,Z554,Z554⟩,(R Z1340 u122 122),(R u106 Z2362 106),Z3447⟩,⟨Z764,(R u32 Z1558 32),(R u116 (R u100 Z2681 100) 116),Z3716⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3915,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1001,(R u101 Z1898 101),(R u57 Z2920 57)⟩,⟨⟨Z378,Z4014,Z378,Z378⟩,(R u32 Z1196 32),(R u121 Z2109 121),Z3231⟩,⟨⟨(R u44 (R u12 Z583 12) 44),Z4126,(R u44 (R u12 Z583 12) 44),(R u44 (R u12 Z583 12) 44)⟩,Z1422,Z2390,Z3515⟩,⟨(R u32 Z791 32),Z1597,(R u37 (R u21 Z2716 21) 37),Z3762⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3956,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1062 85),(R u101 Z1938 101),(R u57 Z2948 57)⟩,⟨⟨(R u65 Z447 65),Z4033,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1235,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3296⟩,⟨⟨(R Z668 u69 69),Z4142,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1496,(R (R Z2482 u108 108) u111 111),Z3572⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 (R u1 Z1677 1) 37),Z2778,Z3823⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3976,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u85 Z1103 85),(R u101 Z1996 101),(R (R (R Z3074 u28 28) u52 52) u64 64)⟩,⟨⟨(R Z506 u76 76),Z4055,(R Z506 u76 76),(R Z506 u76 76)⟩,(R Z1310 u28 28),(R Z2325 u111 111),Z3331⟩,⟨⟨Z718,Z4158,Z718,Z718⟩,Z1520,(R u116 Z2583 116),Z3635⟩,⟨Z926,Z1785,Z2824,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3898,(R u65 Z22 65),(R u65 Z22 65)⟩,Z971,(R (R u100 Z1866 100) u108 108),(R u116 Z2886 116)⟩,⟨⟨(R Z298 u69 69),Z4002,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1158 85),(R u100 Z2055 100),(R Z3180 u64 64)⟩,⟨⟨Z558,Z4093,Z558,Z558⟩,(R Z1364 u28 28),(R u106 Z2368 106),Z3460⟩,⟨(R Z775 u111 111),(R u32 Z1562 32),(R u116 (R u100 Z2685 100) 116),Z3730⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3941,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z1014 u28 28) u52 52),(R u37 Z1906 37),(R u57 Z2924 57)⟩,⟨⟨Z400,Z4018,Z400,Z400⟩,Z1201,(R (R (R u106 Z2164 106) u108 108) u122 122),(R Z3235 u64 64)⟩,⟨⟨Z621,Z4130,Z621,Z621⟩,(R (R Z1441 u76 76) u96 96),Z2398,Z3522⟩,⟨(R u32 Z797 32),(R Z1603 u96 96),(R u101 (R u85 Z2742 85) 101),Z3778⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3960,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1068 85),Z1957,(R u57 Z2955 57)⟩,⟨⟨(R u12 Z460 12),Z4040,(R u12 Z460 12),(R u12 Z460 12)⟩,(R u57 Z1248 57),(R u44 (R u12 Z2230 12) 44),Z3304⟩,⟨⟨Z687,Z4146,Z687,Z687⟩,(R u32 Z1504 32),(R (R Z2486 u108 108) u111 111),Z3578⟩,⟨Z894,(R u101 (R u65 Z1703 65) 101),Z2797,Z3828⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3980,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u85 Z1108 85),Z2011,(R u57 Z3106 57)⟩,⟨⟨(R u12 Z517 12),Z4059,(R u12 Z517 12),(R u12 Z517 12)⟩,(R Z1314 u28 28),Z2343,Z3353⟩,⟨⟨Z723,Z4163,Z723,Z723⟩,Z1543,(R Z2616 u52 52),Z3645⟩,⟨Z932,(R u100 Z1797 100),Z2837,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3904,(R u65 Z27 65),(R u65 Z27 65)⟩,Z982,(R u37 (R Z1888 u5 5) 37),(R u116 Z2903 116)⟩,⟨⟨Z333,Z4006,Z333,Z333⟩,(R u85 Z1168 85),(R u57 Z2080 57),Z3187⟩,⟨⟨(R Z563 u76 76),Z4097,(R Z563 u76 76),(R Z563 u76 76)⟩,Z1373,(R u106 Z2372 106),Z3495⟩,⟨(R u12 Z782 12),Z1571,(R u116 (R u100 Z2689 100) 116),Z3746⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3945,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u116 Z1030 116),(R u37 Z1911 37),(R u57 Z2929 57)⟩,⟨⟨Z404,Z4025,Z404,Z404⟩,Z1218,(R (R (R u106 Z2169 106) u108 108) u122 122),(R Z3259 u123 123)⟩,⟨⟨Z645,Z4134,Z645,Z645⟩,(R u21 Z1452 21),Z2404,Z3545⟩,⟨Z818,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2764,Z3786⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3964,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1076,(R u37 Z1961 37),(R u57 Z3003 57)⟩,⟨⟨(R u12 Z473 12),Z4044,(R u12 Z473 12),(R u12 Z473 12)⟩,(R u121 Z1268 121),Z2276,(R Z3315 u96 96)⟩,⟨⟨Z701,Z4150,Z701,Z701⟩,(R u32 Z1511 32),Z2541,Z3615⟩,⟨Z899,(R u106 (R u100 Z1749 100) 106),Z2803,Z3833⟩⟩,⟨⟨⟨Z179,Z3984,Z179,Z179⟩,Z1128,(R Z2032 u36 36),(R u57 Z3118 57)⟩,⟨⟨(R u12 Z521 12),Z4063,(R u12 Z521 12),(R u12 Z521 12)⟩,Z1325,(R Z2351 u42 42),Z3428⟩,⟨⟨Z740,Z4167,Z740,Z740⟩,(R Z1547 u96 96),(R Z2646 u123 123),Z3663⟩,⟨Z943,(R u100 Z1801 100),Z2850,Z3877⟩⟩⟩,⟨⟨⟨⟨Z35,Z3910,Z35,Z35⟩,Z989,(R u101 Z1892 101),(R u57 Z2915 57)⟩,⟨⟨Z344,Z4010,Z344,Z344⟩,(R u32 Z1187 32),(R u121 (R u106 Z2096 106) 121),(R Z3207 u122 122)⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z4101,(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,(R Z1390 u123 123),Z2379,Z3509⟩,⟨(R u32 Z787 32),Z1591,(R u116 (R u100 Z2693 100) 116),Z3756⟩⟩,⟨⟨⟨Z87,Z3952,Z87,Z87⟩,(R u21 Z1044 21),(R u101 Z1933 101),(R u121 Z2942 121)⟩,⟨⟨(R u65 Z437 65),Z4029,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1231,(R u44 Z2177 44),Z3291⟩,⟨⟨Z651,Z4138,Z651,Z651⟩,(R u85 Z1481 85),(R Z2459 u64 64),Z3566⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R u32 (R Z1632 u28 28) 32) u64 64),Z2768,Z3792⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3971,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1083 21),(R u37 Z1972 37),(R u57 Z3013 57)⟩,⟨⟨Z502,Z4048,Z502,Z502⟩,Z1288,(R u101 Z2310 101),Z3325⟩,⟨⟨Z706,Z4154,Z706,Z706⟩,(R u32 Z1516 32),(R Z2565 u52 52),Z3619⟩,⟨Z906,(R u106 Z1758 106),Z2813,Z3858⟩⟩,⟨⟨⟨Z247,Z3990,Z247,Z247⟩,(R u21 Z1133 21),Z2045,(R u121 Z3138 121)⟩,⟨⟨Z532,Z4085,Z532,Z532⟩,(R Z1336 u122 122),(R u106 Z2356 106),Z3436⟩,⟨Z753,Z1553,(R u116 Z2677 116),Z3670⟩,⟨Z954,Z1817,Z2859,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3886,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z967,(R u116 (R u100 Z1856 100) 116),(R Z2883 u64 64)⟩,⟨⟨Z288,Z3999,Z288,Z288⟩,(R u21 Z1145 21),Z2051,Z3167⟩,⟨⟨Z555,Z4090,Z555,Z555⟩,Z1341,Z2365,Z3454⟩,⟨(R Z772 u111 111),(R u32 Z1559 32),(R u116 Z2682 116),Z3722⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3916,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1010 u28 28),(R u101 Z1901 101),(R u57 Z2921 57)⟩,⟨⟨Z379,Z4015,Z379,Z379⟩,(R u32 Z1197 32),(R u106 Z2148 106),(R Z3232 u64 64)⟩,⟨⟨(R (R u12 Z586 12) u28 28),Z4127,(R (R u12 Z586 12) u28 28),(R (R u12 Z586 12) u28 28)⟩,Z1424,Z2391,Z3517⟩,⟨(R u32 Z793 32),Z1598,(R u37 (R u21 Z2719 21) 37),Z3763⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3957,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1064 85),(R u101 Z1939 101),(R u57 Z2950 57)⟩,⟨⟨(R u65 Z450 65),Z4034,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u57 Z1239 57),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3298⟩,⟨⟨(R Z669 u69 69),Z4143,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1500,(R (R Z2483 u108 108) u111 111),Z3574⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 (R u1 Z1678 1) 37),Z2793,Z3825⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3977,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u85 Z1104 85),(R u101 Z1997 101),(R u116 Z3096 116)⟩,⟨⟨Z512,Z4056,Z512,Z512⟩,(R Z1311 u28 28),Z2329,Z3337⟩,⟨⟨Z719,Z4159,Z719,Z719⟩,Z1532,(R Z2592 u122 122),Z3639⟩,⟨Z927,(R Z1787 u36 36),Z2829,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3899,(R u65 Z23 65),(R u65 Z23 65)⟩,Z979,(R u37 Z1873 37),(R u116 Z2890 116)⟩,⟨⟨Z300,Z4003,Z300,Z300⟩,(R u85 Z1159 85),(R u100 Z2056 100),(R Z3181 u64 64)⟩,⟨⟨(R Z559 u76 76),Z4094,(R Z559 u76 76),(R Z559 u76 76)⟩,(R Z1365 u28 28),Z2369,Z3465⟩,⟨Z777,(R u32 Z1563 32),(R u116 Z2686 116),Z3742⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3942,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z1015 u28 28) u52 52),(R u37 Z1907 37),(R u57 Z2925 57)⟩,⟨⟨Z401,Z4020,Z401,Z401⟩,(R u32 Z1202 32),(R (R (R u106 Z2166 106) u108 108) u122 122),(R Z3236 u64 64)⟩,⟨⟨Z622,Z4131,Z622,Z622⟩,(R (R Z1445 u76 76) u96 96),Z2399,Z3524⟩,⟨Z805,(R u32 Z1608 32),(R u101 (R u85 Z2745 85) 101),Z3780⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3961,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1069 85),Z1958,(R u57 Z3000 57)⟩,⟨⟨(R u12 Z462 12),Z4041,(R u12 Z462 12),(R u12 Z462 12)⟩,(R u57 Z1251 57),(R u44 (R u12 Z2233 12) 44),Z3307⟩,⟨⟨Z689,Z4147,Z689,Z689⟩,Z1506,(R Z2487 u108 108),Z3579⟩,⟨Z896,(R u101 (R u65 Z1704 65) 101),Z2798,Z3829⟩⟩,⟨⟨⟨Z173,Z3981,Z173,Z173⟩,(R u85 Z1109 85),Z2019,(R u57 Z3111 57)⟩,⟨⟨(R u12 Z518 12),Z4060,(R u12 Z518 12),(R u12 Z518 12)⟩,Z1315,Z2345,Z3372⟩,⟨⟨Z724,Z4164,Z724,Z724⟩,Z1544,(R Z2618 u52 52),Z3649⟩,⟨Z933,(R u100 Z1798 100),Z2840,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3905,(R u65 Z31 65),(R u65 Z31 65)⟩,Z983,(R u101 Z1889 101),(R u116 Z2904 116)⟩,⟨⟨Z334,Z4007,Z334,Z334⟩,(R u85 Z1170 85),(R u57 Z2083 57),Z3200⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z4098,(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,Z1375,(R u106 Z2373 106),Z3500⟩,⟨(R u32 (R u12 Z783 12) 32),Z1572,(R u116 (R u100 Z2690 100) 116),Z3747⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3947,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u116 Z1033 116),(R u37 Z1912 37),(R u121 Z2939 121)⟩,⟨⟨Z405,Z4026,Z405,Z405⟩,Z1224,Z2170,(R (R Z3260 u111 111) u123 123)⟩,⟨⟨Z647,Z4135,Z647,Z647⟩,(R u21 Z1461 21),Z2408,Z3557⟩,⟨(R (R Z824 u76 76) u96 96),(R (R u32 (R Z1629 u28 28) 32) u64 64),Z2765,Z3787⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3965,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1077 21),(R u37 Z1969 37),(R u57 Z3010 57)⟩,⟨⟨Z491,Z4045,Z491,Z491⟩,(R u121 Z1271 121),(R u37 Z2278 37),Z3319⟩,⟨⟨Z702,Z4151,Z702,Z702⟩,(R u32 Z1512 32),Z2560,Z3616⟩,⟨Z901,(R u106 (R u100 Z1752 100) 106),Z2806,Z3835⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3985,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1129,(R Z2033 u36 36),(R u57 Z3124 57)⟩,⟨⟨(R u12 Z522 12),Z4064,(R u12 Z522 12),(R u12 Z522 12)⟩,Z1326,(R Z2352 u42 42),Z3432⟩,⟨Z745,(R Z1549 u96 96),(R u116 Z2674 116),Z3665⟩,⟨Z944,Z1808,Z2851,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3911,(R u1 Z37 1),(R u1 Z37 1)⟩,Z990,(R u101 Z1894 101),(R u57 Z2917 57)⟩,⟨⟨Z346,Z4011,Z346,Z346⟩,(R u32 Z1190 32),(R u121 (R u106 Z2100 106) 121),(R Z3209 u122 122)⟩,⟨⟨(R u12 Z576 12),Z4102,(R u12 Z576 12),(R u12 Z576 12)⟩,(R Z1391 u123 123),Z2385,Z3510⟩,⟨(R u12 Z788 12),Z1592,(R u116 Z2695 116),Z3757⟩⟩,⟨⟨⟨Z88,Z3953,Z88,Z88⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1934 101),(R u121 Z2944 121)⟩,⟨⟨(R u65 Z441 65),Z4030,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1232 u96 96),(R u44 Z2179 44),Z3292⟩,⟨⟨Z656,Z4139,Z656,Z656⟩,(R u85 Z1482 85),Z2475,Z3568⟩,⟨(R u21 (R u1 Z847 1) 21),Z1659,Z2770,Z3817⟩⟩,⟨⟨⟨Z139,Z3972,Z139,Z139⟩,(R u21 Z1085 21),(R u37 Z1974 37),(R u57 Z3014 57)⟩,⟨⟨(R u106 Z503 106),Z4049,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1293,(R u101 Z2311 101),Z3326⟩,⟨⟨Z709,Z4155,Z709,Z709⟩,Z1517,(R Z2567 u52 52),Z3620⟩,⟨Z920,Z1765,Z2814,Z3859⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3991,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1140 21),Z2046,(R u121 Z3143 121)⟩,⟨⟨Z538,Z4086,Z538,Z538⟩,(R Z1337 u122 122),Z2358,Z3437⟩,⟨Z756,(R u32 Z1554 32),(R u116 Z2678 116),Z3690⟩,⟨Z956,(R u116 (R u100 Z1847 100) 116),Z2863,Z3882⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
