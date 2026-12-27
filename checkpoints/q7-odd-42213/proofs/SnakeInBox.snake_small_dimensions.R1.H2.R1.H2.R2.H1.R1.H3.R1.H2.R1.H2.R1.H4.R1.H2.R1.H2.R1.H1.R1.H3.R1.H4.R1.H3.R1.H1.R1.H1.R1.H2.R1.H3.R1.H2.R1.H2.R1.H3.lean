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
private def s2752789 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490135) (lf 57349) (lf 57349)) (node (lf 1368103) (lf 16107044971) (lf 1368103) (lf 1368103)) (lf 125908377247941) (lf 1941613)) (node (node (lf 11342520453) (lf 3539327) (lf 11342520453) (lf 11342520453)) (lf 12684992677) (lf 5436465167) (lf 111830139851395718072385586)) (node (node (lf 954848892909928580) (lf 1335363) (lf 954848892909928580) (lf 954848892909928580)) (lf 11363716799950764785700) (lf 14430036119) (lf 14093884496544902529086)) (node (node (lf 8117414157133615939724) (lf 138550679928886) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 33538661785629) (lf 14698602655) (lf 3309861))) (node (node (node (lf 1409359877) (lf 3391845) (lf 1409359877) (lf 1409359877)) (lf 100617059360903) (lf 8486466157489704943750) (lf 139104127393965)) (node (node (lf 17043571204103) (lf 136349106503696) (lf 17043571204103) (lf 17043571204103)) (lf 7449468943) (lf 12396716465226540220432) (lf 7852564533)) (node (node (lf 118209782145171) (lf 16107044899) (lf 118209782145171) (lf 118209782145171)) (lf 846777897163456660) (lf 1794259) (lf 141304224751841)) (node (node (lf 2214846493) (lf 16107044931) (lf 2214846493) (lf 2214846493)) (lf 4228341791) (lf 1153045214430625952) (lf 3457327))) (node (node (node (lf 13221798021) (lf 3375473) (lf 13221798021) (lf 13221798021)) (lf 1333091880732491784) (lf 1925325) (lf 140203773452463)) (node (node (lf 7674638256168252850316) (lf 10469859356) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 62125695688721) (lf 1728595) (lf 2056315)) (node (node (lf 270357) (lf 126455112319016) (lf 270357) (lf 270357)) (lf 855785096552431766) (lf 105181121531399715726983244) (lf 3416479)) (node (node (lf 123705863938193) (lf 138552693194836) (lf 123705863938193) (lf 123705863938193)) (lf 105015642808479) (lf 13208400238163494748198) (lf 3277119))) (node (node (node (lf 11208417415) (lf 3539321) (lf 11208417415) (lf 11208417415)) (lf 1532067) (lf 6241755149) (lf 17248952557)) (node (node (lf 1946329093) (lf 125354929586206) (lf 1946329093) (lf 1946329093)) (lf 8855234388183685070992) (lf 6241820741) (lf 68726792364093)) (node (node (lf 981886983952629915) (lf 15772057652) (lf 981886983952629915) (lf 981886983952629915)) (lf 16845873339) (lf 139103322218653) (lf 3424537)) (node (node (lf 55528894308389) (lf 136354475212896) (lf 55528894308389) (lf 55528894308389)) (lf 581699) (lf 16711983273) (lf 3342663)))) (node (node (node (node (lf 9518817198302440767492) (lf 3195229) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628540153895) (lf 16912449643) (lf 56628540153895) (lf 56628540153895)) (lf 56630687948871) (lf 68727060930637)) (node (node (lf 9887797121271134789636) (lf 10939924496) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 15906349229) (lf 1712335) (lf 1859795)) (node (node (lf 2080563207) (lf 14362001443) (lf 2080563207) (lf 2080563207)) (lf 11363716799950764670996) (lf 8120967255) (lf 14093884496544902529086)) (node (node (lf 34636696870935) (lf 14362001475) (lf 34636696870935) (lf 34636696870935)) (lf 95509714816837451367415836) (lf 17114521759) (lf 3408169))) (node (node (node (lf 2483200005) (lf 3359079) (lf 2483200005) (lf 2483200005)) (lf 6715398561535624495238) (lf 1630345) (lf 69826572574823)) (node (node (lf 87420906365063) (lf 10469269532) (lf 87420906365063) (lf 87420906365063)) (lf 11879702671) (lf 123709085573265) (lf 8121147479)) (node (node (lf 118209782145159) (lf 16912449571) (lf 118209782145159) (lf 118209782145159)) (lf 11437512784544503578646) (lf 68725987057755) (lf 1157564759124410592)) (node (node (lf 2214846481) (lf 16912449603) (lf 2214846481) (lf 2214846481)) (lf 8523341879) (lf 59930162274341) (lf 3424565))) (node (node (node (lf 2617319431) (lf 3482023) (lf 2617319431) (lf 2617319431)) (lf 12416589993) (lf 1794243) (lf 9372026984762365821102)) (node (node (lf 1543675923) (lf 138548935098396) (lf 1543675923) (lf 1543675923)) (lf 3288670225) (lf 5839151123) (lf 8523833435)) (node (node (lf 1269787) (lf 136350717116456) (lf 1269787) (lf 1269787)) (lf 136901614297257) (lf 105181121531399715324264476) (lf 3383707)) (node (node (lf 303139) (lf 126458199326806) (lf 303139) (lf 303139)) (lf 1144019321196232862) (lf 16711999717) (lf 3473729))) (node (node (node (lf 1122313) (lf 3391869) (lf 1122313) (lf 1122313)) (lf 3288703013) (lf 15906513101) (lf 1007733)) (node (node (lf 5704425477) (lf 131951999451166) (lf 5704425477) (lf 5704425477)) (lf 3557187603) (lf 120960574963908) (lf 14020088513050138345532)) (node (node (lf 51131384569883) (lf 139650057355316) (lf 51131384569883) (lf 51131384569883)) (lf 4094124085) (lf 139103053652125) (lf 3244315)) (node (node (lf 88253503491431971867082756) (lf 15301697636) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1630403) (lf 1974441) (lf 3260747)))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 1597573) (lf 1597573)) (node (lf 88858040197222780681601030) (lf 136355548954736) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 12027736546106338197510) (lf 110016824881924623630434348)) (node (node (lf 95118293082253) (lf 13087408144) (lf 95118293082253) (lf 95118293082253)) (lf 3288719399) (lf 1695887) (lf 8389599349)) (node (node (lf 5838659591) (lf 15301640227) (lf 5838659591) (lf 5838659591)) (lf 103916265447589) (lf 991317) (lf 1153061709118554302)) (node (node (lf 10805829783) (lf 15301640259) (lf 10805829783) (lf 10805829783)) (lf 103915996946589) (lf 1144037465285836958) (lf 3522857))) (node (node (node (lf 10000343173) (lf 3506535) (lf 10000343173) (lf 10000343173)) (lf 26940786663461) (lf 114362498449544) (lf 69826572574767)) (node (node (lf 113810124972175) (lf 100066027552796) (lf 113810124972175) (lf 113810124972175)) (lf 16040452263) (lf 14027432081) (lf 8523800631)) (node (node (lf 963870386419851398) (lf 98967321215016) (lf 963870386419851398) (lf 963870386419851398)) (lf 105015777091763) (lf 68725987057749) (lf 3187075)) (node (node (lf 2214830097) (lf 117661971955796) (lf 2214830097) (lf 2214830097)) (lf 69823216705591) (lf 13134604257418382180388) (lf 3359031))) (node (node (node (lf 4764917767) (lf 3391859) (lf 4764917767) (lf 4764917767)) (lf 10994736881380318609442) (lf 5436448837) (lf 62129856946225)) (node (node (lf 14161191059) (lf 92369580261406) (lf 14161191059) (lf 14161191059)) (lf 91882494582086001678942224) (lf 14698586323) (lf 16980599003)) (node (node (lf 50029859659795) (lf 12080144436) (lf 50029859659795) (lf 50029859659795)) (lf 136351858475176) (lf 139103053766869) (lf 3293453)) (node (node (lf 1351843) (lf 136353804124246) (lf 1351843) (lf 1351843)) (lf 1441185969645944864) (lf 16175128745) (lf 3178821))) (node (node (node (lf 2751537157) (lf 3506557) (lf 2751537157) (lf 2751537157)) (lf 7315234853) (lf 13758931085) (lf 974947)) (node (node (lf 99516339626131) (lf 11274616867) (lf 99516339626131) (lf 99516339626131)) (lf 12550840499) (lf 120960574849172) (lf 141304224522429)) (node (node (lf 86322065875085) (lf 117659958689846) (lf 86322065875085) (lf 86322065875085)) (lf 68723570860085) (lf 15101288607) (lf 3490077)) (node (node (lf 99517145063557) (lf 138553766936676) (lf 99517145063557) (lf 99517145063557)) (lf 55531042086981) (lf 893035) (lf 3211601)))) (node (node (node (node (lf 1335443) (lf 3490145) (lf 1335443) (lf 1335443)) (node (lf 96218610196615) (lf 139654620758136) (lf 96218610196615) (lf 96218610196615)) (lf 14430036103) (lf 139104396091565)) (node (node (lf 112711552966797) (lf 125353990062096) (lf 112711552966797) (lf 112711552966797)) (lf 3154436111) (lf 62128917192781) (lf 8389566565)) (node (node (lf 47832446984199) (lf 876579) (lf 47832446984199) (lf 47832446984199)) (lf 846777897163571364) (lf 6241869907) (lf 141304358969585)) (node (node (lf 7010483411371519295630) (lf 876611) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 851282596235411612) (lf 1585320401323032608) (lf 3260715))) (node (node (node (lf 11074117765) (lf 3342701) (lf 11074117765) (lf 11074117765)) (lf 10920688686960707141640) (lf 12175328519692063703106) (lf 110621361578709332567638062)) (node (node (lf 82209907429036952849055752) (lf 117658213859356) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1450033) (lf 15101206673) (lf 2039929)) (node (node (lf 2214780937) (lf 116559507521576) (lf 2214780937) (lf 2214780937)) (lf 105015642742935) (lf 68725987057693) (lf 3293443)) (node (node (lf 6509830161) (lf 14227955796) (lf 6509830161) (lf 6509830161)) (lf 96114251522628260181950494) (lf 1892455) (lf 3506487))) (node (node (node (lf 11208302727) (lf 3408249) (lf 11208302727) (lf 11208302727)) (lf 1925293) (lf 6241755205) (lf 1657386792662171696)) (node (node (lf 1220629) (lf 13087522846) (lf 1220629) (lf 1220629)) (lf 132503030833297) (lf 14698569875) (lf 9372081034554964132026)) (node (node (lf 102815008792731) (lf 123157382692916) (lf 102815008792731) (lf 102815008792731)) (lf 4094124059) (lf 139103322218709) (lf 3391763)) (node (node (lf 1351717) (lf 126458870415456) (lf 1351717) (lf 1351717)) (lf 175926021586976) (lf 16712081637) (lf 3162439))) (node (node (node (lf 9731907719) (lf 3408255) (lf 9731907719) (lf 9731907719)) (lf 11879686309) (lf 8707854109071898083468) (lf 1007699)) (node (node (lf 117108525670533) (lf 12214255651) (lf 117108525670533) (lf 117108525670533)) (lf 1482805) (lf 12618104419007622332438) (lf 1139548160517701820)) (node (node (lf 121506572181645) (lf 12214689846) (lf 121506572181645) (lf 121506572181645)) (lf 8389107765) (lf 17114603727) (lf 3490079)) (node (node (lf 125906229436549) (lf 131956831289446) (lf 125906229436549) (lf 125906229436549)) (lf 15369609413) (lf 1941739) (lf 3359063))))) (node (node (node (node (node (lf 155653) (lf 3539287) (lf 155653) (lf 155653)) (node (lf 30239724216359) (lf 16108052592) (lf 30239724216359) (lf 30239724216359)) (lf 125908377182341) (lf 68727060930661)) (node (node (lf 11342585993) (lf 85771570872336) (lf 11342585993) (lf 11342585993)) (lf 11611185293) (lf 7449731143) (lf 2056419)) (node (node (lf 1237015) (lf 1597603) (lf 1237015) (lf 1237015)) (lf 11363716799950764785684) (lf 118211594469526) (lf 1720444884832141374)) (node (node (lf 8117414155484147122316) (lf 139650191573046) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 68723570810925) (lf 17114554527) (lf 3211559))) (node (node (node (lf 2483101701) (lf 3424613) (lf 2483101701) (lf 2483101701)) (lf 127005875364007) (lf 1630405) (lf 8855504637150434525356)) (node (node (lf 25840603766799) (lf 138548129792016) (lf 25840603766799) (lf 25840603766799)) (lf 91277957943850287122137102) (lf 15101206735) (lf 7852433461)) (node (node (lf 100615985488007) (lf 16107462768) (lf 100615985488007) (lf 100615985488007)) (lf 1499191) (lf 2056411) (lf 141304224686305)) (node (node (lf 2214846481) (lf 16107724912) (lf 2214846481) (lf 2214846481)) (lf 8523341883) (lf 6913040483) (lf 3178801))) (node (node (node (lf 7231862348606289805445) (lf 3408241) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11342766245) (lf 1695939) (lf 131407143362735)) (node (node (lf 7674638256168252850312) (lf 15771861020) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3288703017) (lf 6107603027) (lf 8523849851)) (node (node (lf 172041) (lf 11275165736) (lf 172041) (lf 172041)) (lf 855784546461073558) (lf 105180088500219139439820828) (lf 3449251)) (node (node (lf 88521290514576) (lf 139652204838996) (lf 88521290514576) (lf 88521290514576)) (lf 140200551833775) (lf 108203214782563297027211302) (lf 3375425))) (node (node (node (lf 13355901063) (lf 3187075) (lf 13355901063) (lf 13355901063)) (lf 1925307) (lf 7315496973) (lf 17248952497)) (node (node (lf 3557007381) (lf 126454441230366) (lf 3557007381) (lf 3557007381)) (lf 1466419) (lf 51132995510293) (lf 14020088513050675347548)) (node (node (lf 981886983952621714) (lf 131953475846196) (lf 981886983952621714) (lf 981886983952621714)) (lf 16845889723) (lf 139103053717709) (lf 3473689)) (node (node (lf 55528088969221) (lf 138553498501216) (lf 55528088969221) (lf 55528088969221)) (lf 680003) (lf 1876137) (lf 3162443)))) (node (node (node (node (lf 1106053) (lf 3244381) (lf 1106053) (lf 1106053)) (node (lf 56627600613383) (lf 16913358972) (lf 56627600613383) (lf 56627600613383)) (lf 47834057990151) (lf 68727060930605)) (node (node (lf 86321394720901) (lf 92368640737296) (lf 86321394720901) (lf 86321394720901)) (lf 15906218125) (lf 14027448463) (lf 1859763)) (node (node (lf 3691241495) (lf 14362632278) (lf 3691241495) (lf 3691241495)) (lf 103916265447603) (lf 794711) (lf 17249067259)) (node (node (lf 10551681742394114621454) (lf 14362894422) (lf 10551681742394114621454) (lf 10551681742394114621454)) (lf 103916399665309) (lf 17114456223) (lf 3424553))) (node (node (node (lf 4630683653) (lf 3408231) (lf 4630683653) (lf 4630683653)) (lf 8486322024707362447522) (lf 1712325) (lf 62129856897103)) (node (node (lf 96216999387271) (lf 10940022812) (lf 96216999387271) (lf 96216999387271)) (lf 16040468655) (lf 132505178595473) (lf 8121147447)) (node (node (lf 819742003734659206) (lf 16912769148) (lf 819742003734659206) (lf 819742003734659206)) (lf 11437512780695877238806) (lf 53332555816989) (lf 1157564759124345056)) (node (node (lf 6509830175) (lf 16913031292) (lf 6509830175) (lf 6509830175)) (lf 4228243487) (lf 13134604257418382426180) (lf 3473717))) (node (node (node (lf 4764803079) (lf 3506545) (lf 4764803079) (lf 4764803079)) (lf 12416524425) (lf 1925339) (lf 9372022478413690945710)) (node (node (lf 82814444134824463330082835) (lf 139648446742556) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 7583703081) (lf 6107586579) (lf 8523833403)) (node (node (lf 17044376608787) (lf 138549740404776) (lf 17044376608787) (lf 17044376608787)) (lf 136901614280873) (lf 123709890978005) (lf 3178761)) (node (node (lf 319523) (lf 14362173526) (lf 319523) (lf 319523)) (lf 4228358193) (lf 1892581) (lf 3506497))) (node (node (node (lf 1140924423) (lf 3416479) (lf 1140924423) (lf 1140924423)) (lf 4094042157) (lf 14027432077) (lf 958547)) (node (node (lf 5704687637) (lf 136350046027806) (lf 5704687637) (lf 5704687637)) (lf 3959873587) (lf 120960574963860) (lf 14020088509751603462204)) (node (node (lf 51131384602653) (lf 12214362166) (lf 51131384602653) (lf 51131384602653)) (lf 4094124061) (lf 9298167940976811278492) (lf 3277083)) (node (node (lf 88255274378863047984037892) (lf 15772450916) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1728707) (lf 2039977) (lf 3293515)))) (node (node (node (node (lf 1204359) (lf 3375457) (lf 1204359) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 138554572243056) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 14430101703) (lf 110016824868412175078228012)) (node (node (lf 112710479126669) (lf 116557896908816) (lf 112710479126669) (lf 112710479126669)) (lf 4228259887) (lf 1712209) (lf 8121131109)) (node (node (lf 5838921751) (lf 15302156388) (lf 5838921751) (lf 5838921751)) (lf 103916265447573) (lf 991329) (lf 141304359002361)) (node (node (lf 12819112095) (lf 15302418532) (lf 12819112095) (lf 12819112095)) (lf 139100905971885) (lf 1144037465017401502) (lf 3162411))) (node (node (node (lf 11074084997) (lf 3539303) (lf 11074084997) (lf 11074084997)) (lf 22542605918217) (lf 745549) (lf 69826438291535)) (node (node (lf 927837191354310790) (lf 10469531676) (lf 927837191354310790) (lf 927837191354310790)) (lf 12819226767) (lf 132506252353741) (lf 7986798679)) (node (node (lf 2214780949) (lf 100066832859176) (lf 2214780949) (lf 2214780949)) (lf 101717107957911) (lf 53332555767837) (lf 3195139)) (node (node (lf 6509830173) (lf 123159530176596) (lf 6509830173) (lf 6509830173)) (lf 69823216705567) (lf 15906676933) (lf 3408183))) (node (node (node (lf 4765048839) (lf 3539315) (lf 4765048839) (lf 4765048839)) (lf 1433773) (lf 6241787981) (lf 62129856716849)) (node (node (lf 10403111059) (lf 98966650126366) (lf 10403111059) (lf 10403111059)) (lf 97318524493969) (lf 14295916691) (lf 16980598971)) (node (node (lf 10404369013426366930962) (lf 13087703092) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 136351858458792) (lf 121510733455517) (lf 3211535)) (node (node (lf 1368227) (lf 138552827412566) (lf 1368227) (lf 1368227)) (lf 175926021685296) (lf 2040039) (lf 3227973))) (node (node (node (lf 2751602697) (lf 3539325) (lf 2751602697) (lf 2751602697)) (lf 7315365933) (lf 15906611405) (lf 974931)) (node (node (lf 117108525670547) (lf 11275624488) (lf 117108525670547) (lf 117108525670547)) (lf 12148170899) (lf 1761367) (lf 1153060609606910172)) (node (node (lf 88521223348365) (lf 123157516910646) (lf 88521223348365) (lf 88521223348365)) (lf 68723570860061) (lf 15101255887) (lf 3522845)) (node (node (lf 125906229469349) (lf 139653278580836) (lf 125906229469349) (lf 125906229469349)) (lf 55531042021381) (lf 909419) (lf 3293521)))) (node (node (node (node (lf 1597587) (lf 3514795) (lf 1597587) (lf 1597587)) (node (lf 100616656707719) (lf 139654889193596) (lf 100616656707719) (lf 100616656707719)) (lf 15503777927) (lf 132507057627309)) (node (node (lf 918828891648401540) (lf 126453501706256) (lf 918828891648401540) (lf 918828891648401540)) (lf 7449468967) (lf 62127843418129) (lf 8389566549)) (node (node (lf 84023517546408279781031942) (lf 1925155) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 846777897163571348) (lf 1810651) (lf 141304358969569)) (node (node (lf 1318945) (lf 1925187) (lf 1318945) (lf 1318945)) (lf 1135011022429847708) (lf 17248821469) (lf 3309867))) (node (node (node (lf 13221601413) (lf 3211631) (lf 13221601413) (lf 13221601413)) (lf 1333091880732508196) (lf 1695949) (lf 110621361574202983892762670)) (node (node (lf 6493974569610265067656) (lf 123155772080156) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3288719401) (lf 16174948497) (lf 206716307161204)) (node (node (lf 270359) (lf 117659019165736) (lf 270359) (lf 270359)) (lf 855785096552530086) (lf 68725718556749) (lf 3318163)) (node (node (lf 88521357631633) (lf 15772319828) (lf 88521357631633) (lf 88521357631633)) (lf 105015911309471) (lf 56631493189671) (lf 3522871))) (node (node (node (lf 13355786375) (lf 3424633) (lf 13355786375) (lf 13355786375)) (lf 1433763) (lf 7315497029) (lf 1657386792661942320)) (node (node (lf 1946329107) (lf 116558836432926) (lf 1946329107) (lf 1946329107)) (lf 132503030800529) (lf 8043744303020015894674) (lf 2072701)) (node (node (lf 120407194837147) (lf 125356405981236) (lf 120407194837147) (lf 120407194837147)) (lf 4228341787) (lf 123709890928797) (lf 3293463)) (node (node (lf 29140078370853) (lf 15033262176) (lf 29140078370853) (lf 29140078370853)) (lf 175925887369248) (lf 1974501) (lf 3211591))) (node (node (node (lf 11342520455) (lf 3441023) (lf 11342520455) (lf 11342520455)) (lf 12685025453) (lf 1695823) (lf 1007667)) (node (node (lf 117110136348821) (lf 12215148598) (lf 117110136348821) (lf 117110136348821)) (lf 33538661834789) (lf 14430134471) (lf 1153060608667254972)) (node (node (lf 6936696433977169445004) (lf 15772074038) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 4094009373) (lf 15101190303) (lf 3522847)) (node (node (lf 6641602578041397330052) (lf 136354877866086) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 13758931077) (lf 1958123) (lf 3408215))))) (node (node (node (node (node (lf 286739) (lf 3211609) (lf 286739) (lf 286739)) (node (lf 56628003282983) (lf 16643981419) (lf 56628003282983) (lf 56628003282983)) (lf 8412670172895966150788) (lf 62129722662989)) (node (node (lf 1155085) (lf 86871082516496) (lf 1155085) (lf 1155085)) (lf 15906218149) (lf 5302181903) (lf 2056403)) (node (node (lf 2080563219) (lf 14227767331) (lf 2080563219) (lf 2080563219)) (lf 11363716796102272647188) (lf 8120885333) (lf 1720444884832075838)) (node (node (lf 8117414157133615890572) (lf 14227767363) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 68723570810909) (lf 17114521807) (lf 3227943))) (node (node (node (lf 4630585349) (lf 3457381) (lf 4630585349) (lf 4630585349)) (lf 127005338427527) (lf 13356277897) (lf 9298240007368015970476)) (node (node (lf 43432789811215) (lf 139647641436176) (lf 43432789811215) (lf 43432789811215)) (lf 11879702695) (lf 16174948559) (lf 8523817079)) (node (node (lf 118208171532423) (lf 16643981347) (lf 118208171532423) (lf 118208171532423)) (lf 11437260579116744491030) (lf 1794203) (lf 141303956250849)) (node (node (lf 270367) (lf 16643981379) (lf 270367) (lf 270367)) (lf 4228309039) (lf 8634112179769926238370) (lf 3375413))) (node (node (node (lf 1105927) (lf 3441009) (lf 1105927) (lf 1105927)) (lf 11879653543) (lf 1794255) (lf 140203773255855)) (node (node (lf 7674638256168252833928) (lf 131951865233436) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288702993) (lf 5704933395) (lf 8389615707)) (node (node (lf 270345) (lf 15771959336) (lf 270345) (lf 270345)) (lf 101717107974313) (lf 105181121531399715726983196) (lf 3514795)) (node (node (lf 123156108132508) (lf 123159664394326) (lf 123156108132508) (lf 123156108132508)) (lf 140200551833759) (lf 1071983720075411622) (lf 3408193))) (node (node (node (lf 13356032135) (lf 3219847) (lf 13356032135) (lf 13356032135)) (lf 1053944579064430754) (lf 14027432133) (lf 9445818464107209818288)) (node (node (lf 5704491029) (lf 10604077086) (lf 5704491029) (lf 5704491029)) (lf 3691421747) (lf 102762974726246480931749908) (lf 14020088513050675347516)) (node (node (lf 1286173) (lf 136351522422836) (lf 1286173) (lf 1286173)) (lf 9224227824150620029082) (lf 121510330736797) (lf 3490073)) (node (node (lf 55528894341157) (lf 139653010145376) (lf 55528894341157) (lf 55528894341157)) (lf 811075) (lf 2040049) (lf 3195211)))) (node (node (node (node (lf 1204357) (lf 3277149) (lf 1204357) (lf 1204357)) (node (lf 56628540203047) (lf 17046683755) (lf 56628540203047) (lf 56628540203047)) (lf 56630687883271) (lf 68726792429645)) (node (node (lf 95117487743109) (lf 98965710602256) (lf 95117487743109) (lf 95117487743109)) (lf 8707709976289488437388) (lf 1695943) (lf 1728691)) (node (node (lf 5838725143) (lf 15033172003) (lf 5838725143) (lf 5838725143)) (lf 101716973740181) (lf 991319) (lf 17249067199)) (node (node (lf 10551816850933027127318) (lf 15033172035) (lf 10551816850933027127318) (lf 10551816850933027127318)) (lf 139100906021045) (lf 1008926177661403294) (lf 3457321))) (node (node (node (lf 4630814725) (lf 3424615) (lf 4630814725) (lf 4630814725)) (lf 8486285992611741450374) (lf 1613961) (lf 62129856897071)) (node (node (lf 113809185431687) (lf 92369446043676) (lf 113809185431687) (lf 113809185431687)) (lf 12819226791) (lf 15101206733) (lf 8523800679)) (node (node (lf 963857191810515078) (lf 17046683683) (lf 963857191810515078) (lf 963857191810515078)) (lf 11437512784544503480342) (lf 68725718605909) (lf 1157564758855909600)) (node (node (lf 270365) (lf 17046683715) (lf 270365) (lf 270365)) (lf 8523341871) (lf 13134604257418382426148) (lf 3506485))) (node (node (node (lf 4764852231) (lf 3539313) (lf 4764852231) (lf 4764852231)) (lf 6789194545579406164104) (lf 1053962173398220994) (lf 1974385)) (node (node (lf 10134659219) (lf 10603487262) (lf 10134659219) (lf 10134659219)) (lf 62125695639569) (lf 102157552558725185994768402) (lf 8255135803)) (node (node (lf 32437673631771) (lf 139649252048936) (lf 32437673631771) (lf 32437673631771)) (lf 101717040857256) (lf 139103322218715) (lf 3227913)) (node (node (lf 417827) (lf 15772336214) (lf 417827) (lf 417827)) (lf 4228358177) (lf 16712081639) (lf 3522881))) (node (node (node (lf 2751537159) (lf 3441021) (lf 2751537159) (lf 2751537159)) (lf 7315267629) (lf 14832738501) (lf 958515)) (node (node (lf 29139004465157) (lf 138549069316126) (lf 29139004465157) (lf 29139004465157)) (lf 3691405331) (lf 117112082825364) (lf 141304224768221)) (node (node (lf 85837127663781805736280084) (lf 13087719478) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 8389107771) (lf 15101288663) (lf 3293467)) (node (node (lf 88255274414894044026257412) (lf 131956697071716) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1859779) (lf 1117024664420122792) (lf 3342667)))) (node (node (node (node (lf 1335431) (lf 3408225) (lf 1335431) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 139654083887216) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 13893165191) (lf 139104396091621)) (node (node (lf 112711552868493) (lf 117657408552976) (lf 112711552868493) (lf 112711552868493)) (lf 7449485359) (lf 62128917192783) (lf 8121131093)) (node (node (lf 47832446984211) (lf 15435874339) (lf 47832446984211) (lf 47832446984211)) (lf 101716973625493) (lf 1549304248956272724) (lf 141304359002353)) (node (node (lf 87421577519247) (lf 15435874371) (lf 87421577519247) (lf 87421577519247)) (lf 139100905971869) (lf 1843297) (lf 3195179))) (node (node (node (lf 13221568645) (lf 3178861) (lf 13221568645) (lf 13221568645)) (lf 26940786663433) (lf 745551) (lf 69826438291503)) (node (node (lf 1187857) (lf 13087506460) (lf 1187857) (lf 1187857)) (lf 16040583343) (lf 123709085556881) (lf 7986798647)) (node (node (lf 1543675913) (lf 11274838056) (lf 1543675913) (lf 1543675913)) (lf 105015777091735) (lf 68725987057741) (lf 3227907)) (node (node (lf 270353) (lf 125358553464916) (lf 270353) (lf 270353)) (lf 69823216672815) (lf 15906676901) (lf 3424567))) (node (node (node (lf 9597689991) (lf 3252619) (lf 9597689991) (lf 9597689991)) (lf 1417379) (lf 7315529805) (lf 62129722499121)) (node (node (lf 12013723795) (lf 100066161770526) (lf 12013723795) (lf 12013723795)) (lf 132503030849681) (lf 14698602707) (lf 17114816731)) (node (node (lf 10404369013426501148690) (lf 116560312827956) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 4228358203) (lf 139103053766813) (lf 3457297)) (node (node (lf 1466531) (lf 139652339056726) (lf 1466531) (lf 1466531)) (lf 175926021685280) (lf 16711999657) (lf 3293509))) (node (node (node (lf 9740061023700435124228) (lf 3359103) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 7315234829) (lf 14832738445) (lf 974899)) (node (node (lf 117110136283283) (lf 12080021539) (lf 117110136283283) (lf 117110136283283)) (lf 12282388627) (lf 5839052823) (lf 1153060609606910140)) (node (node (lf 103914654638229) (lf 125356540198966) (lf 103914654638229) (lf 103914654638229)) (lf 4094074925) (lf 17114603735) (lf 3359007)) (node (node (lf 99517413499013) (lf 15435915366) (lf 99517413499013) (lf 99517413499013)) (lf 11953868503918561476612) (lf 876643) (lf 3227987)))) (node (node (node (node (lf 873787397950718084) (lf 3539297) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005875314855) (lf 127007486173319) (lf 139104127590605)) (node (node (lf 918828892453707908) (lf 15771762704) (lf 918828892453707908) (lf 918828892453707908)) (lf 4228243471) (lf 62128917192721) (lf 8389566517)) (node (node (lf 100615985488019) (lf 1335403) (lf 100615985488019) (lf 100615985488019)) (lf 828761849185206420) (lf 16846135515) (lf 141304358904033)) (node (node (lf 2214846493) (lf 1597547) (lf 2214846493) (lf 2214846493)) (lf 1564735) (lf 15101206689) (lf 3326251))) (node (node (node (lf 11074183301) (lf 3285391) (lf 11074183301) (lf 11074183301)) (lf 1333088032240467976) (lf 1679555) (lf 140203907735727)) (node (node (lf 7674566190327676371080) (lf 125354795368476) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3288719377) (lf 132506252353681) (lf 17249018041)) (node (node (lf 188425) (lf 123156577386536) (lf 188425) (lf 188425)) (lf 855785096552530070) (lf 68725718556701) (lf 3326211)) (node (node (lf 123705863954589) (lf 131955623329876) (lf 123705863954589) (lf 123705863954589)) (lf 140200551866551) (lf 13208400242012121219142) (lf 3391803))) (node (node (node (lf 10134610055) (lf 3449251) (lf 10134610055) (lf 10134610055)) (lf 1532079) (lf 5167947789) (lf 1657386792527724592)) (node (node (lf 3556941843) (lf 117658348077086) (lf 3556941843) (lf 3556941843)) (lf 797232803100295312) (lf 1744981) (lf 68727732019261)) (node (node (lf 102814874558611) (lf 126455917625396) (lf 102814874558611) (lf 102814874558611)) (lf 94905178124558541550665754) (lf 139103322218701) (lf 3375385)) (node (node (lf 55528357437477) (lf 15772418144) (lf 55528357437477) (lf 55528357437477)) (lf 1597507) (lf 16175112361) (lf 3227975))) (node (node (node (lf 92918464454789) (lf 3473791) (lf 92918464454789) (lf 92918464454789)) (lf 11879686285) (lf 5436465223) (lf 811059)) (node (node (lf 117110136283269) (lf 548899) (lf 117110136283269) (lf 117110136283269)) (lf 33538661720085) (lf 14430134423) (lf 2089087)) (node (node (lf 8117288054694580748428) (lf 131953610063926) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 8389107757) (lf 17114603679) (lf 3178789)) (node (node (lf 8412490009117514285188) (lf 138553901154406) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 15369674949) (lf 1925347) (lf 3424599))))) (node (node (node (node (node (lf 548883) (lf 3293529) (lf 548883) (lf 548883)) (node (lf 30239321546759) (lf 16644923512) (lf 30239321546759) (lf 30239321546759)) (lf 1630279) (lf 62129722662957)) (node (node (lf 9887797121270329483268) (lf 9663963152) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12684992653) (lf 7449731087) (lf 2056371)) (node (node (lf 3691175955) (lf 14228414548) (lf 3691175955) (lf 3691175955)) (lf 93091568025196665124454420) (lf 712789) (lf 1720444884563640382)) (node (node (lf 1302559) (lf 14228676692) (lf 1302559) (lf 1302559)) (lf 68723570745373) (lf 14430101663) (lf 3375401))) (node (node (node (lf 4630618117) (lf 3539301) (lf 4630618117) (lf 4630618117)) (lf 127005875298439) (lf 1712327) (lf 1957999)) (node (node (lf 9961593105863934074886) (lf 86871887822876) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12819243183) (lf 14027448465) (lf 8121147495)) (node (node (lf 118209782210711) (lf 16644333688) (lf 118209782210711) (lf 118209782210711)) (lf 11437512784544503578662) (lf 1810525) (lf 1157564759124410608)) (node (node (lf 6509830175) (lf 16644595832) (lf 6509830175) (lf 6509830175)) (lf 4228309023) (lf 1876069) (lf 3391797))) (node (node (node (lf 1006706695) (lf 3457393) (lf 1006706695) (lf 1006706695)) (lf 101716168335497) (lf 1925327) (lf 8855513644349823500462)) (node (node (lf 1204243) (lf 136349911810076) (lf 1204243) (lf 1204243)) (lf 7583703085) (lf 6107619411) (lf 8389615675)) (node (node (lf 1261025489326342152) (lf 131952670539816) (lf 1261025489326342152) (lf 1261025489326342152)) (lf 136901614297269) (lf 105181121517887267174711324) (lf 3547567)) (node (node (lf 1335331) (lf 125358687682646) (lf 1335331) (lf 1335331)) (lf 860289795624386718) (lf 16175128805) (lf 3440961))) (node (node (node (lf 7305658333200028598407) (lf 3375485) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1417261) (lf 14832771277) (lf 974965)) (node (node (lf 3556941829) (lf 15771877406) (lf 3556941829) (lf 3556941829)) (lf 3959857203) (lf 121510330671253) (lf 14020088513050675216444)) (node (node (lf 33537051025429) (lf 138550545711156) (lf 33537051025429) (lf 33537051025429)) (lf 1548349) (lf 139103053717661) (lf 3522841)) (node (node (lf 55528894275589) (lf 126459138850916) (lf 55528894275589) (lf 55528894275589)) (lf 1614019) (lf 16712081577) (lf 3244363)))) (node (node (node (node (lf 1335429) (lf 3293533) (lf 1335429) (lf 1335429)) (node (lf 56628540137479) (lf 17047576702) (lf 56628540137479) (lf 56628540137479)) (lf 12027664488512300269574) (lf 68726792429613)) (node (node (lf 112709673787525) (lf 100065222246416) (lf 112709673787525) (lf 112709673787525)) (lf 1433647) (lf 1958095) (lf 137454121795762)) (node (node (lf 3691175943) (lf 15033720928) (lf 3691175943) (lf 3691175943)) (lf 103915996995749) (lf 794709) (lf 17114718399)) (node (node (lf 10551816850933027094542) (lf 15033983072) (lf 10551816850933027094542) (lf 10551816850933027094542)) (lf 139100906021021) (lf 1144037465285902494) (lf 3506473))) (node (node (node (lf 9463472261) (lf 3457383) (lf 9463472261) (lf 9463472261)) (lf 1384489) (lf 1712265) (lf 69826572574799)) (node (node (lf 96217938927759) (lf 98966515908636) (lf 96217938927759) (lf 96217938927759)) (lf 11745419407) (lf 16174948557) (lf 8523800663)) (node (node (lf 963870386419851410) (lf 17046986878) (lf 963870386419851410) (lf 963870386419851410)) (lf 93696104730988573316399126) (lf 68725718605853) (lf 3162371)) (node (node (lf 6509830173) (lf 17047249022) (lf 6509830173) (lf 6509830173)) (lf 8523341855) (lf 13134604253569890156580) (lf 3522869))) (node (node (node (lf 2617434119) (lf 3359091) (lf 2617434119) (lf 2617434119)) (lf 385069) (lf 1679437) (lf 62129856946257)) (node (node (lf 12013707411) (lf 10940039198) (lf 12013707411) (lf 12013707411)) (lf 7583703057) (lf 14430150867) (lf 17114833147)) (node (node (lf 50029859676187) (lf 100067638165556) (lf 50029859676187) (lf 50029859676187)) (lf 136351858475188) (lf 123709890977949) (lf 3178765)) (node (node (lf 811043) (lf 131955757547606) (lf 811043) (lf 811043)) (lf 4228259873) (lf 1974503) (lf 3547567))) (node (node (node (lf 1140924421) (lf 3473789) (lf 1140924421) (lf 1140924421)) (lf 4094009381) (lf 15906480325) (lf 1007735)) (node (node (lf 46732801187861) (lf 139648580960286) (lf 46732801187861) (lf 46732801187861)) (lf 12282405043) (lf 990909030104334484) (lf 141304224768189)) (node (node (lf 85837127663781805736230924) (lf 116560447045686) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 33539064504349) (lf 17114603739) (lf 3391773)) (node (node (lf 99517413531813) (lf 136354743648356) (lf 99517413531813) (lf 99517413531813)) (lf 1613893) (lf 1925227) (lf 3178833)))) (node (node (node (node (lf 1597575) (lf 3473761) (lf 1597575) (lf 1597575)) (node (lf 100617059377319) (lf 138555109113976) (lf 100617059377319) (lf 100617059377319)) (lf 15503909063) (lf 139104396091597)) (node (node (lf 112710479093893) (lf 123154966773776) (lf 112710479093893) (lf 112710479093893)) (lf 4228243495) (lf 62127843434513) (lf 8121131061)) (node (node (lf 47832447049751) (lf 15436374118) (lf 47832447049751) (lf 47832447049751)) (lf 103915996881045) (lf 1794139) (lf 141304359002337)) (node (node (lf 105014032031887) (lf 15436636262) (lf 105014032031887) (lf 105014032031887)) (lf 139100905906333) (lf 6510321745) (lf 3244331))) (node (node (node (lf 10000375941) (lf 3309933) (lf 10000375941) (lf 10000375941)) (lf 26940786647049) (lf 745539) (lf 110620845065368920025317422)) (node (node (lf 82209907429036952849072136) (lf 116558702215196) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 16040452239) (lf 16175079633) (lf 7986667575)) (node (node (lf 188437) (lf 13087604776) (lf 188437) (lf 188437)) (lf 101717107859607) (lf 53332555702301) (lf 3252619)) (node (node (lf 794657) (lf 126458065109076) (lf 794657) (lf 794657)) (lf 69823216672799) (lf 1062975421309026468) (lf 3473719))) (node (node (node (lf 10134560903) (lf 3375481) (lf 10134560903) (lf 10134560903)) (lf 1532077) (lf 5436448781) (lf 1657386792662171728)) (node (node (lf 7748434236364146507923) (lf 10603749406) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 97318390276241) (lf 14430134419) (lf 17114816699)) (node (node (lf 87421711769747) (lf 117659824472116) (lf 87421711769747) (lf 87421711769747)) (lf 4094124083) (lf 123709890928845) (lf 3522833)) (node (node (lf 1859747) (lf 125359358771296) (lf 1859747) (lf 1859747)) (lf 1441185969645944864) (lf 1892521) (lf 3342661))) (node (node (node (lf 92918464454791) (lf 3383707) (lf 92918464454791) (lf 92918464454791)) (lf 90673421238059478307602444) (lf 15906480269) (lf 1007715)) (node (node (lf 99516339626117) (lf 12080930868) (lf 99516339626117) (lf 99516339626117)) (lf 12550824083) (lf 47834326425623) (lf 1153060609606779068)) (node (node (lf 103914654638221) (lf 126456051843126) (lf 103914654638221) (lf 103914654638221)) (lf 4094074909) (lf 15101255839) (lf 3408159)) (node (node (lf 125906229502117) (lf 15772467302) (lf 125906229502117) (lf 125906229502117)) (lf 14295867589) (lf 1007723) (lf 3391829)))) (node (node (node (node (lf 1089541) (lf 3375461) (lf 1089541) (lf 1089541)) (lf 127004935774343) (lf 127008023044231) (lf 130307497500845)) (node (node (lf 1171471) (lf 131951059927056) (lf 1171471) (lf 1171471)) (lf 7449600047) (lf 12396644407632502292496) (lf 7852564565)) (node (node (lf 118208171532435) (lf 1925283) (lf 118208171532435) (lf 118208171532435)) (lf 846776247694688404) (lf 14832853147) (lf 141304224751857)) (node (node (lf 18144022470673) (lf 1925315) (lf 18144022470673) (lf 18144022470673)) (lf 4228341815) (lf 17248821409) (lf 3522861))) (node (node (node (lf 13221666949) (lf 3342703) (lf 13221666949) (lf 13221666949)) (lf 1333091880732508168) (lf 1794253) (lf 140203773452495)) (node (node (lf 7674638247921714299016) (lf 126454307012636) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7583703087) (lf 8855446076609906966672) (lf 17181909176)) (node (node (lf 2214764553) (lf 125355600674856) (lf 2214764553) (lf 2214764553)) (lf 828762948696850582) (lf 68725718491165) (lf 3350935)) (node (node (lf 123705863954577) (lf 136353669906516) (lf 123705863954577) (lf 123705863954577)) (lf 140200551866527) (lf 13208400242012121219110) (lf 3277117))) (node (node (node (lf 11208351879) (lf 3473785) (lf 11208351879) (lf 11208351879)) (lf 1925295) (lf 7315628109) (lf 16175194349)) (node (node (lf 5704425491) (lf 123155906297886) (lf 5704425491) (lf 5704425491)) (lf 1080961229026328744) (lf 6241820755) (lf 68727731888189)) (node (node (lf 102815008776339) (lf 12080472116) (lf 102815008776339) (lf 102815008776339)) (lf 12819341499) (lf 123709890863261) (lf 3408153)) (node (node (lf 29139809902597) (lf 131956428636256) (lf 29139809902597) (lf 29139809902597)) (lf 565315) (lf 2040037) (lf 3293511))) (node (node (node (lf 9731907717) (lf 3506559) (lf 9731907717) (lf 9731907717)) (lf 15906250925) (lf 7449747535) (lf 679987)) (node (node (lf 810733704834072708) (lf 1597475) (lf 810733704834072708) (lf 810733704834072708)) (lf 11363464594523139899412) (lf 118211661586583) (lf 1720444884832141422)) (node (node (lf 8117414157133615939732) (lf 136351656640566) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 8389107741) (lf 17114554583) (lf 3227941)) (node (node (lf 8412526037914533249156) (lf 139653412798566) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 14295801989) (lf 2056427) (lf 3473751))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28760d083a707a9 0xddc37c8567118d 0x13f42c64a1f86ce 0x163634685210686) (w 0x3dc0fa83910641 0x288e177833c9443 0x289607b81f10641 0xedc513c6c30e05)) (q (w 0x19e43814a298d62 0x21ac41046738ce6 0x26a515c8431043 0x3ac181409b88e2) (w 0x28b617286a308e3 0x1ec2517c8770ff1 0x21ac4344a3190ee 0x28d631487009467))) (q (q (w 0x113404e80ad017d 0x1c0c33d8328946f 0x1d1443d87b91473 0x1d0e3fe88010e86) (w 0x1bcc51dc68509d5 0x28fe1728328947b 0x1b3c3794a41822e 0x291643b88749487)) (q (w 0x1b9c3818a4790ce 0x5ea524c6c30d5e 0x51a525c15701e2 0x13b2526c1ad01ca) (w 0x294607e8a4f87fe 0x28cc4214a538d0a 0x295e32b86e314ab 0xddc52cc0e30605)))) (q (q (q (w 0x290a335c67f0cd6 0x259c4b48a5b8e26 0x18544da4a5d92ca 0x16f252fc9bd1382) (w 0x21ac3b74a618b46 0x21d443b88568edf 0x299643587c494c7 0x1a02533c6cf0ded)) (q (w 0x1bda427c749109e 0x29a638b86cf0726 0x1e523d4c85d0f51 0x28c43d24a6b90ca) (w 0x29be1e2833c94db 0x20623fbc86b0fed 0x29943d348199036 0x29ce17f83d114e3))) (q (q (w 0x29d63a087a70609 0x13a253bc4170a05 0x1b3c37a4a7987ee 0x29f61d4870294f7) (w 0x299a53fc8770f85 0x21dc4334a818e2e 0x2a1651887c29507 0xc22543c3d9064e)) (q (w 0xf4433687c70f52 0xa641934a7394e6 0xfdc278429d853a 0x2a2e3d883269513) (w 0xc12546c4b70b41 0x1bfc1dc4a8f85ca 0xbfa548c67b05ce 0x210217fc3090cda))))) (q (q (q (q (w 0x196c414830990ee 0x185630a86fa9527 0x1dc239dc73b0eb5 0x20443f547458e8a) (w 0x1d6e12884390f36 0xc6a3b8c21b067d 0x2a5e07a8a9585e6 0xc8254cc4190039)) (q (w 0x1cfc3ce4a9b83de 0x21ac42c479d84a2 0x133c2754a9d8f4e 0x2a8633e85ae953f) (w 0x2862551c3950ded 0x159c2754aa58d5e 0x2aa613c8264954f 0x72555c86b0f4d))) (q (q (w 0x1bea4d3c927134e 0x2abe2b48aad8c2e 0x13c2558c4190a05 0x2ace1fb856501e6) (w 0x99255ac3950635 0x29fc43a4ab7877a 0xf6a55dc3d91573 0xfa454c4abd94e2)) (q (w 0x2afe34685029533 0x216a560c6010df5 0x2b163e38ac390ba 0x2b261ec8ac78d76) (w 0x207c565c8771051 0x2b3e3648702959b 0x942568c68d067d 0x1564540479b8f36)))) (q (q (q (w 0xc26184887495a7 0x15845514ad58e02 0x2b6607d831a95af 0x2b6e3568ab91469) (w 0x236646788d90039 0x23ea56ec53902dd 0x2b7e0e981d5067e 0xf5255ac2ef1569)) (q (w 0x1ea44364ae1950a 0xe14373830315c7 0x2b9634e80e30a72 0x1b9a573c85d10d9) (w 0x2bae17f8ae995c6 0x7841658abd05fd 0x2bbe29c86e695db 0x2a22578c51d0d1d))) (q (q (w 0xea41934af38aca 0xea4570832695eb 0x29944344af78d62 0x1e2257cc3d514cb) (w 0x8ec57dc7a710d6 0x2bf60f082cb0602 0x2bfe3c5885d0f8d 0x1bb634786ed09d5)) (q (w 0x1eec27c87471005 0x2c0e117834c9603 0x1ff2582c1d90475 0x21743da47fd90ba) (w 0xc9c583c87b0f6b 0x215439a4b098e06 0x2c3600487971617 0x1e2a587c39304c9)))))) (q (q (q (q (q (w 0x2c46422878b90ba 0xc6c1c6c38d161d 0x2458587e6961f 0x21a43734b0b8872) (w 0x1ec41954b138e82 0xb941804b158e92 0x2c6643486e4962f 0x16b258dc8550fcd)) (q (w 0xbbc18e4b1d8cee 0x1d263a48a8a963f 0x2a1e35883a9150d 0xf62545c6b115e9) (w 0x19f41934b218752 0x2c9617283269647 0xe5c1324b278d62 0x7842d7438f871e))) (q (q (w 0x1cf639f873c9653 0x99239fc2f301ad 0xc7418d83bb0502 0x2002595c2ef1446) (w 0x3c454a48019036 0x2cb63608702952b 0x2ad2597c1e10475 0x1b0c3714b3181ee)) (q (w 0x2c9e1d48b269667 0x25f259ac6d10d1d 0x1b9a59bc9750c06 0x29c41ea4b3995f2) (w 0x290259ec3031677 0x1b5c1324a418d6e 0x2d0653286e4967f 0x2d0e1bc869d07b6)))) (q (q (q (w 0x1b925a2c2cb047d 0x1d0458c4b478c16 0x2d2632886e49633 0x2d0a3b3c7470ecd) (w 0x30a5a5c2cb0c06 0x39445740b38166 0x1cdc39a8008969b 0x1cde3ce883e8e6b)) (q (w 0xf625a7c37d06da 0xbbc18c4b518572 0x1e463a3879096a7 0xc9c3ddc7470f75) (w 0x2d5e0758a8e96ab 0x9423a3c7470f5d 0x7dc5a947af961a 0x2c7e1a38b1e961b))) (q (q (w 0x16aa3cbc79704a1 0x1f9c21c4b598cee 0xe441c582648fcf 0x2d6e53286ea8717) (w 0x205c423c849108d 0x1c4c38c8a12902f 0x286c38f8a1496bb 0x1a1c18f4b5f96ba)) (q (w 0x2d8e1658b2e96c3 0xc6a5b2c8210f11 0xa0418d4b67807a 0x1a8c075830496d3) (w 0x2d360758b4c96d7 0x288a5b6c34716a5 0x42c1964b6f868e 0x19ec3814b718d62))))) (q (q (q (q (w 0x2257acaf516e7 0x2dc2397c7310e5e 0x1f141ed4731876e 0x2dd6424878c96e3) (w 0x2daa59fc5ff167d 0x1d825bbc1c9039a 0x1b3c388476190ba 0xcb433a832496f3)) (q (w 0xcb653f87f8864b 0x74c11482ef161d 0x1a741bc86e48ff3 0x2c3e04880c094ff) (w 0xc0c5bdc67b0dcd 0x1d043d3886916fb 0x1e9e16c80c08e83 0x1a3a434c40309e1))) (q (q (w 0x35a5bfc4d305ea 0x2df25c0c0f302ae 0x2e0e34e88710f5a 0x1ec45c2c8770f0d) (w 0x2e1e0ad817e8f63 0x1c0a59dcb3b0601 0x180c3714b89875e 0x2e3629386e29717)) (q (w 0xf6a5c7c3af144d 0x21244374b918592 0x2d8c33d878d0dca 0x180c1bc869d15fa) (w 0x2e4e140839a8f1b 0x1bfc5cac3090cb1 0x25542838956972f 0x2e6e53683029733)))) (q (q (q (w 0x2e761ec8a850649 0x26ca5cfc5071381 0x27525d0c9c50a0e 0xfbc2784ba38a0e) (w 0x2e9e3c8823a974b 0xf6a5d4c4cf09d9 0x16aa5d5c37f035a 0x21dc40f4bad8ce2)) (q (w 0x2ec633e85ac975f 0x2b5432c4bb3860a 0x6400a812c95ab 0x1a1c13c8318976b) (w 0x1bfa5dbc27f0dea 0x12e42184bb98c52 0x5340a7875a9777 0x21d65d78874977b))) (q (q (w 0x21ea5d7c3090cb5 0x29ac3c14bbf90ba 0xb7a535c21504a2 0x2f0615383c904ae) (w 0x2f0e12982570791 0x2f16006800b0259 0xc6c17982ef025d 0x2ed40ff81fd0502)) (q (w 0x2b9c4114bb5978a 0x2db25e4c6e5178f 0x140a5b3c2ef16ce 0x2f360908bcb89ae) (w 0x20a25e7c121134d 0x180c2df86e51506 0xc62541c6990b46 0x95e12b82f103fa))))))) (q (q (q (q (q (q (w 0x2f460318065067d 0x2d4c066803d134d 0x1d6a5e9c2ef0636 0x21125eac6330c6a) (w 0x2f5e416865910ba 0x2b4419e82ad0459 0x2f5c2df4bd98d1a 0x1b0c3148a8297af)) (q (w 0x18a43018bd69507 0x19ec1974bdb8b46 0x212443d87b70e12 0xcbe416882f10ba) (w 0x16f2384ca2b0cb1 0x12b42d04bdd8cee 0x16fa5f0c55d17bf 0x21744114be3865e))) (q (q (w 0x2f962f28a029047 0x20b25f3c6010de9 0xc5c2db4bbf977e 0x20be424882e97d3) (w 0x20a25f5c55f0b41 0x17944de4829970a 0x28405187ae970b 0x6340c7814d0296)) (q (w 0x180c37240a1833e 0x67e42488248147 0xc7418d835f1725 0xe74081833c904b) (w 0x2fb6111833a9727 0xd9242dcae710b5 0xfbc2d7436582b2 0xc4019832095cf)))) (q (q (q (w 0x2fc60ac817e97df 0x26da5f9c6f51415 0x2aa25fac9bd0c52 0x295432e4aa9854e) (w 0x1a2c18e4bf78dc6 0x2fe623485a08d17 0x27ea39ec73d0011 0x12e40614bfb8412)) (q (w 0x2ffe05480c297fb 0xf22600c6af1711 0xebc5244c0386be 0x2ade1e18ab69493) (w 0xc72602c25d0735 0xac419d4c0783f2 0x302636783c30e22 0xbbc51182ad067d))) (q (q (w 0xf5c55c87069817 0x302c1324c0d8c52 0x168c2df4c0f8da6 0x288c6058c029823) (w 0x2da65b4831c9807 0x304e43f880109f1 0x303260ac2cb1819 0xe741a04c17875e)) (q (w 0x18a432c4c198402 0xb2c164889e9837 0x1f363e787cc983b 0x61260fcab71445) (w 0x168c2e04c218072 0x180436086f89847 0x309e13c82de984b 0xc6c6058b2b1805))))) (q (q (q (q (w 0x1b0c3734c2985de 0xbbc604838c9857 0x13b41fe81fc9813 0x17c05d4c2d863a) (w 0x3443474c2f80b2 0x4c4009812e9863 0x4c6030833a825f 0x13aa416c85d1059)) (q (w 0x101c5dd485d8ab2 0x30d63178bbc9867 0x1bca3bdc7cf0ef5 0x1b0c3804c378b66) (w 0x2a963548aa49873 0x30ee4c0837f1161 0x30f64fe837f117d 0x2c6e21c8b1b0fa5))) (q (q (w 0x2aea61fc7cd07b1 0x7f2620cb8f075e 0x26a621c0390506 0x744621409b8076) (w 0x8ae0e9822a9887 0x192a36cc5ff0db1 0xfa4210464b8bf6 0x191e2fd86468843)) (q (w 0x136a2d2c3ed0b49 0xf9c20244db87d6 0x8a60e98228880b 0x1922116c1d30459) (w 0x17e431146498bf6 0x18962fc86248c47 0x7ea0fec1d103f9 0x7440ff41fb83a2)))) (q (q (q (w 0x2aa60e88aa883ff 0x1842309c5f10c25 0x72c10846118be2 0x8560e582148423) (w 0x1332109c1cb0425 0xf8420744cd87c6 0x10461f08410881f 0x18e20f4c1c903d1)) (q (w 0xf7c1fa46398be6 0x18ee2f9863a87eb 0x7aa31bc5f30c6d 0x7240f641eb8392) (w 0x2a3e34b8a8e83db 0x2d9a5abc6a316ad 0x1ab451a4b67868e 0x311e3528702988b))) (q (q (w 0x2e3a53ec6b114f9 0xe4c5db4c498d5e 0x312e3578a26976f 0x95a3a1c6b10e85) (w 0x1ac4197425784c2 0x2c263588b08865f 0x305260bc6b3182d 0x1ab46064c158d5a)) (q (w 0x31063578c40981b 0x2caa5eac5f317a9 0x1ad45f14b2b9816 0x28de00b8a3697c7) (w 0x1bfa548c2e51521 0x1ce40044c4d8d66 0x2639980088e73 0x942065c7590195)))))) (q (q (q (q (q (w 0x1e5412847338f26 0x9463cc82508eb3 0xa8a13bc79f04ed 0x1ef41ae42a38f42) (w 0x1e4e3f1843886bb 0x10e23cac7e50871 0x1fac21c47998fd2 0x10e63f684388f3f)) (q (w 0x1a02266c7f50999 0x214c34047a190a2 0x1dd643b87748d03 0xd72065c86b0195) (w 0x21ac3d0435d90d6 0x1d5642487548f43 0x1d92151c8490545 0x206c3bc47659036))) (q (q (w 0x1dce3e787728ef3 0x9da3abc7cf0ead 0x218c3ec42778f9e 0x1cce43187328f7b) (w 0x20223c9c8630f25 0x219400447cf90ca 0x1d6643287588013 0x1d323cac8650f29)) (q (w 0x21543bf474d90aa 0x1e1642a87848eff 0x1f723e9c8550fa5 0x215426647d990aa) (w 0x94641e8250899b 0x1d423ccc83d0f31 0x20443b647519022 0x1f5640887d48edb)))) (q (q (q (w 0x1fca3eec8110fbd 0x204440347df9022 0x1f96408880e8fc7 0x1e7a39cc8110e71) (w 0x267c00e479f9022 0x110e221801c8fd3 0x721f5c3eb0039 0x23fc00e43e787ce)) (q (w 0x1fb64ce801c8fd7 0x721eec3dd0039 0xfb400e43e987d2 0x10f621e801c87db) (w 0x72224c4490039 0x264c00e47f3926e 0x201e4c3801c8feb 0x72404c9ab0039))) (q (q (w 0x268c00e480f935e 0x206e4c5801c9023 0x7241ec96d0039 0x263c00e4849932e) (w 0x214e4a9801c90a3 0x7242ac8910039 0x6c226401d916a 0x218e481844c8037)) (q (w 0x1132008c0110899 0x247c4314017802e 0x1fa648f87e8889b 0x1faa2d2c1d70b49) (w 0x24743f647eb838e 0xf7648083dc8fdb 0x1fca1f6c1d707d9 0x244c3fa47f391e6))))) (q (q (q (q (w 0x201e48388068feb 0x203a404c92b1011 0x248c408480f925e 0x206e485881a9023) (w 0x212241ec8fb1079 0x243c4284849922e 0x214e47b885290a3 0x7242ac88910a9)) (q (w 0x1ab45ed401d9156 0x21963568a8290c7 0x28da435c6a115f9 0x19d454848778016) (w 0x22460f08bb29113 0x22d600b801107d5 0x16c247fcac707b5 0x2a84180490183c2))) (q (q (w 0x15e445a490383c2 0x134c26885f90c2e 0x22d62ac84eb147a 0xfaa48ec3af1591) (w 0x13ac27884d307fe 0xde4464491f8ab2 0xb9c3d7493786ee 0xc0c0ef895385d2)) (q (w 0xcc0fe496d85fe 0x240a4c3c31d16d2 0x240e3508aab1042 0x4400b801b134d) (w 0x20842d6498b940e 0xf6c33b87c5131f 0x1a840f086031696 0xf6c3a087c49327)))) (q (q (q (w 0x3bc35183770a7a 0x208c5d88300932f 0x1b94439886d0e8e 0x267634e81e10c06) (w 0x267e1d381170651 0xca2051c6990145 0x15e400b49a38f76 0xa2437b49ab8ade)) (q (w 0x1a1451bc623135f 0x13ac2788a8388de 0x2902548c559147a 0xe6c18d4aa1876e) (w 0x1b5e34386d716d2 0xb9435d8a9d0605 0x2bf655b833c953b 0xf525a5c3ef09d9))) (q (q (w 0xddc47f4ac5958a 0x2b1656286ba9763 0x1a4c4da4bb3875e 0x116c3ad4bdb8d2a) (w 0x16b42d785f104da 0x258c314895c989f 0xebc1d3898298a3 0x2b261678ac898a7)) (q (w 0x1bca62acac71439 0x1a4c4f84a37946e 0x1a5c4ad4c578d22 0x11bc51b4c598d26) (w 0x290c3678c5b89d2 0x2e6c5204c5d8ab2 0x19725cdc3a705ca 0x1cc24e82411622)))))))) (q (q (q (q (q (q (q (w 0x1b0c1bc899c9623 0x2c461668b1098bf 0x19dc3d5819f0b59 0x784350899d0602) (w 0xb941bc8c618c06 0x231c2b386fa98c7 0xc044df80e306ce 0x1e245558b57060a)) (q (w 0xb3458882410c02 0x9025abc2e500e6 0x1e2c1948305026a 0x1f143e38a311556) (w 0xb2c1d483d90f86 0x78435086b1036e 0x1dd40c64c6585ca 0xf640c087c30292))) (q (q (w 0x42c1d385690126 0x16242bf88eb1316 0xd9c1bb88c70b0a 0x319c55e830098cf) (w 0x6dc1658b571142 0x318c50b8c651432 0x2af60f086a105ca 0x1bec5abc5270b31)) (q (w 0x20643e483db06ce 0x904300878f16ea 0x6dc039849d1622 0x143c4df4c638596) (w 0x312633c56718cb 0x1bec31180930962 0x61c5e08bc318ce 0x1bdc2b389be9783)))) (q (q (q (w 0xcfc171868716d6 0x1a45e088eb024e 0x1e2c59782410402 0xf643e287c71556) (w 0x228416581b7073a 0x28444f781e118c6 0xddc46383671292 0x31a634386f69783)) (q (w 0x2cbc63382010676 0xebc1ec87c70f16 0x2daa635c2cb036e 0x159c3c489bf1556) (w 0x1a1c10086f70476 0x49c19e834105c6 0x231c5e08c6b11d6 0x27bc0f0836706ee))) (q (q (w 0x252450882cb1432 0x31ae1f784ee9783 0x231c48184cf0ace 0x3ac07187c5137e) (w 0x2f0457683db01b2 0x317c50b81b70596 0x284455e897f1432 0x1bda55ec94913de)) (q (w 0x16142bf898b0ad2 0xddc46383670d9e 0x133c6354bc192ca 0x26fc463890318ce) (w 0x36407580e30f8a 0xb2c5e08aed07b6 0x25244b28a11036e 0xb2c1bc89929783))))) (q (q (q (q (w 0x318262fc1b71327 0x285a4cec99d0cf6 0x259455e8bc118be 0x2af64a48a1113de) (w 0x2f060948c2f067d 0x8041ec8aff0475 0x2f4c511833f073a 0x7f44508bb71782)) (q (w 0x764621803d18c6 0x6dc1778b530636 0x1c025e0c9490596 0x1a0c36085c50c4e) (w 0x2edc14580c48d07 0x11cc32e86230926 0x1a0c37a86f70c02 0x82403489fb082e))) (q (q (w 0x8ec12088a10402 0x1f0c52286b118c6 0x1f2442387c70f16 0xb2c0db83a907b2) (w 0x1b2c53e4bd39422 0x41c39a879718c3 0x2a1c19482070406 0x7740f1831905c6)) (q (w 0x28c45228bd303b2 0xea435883d90f86 0x28144928bc112fe 0xb2c0db89ef134a) (w 0xc725e0ca111292 0x269c05d8c43006e 0x48409482a70566 0x2f4e1778c0b0676)))) (q (q (q (w 0x122c233851b1315 0x1662245c0bb018a 0x122c15480bd0926 0xca2245c52713c2) (w 0x36409a831d05c6 0x122c0428c4302de 0x1dbc3e18a310a4e 0xf6c3e588190f8a)) (q (w 0x284416589e1036e 0x1a45e9897f1292 0x31415480bc826b 0x1bcc51b84770962) (w 0x27ec20b8683026a 0x25fc1d486b10412 0x2284100806917a6 0x231c631823b0482))) (q (q (w 0x1e2c3e18a45072a 0x2f041b383db0f8e 0x284416589e1036e 0xbb43d741359292) (w 0x8cc0368a8705d6 0x26fc34684ec950f 0x364072803b063a 0x21423a816f013a)) (q (w 0x140a01dc527118e 0x135c18e8bd3819a 0x1fc03c89a705e6 0x8244fd84170916) (w 0x28144928a87047e 0xa3c16581b7134a 0x122e4f08a1103b2 0x269c28780fd137d)))))) (q (q (q (q (q (w 0x302c18e81210252 0xec2454c6385de 0x20643c587c50ede 0x764631897f0f96) (w 0x284416583db0f8e 0x140a245c9e1036e 0x3640a38c678206 0x189c2e286890d16)) (q (w 0x1a0c37986010cb2 0x228424e85988d17 0x105c34585270916 0x8fc100820913f6) (w 0x25fc1d486b1150e 0x7640ee81e318c6 0x1e2c4238819026a 0x1f243e58a450ec2))) (q (q (w 0xf6c14787c30f8e 0xd9c1ca8393071a 0x281c50289251782 0xb2c0db89ef134a) (w 0x4d64f08a111292 0x2ec061846b1315 0xa9c15985850afe 0x1a44fd864116f2)) (q (w 0x1e2c11d82410412 0xe341ed897f0f8e 0xa3e50383671812 0x197403484930189) (w 0x1f243c588470482 0x1624475448b8f8e 0x122c345c3d9074e 0xa2c1428b5312fe)))) (q (q (q (w 0x18042398623176e 0xb2c1478a7b0dee 0xf6a147c6cf1422 0x29ec3e4848b86ce) (w 0x2c44120860116ea 0x6dc14788a100e6 0x2ea147ca110596 0x2ea543c2a70566)) (q (w 0x2a1c5bc82ab056e 0x261c20b8bd28557 0x82417984d713f6 0x1fc03c823f134e) (w 0x1dbc01d82ab00d2 0xf6c3e3878b0f8a 0xee4a482cb036e 0x2de415382b30181))) (q (q (w 0x11dc23486590c4e 0xec3798a370c02 0xf6c4bf87c9108e 0xe546048393071a) (w 0xb2c0db8a0706ce 0xa3c0ec86cf1422 0x16241e3403b9292 0x1f3434542ab96f2)) (q (w 0xaac3138659109a 0x25fc178862304a6 0x2d4c18c860108e6 0x1b3c5088a7b0dee) (w 0x18045ab86f28557 0x127442388190cba 0xf6c45087c90f96 0x76415583670076))))) (q (q (q (q (w 0x4d450c86cf051e 0x28444f081b70596 0xf418c403b9292 0x95e12b82f1026b) (w 0x78c147c7d107e9 0x12542d685ab0f26 0x19dc36285310a6a 0x211c05186eb0cba)) (q (w 0x1f143e488211466 0xb2c301869907b6 0x1242d18a6a8557 0x9042d683ad0752) (w 0x1e4441183d90476 0xace439886d0f9a 0x3ec1908c430309 0xade2938531137e))) (q (q (w 0x1a6436182b30dc5 0x16b433b86e28567 0x1a2e34c88211466 0x29c0a881050315) (w 0x10e43a9873511d6 0x1d643cb85890932 0x12432e847f0f3a 0x90432c829700e2)) (q (w 0x1e2442183d90476 0x286434587c50eee 0x180c4928b110566 0xaac1b6837d0596) (w 0x29e50289a5036e 0x54626284c31615 0x76419080fb18c9 0xdfc46382b7014e)))) (q (q (q (w 0x28140db82ab06ce 0x285c4f78949134a 0x2af450889e10076 0x188a01dc9d113c2) (w 0x6dc15540a7850a 0x81410587ae8317 0xade100823a8567 0x95e17882570635)) (q (w 0x16fa3a9c1070e69 0x1dde2d186290412 0x29ae24a84990871 0x1be2543c0f1100d) (w 0xc7c3118abd8d0e 0x61462180910126 0x2c4630286569617 0x30425abc6850a05))) (q (q (w 0x13f43474bb78412 0xbc6178836489fb 0x2f061db810b1471 0x26fa5e9c2cb07b5) (w 0x17cc32c4c638a26 0x72411d4c658be2 0x47c06b4c6b8396 0x3c40ab82f309ae)) (q (w 0x1e7c41b861298db 0x1c4036873c906f 0xbac083832898df 0x81c101879d0e7a) (w 0x90411f81e303ba 0x31ce176832898e3 0x31bc6384c75820e 0x2dd442f4c6f98ea))))))) (q (q (q (q (q (q (w 0x16ac3008a7a98e3 0xf7c1f28991135a 0x31de2bf898a98eb 0x1bda63ccb79091e) (w 0x9443df4c7b8da6 0x143c63143898712 0x2c2c145809a8f7f 0x3ec37c818509de)) (q (w 0x310c18f409b8ace 0x2c2e2b380fb030a 0x26e58586870135 0x170213cc27903f9) (w 0x31f62d18b0b8412 0xf7263fc3b70e0d 0x10c2640c0f501fa 0x26c4634c83882a))) (q (q (w 0x31ba04dc19b035e 0x28e2642c7bb0f22 0x321e35885030206 0x262a3bbc6b10eed) (w 0x3ec2754c8988da 0x1bda646c5671917 0x29ec63c8c8f88e6 0x158c53c4c798d9e)) (q (w 0x133c2c28c771923 0x325607e84ea9927 0x325e2c385811315 0x1ce264cc4cf1922) (w 0xea450c40db81b6 0x161c4c54c9b9926 0x326c6428a6b0a2e 0x27bc4d28a05124a)))) (q (q (q (w 0x286435884cf1922 0x53c5354c9b9926 0x42c1db818d190a 0x24943bd8c9b11d6) (w 0x231c4f789a5140a 0x286435884cf191a 0x7742d64c859926 0x19a433b86cb0f3a)) (q (w 0x1c0c327863114d6 0x23ac1db8c7f159e 0x32144138881192e 0x27bc4d28a05124a) (w 0x286435884cf1922 0x2a4c3bb464f9926 0x181461a4a938c52 0x211c32e865b0c0e))) (q (q (w 0x321c0c6820310fa 0x40c3dd877b0e62 0x309261ac3b70a06 0x166432e87030a4e) (w 0x30d440e884d1102 0x105c64c88eb076e 0x1ac43278a9313f6 0x27bc4d28a05124a)) (q (w 0x231c117864d0136 0x324c50c84cf191a 0x18a435685bc8c9f 0x105c4fd8a938b46) (w 0x29444d34c25880e 0x30945e685030252 0x23ac1d78c3f1066 0x2864327897f1932))))) (q (q (q (q (w 0x133c04d89ef1926 0x19343df851313a2 0x1f341ed409b845e 0x30d61d48c868c9f) (w 0xec4d38313149d 0x2f3428181c50252 0x309461a897f1932 0x133c6498a190e5a)) (q (w 0x2b2c522850f137e 0x27441ed87c31462 0x6dc289892713de 0x165404d8367072a) (w 0x203a01dc64d045e 0x26e5078011002e 0x30d6045807f0189 0x16f25ffc07917fd))) (q (q (w 0x312642c5a30c52 0x24405d4c9b894e 0xecc3814c9d8152 0x73c2d689108767) (w 0x43c3a94c9f8392 0x1d4e20b88be821f 0x2ef2650c10b0651 0x63c0c68c7f090e)) (q (w 0x1ee43da877910f6 0x1d723dac3b70d62 0x19ec0a38703148a 0x1ed43988329046a) (w 0x149c29b84eb01b2 0x1ed61db810b0d62 0x328e440877b0319 0x1eec652ca451471)))) (q (q (q (w 0xea40ec81d1026 0x14c4599403b8596 0x329e4b78981166e 0x26a4654c6030b55) (w 0x32ae1ef83e51322 0x1b8a656c6c30145 0x4945584caf8bee 0xdcc36386e69563)) (q (w 0x30d45ff89a69963 0x3d45a585aa97ff 0x10644fd89a70b46 0x32ce2678a51082e) (w 0x10c406c8069028d 0x40c4c583f709da 0x28642c285030afe 0x154c2b2898a996b))) (q (q (w 0x3ec26784eb0b0a 0x32dc1bf88c6996f 0x1bac37186c31432 0x26fc34c860313a2) (w 0x47c09289a6996f 0x2f3e0948bce9973 0x32e44758a2912fe 0x19742498cb50a06)) (q (w 0x291441188471966 0x219c436886f0ece 0x6dc5288cb710e6 0x274428789bf099e) (w 0x285c4f786990c06 0x32ce165803b0a26 0x231c65ac4cf1915 0x149c2988539137e)))))) (q (q (q (q (q (w 0x274450b8cb3196f 0x1c0201dc03b0a26 0xd42659c293052a 0x32ee190831f05de) (w 0x184265ec1270a05 0x32fe2f88793106a 0x1f5a660c26d0c21 0xf7c01583f50e7a)) (q (w 0x331664688ca9987 0x2022663c5f50b59 0x32ba664c1290242 0x2d643714caf8be2) (w 0x333630684511997 0x3042028c0510b81 0x217a667c2950522 0x13c0284cd1833e))) (q (q (w 0x334e2c488ec80a3 0x330266ac45107e9 0x334c50d4cd788aa 0x33662d185aa99a7) (w 0x336e21a84330941 0x20e2634cc69063d 0x33762f88cc10f3a 0x337e2fb85f30dfd)) (q (w 0x33861d186cb188d 0x308a671c1530319 0x17c46634c238d4e 0x33961d183d4998f) (w 0xf9a673cb590dc9 0x32d44534ce98082 0x2a7c4b74ceb91b6 0xdb41d083d499db)))) (q (q (q (w 0x33c6014823c99df 0x4400d80170fe9 0x78c038824099e7 0x33de3538c1099eb) (w 0x22c44b780fb19d9 0x270407e880899db 0x33ee5ba823e99f3 0x31c412047638ec6)) (q (w 0x33a60e88ce898e3 0x1c0267ec1270685 0x42c1954cff8d96 0x13b4236856a9a03) (w 0x3416417885e9a07 0x341e1c9861914f5 0x342600b801b11b1 0x302685c25704c9))) (q (q (w 0xd0a058c0b10956 0x6c1f444ab8402 0x343e3ec87e69a1b 0x3392688c63d0719) (w 0xb0c3cd4ce586da 0x5c40d4d138576 0x34564e6801b0022 0x1c0c38286ad0c6d)) (q (w 0x2ffe0dd8bfe8c6f 0x8fa1dcc7c10771 0xe9468bc3d915fe 0x2da46164d198406) (w 0x30b652882f301ea 0x346e20c81290a05 0x13b429284131911 0x3d406b8bcd09d6))))) (q (q (q (q (w 0xbbc68d89a70242 0x10c2644c4cf14a2 0x15c4c584af07ee 0x133c2c285030afe) (w 0x2edc4fd4d1d8832 0x124c33286270b9e 0x1b8c2cc82b90c02 0x28cc416881907b2)) (q (w 0x21e443d887f0f9a 0x1ac41d48a7d1102 0x347450c87290d86 0x25fc1a88c2d134e) (w 0x133c5288cb71912 0x1b6c34c850f137e 0x27bc493822f0b2a 0x144c01d8a1113a2))) (q (q (w 0x32de3e683d48e53 0x2adc5bc8d1118f1 0x281c49387151a0e 0x1b2c31b4c79942e) (w 0x1e543ad883b0746 0x342e1c68d0a8c6f 0x185c33284670de5 0x15fc2c282a71316)) (q (w 0x341c685863d0e22 0x281c49386cf0e2a 0x31e663c8351142e 0x1c16383866f0e09) (w 0x1be2383c3d91572 0x49c4754d078da6 0xaec16187b49a17 0x34465df87048f6b)))) (q (q (q (w 0x63a68fc6b1176e 0x30c3dc809f0ef2 0x23ac0e2810b0e62 0x173c5fd41c58752) (w 0x12ec03c81c517f7 0x71615c82c91142 0x1f0c652ca311949 0x23ac08581c507b2)) (q (w 0xea461689a7192e 0x32444bf83510d62 0x133c6448a51191a 0x31e450c850f137e) (w 0x8bc2ca8729142e 0x144c50889d1124e 0x1ad45db403b8076 0x1ca65228702838b))) (q (q (w 0x1b8c63ccbc70b55 0x322634c860d08a2 0x168c5db84830b81 0x103a690c2090d6a) (w 0x2c1c5144d238fc2 0x6dc01d4d258e62 0x349e1b082568077 0xea457ccaf91855)) (q (w 0xf6411a87309a53 0xcea695c7cd0f76 0x74c12d82610792 0x2d4c5b381fc9a5b) (w 0x1c6435f4d2f868e 0x300c5e18d2e9a63 0x5c6744c0396de 0x34d600b883c9a67))))))))) (q (q (q (q (q (q (q (q (w 0x2ce269bc7bb1065 0xf5259cc53906fe 0xaec68c4b419682 0x1d263a487869a33) (w 0x26e507801b0135 0x236a69cc6b10e01 0x2bd269dc9c30b12 0x1ac45188af5948a)) (q (w 0x27cc2c488e09a7b 0x289a69fc3a9074e 0x1d940a34d41948a 0x1c4c53d4d438f72) (w 0x351e67484ec9a8b 0x35260ea81d10631 0x352e07d80fd0039 0x3ec6a58125114d))) (q (q (w 0x104c20c8d0c9a9b 0x353e28788da9a1b 0x13b423685531a11 0x294407d8ceb0b0a) (w 0x229c47384dd099e 0x342635a8b0a99d7 0x1a6436183a91671 0x354e1bf818a9aa3)) (q (w 0x270a6aac2d50181 0x1f7c3cd4d578a1e 0x183430784810942 0x32bc371859905d6) (w 0x28cc40c8329031e 0x21e443f87bb0ef6 0x28a40e582031102 0x42c34c86c31a4a)))) (q (q (q (w 0x25ba240c6b1076e 0x143c4e044a18a1e 0x356628789b4995f 0x6c6adc01707cd) (w 0x154c2b284ed1abb 0x25ec67688fb01f6 0x33b626784dd1162 0x280c00d80171021)) (q (w 0x20845198cca9abf 0xb2c30183d90f8a 0xfdc29385531abe 0x3ec2768a9f07de) (w 0x332e34c84cf14a2 0x80c24a87370c75 0xc9432e86590412 0x1f0c3e48a31108e))) (q (q (w 0x180c1b6837d07b2 0x22a4462818b0596 0xe9c66588c11166 0x154c6ae47378216) (w 0x3ec2768a9f07ee 0x294449588c91416 0x154c6794ccb899e 0x3ec2768a9f07ee)) (q (w 0x332c39b89eb117a 0x2944389858519da 0x33143954ccb899e 0x331626785951996) (w 0x28c45228753190d 0xf6438387c30c52 0x22c446283a70596 0x331437e872b191a))))) (q (q (q (q (w 0x18ea3a9c595099e 0x80c1558495169e 0x319432e86590412 0x211c1928cab193e) (w 0x1f143e48a311042 0xb2c30183d90f86 0x143c4de4b4f8d32 0x42c1d38b4f190f)) (q (w 0x1c4c2508d59195e 0x28c41944caf8dfa 0x19ec3378cc58f86 0xdfc34c8b3907aa) (w 0x120629c84809997 0x34ac0c68167028d 0x59e1db810b0ef6 0x19dc31b84510b55))) (q (q (w 0x220463f8a7d08fe 0x336c66b8167104e 0x344c3ce87df1072 0xaec24086b106d6) (w 0x1ac465244818586 0x25ac4bc8d528c6f 0x31fe4ba898112fa 0x2d764f68ccb16b9)) (q (w 0x1662652c0f507d1 0x120240bc65d102e 0x22042cc8a7d0cd2 0x28741ec81670f6a) (w 0x18dc3e1875d1026 0x26845008921142a 0x59e1d3810b13da 0x2942240c6b11039)))) (q (q (q (w 0x143c4db47b5899e 0x207636286e29027 0xf6a665c50f1371 0xdf43058b5b96b6) (w 0x336e53283da99af 0x180c29c837f16b5 0xfdc6864d2b8d32 0x35c27685030a4a)) (q (w 0x133c17980f5023e 0x2ac441e4d5d8f6a 0x25ec26787b51aba 0x358625088fb91f6) (w 0x13b41fb844d07cd 0x140c2c0811f1a9a 0x133c2c387b5030e 0x358e07a8d4a9a9b))) (q (q (w 0x741f485530899 0x31b44618d5c9acb 0xfdc6b24d678032 0x35346b184ed153e) (w 0x359c26785870f6a 0x204438f88089a9b 0xf641ea82cb06fe 0x203c1d486370f86)) (q (w 0x35962818103023e 0x1fd44078d511011 0x1494220856a9aa3 0x47c06b8d5d153e) (w 0x354400c82f301ea 0x35340b287b50b2a 0x113208fc4cf1562 0xfb41f481d5166a)))))) (q (q (q (q (q (w 0x35742fe86ec9aa3 0x354400c82f301ea 0x35346b2811f1922 0x133c3da85871562) (w 0x18de1d486369a9b 0x35961d486291a3d 0x26d44e189bd136e 0x1d4c2504d678a1e)) (q (w 0xec38c871318fe 0x1c643a98cea9ad3 0x1d4e3a988a69ad7 0x34922d2c5fd0b49) (w 0x32bc6a74d258412 0x23ec2c48d4c995f 0x35363e183d891f7 0x27f26a7c3a90c6e))) (q (q (w 0x291469e8a270412 0x1ac41d483d90f86 0x35be35e803a9adb 0xfb46b8c70b0d1d) (w 0x1fb46a94d73979a 0x1fd46bac81107ba 0x13b407a8d4b19f2 0xbbc68d8d730846)) (q (w 0x33e63da84cf09ba 0x1c4c67c8d6911a9 0x164267cc03b0bca 0x34b461684490886) (w 0x1ed426782ef1a36 0x314e62987069a97 0x23544c182cb0c52 0x33e46a5897d12ee)))) (q (q (q (w 0x174c2f2822f0b2a 0xfa267cc03b1ade 0x49c2818adf185a 0x8bc67c88fb1562) (w 0xec3da84cf1ade 0x23a41d38b5c985b 0x33e61048b9c96bb 0x23b44fe8d4b874e)) (q (w 0x82451883249ad3 0xf6c4f38d3f0f86 0xb2c6b4837f1a56 0x140c081871316ba) (w 0x133c2e985e516bb 0x1fd46ba88089a7f 0x106421184ed01ea 0x17943898d6b1a7e))) (q (q (w 0xc8c47d87b5099e 0x59e0b388e89a7f 0x353c4778d4b13fd 0x40c6bac1670596) (w 0x13b26bbc4cf0a06 0x108c6a88d7981ea 0x35dc6a8c4130832 0x1cac6468c910ea6)) (q (w 0x174c2f285951a7e 0xc8c47d87b5099e 0x202469588108ea7 0x108c27680f50fea) (w 0x1c4c6b58b5d0832 0x23ec3da84cf0ba6 0x2d762f282c90646 0x27fc1d382091a2d))))) (q (q (q (q (w 0x140c0818d4f11de 0x2d743958c911aa2 0x23ec3a980730592 0x133c3da8c2d0646) (w 0xec2e985e50b2a 0xaac1b38b668ea7 0x26e44c289c1100e 0x2dba47dc1290a1e)) (q (w 0x23ec6ac4b5d8e1a 0x2f3438985e5190e 0x23ee3a9803b16ba 0x35c2582c78b1609) (w 0x2b7c5ec4b5d85de 0x2d7256fc32309fe 0x10641178adf0b4a 0xec6b785d311f6))) (q (q (w 0x16445b3844291f7 0x346c34785230dde 0x305256fcbcd05de 0x236c4db89c3075e) (w 0x2d9c1b38c870a1e 0x16945e68adf07d6 0x17942ca872b0ba6 0x300c09482ef1a5a)) (q (w 0x1bbc5b34adf845e 0x48427f83e90d1e 0x34b4601812915be 0xbbc2e985a5045e) (w 0x13fe2f285950e56 0x2c7c5a983950201 0x4042b486f88ddf 0xa045b48285002e)))) (q (q (q (w 0x161c37781fd04b2 0x2c68d868509aa 0x302c19f822d0026 0x23ec39584ff024e) (w 0x1794117859505de 0x1d4c01d8d6f0ba6 0x1d4c2f28cae89ff 0xc6a377c03b09fe)) (q (w 0x16243774135826a 0x174c6b384a08ddf 0x17943a984ff0dde 0xbcc69a44ff8076) (w 0x324451b868f0aa2 0x25ec6768c7f0d9e 0x1bbe26785850f6a 0x20ec0c683590eb1))) (q (q (w 0xf5415d82c30c72 0x1f0c6908bb707b2 0x1ee4518882f0ef2 0x1ad410483250f6e) (w 0x23a44fc810b074e 0xd664f68a011242 0x1bf4695873719d5 0x35a239bc2cb0b0a)) (q (w 0x356a3a9c8ed0216 0xc346a284ed0bf2 0x15440ea82f30616 0x1b3c6488a370d1e) (w 0x174c2d285e50d7e 0x23ee0858d4a8617 0x1d4c39b88e113ce 0x174c2f283590596))))))) (q (q (q (q (q (q (w 0x35e41f443598dfa 0x1ed426784190846 0xc2c2c483588e6f 0x133c3da85850dde) (w 0x16942f286bf068e 0x323c6a2430b8ba6 0x1afc1a384a086b3 0x1bbe01d84ff0616)) (q (w 0xec56fc5e5190d 0x26dc47d88da96bb 0xfec258843097b3 0x42c67c4c2d80fe) (w 0x174c2878bd898ff 0xc2c3778b5d0596 0xc2e2c484ff0076 0x1b8c22c84dd07e9))) (q (q (w 0x28cc67a85ab194e 0x210c3ea87911042 0x1964102879b109a 0x1b0c431837d06da) (w 0xb2c31485a3166e 0x260c4c086990556 0x25e447c897d12ee 0x23a2377c97512d6)) (q (w 0x28544fc8a131a4a 0x42c1d38b4e96bb 0x35b44f988ef169f 0x47c5ae82cb0ea6) (w 0x47e2f285d30dde 0x270c4e0820910c5 0x321c165850f136e 0xd1c2e986ef023e)))) (q (q (q (w 0x13fc2f2830b0d7e 0x2b6c1ec47538076 0x279c1d48adb8d86 0xb2c3a989f313e2) (w 0x17942e986ef190e 0x1afc1a3830b023e 0x2f9a08fc03b09fe 0x358446a46ef86ce)) (q (w 0x260c165862918a6 0x1afc1a3897d12ee 0xec27f85d30bca 0x2ac440844ff8616) (w 0x353c16481671aba 0x231439b85030206 0x133c5018a151246 0x1cc6ba41678f6a))) (q (q (w 0x82408583a71a2e 0x1d4e4ff88ef1196 0x1c1c085862911c5 0x133c3a983a91a9e) (w 0x319a3a9c1670596 0x26c2268d4f0e6e 0xb2c3a985870b02 0x133c6488c8d02ce)) (q (w 0x1d4e69b832482cf 0x47c27f8167190d 0xec2f285d30616 0x13fc0b38d5696bb) (w 0x17942e9830b023e 0x1ddc4db4bd98076 0x1f0c565850f136a 0x2f6416583a907b2))))) (q (q (q (q (w 0x47c27f816716ba 0xec2f285d30616 0x30441188658823f 0x1bfa0b3c8470b5a) (w 0x6dc08f430b8d86 0x185c2b18a42823f 0xb5405780c089ff 0xd1c6048d2e96bb)) (q (w 0x2f9e1e08bec97b3 0x2fb607d838b0635 0x2f6437a828516d9 0xd1c38986cf1812) (w 0x1bc467484f097b3 0xc6c2698bb50246 0xbbc3768b1f1852 0x1bb61a386bf17b2))) (q (q (w 0x1f1a5dac3af0e0d 0xf646088c53905a 0x2dbc19f839d0402 0x2b62633c34705de) (w 0x354c15588b906ce 0x2b660db89cb1312 0x2ed4633812311b9 0x3d435686291036)) (q (w 0x2f6437689d501fa 0x16941658ad913a6 0x17942e989cf1392 0xbbc1a3850f1362) (w 0x273401d822f12e2 0x47c0db89c71216 0x2b660db8b4e8ddb 0x13ac621868d063d)))) (q (q (q (w 0x34525a7c0fb030a 0x10e426883f708f6 0x14d429484eb09e2 0x319e4e589890a4e) (w 0x1e7442683a5187d 0x24242cb8c670cba 0x162c68a45979396 0x6ec5a785650aa6)) (q (w 0x26c41178073112a 0xd9c6a988b90a1e 0x26244e581b70556 0x274c37e8ad911ba) (w 0x2b6608f89c70dda 0x8fc32c82090c75 0x21cc4378791108e 0x2d3e5fb86e3092a))) (q (q (w 0x1b145fbca6b102d 0x34643ce883f169e 0x1a6448486fd15b2 0x354c45c80fb0b2e) (w 0x272c155836d06fa 0x271c16586031312 0x1bb44e9850f1362 0xf6256cc11f036e)) (q (w 0x1b0c1d486e314ca 0x3ec2cb8ad913aa 0xaac45c836d06fa 0x262416586031aa6) (w 0x1a6437681b71396 0x143c4d889c713a6 0x17944e74597823e 0x165e08f803b0b2e)))))) (q (q (q (q (q (w 0x18043e6848b1a89 0xb2c5db8bd71066 0x122e10486b50b46 0x1e2c2e08c6f1a45) (w 0x1f1c0368a311596 0xe741ec8d170f86 0x122c313862b16f2 0x1ad42d182cb0e26)) (q (w 0x314c1ec448b8412 0x122c4ea83a90eee 0x174c4e789c90596 0x6dc37685970bca) (w 0x272c4c489090076 0x237201dc11f138e 0x333c1ec411f8216 0x42c1d383288917))) (q (q (w 0x2b66029840e8ddb 0x2d3e08583a7031d 0x1ad41d2820d064d 0x30fe107832a976f) (w 0x1e6c3cb8739021e 0x11fc23e85bc98a7 0x30c01780c098cf 0xb1616283da805f)) (q (w 0x31be08583a70649 0x7f2629c6b518a5 0x1e8443c4c8f87fa 0x18a43618b96994f) (w 0x1c8435f4b978d5a 0x33ae51980a2995f 0x272676c71b0d7d 0x9f401b847502f2)))) (q (q (q (w 0x10820bcc0bd0186 0x1b0c56a4421891a 0x1c8c37944758c06 0x34662ac84f095ab) (w 0x1baa691c5b3146d 0x1a841bc860318f2 0x34ae30085aa98f3 0x140a696c71f0d7d)) (q (w 0x18a43824d358852 0x1baa69fc3af1a6f 0xffc6474d51978e 0xc745b481fc991f) (w 0x356e33487029aa7 0x357605782a50175 0x1fca6b0c4cf0a05 0x323c2784d6781e2))) (q (q (w 0x3f407a87f29ad3 0xbbc0988b6e9ad7 0x35b6030822c8263 0x2ee26b7c58911a1) (w 0x1a646544bb98d5a 0xc2432b4ca98b46 0x35d63148bb91ae3 0x13a26bbc4cf09d1)) (q (w 0x35a418e4d7b87fa 0x35fe152822c9afb 0x6326c0c5590df5 0xe44586416982d2) (w 0x360e0948d60961b 0x361609485771805 0x351a6c3c5a30b59 0x359a6a3c121099e))))) (q (q (q (q (w 0x15cc00b4d6781ee 0x362e2a585571b13 0x36360e581cd064d 0x363e3cd876d02a5) (w 0x26726c8c3ff09d1 0xe9c1ec4d9386f2 0x1d0e3a184f89b2b 0x219c1e98b490e01)) (q (w 0x1e8442787c510f2 0xf941f182e506f2 0x31225a4c3a90d86 0xf8c1f081171826) (w 0xffc2784c138d6e 0x33442d54d9781f2 0xf7c3498cd18d76 0x14444c24d9987ca))) (q (q (w 0x36663018d989b37 0x1d0a6cec5131319 0x1d0e08b83e307c2 0x367e00d801107b9) (w 0xc0a6d0c3fd09d9 0x216435d4da381de 0x369e31f85c49b4b 0x2c2e1f283e11615)) (q (w 0x36a62888da11309 0x36a44c284cf1311 0x1be26d4c5110a1a 0x268c4014dab8ace) (w 0x36b628689889007 0x2ca26d7c5d31329 0x209a594c3e507be 0x1d1c4134ba7974e)))) (q (q (q (w 0x36ce20985029b63 0x32826daca770b49 0x1e241204db785ca 0x13ac23684ec9b73) (w 0x340e68184ea9b77 0xf626deccc507a9 0x1b0c53e4dbf8592 0x290435b8b009b83)) (q (w 0x235c4c483a7022e 0xf8c1f0857d0aea 0x370e5df85bc9483 0xf941f08629188a) (w 0x264434c8caa9b8b 0x37263e688269b8f 0xf8c1f0811309f1 0x37361db8db69b97))) (q (q (w 0x2c2a6e7c55709e1 0x265449a8cab159a 0x177c2e985eb1342 0x2622566c6b70bca) (w 0x26a434e8acd0aea 0x2682566c96b12a2 0x17ac49a4cab8bca 0x374e23786229ba3)) (q (w 0x16aa6eac7790f71 0x28ac32b46dd8dba 0x1a745a44dd78b56 0xb941d483289693) (w 0x376e31489ac9bb3 0x377641987bb1515 0x18a46e285c30cf6 0xea410483e507c2)))))))) (q (q (q (q (q (q (q (w 0xb9434e83028b87 0x37861bb83029bbf 0x32426f1c3fd1751 0x1a1437b4de5899e) (w 0x1aec68285bc9bcf 0x6346ea83289a0b 0x37a65fc86fa9bab 0xea462286690d75)) (q (w 0x6b41ea4deb8d56 0xc0a6f7c37f1bdb 0x6941ea4df185ca 0x13c26fac3a71be7) (w 0x133c6bd4df787fa 0x14344c289891bf3 0x215c35d4dfb8a22 0x265449a8b0b1596))) (q (q (w 0x25ac35585cf0bd2 0x37ee6fd89910d26 0x29da6fec4d309d5 0x5c6cf4a77899e) (w 0x235c08b84f89b3f 0xf842b9857b1312 0x266c6cf4dff87c6 0x26526ffcdff1b3f)) (q (w 0x1ffc4178b0b0b9e 0x24d428d86ab1bfe 0x37fc2ab8d9a9bff 0x37ee2f48dfb12d6) (w 0x36826ffc28b0c49 0xd9c0bf4e0189a6 0x133c6c584e89c07 0x362e4cd8c811b5a)))) (q (q (q (w 0x14444c283fd1b52 0x36b62678dac9b53 0x36b442e8d991351 0x36664c889a10d56) (w 0x14344c4856d1b11 0x36646408d8b07ee 0x37ec6d4896b1336 0x15cc6cf4c819b36)) (q (w 0xea41e94d898ada 0x366655583029b17 0x36a62bd85711b3d 0x2a826d6c7a10f65) (w 0x26b44c481171602 0x15ec2bc857311ae 0x254435583e307c2 0x1b0c6538a289543))) (q (q (w 0xf8e35583e507c6 0x367c1f18de51351 0x15d42b688d7135a 0xb9428689890aee) (w 0x320455089510d2e 0x1a1437943e392d6 0x119423484e907cb 0xf8e1f18d9a88cb)) (q (w 0x2684234c6b11691 0x1c8439289ad1352 0x20bc6424a298e36 0x26544c889a10f6e) (w 0x17542f085e71b6e 0x1ac41f0857711ae 0x2a8652089ad0752 0x200e6e581131005))))) (q (q (q (q (w 0x2a841a64b0185ca 0xea458089890d7e 0xbe452089ad0d62 0x25ac1f189a51452) (w 0x26841658d4e9453 0x20bc58589950b9a 0x42c37689350f6e 0x15dc35f88d70696)) (q (w 0x1ac41d488031312 0x1adc1d388029483 0x15d42be898911ae 0x200e0cd8a41135a) (w 0x235c4d6819d1481 0x141c4c485770aea 0x155c2af89851166 0x2652401c8030b42))) (q (q (w 0x17ac49a85d31616 0x1ffe6e587ff105e 0x17944ca8dc51341 0x235c4d683a70ba6) (w 0x1ffc4c485770aea 0x1ffe40186750cf6 0xdfc1be82991b1d 0x33bc6378b4f031a)) (q (w 0x235c08581a51bea 0x1ff46e589890aee 0x21ec3e687bb0ef6 0x1ac41d48dc11102) (w 0x1c6c39089ad1352 0x1c4cc88fd0ffe 0xdf45a34007886e 0x28a40038950886f)))) (q (q (q (w 0x1e1f189a512d6 0x36bc3fec6b51615 0x2b2c1f189a512d6 0xd2c51489508fff) (w 0x269435f87ff126a 0x15f446b47ff87c6 0x2c2c41987bb18de 0x1ad41a589350412)) (q (w 0x26946768b031007 0x2612459c96b07c6 0x31d42ac8367145a 0x264436786a1146e) (w 0x22cc49a85e1159a 0x26b4676880312a2 0x1e94326800712d6 0xf8c4d287ff103e))) (q (q (w 0x374435a85c28fff 0xf8c4d2896b0ffe 0x32ac1f189a51b5e 0x235a2e1c3e3134a) (w 0x36244c48c131b52 0x189614486248fff 0x1c844d687ff1351 0x25ac00385c30e36)) (q (w 0x1d0a003c3e3134a 0x15c44d688d7076e 0x26246cf86b70ade 0x1c4b58d890912) (w 0x170e6e389a887c7 0x1e00384ad07c5 0xea1f1c6a11651 0x1c4c687438a16)))))) (q (q (q (q (q (w 0x20ac41083e312a2 0x24d44ca89910ffa 0x25ac2f585d30bbe 0x1ffe165865a8ffb) (w 0xc02401c3790dd5 0x24c06248b386f2 0x26662b384e892d7 0x1ff44d280071b39)) (q (w 0x1ff62448430800f 0x1852514c39d0685 0x1c4c35f46158e46 0x29062ac84e8945b) (w 0x1642550c7171485 0x1e1410a4acd887e 0x2c0e14181fa9603 0xc7a585c3c50685))) (q (q (w 0xde41ea4b29872a 0x2d2603f8430968f 0x5c008801b100d 0xefc1784c139376) (w 0x157c049817c85e3 0xec41da875a82fb 0x170414d8210877f 0x3ec18e4c758b7a)) (q (w 0x2db2640c2ef068e 0x1b3c60486f50b6a 0x19b43338328990b 0x9941c78d069957) (w 0x134c07a873e9a0f 0x128c25680168e7f 0x1a145f486f89b13 0x2adc5bc4be98d12)))) (q (q (q (w 0xa241af82649b1f 0x357a6cdc6f70de6 0x154c6afca030022 0x254c1814d9d8aca) (w 0x1b0c1c28aee92a7 0x187e30f85b695df 0x24326cfc55714f1 0x16244844da98e86)) (q (w 0x24b446681131b5f 0x28c45458c6f0656 0x24841658c6b0f0e 0x37160e681cb0bca) (w 0x22ce0e481cd1165 0x22ca6e3c5d31229 0x2bfc63548b38d3a 0x16626e5c2cb07b2))) (q (q (w 0x29146004dd18caa 0x24826fdc6690f86 0x24a4702c92d10ca 0x1afc6578ced0e4a) (w 0x2444478803b121a 0x4843f58c0703e2 0x2c7c0e589090252 0xd1c177831b06ce)) (q (w 0x38262f588f09c0f 0x2d9c18d80cd0fd5 0x4c419d8217071a 0xbbc48d81c716de) (w 0x32bc4864e0b868e 0xd9c60a8dc69c1b 0x34be2ef8d2e982b 0x243449081ab182a))))) (q (q (q (q (w 0x23c41a38caf1a5a 0xf0c466892d0bd6 0x30561ce82530782 0x48c1e485eb04ad) (w 0xbbc18d80cd0fd6 0x30541c68b67068e 0x95e37e81c71236 0xc6455b81ef17b1)) (q (w 0x71c48d8c15071a 0x30c25ecc34705de 0x9943f585a506c6 0x71c0f7821b043a) (w 0x38321b1c2ef1236 0xd8c47883470e86 0x2f644968257067e 0xe3418c8b670636))) (q (q (w 0xbbc0e3891b182a 0x18a448a4257868e 0x6942e48bb506c7 0x2adc49683bb119a) (w 0x23c40fb82650596 0x30541c6831903e6 0x248417781c71236 0x7ce1a382570bb2)) (q (w 0x3f4482850f1c19 0x2dbc09880cd0fd6 0x233212bc34703e6 0x6b408e8e07182e) (w 0x22a43f582cb122a 0x2ad460383670446 0x246c12b831b0ff2 0x23c4177833b0262)))) (q (q (q (w 0x2dbc2ec89211c16 0x321212bc34703e6 0x71c12b892d0e26 0x36a212bc3471236) (w 0x382c12b88f10e42 0x7ce1a386bf03e6 0x22a409180f70fd5 0x3340d281ad119a)) (q (w 0x4a4283890884af 0x3ec07b89050fd6 0x1c6c4964743819a 0x142c522890d1892) (w 0x95c35f83d50f86 0x24a43a188a906fe 0xe7409188cd03e6 0x4a448483470262))) (q (q (w 0x2444432891484af 0x177c2e9892d1242 0x1fe6486871b0e4a 0x3f4482850f0d7e) (w 0x22a41bf82570fd6 0xd1c0e580cd0e86 0x1fe212bc1f31252 0x1d0e35f81cb0a1e)) (q (w 0x38123fcc1291a8d 0x2ad60e5871b0e4a 0x245455a850b1219 0x24242ef85d31222) (w 0x1afc3a189050ff2 0x23c40c589208ff3 0x177c2f585e51222 0x1fe20c5c91911fa))))))) (q (q (q (q (q (q (w 0x95c58f831b06ce 0x7cc494834705de 0x1fe609388cc84af 0x7cc1b387431251) (w 0x2ad44884743868e 0x62c2ef86bf121a 0x3f43f58227122a 0x20943a1890501ea)) (q (w 0x246c0e383670716 0xcfc60581f31252 0x95c5b7834705de 0x17946e589208317) (w 0x1fac1418c2e83e7 0xeec07882651552 0x6d446688a9110e 0x71c0cd81a5035a))) (q (q (w 0x7cc47847439236 0xcfc1ce87430486 0x62c18d8b670632 0x2dbc1a38c0b05de) (w 0xd1c35f418b84ae 0x31ac5b28c9e83e7 0x244416586990c06 0x90e2ea85c911e2)) (q (w 0x1b8a12bc5e51241 0x24443018c9f178e 0x1d0e28889248b93 0x1ed45e68d830fd5) (w 0x71c28689090e6e 0x62c3a18905124a 0x71e09487708317 0x1cde1bf81a11589)))) (q (q (q (w 0x24923a1c5131249 0x6841ea47718a1a 0x23f6361892c910f 0x244248cc5131219) (w 0x15d44964ab58b5e 0x7340e58b659516 0x3056346831c97b3 0x4400b801b0fd5)) (q (w 0xcac08989088fd7 0x1aac0e681cb17b2 0x29043498ae697b3 0x24246fc84cf1222) (w 0x144448285590a1a 0x7245ec87b31042 0x2f660c588f9039e 0x174c48a86b51b89))) (q (q (w 0x62c47c8bd9124a 0x2f665ec89251c12 0x1adc2f58dc511e1 0x95a60bc18b11f2) (w 0xea12bcc6b0596 0x23c460b8c318bbe 0x32165ec890d0bd6 0x246264fc22f06a1)) (q (w 0x2466642892517b2 0x2f660e681cb1515 0x371a642cd110b7d 0x34460c588f90d6a) (w 0x90e2e682431241 0x7340e58a3116c9 0x2d943c3825696cb 0xd2c478818b11f2))))) (q (q (q (q (w 0x24642ef859696cb 0x23c45b2890d09e6 0x2c1c38045978696 0x1b0c54583a916cb) (w 0x62c47c81cd0396 0x23326a3c9191252 0x28c46c683a70b12 0x23c41658c6b0f0e)) (q (w 0x34440c588f90bd6 0x31ac698892098d7 0x17943954c6b8b2e 0x165448c85970d7e) (w 0xd8c4904d3198d6 0x243435f87250486 0x31ac4968d471a62 0x165c68889191252))) (q (q (w 0x244434c85c88487 0x95e5ba825686c7 0x24222cbc98f0f11 0x1dc4121c243182e) (w 0x31bc49688cd1b5e 0x72c43087bb17b2 0x1aac35d818b11f2 0x249448c89290d22)) (q (w 0x62e0c588f90486 0x90e0c588b311e9 0x246c2b285530fd5 0x1fae1f78ab48b93) (w 0x22ce28685e51249 0x17ac488878d11e1 0x72c45989210bbe 0x1434492818b11ea)))) (q (q (q (w 0x22ce1b38ac08f1b 0xa2e23b828b0c45 0x24660c58b7711e9 0x2e9248dc5610ded) (w 0x1d1c419498f81b2 0x36453a8788956b 0x72c4908a9116c6 0x244435081c9039a)) (q (w 0x1c842f2818b11ea 0x24a42ef850b121a 0x23c428389050f1a 0x12242d041cb8bd6) (w 0x23c61d783d48f1b 0x1dc253ac4530a8d 0x23f41b141cb8396 0x172449485df0b0a))) (q (q (w 0x13ac45485270ace 0x62c47a80d901c6 0x242426785e51242 0x177c48843638396) (w 0x7341b183050d42 0xd8e0c588f50392 0xd8c12bc2570f55 0x3645a543639c12)) (q (w 0x95e12b8e088b93 0x95c1b189191209 0x6842bb88cc84af 0x62c47a837707aa) (w 0x1d0a1b1c1cb1212 0x37e43f5474384ae 0x2414267855909d2 0x67c2898511121a)))))) (q (q (q (q (w 0x7240e683050f56 0x1a5c0e58909039e 0x62c47a8257124a 0x1dc62b38a9e8393) (w 0x38c07588a9120a 0x72c48481c901b2 0x37a20e4c18b11ea 0x133c42e47eb8aba)) (q (w 0x7260e489289153 0x24340e585751211 0x1a9c35d48cd8e86 0x21640c588f50d2e) (w 0x95c49282431556 0x1fe453b48fd8392 0x202c2a18363075e 0x137c28c8905099a))) (q (q (w 0x1b9442788f908be 0x1a943618bd91856 0x24240e78005039a 0x23d41bc86970396) (w 0x1f143d28a310316 0x90c3a388731556 0x24340e48257124a 0x1647e89150e86)) (q (w 0x1600288cd1259 0x37fa0c5cbbf1771 0xd1c09841c988ee 0x72e23384648263) (w 0x267a0bec1c102f9 0x1a8448041cd8d6e 0x90e36786d6839f 0xd6212bc1a5169d)))) (q (q (q (w 0x1a7457743598d9e 0x119638e88b486c7 0x317223bc6ab1539 0x17c441b44cd8e2e) (w 0x150e1d48d3c89bf 0x322236bc1b31671 0x6ac5da474388a6 0x202e34b8bb08ff3)) (q (w 0x315241bc6a51765 0x1a8444848b58d56 0x2336352891c9123 0x333247ac69919cd) (w 0xb1c66b48f98d32 0x24061a38c0291fb 0x164a482cb691af9 0xd622c7c58f088a))) (q (q (w 0x1a5c23b43598e26 0x164e22988f888ef 0x228247cc3471b09 0x269a484c9490106) (w 0x2f2a486c94900f6 0x1ab46424911819a 0x78435085ae922b 0x38406d49198b46)) (q (w 0x6c69940db800a 0x3ec51d8aa2923b 0xa2c0c249218ace 0x32402887ae924b) (w 0xc14180829306aa 0x1d1c592832b0476 0x1ad417287bb0f22 0x3d7c0050412)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,35),(3,1491011),(4,14499438098204019703812),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,702641815212294172),(23,7674638256168252850309),(29,1026920227353051177),(40,13208400238163494363143),(77,1144034165945630846),(80,389300641367290304042736695465563639652356),(81,14020088513050473963580),(83,1080994217999302821),(88,72845418376549429549342860),(89,4219251282054889275498432847478918),(101,126033542186047456325828627),(109,1823994134915096582),(135,14647012062339642089476),(143,963857187447693335),(151,117659959279767),(152,1121500773102297223),(154,846777897163571333),(168,2150145892881844370974053398265860),(179,4739395698190227625454252254087537728493994025),(180,708129812284214559682131632150),(188,66800826099900788803485832),(190,8301958157414907936913),(197,1616862093402579047),(207,3481957),(226,13208364209366676987945),(227,7932928714643804070023),(228,138554573168781),(229,1153060607123661005),(230,1396163716932059167),(231,13134568224770857803817),(244,10773132750418941878276),(245,10773348923201055662084),(246,10773348927599370608644),(249,140754199961781),(253,810742502202318980),(254,1026915284316102788),(255,1026919682362613892),(264,10846928735012546469894),(265,10847144907794660253702),(266,10847144912193109417990),(276,819750800968704134),(277,1035927981531660455),(278,1035923583082487942),(289,9408969982265559056532),(296,14794766160564486242338),(299,157233854013454),(315,130870204740245898366582796),(316,1026918033095172228),(325,131957302001805),(327,1747442840008957956),(334,11437512780695877312527),(337,128452426897000134244352014),(341,2535581006945598197911547837489184),(345,17614360195764927671581866039235985412),(347,1333157302144147492),(354,1441184869127553041),(376,77078245219249011094184093),(383,1387141674136010772),(388,3137905),(389,1720444885033468014),(402,1396149973036613654),(406,2810177),(407,108505778278837738218504214),(428,1148557009912176828),(430,126035017979635242799349786),(433,14020097521897922011165),(434,75564874335441879278280861),(452,2515281252579394438835855339831324),(453,8633927506343123763357),(454,9335106447525834768546),(455,9335106447525364908189),(473,14093884496544902111263),(476,120897230824728158263427102),(479,21103644591356310488466181658901839906),(494,80273342496835),(497,1603336997177827369),(498,1153060608667254995),(499,887298196832829572),(500,896305396087570564),(501,950348591616016516),(502,124804368744580),(506,1459212463857246212),(514,1026937276964839556),(519,1468220762757849094),(520,1468229558850871302),(528,126458200121478),(539,14020088513050675388461),(540,15053020595190753755202),(542,923326993851793540),(545,932334193106534532),(548,986377388634980484),(550,119860593524899),(562,77078356138425126470566036),(564,4686036006802551136309),(568,11363716813695129919538),(570,314474553264290115619352199216),(571,544968543952085012),(576,1589840491611349014),(581,886461786547796974848321118240),(592,116560447152182),(597,855784546460942375),(614,77078356133923176916361426),(621,981902380739747986),(623,307042076661112988414421516332),(638,1126024166086426775),(639,9445881522748665798861),(673,227057674412070),(710,67707631352264328339570846),(711,139653010866334),(713,14021128846212858519629),(715,10957888456720655335460),(722,15436906723),(737,1603420021110743107),(740,117112081784853),(776,13429788193594314162220),(777,13429788191944442740780),(778,9335137994716412084412),(783,8449626711987856973988),(785,1080994217999302828),(786,1135039063399170237),(795,227057674412054),(796,13503584177088541343790),(797,13503584176538181550126),(803,1080995317645164718),(804,1144046262788145326),(805,1144045712428351662),(807,238048294338592),(821,169330361147421),(825,210015244410942),(832,130568490055422470280331314),(833,945862058632498914051664822334),(837,15385147566807594008612),(875,4612235521360111583261),(876,1144052860663316666),(878,881451091441475228111125119037),(886,1396180759362289695),(887,1153060609605869629),(898,210015244632126),(899,572017629976723488),(900,1607847196761096240),(916,1860056473280626750),(919,14351864145614343290884),(920,1396185707164516383),(921,14352044302795457003554),(922,14647012050793696116740),(923,37783396506511531286192157),(924,14942159955973048942596),(925,3318039),(926,15089733908562725355524),(927,959366236768223379),(928,126035128903311657187844116),(929,4612235513113841639501),(930,3514653),(931,3547445),(932,10957897438628055236646),(934,3252489),(936,3318029),(937,1616826354777767958),(938,3481873),(939,3547409),(940,14499618255385133416482),(941,2150158270771006118241827568320546),(944,3449113),(945,1265537886321950728),(946,3514649),(947,3547417),(950,3318043),(951,3416349),(952,1139528917520195732),(953,3547421),(954,3383583),(955,108203546837467422882455593),(956,3514655),(957,3547423),(959,3252517),(962,3252519),(965,3449129),(966,1153045214430617760),(968,3547433),(969,14352044320389790793794),(970,14499618272979467206722),(971,14610298719827390726178),(972,14794766178158820032578),(973,14905446625006743552034),(974,15089914065743839068194),(975,14942340130748496445506),(976,126035018231867610875183154),(979,72845455256526777146785932),(980,3449141),(983,39555880051566729817019998234404398972946211962884),(984,2548009),(986,118211795656837),(989,3547447),(990,3187015),(991,16644735073),(998,3547457),(999,3219805),(1001,3252549),(1002,3318085),(1004,3252551),(1006,3318087),(1007,3318097),(1009,3318105),(1010,3318109),(1011,14610298737421724516418),(1012,129202415255684),(1013,9445872500153832145056),(1014,80273342496875),(1017,756685010740740136),(1018,1026900988382969956),(1019,3416405),(1020,572017632325533727),(1022,113812742635656),(1023,1657386792661942313),(1024,3514711),(1025,14020088509751603462197),(1027,954843394345042004),(1028,1134987379439861884),(1029,4464643519734020833309),(1031,1143994578694602878),(1032,1080944183911415920),(1033,126458065109089),(1035,34156139337732942207516704),(1036,3514721),(1037,963850593599782998),(1038,14020088509751603462235),(1040,3416421),(1041,3449189),(1042,76169374120719644240347284),(1044,2941225),(1046,3449191),(1047,3481959),(1051,4686017994052839145503),(1054,819735405523927094),(1059,3481969),(1060,1035908187637710950),(1063,124826092412252981700476978),(1064,1008886589873487968),(1065,810728206269186100),(1066,657604719426961424),(1069,3121529),(1070,1139534415078768788),(1073,38388006967746293204910118),(1074,38388006967746293205008422),(1076,1031445275242299525),(1077,34155880916661281571020838),(1082,3137893),(1083,38884340957047103400135936313234882695),(1091,1441185969645805597),(1092,945882303675257345175426809886),(1096,107605761626495690282967060),(1108,1139534415213011092),(1113,1153060607592603709),(1114,4464634516383526543389),(1126,4686017994052033839135),(1132,711649014467035166),(1144,1441221703773716511),(1146,114861087508179586625601596),(1148,5152348602384162128301071193669767),(1149,3800277003554703802399),(1150,4612208498112744235040),(1151,4464643554369442545696),(1152,628948804001783746175322800278),(1153,15385039458423552778281),(1154,66498779220541854063067284),(1156,1116968032187777040),(1158,9150242661430939549736),(1160,118210788761747),(1162,4685968447312662872102),(1164,13134545706772720951337),(1165,9445872513899069669533),(1166,8634058124478226407589),(1167,9335065928322052685958),(1168,1153060607123431581),(1170,594282856124500891624589729940),(1179,138548934582325),(1193,3434472669205577010996348624683278762053255172),(1205,62871706577752443885592712),(1206,3434472669205577010996348624683282611283591174),(1219,68915560935102388437680265),(1221,1117012568181407864),(1223,120960573808661),(1225,4612194980714175078432),(1227,4612068853535994019869),(1228,1139527817807560861),(1230,4612194980714644938793),(1233,15975411826677053276182),(1235,1116972980930379896),(1237,1148546562941091975),(1239,9445872513899875238061),(1294,1441184869798633501),(1295,626473226892776360600414953525),(1296,828761848849604741),(1297,855785096552554646),(1298,6936804533563372576901),(1299,1720444885033467966),(1300,824256599484973119),(1301,3023205),(1302,140204713124024),(1303,3383639),(1304,3383607),(1305,3416445),(1306,115457101795695841719935038),(1307,77380587633869427754893516),(1308,115463853326544814129733654),(1309,138003474981012),(1310,9445872506202152935572),(1311,11437512784544503603222),(1312,1139534415078768836),(1313,1153061709319864540),(1314,3383679),(1315,3137917),(1316,38388006981251043833643039),(1317,56826191963905616159858828),(1318,1261054626854256648),(1319,117112082432133),(1320,117112082702469),(1321,138003004956805),(1322,3121521),(1323,309521886338996907253506474064),(1324,11363716799950764785693),(1325,1148557009912430812),(1326,71334740735372763992096820),(1327,8744711522236567945300),(1328,13208400242012121243718),(1329,3137913),(1330,3121473),(1331,1153061709319733436),(1332,9408979012007419617453),(1333,123314603042287727034376258),(1334,2548021),(1335,9408668240540568117398),(1336,2629941),(1337,18740564052032768300023828),(1338,105181121517887267174752284),(1339,127008023158934),(1340,120960574963917),(1341,1153061709319864508),(1342,210015244730423),(1343,1711436586065690677),(1344,1148557008301686972),(1345,633901773527709959895014596805),(1346,2629943),(1347,64079746868077093224218708),(1348,120960574922900),(1349,1396185707164614694),(1350,1153054010859290784),(1351,11363739315200122454036),(1352,77380587588826834210037908),(1353,13208440776058035019846),(1354,846777897163399315),(1355,959370087072440467),(1356,968383332164452484),(1357,6936804533563641110676),(1359,120960709206164),(1360,1148557009039925468),(1361,9445872513898734067869),(1362,139654620700759),(1363,1139527817807241364),(1364,1053947328648847525),(1365,3416373),(1366,9445872508950931939516),(1367,9445872508949925167261),(1368,118211594150023),(1369,117111746961555),(1370,2941237),(1371,9408893424920318804130),(1372,3137857),(1373,210560637861920),(1374,1139540462862303411),(1375,118210789007510),(1377,3449209),(1378,4464643554369576861728),(1379,176479737397364),(1380,36574359997423611332001809),(1381,3383655),(1382,1144037464480522398),(1383,1720444884563484734),(1384,950360688727212182),(1385,1148557008301629628),(1386,9335178533710866424028),(1387,9445872513899069612189),(1388,1468220762757849127),(1389,38388006967746290587664416),(1390,703187724824897537175839735820),(1391,136903425654881),(1392,170978219360288),(1393,3121461),(1394,4612235510911798231069),(1395,13134969053386245947428),(1396,11400650854583918886972),(1397,309521886338902304169849552916),(1398,34155880916661280966967316),(1400,1017935026519163058),(1401,117111746961556),(1402,124833028428558190233706534),(1403,4685743240939793858592),(1404,38388006981251042155921440),(1405,2531625),(1406,631420148985217471730276384918),(1407,2629929),(1408,14647174191377277050886),(1409,810740302977540228),(1410,1896106156053831718),(1411,3137847),(1412,4686022467965317169190),(1413,9408663734191356371094),(1414,8449437548707872874653),(1415,62870636653085369849487502),(1416,13577312605488041033805),(1417,15385147574505182036028),(1418,15237542059880044871702),(1419,11363716799950899028004),(1420,15385147574505182167100),(1421,11990861078954968186946),(1422,13134635787014290317348),(1423,1121496924677243028),(1424,1441221703438303264),(1425,11437512804885938495526),(1426,11437512784544503603238),(1427,1396185707164639270),(1428,9334867750697129189524),(1429,579411555725583813176189960340),(1430,1720513054888607806),(1431,10920927384338698674214),(1432,9334881264245931221125),(1433,14020097521899197530204),(1434,1139534965237235890),(1435,8855464076159572877366),(1437,35061136435334504106983456),(1438,35061136435334504106950676),(1439,1148555905367113890),(1440,37783433390988081404280864),(1441,4612235516959112167456),(1442,1333127614860410888),(1443,1441220604396478496),(1444,936857587298738309),(1446,98966516178965),(1448,175933739221024),(1449,846777897297813668),(1450,15975411826677053276198),(1451,138003139313814),(1452,13134635787014290317380),(1453,37783211994021603643359264),(1454,72845455265533977341075596),(1455,1157562001888608368),(1456,1130506872711053460),(1457,10920981453922841731110),(1458,11474446838078146199614),(1459,1121499673590669445),(1460,828761849185280148),(1461,1387155418031472676),(1462,1121499673590669476),(1463,1121500773102297238),(1464,228702445502496),(1465,1720444884563247155),(1466,3481897),(1468,1153061709319880894),(1469,14020088509750529458227),(1470,940927521757207821935511511060),(1471,1126024165952250003),(1472,64383048328718116948459667),(1473,15790975927630359339028),(1474,136903425654868),(1475,66499000599473590939918484),(1476,1720444884832141343),(1477,114852565098911132782731356),(1478,14020520860264573075564),(1479,1720444885033467935),(1480,1441184868859117585),(1481,828762948696006679),(1482,1724940787072729136),(1483,4686036006805302992944),(1484,117661972725812),(1485,35062058772539289297477652),(1486,2287643989510319243286),(1487,138552693194839),(1488,123159665344608),(1489,139652339056725),(1490,120960574455877),(1491,1607811458002108452),(1492,118211795779732),(1493,175930249445405),(1494,13134617772615780835396),(1495,1724940787072499760),(1497,38387859416318845739335711),(1498,572017629037068319),(1499,1396172513025081391),(1500,1720444884832100455),(1501,1013418780964036744),(1502,17613853160286055090968586459025743899),(1503,3137895),(1504,14094708658025489948703),(1505,139650795937950),(1506,117658348609669),(1507,3121509),(1508,13171538285660035973180),(1510,118210789040275),(1511,9150553435095270719608),(1512,896317493198864519),(1513,1441214007192395808),(1514,2576140873485644109582156943425570),(1515,292188005484523999757662027814),(1517,125358553636981),(1518,13208422764408774385734),(1519,1153045214430601376),(1520,1153060607928934560),(1521,314470019238996658162883674134),(1522,16712032368),(1523,8523224525002509770911),(1524,626468994951359375908892221589),(1525,9445746390018416705693),(1526,579420320474669516182225436829),(1527,846777897163235461),(1528,66497856896837421320347796),(1529,9445858995404277252220),(1530,8855473099851636269140),(1531,67792919964743010755796724112857366560),(1532,9445800442560800989344),(1533,9150670494044522881063),(1534,8301827554674377605256),(1535,614081130122138649675026276472),(1536,1720444884831887391),(1538,1135011021691650204),(1539,8449437547608159715461),(1540,5192928284428055190603983178080418),(1541,828762948898250902),(1542,38387564200829985162133536),(1543,5132071146352543551689834926194838),(1544,13208400242012121243686),(1545,981901280825409620),(1546,950360688592978068),(1548,828762946816958503),(1549,13577375657532561612848),(1550,131951059410985),(1551,631420148985217473379543826582),(1552,66497856797758229383905413),(1553,13208413748962578186278),(1554,886440029462144621684601004133),(1555,1080961229026295973),(1556,628944268906646712829074391188),(1557,14020097521899197399100),(1558,112713230590085),(1559,6494006103054195196039),(1560,1121495819527831593),(1561,1013417678029783111),(1562,7674638256169058181253),(1563,9445872513899338367173),(1564,14093884498194169970750),(1565,1135007172124975158),(1566,1135033560404377661),(1567,93696104915636158038458375),(1568,4686035992507624718367),(1569,125355601207437),(1570,14093884496544566927422),(1571,1720444884832165950),(1572,1720444885033213983),(1573,1720444885033214014),(1574,14093884496544365600855),(1575,3969690553140193580418909177543755855099625506),(1576,8855473082259450224692),(1577,3456759802610970293228846808983953707645419524),(1579,138553766912117),(1580,125356406153333),(1581,5192923331761425261497770068058322),(1583,4612194980717127966761),(1584,210015244214327),(1585,136353669718100),(1586,202317723689008),(1587,13208400238163494838351),(1588,77380587498732848476881044),(1590,968373436358566035),(1591,170427993604127),(1592,1697883450549501960),(1593,11437512784544503349267),(1594,7261830582517509964676751480389638),(1595,9408956488510785290360),(1596,37783101282035264676986933),(1597,1153060607593251003),(1598,108203214751036998244818985),(1599,31132127499066211769253919),(1600,9187437916045448609949),(1601,936862535100989575),(1603,131955623329889),(1605,990909030104211613),(1606,1139527817807437981),(1607,959375034069352613),(1608,139102516822221),(1609,9408979024651468054648),(1610,990909030104211589),(1611,1117010918779379832),(1612,9335169512216416477304),(1613,7637744768020833730696),(1614,435807185773826451725500874887),(1615,136351858475049),(1616,11437512784544503578655),(1617,14130485201232680140822),(1618,64382642513860942950875268),(1619,115759148765143262890180658),(1620,13134644792563942072388),(1621,1396180210076278806),(1622,14020097521898996146236),(1623,139104932864184),(1624,14020088509750529450013),(1625,14093884496544902029359),(1626,990910129817165981),(1627,238048428654624),(1628,9150553421901131186296),(1629,9150431836806961201300),(1630,968389381894627487),(1631,307042983687519092713074475052),(1632,13429788193594314162225),(1633,25390246427773483916345350),(1634,11843341154166113714198),(1635,1603345246199783460),(1636,9298127387684947132540),(1637,14227955809),(1639,13208400238163695902767),(1640,36574359997420865170718788),(1641,1135025312054083614),(1642,1459212464192790532),(1644,13134604257418516668484),(1645,209460992016416),(1646,2515296122367639808584604935618594),(1647,210015244697707),(1648,210015244722235),(1649,47525620711666919788909576546628583442),(1650,1441221708136013856),(1652,108312969494662),(1653,15385147574504980783164),(1654,140204444491960),(1655,1441220604194979871),(1656,10920657160112907026437),(1657,8634103167071704154212),(1658,1333121018260430853),(1659,13208413752811003355174),(1660,31132127499066211769253910),(1661,1914056232663302152),(1662,7932955736241568268447),(1663,14093884494345342009403),(1664,11437512780695877238815),(1665,76170591758968490734878868),(1666,36574359997421964816564294),(1667,626468995135826796303411855517),(1668,13208332681418425950249),(1669,9150553435095270621214),(1670,70730204196258027511496836),(1671,12064648055249806393410),(1673,14905446625006944854050),(1674,981902380337037398),(1675,2287612460464636952584),(1676,1139534415078654100),(1677,118211594346631),(1678,77078171670978891816689784),(1679,38387453520386983515840553),(1680,13208332683068297371689),(1681,633901773896658357115890008261),(1682,4686036001304187576351),(1683,9261292448533922095272),(1684,38388006981251042021662752),(1685,13135149197371340767300),(1686,139104932995256),(1687,9187325326054764413096),(1690,118211594076297),(1691,1720444884228038718),(1692,14093884496544365264951),(1693,968390476573605918),(1695,1720444884228038687),(1696,1860056473481953342),(1697,1400637077774827528),(1698,1148557009912430780),(1700,103366442524835),(1701,31131869213120133549252630),(1702,226503556464672),(1703,571987392467304470),(1704,13171538282360964087868),(1705,68915560935102388437680260),(1706,72845455265533976401526924),(1707,139652204839009),(1708,125358553464929),(1709,1720444884563697726),(1710,52896666541324006669254792),(1711,1080983771162443888),(1712,118211795796118),(1713,959366236432547868),(1714,4685981958111746252841),(1715,6678478045741919027240),(1716,8117526753722108256404),(1717,7859128219301800099880),(1718,1035923583082487959),(1719,1148536113754079262),(1720,1724940787072729168),(1721,5213210682546026171505261765771396),(1722,4686022496006420881488),(1723,120960709206212),(1724,959382182505652371),(1725,125908847075538),(1727,1035925232349929606),(1728,9445872506202488479932),(1729,968391031162069127),(1731,13134604257418516668452),(1732,1053966022494265479),(1733,1441221703773904944),(1735,633902378470239620021729198242),(1736,120960574963845),(1737,563012082606710825),(1738,1441182120549810207),(1739,120960574529669),(1740,15385107008019447037972),(1741,633901773896631326170330546338),(1742,8855432568010047725680),(1743,123709354033357),(1744,125908377288852),(1745,93091568137790504300855325),(1746,228706539716724),(1747,9408879933364501004454),(1749,9335178530960543547549),(1750,93998484012079937745469490),(1752,2924853),(1753,118211594543254),(1754,1026945524040351894),(1755,11437512784544503603231),(1756,1873523836016951304),(1757,117112082899092),(1758,35665599345142918205931542),(1759,1441185968370745361),(1760,210015244754999),(1761,14130737445697598799942),(1764,2924865),(1766,11437553347727475515423),(1767,1013427027905642644),(1768,106389641581193717604556832),(1769,1080994217999245484),(1770,292172589650920817312087097366),(1771,287236245327382477558554165316),(1772,11437553347727475515414),(1773,1143976435209003075),(1774,1616862088905768998),(1775,11363757332347545362452),(1776,11363716796102272589844),(1777,125908511531156),(1778,139102651064525),(1779,1153060607593439420),(1781,115466288296764196480933943),(1782,175926021685277),(1783,175930249560093),(1784,11363716799950899027988),(1785,175926021685279),(1786,175925887426591),(1787,125908847075476),(1788,125908847091925),(1789,1445725307226742815),(1790,120960574455955),(1792,125908376780947),(1793,8117288054694580748349)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752789,get4 s2752789 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752789 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ebc11d826b0601 0x82417287910e8e 0xa7c3a4823a8f5f 0x71410486b5199e) (w 0x14406487388e93 0xc142d7832b0056 0x1e1c55588211462 0x1c17286a10f12)) (q (w 0x78435a85a30646 0xc12015c0050412 0xb943a387af0042 0x1a023d7c323000e) (w 0x1ce41fa86c5098a 0x9422d86511982 0x209c2d785ad189e 0x8f411d804b0f5e))) (q (q (w 0x1ccc3ea88350056 0xc8c00386a10f36 0x1ad410485c11a42 0x78417287490b46) (w 0xae00281c50be6 0x132e36684cb0d01 0x1b1c1fa81510d01 0x116c3f38cbf0fa6)) (q (w 0x130c1474151800a 0x1b3426586810e5e 0x1944136802b02a2 0x209c2d785ad08b6) (w 0xc8c00386a10f5e 0x8ec0e285f31a42 0x8242e0823d0096 0x54600285a30d6a)))) (q (q (q (w 0x8f2261c1e70609 0x58a265c20b00da 0x60c0c2800d037a 0x2a8a0c1cc4303fa) (w 0x1a3a340c6d10aaa 0x11bc37d46cd8b4a 0x1ebe25c85a08e93 0x1a841828db10b5d)) (q (w 0xd541ab8326906b 0x24b659185be9253 0x27ea149c2950526 0x33ca14ac6a90d66) (w 0x1b3c347499f93d6 0x18641c986fa953b 0x2bbe02482109583 0x13ac591c0fd1949))) (q (q (w 0x454176832a9673 0x1aa435589709697 0x25fc35b89d0969f 0x2c740514b4f969e) (w 0x2ec66a88d8696ef 0x196a5e5c5610df1 0x2242148c2910536 0x6d41624bd99042)) (q (w 0xb9466283d2858b 0x1aea601c3a90d62 0x2ebc3824c1794c6 0x116c303875a975f) (w 0x313e00285af0b5a 0x45e1db81170649 0x1bfa5a4c3ff1691 0x1f842084c558d92))))) (q (q (q (q (w 0x21cc3e683d28823 0x11c617384708fc3 0x317625a84a90021 0x2ef2050c0050141) (w 0x145ea4bbd800a 0x25b6002896c97ab 0x1cba159c0050565 0x14004472f800a)) (q (w 0x1cf6002873c8013 0x1ce239ac0050e69 0x143cd4739800a 0x1e76002879c8f37) (w 0x1cca3cbc0050f2d 0x143ac4733800a 0x94600282508eb3 0x344a3adc0050eb5))) (q (q (w 0x141c44c6b800a 0x32160028cc28713 0x43a644c00519b9 0x14629410f800a) (w 0xefe00283be98a7 0x2522002c00512a5 0x1ab44a086a50b9a 0x32961d78df292a7)) (q (w 0x364468d80cd0fe5 0x24e42678a9f14ee 0x194c2cc850f0a4e 0x5c3f94cbf8e0a) (w 0x1e343688c5d0036 0x70437b85a10fd6 0x32fc49e87210ac2 0x254c4a382cf1116)))) (q (q (q (w 0x24ec4a089491266 0x1abc35686a50d62 0x254e0d283af128a 0x33062b08b2d0ded) (w 0x142c49d4cc38e42 0x34fc4a08cbf198b 0x24f265fc1a5075e 0x254c1d78cbf1986)) (q (w 0x133c1fe8a40997f 0x252434b86ba9987 0x36dc4998859197e 0x252c1bb88ad12a6) (w 0xf64652836706f2 0x205443c81a50f8a 0x1fca65fc3af0f66 0x346c6c88ccd81e6))) (q (q (w 0x24f4267885d0ace 0x1444289893b1272 0x254c6db89330a1a 0xde44a58377115a) (w 0x1f141ec8ca506ce 0x1ecc40a8879034a 0xebc6604cd7875e 0x143c49c4cc18e3e)) (q (w 0x1bdc673c56719bb 0x330449e87030d82 0x251c66b89490e3e 0x252c4568953197e) (w 0xf641b3837906ee 0x1f1440a8879194a 0x30aa4a9c1a5075e 0x339c350894b06f2)))))) (q (q (q (q (q (w 0x36844568527127e 0x28cc06c80e309d6 0x142c49d84cf12a6 0x34fa65fc50f1272) (w 0x251c4a087bb1102 0x1ac469685d31b6e 0x1fcc68d8933069a 0x339c5538d9101e6)) (q (w 0xde41bb894b115a 0x24e426783af05f2 0x24ec28989490a1e 0x19d45b94cc18a16) (w 0xc0c3338d5a96e7 0x32943e18a4516e6 0x2aac1d78cbf1982 0x18cc4fc495392a6))) (q (q (w 0x6ac59e4cbf8c5e 0xebc381866916e6 0x2a9c26789d09983 0x1e644064cd78a16) (w 0x231a406ca750f33 0x144c50b89bf19ae 0xebc51380eb01c6 0x164253accc101b2)) (q (w 0x140c2468cd78a36 0x76c2f5895299cf 0x54c150876b04a2 0x38c09b818d031e) (w 0x17cc0d583af01ba 0x6ac1ea87c30eea 0x1c0c3658acf0e0a 0x2cec53a8cc1075e)))) (q (q (q (w 0x1c0c3348b730356 0x3ac59e4153875e 0x25240f08b3a8543 0x27ec2e589ef0bae) (w 0x1ab435285eb0ed7 0x6ac5b981530cce 0x378c4db4953875e 0x27240f089e70a1e)) (q (w 0x78449d4a759282 0x174c53a4cc1938e 0x254c59e8b3b01b2 0x1abc35686a50ed6) (w 0xebc5b981530cce 0x32dc44041538356 0x6ac1d781530ed7 0x168c314891482a7))) (q (q (w 0x1d4397874a92a7 0x7ac39c87808e5f 0x1e5c3c282108e97 0x4400b88508f03) (w 0x10e253ac9dd0036 0x19f42df4cb78e7a 0x1d26236874899e7 0x10c2688c1e10609)) (q (w 0x36440188d1388ce 0x1bca698c3f71b76 0x1a9c4ff4d338d0e 0x38c45b4d3d8d4a) (w 0xa43a54d4781d6 0x1bfa3a5c3010606 0x354642b8a450c5e 0x356e129825d0731))))) (q (q (q (q (w 0x2aac29e80ef16f9 0x19d41814b7d9466 0x36165428a1c9afb 0x368a6c6c3a70652) (w 0x10c26d1c6a306ee 0xffc2788da98062 0x1adc08983289b5f 0x1ec411f4db785ca)) (q (w 0x37161048b248f63 0x371e104810b0649 0x11d251ac6c31469 0x17fc37a4dcb8c52) (w 0xff42db4de98bf2 0x1d6a6f9c5fd0bf2 0x8b419d4dff8c16 0x381e104823e9c0b))) (q (q (w 0xaa704c0dd1909 0x371418083b104e6 0x28c455586ad05ca 0x20842d687871596) (w 0x382e2d181e10f12 0x35b619d8d6d0679 0x38125d3cba70b59 0x8ea702c13105de)) (q (w 0x133c3474e0b9c16 0x383617785fd0bfe 0x12e40908b490fd1 0x173c03082e10452) (w 0x29dc20b85c50bae 0x144468a89dd1376 0x17ec12c850d0a26 0x112c223844104be)))) (q (q (q (w 0xec4b040618bfa 0xb8639e84108453 0x149c2ac8b331415 0x110626487a08823) (w 0x1aea223c1031345 0x184503444b9586 0xb7a3f4c5d500c3 0x96403087e90b9a)) (q (w 0x6ac473406184be 0x69446645cd87b2 0x215c3dd8af48fd3 0x2f2c46149a390c2) (w 0x25841bc83771416 0x383e2678a4095eb 0x38461d781a507b1 0x280c3968a3517e5))) (q (q (w 0x27740dc889d05b6 0x1a9c35c85f90bfe 0x2fce37e806113ee 0x9cc6338bb70eb5) (w 0x19ec33b86c908aa 0x311460d865b19fe 0xae44cd85ef0c52 0x28c403089f70d4e)) (q (w 0x9ce1d48a451596 0xea44738589141d 0x106459145ef874e 0x38562ad8cb49c27) (w 0xd0270bc50d1399 0xdd43ce4e19824e 0x29c41e94e1b86d2 0x7843508e0a9c3b))))))) (q (q (q (q (q (q (w 0xba41594e0b8412 0x14244e64e1f85ce 0x388617783528a13 0x1732711c1b707b1) (w 0x173615c839d078a 0x142415c85ef1c45 0x17be28989dc8a13 0x14262e6850912f5)) (q (w 0x1aec43087cd0e22 0x281c4f586a70d26 0xb7c3268be50bb6 0x17ec2ff8259045e) (w 0x173603089f704be 0x1aec43087cd0a11 0x1a4c03089f70d4e 0x17344a285e313d6))) (q (q (w 0x14262fd85ff0e22 0x251428485eb140d 0x1a4c35d45098b9a 0x38962898a068b9b) (w 0x96412f82df0bd6 0x1e5a284c5090cc6 0x1b8a0f4c1e90efe 0x385a331c6c50a5a)) (q (w 0x14244ee877f8aea 0xb7c3268be48a13 0x142450385eb1c4f 0x389a284c25f04b2) (w 0x389e2f5825f04b2 0xea44738e1912f5 0x280a70cc39d075e 0xae438386290bd2)))) (q (q (q (w 0x283c1d4806113ee 0x15dc4ee81b70a12 0x19b43348b089c53 0x2c2610489a30d76) (w 0x27dc3568e29128a 0x142450783a900c2 0xf62714ce27140e 0x2dd43e18e07028a)) (q (w 0x82419287b71462 0x251410489a29c0f 0x6a4501889d05b6 0x211c6c583d904e6) (w 0x218442b885f0f9a 0x1844fb86ad0572 0x281c2848a0f0752 0x17744a242739c4e))) (q (q (w 0x2a2c6f582091406 0xf643e18a31148a 0x133c64688c30342 0x282c4b089bb13d6) (w 0x1a4434b86950d26 0xae413986bb0cda 0xea403089f70d5a 0x389c5038509141e)) (q (w 0x9cc71488e684e7 0x15dc0db89dc84e7 0x21843e682b907b2 0xb6c0d288e685b7) (w 0x21843e682b907b2 0x49c710834285b7 0xe741d78e1911ce 0x14245078e2705b6))))) (q (q (q (q (w 0x2fca16dc27312f6 0x17e42ff82ef15ea 0x14245078e27140e 0x49c1e445dd86ce) (w 0xf4c2ee833f0676 0xb6c1248e1907b2 0x218442b87cd148a 0x283c15c826304be)) (q (w 0x926139897b0a12 0x1a544b08e0d1375 0x92435d42db8d2e 0x283c03089f70d5a) (w 0x9cc4bd82db0a12 0x281a124ce27140e 0x273471382738a1a 0xacc11d42498492))) (q (q (w 0x8ac0328d8285b7 0x9241228509845a 0x14444dd825f00c2 0xe741eb40619c2e) (w 0x9263ce883e848b 0xf6a2eec62d0eb5 0x389c503483f85fa 0x20a4608406180c2)) (q (w 0x2b846db4829965e 0x268e36186e4913b 0xc0c19480c90e95 0x28c10782e51b8a) (w 0x1a741bc8b27086e 0x22043a387bb0d86 0xea451a88791466 0x2b2c41181668193)))) (q (q (q (w 0x168c433886d10de 0x19641e58c4482cf 0x28cc420887d0146 0x180c4158acb105e) (w 0x25121e5c6c30c52 0x317c114474b8bd6 0x3864383422993d6 0xec4b088290402)) (q (w 0x1ab427989eb036e 0x25ec70289609517 0x283c3148a8a95c3 0xb2c1148a0b145a) (w 0x27dc2ef8be50e96 0x2a2e28589cd0ba6 0x2bd630386050eb5 0x2fce5458ced13b9))) (q (q (w 0x317e5458caf13b9 0x264c3bb839d15c1 0x317c50583cb1b96 0xb2c117825f13ee) (w 0x2fcc507874b17ca 0x17fc2b086f295c3 0xf340514c5f8bf2 0x2b843148dcb02ce)) (q (w 0x1b0c2e989f70d5a 0x32bc50586990c06 0x1d2c5f282cb13d6 0x2fcc5078a8b13ba) (w 0xec1cc474b8bbe 0x17ac2ef8567128a 0x964285850f1376 0x1bcc5078a7b04c6)))))) (q (q (q (q (q (w 0x1d2c35e85ff0bf2 0xf1c1a383989517 0x2a2c4ee857d18be 0x98c12f825914f6) (w 0x1af450787110bf2 0x2a2e2fd85ff0e96 0xf1c28585891399 0x1c44131825f0692)) (q (w 0x17fc3a586bd141e 0xd1c4bd4ae18bf6 0x282c285822897e7 0x2f9457089451516) (w 0x177c4f542298bbe 0x25844a2899315c3 0xf1c0d283470692 0x8a44ee857d11ce))) (q (q (w 0x98c12f8a8b1416 0x1d2c35e8a0f0e22 0x8a65f285fb0bfe 0xf1e0f086a10601) (w 0x27744dd81b70541 0xb9462f85670d42 0x25841cc89eb0752 0xd241a585e112f6)) (q (w 0x1bcc114826304b2 0x37a41b385ff0bf2 0x38224c9c74b0d7a 0x2584576890301d6) (w 0x25ec0298605068e 0x1ddc54985bf0cb2 0x27dc2d186ad0c52 0x1f2456588470ba6)))) (q (q (q (w 0x6dc1ed87c30f8a 0x1af46f483670452 0x264c4a282cb0e96 0x1ddc4fb4a8b97ca) (w 0x25ec3e185d31596 0xe640d6834707b6 0x2a2c4ee8c5f1186 0xd9c114826304b2)) (q (w 0xb2c3a586bd1bd2 0x2b845f28993128a 0x32635680c884c7 0xd2c4fb897b12c2) (w 0x1d2c4cd85d50692 0x98c5058be50452 0x264e3f080a28bab 0x364c3bb8bf312c1))) (q (q (w 0x2f94114874b0796 0x17544a282631416 0xf4a114c5d313ee 0x98e3568a351572) (w 0x239a114c22915c1 0x42c4e685d58aee 0x374629474b8226 0x266e0ec85b691cf)) (q (w 0x16dc276803d03f5 0x17f42fc8259099e 0x774161824083f7 0x17f625b85ee84b3) (w 0xf52545c2291c49 0x25841a983791c32 0x8a412f85091c1a 0xbd408e8b8095c3))))) (q (q (q (q (w 0x6942ea4b8189a6 0x78c1f985ae97cb 0xea43a5832497e7 0x2f94570897b0412) (w 0x144428689bb139a 0x27dc43087cd0f76 0x283c2e786a50d76 0x251454589dd0e3a)) (q (w 0x281c3488a030bd2 0x17f4503474b8452 0x1d2c2fec6650452 0x280c03085f90bf6) (w 0x280c39185ee8e97 0x1d2c5058229140e 0x1842fc85fb0bfa 0xe8c67f40619406))) (q (q (w 0x17fc1ca8bca8bdf 0x240c46189610bf2 0x1aec47f8859035a 0x27ac1b386930596) (w 0x383c6fc86f907de 0x1a942fc85ff0ab2 0x17ee1148a0700c2 0x7ec51a83151c31)) (q (w 0x36844fb8df30a12 0x1a9412f85cb07fa 0x7ee2678229140e 0x10441bf8cb51185) (w 0x364c30180a312c2 0x28cc36181fb13d6 0x1aec42b8a4510b2 0x281c4a286a50d22)))) (q (q (q (w 0x27342fd8a0b0452 0x2774288850d1376 0x8a45038061128a 0x1e5c103873483f7) (w 0x1046165865c84bf 0x8a4503851303f5 0x142616583d283f7 0x281c0fd877f141d)) (q (w 0x281c28989dd0452 0x175c4fb41fb8452 0x9ce11482728bf7 0x288a2fec3670df5) (w 0x32942ea474b868a 0x1a4c35d88610f9a 0x37e437c89eb06ce 0x17fc28889bb0ab2))) (q (q (w 0x15d450786a50bf2 0x9cc4e68229140e 0x2ee22eaca0b13ba 0x2ee42fd45f98d86) (w 0x1b0c35d8857148a 0x7ec2ba8a0f0d4a 0x1842ea869113ba 0x9cc4e68229140e)) (q (w 0x1a9460b8a2680c3 0x305c2fc41fb8d22 0x281c289806084e7 0x6dc5a340618452) (w 0x84c3ac87828453 0x17560a084768427 0x17ee1d683a30f35 0x21a22ffcbdd1889)))))))) (q (q (q (q (q (q (q (w 0x19dc2df477f81f2 0x230e3148bb910d3 0x2c9208cc1190e69 0x16fa4a2c3d30462) (w 0x12aa14bc297053e 0x14c437344ab85c6 0x1e7c0ee879a92c3 0x26ee0da8ac892f7)) (q (w 0x18e24e6c72315ad 0x16824eecc230906 0x183c37249eb837e 0x280e039824093ef) (w 0x281e37c86c10dfd 0xbfa505c6c70dc9 0xbfa507c1e106ee 0x27da545c37503ca))) (q (q (w 0x8c460849f786fa 0x2b861b68a0a8463 0x303a5a3cb010f2d 0x846784be580c2) (w 0x840148240981f 0x11f424186568043 0x17c45998a088907 0x76c1ba82fe8caf)) (q (w 0xece36583b29847 0x1c1262fc26d0481 0x2a40334cf18c62 0x275c2b088bc9b17) (w 0xdd41b482da9b6f 0xe841d5879685b7 0x23b42b088a69bd3 0x381633d86e29be7)))) (q (q (q (w 0x2c0e2db80391605 0xb9c706c2b30b7d 0xcea70bc67d05d2 0xbfa70cc1d503a6) (w 0x258a710c1db0702 0x31ca712c9590e46 0x1841324c73822a 0x21de030887684cb)) (q (w 0xe3a595c0611655 0x1841c5438f80c2 0x2aa60308aa88717 0xe3255bc061156d) (w 0x184614438d80c2 0x30260308c089853 0x2bf260fc061183d 0x1840084afd80c2))) (q (q (w 0x5e03080168023 0x26aa00dc0610035 0x1845f649ab80c2 0x34360308d0c97db) (w 0x363a6cdc0611b35 0x1846c44d8f80c2 0x341e0308d069b13 0x247262ec06118b9)) (q (w 0xbac427406180c2 0x44429484f8d8e 0x389e0918340923b 0x2022714c3a50f35) (w 0x36240088e2b8036 0x2122716c4ad0946 0x38be008801b002e 0x247600d80171239))))) (q (q (q (q (w 0x1fca718c8470cb1 0x10a719c0110036 0x19ec1804e358116 0x4400b8e2a9c6f) (w 0xda41ba879a9c57 0x38ee1bf88ac9c73 0x1b9a71ec0eb12b1 0x6d44414e379c6e)) (q (w 0x7540e8831c9107 0x39062d185ae9c7f 0x1132721c0eb12c5 0x16c2722c4a3095a) (w 0xe2c54d45b18c06 0x99254dc3c3156e 0x6140bf809102b2 0xeec1324e47871e))) (q (q (w 0x168c63a4e498782 0x6c00b801c9c97 0xe3437b4e4d8022 0xf5e66783d69c9f) (w 0x333e2c1858b14e9 0x38ca728c2bf07a5 0x14cc4654e33802e 0xe3c5f882649ca7)) (q (w 0x474091885097e3 0x395e31887009cab 0x39662b8857b1239 0x7aa72dc6310cb1) (w 0x9be182830304de 0x3976091811d134d 0x366a72fc0e5118d 0x47400e4d9b8786)))) (q (q (q (w 0x398e07288ba9cc3 0x399625683fb0861 0x209618d838d1049 0x246a533c71314cd) (w 0x2954051491b8e42 0x399e2a7898a94ab 0x39a625484b51315 0xbc61328b3f05e1)) (q (w 0x2cfe39184bd0b41 0x3272735c57b1315 0x18a45ee4c9d80ee 0x2d665ac8b8a97bb) (w 0x3512736c7cd1099 0x396a737c3590c46 0x9a432c4e719966 0xbac6538cfe9ce7))) (q (q (w 0x19ec3804ca78d96 0x327273ac32919ff 0x8342df42d785ae 0x18246ff4c9d8c5a) (w 0x153c2af801a9bff 0x39e633b8c4e9cef 0x39ee32e847f0cb1 0x399a26dc0d109b5)) (q (w 0x15e44c54e678abe 0x157448e4e7d8ade 0xafc72d4e7f8a9a 0x3a0e256898a9d03) (w 0x1e023d4c7a91089 0x2f441f44e85875a 0x47409188089d0f 0x14ec296875a9d13)))))) (q (q (q (q (q (w 0x3a3639a8de89d17 0x1682747c3c10685 0x1adc4bb4e918966 0x102465b4e938d66) (w 0x127432d4cb7881a 0xaf615e87069d2b 0x3a5e2a6855d1315 0x3032714c39f1c51)) (q (w 0x5ac0b44c0d859e 0xeb4163878082d3 0x2b2c0a84e998746 0x3a762ef89749d37) (w 0x209c40f87911d35 0xb942d181e10b5a 0x1b3c24787109d37 0x25b6710896c891f))) (q (q (w 0x224617f88b31121 0x992459cc4316c1 0x17944b1436586ca 0x18c43178e7896c3) (w 0x39e61d987050e06 0x3a7e5658a451185 0x39241a1822306c9 0x3a865b9830486cb)) (q (w 0x361a31ec63d1b1d 0x3a8e3d58601033e 0x2dca752c39d14e5 0x2bdc1ea8ea79572) (w 0x197c6c74af78752 0xe8c5ea4ea98c32 0x2a02755c7030dfe 0x210c32c4ead8ac2)))) (q (q (q (w 0x3ac63238b789d5f 0x2fe63798bf9146d 0xb7a384c7091b0d 0xaa606280bd0552) (w 0x80c759c7391c71 0x18742b486f29d6b 0x3ae65838d369d6f 0x3ac272ccbe11cb1)) (q (w 0xd7c1cc4eb1891e 0x88e1118e8e9d77 0x38e2515ca2b0821 0x2c046f44e8f857e) (w 0x18ac2ee4b018756 0x12c404984788bbb 0x3af630e83f90ad2 0x9041ba80491601))) (q (q (w 0x1e441ed83d916c6 0x2c060f082cb0f9a 0xb6a75fc1db0601 0x6b457642db85fa) (w 0x3b0e70e82fe9d83 0x58a753cea71679 0x2dcc18145258a4a 0x1f0c3e28a451556)) (q (w 0x1abc62a4ec587a6 0x2d2e35b8b4a98ab 0x2cca763c6a50615 0x1adc6394b338d22) (w 0x37663588dd898e7 0x32226f8c6971be1 0x1a4435d4c8984da 0x130e35084c29d93))))) (q (q (q (q (w 0x372a238c6a308e1 0x1ab451a4dcb8d5a 0x371635a8dc4946b 0x2fca170c3e105c1) (w 0x1a642d84bf38d3e 0xbc61c582f08b63 0x2e2a401c69d1005 0x1ad464e4b8b8d32)) (q (w 0x19863308ea8993b 0x2df2595ce3f1655 0xd1454d4b7d8d3a 0x37fe2f88dfe9537) (w 0x32da57ac5f115e9 0x1ab474f43e187c2 0x17762f985dc996f 0xa4a614ce3f1851))) (q (q (w 0x1a8c1504293841a 0x230e35688c28543 0x329a412ce3f1049 0x7840a843b18762) (w 0x329e3568eaa82a3 0xb6a627ccc7189d 0xe5454a40218042 0xc6c34684ea85b7)) (q (w 0x3a7e1ca80fb0ace 0x2df216bc1bb05ad 0x1ad41494b7d870a 0x3a6e3508e9a8527) (w 0x2d521d8c6b10761 0x34dc48a88810cfa 0x1e4415b49158c52 0x1bcc75182fe856f)))) (q (q (q (w 0x784756856106ce 0x177c4f94b558d9e 0x3aa61b3891a9d47 0x542755ca6d1b89) (w 0xf42765cacb16ea 0x13d42e04ecd8f86 0x1acc3d9882b064a 0x3b4634383429d9f)) (q (w 0x1c22735c5711cd5 0x2c543ae4ed38c52 0x926124863a962b 0x1f144408aab1d41) (w 0xebc16583d91602 0x77c182463b83c2 0x3a8675383d49603 0x20b46ec84f51525))) (q (q (w 0x34dc440887b0f76 0x1d4c3bb44f58752 0x39445547538412 0x1b4c14281828eef) (w 0x60e34086fb18d2 0x1c1a340c0e51159 0x60c5514c698c62 0x2f2a0c1c3950ac2)) (q (w 0x158449281851166 0x60e0c18723072a 0xfa2459c6231a0d 0x48c40749258836) (w 0xe3463d82649547 0x31ee00d88d89797 0x5c00d801107d9 0x32261b48c889a0f))))))) (q (q (q (q (q (q (w 0x78455588211121 0x17ec634879a9123 0x12634c36906ea 0x1a8454582ff03ce) (w 0x31a67478c68800b 0x2f62753c5fb1d41 0x3abe7578bd99556 0xd9c1bb8ead118d)) (q (w 0x2ffc31082de9dab 0x1a34269847917ce 0x39ac1fb8c910126 0x6940d688eb118e) (w 0x85216fc4b90ab2 0x1b4451b40498092 0x6d416f88a0842b 0x10c407c892485bf))) (q (q (w 0x39ac06383f709e2 0x18ec63488eb0e72 0x1cc03888a10972 0x28142dc806900da) (w 0x231c3508927134a 0x2e4a063caed06ee 0xc140a383d905c6 0x2dd455587650f92)) (q (w 0x31c12087890f1e 0xb7c5768ed51432 0x1a840f082cb0ab2 0x26fc4f78a1113c2) (w 0x142c2e785d306a6 0x174c4bf40c78a0e 0x174c4a440c7818e 0x18ee2e9896485bf)))) (q (q (q (w 0x31e2e582df018e 0xb7e2a885631c65 0x1e3e07984d3154d 0x106c09180791b15) (w 0xf42784925844e 0x1b3c4d78a429727 0x7540e9833e935f 0x27ae25c89ea97cf)) (q (w 0x17ec1ea8e8f07b1 0x362e1d68e5697ff 0x3a3e04580f90309 0x56c0ca8c5d0179) (w 0x31e28680c6832b 0x2dfc6c880ff09d5 0xee276ac6d109a2 0x158c4c543b984a2))) (q (q (w 0xa9c1324ed78aa2 0x1b44648898a854f 0x300450c4ed98d0a 0x156437b8a810d82) (w 0x3a8276dc507137e 0x37ee1d78ca51bf6 0x17ea063c5d7018d 0x158445b4edd858e)) (q (w 0x316c6994edf8ab2 0x652343c6870d1a 0x120cac08b037a 0xf340024c5b9c72) (w 0xdec3cd4ee1875a 0x3b741ed4ee386d6 0x1a1456a4edd87aa 0x38e2772c6171922))))) (q (q (q (q (w 0x93e5ff8edd049e 0xebc7504bff8e72 0x3b9e17383029dbb 0x304a774c0f3134d) (w 0x15f450c4eeb8952 0x9a41ed4eed91d6 0x1c0a777c37505fe 0x2272778c7bb1102)) (q (w 0x256244ec3a7034a 0x1a846884ef38a16 0x3bd62e589ef1a23 0xb946ec81cd1dd9) (w 0x1ecc5558ef4839b 0x25241728113039a 0x3bd628589e0839b 0x143406385d3039a))) (q (q (w 0x143431d40c78bae 0x2a0c51e40c7818e 0x7362b38aa709e2 0x2a42541c50d13c1) (w 0x3646fb8ef781b2 0x231a77cc559018e 0x173c77c4efb8a1a 0x6c1f34ef99506)) (q (w 0x100c200844d002e 0x4fc0368bfe8807 0x26fa5ffc0dd01ce 0x141c77c8efd8a1a) (w 0x2f0c4594ef98a16 0x262c19d81230c86 0x1a242688ad10b8a 0x89c20d83f70d1a)))) (q (q (q (w 0x172c48f84f110ba 0x14344bf8927118e 0x3b7c06c85d706a6 0x38c77c86fd0e5a) (w 0x141c77e8507018e 0x22cc3918a829167 0x3062459c50b1df2 0x14344b24a838206)) (q (w 0x3ad2459c8b31df3 0xbf45ff8239040e 0x28c46018b750f86 0x25246ec82cb0f6e) (w 0x175c2868a051422 0x39c19180070226 0x39ac475420781ba 0xc041b38edb155e))) (q (q (w 0x171c4f786a103c2 0x278439185d11292 0x1eec55588810a16 0x14344638dd90f66) (w 0x44c17280e3040e 0x81e45980c71df2 0x81a11cc83f0481 0x37dc54842078ba6)) (q (w 0x37dc0e645c78ab2 0x278438b84650ace 0x249c4df8a19118e 0x364283850d0a16) (w 0x31e06380e3040e 0x7363e687910471 0x2472063c5d3018d 0x391a11cc5510ac6)))))) (q (q (q (q (q (w 0x80c59244658376 0xb3c44545d1876a 0x2a405e483f8596 0x240c4c782fe9167) (w 0x90457d82fe97ff 0xf1c2558b2e9807 0x387670e83c68957 0x130a723cacb0055)) (q (w 0xba464240ed81da 0x134427444c385fe 0xcea75ac551190b 0x13443474edb8d1a) (w 0x3be60ea81d7089a 0x3bfe30c827b0cc9 0x13ba780c7a51a21 0x4400b83eb01fe))) (q (q (w 0x1874201844d0036 0x1d1c6078d109e07 0x3a6c6c388270f22 0x82417286a103c2) (w 0x303c37783c6981f 0x11bc27846ef85ca 0x3a6e3678a43146e 0x13a20e7c3ef039d)) (q (w 0x36c417f4f058d0a 0x3be431e8bca9e0f 0x1b3c2ac8ac10af2 0x2ac05f463d89fe) (w 0x3c2e16a80791e13 0x3c362a8856314e9 0x190c112841d0b89 0x3c3e06680fe8c87)))) (q (q (q (w 0x3b3651883671d99 0x3ad2788c6851481 0x3c4261bc6d1186e 0x15646c086f70b66) (w 0x3c0c1f28a408b67 0xfaa1f2c5590806 0x3adc00b8f03889a 0x29043c7877f0d0a)) (q (w 0xf962ac840307ca 0x168451b842b1e21 0x33ea215c55917c2 0x36e267dc7b700e6) (w 0x22440f082cd00e6 0x3c565608bca9e27 0xf6278bc45b07e9 0x99278cc3ad0576))) (q (q (w 0x39541a14f1b85aa 0x3c761ce83a912e6 0x1bda78fcc550f3d 0x352447b4f059e0a) (w 0x3c860d688ba9a93 0x240a2a3c7990a8d 0x130e0f083c70986 0x3c8e315840914c1)) (q (w 0x3c9625884a71c65 0x3152793c6890b6d 0x45408c4f298c52 0x46615f8780822b) (w 0x3b92551c11d1545 0x44c6ec4ee58ab2 0x3b8e06d8ee29e57 0x3cb634988911b49))))) (q (q (q (q (w 0x3cbe6af857b11d1 0x29ea798c1230685 0xddc4434f3386ce 0x1ce408a8c3e910f) (w 0x4561cf8e290f2e 0x4261fca451a6d 0x1962257c4a5095e 0xb345014f35858e)) (q (w 0x3ce625384309e6f 0x3bde2ac8ef71121 0x29e37c80a7063d 0x3c52798c2271e61) (w 0x27ca12ec26104ba 0x361a607c9ff181e 0x1ccc3d14a2b9456 0x2b3c73c4f3b85a2))) (q (q (w 0x25341d489329cf3 0x36ac23780a69e7b 0x323427886850d1a 0x29e2b380fb072a) (w 0x188a5b8c90316e1 0xde45a04f3f8e92 0x3d0e2ba89da9e83 0x133c6654f458a26)) (q (w 0x3d142e98a049997 0x3d1650689cb13ea 0xb2c35081e10e11 0x17942ef8a0113d2) (w 0x17ac4a18c3112be 0x17cc2f88513140a 0x67c4378a7e9e8f 0x17dc2f881e1198e)))) (q (q (q (w 0x3d1c7a24f498d32 0x216e42d86ba9e8b 0x28344e58f451e85 0xa1433086229e87) (w 0x2db46a283590b6a 0x6c3f642859812 0x29fa2dac0170022 0x257a330c5f10bee)) (q (w 0x17ac4a14d4586f2 0xd041ce87049e8b 0x26e43b888c09e8f 0x3d2e06c80eb01c6) (w 0x35161b38b671a89 0x3d362a6855d0b69 0x280444885d913d1 0x3d2c38282cb10f2))) (q (q (w 0x257c0d283af0e0e 0x32bc1a483471286 0x37944dc4f4b8be6 0x3d2a7a7c5b50a22) (w 0x3d347a78a050e42 0x250c7a489e89e97 0x7cc2f5840312be 0x3d027a4c4cf09d2)) (q (w 0x257c7a0c1a5075e 0x3d244dc869b03e6 0x3d2c50485f70be2 0x2a540e387ec9e93) (w 0x35144af88c105de 0x329453f836706fe 0x250c3e68a330692 0x1c14165888110f2))))))))) (q (q (q (q (q (q (q (q (w 0x28040d283af0e0e 0x17cc2fb85f10e4a 0x1d1c6be830a838f 0x2df41c2887310f2) (w 0x26e44608b4d0dc6 0x149c2ab855f0d3a 0x71c0f98f4912be 0x16d42f985f70be2)) (q (w 0x29e20e3cf4b1412 0x14444dc88c1899e 0x21e451986570a4e 0x71c50286911d8e) (w 0x16d42f98f4b1412 0x15dc2b9856d11ca 0x71e4bc89cb1e86 0x3d122dac5131409))) (q (q (w 0x16d64ed85b51862 0x195e0e3851313b5 0x27d43568dc319bd 0x17d42f98407082e) (w 0x28cc5c68d908beb 0x337c28788791372 0x17dc2f88d1b0fda 0x332c34e85f5179a)) (q (w 0x13b42448da891cb 0x37941ff8eb50022 0x346c3f6850f1372 0x2f344728a091996) (w 0x174c4fa45f58bea 0x28142fa86ad11cb 0x276c2da895f0cae 0x25e44e58f43038e)))) (q (q (q (w 0x16d65358598838f 0x80c12f45f58f3a 0x97e0a6835c8407 0x1962043c463010d) (w 0x1ac46e6435d8c06 0x195e1bb883688c7 0x2df60ea81d70d1d 0x2e360da81a51109)) (q (w 0x201a618c0650685 0x14344854ccb8a0e 0x35164108cd899bf 0x38ba6bec8690e01) (w 0x304a6d4cd5f0b9e 0x383a6e1cd150a0e 0x5c00d844d07ce 0x317625a8c5d1826))) (q (q (w 0x1bca6e6c5770255 0x19b47024f4396ae 0x1ba433486ea9c0b 0x4a409083e68dd3) (w 0x3d166328a008dd7 0x1bec37c86cf0e59 0x20b411885ac9e93 0x2e5c43c887b1042)) (q (w 0x1a642d185f90c52 0xe0c75f42318c06 0x3d2e3608c469d7f 0xe6a7a6c68d1b75) (w 0x12c2e0415f82be 0xea436189929e9f 0x208c5d686ba9327 0x36925d6c6931586))))) (q (q (q (q (w 0x23d437288210cde 0x2eb65d6886d0d26 0x36962868a9f1035 0x3d464b8850712dd) (w 0x184e3ce88390c25 0x7ca588c4991621 0x1ca43e14f538e4a 0x3d561ea86690e53)) (q (w 0x26727abc37702a5 0x364c4e0499d870a 0x3d6e1bc81529eb3 0x3d7636386c51bfd) (w 0x4b2131c2cb04c5 0x6d45c84f5f819a 0x16142bf891c9ec3 0x3d9628689569ec7))) (q (q (w 0x2c5a7b3c54f0899 0x3aae0f083a91d56 0x2df27b4c7131d61 0x157c7b34f6b899e) (w 0x3db660b87009ecf 0x3be27b7c6cf1ed5 0x149c3744ef98daa 0x16a61f785a909e2)) (q (w 0x1132644c2cb1911 0xd8a7b8c5810b0e 0x155c5ef4f7395c6 0xd9c1bc8d4897bf) (w 0x7546b1831c9eeb 0x233a7bbc1d1002a 0xea41d7883d19fa 0x5400781d50032)))) (q (q (q (w 0x3be27bcc39d03a6 0x1fca77cc445087e 0x3fc2db85eb0076 0x1614226856508e6) (w 0x2df4274851d0db2 0x201c40d84cf09da 0x3c00c850f0a16 0x9840eb81d1002a)) (q (w 0x11ce28989a683af 0x54007801903ae 0x98429186d883af 0x161477c844c8a3b) (w 0xfdc2678b7d0a3a 0x143c28588071036 0x54007801903ae 0x147631487f883af))) (q (q (w 0x174c3f988490596 0x24bc7b888d90bd6 0x201c40d8de51ede 0x3c00c850f0a16) (w 0x6423981d7002a 0x23da0ebc015001e 0x36407587771652 0x16f23bbc1d103aa)) (q (w 0xfd256cc5bf15b2 0x14a440e47d78fae 0x1e9476587aa903b 0x3da44974b2985ca) (w 0x2df612d839d0752 0x3fa765c55b09e1 0x5d42d04f718ab6 0x6f44554f7b8e92)))))) (q (q (q (q (q (w 0xf6c1d3837f119e 0xf4a7bec19b07b2 0x3ec1cd4f7f9ef2 0x75412a8d49063a) (w 0x352647b826103a2 0x741bf81ad16b5 0x31ba5adc5270ab6 0x15f43e188d91462)) (q (w 0x3c00c85a11efa 0x2d6c7228f7d802a 0x218c497871b1df2 0x1fcc41e82cb0412) (w 0x243c6a4834b068e 0x642e9884903ae 0x1a643018015001e 0x11325adc2f91256))) (q (q (w 0x3df425684a30ade 0x3c3f988490412 0x352638d8019002a 0x9541cd8101063d) (w 0x74400781d50032 0x15e47b3439b84c2 0x824431892f1a92 0xd1c3f9883d0596)) (q (w 0x21240eb890f0696 0x5400780190ba6 0x1b0c52a86589a93 0x243a52ac6030c52) (w 0x17ac4794e4599da 0x24bc52a82cb1df3 0xe6c6a48f751c8a 0x174c42481d716b6)))) (q (q (q (w 0x24ac00a800f0032 0x214c6c98ef88737 0x3c00c892b0736 0x40c0a3439b802a) (w 0x35260ef8e1e96b7 0xe6e1cd85df1225 0x7043c48f3710a9 0x214c07f8ef703c2)) (q (w 0x3c3f987f51522 0x19342158019002a 0x243c1cd87210bbe 0x3cfc7824e4583ae) (w 0x391277bc5591b02 0x2a4477b83130bd6 0x32bc12a864d0bbe 0x75c487839b0e42))) (q (q (w 0x24bc3e28f7e9c8b 0xe6417f8b551556 0x2124130825506ce 0x75c48787210ba6) (w 0xe6c283881b0eee 0xb2c72289070d46 0x3c00a885303c2 0x158445542618032)) (q (w 0x3b0c30083770df6 0x24bc3148f791d5e 0xb2c0f082611cde 0x174c42482550c9a) (w 0x1ddc0eb890f0e42 0x391448385071036 0x643fa88530736 0x177c77c8015001e))))) (q (q (q (q (w 0x18043148b9484c3 0x1b0437d892f188a 0x2b5c1ca85611d5a 0x7cc41e8b7d1092) (w 0xb2c32685d30e42 0x32bc130834b0fe6 0x640eb890f0736 0x233a1ccc015001e)) (q (w 0x1f0c5188c6f0aee 0x6b418f836707a2 0xb2c1cc801d0202 0x20f43f98b7d0412) (w 0x206c13081f30696 0x1c8472289070a0e 0x174c424839b195e 0x3c0ea80190c9a))) (q (q (w 0x75c48781d1002a 0x201c661891284c3 0x206c47f86950d26 0x5400c800f0a1a) (w 0x383c1fe8ef68733 0xd9c1cdc31f0202 0x75412a864d0732 0x206c0eb890f03a2)) (q (w 0x1a9c00e81ad0a1a 0x640078261134e 0x9541cd4777802a 0x74400781d50032) (w 0xc4c216824c8737 0x1564489ce0f1b4a 0x143440d81d303a2 0x5400c800f134e)))) (q (q (q (w 0x241e288890696ab 0xb2c479839b16aa 0x243c32687770572 0x269c286881b03ae) (w 0x3c00c801504c2 0x98448389a68737 0x1dde0078019002a 0x1f0c52284170d05)) (q (w 0x24bc3528f7907aa 0x74c3bb8f6f1ed6 0x143440d801d035a 0x640078261134e) (w 0x16cc77b4b55802a 0x2d541b3831f0202 0x954326839b122e 0x75c48781d103aa))) (q (q (w 0x206a1cdc019001e 0x9844d3850d1bf2 0x156400a8019001e 0x311a48bc1d7121e) (w 0x374c37c86c11ef2 0x1a4c35d8857148a 0x156470789170fea 0x954326831f0202)) (q (w 0x143440d81d103aa 0x269c38b892f0d4a 0x75c487839b04c2 0x4060078019002a) (w 0x206c0e981d11225 0x5400c800f0a1a 0xae416588f3120e 0x4041b386f10732))))))) (q (q (q (q (q (q (w 0x1c5c49786a5035a 0x269c0eb890f0736 0x6400a801d04c2 0x14344d34101801e) (w 0x64007826103a3 0x180c5d641d5802a 0x37e427487f507de 0x640078261134e)) (q (w 0x113212ac4cf002a 0x367c12a854b0ae6 0xdfc26781d7121e 0x75440d81011256) (w 0x3c00c8015003a 0x3c13089a7120e 0xf6a00ec0150032 0x1dda080c2cf036a))) (q (q (w 0x740eb890f1c2a 0x3c13089a719be 0x243a00ec0150032 0x75440d81d70aea) (w 0x95600a8019001e 0x20c0e085730165 0x22ac42a88f30972 0x221c56482b90596)) (q (w 0x61c0d287e9075e 0x1f340eb890f04b6 0x75440d86bb10c2 0x1a5c12a892f0d4a) (w 0x9844d3801d10a6 0x7600a8019001e 0x206c0eb8577121d 0x5400c800f03aa)))) (q (q (q (w 0x212200ec01d119e 0x75610080b38b8a 0x75e2bb81a511b1 0x11240eb81b714e9) (w 0x75e00e843d0886 0x4aa12ac51314e9 0x28b42c4825b8666 0x15d412a42618a06)) (q (w 0x74224843d0886 0x954130898a84ab 0xfa422483ed0d1e 0x741f5843d0886) (w 0xde46de42618d9e 0x149c5bd439985ca 0x13b406c84e9167a 0x1f14519850f100e))) (q (q (w 0xe6e34e837907aa 0x1dde0f982ef1ae5 0x16241cd88530256 0xfac1f483e70a06) (w 0x20242ba8a7503ae 0x110c12a898b04c2 0x95600e843d0892 0x9541d3858911b1)) (q (w 0x20f43bb847284ab 0x29d41f583e904aa 0x112421e84430aea 0x177c4cf4255803a) (w 0x262c2f587f31b26 0x110c2ba8a750a26 0x214c00e8449087a 0x96c347425584aa))))) (q (q (q (q (w 0x140c4c58589145a 0x95440486cf0a26 0x11241f6857514ea 0xfac21e844307d2) (w 0x16542c84255803a 0x95400e84430892 0x189c31480b284b7 0xcdc3f982cb0e0e)) (q (w 0x75c1f68caf0bd6 0x95440788d9075e 0x741f483eb0a06 0x9862e988488167) (w 0x1fca19bc2cb15b6 0x202419b839b8bd6 0xebc12d8a750166 0x10f4221844911b2))) (q (q (w 0x95440781d7003a 0x741f583e9197a 0x34dc31381d48167 0xfa41f687070a86) (w 0xf643e18a45003a 0x203c0eb82cb0752 0xe6c059883d04aa 0x140c6e68a748167)) (q (w 0x110c1f484490a26 0x269c00e83eb087a 0x7ea0eac3230166 0x236440481d7875e) (w 0x29d440381271c1e 0x20f428985110a06 0x112405989a703aa 0x10f422183e907ce)))) (q (q (q (w 0x954407801d07d6 0x37c07487388167 0x7563ec8ad881d3 0x345212ac0b31b85) (w 0x10f422180b30a1a 0x13a212dc01d0892 0xcde00e83eb07ce 0x34541cdc50b14e9)) (q (w 0x112421e84430166 0xf9c2768f71003a 0x7419b82f907d6 0x11240598d151996) (w 0xcde00e843d0886 0x2cc68a85eb03a1 0x7421e84430892 0x986104826083a3))) (q (q (w 0x7142ee84510821 0x20bc42385ab03ba 0x1ecc3db88210d16 0xfa634c860307ba) (w 0x2e9c0ee81e30229 0x2d2c19382cb074a 0x345435b83dd0fda 0x21243f982610166)) (q (w 0x110c22481d10ba6 0x1b1c1f4801d087a 0x180c33d86770d8a 0x1fcc2ef87f50d32) (w 0x96c4c585d31092 0x10f4221844903a2 0x13dc1954115803a 0x1ce43cd82eb109e)))))) (q (q (q (q (q (w 0x10340ee81e31696 0x208c31685c10b5a 0x21b40b387bb1596 0x168c5c5887310ce) (w 0x9842e98849022a 0x7443f983dd0fda 0x177c3fa86990c06 0x345435b825b1316)) (q (w 0x112421e84430166 0x1c2c35f4115803a 0x7442ef8d270db2 0x214c1a382ef0d1e) (w 0x741f58449066e 0x262c08a883d07da 0x10f4221844904b6 0x95208ac6db003a))) (q (q (w 0x11241f383eb09d2 0x149c00e843d0886 0x29041cd4115822a 0xf9c08a88091b86) (w 0x11240598d1507d6 0x2ce00e843d0886 0xdcc1c38e710eb5 0x310208ac53f0a5e)) (q (w 0x69462041678352 0x95628389be83a3 0x1e6a12dc62f1d8d 0x28a130c5fb19e2) (w 0x1b0c5998d51022a 0x291442c8a330c06 0x45642f884710ae 0xf5a19bc0dd0011)))) (q (q (q (w 0x21843e685a3052e 0x122a1b9c8571596 0x2ca14bc5a3052e 0x6c1cdcd5f0022) (w 0x15bc1ebc4ad1b12 0xf7638d878d0b42 0x28521f4c0791165 0xfb62f28ea31b26)) (q (w 0x11ce3e28a330dd1 0x3a8c50a8bd30c06 0x232c1bf81ad0bca 0x122e4a685270ab6) (w 0x1ba427bca6517a5 0x1c2e1bf81ad0b23 0xf1a3bbca331c6d 0xf1e5558a3316f6))) (q (q (w 0x1dda0dcc1b91721 0x11bc69147779556 0x13ac2788a3d0d0a 0x1f6628589e488df) (w 0x24123f6c5eb1431 0x122e6578a1b0916 0x13b426787d913a9 0xc5c187848b191e)) (q (w 0xa0650c82810622 0x3a8a187caa3067d 0x2534285803b0b4e 0xc4650c89690fda) (w 0x310c0ad857b0805 0x3ec278818502fe 0x69446588ef0ab6 0x2e9a245c19b035a))))) (q (q (q (q (w 0x27fc3ecc2090b46 0x3a8c2e986990c06 0xc3c5e18d2e8feb 0x1f1c3c5823b0402) (w 0x203c098839d07b2 0xc3e4a682ef16ce 0xb2c18787f51305 0x286c35f8725142a)) (q (w 0xc3e4a68a97195e 0x286c34c86030fb1 0x27fc50a85c70596 0x260c75185d30bca) (w 0xc3c1a383150d7a 0x2794245894d03b2 0x25a43f682810622 0x7fa140c9c31432))) (q (q (w 0xc3e2788df70082 0xc3c01e85df03fd 0x286c1f6894c861f 0xc4617c830f0ab2) (w 0x28521f6cbd316bd 0x25342f28ea315da 0xc444f281b706ee 0x7fa245c8cb01c6)) (q (w 0x275420985db1692 0x285445284bb0a16 0x1ddc3e28bd31ec2 0x286c04d869d06f2) (w 0x122c2b385530aca 0x253417c81d9036e 0x2864293831113ca 0xc460208b9283ff)))) (q (q (q (w 0x286417c81ff061d 0xc3e165823a83ff 0xc04245c67b0145 0x209c0cf874710de) (w 0x12ee34e86031b0e 0x286414085eb03fd 0xf427641ff9386 0x20d201ec4cf0082)) (q (w 0x15cc04d42818b46 0x1fb62678d9f0a96 0x1fd62b285530021 0xc442ab854b0021) (w 0x212628981fe907b 0x1fb626787ed09d1 0x15cc2b68d9f00c1 0x21244f287ed099e))) (q (q (w 0x155c74840619386 0x38c1c282fe8fdb 0x58e28f81629093 0x80a28fc4d31af1) (w 0x3afc06e80e706e2 0x1d1c1958a8f162e 0x213e17286910f76 0xe1e1c3860b0dd1)) (q (w 0x35a2305c55b1bed 0x14344ea49058ab6 0x1860ff8061120f 0xf6a0ffcc710d75) (w 0xa02489c37f0362 0x122c183428183c2 0x209c0cf874710de 0xc1e301869d1b0e)))))))) (q (q (q (q (q (q (q (w 0x245e2f285131431 0x2862497c55309d5 0x19dc36e4a3d8bca 0x134c07a84ea8dbb) (w 0x9ac13482fe9547 0x6b40718b3c84d7 0xdfc34e83a905ca 0x28b467689e29593)) (q (w 0x2d7e0d48dbe96ab 0x134c01b817301fd 0xde23c84e909e2 0x12fa5bdc50b12ad) (w 0x104c00844bf8912 0x143c4aa4b7d9a1a 0x363433d8b409723 0x10062008dce9727))) (q (q (w 0x45a5caca471469 0xebc57c4117960e 0x25725d6c37f15f3 0x18bc7454c718ba6) (w 0x59e1648166991f 0x254a65ec3cb1525 0x13246d64ccb8752 0xd32264c2ed1696)) (q (w 0x28b41918b4b8bd6 0x2d2c35f4d0d92ce 0x1a3a5a5c9670e26 0x2d2c19883351b6a) (w 0x259c38986bf0d9e 0x2472198c5df099e 0xcc4247857f1bca 0x374a198c9670e26)))) (q (q (q (w 0x29744d784e90cbe 0x259c38986fd0d72 0xd0c091858c866b 0x3e44a7842b10a6) (w 0xac46ad8d0d02ea 0x1b3c37b85d30c8e 0x3a6c19a84d30d1a 0x1bf435c8a5d0cbe)) (q (w 0x1c4c247823916f2 0x1564779423992ce 0xac64b3833112ae 0xac44d78ab71695) (w 0x259c38988f70472 0x15d45cc42398bbe 0x8e45c842b18472 0xd0a11cc2b112b2))) (q (q (w 0x16f41008407157e 0x7543cb42b18b7e 0xb2c0d28bb483ab 0xcc42bb88d28663) (w 0x174c62885eb1262 0x17944b1850f12b2 0x8e44b484dd1732 0xd0c005822c866b)) (q (w 0x64c0c880ff1ab6 0x367c1fb84d31e0a 0x1a1c0de8ed5123a 0x156472c85c70af6) (w 0xcd44aa89670e42 0x49c5bd41918b4a 0x10ae5bd89588327 0x37942c08b7d0a05))))) (q (q (q (q (w 0x64c215858d899e 0x259c47b819112b2 0x177c1a6833512aa 0x10ae093858c8323) (w 0x23dc0c8820712ae 0x25541a685e512d2 0x64611c8967066a 0x234c2e98c510661)) (q (w 0x25a42f289630322 0x24520c8c9310472 0x81e35683a90412 0x21f42fd84951e3d) (w 0x20bc30286070cb6 0x254c6088bd71082 0x168c31486ad196e 0xd040c988d28b1b))) (q (q (w 0x388a0c9c39d075e 0x64c69b88810f9a 0x177c4ad858d0402 0x25441658207129e) (w 0x174c4ae893112be 0x32bc4ac823912d2 0x234a0c9c9670322 0xb2c47b842b0ff2)) (q (w 0xea468f458d9262 0x177c4ad858d129e 0x258c628819312ae 0x174c4ac895d1a5a) (w 0x259c4988191195e 0xcd44aa823912d2 0x2c07f41918bd6 0x1eec416892c8327)))) (q (q (q (w 0x39fc748891c8473 0x168219ac56d0ae6 0x14f4385458d8382 0x197e2b9891c8c8f) (w 0x181c60d82691b0d 0x107c6c146878d26 0x23de175820290a7 0x78e0f1859719e9)) (q (w 0x1c04440823910f5 0x6a446642398d62 0xbde17b80d68b2f 0x33c48ac5230d1d) (w 0x297642d8b32925b 0x256255fc51112a9 0xea469c4b338a26 0x2de61f885dc9697))) (q (q (w 0x112e32e844b1089 0x165a5c8c51312c9 0x29142ff4597859e 0x30aa2ffc6291596) (w 0x32de34886a510b6 0x2562686cc171a6d 0x6444b28f650ada 0x330c55f4d238db6)) (q (w 0x1b6c0c889651eca 0x1b6c0c889651666 0x2afe53b8abe9987 0x1c141d788d3024e) (w 0x1a9435d8857148a 0x25947b28cc318b2 0xd4a693c6db0322 0x14c1a08781045e)))))) (q (q (q (q (q (w 0x33dc2de86870402 0x234c0938d2712ba 0xe741d783ad0cee 0x211c38286ff19c2) (w 0x217c4108acb148a 0xc8c35d885910ae 0x31644ad8f6512be 0x6444b286a51986)) (q (w 0x298c3824d278db6 0x349c4a783a90d76 0x25943528cc318b2 0x25ea531c6db0322) (w 0x25542d5893107e2 0x29dc6278af50bae 0x29f408186770d92 0x257c4a8863719c2))) (q (q (w 0x3144317863112b6 0x20844a78f6514c6 0x1aec42b8a4510b2 0x330c62c864d0d4a) (w 0x253e36d819112ca 0x19345318abf18a1 0x1b6c0c889651eca 0xb1c16581e8957f)) (q (w 0xebc3f48e79003e 0x48409488d30166 0x29146708abf024e 0x1aec42c88571042) (w 0x1a945318631129e 0x256c7b2895f12a2 0x6444b28cc318b2 0x133c266494f8db6)))) (q (q (q (w 0x1444289895512b2 0x1b6c0c889651eca 0x253c4b4864d1986 0x253e21d8acc899b) (w 0x25e1fd809708f1 0x298e36d81911721 0x15dc1b3883711a5 0x316430b855d0df6)) (q (w 0x389419a819b1986 0x3d944ac84cd12c6 0xcd636d819112ca 0x197a266c51112c9) (w 0x3d944ac8d23066a 0xcd636d819112ca 0x256419a857512d1 0x1b6c0c889651eca))) (q (q (w 0x107c281433594c6 0xbd4090833e883f 0x2afe1db81fa94c7 0x259a566cd451085) (w 0xf2c5304335866a 0x8c44984c4f8d5a 0x1ab42ef85eb12b6 0x17944b18c710322)) (q (w 0x25925c8cb9112c7 0x367c4b18c519666 0x4c0c94963899e 0x2e4432f89588327) (w 0x2e444ac856d12c6 0x34dc60c88c28cbf 0x258e05480c09187 0x13fa4d1c6911345))))) (q (q (q (q (w 0x29e47b144ff8e2a 0x149c32f8969099e 0x208451988f494f3 0xad615a864891eb) (w 0x18a4324cacd0cb1 0xffc3758a76959b 0x34fc5df8a929723 0x103c3de87ee977f)) (q (w 0x14c23e82cf093e 0x16fc6278d75172e 0x168c35686290796 0xc2a3dec6030d86) (w 0x1abc3d287ef948a 0xcde0738336972f 0xa9e1af827b054d 0x1a7421b867b1d7d))) (q (q (w 0x216451988610e8e 0x306625883e886bf 0x22e2581cb0308f1 0x1a6440e4c4f81c6) (w 0x31c601283f4903b 0x330e2bd85711c55 0x348e08281091d19 0x349e08281090e69)) (q (w 0x34b61d583a10e65 0x1ebe0e0855b0f5d 0x1512697c5eb1295 0x2bc22a2c5490866) (w 0x14444d844d989b2 0x742ed89228a93 0x2046059881095e3 0x2cd200ec01d1245)))) (q (q (q (w 0x14444e844d589aa 0x7dc1c9831e9247 0x34e62b186f8966b 0x2d1649d8b45139d) (w 0x229a0fbc1f70c3d 0x2bf4614461f834a 0x204257ec2ef16d2 0x24ea6a2c0f101ee)) (q (w 0xd0a6afc9390a0e 0x274215ac5c5056a 0x35a64df85c58a0e 0x3d3427485650325) (w 0x10746d34d738d1a 0x1c6c0f9441d844e 0x35e616489129aeb 0x262a099c13307a9))) (q (q (w 0x3c326c6c54b0aae 0x15f46674da58ab2 0x21e13a8086999f 0x171a2d9c7210b65) (w 0x1a6c3314da78e42 0x32623480c88cc7 0x30da234c7150c79 0x1acc791463d8aa2)) (q (w 0xa1638982848e2b 0x184a61bc4a918b9 0x19a436e45f18be2 0x54617281508c27) (w 0x132236ec69d0eed 0x1ab42ff44c98d6e 0x1dde71f8afc8bff 0x3412406c4531019))))))) (q (q (q (q (q (w 0x1a641e34afd8d4e 0x317634e8f40878f 0x39e2261caab0985 0x3ac4b34cc7998e) (w 0x36b61be82c49a0b 0x2762602c2531809 0x26d26dac9d71232 0x373e4e38dcd8a0e)) (q (w 0x3124712cab91949 0x26430d84789c6f 0x391613485ac9c7f 0x39662b083950309) (w 0x2962737c6c31715 0xca252cc69d070a 0x1d4a1aac35706aa 0x24c60c43578752))) (q (q (w 0x30661d482388ea7 0x2d2a738c7231b01 0x39e60d683a90ed6 0x36fa6fec0f31bf9) (w 0x12f46aa41b18362 0x36fe25a8e2e9aab 0x15842d0856d186d 0xfdc7174c378382)) (q (w 0x14344e489b71c1e 0x39fe28689c90ada 0x3a36283856d1391 0x112a6dfc4a91b7d) (w 0x2bd43f882c7093e 0x18c465f87950eb6 0x338462387050d92 0x2d42ca89f5132a)))) (q (q (q (w 0x27fc47183af13f2 0x3af44f38c171a7a 0x1c844fd86951a7a 0x15cc2bb8e2f089e) (w 0x15d47468dbf0b42 0x27240e08561167e 0x15cc73f40b58a0e 0x2d461b872113f6)) (q (w 0x27ec39087ae8897 0x26dc22589c90a1a 0x3646fd40b5816a 0x238c42e83670352) (w 0x15c429086f713fe 0x1e3471786d10ade 0x257405a889b0ac2 0x14344fd87211242))) (q (q (w 0x16744e48507136e 0x14344fd87210396 0x112e4e48507136e 0x17ac43c88911281) (w 0x1b044f389ff1802 0x5d448d85b31502 0x238c490895d01b2 0x1c8422585a1037a)) (q (w 0x26dc28689fb0ac2 0x369a225c9c90a0e 0x26dc4fd844b0bca 0x112e4e485070a1a) (w 0x15cc71781cb1ef5 0x15b42b08e0f153e 0x25720e5c44b0e42 0xd240f9894103c2))))) (q (q (q (q (w 0x29f433889770b5a 0x1f1452288210e06 0xb3c34f8e110f86 0x185c30e89f913ce) (w 0x14861d786010e42 0x27fa2cec5731c5d 0x15d407588e31dba 0x15842d0819b037a)) (q (w 0x1a8c1b3844b0e42 0x72c4db839512ba 0x305c256859c982f 0x238a60bc44b0ada) (w 0x16743f581bd0a42 0x1bec54086c113fe 0x72c4db8c171236 0x15843908caf0ada))) (q (q (w 0x72e22580b51136 0x27e47078bdb0b2d 0x1bec55787490c3a 0x112c05a889b0ac2) (w 0x311a290c1cb13f6 0x6a41d788f11572 0x15dc471852106ce 0x226c36086cf13fe)) (q (w 0x72c4fd844b016a 0xd9c0d48bb28b2f 0x238c4ff8d3d0a42 0x2d444d85770aea) (w 0x27ec75b8c590896 0x16742cb8ad70396 0x25720d4c44b0ada 0x1a5434b89b71c2a)))) (q (w 0x14860e589fb0896 0x112c2bb87e911c5 0x27fc29081cb13f6 0x1c8c4fc82cf0e2e) (w 0x2d605a889b0352 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,6247244631740855176926266120110086),(3,1491011),(4,1769950938648330244),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,1966243),(16,49183586034495471994059271813457944594),(21,886396201694690895436865437737),(23,7674638256168252850309),(27,584374197322028131192854184097),(29,1026920227353051177),(30,118211795525765),(36,10847144912193109417993),(40,13208400238163494363143),(48,139649050722388),(67,1207024624592855044),(75,8707854109071897763973),(77,1144034165945630846),(80,47522050948155554692703369871835144196),(81,14020088513050473963580),(83,9335133490566223274141),(88,72845418376549429549342860),(89,80273342496881),(90,1139537164662710374),(99,1139537711398051893),(100,4686036006804967055413),(101,126033542186047456325828627),(109,1823994134915096582),(116,1824004582758588422),(118,11363649242107862032389),(128,175929444237329),(135,1787965339640979460),(138,62642445476905408454064726708182335517),(139,14130777965446639697951),(140,2292174746032384111996975356108806),(143,963857187447693335),(151,117659959279767),(152,1121500773102297223),(153,1441185969645740053),(154,846777897163571333),(168,886454532439467932373360123908),(169,572010483016966175),(175,76169300279688057769386131),(177,995397782834733202),(179,4686035992507154948113),(180,86441627476100410050322454),(188,66800826099900788803485832),(190,8301958157414907936913),(193,626466576951970530033482834068),(197,1616862093402579047),(200,136901278269492),(201,98966516703367),(202,557121078272726585324201902213),(207,3481957),(216,1441185968370720785),(220,1441205211099373585),(226,13208364209366676987945),(227,7181353014),(228,138554573168781),(230,130868175544350745624223752),(231,13134969048988199067689),(232,572025877991653407),(234,487303957775049238012145820516508590522412),(235,69827377963039),(241,35062833720461608985370629),(244,262460819671553603842240454660),(245,10773348923201055662084),(246,10773348927599370608644),(249,140754199961781),(251,8449626711987857039533),(253,69827377963070),(254,1026915284316102788),(255,36574359997387875794845704),(257,2150098843603716459575852614696964),(259,572019281995685929),(264,10846928735012546469894),(265,262474118076930293647676858374),(266,77380587588826833874542796),(273,8523220018653901873302),(276,1441220606745362485),(277,1035927981531660455),(278,1035923583082487942),(280,38388006990269789034553385),(284,38387896273771049448300582),(289,9408969982265559056532),(290,1441256888145936416),(292,311994441502579288907440308268),(295,122113314269304002955354144),(296,1806001728584532012),(298,136353669906519),(299,157233854013454),(300,1333121018059104264),(301,14093884498194371321935),(302,9445872508950931792053),(303,1032478867289171909012273487901),(304,122115601665569142939795500),(305,38388006967746290587762729),(306,102266259734690),(309,1387137825576951828),(311,6247705149970195509013553187291140),(313,38388007003783337568247911),(315,130870204740245898366582796),(316,1026918033095172228),(320,31133566403653505653219348),(322,77078356174431381488050338),(325,131957302001805),(327,1747442840008957956),(328,1657386790648406055),(329,13209264929289064030255),(330,136354877857879),(331,108210667303197872906166304),(334,11437512780695877312527),(336,3136225748696426758176),(337,128452426897000134244352014),(339,105016045478050),(340,594274089346039146732810502280),(341,2535581006945598197911547837489184),(344,7261635009754919340922008752676962),(345,2150190453584585897409895756611588),(346,42207857216472565425201906767791177878),(347,1950150451093905444),(350,4685968424769251704849),(354,175925887344657),(363,6383334645262242160775),(365,1139511872942481555),(367,9335047913926496157736),(368,3763487110841554223108),(376,77075699505508196780597405),(379,7748474768760792842387),(383,1387141674136010772),(387,309519165776233357734404456468),(388,3137905),(389,1720444885033468014),(391,1333127614860410916),(392,120960574595205),(402,1396149973036613654),(406,2810177),(407,108505778278837738218504214),(408,572019282465333279),(410,12080611380),(411,1769950940997263366),(426,11437512783995016241174),(427,38387564200851425303273494),(428,1148557009912176828),(430,13577366650333441073200),(431,13909408043656387338281),(433,14020097521897922011165),(434,41543060570417834259477853543242899606),(441,113945612394206486153519136),(451,14020088508101261893661),(452,307041168527758110209454997532),(453,851279847053607069),(454,1139514621721690274),(455,1139514621251829917),(460,37783285573811974187515926),(461,8855419053362740609158),(472,38387674912839417496821815),(473,1720444884563222559),(476,311992928758686608703401328670),(479,2576128490155799620174094440783916),(483,126035128835757662777286697),(485,13245334270803194994789),(491,1080987620258488526),(494,9408961005855583207584),(496,262474421489161483201370275844),(497,1603336997177827369),(498,633901773121827541579848073396),(499,887298196832829572),(500,7674566198024459092103),(501,950348591616016516),(502,792359307813599686294067552288),(506,1459212463857246212),(512,1031448024021835924),(513,1031444175731146949),(514,1026937276964839556),(519,1468220762757849094),(520,1657386792527724585),(526,9408879933364500881543),(527,1040449725516660871),(528,126458200121478),(533,9335020892327188381855),(539,14020088513050675388461),(540,15053020595190753755202),(542,923326993851793540),(544,1032478869355459468289835941907),(545,932334193106534532),(547,15975560476251551883314),(548,986377388634980484),(550,119860593524899),(561,1396185707164639263),(562,626464157218677831915835392145),(564,77078356138425126470738101),(567,9445872508401176191124),(568,1387155418501308469),(569,1445724207111176252),(570,314474553264290115619352199216),(571,544968543952085012),(576,1589840491611349014),(577,1657386792527716423),(581,14020088508101865996339),(583,1153061709319626942),(592,116560447152182),(597,51181281901434470820412052617719840809),(599,132505782591621),(605,37783101291044111051563044),(607,1080987069898653840),(609,1032472521240347729596321701894),(612,36876517584271886373928979),(613,1333122117302255623),(614,136351522136116),(618,1139534965237276850),(620,1017935026518900883),(621,981902380739747989),(623,307042076661112988414421516332),(634,38387564200851427450871861),(635,1715933584461996064),(638,1126024166086426775),(639,1148557009375371469),(644,1441214007326769193),(654,4685981958111477760031),(655,117111143178387),(658,102265185853586),(673,227057674412070),(674,12839492374438441811996),(675,2515281262251981731506388558430236),(676,117661972242518),(710,9445746396615687774353),(711,139653010866334),(712,37783101313557161385992224),(713,14021128846212858519629),(722,15436906723),(724,940898810617582739228304310309),(728,13134644792563807584292),(729,9335174023513430991036),(730,8276094662233603991440655548694560),(737,1603420021110743107),(738,136353804124245),(739,9445872508401511735444),(740,117112081784853),(742,206716307161189),(744,93696437024583479422476329),(746,544968543952085025),(750,279808000370424893023302664236),(759,1720444884563640379),(760,37480722248663321169739820),(762,479136350120297424656449204589598236573728),(764,1720444885033427047),(765,1819524075560099884),(766,1153060608667254845),(767,15237582624166085443646),(773,1031448024021442708),(776,13429788193594314162220),(777,13134644798061365723197),(778,9335137994716412084412),(783,86871887847452),(785,1080994217999302828),(786,1135039063399170237),(795,227057674412054),(796,13503584177088541343790),(797,127005673586740),(798,1153060608197484757),(801,1040455772629491847),(803,4612194984564613259293),(804,287236245327382478658267021360),(805,1144045712428351662),(807,238048294338592),(811,38387859407277009989263389),(815,968391029953650740),(816,208915598762037),(817,1711436585126027349),(821,169330361147421),(825,210015244410942),(832,756690505009790997),(833,945862058632498914051664822334),(835,911231467998003576728762228781),(837,15385147566807594008612),(870,1126026365982359730),(875,4612235521360111583261),(876,1144052860663316666),(878,15385147558008749203492),(884,1711436585126035516),(885,7932987261437885997188),(886,1396180759362289695),(887,6247616059698610531864942471454761),(898,210015244632126),(899,572017629976723488),(900,287236245327382478658266857508),(901,4612194984565083021341),(906,13208377720165559361615),(916,1445725307562541118),(919,19948751844240868136501252),(920,1396185707164516383),(921,1751958533056086060),(922,1787965337157812228),(923,37783396506511531286192157),(924,1823994134176776196),(925,3318039),(926,1842008532686258180),(927,959366236768223379),(928,126035128903311657187844116),(929,4612235513113841639501),(930,3514653),(931,3547445),(932,1153060606586691772),(933,855784546662424726),(934,3252489),(936,3318029),(937,7563885733583007129735),(938,3481873),(939,3547409),(940,1769972931565568044),(941,262470492037476332793191841836),(944,3449113),(945,1265537886321950728),(946,3514649),(947,3547417),(949,210560637960224),(950,3318043),(951,3416349),(952,1139528917520195732),(953,3547421),(954,3383583),(955,828762948898046100),(956,3514655),(957,3547423),(959,1031445275242373253),(960,262460819745340580137078677510),(962,3252519),(965,3449129),(966,1153045214430617760),(967,139102516387987),(968,3547433),(969,14352044320389790793794),(970,14499618272979467206722),(971,1783483730447679532),(972,12876304794493026664514),(973,1819512527466643500),(974,1842030525603495980),(975,14942340130748496445506),(976,126035018231867610875183154),(979,72845455256526777146785932),(980,3023157),(983,1153045213960446097),(984,1400645875143065608),(986,118211795656837),(989,3547447),(990,314474553079777633937845305420),(991,16644735073),(998,3547457),(999,3219805),(1001,3252549),(1002,3318085),(1003,1837514832556367876),(1004,287234733911821991750637264932),(1006,3318087),(1007,3318097),(1008,209461126332464),(1009,3318105),(1010,3318109),(1011,14610298737421724516418),(1012,572023680914554911),(1014,9445818456958840709280),(1015,1860056473481953390),(1017,756685010740740136),(1018,995412629462950021),(1019,3416405),(1020,572017632325533727),(1022,113812742635656),(1023,1657386792661942313),(1024,3514711),(1025,1711436585126035509),(1027,954843394345042004),(1028,1134987379439861884),(1029,4464643519734020833309),(1030,2515281262251981731508037960089628),(1031,1143994578694602878),(1032,131951194325124),(1033,126458065109089),(1035,34156139337732942207516704),(1036,3514721),(1037,963850593599782998),(1038,14020088505353087230043),(1040,3416421),(1041,3449189),(1042,57732997103667068974366868),(1044,292187098531873319065309487142),(1046,3449191),(1047,3481959),(1050,30528992813381748808515604),(1051,4686017994052839145503),(1054,1013427027972497541),(1055,92368641335345),(1059,3481969),(1060,1387177408263913501),(1063,589389831148963305959171850832155127349270),(1064,1008886589873487968),(1065,1040449725718257799),(1066,657604719426961424),(1069,209465086230644),(1070,1139534415078768788),(1073,38388006967746293204910118),(1074,38388006967746293205008422),(1076,13208422764408774385702),(1077,34155880916661281571020838),(1082,3137893),(1083,4422080338314117699579800034803847),(1089,85771570913308),(1091,1441185969176043549),(1092,945882303675257345175426809886),(1096,1032519373351505834276999733268),(1102,391846156621488159),(1108,1139534415213011092),(1113,62870046294216368882516103),(1114,4464634516383526543389),(1120,120960709206221),(1121,945894395664112099662886740071),(1126,4686017994052033839135),(1132,711649014467035166),(1138,16710983782),(1139,3456759802610970293228846919682433648594952196),(1146,15385147566807593812028),(1147,2150098842696874520912291057254404),(1148,5152348602384162128301071193669767),(1149,3800277003554703802399),(1150,4612208498112744235040),(1151,4464643554369442545696),(1152,628948804001783746175322800278),(1153,15385039458423552778281),(1154,68009936441009797304918164),(1155,139652339056761),(1156,1116968032187777040),(1158,9150242661430939549736),(1160,118210788761747),(1161,1441220603456757777),(1162,124259512500402),(1163,139654150996065),(1164,13134545706772720951337),(1165,9335178538108174434461),(1166,981897982156111924),(1167,9335065928322052685958),(1168,1153060607123431581),(1169,136353803845717),(1170,1040432129908023431),(1172,11437512783995016241190),(1174,1017933926403055763),(1175,986405430476644500),(1179,138548934582325),(1186,6491138631658490816576476275875877),(1191,139653010792606),(1193,4685981958111746310182),(1200,114852565098911131708858428),(1201,62870636594538024132509831),(1205,62871706577752443885592712),(1206,419247152002633912475140212972383449022470),(1213,17614319690372888063741565640026431525),(1219,68915560935102388437680265),(1221,1117012568181407864),(1223,120960573808661),(1225,38388006967745190941876272),(1227,4612068853535994019869),(1228,1139527817807560861),(1229,1062975421309026341),(1230,4612194980714175078429),(1231,1026940575633997924),(1233,14020097521899533074492),(1235,1116972980930379896),(1237,140202833707143),(1239,1153061709319733421),(1245,4464643554372999430161),(1254,9335178533710127866013),(1262,60819442221795472521890746632105213990),(1269,1153045214430224529),(1275,14020088513050675290157),(1281,1333091880732491793),(1283,945862663279975253389777748078),(1285,14020088509751603200059),(1287,11363649242107258052628),(1294,1441184869798633501),(1295,626473226892776360600414953525),(1296,828761848849604741),(1297,855785096552554646),(1298,6936804533563372576901),(1299,1720444885033467966),(1300,824256599484973119),(1301,287236245253572983264370827300),(1302,140204713124024),(1303,3383639),(1304,3383607),(1305,3416445),(1306,14093884498193834369086),(1307,77380587633869427754893516),(1308,115463853326544814129733654),(1309,138003474981012),(1310,139654150996088),(1311,11437512784544503603222),(1312,1139534415078768836),(1313,1153061709319864540),(1314,3383679),(1315,3137917),(1316,38388006981251043833643039),(1317,56826191963905616159858828),(1318,1261054626854256648),(1319,117112082432133),(1320,117112082702469),(1321,138003004956805),(1322,38388006967746293205008432),(1323,309521886338996907253506474064),(1324,1387177408264028189),(1325,1148557009912430812),(1326,38388007003783337568206940),(1327,8744711522236567945300),(1328,13208400242012121243718),(1329,968375087236694163),(1330,3121473),(1331,1148557009912299708),(1332,9408979012007419617453),(1333,123314603042287727034376258),(1334,2548021),(1335,9408668240540568117398),(1336,2629941),(1337,18740564052032768300023828),(1338,1008926177124515936),(1339,127008023158934),(1340,968391029953372212),(1341,1153061709319864508),(1342,210015244730423),(1343,1711436586065690677),(1344,1148557008301686972),(1345,828762940978290711),(1346,2629943),(1347,64079746868077093224218708),(1348,120960574922900),(1349,1387164214124453908),(1350,1153054010859290784),(1351,11363739315200122454036),(1352,77380587588826834210037908),(1353,13208440776058035019846),(1354,846777897163399315),(1355,959370087072440467),(1356,968383332164452484),(1357,631407152995754114171500994708),(1358,1148557008368713906),(1359,120960709206164),(1360,1148557009039925468),(1361,120960574726291),(1362,139654620700759),(1363,1139527817807241364),(1364,105015844151461),(1365,3416373),(1366,9445872508950931939516),(1367,9445872508949925167261),(1368,118211594150023),(1369,117111746961555),(1370,2941237),(1371,1148522920622260386),(1372,3137857),(1373,210560637861920),(1374,1139540462862303411),(1375,572025880273412127),(1376,9445872508950931742893),(1377,3449209),(1378,4464643554369576861728),(1379,176479737397364),(1380,572025875844210717),(1381,3383655),(1382,314471832996706020120186093616),(1383,1720444884563484734),(1384,950360688727212182),(1385,1148557008301629628),(1386,9335178533710866424028),(1387,9445872513899069612189),(1388,886463599936557923091402637390),(1389,38388006967746290587664416),(1390,703187724824897537175839735820),(1391,136903425654881),(1392,1711436585663037499),(1393,3121461),(1394,4612235510911798231069),(1395,13134969053386245947428),(1396,11400650854583918886972),(1397,309521886338902304169849552916),(1398,34155880916661280966967316),(1399,10846928735012546469897),(1400,1876131),(1401,117111746961556),(1402,279807395833728110513388732462),(1403,571990141716185120),(1404,38388006981251042021474335),(1405,2531625),(1406,4464634543874539012166),(1407,2629929),(1408,93091567993669817861308421),(1409,4787215711312213236697871265726632),(1410,1896106156053831718),(1411,3137847),(1412,38387859416311699048161321),(1413,9408663734191356371094),(1414,8449437548707872874653),(1415,62870636653085369849487502),(1416,13577312605488041173069),(1417,15385147574505182036028),(1418,10367601624420723245078),(1419,11363716799950899028004),(1420,15385147574505182167100),(1421,11990861078954968186946),(1422,13134635787014290317348),(1423,1121496924677243028),(1424,1441221703438303264),(1425,7859209291242790887558),(1426,11437512784544503603238),(1427,1396185707164639270),(1428,93393320049403090404974596),(1429,6789226077373397647508),(1430,1720513054888607806),(1431,10920927384338698674214),(1432,9334881264245931221125),(1433,123157382897716),(1434,9335083925129450070164),(1435,8855464076159572877366),(1436,66498779337645340180627590),(1437,35061136435334504106983456),(1438,35061136435334504106950676),(1439,9335137992517052792977),(1440,37783433390988081404280864),(1441,4612235516959112167456),(1442,89469366052500624518725640),(1443,262474118076966323544475885574),(1444,959381083127947397),(1445,1720444884832075831),(1446,98966516178965),(1447,136353804632183),(1448,175933739221024),(1449,846777897297813668),(1450,1148554806526181472),(1451,138003139313814),(1452,7708197100478817968404084290191428),(1453,1261090910939283464),(1454,72845455265533977341075596),(1455,1441185968370737169),(1456,136901278171188),(1457,10920981453922841731110),(1458,11474446838078146199614),(1459,1121499673590669445),(1460,828761849185280148),(1461,1387155418031472676),(1462,1121499673590669476),(1463,1121500773102297238),(1464,30527885972708529082277920),(1465,210015244238899),(1466,3481897),(1467,7708197100478817968404084289929252),(1468,18777597042974118830713716060860137516),(1469,117659824562228),(1470,981902929958592674),(1471,1126024165952250003),(1472,959367336615452819),(1473,15790975927630359339028),(1474,136903425654868),(1475,66499000599473590939918484),(1476,1720444884832141343),(1477,14020088513050473963612),(1478,10604380193),(1479,1720444885033467935),(1480,8523364153084907806882),(1481,170160791926433987053456107218453726994454),(1482,14056991010046415265854),(1483,1391682112235356247),(1484,117661972725812),(1485,35062058772539289297477652),(1486,2287643989510319243286),(1487,138552693194839),(1488,123159665344608),(1489,139652339056725),(1490,120960574455877),(1491,287234733838021500808156463140),(1492,118211795779732),(1493,175930249445405),(1494,38388006981251040142417949),(1495,4685981961958627721264),(1496,309520072655074539185241554980),(1498,572017629037068319),(1499,1396172513025081391),(1500,1720444884832100455),(1501,1013418780964036744),(1502,2150128559605231334346751075393563),(1503,4685981958111746375711),(1504,14094708658025489948703),(1505,139650795937950),(1506,117658348609669),(1507,3121509),(1508,13171538285660035973180),(1509,77380587498728999716487330),(1510,118210789040275),(1511,9150553435095270719608),(1512,896317493198864519),(1513,1441214007192395808),(1514,314470321470415540720478142508),(1515,292188005484523999757662027814),(1516,15385071001762416369684),(1517,125358553636981),(1518,108203546882511666299068486),(1519,1153045213960839328),(1520,1153060607928934560),(1521,314470019238996658162883674134),(1522,626473526762809314453939830934),(1523,101167352012950),(1524,626468994951359375908892221589),(1525,9445746390018416705693),(1526,64382089111547529435299997),(1527,846777897163235461),(1528,5131994375935777747448446611333268),(1529,13134536697925339521029),(1530,8855473099851636269140),(1531,67792919964743010755796724112857366560),(1532,633901773896658352168423358624),(1533,9150670494044522881063),(1534,8301827554674377605256),(1535,8458527442285725207711897794977828),(1536,1720444884831887391),(1537,18135842865286575351300104),(1538,138551150108828),(1539,8449437547608159715461),(1540,633902378470018916152197423266),(1541,828762948898250902),(1542,38387564200829985162002449),(1543,628943061603883831368224251945),(1544,13208400242012121243686),(1545,981901280825409620),(1546,950360688592978068),(1548,4686022494356817502246),(1549,13577375657532561612848),(1550,131951059410985),(1551,77075810226509984157679766),(1552,66497856797758229383905413),(1553,1387137825308483604),(1554,886440029462144621684601004133),(1555,1080961229026295973),(1556,9371774752393350267028),(1557,14020097521899197399100),(1558,112713230590085),(1559,6494006103054195196039),(1560,7342659925882862485639),(1561,1013417678029783111),(1562,7674638256169058181253),(1563,77380587521265688409940052),(1564,14093884498194169970750),(1565,1135007172124975158),(1566,1135033560404377661),(1567,1860056472676524094),(1568,4686035992507624718367),(1569,125355601207437),(1570,14093884496544566927422),(1572,1720444885033213983),(1573,1720444885033214014),(1574,14093884496544365600855),(1575,963856087936049173),(1576,136354475704372),(1577,421967749342159459622661963987299036446724),(1578,1720444884026613847),(1579,138553766912117),(1581,8194856082979735404881305390972934),(1582,4686036011753104908319),(1583,10920963408737201324040),(1584,210015244214327),(1585,136353669718100),(1586,202317723689008),(1587,13208400238163494838351),(1588,122106193763037304974647328),(1589,1819512527466668073),(1590,968373436358566035),(1591,170427993604127),(1592,1459212463857246217),(1593,1396163717401862163),(1594,7261830582517509964676751480389638),(1595,9408956488510785290360),(1596,37783101282035264676986933),(1597,65894058146376852752597022),(1598,108203214751036998244818985),(1599,31132127499066211769253919),(1600,9187437916045448609949),(1601,936862535100989575),(1602,120960977641668),(1603,131955623329889),(1604,307042075775538654741461844009),(1605,990909030104211613),(1606,1139527817807437981),(1607,172884213875458018691234231915361341915180),(1608,139102516822221),(1609,9408979024651468054648),(1610,990909030104211589),(1611,1117010918779379832),(1612,9335169512216416477304),(1613,7637744768020833730696),(1614,13208377720165357772847),(1615,136351858475049),(1616,11437512784544503578655),(1617,14130485201232680140822),(1618,175930383761439),(1619,945824577910272768729101647916),(1620,13134644792563942072388),(1621,1396180210076278806),(1622,14020097521898996146236),(1623,139104932864184),(1624,14020088509750529450013),(1625,14093884496544902029359),(1626,990910129817165981),(1627,572025880273715260),(1628,9150553421901131186296),(1629,9150431836806961201300),(1630,4686036006804967432262),(1632,8412679160296561352741),(1633,1135030814847000700),(1634,117659019255848),(1635,520010609877164609504432301040856243404831),(1636,9298127387684947132540),(1637,4685981958111746252838),(1638,64381498707634834069553192),(1639,140201424052320),(1640,36574359997420865170718788),(1641,1135025312054083614),(1642,1459212464192790532),(1643,1144037465487163550),(1644,13134604257418516668484),(1645,209460992016416),(1646,116559507628072),(1647,14362632313),(1649,47525620711666919788909576546628583442),(1650,1441221708136013856),(1651,76775054682287703715987606),(1652,108312969494662),(1653,15385147574504980783164),(1654,140204444491960),(1655,1441220604194979871),(1656,1720444884227702831),(1657,13208400242012120834086),(1658,1333121018260430853),(1659,13208413752811003355174),(1660,31132127499066211769253910),(1661,1400645875143065617),(1662,7932955736241568268447),(1663,14093884494345342009395),(1664,11437512780695877238815),(1665,76170591758968490734878868),(1666,1135006070466060309),(1667,124809201172684),(1668,13208332681418425950249),(1669,9150553435095270621214),(1670,38387859416318849296687166),(1671,12064648055249806393410),(1672,11363649242107862130708),(1673,995408230879887496),(1674,981902380337037398),(1675,2287612460464636952584),(1676,1139534415078654100),(1677,118211594346631),(1678,77078171670978891816689784),(1679,38387453520386983515840553),(1680,13208332683068297371689),(1681,32038969473756370651242500),(1682,4686036001304187576351),(1683,1787965338030366724),(1684,38388006981251042021662752),(1685,13135149197371340767300),(1686,1751958533391613983),(1687,138555176222760),(1688,959382183109771397),(1689,1153060608667254963),(1690,118211594076297),(1691,1720444884228038718),(1692,9335178530960543686844),(1693,968390476573605918),(1695,1720444884228038687),(1696,1860056473481953342),(1697,1400637077774827528),(1698,1080963426908545158),(1699,116558701961237),(1700,2150190453584401461496005454520357),(1701,31131869213120133549252630),(1702,226503556464672),(1703,571987392467304470),(1704,13909417055807807037519),(1705,68915560935102388437680260),(1706,72846082454832482526281868),(1707,139652204839009),(1708,125358553464929),(1709,103915929854108),(1710,52896666541324006669254792),(1711,117661972627496),(1712,118211795796118),(1713,959366236432547868),(1714,4685981958111746252841),(1715,6678478045741919027240),(1716,136353804877944),(1717,7859128219301800099880),(1718,69520245219352135872135336),(1719,1148536113754079262),(1720,1724940787072729168),(1721,7859236321088100524167),(1722,1148554809278128309),(1723,120960709206212),(1724,1441220602986995729),(1725,125908847075538),(1726,945894393560890519292375187494),(1727,1035925232349929606),(1728,9445872506202488479932),(1729,968391031162069127),(1730,1400652473152299037),(1731,13134604257418516668452),(1732,123709689569415),(1733,14093884496544902553647),(1734,9150598491986426708088),(1735,77380661434355418943291554),(1736,120960574963845),(1737,563012082606710825),(1738,1441182120549810207),(1739,120960574529669),(1740,15385107008019447037972),(1741,633902378470293655521213210786),(1742,8855432568010047725680),(1743,123709354033357),(1744,125908377288852),(1745,1387155418031472669),(1746,1139532216055480416),(1747,9335174029560744943764),(1748,981897982155554918),(1749,9335178530960543547549),(1750,175930249420817),(1751,990909029970133125),(1752,2924853),(1753,118211594543254),(1754,881482829618542753614930550825),(1755,9335079443514820132892),(1756,1873523836016951304),(1757,117112082899092),(1758,35665599345142918205931542),(1760,210015244754999),(1761,981902380739707084),(1762,11437445230550093045801),(1763,11437445230550092947487),(1764,2924865),(1765,38388006967746293205024816),(1766,125358553464919),(1767,125358688600164),(1768,106389641581193717604556832),(1769,1080994217999245484),(1770,292172589650920817312087097366),(1771,287236245327382477558554165316),(1772,1396185707164639254),(1773,1143976435209003075),(1774,1616862088905768998),(1775,11363757332347545362452),(1776,11363716796102272589844),(1777,125908511531156),(1778,139102651064525),(1779,1153060607593439420),(1780,1783483730783207455),(1781,115466288296764196480933943),(1782,175926021685277),(1783,175930249560093),(1784,11363739317949035880468),(1785,8302030215556687446044),(1786,175925887426591),(1787,125908847075476),(1788,125908847091925),(1790,120960574529683),(1791,309519165997544756919495245870),(1792,125908376780947),(1793,8117288054694580748349),(1794,1711436585126035507),(1795,3800308532600855928854),(1796,3099395315891592929286),(1797,38387195256937462955900969),(1798,3991994022093203357795497823711395735712972804),(1799,1139534415213011140),(1800,175930383663135),(1801,7933059327829292105877),(1802,1013428127954018461),(1803,487303957775049238010965080262159129452548),(1804,104465954168995),(1805,1842030525804879918),(1806,30527664611779644701933609),(1807,2150190453584401461496005454520324),(1808,11363433064927097757716),(1809,175928370511920),(1810,210565000036383),(1811,7010591510957521100935),(1812,1819512527802261548),(1813,1135026966690889852),(1814,1135030815786934396),(1816,1914091971422289968),(1817,981897982156013608),(1818,59243416400319521383055493),(1819,572025877991751711),(1820,1819512527668027438),(1821,756690507694317608),(1822,1008905279020638229),(1823,72845898136035275568423069),(1824,13134604254669603110948),(1825,1080962874132307989),(1826,107598678076771388835110957),(1827,1022569606016082725675769102377),(1828,860288145685758111),(1829,7261830582517509978187550362501126),(1830,981897982155915292),(1831,77380587633858429484122274),(1832,1441214007326769199),(1833,9371648620262064889941),(1834,8264965591174996852832),(1835,115457101795695841719599151),(1836,76472859940697968619978892),(1837,13577375657532561162287),(1838,9150409306713055330424),(1839,1116978477548609557),(1840,55314223014629288371585052),(1841,1008892084881104917),(1842,1013422629388877957),(1843,9150598491985956544632),(1844,9150598490336890331256),(1845,1117016416337518712),(1846,3023169),(1847,14020097521898996146268),(1848,9335137998564702724284),(1849,13577312605488510509093),(1850,945879886451055143739527192598),(1851,1013431426018943123),(1852,4686022494353931821085),(1853,1657386792527716400),(1854,1148554259522486392),(1856,1657394489444892719),(1857,9150598490336890830968),(1858,2576128481994812368921111155761158),(1859,60150848751903525773131908),(1860,9297983259302731743356),(1861,2535563671855448907461402672087084),(1863,66498779238544706290983045),(1865,126456051982423),(1866,13577312605487772336145),(1867,9335169517714511872120),(1868,2576145826151499392545709246177286),(1870,136901412290614),(1871,1139527816062607517),(1872,38387674696645742715731988),(1873,139654687866980),(1874,57728421734604559184298004),(1875,8194407951708013086677504041943060),(1876,9335178538108174180413),(1877,314471832627739589806016340009),(1879,279807698323486957053413761044),(1880,77380661434356521609183406),(1881,262463237855265752722788368388),(1882,139102919499972),(1883,9445872513899338244253),(1884,1400689310684733502),(1885,860291444757594268),(1886,1139536613564719249),(1888,34155880916661280966942740),(1890,38387674696645742715863060),(1892,206716575621238),(1893,1013427027301343380),(1894,1400723392122191904),(1895,125732085710601214736392230),(1896,1130507972356915350),(1897,314471832996706020120185929764),(1899,9335169515514951745656),(1900,9335183041157240832120),(1901,950363987329343654),(1902,38387674687634693760999444),(1903,1139534415614607388),(1904,51177853966212741009640274432440303622),(1905,32038969464750270773895174),(1906,1139543211977121997),(1907,11363716799951167463444),(1908,74961259836229473207877752),(1909,68010121088617062100770900),(1910,1117016411102707742),(1911,11807303344999421444116),(1912,1400689311288836158),(1914,136354475212887),(1917,136349911539740),(1918,136353669636180),(1919,77380587593335930254500013),(1920,15200572009439448866836),(1921,65894242622850078675615876),(1922,9445872497405590012092),(1923,1607818055877165076),(1924,62870636662084321626095751),(1925,8892267488467496304775),(1927,810733704968315012),(1928,1139548709535260868),(1929,5192923322689795528807560427765777),(1930,77380587593326032837787810),(1931,1459226208289464324),(1932,1441221702901375008),(1933,8892168410377017901201),(1934,554650940923858391541696167999),(1936,123155772080161),(1938,981899629007347752),(1939,1062975420302393508),(1940,14093884491596093415511),(1941,1396185709312139317),(1942,5192923322690090753300322530435092),(1943,8855450585157201690654),(1944,8523251546600273862791),(1945,1153061709319864381),(1946,1657386792662171693),(1947,1333127614860394513),(1948,932353987671367816),(1949,277330607474187983474303238160),(1950,1144014372185038888),(1953,77380587570808036982833302),(1954,202326246514736),(1955,115459204999266212640710766),(1956,76473708756679523212951740),(1957,1720513054888632382),(1959,108203214751035346829516807),(1960,117661972742198),(1961,1121528813467394229),(1962,4686004483803847295008),(1963,572010482547023901),(1964,76170148564171179724021801),(1965,572025878662783007),(1966,37783470270965980770877486),(1967,963857191810539654),(1968,175925887311889),(1970,117659824758836),(1972,77078356174462170967818414),(1974,38387896323318895310913598),(1977,11400659863431165681693),(1979,959367887847710748)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752789 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x284a0d4c38f1b55 0x141c4e941cb8bca 0x112e2bb88ec871f 0x20bc3dd887d1ce9) (w 0x2202290c3a91066 0x13045a58503088e 0x111e1d4867f0cf2 0x2c822cbc2e51679)) (q (w 0x80a2cec1b5059e 0x80e1658cf504b2 0xd5c34ac5df13e1 0x34bc08985d313fa) (w 0x18dc085844a86af 0x23240d683d90f86 0xb2c1ab89d31c2a 0x34bc1178323069a))) (q (q (w 0x347c34a43578752 0x284c4fe87eb8c52 0xea469785e50ba6 0x23b2478cced1436) (w 0x38aa5d9c3a70afa 0x10c42bc856f07ee 0x1cc20388a30972 0x20bc11f85c100d2)) (q (w 0x2ecc19287b716ea 0x27c44fe85a30412 0xd5c50d85df0ba6 0x1adc4788d2f0596) (w 0x284a5d9c1cb0226 0x15d42f28a1b06ae 0xd5e4788bb313a6 0x27f23f5c3a90fd5)))) (q (q (q (w 0x1fae69787eb0ba6 0x1fac50d8575071d 0xd5e0e583571382 0x2aac68880e702a1) (w 0x1edc4178b750f66 0x17c23f5c32b02a3 0xd1c3bb48f188b6 0x305e06c8d051767)) (q (w 0x3a3c66187531011 0x23241b3855b1702 0x34bc0f08a0f05fe 0x311e0df83571302) (w 0x156c1a18d971d11 0x2f4c1ec8937073a 0x72c1ab89810596 0x34b41474c599a5e))) (q (q (w 0x24646c386070c0a 0x283a65fc6a103c2 0x24dc5398cbf1b62 0x174c3d789fd1192) (w 0x23b47088a1b0e36 0x804451814518b2 0x2d8c79b8cf50482 0x78450487c50f12)) (q (w 0x34bc0e589c10596 0xf7401b89aa98b3 0x19341d78a1b006f 0x33866428e2d0396) (w 0x33847088ab9198d 0x34bc16589a911da 0x321471680371436 0x27f2663c1cb0c9a))))) (q (q (q (q (w 0x1e1c1b28a451772 0x228c23c8f370132 0x331c6238cc31d12 0x38b434280371436) (w 0x37f464284e91012 0x16bc2ad83ef1b2e 0x19ec33e88c906ce 0x283c17f86010cea)) (q (w 0x2aac4108bd91a22 0xbe4326892b18b2 0x1a8469781e10396 0xd5c4c0838f1382) (w 0x384466188ec806f 0x26669781cb0596 0x24dc0d28cbf14e5 0x174c3d788ed13fa))) (q (q (w 0x26450d871b0afa 0x1f1479b8cf51146 0x1eac5558b75033e 0xb8c34683051b3e) (w 0xe3c4e082cb006e 0x34bc50481e10d42 0x1e1a01bc6950396 0x8041ce823b187e)) (q (w 0x3a240ec833f1446 0xbbc1a38b6716a6 0x1f0c1ce8c3e8133 0xd9c60283db1ada) (w 0x8bc46481ad0132 0xcc447682cb05de 0x72c2e989fd0c52 0x6446ba8a1b068e)))) (q (q (q (w 0x34bc1ab8981006e 0x3ec4828c808477 0x141c04c89c10722 0xcc447682cb045e) (w 0x72c2e989fd0c52 0xd5c4c08d751436 0xdc0c8823b1a5e 0xcc4225403793a6)) (q (w 0x174c4fe80998c52 0x15d450d81cb1a5e 0x15d404c8a1a8323 0x27f401b8d2f0396) (w 0x2c7c68240378ba6 0x10c45d480331382 0x270204cc0d907f6 0x33244048d83182e))) (q (q (w 0xd5c4c08bcd006e 0x2642b98e2a8477 0x26042b68e2d0476 0x10c204cc03706ae) (w 0xbbc58f89870082 0x36ba020c5df068e 0x38c4e088c90ab6 0x10401b89671a0a)) (q (w 0xd5c4c08d2f045e 0x2e7a020c03701b2 0x156c6cb423b907a 0x38c4e088c906cb) (w 0xe3e01b89671a0a 0x128c1c7823b163d 0x3641ab89810082 0x10604c89d3006e)))))) (q (q (q (q (q (w 0xd1c17785df1aa5 0x228c1f687ae8133 0x1e447088f370042 0x78448c88270f9a) (w 0xb2c0d289f107de 0x23242ad8df709e2 0x341406e80e31382 0x3a24476809912ce)) (q (w 0x8bc4d48a090082 0xdc06c83571302 0x912020c1cb1a5e 0x90401084ab027e) (w 0x209c3e687910e8e 0x27c41f781e11232 0x156c6fb84f10596 0x37407189c11192))) (q (q (w 0x26a450489671a0a 0xdc06c83571302 0x2ecc010c1cb1a5e 0x3641ab89810082) (w 0x37f44044041806e 0x270403188c90ab6 0x34141c7802101c6 0x27f4020803712ce)) (q (w 0xadc19d40218ba6 0x4b45308e491066 0x644356862913e2 0x2f440ec800d0596) (w 0x26450d8c290bbe 0xd1c1778b1f16d2 0x10420380211aea 0xdc06c85d313fa)))) (q (q (q (w 0x8bc1ab89810396 0x35ea010c92b1a5e 0x251201bc4d10a96 0x2ca2020c7bb0f9a) (w 0xb2468b409987e6 0x4fe39c8c5a825b 0xcfa0c8c5111381 0xedc51c41cb85de)) (q (w 0x1a4c2d18cd08477 0xd9c0ec8bb0848b 0xade301831b063a 0xdf4307847307b5) (w 0xb3c48943578586 0xe8c3f08a0a871f 0x1aec31d43ed86da 0x208c4ae85ad0ce2))) (q (q (w 0xdf44368a551586 0x180c34c843703ba 0x15d459943f38d86 0xa3e3c9828e87f7) (w 0x1b1414f897b0b59 0x282c05183d30cee 0x11fc43087cd0d32 0x10442c982cb06ba)) (q (w 0x28cc301885f108e 0x3d92225c8591042 0x6f42d043fb87f6 0x25640fd83af11a6) (w 0x124c2c9875b0a52 0x39bc2088e5b0a4e 0x20845198847115e 0x216442f81151aa2))))) (q (q (q (q (w 0xfcc35283ed1d92 0xfec4b487270d86 0x19344a8895f0d72 0xcd430186990db6) (w 0x29e45bd43f38596 0x18ec4ae43fb92aa 0x114440b43f387e6 0x1e745fb44738bba)) (q (w 0x19bc23985bf040a 0xdb416585a31716 0x20740db82ab06fa 0x14c41fd44738c06) (w 0xfcc23983fb866a 0x11ce19a895f12a2 0x1f54255c50f19a9 0x10441ae829f0f36))) (q (q (w 0x1e444238e2319ea 0x11cc439886f0f9a 0x6dc155836d06fa 0xcd4301895112be) (w 0x141c66a44738596 0xf6c1b6879b0faa 0x6942be88d28b27 0x1f543318cd48c77)) (q (w 0x1146228879b0eb6 0x1f14519867195c2 0x8142df45938b26 0x3b2c5cc46958c5a) (w 0x17023f0c14701b2 0x1cc119888d1866 0x1e5c69387e100d2 0xf6c1ec836d0772)))) (q (q (q (w 0x28ac42687cd0ece 0x25444af85930cba 0xb2c19a86030d32 0x255c35986950e2a) (w 0x2f4a119c3f30b46 0xdf42d685939b92 0x15d431d823303ba 0xc8c4b4847312b2)) (q (w 0xfcc2d182cb03c6 0x8ce19a86990c06 0xfcc118c6ad0461 0x1c5458d483d866a) (w 0x14bc29f895707ea 0x22bc2ba870b0a7a 0x25a4239823312b2 0x78c4a8895f107a))) (q (q (w 0x180c1f985a30596 0x19c2119c3350d32 0xd740ee862b0c5a 0x28cc4208d870822) (w 0x1a644158acb1042 0xd32239c2cb0c06 0x78c239822f0466 0x1a6430185a30596)) (q (w 0x257c4a8833507e6 0x12ae25584108467 0x19c6301881d14d5 0x1b040398743093d) (w 0xee43888d270fc2 0x15d431d83d9073a 0x1f7c33889590e36 0x257c3cd879d0f2e))))))) (q (q (q (q (q (q (w 0x168c0f1832312a2 0x25a434c860307e6 0xb2c19a8bab115e 0x1a40cd82a88773) (w 0x9645e98085111a 0x7741be8277058a 0x124c57083b904ce 0x1e44421886f0822)) (q (w 0x18ac31687cd0ece 0x209c410819f0c4e 0x8cc66c8649159a 0xfcc30186990c9a) (w 0xb2c19a822f069a 0xaac1be85dc810b 0x2b840db881d0932 0x2552119c6990c06))) (q (q (w 0x15e4283891d07ee 0xf641ce87110daa 0x1c6c2ba863b12ae 0x21bc208823312b2) (w 0x189c4b487cd1086 0x2b344138821033e 0x2141f78cd90c92 0x1a644a8895f0596)) (q (w 0xd4c1f983350c06 0x11442084085845e 0x211c1b6837d04b3 0x216442f844b1466) (w 0x180c3538ec9048a 0x259213bc62d0c56 0x25444af827719da 0x168c16581e3010a)))) (q (q (q (w 0x25a434c860307e6 0x33b213bc335107a 0x21641e8969010a 0x2144b286a71d91) (w 0x9dc1ae88451586 0x216165833507e6 0x1e7433883fb0b31 0xaac1be836d0d2a)) (q (w 0x20644218a33036e 0x78c32484731096 0x254434c86030b46 0xb2c1ae83f312be) (w 0x9de0428959066a 0x255c2988a7912a9 0x9dc33786b31716 0xfcc1ae88431466))) (q (q (w 0x2144ac82cb066a 0x2e2c29a85dc84ef 0x3362154c603103a 0x21bc41188470956) (w 0x1f54301869910da 0x1b7c40b43b98f36 0x18b41dc82330552 0xaac1b6837d04ee)) (q (w 0x257c0428959036e 0x168c16581e312a2 0xcd434c860307e6 0x2165b085df12b6) (w 0x8ce1b682eb1b79 0x21604285eb1261 0x2faa13bc2d91e35 0x3a43cd42a9837a))))) (q (q (q (q (w 0xaae29e8d2881d3 0xdf41618cdb13ed 0x2443d342eb8d32 0xee60df80c2866b) (w 0x13321f9c08518a1 0x197c7b243fb810a 0x2144b283fb12aa 0x14342ba895687f7)) (q (w 0xfec4b4808512ca 0x24c060408587e6 0xfee1d2873287e7 0x3452208c44d16f9) (w 0x5a225c56f0af2 0x377a228c56d0ae6 0x36f43d98aab0282 0xb9435583a91bb2))) (q (q (w 0x15ec4cf447386f2 0x16044cf44ab8ae2 0x142c4e344cd8b0e 0x12ae25589d7099a) (w 0x12aa266c553170d 0x10458b44ab8126 0x161463b40418e8e 0x19265ee8bb88c77)) (q (w 0x23da121c2430109 0x264140465f85da 0x204204cc2e51a22 0x293a36ac0f901e6) (w 0x8243f546df81f2 0x26607580988f4f 0x1f8617281511b89 0x21223f5c1a3028d)))) (q (q (q (w 0x1ad43d348179ee6 0xa4c15147a785ca 0xed414e8635041a 0x1aac0f0884e8527) (w 0x1b840e784f0853b 0x155c54441cf8a4e 0xed603f8e348547 0x16144088d9d1b2d)) (q (w 0x1102370cbcd1b06 0x164218444185d2 0x484408406580ca 0x216c4d1483d8252) (w 0x212e28889c2908b 0x213e34b83851089 0x1aa635486a71391 0x2df242dc50d0a91))) (q (q (w 0x1132446cbcd0ada 0xbfa226c5730ada 0x358c27548a384e2 0xfaa457c4cf1a36) (w 0x234e2758aa30622 0x271247bc50d1391 0x14344e349058a1a 0x24761b484709227)) (q (w 0x24ec4d886471171 0x19ec6cc492b939e 0x2f4c498cb430f8a 0x24e24a2c69d0596) (w 0x141c4de49518a0e 0x255e33d8a7e92ab 0x31724acc02113c5 0x3640e7495b8d86)))))) (q (q (q (q (q (w 0x784410868b17b2 0x365c6fe80b2839f 0x257e25a85a092bb 0xd324b2c5610df5) (w 0x49420f496785f2 0x255e4ab830292d3 0x22e24c3cd931179 0x2ffa4cfc8b70a0e)) (q (w 0xf1a4d1c1e11556 0x273a4d4c9a30a4e 0x3d644da4a098a16 0x21251cc50f1457) (w 0xe8c70e403b8076 0x2dda527c2e706d2 0x180c34c88211466 0xddc0718ec094d7))) (q (q (w 0x3d8453882fe94f3 0x1a644da4a7181d6 0x141c46e4a898d36 0x2c6e1bc8e36959b) (w 0x3b72594cba31385 0xe2c0c24b33834a 0x22dc07b8a8696c3 0x2dde165835c950f)) (q (w 0xc7a2c6c5610b19 0x20d25bdc2f301ea 0x2d6241ac2e503c2 0x180c34c88211466) (w 0x2e1e1bc8dde96b3 0x2ca119c39f0465 0x2ce3b8878f01f2 0x37625c5c3a71b79)))) (q (q (q (w 0x140c0818705160e 0x197c1924b998752 0x2e7e19180070652 0x24ba5d1c8811b81) (w 0x16a4535492f89a2 0x16a6519860311ea 0x2c7634c8b1d14fd 0x19742d6849912f5)) (q (w 0x318457a86690cee 0x20844238acf14fa 0x17cc318862f148a 0x1c1c3e187c50f92) (w 0xb2c191800707b2 0x22e224cc3a90d62 0x44c08f497b8ace 0x282650489de823f))) (q (q (w 0x252a567c0111e05 0xb2c5d54bb19c76 0x30525ecc7cd1767 0xc4664a80fd0622) (w 0x1a6430181ad1681 0x24fc79e8947115a 0x2fae1bf88b897bb 0x2725eecbb117b9)) (q (w 0x9f606180bd04fa 0x267a1cdc0170735 0x2fde0cd81ad0306 0x33d2087c10f173d) (w 0x1c2c45b4bff8f22 0x26d460986030abe 0x153c1cd4c138a4e 0xe6a60bc55f1cee))))) (q (q (q (q (w 0x7044af439b8036 0x30ce2b9839a92bf 0x2d2a623c95f0ada 0x19fc33c8329160e) (w 0x2b3a33fc3a90d62 0x18bc6ff4acf802e 0x1bdc28d839a960f 0xd66367871306b2)) (q (w 0x314652d861d0895 0x15562aa85690735 0xe6a62cc3691679 0x34422b1c5510ac6) (w 0x26f2536c46314da 0x141c4e74c5b9456 0x21cc58e4c5d937a 0xc043d58747033e))) (q (q (w 0x377a180c3790d3a 0x1b9634e86e515c6 0x257c3c6856f0735 0xf742bc8c16963b) (w 0xd2e1a5808498c3 0x17e463bca471959 0x23842bb89c6990b 0xc0c27186e8992b)) (q (w 0x1a745558a3311ea 0x17742418a6089c7 0x2b84331853b1d16 0x3362241c6030dd2) (w 0x1d1c4118303131e 0x17724c7c87310da 0x298632c865d08a6 0x3caa51bcc91146d)))) (q (q (q (w 0x2d0a65fc3a91d72 0x9a42fd4b438d86 0x28d46c386590fba 0x2914411884715b2) (w 0x219c436886f18ce 0x168c3568e6f14ae 0x1b0c30186290796 0x295e2d18c7884d3)) (q (w 0x138a63cc55b1bf9 0x122e3018a330916 0xebc6528ab91469 0x2ae61d4839889c7) (w 0x220a1dfc609077d 0xea459e4609835a 0x103474c488385ca 0x181c0f287089987))) (q (q (w 0x8241874cc7858e 0xfee1cf83fa861f 0x257a664c1a511a1 0x159c6cb4cd18abe) (w 0x12b42b68e3299ab 0x1b62256c5730b42 0x10fc10a436186c2 0x17e45238e6e842b)) (q (w 0x336e2a882148db3 0x3a209ac1350109 0x16b2074c20d041e 0x3332107c6071ce6) (w 0x24443f94ccd81f2 0x33862678dbb1a62 0x36445a4851b1e49 0x215c31b894c9a0b)))))))) (q (q (q (q (q (q (q (w 0x24fc71985cd0b0a 0x1aac2678de31b76 0x34c6289893c9a5f 0x338427480571a25) (w 0x16147198d6107ee 0x362449e4d13899e 0x34f602b84310a26 0x338401887fd1c65)) (q (w 0x2ea44888d3d0fe6 0x34bc4994ce19ac2 0x33841ff86eb09ce 0x358408188f30a36) (w 0x1aec31b885699c3 0x24fc49986931a5f 0x13a46c88df90dd6 0x23cc6b0810319c2))) (q (q (w 0x33864a686a5099e 0x3384689c57f1a25 0x34f623d840e99c3 0x252c3ac82df0fb6) (w 0x149c4a18e6f041e 0x83c2ef893e841f 0x14c2dd820d0762 0x22043dd83251956)) (q (w 0x34dc433881f1082 0x13cc1d48637088e 0x18a43568d610206 0x174c4a08d13129a) (w 0x83e2038ce11292 0x6941d7883f0e0d 0x49c41e88d11a0a 0x18a43268d61099e)))) (q (q (q (w 0x174c4a08d13129a 0x3742223cce11292 0x24f42d5870702d2 0x32ac6f681ad11a2) (w 0x22b455884510b46 0xfdc49f87bb0ef6 0x220465a8d6b07de 0x21454f84e91bf2)) (q (w 0x83c69b87c3103e 0x3cf424086371732 0x253431484471266 0x25046b081031a26) (w 0x101c67089490ba6 0x143449d420f899e 0x22b45d882aa888f 0x144449c44818db6))) (q (q (w 0x22b40d084808b57 0x18dc3e144818d36 0x3ec4568bb11bda 0x1b6c0858ab9010a) (w 0x69449c83b70d62 0x207e70a80848b77 0x10c404985df0809 0xae403c81c1018a)) (q (w 0x15b456d883f1b12 0x24ec2f28419128e 0x25042878507127a 0x3dc28889490ba6) (w 0x69455c80851ace 0x13741db86b10216 0x24ea202c5bb0902 0x253428384818aea))))) (q (q (q (q (w 0x16ee202850f127a 0xe9c4a386031725 0x179434c81a50216 0x174c4a086b5127e) (w 0xd3407d8bb1115a 0x24e4191894d19da 0x177c20286db0b76 0x25242868480869b)) (q (w 0xd36202894d069a 0x377c6898e130109 0x23cc6fa87c51556 0x16ec49c894d01b2) (w 0x3ec0424405880a 0x1b6c5d883790903 0x24f42028cc49727 0x16ec49c8b93069a))) (q (q (w 0x15fc6d98e32869b 0x18a42e98940880b 0x16ee4a689470e4e 0x2125ccc48b0f89) (w 0x291444442b7856e 0x1f04362886715ca 0x9445de875b0dd2 0xd6c15f86550ca6)) (q (w 0x6dc47e822907b6 0x1d02128c4950d3a 0x9442cc435b8d3a 0x20640b6835b0f8a) (w 0x15945c188ad0e8a 0x24d41fb8d770a4e 0x2e4c06c844f1286 0x9460db84cf1b76)))) (q (q (q (w 0x24cc79e8df51add 0x194e1ea839d0262 0x17e44a684191a25 0x35ac32987c3148a) (w 0x2e4c0db8251010a 0x251c66e84cf1b76 0x174c4a0894b0bca 0x35043e14251998a)) (q (w 0x195665283af0ca7 0x36cc719858111a2 0x174c4a086ad099e 0x24cc55c80848e83) (w 0x234409281271ad6 0x1ab43a081030caa 0x2e4c0db85d31282 0xb1c1d585f4824b))) (q (q (w 0x251c1148cef07b6 0xd6c2f287c5102a 0x36442b585270a2e 0x35ac3f9808501f2) (w 0x250c49a80cd0252 0x133c0db80d90b2a 0x23441a689331726 0x944092894d0b12)) (q (w 0x10144a5850f1272 0x24e42678125129a 0x496128894b0a1e 0x3312202cb6f0109) (w 0x15fc7194125824a 0x38ca128c2510b0a 0x17944a345178b0e 0x24fc34c82690beb)))))) (q (q (q (q (q (w 0x149c128894d1bc6 0x250c2798cdd153e 0x4942e989411296 0x9461798084824b) (w 0x212179c1251989 0x3ec5b0465596ce 0x6cc33d8b3c81f7 0x1d0634e83770dae)) (q (w 0x14343e0c5e51291 0x20562ba87f39276 0x2ccc46885770fe5 0x3bba3f9c815129a) (w 0x3baa40ac1ad01c6 0x15dc42d4889896a 0x22242c68721137e 0xdfc715458d8ae2))) (q (q (w 0xe4404248899c9a 0x7d60fa80848723 0x2120f7c1ef0109 0xc7404243198632) (w 0x28865108084863b 0x212511ca230109 0xd1c042431b8636 0xc7e18f8084868f)) (q (w 0x212190c3210109 0x28940424a4b9496 0x3fe17c80fe944b 0x21207bc0f70109) (w 0x3d404240f181e2 0xc4e189808481eb 0x21207ec0fd0109 0x7c40424315862a)))) (q (q (q (w 0xd161a2808483e3 0x212177c2ef0109 0x7e4042430d861a 0x294e529808483f3) (w 0xd3a1a9c2f906a5 0xc5c042434f85f2 0xe561ca8084862f 0x2121c9c3930109)) (q (w 0x2d4c0424a6994d2 0x2b965b680849573 0x212595cb2b0109 0xe2c0424b319662) (w 0x2c7e58f80848717 0x21259ecbef0109 0xe340424b5396d2 0x2d866148084871b))) (q (q (w 0x2125b3cc090109 0x302c0424b69983e 0x2dbe603808496db 0x2125d8cc8d0109) (w 0x32ec0424bef98da 0x29465288084980f 0x212604cd6b0109 0x2b5c0424bed97da)) (q (w 0x4c6098808495af 0x212480c9010109 0x23e40424c0b996a 0x2c36586808491f3) (w 0x2125f4cbe90109 0x1ed4042473f8e7e 0x307e64080848f6b 0x212560cac10109))))) (q (q (q (q (w 0x24840424b399672 0x2c8e59180849243 0x212614c2f91ab5 0x2f94042474b8e96) (w 0x27364e6808497cb 0x2d32636c2f91c79 0xbc40424b4d85f2 0x2096412808485e3)) (q (w 0x212640c2f91c85 0x2a6c0424a95952a 0x323674f80849537 0x2120c1c1830109) (w 0x11a404242db85b6 0x31e17c80c688d3 0x3aea5e5cbcb0109 0xbe41f24cb585f2))) (q (q (w 0x97612e808487cb 0x21265dcf150109 0x393c0424285850a 0x7ce0f9808499c3) (w 0x212682cf530109 0xbe47874d5b9eee 0x29e05380849ac7 0x212551caa30109)) (q (w 0x147c0424d539aa6 0x2a5e54b80848a3f 0x35ca6b3cd750109 0x1ddc0424d6b85f2) (w 0x7de0fb80848eef 0x212581c2f91605 0x35140424b35966a 0x64e17c81929a8b)))) (q (q (q (w 0x21217cce590109 0x305404241cb8396 0x22be4578084982b 0x2125bdcb7b0109) (w 0x234c0424a87950e 0xc46188808491a7 0x2125fbcbf70109 0x3ec0424c8b9916)) (q (w 0x26fc2e989b6810b 0x168c3148ad881f7 0x215c522825a9adf 0x35ce0ed82fe84b7) (w 0x35d6091811d1035 0x36662a985650735 0x2c026cece470f0d 0x1fbc42b4b0181ce))) (q (q (w 0x1fbe34886a50d76 0x31ea32bc6970cad 0x164263dc0170022 0x15d47a84db186fe) (w 0x29cc1658c5c9b7f 0x37161bb81ad03c2 0xb2c4cf8ea914e5 0x23744e78dc5034a)) (q (w 0x37160f0850701d6 0x116c3008f330985 0x1e2c48c8d870996 0xf643e287c71042) (w 0x2e1407d81a50596 0x1b3c38d8dc511b6 0x17ac6af81e10d42 0x361c32788269b8b))))))) (q (q (q (q (q (q (w 0x296c0cd8c1d0c02 0x15745f0895f016a 0xd641cd83671852 0x37141ce8eb1091e) (w 0x357c6e786a103c2 0x174c0f9857d0aea 0x17ac38d856f0bbe 0x2b3656688da8c9f)) (q (w 0x371c2bc8ecd06b1 0x174c4e789c90596 0xb2c67c4dc5874e 0x37142838b8501f6) (w 0x357c4b38bf7074e 0x369c566811f0bd6 0x3ec28389c8823f 0x32bc2be811e97ef))) (q (q (w 0x193c6df85750042 0x47e2ef80211b4e 0x1c5c2e385751ad1 0x269a08fc11f142e) (w 0xe3a2e3c0791692 0xa8c73e4b498f8a 0x2f4c1ad87c49b7f 0x37461c280e31b93)) (q (w 0xa8c2b785790735 0x261c1c28dc89bf7 0x128c1eb4e139a8e 0x31747098d5e87af) (w 0x384e0d689868947 0x332470981a511d1 0x261c29e8a2a9c27 0x128c6af86db18ba)))) (q (q (q (w 0x7cc2be85751c26 0x352a251c5eb0e36 0x25bc1658a2b821a 0x3ec4de88db1362) (w 0x273c301892a98bb 0x141c62e492b938e 0x304c4de4c5d9abe 0x15f462e4c139272)) (q (w 0x37ec25185eb1256 0x24aa62ec575023e 0x15e42ba8c130a0e 0x37ec62e819b07ba) (w 0xf762b785eb023e 0x308c1818d49047d 0x2aac3c5807314e2 0x26444f489e71132))) (q (q (w 0x2f4c6c987c50f8e 0x300a495c0eb06f2 0x27b444f81e100e6 0x3ac1bc8c1d1256) (w 0x222c5cc81009257 0xde44958947127e 0x24ac62d89389257 0x345a495ca890db6)) (q (w 0x30741048073074e 0x3ec4b7889311b6 0x198c5bc4b999272 0x3a7459b8ca916ee) (w 0x78c12c4b79800e 0x180c2d18ca91a42 0x2de463783a511c2 0x36b45e98c6506da))))) (q (q (q (q (w 0x28c456587c9109a 0x2dd43c888211466 0x8fc68b87890f0e 0x2da12cc073000e) (w 0x125c052884d0eae 0xfc40ee875b16f2 0x28cc6548d870cc6 0x25e474e80071042)) (q (w 0x37c0a340a5966e 0x36b469182b301bf 0xe8405287c50ebe 0x25e41028073000e) (w 0x3a742d18b3703c6 0x2b8405243a58412 0xe941ec87c51466 0x8241028b3711aa))) (q (q (w 0x2212052c07304b2 0x296052888f11f6 0x1d8457080df0405 0x1f143e38a330f16) (w 0xe9c08583d9173a 0x226c471860300e6 0x2944fa89e712ee 0x31ba052c0070ba6)) (q (w 0x227c10480730f62 0x2944fc897d11d2 0x3a2a052c5d3183a 0x19ec702862b086e) (w 0x28cc42386ed0cb2 0x1f0c3e287c91462 0x8cc5ce83d9041a 0x180c35a83a70216)))) (q (q (q (w 0x24fc49988d1107e 0x2944a18941128e 0x24ac6b380071732 0x31840cd81c1037a) (w 0x2a242e985eb07ba 0x2d62052c11f1bf6 0x198c745875b07e2 0x40206fc6031466)) (q (w 0xde40da82cf1262 0xc0c5718482823f 0x12ec0f2867b0cde 0xde424588431056) (w 0x51c5778f4e8407 0x19d43cb80510f0a 0x1d1c1818471000a 0x80c3728a7f10e6))) (q (q (w 0x3ac30183db057e 0x1f1425d81e50b46 0xde4245882b0ebe 0x9665428c6e8407) (w 0x399c2b68e830b41 0x37e44df43a58ae6 0x133c20184e887bb 0x10ec34d89bf1b1a)) (q (w 0xbbc1a14403887e 0x1ec419544718d3a 0x199c33681130412 0x23ac08681468907) (w 0x37ec1e2876101b2 0x2b6c1ec8a190f8e 0x25fc238839d036a 0x172c4fd89d10906)))))) (q (q (q (q (q (w 0x19342f18949059a 0x262a238c69b137e 0x228423884030ae6 0x10c403485c700ae) (w 0xff4032869d0a3e 0x26fc01b864d07ae 0x72479344038d36 0x7e407e804309da)) (q (w 0x21a2021c51f134e 0x21bc40e41c98cde 0x33646eb819f0bba 0x180c3cd87d518e2) (w 0x79425d41f98b46 0x50c37244838706 0x122e36383710c06 0x37e424bc50b13a1))) (q (q (w 0x21cc37385270cc7 0x1a740a18ddf0e8e 0x21cc4b089be8dcb 0x50c6ef87470dca) (w 0xdc4363848b13de 0x19c40fc448b8d3a 0x1ba43ce84590a62 0x1a74301848319b2)) (q (w 0x149c29883dc83f3 0x12540a2859887bb 0xf7437386e91eba 0x281424581f913de) (w 0x28620fcc69d134a 0x69c47585f90b12 0xcac10681f9028e 0x67c3b2881910e6)))) (q (q (q (w 0x1eb43a38a31148a 0xb946ef87a50f56 0x36644c741a78d6a 0x314c50c8a0b0b0a) (w 0x20ac43c8c9d0bf2 0x180c24185a90f66 0x231c6f189ef0b46 0x39c06e80e3137e)) (q (w 0x19340d380d901d6 0x1a7417289a5140a 0x17a44a441a793a2 0x2c440a78d0e83f3) (w 0x20b4423818d1ade 0x220443d887d0ef6 0x175c4fd8d370c52 0xec4a481f91422))) (q (q (w 0x6bc35889a5140a 0x11ec08583b713de 0x11c050872e87bb 0xc0c0a3818f0702) (w 0x1d943bc8d1101da 0x1ecc3dc814b1556 0x1a8407184631baa 0xedc08583dd05ca)) (q (w 0x269450288eb19ae 0x6bc2ca86b10dfa 0x27446f189ef118e 0x11c6dd8c96808f) (w 0x7e2023c9d1099e 0x69c6808a110412 0x10c420b89fb0d6a 0x23ac085814700d2))))) (q (q (q (q (w 0x21cc1b18a190b12 0x1eb43a38a310eca 0xb941c28a590f4a 0x3582050c1af13a2) (w 0x106421880ed80ae 0x28407a87b5134e 0x27446f28467142e 0x371a050c4e701b2)) (q (w 0x51c4fd875d1462 0x110c486805714ee 0x69e034810b124e 0x69c07a8d4308c5) (w 0xedc08580690062 0x286447584890862 0x18ec64b898b16fa 0x249c06c84e70142))) (q (q (w 0x2860d7851b13a2 0x11c50c8dbb0c75 0x231c4e884cf0142 0x69e6cb8ee8808f) (w 0x1a745558a3312ad 0x365c079843c83f3 0x286459988ea8703 0x646cf888c87bb)) (q (w 0x138c50c4483899e 0x23ac4fd83791422 0x133c6c8448b942e 0x383c22683e689cf) (w 0x17944d381d71012 0x23644088575101e 0x133c68d857709ce 0xe6a226c8c10906)))) (q (q (q (w 0x195a241cda90c9a 0x36446b144e7833a 0x15b420885028caf 0x133c2b984510256) (w 0x6a095c8c1089a 0x104646085730ada 0x4ae20885770255 0xe1435d835b10b1)) (q (w 0x103c684441181c6 0x155c2a58c32889b 0x222437346718256 0x1b0c35d88591466) (w 0x1a9c34885750136 0x15cc6c684831c56 0x155c2ad86710bca 0x4ac29385590a96))) (q (q (w 0x120e0ab88108257 0x7a2136c26d1c89 0x1a2c5ac8cb1005a 0x21620f4c6031466) (w 0x1a441c286bb0dba 0x155e28989b28a97 0x1512338c3a903f5 0x15dc4e9416b82d6)) (q (w 0xad2345c9e311da 0x76c62f42b58d12 0x15cc74b85a083b7 0x37641aa83888d8f) (w 0x1ac43e687bb07aa 0xddc6de43898752 0x25ec4e946e585ca 0x2bb2376c37906ee))))))))) (q (q (q (q (q (q (q (q (w 0x1bb63768567189e 0xde445c896513a5 0x273a397c36706ee 0x2e5453f47b18c52) (w 0xcfc1a082ef073a 0x1b0c1e58c110402 0x202630186ad0c52 0x722407cc771469)) (q (w 0x207611c867b1bba 0x1edc11c882f0391 0x8e61d48b270c52 0x2752434c2091831) (w 0xe7c015486f945a 0x28444a28a168057 0x6cc6e448899292 0x15ae233856a911f))) (q (q (w 0x223e29c8385111d 0x1b760dc86dd0f89 0x23061c2853906b5 0x285a47dc4a71905) (w 0x1564482492b911e 0x6260c481469263 0x134626984d1159d 0x1c42031c0631861)) (q (w 0x3af43934945956e 0x1ebc2bd857d0736 0x231c45088eb006e 0x6b40da81a513c2) (w 0x38024b0c5db036e 0x1e447d496581e6 0x25ee1bc8dc891f7 0x24342938567142e)))) (q (q (q (w 0x368436f84e901b2 0x28441fe868912ca 0x1b724c7c9610bb6 0x164445086011336) (w 0x178c21489490b8e 0x278450b8379085e 0xff4293855b0ace 0x263c4b085db1422)) (q (w 0x2c540a3442f92ca 0x27ec08982e50412 0xcfc2e58b4f12fe 0x1ec02c890d06a6) (w 0x274434680d900ae 0x13a4278895d0efe 0xff44b2842f1bf2 0x1a44b085db1422))) (q (q (w 0x13c42ad8ef4885f 0x10bc2408de313a2 0x137c32e442f87fa 0x1b762f1894889bf) (w 0x3346d98ed71255 0x176c50883fd0a3e 0x133c6fc842f118e 0x142c4e88de301b2)) (q (w 0x11c4bf46dd8dba 0xc436e88111a36 0x27446f18df9099e 0x11e21785db0a16) (w 0x44c1048763028d 0x2dd43e4838e8dbb 0x1f147ae8b12871f 0x8146bc837f1b62))))) (q (q (q (q (w 0x11ec238838f047e 0x149c2ac8d8d142e 0xb3421788c7134a 0x1a42e589fb1422) (w 0x278409585db12c2 0xf14475438f808e 0x51c60d810d1432 0x1f1c3e48761108e)) (q (w 0xe742db81b10c02 0x1a245688343062a 0x25fc177838f1af6 0x27ec45082cd0dba) (w 0x172c03c805700b2 0xc407f890d1022 0x258450883fd01b2 0x176c21788c700d2))) (q (q (w 0x11c4f0812b13a2 0xd0c1ce8ada871f 0xd6a238c05700b2 0xc7c42180e3070a) (w 0x16dc30086251836 0x28d462a83be8c4b 0x29144bf83870dc6 0x1e1c20184711466)) (q (w 0xcc79b88110f12 0x2284166862503b2 0x27ec4a485c70c52 0x1b0c2e585e30852) (w 0x149c346868908f6 0x36841cd8a171432 0x100468c8dfb1bee 0x269450883fd071e)))) (q (q (q (w 0x10bc4638961140a 0x27442ed803707ae 0xb3602389e10256 0x176c508835b1691) (w 0xe14274852701c6 0x231c2698a41142e 0xff4166851f085e 0x24221c3c04713c2)) (q (w 0x258450883871b92 0x13a429380e30bb6 0x134c5208a17070a 0xb3428f842f118e) (w 0x11e02389e107fa 0x378c3da80f51021 0x172c4fd42cd8bb6 0x363420a8042870f))) (q (q (w 0xdc1eb84310ab2 0x10e02383fd0bb6 0x3bb21c7c57d11d5 0x8245ce83a9074e) (w 0x3a1c165897f0226 0x178c4fd868d1292 0x10c42e58d7b0622 0xf5c021851f13a2)) (q (w 0xff457880370256 0x11c4b085db1422 0xefc33189e0877f 0x278426784968803) (w 0xefc77a4403877e 0x231c050897e8853 0x28616684811a36 0x278421489d11bc6)))))) (q (q (q (q (q (w 0xefe2018401077e 0x2adc3e185ff1431 0x10c77a4401873a 0x378c26780a08807) (w 0x10c4f0840313a2 0x18a050c6630087 0xd441658bab0802 0x13440fb861d142e)) (q (w 0x27ec46385b71292 0x178c2038b23082a 0x1a343448481062a 0x35ec6fb84310b96) (w 0x2844f0803707ae 0xff457883bf0086 0x10e02385db1422 0x180450b83791111))) (q (q (w 0x28606c8b030c3a 0x1a24050848d09a1 0x10c4b08d7b1bee 0xdc1eb85e30862) (w 0xff402385db13c2 0x231c6e88a168143 0x284293855b0ab2 0x28444f085e31292)) (q (w 0x28602189610bb6 0x285c4a480e3111d 0x10c2ed8a110bc6 0x161424b41f78142) (w 0x176c0fb88c71b32 0x325c4e841f78142 0x15942e5850b0916 0x7dc05080430bb6)))) (q (q (q (w 0x29142fc838686a3 0xd44463836310ce 0x176c50881f71432 0x198c50b80a10086) (w 0x104c3fe41f78142 0x11c1fe8df91dae 0x1c346cd404783ee 0x11c24b43518d9e)) (q (w 0xd1c14240478142 0xa163f68e328143 0xa121b1c12b088d 0xd8c69842858ae2) (w 0xe1e2c0851686c7 0x2df21dfc6971bc1 0x32444798d130afe 0x133c64883868803))) (q (q (w 0x30247ab88ac870f 0x133c2004403999a 0x2efc6d0893e8803 0x83c200894d0806) (w 0x17940958947127a 0x252426785d31282 0x100e1c388d106c6 0x37e41fe88fb05bd)) (q (w 0x2efc3fc893f107e 0x24f44a6820f0c52 0x17940958401128e 0xe1c46885d31282) (w 0x83e1b189490806 0x83c092812b1279 0x1f02092c3631292 0xebc3b5420f86c6))))) (q (q (q (q (w 0x49466242df9892 0x1e02200c93d070f 0x100e15f895306d2 0xd8c214c5df1291) (w 0x20fc21680be885f 0x38cc31487070922 0x3cf46e9828b04fe 0x1bec7828749129a)) (q (w 0x66c4b3831314ce 0x369c66d83d70b42 0x250465787210ab2 0xd8c4a4864d0ba6) (w 0xfaa05fc401085e 0x324421084d31b5e 0x15ec0de8e330326 0x168409285d311e6))) (q (q (w 0x15641b189490e42 0x2ccc20684028803 0x331c5df83af176a 0x3ac2201c6a10c52) (w 0x2b4c1a881751852 0x10044688403129a 0x3641eb85a10336 0x15646d3834719b6)) (q (w 0xe1c49e8caf0e42 0x10bc49f80bf0646 0x174c4a088f31286 0x49449d83631292) (w 0xd8c4a485f50c9a 0x372c3d7883e817f 0x174c4a0894717ba 0x3cf449f82f3127a)))) (q (q (q (w 0x2fc4a5894d0d86 0x25242f283631292 0xd34151435186c6 0x15e42b788d11c66) (w 0x252c49983510afa 0x252405f82f3127a 0x399407f434d86c6 0x13e43d78069080e)) (q (w 0x1d7c3fd888b028e 0x130426981f9023e 0x180c0528d9f01b2 0x38cc086820f128e) (w 0x15e42b788d11992 0x49449d86b30afa 0x24fc34c85d31282 0x24f41a681f306f2))) (q (q (w 0x252c1b1894905e6 0x38c3f9420f817e 0x15ec14281bd115a 0x38dc64288d1128e) (w 0x7cc1bc820f129a 0x250449f8699069a 0x252c092893b0ba6 0x252405f82f3127a)) (q (w 0x2e92107c42f06c6 0x166c6428ca91726 0xc2c43c8821128e 0x1c6c4a687250b76) (w 0x252c179893d041e 0x49449d86b3017e 0xd8c4a485d31282 0x2fc217893e817f))))))) (q (q (q (q (q (q (w 0x234441f8e10817f 0xac2092c1bd0382 0x2ee433b86ad1596 0x34fc4688127073a) (w 0x1bf431487051e7a 0x14c3c0420f9276 0xa161b48ee680a7 0x24f4179c0bf19b9)) (q (w 0xd46287893c869b 0x25221b1c0bf0b55 0xd8c4a443878a22 0x100e1d68cf08803) (w 0x10be04580f70309 0x2df21b1c3630851 0x2542213c42708f2 0x111e49d8429817e))) (q (q (w 0x13e592804f147d 0xe1a238c6791771 0x122e05f89390bca 0x2fc49c857506a1) (w 0x25042e9838686a3 0x24fc05f89390f7a 0x14ec4a384f306c6 0xbcc05f89391cde)) (q (w 0x122c4a38363127e 0x2502246c351129a 0x14444a485d30bf2 0x24e42468867148a) (w 0x252c2458947017e 0x83a246c351129a 0x12b409287c3148a 0x13cc2e987211282)))) (q (q (q (w 0x122c1a8894d128e 0xbcc49e848d0ac2 0x49605f8939070e 0x1b0433b8d2b0df1) (w 0x1c8c1ca86fa841f 0x496092844685e7 0x14f413484a31299 0xd8c49f869f1286)) (q (w 0x49445680bf1272 0x251c2e989410852 0x15dc59988d084d3 0x24e41b1893f0d3e) (w 0xddc214893b017e 0x25341a38125115a 0x9a44a5864f195e 0x2fc49c86810d72))) (q (q (w 0x12145de40bf824a 0x113c3bd8257031a 0x2204163810b177e 0x1c1c4688e33041a) (w 0x15dc2b98ccb1a6e 0x253479e86290ada 0xd8c49f89351286 0x24ec4a385d31282)) (q (w 0x49445681ad0852 0x24ec2ba80bf1266 0x10042f2834d0852 0x4962ae8aac817f) (w 0x15b42b98be10135 0x9a62b6898a8137 0x1b3c7588c290ded 0xd4639e87d6869b))))) (q (q (q (q (w 0x16bc2d680250c0a 0x62e0c58a92804b 0x2adc322863f1d61 0x291c62443639b1e) (w 0x7246224387995a 0x10063148acb148a 0x10c4214c0311751 0x14a223c48907fe)) (q (w 0x122e2df85bd057e 0xefa246c6910e6d 0x1e1a251c2e501c6 0x4e429044ad8802) (w 0x1e1c0e48b21168a 0x18a420088690f86 0x272435a89cf0596 0x4e611783a90ba6))) (q (q (w 0xfd2260c5e7017d 0xacc06e82810a1e 0xcec6ba82e3003e 0x1f44383839d0682) (w 0x80410286050e66 0x331c414870911ba 0x1ab431487f9149e 0x6dc16589891396)) (q (w 0xec660886f0d42 0x2fc2e989c9138e 0x145e2ef85e5139e 0x36430085fd15d9) (w 0x1a84376846f0e12 0x177c4e38cc10d7a 0x2724314850f1362 0x273c05f82cb0ba6)))) (q (q (q (w 0x2bb22d5c1b70bca 0x11bc1b385b781b2 0x177c4e386ed14ce 0x2fc28789b10b77) (w 0x1c4c0db85e5139e 0x17942dd89ce8b8f 0x16ee4d88713017e 0xd1c2d585c713a9)) (q (w 0x179432745178a2e 0x1ae426e8517138a 0x171e2ef89c68b57 0x171a2fac0eb15da) (w 0x17d439786011d5e 0x3ac2d589d50c52 0x273c16585d31392 0x271439080bf0bca))) (q (q (w 0x39b45e945ab8a2e 0x16cc4ea83671836 0xb2c2e989c918a2 0x156405f85e5139e) (w 0x27522fac517138a 0x271c75786290b76 0xb2c2e989c90bea 0x369c06c80bf139e)) (q (w 0x27142f285ab1362 0x35ec4e345bb8a2e 0x1cbc3798aed0d0a 0x156406c85bb0c02) (w 0x273c2d589b11b4e 0x271439080bf0bca 0x1c840f945ab8a2e 0x16ae2d58517138a)))))) (q (q (q (q (q (w 0x8542ddc95f0735 0x23742b0857b0bbe 0x6b40d288951172 0x271439085ab036a) (w 0x371228bc5e50a2e 0x27542be88dd034a 0x174c4e482090272 0x145c4b880bf0bca)) (q (w 0x136e26d868e8b57 0xec3778afb16c5 0x1c4c36789cf138e 0x2724104813913aa) (w 0x25c405f85e50ba6 0x177c2d589c50a2e 0x35c438041398bd6 0x16ae65187028a2f))) (q (q (w 0x2b122fac4ff0895 0x271c34983a906ce 0x9142e788f68bf3 0x39c4782860107de) (w 0x271c546819b0bf2 0x1ae45a787230ab2 0x176c4b885f513aa 0x19943138f6c8beb)) (q (w 0x12be25784308bf3 0x14044a784bf0861 0x17f63008478897f 0x1f14336867b1631) (w 0x2fa2ffc3d51b7a 0x2f1c37446258bc2 0xe1429c86e88c7f 0x26cc2aa8a9e8c8b)))) (q (q (q (w 0x3640718c6d1176 0x16bc33e8d108c9f 0x13b445d83ef01c6 0x1a840f084cf154e) (w 0x168c690844c8b5f 0xc9c33686ba889b 0x1ecc10486ab074e 0x160453a432790b2)) (q (w 0xb0c3ce46638b0e 0x386c1ea83db0746 0x1240ff466d9e32 0x12634b81e1165e) (w 0x6dc46e857d1389 0x3bc451f41ff834a 0x174c4e446818d62 0xc8c35a8b4f0d0b))) (q (q (w 0xcec10b838a8dbb 0x1b8e1a282ef1c32 0xbbc09a8c051ad9 0xfce25a83f28dd3) (w 0x26aa376c4b51355 0x2f637680bd0126 0x694376c57d114d 0xfcc63d46ef835a)) (q (w 0x35fc157856f0af2 0x236a1f9c57d045a 0x31ec282855f010a 0x15d42b7857903fe) (w 0x2adc04883c30336 0x23ac5c681a5119e 0xfcc19f8343068e 0x1bbc2be8b8d0336))))) (q (q (q (q (w 0x5e2042c1a505de 0x5ec25480ad00f2 0x153c2af8163002e 0x58e04883910026) (w 0x2440b185250301 0x233c55b83bd0722 0x2f20b1c0130afa 0x58c1a1805900be)) (q (w 0xbbc2be8b8d010a 0x21637781a50336 0x86c51080f111b1 0x2f9c19f8b691536) (w 0x2141a2874b14de 0x2160d282ef0dde 0x16240b1c90513c1 0x21446f83c5080a))) (q (q (w 0x2ea042c1a5036e 0x35fc11680af00fe 0x2ee72a808b0246 0x2ec19d834702c5) (w 0x2ee09383c505de 0x2ec1a286e31449 0x225c46f8e55078a 0x141444940bb9176)) (q (w 0x2ea0bcc8951142 0x6940d680850afa 0x7fe0cd81b5036e 0x5f42b7857918f5) (w 0x2f1446c8f5f01a6 0x17402b80bc81a7 0x7fc5c6857501a6 0x6940d680850176)))) (q (q (q (w 0x1760cd81b5036e 0x49c45c8d671df5 0x21405d805d114e 0x6d40db81a5035a) (w 0x143446e405d8336 0x174c0d288eb010b 0x187a05dc57d00ba 0x15d405d40bd835a)) (q (w 0x6dc0d288de8177 0x58a0bec12701a7 0x2ec0be85d3036e 0x6dc790416380ba) (w 0xe4628688b883ff 0x6b402e85d3118e 0xed21f9c1ff0aea 0x3dc21781f508da))) (q (q (w 0x24453a8a4b10a2 0x6d40db88970b16 0x160c0e982f10716 0xf1479882231616) (w 0xbbc1f980bb01a6 0x17602e81630336 0x21646d881f0109 0x2a1a05dc1a50a22)) (q (w 0x58e0918d750a0a 0x74e54385051035 0x5ea0fac4b907d1 0x5ee0458b3d032a) (w 0x234a0cac0591165 0x356c18e8b2b0246 0xbbc42d855b0902 0x2ec2bb80bb02ca)))))))) (q (q (q (q (q (q (w 0xbc60db88968177 0x2fb40db85111365 0xbbc0938be716da 0x24121dac0bb01a6) (w 0x2ee05d83b5036e 0x21445728aa9185d 0x3dc078838b0122 0xcfc5b68e490776)) (q (w 0x243c4f0840516c2 0x1740cd81b705de 0x6d417880d30176 0xcc6ae833a876b) (w 0xc740458e490716 0x395407b8b530636 0xbc41da81b7121e 0x66c17780d3036a))) (q (q (w 0xbe25c802e8067 0x179440843b5815e 0xa941da8e5d078b 0xf0419d811d0246) (w 0x3dc0bd43e985de 0x10f42218dc282f7 0x2fb41c5817b0892 0x474091812705de)) (q (w 0xfce2f2892682f7 0x761f4817b003a 0x23aa0bdc1a5119d 0x4a456643e9834a) (w 0xc6c54a88d90902 0xfa40d282ef0caa 0x2ec0cd8033003a 0x203c2f088e0887b)))) (q (q (q (w 0x174c47185e711d2 0x98c2f288e88887 0x23bc1ce8443017e 0x110e2e988e300ba) (w 0x236406685df1aa5 0xa94157802f05de 0x110c098833b0dc6 0xd9c1c583950042)) (q (w 0x5ec17781a5087a 0x66c019801d07d2 0x179444f401d8176 0xd9c19d820110ca) (w 0x4d444c80211c92 0x3dc5b78b311442 0x174c42a889b001e 0x22844528123023a))) (q (q (w 0xbbc00e81b5171a 0x7601980bb00ba 0x86c47c85071129 0x3c4586889310aa) (w 0xcfc72480f70902 0x22842028b6117ce 0x17417781b5171a 0xbe00e80330176)) (q (w 0x17c10d8c2717f9 0x3dc0cd881100b2 0x17e1c58ae501e2 0x8b44808c430329) (w 0x17c25e85e70bb2 0xcfc5b6838b15ca 0xbbc2e98b6117ce 0x74019805d0336))))) (q (q (q (q (w 0x2a544d3405f805e 0xf04724838b1442 0xc620bdca23124e 0x2c3416b8b0f04f2) (w 0x288c1e08e490716 0x2c05485711cd2 0x17c475892702f6 0xcc00e802f034a)) (q (w 0x760cd82ef0176 0x2ae2017c1ad118d 0x393404a80c11552 0xeec00a8e490af6) (w 0x16419f40338152 0xbbc019843f04fa 0xce05481230016 0xcc13d82870181))) (q (q (w 0x6b430480a90972 0x5472481ff0336 0x48c511801d017a 0xe42019c01d017a) (w 0x7fc05e81ad0aee 0x12f4462405f803a 0x98c0468031018a 0xe747248825054e)) (q (w 0x4d43748367180a 0x2fc45f88ab05de 0xcfc5b6822c811b 0x234010409585de) (w 0x174c04a8e610ba6 0x18244658caf0bd6 0xcc02f802f035a 0x66c00e80bd03fe)))) (q (q (q (w 0x15dc0ff401d80ba 0xd1c01781ad0722 0x18641794033803a 0x1204232405f8ac2) (w 0x29a046c8a11ad2 0x23204ac481166a 0x741a3857710b6 0x2541298561036a)) (q (w 0x17e177803300be 0x1632046c5111379 0x2560bc8d690a22 0xe6c768861d1a71) (w 0x13345f8857b0442 0x15841ca80950902 0x7d204ace490246 0x5e4054819902e2))) (q (q (w 0x48c04a8183014e 0xe424140959c92 0x351417c8c0702fe 0x25201cc561072a) (w 0x370a01cc0390aee 0x1b4430b89210aee 0x273417987230af6 0xd140cd805f0072)) (q (w 0x15840da801d068e 0x15dc48540398066 0xd1c01c89270a1a 0x6544d34039803a) (w 0x24c5ae838b085e 0xd0c2bd8e671cd6 0x60202fc4bd05de 0xcd405881971cce)))))) (q (q (q (q (w 0x39241c5809105b2 0x17a04ac4bd0782 0x17e04a842f1cba 0x2bc6aa80931cd5) (w 0x157c73540958716 0x55c078817e8163 0x254058805f0177 0x2a40cc405f9142)) (q (w 0x5fc24081d302c6 0x25605d842f02ca 0x12040e9817112c5 0x15ec00b40b182ca) (w 0x1414277880682af 0x55c40d83e707d6 0x9dc05881850126 0x12f404a815b02b2))) (q (q (w 0x60204ac0bb085e 0x24416c81850162 0x10bc05d80951c92 0xfac3474095897a) (w 0x5c68383610036 0xed42bd85710126 0xe2c16a80af1aaa 0x156c42d40af85de)) (q (w 0x17c01c80af012a 0x741a38033036a 0x25602e85770336 0x17c04a850d1129) (w 0xcc00e83470336 0x249a02fc577036a 0xd1c2bb805f19be 0x15c42dd405f803a)))) (q (q (q (w 0x1c9c019857b182e 0xd1c01c805f00ba 0x12041514039803a 0x15dc2b881790736) (w 0x6d401c805f0066 0xe62bd801d068e 0xd1c01c851113c1 0x271202fc1b7003a)) (q (w 0x32dc293850d115e 0xcc0b281fb079a 0xd1c4f0805d13ca 0xe402f89b3003a) (w 0x10ac4824033836e 0x17c4d9803313c6 0x243c00e834713c2 0x26ca019c1b70072))) (w 0x241448785110856 0x3993c6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,6247244631740855176926266120110086),(3,1491011),(4,1769950938648330244),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,101167351103521),(16,138555177050236),(18,484581366593517631974358881726946825281542),(21,886396201694713413435002290217),(23,136349911810081),(25,100615984676897),(27,125909182669013),(28,8264965591173184823392),(29,1026874047126208553),(30,118211795525765),(32,1072091741612741830889848610857),(33,1117018615964434484),(35,136354811519096),(36,402943174017699983121423106850625906130985),(39,11437512784544503603207),(40,13208400238163494363143),(41,262464748901864310168371920935),(48,139649050722388),(49,896320791733747847),(50,114362363994247),(66,68007907231581850883751966),(67,1207024624592855044),(70,131955623403632),(75,8707854109071897763973),(76,3800484189479467655209),(77,77380624540860126845993086),(80,9408979025199075967028),(81,14020088513050473963580),(82,77078208559970587239415928),(83,9335133490566223077428),(89,9335020892325443321969),(90,1139537164662710374),(94,10604478497),(95,1376296),(99,139103723774005),(100,4686036006804967055413),(101,126033542186047456325828627),(105,15033679905),(109,1823994134915096582),(111,567611759503734255396903468784800263159852),(116,2150190459327278751542655389589525),(118,968391031161692295),(120,86321663205428),(122,117107988783156),(123,86321663090740),(125,116556286443604),(126,117107988668468),(127,702643465285042229),(128,175929444237329),(135,65969227129989470451501852709714468868),(138,62642445476905408454064726708182335517),(139,14130777965446639697951),(140,2292174746032384111996975356108806),(143,37783212016548397403242513),(146,9445872508951267483836),(149,15101255893),(150,2287580933617575141384),(151,117659959279767),(152,1121500773101920308),(153,1441185969645740053),(154,846777896961876020),(156,139104932773974),(159,51177428023221085351094015532831129604),(168,93997782959210404992401449),(169,572010483016966175),(175,76169300279688057769386131),(179,4686035992507154948113),(180,86441627476100410050322454),(181,105181121531399715324141601),(190,1008924526313136161),(196,84627131806909561951125512),(197,4686022496006085320774),(200,138552693194873),(201,85771907293237),(207,3481957),(211,74961518342852483327508600),(212,76473782525628771802038429),(216,1441185968370720785),(220,1441205211099373585),(226,13208364209366676987945),(227,7181353014),(228,1612356293946564646),(229,828762947891413044),(230,130868175544350745624223752),(231,1032506372676074090985997901865),(232,572025877991653407),(234,487303957775049238012145820516508590522412),(235,69827377963039),(237,10920963413135516311560),(241,35062833720461608985370629),(244,4649875534353193507882238842895017371739947037),(245,10773348923201055662084),(246,10773348927599370608644),(247,95119098552372),(248,92919806599220),(249,140754199961652),(251,1135043460908884088),(252,15385147566804842225684),(253,69827377963070),(254,1026915284316102788),(255,15033663521),(257,170160459558582872646378147664422525796384),(259,572019281995685929),(263,881489780646695517813375541316),(264,10846928735012546469894),(265,262474118076930293647676858374),(266,9445872508401713119451),(273,8523220018653901873302),(276,1441220606745362485),(277,1035927981531660455),(278,1035923583082487942),(280,4686036006804967432233),(281,4612217475622701891606),(284,4685981958108659228710),(285,115463853326544813659774998),(289,9408969982263881269300),(290,4464643549974282149956),(292,311994441502579288907440308268),(295,122113314269304002955354144),(296,12013690932),(298,136353669906519),(299,157233854013454),(300,176475307556895),(301,13909417057457275805775),(302,9445872508950931791924),(303,1032478867289171909012273487901),(304,122115601665569142939795500),(305,38388006967746290587762729),(306,102266259734690),(308,9150598488687422046328),(309,1387137825576951828),(310,13134604253569890000941),(311,6247705149970195509013553187291140),(313,38388007003783337568247911),(315,1085469776657268881),(320,31133566403653505653219348),(322,1387172460864380948),(325,131957302001805),(327,262470492258846274375257702404),(328,1657386790648406055),(329,8620910540316525287064277405286447),(330,136354877857879),(331,108210667303197872906166304),(334,71947000872672557847542935447664926742),(336,3136225748696426758176),(337,123709353992340),(339,105016045478050),(340,9445746390018416697501),(341,314474553190377011044069670941),(344,7261635009754919340922008752676962),(345,2150190453584585897409895756611588),(346,42207857216468031953378351908386029718),(347,30575854538430549914612132019163594804),(350,4685968424769251704849),(354,175925887344657),(358,1031442526463115316),(365,1139511871331786804),(367,4686035992508430024735),(368,3763487110841554223108),(373,4612235513110284541984),(375,12282388532),(376,123154966257680),(379,7748474768760792842387),(383,1387141674136010772),(384,4612172462716038299684),(387,309519165776233357734404456468),(388,3137905),(389,1720444885033468014),(390,101716839276596),(391,10920981455022487576612),(392,990909028358987828),(393,103916265185332),(394,101715899752500),(395,103914923008052),(396,846777896962129972),(397,846777896961998900),(398,828760198978109492),(399,846774597487591476),(400,846777896022474804),(402,1396149973036613654),(403,15348236061509798928415),(406,2810177),(407,108505778278837738218504214),(408,572019282465333279),(411,1769950940997263366),(418,101717107875892),(419,136901614297140),(421,136901614182452),(422,5192928284428276736200244093747253),(423,136351858475061),(424,25390246427791075900964868),(425,136351858360373),(426,11437512783995016241174),(427,4612140932570307436576),(428,9408979025202901532860),(429,15385147558008749203476),(430,13577366650333441073200),(431,13909408043656387338281),(433,633902378470248612377576964258),(434,123709353599109),(441,113945612394206486153519136),(448,66498779315106999467942022),(451,38388006967745192753856543),(452,71947041444919403689405532169012740118),(453,851275997957562420),(454,1139514621251829812),(455,1148554259521798174),(456,117658214146076),(457,139100905906228),(458,139100905775156),(460,37783285573811974187515926),(461,131956026753228),(466,77380403053824951515848824),(472,38387674912839417496821815),(473,1720444884563222559),(476,68009751991578509574258824),(479,11363739314100409442324),(482,136898996650116),(483,126035128835757662777286697),(485,13245334270803194994789),(491,131956496613585),(494,628948499187500909680791035924),(496,262474421489161483201370275844),(497,1603336997177827369),(498,633901773121827541579848073269),(500,136350046027809),(502,4686036008454570074160),(505,16174571640),(506,1459212463857246212),(509,1751958533391704108),(512,15237582624166085378086),(513,210015244656687),(514,1121500773102043188),(519,1468220762757849094),(520,37783396506511533299638301),(526,9408879933364500881543),(527,1040449725516660871),(528,126458200121478),(531,584374197506527093828806262924),(532,968391031027474565),(533,9335020892327188381855),(535,66497856775238581174181940),(539,14020088513050675388461),(540,15053020595190753755202),(544,1032478869355459468289835966483),(547,968391031766171781),(549,1148541614400569430),(550,886463599383115059134734868486),(552,123709488201863),(561,1396185707164639263),(564,77078356138425126470737972),(567,9445872508401176191124),(568,1720444884228038739),(569,4686036011199792324630),(570,314474553264290115619352199216),(571,544968543952085012),(576,117108525670452),(581,3991994022591744993282408456310445323692900392),(582,4612231018857646776349),(583,1153061709319626942),(587,136353804124257),(588,38387564191842027025276960),(592,116560447152182),(593,1387175209375014941),(597,8412431456273702166628),(598,10957937999065469403174),(599,8892312537111576248453),(605,37783101291044111051563044),(607,5152326318254160151377880814846088),(608,16712081448),(609,1032472521240347729596321701894),(612,36876517584271886373928979),(613,1333122117302255623),(616,117112150016204),(618,1139534965237276850),(620,1017935026518900883),(621,75566202636138020875944085),(623,500916249433715984838396036813523138248748),(625,4686036006804967096351),(627,572023676686557213),(634,38387564200851427450871861),(635,1715933584461996064),(638,1126024166086426775),(639,1148557009375371469),(644,1441214007326769193),(651,314473646569925404647941079102),(654,4685981958111477760031),(655,117111142899764),(656,13245334266954702577686),(673,227057674412070),(674,12839492374438441811996),(675,2515281262251981731506388558430236),(676,117661972242518),(677,37783396506498336542720029),(682,1139542661952815261),(683,123159530381396),(689,1139542661952872654),(693,9298167940976811319452),(710,76472860080309007312625748),(711,139653010866334),(712,37783101313557161385992224),(713,1607847193405104160),(715,35061136435335603819905044),(718,1441221707330674705),(722,15436906723),(724,126038375674401963643805756),(725,314473646569695678180823875606),(727,484613270905258383082046489026463149760553),(728,13134644792563807584292),(729,9335174023513430991036),(730,8276094662233603991440655548694560),(731,45036656199702146386829344),(737,1603420021110743107),(738,136353804124245),(739,136903559774294),(740,117112081784853),(742,206716307161189),(744,93696437024583479422476329),(746,544968543952085025),(750,279808000370424893023302664236),(759,1720444884563640379),(760,37480722248663321169739820),(762,626470505961032921106491580502),(764,348489191507577709892725848987819758747710),(765,1819524075560099884),(766,8117504253867792105581),(767,309520677117799676372635090966),(773,1031448024021442708),(776,13429788193594314162220),(777,13134644798061365723197),(778,9335137994716412084412),(785,1080994217999302828),(786,16711983144),(795,227057674412054),(796,13503584177088541343790),(797,1148554258851397752),(798,1153060608197484757),(799,1607853793696514108),(801,1040455772629491847),(802,14020088505352818434077),(803,4612194984564613259293),(804,115465624213975893669634118),(805,1144045712428351662),(807,626470203692689029047343554581),(809,1445725307763867710),(810,1121499673590276148),(811,66498779337621698667257909),(815,262463237633895815541051154436),(816,208915598762037),(817,1008924527722487904),(821,169330361147421),(822,123624471543818437576171552),(824,69827377963063),(825,210015244410942),(831,572017631386066966),(832,4686022467965317193750),(833,945862058632498914051664822334),(834,136903559790678),(835,911231467998003576728762228781),(837,1134975282261442590),(842,108203214796074095909134377),(852,126458199482487),(867,633901773822803814731207671928),(870,1126026365982359730),(874,1080981019094589574),(875,4612235521360111583261),(876,4686036006804967432284),(878,117655730831415),(879,117112082505861),(880,631421963517780145228706193520),(882,35665599322623819349467158),(885,7932987261437885997188),(886,1148541610506829852),(898,210015244632126),(899,572017629976723488),(900,287236245327382478658266857508),(901,4612194984565083021341),(906,13208377720165559361615),(916,1445725307562541118),(920,1396185707164516383),(921,1751958533056086060),(922,1787965337157812228),(924,1823994134176776196),(925,3318039),(927,959351393092788276),(928,4612122901679660310548),(929,4612235513113841639501),(930,3514653),(931,3547445),(932,1153060606586691772),(934,3252489),(936,3318029),(937,7563885733583007129735),(938,3481873),(939,3547409),(940,1769972931565568044),(941,262470492037476332793191841836),(944,3449113),(946,3514649),(947,3547417),(950,3318043),(951,3416349),(952,1139528917520195732),(953,3547421),(954,3383583),(955,828762946817654836),(956,3514655),(957,3547423),(960,262460819745340580137078677510),(962,3252519),(965,3449129),(966,1153045214430617760),(967,139102516387987),(968,3547433),(969,14352044320389790793794),(970,14499618272979467206722),(971,1783483730447679532),(972,12876304794493026664514),(973,1819512527466643500),(974,1842030525603495980),(975,14942340130748496445506),(976,126035018231867610875183154),(979,3800484172986658922518),(980,3023157),(983,1153045213960446097),(984,8855400995527280353366),(986,118211795263540),(989,3547447),(991,16644735073),(998,3547457),(999,3219805),(1001,3252549),(1002,3318085),(1004,287234733911821991750637264932),(1006,3318087),(1007,3318097),(1008,3800484176835083935785),(1009,3318105),(1010,3318109),(1011,14610298737421724516418),(1012,572023680914554911),(1013,10330316304961767612424),(1015,69827377963118),(1018,995412629462950021),(1019,3416405),(1020,572017632325533727),(1022,113812742635656),(1023,1657386792661942313),(1024,3514711),(1025,1711436585126035509),(1027,954843394345042004),(1028,455617248347862558440222941285),(1029,4464643519734020833309),(1030,2515281262251981731508037960089628),(1031,38388006967746293205024828),(1032,131951194325124),(1033,126458065109089),(1034,1441321209106374685),(1035,4686035998005518434333),(1036,3514721),(1037,963850593599782998),(1038,4685968447310246895654),(1039,1013428127953821748),(1040,3416421),(1041,3449189),(1044,292187098531873319065309487142),(1046,3449191),(1047,3481959),(1050,30528992813382848521510932),(1051,4686017994052839145503),(1054,1080982120351064196),(1058,38388007003783337568206908),(1059,3481969),(1060,1387177408263913501),(1061,139652204839033),(1063,38388007003783337030885405),(1064,1008886589873487968),(1065,1040449725718257799),(1069,14363033721),(1070,1139534415078768788),(1073,38388006967746293204910118),(1074,38388006967746293205008422),(1076,4686022494356817502249),(1077,34155880916661281571020838),(1082,3137893),(1083,4422080338314117699579800034803847),(1089,38387674687635794681921556),(1091,1441185969176043549),(1094,8302003219251651166355),(1096,1032519373351505834276999733268),(1102,391846156621488159),(1105,11363685274753373151252),(1108,1139534415213011092),(1113,62870046294216368882516103),(1114,4464634516383526543389),(1120,15385147560757058314260),(1121,945894395664112099662886740071),(1126,4686017994052033839135),(1138,16710983782),(1139,3456759802610970293228846919682433648594952196),(1144,37480722248659472879042604),(1146,15385147566807593812028),(1147,126458199482470),(1149,113812608000135),(1150,4612208498112744235040),(1151,4464643554369442545696),(1153,15385039458423552778281),(1154,123159664599136),(1155,139652339056761),(1156,1116968032187777040),(1160,118210788761747),(1161,125358687854692),(1162,124259512500402),(1163,139654150996065),(1164,13134545706772720951337),(1165,9335178538108174434461),(1166,169330495414325),(1167,9335065928322052685958),(1168,1153060607123234868),(1169,136353803845717),(1170,1040432129908023431),(1172,11437512783995016241190),(1174,1017933926403055763),(1175,120410818715796),(1176,9335047914476721348704),(1179,138548934582325),(1186,77380661420844620061180066),(1193,4685981958111746310182),(1194,131955623329879),(1195,940927521757207830731604533268),(1196,138555176222816),(1197,572025879400980511),(1198,990909026547056753),(1202,125908376854675),(1203,101717040758837),(1204,1040449725516734599),(1205,62871706577752443885592712),(1206,419247152002633912475140212972383449022470),(1213,37783101241478125596180500),(1219,68914527665196939723743260),(1221,1117012568181407864),(1225,38388006967745190941876272),(1227,4612068853535994019869),(1228,1139527817807560861),(1230,4612194980714175078429),(1231,117661972529180),(1233,126038634221539773659914281),(1235,1116972980930379896),(1236,126038375570805974517588009),(1237,140202833707143),(1239,1153061709319733421),(1245,4464643554372999430161),(1262,60819442221795472521890746632105213990),(1269,1153045214430224529),(1275,14020088513050675290157),(1281,1333091880732491793),(1283,945862663279975253389777748078),(1284,131956429471856),(1285,14020088509751603200059),(1287,11363649242107258052628),(1294,1441184869798633501),(1295,626473226892776360600414953525),(1296,828757449729155124),(1299,1720444885033467966),(1300,824256599484973119),(1301,31133049836269897246834719),(1302,140204713124024),(1303,3383639),(1304,3383607),(1305,3416445),(1307,633901773896658352168087757010),(1308,76170739305844499481534505),(1309,138003474981012),(1310,139654150996088),(1312,1139534415078768836),(1313,1153061709319864540),(1314,3383679),(1316,38388006981251043833643039),(1318,1261054626854256648),(1319,4685927890723740713001),(1320,117112082309172),(1321,138003004563508),(1322,38388006967746293205008432),(1323,37783101291044113199169589),(1324,1387177408264028189),(1325,1148557009912430812),(1326,38388007003783337568206940),(1327,8744711522236567945300),(1328,61146779985817524549330004855967055916),(1329,968375087236694163),(1330,3121473),(1331,1148557009912299708),(1332,9408979012007419551796),(1333,15385147569556372815908),(1334,314467297384812425589882609684),(1336,3136216737648075898897),(1337,18740564052032768300023828),(1338,1008926177124515936),(1339,127008023158934),(1340,508962286787174429),(1341,1153061709319864508),(1342,210015244730423),(1344,1148557008301686972),(1345,828762940978290711),(1348,125358553669749),(1349,1387164214124453908),(1350,1153054010859290784),(1351,11363739315200122454036),(1352,77380587588826834210037908),(1353,13208440776058035019846),(1355,959370087072161844),(1356,968383332164452484),(1358,1148557008368713906),(1359,120960709206164),(1360,1148557009039925468),(1361,120960574447668),(1362,139654620700759),(1363,1139527817807241364),(1365,3416373),(1367,9445872508949925167261),(1368,118211594150023),(1369,117111746961555),(1370,2941237),(1371,1148522920622260386),(1372,846777897297674292),(1373,210560637861920),(1374,1139540462862303411),(1375,572025880273412127),(1376,9445872508950931677236),(1377,3449209),(1378,4464643554369576861728),(1379,176479737397364),(1380,572025875844210717),(1381,3383655),(1384,950360688727212182),(1385,1148557008301629628),(1386,9335178533710866424028),(1387,9445872513899069415476),(1388,886463599936557923091402637390),(1389,38388006967746290587664416),(1390,703187724824897537175839735820),(1391,136903425654881),(1392,1711436585663037499),(1394,1121499673590530100),(1395,13134969053386245947428),(1396,11400650854583918886972),(1397,309521886338902304169849552916),(1398,34155880916661280966967316),(1399,10846928735012546469897),(1401,117111746961556),(1402,279807395833728110513388732462),(1403,571990141716185120),(1404,38388006981251042021474335),(1406,4464634543874539012166),(1407,2629929),(1408,11363716796102272688133),(1410,1896106156053831718),(1411,2576175538829833561149505236582446),(1412,38387859416311699048161321),(1419,11363716799950899028004),(1421,572025877991694367),(1422,633902377990565719612000018577),(1423,1121496923536261172),(1424,1441221703438303264),(1425,7859209280796557885492),(1427,1396185707164639270),(1428,139652339761278),(1429,6789226065278165745716),(1430,1720513054888607806),(1432,9334881264244320411700),(1433,4685995445267906945044),(1435,8855464076159572877366),(1436,66498779337645338905329716),(1437,35061136435334504106983456),(1439,9335137992517052792977),(1440,37783433390988081404280864),(1441,4686036004052832485408),(1443,262474118076966323544475885574),(1445,1720444884832075831),(1446,85767611654165),(1447,136353804632183),(1448,175933739221024),(1449,828760199582089268),(1450,1148554806526181472),(1451,138003139313814),(1453,1261090910939283464),(1455,1441185968370737169),(1457,10920981453922841731110),(1458,11474446838078146199614),(1459,633902378470018916152197267508),(1461,1387155418031472676),(1462,828762948495392820),(1464,30527885972708529082277920),(1465,210015244238899),(1466,3481897),(1467,13577366650333441073193),(1469,959370085729984564),(1470,981902929958592674),(1471,1126024165952250003),(1472,959367336615452819),(1473,15790975927630359339028),(1474,136903425654868),(1475,1387177408398270484),(1476,1720444884832141343),(1477,35665525535645875243835414),(1478,10604380193),(1479,1720444885033467935),(1480,8523364153084907806882),(1483,1391682112235356247),(1485,35062058772539289297477652),(1487,6287839163020111044943508718927876),(1488,123159665344608),(1489,237503035449399),(1491,287234733838021500808156463140),(1492,118211795779732),(1493,175930249445405),(1494,38388006981251040142417949),(1495,4685981961958627721264),(1496,1139527817807241268),(1497,1441220607818932253),(1498,572017629037068319),(1499,1396172513025081391),(1500,1720444884832100455),(1501,1013418780964036744),(1503,4685981958111746375711),(1504,14094708658025489948703),(1505,139650795937950),(1507,3121509),(1508,13171538285660035973180),(1509,77380587498725151291490356),(1510,118210789040275),(1511,9150553435095270719608),(1512,896317493198864519),(1513,1441214007192395808),(1514,314470321470415540720478142508),(1515,292188005484523999757662027814),(1516,1950127365711798301),(1517,125358553636981),(1519,1153045213960839328),(1520,1153060607928934560),(1521,314470019238996658162883674134),(1522,626473526762809309505466318900),(1524,626468994951359375908891959348),(1525,963856090553565245),(1526,64382089098034530724585524),(1527,968361341596360756),(1529,13134536697925339521029),(1530,8855473099851636269140),(1531,1035945576267448422),(1532,633901773896658352168423358624),(1533,9150670494044522881063),(1535,1950114167210188805),(1536,1720444884831887391),(1537,18135842865286575351300104),(1538,138551150108828),(1541,990910129816969268),(1542,38387564200829985162002449),(1543,628943061603883831368224251945),(1544,13208400242012121243686),(1546,950360687451996212),(1549,13577375657532561612848),(1550,131951059410985),(1551,9187437916044307701812),(1552,66497856797758229383905413),(1553,1387137825308483604),(1554,886440029462144621684601004133),(1556,103915594154037),(1557,14020097521899197399100),(1558,112713230590085),(1562,7674638256169058181253),(1563,77380587521265688409940052),(1564,14093884498194169970750),(1565,1135007172124975158),(1566,1135033560404377661),(1567,1860056472676524094),(1568,4686035992507624718367),(1571,77380107905922524633079953),(1573,1720444885033214014),(1574,14093884496544365600855),(1575,963856087936049173),(1579,138553766912117),(1580,35061136430830904479580180),(1585,136353669718100),(1587,13208400238163494838351),(1588,122106193763037304974647328),(1589,1819512527466668073),(1591,170427993604127),(1592,1459212463857246217),(1593,1396163717401862163),(1594,7261830582517509964676751480389638),(1596,123709353599123),(1598,108203214751036998244818985),(1599,31132127499066211769253919),(1600,1080925488924762133),(1602,4686036006804967432252),(1603,131955623329889),(1604,307042075775538654741461844009),(1605,990909030104014900),(1606,1139527816062410804),(1607,172884213875458018691234231915361341915180),(1609,9408979024651468054648),(1610,1026944416810188830),(1611,1117010918779379832),(1612,9335169512216416477304),(1613,7637744768020833730696),(1614,13208377720165357772847),(1615,136351858475049),(1616,11437512784544503578655),(1618,175930383761439),(1619,945824577910272768729101647916),(1620,13134644792563942072388),(1621,1396180210076278806),(1622,14020097521898996146236),(1623,139104932864184),(1624,14020088509750529450013),(1625,14093884496544902029359),(1626,860291444220592181),(1627,572025880273715260),(1628,9150553421901131186296),(1629,77380587593326032367927348),(1630,4686036006804967432262),(1631,4685981958110806728757),(1633,172882219891467661308025218158220500336679),(1635,35063018228437495063158829),(1639,140201424052320),(1640,1153045213423575185),(1641,1135025312054083614),(1642,139102516387973),(1643,1144037465487163550),(1644,13134604257418516668484),(1645,9445872508401713111253),(1647,14362632313),(1648,77380587633858429014261812),(1649,47525620711666919788909576546628583442),(1650,1441221708136013856),(1651,76775054682287703715987606),(1652,108312969494662),(1653,15385147574504980783164),(1654,140204444491960),(1655,1441220604194979871),(1657,13208400242012120834086),(1658,1333121018260430853),(1659,13208413752811003355174),(1660,31132127499066211769253910),(1661,1400645875143065617),(1662,7932955736241568268447),(1663,14093884494345342009395),(1664,11437512780695877238815),(1665,76170591758968490734878868),(1666,1121528813467394100),(1668,13208332681418425950249),(1669,9150553435095270621214),(1670,38387859416318849296687166),(1672,11363649242107862130708),(1674,981902380337037398),(1675,2287612460464636952584),(1677,118211594346631),(1678,77078171670978891816689784),(1679,38387453520386983515840553),(1680,13208332683068297371689),(1682,4686036001304187576351),(1683,1787965338030366724),(1684,38388006981251042021662752),(1686,1751958533391613983),(1687,4686017995156109058070),(1689,1153060608667254963),(1690,118211594076297),(1691,1720444884228038718),(1693,968390476573605918),(1694,1468287283748200454),(1695,1720444884228038687),(1696,1860056473481953342),(1698,1080950232232017972),(1699,116558701961237),(1702,226503556464672),(1703,571987392467304470),(1704,13909417055807807037519),(1707,139652204839009),(1708,125358553464929),(1712,118211795796118),(1713,702644564997996597),(1714,4685981958111746252841),(1715,1148554809278128180),(1716,136353804877944),(1717,7859236321088033054773),(1719,7261909813400660793041611460886606),(1721,11363464594522804396052),(1722,7896030709700805820502),(1723,120960709206212),(1724,1441220602986995729),(1725,125908847075538),(1726,945894393560890519292375187494),(1728,9445872506202488479932),(1729,968391031162069127),(1730,1400652473152299037),(1731,13134604257418516668452),(1732,123709689569415),(1733,14093884496544902553647),(1734,9150598491986426708088),(1735,77380661434355418943291554),(1736,120960574963845),(1737,563012082606710825),(1738,1441182120549810207),(1739,120960574529669),(1740,1080985420899664029),(1742,735367516901874501899172282409),(1743,123709354033357),(1745,1387155418031472669),(1746,1139532216055480416),(1747,9335174029560744943764),(1749,9335178530960543547549),(1751,990909029970133125),(1753,118211594543254),(1754,881482829618542753614930550825),(1755,9335079443514820132892),(1756,1873523836016951304),(1758,35665599345142918205931542),(1759,9408956494008812732536),(1760,210015244754999),(1763,11437445230550092947487),(1764,309519165370220336678976094228),(1765,38388006967746293205024816),(1766,125358553464919),(1767,125358688600164),(1769,1080994217999245484),(1771,287236245327382477558554165316),(1772,1396185707164639254),(1773,1143976435209003075),(1777,125908511531156),(1778,139102651064525),(1779,1153060607593439420),(1780,1783483730783207455),(1781,115466288296764196480933943),(1782,175926021685277),(1783,175930249560093),(1784,11363739317949035880468),(1785,8302030215556687446044),(1786,175925887426591),(1787,125908847075476),(1788,125908847091925),(1789,1148549861476049044),(1790,120960574529683),(1791,309519165997544756919495245870),(1793,8117288054694580748349),(1795,3800308532600855928854),(1796,3099395315891592929286),(1797,38387195256937462955900969),(1798,3991994022093203357795497823711395735712972804),(1800,175930383663135),(1803,487303957775049238010965080262159129452548),(1807,2150190453584401461496005454520324),(1808,11363433064927097757716),(1809,175928370511920),(1810,210565000036383),(1811,7010591510957521100935),(1812,1819512527802261548),(1816,1914091971422289968),(1819,572025877991751711),(1820,1819512527668027438),(1823,72845898136035275568423069),(1824,13134604254669603110948),(1828,860288145685758111),(1829,7261830582517509978187550362501126),(1832,1441214007326769199),(1833,9371648620262064889941),(1834,8264965591174996852832),(1835,115457101795695841719599151),(1838,9150409306713055330424),(1839,1116978477548609557),(1841,1008892084881104917),(1844,9150598490336890331256),(1845,1117016416337518712),(1847,14020097521898996146268),(1852,4686022494353931821085),(1853,1657386792527716400),(1854,1148554259522486392),(1856,1657394489444892719),(1858,2576128481994812368921111155761158),(1859,60150848751903525773131908),(1861,2535563671855448907461402672087084),(1865,126456051982423),(1866,13577312605487772336145),(1872,38387674696645742715731988),(1873,139654687866980),(1874,57728421734604559184298004),(1875,8194407951708013086677504041943060),(1877,314471832627739589806016340009),(1879,279807698323486957053413761044),(1881,262463237855265752722788368388),(1882,139102919499972),(1883,9445872513899338244253),(1886,1139536613564719249),(1890,38387674696645742715863060),(1892,206716575621238),(1894,1400723392122191904),(1895,125732085710601214736392230),(1896,1130507972356915350),(1897,314471832996706020120185929764),(1900,9335183041157240832120),(1901,950363987329343654),(1903,1139534415614607388),(1904,51177853966212741009640274432440303622),(1905,32038969464750270773895174),(1906,1139543211977121997),(1907,11363716799951167463444),(1911,11807303344999421444116),(1918,136353669636180),(1919,77380587593335930254500013),(1920,15200572009439448866836),(1922,9445872497405590012092),(1923,1607818055877165076),(1924,62870636662084321626095751),(1925,8892267488467496304775),(1928,1139548709535260868),(1929,5192923322689795528807560427765777),(1931,1459226208289464324),(1932,1441221702901375008),(1934,554650940923858391541696167999),(1940,14093884491596093415511),(1941,1396185709312139317),(1942,5192923322690090753300322530435092),(1943,8855450585157201690654),(1944,8523251546600273862791),(1946,1657386792662171693),(1947,1333127614860394513),(1948,932353987671367816),(1949,277330607474187983474303238160),(1953,77380587570808036982833302),(1954,202326246514736),(1955,115459204999266212640710766),(1956,76473708756679523212951740),(1957,1720513054888632382),(1960,117661972742198),(1962,4686004483803847295008),(1963,572010482547023901),(1965,572025878662783007),(1968,175925887311889),(1972,77078356174462170967818414)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2752789 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x741a3851107d1 0x2f406980850066 0xd1c01983e9034a 0x4ac46d401d803a) (w 0xd1c019c8eb0a22 0x174657803280bb 0x177c01d403391da 0x17ac05f405d89e6)) (q (w 0x144c475805d00bf 0x237a019c03311be 0x23ac1a38caf0a16 0x23b401988dd0a1a) (w 0x212c09589e48067 0x1c8c092405d8a26 0x2562868970810b 0x2be2bf85850735))) (q (q (w 0x21440958511100d 0x20442f289a70a26 0x2ee28889a68163 0x2c44088cdf07e5) (w 0x13a42b380fe824b 0x17a405f415789da 0x20442f280ba82b3 0x56e35b86dc8177)) (q (w 0x4920b1c4b707ad 0x15d422541258032 0x5e60938d7482e3 0x198a0bdc8f717ed) (w 0x6d4178417f8aee 0x60e35885d08303 0x1d4a0cac5d31ed1 0x6444641978376)))) (q (q (q (w 0x66634c89f68033 0x9220ddc6a70489 0x1aac02741d38be6 0x7d60d28d94809f) (w 0x1482110c0d11259 0xf7c14742458d62 0x9e63528a5c8493 0x211213dc6a5109d)) (q (w 0x70458e427d8d4a 0xa3e3508cc6850f 0x7e2152c631160d 0x1a9408a41f986f2) (w 0xabe3568648822b 0x8ea16bc6b11781 0x1ae4052423b8d62 0xb662118426814b))) (q (q (w 0x3432107c669041d 0x72462642f18d4a 0xa4e35682928393 0xada179c6290661) (w 0x73c4d442b78d32 0x7be0f780be839f 0x2fa17cc5e3017d 0xd2405f43318bae)) (q (w 0xb4e16980be866b 0x2fa041c083017d 0x1dc05f407d80fa 0x1ee03d80be80ef) (w 0x2fa0f8c1f1017d 0x92c05f4345868a 0x85e10b80be8497 0x2fa10cc219017d))))) (q (q (q (q (w 0x87405f421f843e 0x20604080be843b 0x2fa123c247017d 0xd2c05f421b8436) (w 0x2fe12680be8693 0x8b2115c22f0455 0x8bc0fe422d845e 0x93611782dc83fb)) (q (w 0xd4a16ec22f0bd9 0x8bc4b3434b845e 0xd4e3568a26845f 0x17e21b0c4bf0b1d) (w 0x1a640f443b58d4a 0x21641bc89a883d3 0x4ac40343bb8b9a 0x17944d340bb8176))) (q (q (w 0x2c440d88110a1a 0xf161e289a6879b 0x274a1ebccb31e75 0x239450243df8a1a) (w 0x21fc41882ae87cf 0xfce24a859887d7 0xf72213c051028d 0x9a21eeca1706f2)) (q (w 0x346c0d342698ae6 0x10f62678567154e 0x1eec231897f0f7e 0x231c7ad8a171102) (w 0x1ac4194443f9eae 0x15dc46d43298752 0x302224c9b10887 0x73a02ac0c500aa)))) (q (q (q (w 0x1a9413940c18c06 0x1a5c1db82f0839f 0x112e3528b8885e3 0x34420e7c1cf13b1) (w 0x8f42888e1f1c12 0x116c218806903b6 0x132c6da8d8707de 0x21643c887471042)) (q (w 0x1a4c4ed898d10c2 0x1aec4eb81e113b2 0xf3400f85cf02b2 0x1a4c3528bcd0252) (w 0x1e9c0ac41db93ae 0x76c4b985cf13b2 0x1f82232c9d70206 0x173c4ec446d8752))) (q (q (w 0x278a236c9d708da 0x26cc06c80c10b5e 0x1d1c4108b6b151e 0x277c35d886110b2) (w 0x78434982e508da 0x112a236c6a513ae 0x36446f8d110cf6 0x3044f185af0856)) (q (w 0x21843a38973121e 0x215c52288591042 0x1a9434989df0d76 0x120e48285111366) (w 0x16144f2848908ca 0x3ad46d28b7d1b66 0x243c6f284cf09d2 0xd42232c90513ae)))))) (q (q (q (q (q (w 0xba4182435199ea 0x87c4ec44bd81ba 0xd3c0dd827f017e 0x360c03d86010c46) (w 0x13a44ae8f4907de 0x1e3c6f28cd51532 0xde445d89e30ace 0x133c48786b906ee)) (q (w 0x14444d9850d138a 0x144c4ef83670b4e 0x9fe0bf88de843f 0x1b7a10fc1d9043d) (w 0x112c13f434f899e 0x1b0c35d8857148a 0x10ec2c289e50d4a 0x304198427f8d2e))) (q (q (w 0x1aec314885913b2 0x10ee34b86a50fde 0x51c65487d118e1 0xb040d189d90e66) (w 0x211c32e88970662 0x12c43b3829d1042 0x218442c885f0926 0x1aec1c183710862)) (q (w 0xe04355847700ae 0x2bcc4b988df01b2 0x20f42c4844f07ee 0x15fc6b0839b0206) (w 0x9fc6cc843b13ca 0x276c487898d0c06 0x14344e2834f0c9a 0x1a5c28985111366)))) (q (q (q (w 0x237c17889d88347 0x161c4f285cb12e6 0x36641e685851b06 0x68c4eb8df912ca) (w 0x14344e2834f0c9a 0x68e28985111366 0xf3213fc57f14e9 0x10c46b0891100ae)) (q (w 0x13b428d8a7508ce 0xa764e284cf09d2 0x3cc0f0854b1175 0xb0629389e30a3e) (w 0xa7402b84a50861 0xb0454c83cd1ac2 0x176c4eb89c5121e 0x276426784e90d4e))) (q (q (w 0x26cc28689c50b9e 0x214214ec5130a22 0x2df2160c7b50a3e 0x35842d282f5122a) (w 0xfdc3758b9110a2 0x133c68d890f07fe 0xd3e3fa8d9685e3 0x2a640d1815913bd)) (q (w 0x27142c2834f121e 0x144428989b30a1a 0x2bcc4978a748703 0xa744ef43ff8902) (w 0x2acc1c08a990346 0xd3c48783f715e6 0x14344e2858507fe 0xa7636d85111366))))) (q (q (q (q (w 0x29d414e8de513c5 0x26cc4e285850afe 0xbda14ec5110a1a 0xe9c2cb415d82ba) (w 0xe0602f89e085ef 0x177c4eb43ff853a 0x112e2c488de8877 0x381c4ec4467874e)) (q (w 0x17944ef82cb0ba6 0xffc14e89e10206 0x364c4ef44bf88ce 0x28b4266c9e30bca) (w 0x13f2277c5df13ae 0x17944ef44fd8d9e 0xccc27e84cc8a0b 0x7cc4eb85a509de))) (q (q (w 0x26ca199c5d30bbe 0x133606c80eb1bc6 0x2f4c0ec8a6b0f89 0x19546a28367063a) (w 0x177c4eb8d9305de 0x1c644f189df0d7a 0xf140be83330e26 0x12fc4b981210252)) (q (w 0x5f614e89e107fe 0x17c6c9870d0809 0x177c4eb871913be 0x17a199ca2d13c6) (w 0xcce19981f309de 0xffe46f80d318fd 0x17c16584670b12 0x25cc35f871913be)))) (q (q (q (w 0xcce2e989d90666 0x290c1cb83630aa9 0x50c09f436394f6 0x1e443a38241097a) (w 0x2e9c413820b040a 0xd8c30081e31b0e 0x7843508d9312b2 0x26342ef89d70b46)) (q (w 0x276432689db121e 0xb2c14e89e10ba6 0x5f4199822f0d7a 0x2784282829d13c2) (w 0x31bc225413f853a 0x276410487871462 0xfec67c43638ba6 0x7b409e81450efa))) (q (q (w 0x824187823f0046 0x119c67c41ed8596 0xd8c11f813d028a 0x27641a389730412) (w 0x17944ef82cb0ba6 0x27840be8333027e 0x161453a413d853a 0x4f402f413f8afe)) (q (w 0x251209ec29d13c2 0x275c06c8eaf0c4e 0x11bc300822f0596 0x296c02f85df1242) (w 0x1b3c3898567135e 0x277c487895916aa 0x364c02f417d8bca 0x120421d85e513be))))))) (q (q (q (q (q (q (w 0x18fc66c430f93c2 0x147c5bd83ef06ce 0xffa199c6030d32 0x294c3888ccf073a) (w 0x7643138333078a 0x25cc10487d917ae 0x27642d186bd068e 0x364c30186990ba6)) (q (w 0x17944ef805f0596 0x1b7c1e2433393c2 0xada1b1c68d04a2 0x257429383630666) (w 0x17c6c985d313b2 0x277c57985df13ae 0x8fa15bc9e10bca 0x16443c48333828a))) (q (q (w 0xd8e16586030b52 0x1ecc1f788210c25 0x1ce419584ed0992 0xc7c3cd82e30d1a) (w 0xcae34c836706da 0x1f143c4833317a5 0x774316832b0b52 0x1f640f18bd703b2)) (q (w 0x25cc16581130412 0x1acc4ed898d068e 0x1a642e989d90b46 0x149c1b143338c06) (w 0x18b460a832b09d6 0x1f645eb81d903ba 0x78c35981130412 0x1a642d186030596)))) (q (q (q (w 0x4c41e18bec83c7 0xccc0f1897305de 0x17c6c982b7008a 0x5f418785df13ae) (w 0x141c4d985e513be 0x1acc4ed890f131a 0x174c4ec813d138a 0x2f4a09ec29d13c2)) (q (w 0x1a9c1dd417d8f8a 0xa7654c8d6083c7 0xfdc274856b0861 0x133c2bf8a751bca) (w 0x169426c42b78b0a 0x36941288d03082e 0x2ce454c8b23059a 0x243c52882b70832))) (q (q (w 0x9fa15bc585099e 0x275a13fc58507ee 0x1064076430f9bf2 0x2762195c2c101db) (w 0x21642e683310d4e 0xefa199c60303f2 0x104433a866f15d2 0xccc4eb8df90a4e)) (q (w 0xddc071815913be 0x278434b813d1176 0x379409f433380be 0xcce19989e3027f) (w 0xadc03d827f0581 0xcaa199c13d0666 0x358a13fc2b704fe 0x37244f140318062))))) (q (q (q (q (w 0x176c2938da513be 0x78c4f042b79bf2 0x277c2e789d90bca 0x1f1409f89e317a6) (w 0xadc4eb8a0f1556 0xccc13f80e306ee 0x4f445d81ad0b0a 0x17c53c89d6827f)) (q (w 0x78e2f289df0bbe 0x36941ac831308dd 0xb2c67c839d091e 0x25cc1a48113035a) (w 0x243c0508a2d0e26 0x277c2e989d9138a 0x77453040a18bca 0x29ac3858a0b0d8a))) (q (q (w 0xb2c34c86030146 0x1f2442387c51466 0x28e1bf81ad17a6 0x2844f1898d0876) (w 0x277c09e88bb03c6 0x27842e989d90bca 0x17c09f89c50a1a 0x4fc4e2850d13c2)) (q (w 0x275c051805e8143 0x27644c685df16aa 0x4fe2f289df0ba6 0xd641d38ecd18dd) (w 0x6b42c4858511be 0x1e2c0f641e39176 0x2f4c47e80a30f8e 0x278c34d853d06fe)))) (q (q (q (w 0x25cc165820903c6 0x6b409f83470692 0x276c4c685e513be 0x141c4e2813d1176) (w 0x14444f085d313b2 0x65209fc0a11366 0x275c61481e11d4a 0x278c2c285df06b2)) (q (w 0xddc4d982cb132e 0x179402f89df1176 0x78e6c98202832b 0x398c45d81ad0329) (w 0x27844e2813f1366 0x2844d985110a0e 0x2afc46f40a1827a 0x9b467a413d82fe))) (q (q (w 0x11343ed87590012 0x634026814d0296 0x20bc3bc8d09031e 0x1ee4410863516ea) (w 0x1cc41938be30f6e 0x237c1db810b033a 0x27144ed898d02fe 0x13610486930b46)) (q (w 0x1eec5228cff1941 0x4fe1db886110ae 0x1aec3348b651955 0x4fe1db810b027e) (w 0x37944f1869104e5 0x1ab409f88df02fe 0x2794314850d138a 0xbc416041958142)))))) (q (q (q (q (q (w 0x335c79c836083db 0xb04274896900ae 0x105c53b84cf0142 0x1eec522823a8407) (w 0x237c2e6886110ae 0xfdc1fe817f13ae 0x2784352864d0406 0x40c05089e50ba6)) (q (w 0x76c6d9420394ee 0x243c53a8b7d094a 0x9ea0edc0a113ca 0x22ec4eb82738c06) (w 0x279420b81a30b96 0x27940e789df0142 0x73e34b89df0142 0x11dc3a3821f0609))) (q (q (w 0x25cc43082e508da 0xff44eb82f10b9a 0x73c4f1864f1d6a 0x2844f286970d4a) (w 0x36620e7c4451366 0x22ea10fc1a30826 0x1a74293821f0822 0x2844f286a513be)) (q (w 0x68c20b89d8843f 0x9ec3f788bb0c52 0x87c6fc89d70c06 0x68e4ef80a113ca) (w 0xbc441e80810861 0x291411d89730906 0x1aec43088570f76 0x2794352869713ae)))) (q (q (q (w 0x10c210fc1030142 0x378c1fe85670062 0x237c244821f1bf2 0xc626785871b66) (w 0x87e5658a451185 0xf1211dc37f0555 0x2c7a13dce871b06 0x353201ec0fd007a)) (q (w 0x49c202821f073a 0x1f0a10fc347003a 0xc4213fc3d9187e 0x101472a86550de2) (w 0x87c5d0827f073a 0x277c17982cb11be 0xd1c02f85e50e56 0x2844f2801d03e6))) (q (q (w 0x1412155c5d313b2 0x276405089e51aca 0xaac4b9843b0ba6 0x143402642b780be) (w 0x275c0ac80a113ca 0x22ec0ca89df0bb6 0x26cc28689c51bca 0x13615b89e10a22)) (q (w 0x133c68d82cd03d9 0x80c2e789de832b 0x6544b9804d13b2 0x14444d9850d138a) (w 0x2b12026c2b713c2 0x1344f1869106fe 0xea435288bb03fe 0x14344e2819512e6))))) (q (q (q (q (w 0xadc4f085111366 0x278a026c0a113ca 0x12045798bb1027a 0x133c0ca8973009a) (w 0x144428689b3138a 0x2844f282b713c2 0x277c103805e809b 0x276405089e50bca)) (q (w 0x5fa09ec9e10ba6 0x34c23989e31bca 0x13405089e50276 0x4ee09e85111366) (w 0x5fc46f810b1a5d 0x2844f286b11bca 0x14444d9804d0d2e 0xde456241ed827a))) (q (q (w 0x1a5c09d81ed13c6 0x279435883a9027a 0x56209dc04d0142 0x68c2ed89d70776) (w 0x279428886a51366 0x275a09ec04d0142 0x177c3e2805f0182 0x1f8c2f289df049e)) (q (w 0x27944ed84dd0a2a 0x278402684f30142 0x10ea060c9e3027a 0x276c4c689df03c6) (w 0x276402689e30d3a 0x3044d985e50ba6 0x3064f1813d13c2 0x176c0ed82f11d69)))) (q (q (q (w 0x14444d984cf1bca 0x25cc02685e513c2 0x1ff453a41db8276 0xbc475a81ed96fa) (w 0x7b2101c90f1bca 0x49c15841ed921e 0x38441ec88df073a 0x213442087cd1596)) (q (w 0x12c444b82cf0cb6 0x279431486ad0926 0x168c0ed89df0142 0x14444f085d313b2) (w 0x25cc06082031366 0x3d1a15bc9d70276 0x15a4448887d0d7a 0x804415882f024e))) (q (q (w 0x20a454988df1176 0x101c17982cb14f2 0x3ac15b843100be 0x279431486ad009a) (w 0x27842e989d90142 0x25cc10189b30a22 0x76c4ef89d70276 0x2ad454942b78182)) (q (w 0x10c402f84071a22 0x34443d487fe864f 0x135417183270926 0x13407582b703da) (w 0x2844f286290b4a 0x277c4eb85d313b2 0x14444f0805f03b6 0x25cc06082031366)))))))) (q (q (q (q (q (q (q (w 0x2ffc70f41ed8276 0xfbc48c8281104e 0x17c165882903da 0x27643568629051e) (w 0x144407589e10ba6 0x26344eb82031366 0x13405089e513b6 0x76c4ef813b12e6)) (q (w 0x2aec38041ed8182 0x7b62ef81ec8407 0x37945be803114e9 0x278428881cf1366) (w 0x243c06081db03da 0x4f401c4031809a 0xc4069813b12e6 0x2aac7708c3e8073))) (q (q (w 0x82c12087890f0e 0x18a4356882903c2 0x277c02f843b0596 0x2844f289db131a) (w 0xc40a08145009a 0xe44f085d313b2 0xc601c89e10bca 0x143401cc5e513c1)) (q (w 0x281a060c031138a 0x1e1c4d18a4506ce 0x50c140413b8f12 0x33d41208e1f07ea) (w 0x181439987d10276 0x1c2410285670c02 0x20a452789e31176 0x364c53c81e1051e)))) (q (q (q (w 0x1344ed898d0d42 0x2844f286290d5e 0x17c06089df0596 0x174c4ec85071366) (w 0xc44e2850d13c2 0x271428689e10876 0x3e41e240318062 0x5fa026c7710f1e)) (q (w 0x25ca060cd7707ee 0x92c69a812710d2 0x278c39586c30d7e 0x2794314864d0062) (w 0x3e62e989d90142 0x193407c85870ac5 0x10a2060c0c1099e 0x30428240f9806a))) (q (q (w 0x35dc0668ce68183 0x3582066c4cf1752 0x1344f1413b884a 0x1ae437283991176) (w 0xebc2e989d90d5a 0x34c08189e511be 0x33409d812112e6 0x3b442880a10182)) (q (w 0x2cb2069c03101f2 0x16943dd868f1102 0x34c02f82cd1b8e 0x4ec09080d512e6) (w 0x30446f83af019a 0x1ab407c80ed10a2 0x2844f285d313b2 0xb02060c4cf0062))))) (q (q (q (q (w 0x36f2066c031085a 0xb941d48883026e 0x22ec3c789e281a7 0x604069837906ee) (w 0xff4428846d0106 0x27943528031006a 0x278406686970142 0x266445d40358182)) (q (w 0x3561bc837713c6 0xd406a85d501a5 0x1a9426780cd0d2e 0x2844f280c113c2) (w 0xeec23289e2806b 0x279435289d705e2 0x3364b981950142 0x278c41e8db30ac5))) (q (q (w 0x176c6fc81a301f2 0x34e0ca84cf0062 0xe7419e82470685 0x60409082f5158a) (w 0x354040808310a2 0x1a5c06982f1019a 0xc401a8973032a 0x3044f086a5099e)) (q (w 0x4b201ac0a113ca 0x1e410488970302 0x360c4b983a900f6 0x15c20f805b13b2) (w 0x2844f284cf006a 0x141201ac03100d2 0xd0c1ce87070c52 0x276402c80a113ca)))) (q (q (q (w 0x140c34681810ba6 0x16c02b851113c2 0x1ec03c88970592 0x16e01880351366) (w 0x82459085430f85 0x604164805b12e6 0x1ec03c89d9112e 0x279428889e10ba6)) (q (w 0xc401a89b30142 0xcf4156822c80b7 0x20617a812114c6 0x214426b81211a69) (w 0xe202dc05b0062 0xe601a89b30a22 0xacc3c48aab0979 0x293c414828f0482))) (q (q (w 0x18a42ef89d703c2 0x225c164803913be 0x1a8c02d801f00fe 0x1a44ed898d0556) (w 0x174c4ec86ad0062 0xd44d9851113c2 0x8fa00fc0a113ca 0x141401cc2cb095a)) (q (w 0x7c4b983a90412 0xc403485d313b2 0x14444f080a113ca 0x278402f80351366) (w 0x7e01a89b30a22 0x16e45d8a790875 0x7c4e2850d13c2 0x1f144d1843a8183)))))) (q (q (q (q (q (w 0x278428389b31ec2 0x33600f89c50a1a 0x8140f0849b0be1 0x72412086590ffe) (w 0x2b2c522878b108e 0xb2c3e187c70f92 0x3abc4eb40d38c52 0x55c30080d907fa)) (q (w 0x3b443468dab154e 0x34c1ec839d1e3a 0x3341b3837506d2 0x225c0c08bb511be) (w 0xf1402b805900f2 0x1a4060878f0ace 0x277c31482cb0062 0x278c28389b30bca))) (q (q (w 0x174c4ec80a113ca 0x7c4e2850d13c2 0x16466a805a80b3 0x141c4d985e513be) (w 0x7c4e2850d13c2 0x176c4ef405993c6 0x8243f0803913ae 0x279402c89730752)) (q (w 0x276401880690142 0x271428689e10ba6 0x10347714059803e 0x342431a8ded028e) (w 0x168c68f88bb03fe 0x176c38f89d71242 0x277c41787650f86 0xe43db87b91462)))) (q (q (q (w 0xea40898209064a 0x278c02c82ab12e6 0x2844f289db131a 0x141c4d9803100d2) (w 0x14344f085d313b2 0x2e8a01cc01f138a 0x44c10483250f76 0x276405089e50752)) (q (w 0x271428689e10ba6 0xf5202cc039003e 0xbd45c08f1d03fe 0x80403c807f10a2) (w 0x1e247b0823d112e 0x1a40f089a90f8a 0x237c28389b30062 0x25cc15583791c6e))) (q (q (w 0x271428689e100b2 0x2844f28039003e 0x271428689e10876 0x14341c04031803e) (w 0xc6018801f138a 0x300a01cc3711dcd 0x8e202cc07103be 0x2f54185405b8412)) (q (w 0x7942d640a18d5a 0x2f24060c69d0c1e 0x33634e83830c1e 0x3e00780150249) (w 0x186c146846b0cc9 0x5c00d80ba802b 0x2ee2ae854d0022 0x192c77f824d0cc9))))) (q (q (q (q (w 0x240c2e482fe81a7 0x784419882b0e8e 0x6c00b83cc81ab 0x186c33240118022) (w 0x15ec00840178966 0x42076c5710037 0x2f7c07cc5790ade 0x4b60f78ab8824b)) (q (w 0xd1410d81290395 0xd141c9812c8277 0x1c5c75b8170825b 0x2b41cd413d8d9e) (w 0x2b602a80c30126 0x2b425a84a90735 0x50e30b80108283 0x155a0a2c2cf1d29))) (q (q (w 0x55e42d85750a22 0x2fa0bfc6cf15ad 0x25da0c0c339054e 0x30b20cac6a70d56) (w 0x187455041a38a02 0x72e73d849e8393 0x73e07b8c21063d 0x5c20bfc71702fd)) (q (w 0x7d20edc71717c2 0x745e941e58596 0x21843e6835f06fa 0x7fe6f280ae83db) (w 0x1de03b807d1021 0x4ac01ac5130069 0x2df211cc15700fb 0xd3c2bf8a991566)))) (q (q (q (w 0x270a11ec00f0b0a 0x2d2c0e342479ca6 0x3aca125c5f70be6 0x1a5c1d48041009e) (w 0x1063dd81830d56 0x46a0c1c2e718b1 0x1d1c777405180a2 0x13fc31d424d8f9a)) (q (w 0xa9e0ff8a18851b 0xaae0ac850f137e 0x2d5c1d481030d01 0x28dc54c897f0d82) (w 0x11c66a843d1bfa 0xab6396800f099e 0x26fc0ac82ab0dfa 0x17c28785950a4e))) (q (q (w 0x3d5c64c88ea8557 0xa361468a19056f 0x231c15b82a7118e 0xaac4638533137e) (w 0x296c2bf8142854f 0x188465a41438b0a 0x299c38980af069a 0x220a155c5d314b6)) (q (w 0xade1bb8e790cd2 0xaaa153c05f054d 0x169411041438286 0x37946fc82218022) (w 0x133c6b180ff1b66 0x133c54f8d910557 0xb360858b8a8583 0x15fc0d38af31315))))))) (q (q (q (q (q (q (w 0x2864171cd1d0b0a 0x231c29889bf0a4e 0xbc61538a170a72 0xea435886530451) (w 0x346c5c083c4864f 0x23ac6cb832712fe 0x231c29382f11eb6 0x14c44df84cf0a72)) (q (w 0x25fa178c2a7142e 0x2bcc5e780d905ee 0x8f42bf898b1ac2 0x54c0d58a190b0a) (w 0x286464289fa82a7 0x23ac65c858914ee 0x7dc6cb89ef02a6 0x26fc46382f11422))) (q (q (w 0x14c429c83790d3a 0xa9e1538527142e 0xe7c163802911cd 0xf6c5db8b17170e) (w 0x1f343dd87470452 0xa6172869d06f2 0x2c2153c05f054d 0x22c446a80f31562)) (q (w 0x2e0414e40b1899e 0x28644fd8eab12fe 0x284465c82e314ee 0x27bc0a98d9311d6) (w 0x26fc46381f71b2e 0x3c34e83790db6 0x784783891882a7 0xbc62f280ae853b)))) (q (q (q (w 0x260c0798d1b0799 0xde47ad82f71196 0x3ce06c84cf0d3a 0x24641758875194d) (w 0x238c46b88e10d86 0x1604008432791de 0x3cc193832b8b0e 0x37e41f783f705e2)) (q (w 0x133c6bb8a9f1b22 0x364c56f40f38ba6 0xcce2ef89b4864f 0x3ce0db80f3064e) (w 0xc9e43d882d0561 0x14d429480f302a5 0x149c15385310a72 0xb9431b8f0081e7))) (q (q (w 0x27bc06c897f0206 0x11c54f843d14ee 0xa9c2938c931432 0x27ec46380f3142e) (w 0x168c1f7883482a7 0x27bc06c897f09d2 0x54c0238a9f087a 0x133c1538527118e)) (q (w 0x29da0a9c0f3142e 0x5942678a9f0cae 0x13a41f7829c8673 0xce44fd804713de) (w 0x133c0a9837701c6 0x54e3df82a70a4e 0x2aac4238c2309bd 0xce616587c50f92))))) (q (q (q (q (w 0x1ffa1afc5cb13dd 0x1f2419c88470c56 0x1c4c75b80ae8673 0x12644bb40af8d9e) (w 0x174c0598d1b036e 0x6cc5b84361899e 0x27fc1b088bf06ee 0x37e40ff83ef13ce)) (q (w 0x174c4fc82cb1aee 0xd8428780fa86c3 0x3cc4fe82a70a4e 0x54c2f281530ba6) (w 0x1a842c98d8686c7 0xd9c4da81ab03c2 0x299c05786011a76 0x6ae4de89c314b6))) (q (q (w 0x293c14782b31051 0xdc631486ad0596 0x160475e85870021 0x5140e6884c8703) (w 0x26d41c0889300e6 0x6dc07380dd06e2 0x6ac314851d11b6 0x26f416589851372)) (q (w 0x27046a380d9153e 0xa9c29380d9153e 0x7361b1815301e6 0xbc44c08e0b1435) (w 0x37e41fb8d1b13e2 0x133c6bb8a9f0daa 0xbc650989c10596 0x1b3c38980af146d)))) (q (q (q (w 0xb9414040af899e 0x346c4f989830503 0x1b541f780af1bf2 0x6ac2678d77153e) (w 0x147468d80b0815f 0x2c626782cb00b6 0x346c4f6828112f9 0x1b541f780b11bf2)) (q (w 0x133c6bb8a9f1b22 0x149c17880af02ca 0x2d5c203818a8163 0xd9c30086f90d82) (w 0xb2c2938aed1d5e 0x77c23080888357 0x93c79b80b90ea2 0x1f343c88757049a))) (q (q (w 0x1cc24e8145109a 0x6ac4da83811126 0x25bc46d8127036e 0x2fd4165805b0ff2) (w 0x2bc05889b9137a 0x174c293816505e2 0x2bb41fe89f08113 0x232449b8d770366)) (q (w 0x2242938a131382 0x2bb41fe89f2815f 0x28541bb81b31aee 0x2c629388cb048e) (w 0x149c05cc5d30581 0x17bc710875a828b 0x291455584950806 0x2bb43e187c50672)))))) (q (q (q (q (q (w 0x14ac1bb81b307b6 0x2fd445b82cb0a6e 0x5144dc8985137a 0x2bc0a180b10d5a) (w 0xa9c29381cd0112 0xd8c0a985d301e6 0x2260a985e50a1e 0x26d2057c209164d)) (q (w 0x2d44ec40b18256 0x516095803081e7 0x2bfc12741538666 0x15d40da8f371386) (w 0x26cc3908c371126 0x7840a289b9137a 0x1f942f2805f02a6 0x59404486db0a8a))) (q (q (w 0x6ae5998c9482a7 0xde44ec829d061d 0x35dc2e9812b07de 0x6aa0e6ca9f01b2) (w 0x23a20d5c69d06f2 0x2ccc47141df9666 0xde40d581df190a 0x73402f41df8d3a)) (q (w 0x138c22441cd92b2 0x93e1bc84f3048f 0x26cc12785751385 0x17940e680fb137a) (w 0x224293815312b2 0x306c1848bb882a7 0x93e044801e839b 0x27b40f088911b71)))) (q (q (q (w 0x227c64080730bbe 0xa063908c47183a 0x1c1c1d785df11c1 0x1c1a153c629171a) (w 0x66c699883d1452 0x58c5f08601012e 0x78441487090402 0x18a42b982a70022)) (q (w 0x15dc2b686a30d5a 0x8bc3908c47183a 0x3a8a04bc281195e 0x22443c442a78aea) (w 0x15d445280eb1e6e 0xa0404b82a703c2 0x17c04bc721188e 0x149c07985e5049e))) (q (q (w 0xa9e0a985d30112 0x4e2e980130101 0xf52040c0eb0355 0x29c444241ab8e52) (w 0x2cec33a81aa8583 0x2040f082c1075e 0x2061bc86a30d86 0x3ac160c4e10539)) (q (w 0x66c04089ff13e6 0x33442ba82a90b42 0x1c942b680110966 0x149c27985d90ae6) (w 0x3502040c3790ba6 0x77a178c7c30cea 0x174c27985df01d6 0x19d470b41df8aee))))) (q (q (q (q (w 0x247461183030bba 0x1f0c3e28acb1556 0x69416583db00b2 0x23bc50a89ad141a) (w 0xde42ba80eb0d46 0x364c4f343098aee 0x77c18489f90bbe 0x14ec29685d30102)) (q (w 0x54c04482a712b2 0x29141a94081849e 0x23a41d78ca50f86 0xf3c0f141df86f2) (w 0x235c470880f14aa 0x18941bc86a309c6 0x3260ef80c9038e 0xebc65282f10541))) (q (q (w 0x15dc06488e3034a 0x13041bc85d309e6 0x27fc0f189f28193 0x23bc50681a50c4a) (w 0x15dc2ba8a15135a 0x1a8c2e984c10192 0xa9c4ac824f0102 0x34fa040c08902a6)) (q (w 0x2f4c3e18449148a 0x270c27985e5137a 0x22dc0d683770286 0xadc4b740c98172) (w 0x324260833517ea 0x22dc65781ad1a8e 0x2e44e180fb1366 0x2e62e989590286)))) (q (q (q (w 0x36cc6fc83f70441 0x2a7c6c88d6301fe 0x3262e984cf1aee 0x270c22486ad171d) (w 0x283c3d28575148a 0x54e27985d9136a 0x26f42ba82471385 0x54e1bc84f302a6)) (q (w 0x49c31288091369 0x138c4b788db066a 0x26f42ba89c31592 0x22dc6a381530982) (w 0x2e41bc80fb1366 0x9dc00b40b98192 0x34c36982650c96 0x12cc0428ad51852))) (q (q (w 0x174c2b980110c2e 0x3c2b687210286 0x177c16089ec802f 0x174c4fc88c506ee) (w 0x5e2938017169a 0x229c53c85df1929 0x13cc3148707075e 0xddc76240d38596)) (q (w 0x34c47188bf075e 0x5c16586a30ba6 0x5e2bb80bd169a 0x27fc1bb82c11d45) (w 0x25640a180171196 0x7c5a685d30a4e 0x138c2bb88a6802f 0x22fc1bc85e5118a))))))))) (q (q (q (q (q (q (q (q (w 0x14f4465853d0ba6 0x17c00f8575002e 0x20404485270172 0x278409589be802f) (w 0x27ba00fc0170112 0x11e453981e107f2 0x1b1c45081770592 0x185c2598cd106ce)) (q (w 0xfa44c583af155e 0x15dc2b6857311d6 0x2060ac872301d6 0x27ec1af8b731a21) (w 0x1f145228aab1a7e 0x23ac1d78e110f86 0x284416580eb0aee 0x2244f0801f0102))) (q (q (w 0x25aa05cc0170a4e 0xb3c48488a10382 0x9a438381630572 0xebc4f080bd8ada) (w 0x50e19889fa81a7 0x23ac1f480d30c52 0x7c0408a110aee 0x5c293808913c2)) (q (w 0x22c1e240b98172 0x1dc0e08c9b0282 0x31404980108117 0x1dc0e08e690116) (w 0x2242bb89e080ef 0x173c4fd408b802e 0x9c4069cbd5018b 0x29145558c3905fe)))) (q (q (q (w 0xa843e187c50cea 0xebc4ad8ca50306 0x269404588eb07d2 0x14b41bc80eb0d46) (w 0x2e450b801f0a76 0x6f41d2408b802e 0x22c393808913c2 0x50637e80170172)) (q (w 0xa9433a8a451871 0x32940c182a10f86 0x23ac1f483af12b6 0x14b40458a110282) (w 0x269405c8a1706f2 0x5c00f80eb0d46 0x22e2ba8a18803f 0x5c04489e1003e))) (q (q (w 0x285c34e83dc803f 0x2ccc3338f548173 0x28644758141875e 0xbc1bb85750aee) (w 0x7c0a9c8c701c6 0x5e00b808913c2 0x7e35686290a2d 0x282044c3831ae5)) (q (w 0x2e441554177948a 0x133c54f84e91b22 0x18c464741df801e 0x1ad464e81d483c7) (w 0xfcc0a7879283ab 0xfd42c487d111d6 0x2b740b68ca908ba 0x21c43b988231032))))) (q (q (q (q (w 0x19140f3887310da 0x1b6430183071432 0x5c4fd804713de 0x38c0d789a5140a) (w 0x42110c38509ba 0x42123c5650aa6 0xb8c2c2857f0aca 0x7fc1568a18849f)) (q (w 0xa40a142658ace 0x285c301880310e6 0x5c02389ef04ca 0x28440db89a5140a) (w 0x88450b402993c2 0x34a2138c3311932 0x23aa150c3790d3a 0x882138cf5704e2))) (q (q (w 0x28640ff8a170662 0x2ea2110ca1104e2 0xcc44fd8a5707de 0x285c4bf8d1b0daa) (w 0x88446382650052 0x27bc26780171422 0x5644f087bf008e 0x118c64b88ea8053)) (q (w 0xb9468887a51462 0x2f3a110c04713de 0x158c5be8db3088e 0x8844bf81df0aa2) (w 0x285c0ff8de51432 0x38c02389ef133a 0x133c5088029118e 0x36411041df801e)))) (q (q (q (w 0x3794553897f1432 0x886267843d03fe 0x8844f78d93142d 0xa40ef8a11008e) (w 0xa340efc9e10f7e 0x552110c8c713c2 0x21c00180710312 0x2eac63587510eda)) (q (w 0x1b9c36287411af2 0x5b40b78cb10c8a 0x1d7c3a3874510e6 0x23044248b830f8a) (w 0x7841108a17070a 0x38c02389ef0d42 0x281400b88c7035e 0xf320aac02913c2))) (q (q (w 0x2e0468d8587069e 0x326450b4189899e 0x5c0c4897f0542 0x2dcc536897e8443) (w 0xebc50b843f087a 0x286411088eb1eb6 0x6dc023824f13de 0x5540ef802913c2)) (q (w 0x8847ad88ea8053 0x93c5538a19142e 0x55401480d9036e 0x1efc0ef89e1099e) (w 0x15b4008402993c2 0x3c1c541558ae6 0x8860078ab683bf 0x2d9a127c00f0719)))))) (q (q (q (q (q (w 0x3c48f4265801e 0xa360078bec84e3 0x363a150c00f16f9 0x3c5f242a5801e) (w 0xaae0078e48854f 0x32ea156c00f1795 0x3c67042b7801e 0x9de00782768583)) (q (w 0x10aa0d4c00f0351 0x3c16c42e3801e 0xbc60078a9885b3 0x60213dc00f04f5) (w 0x1cc3f5400f801e 0x2f540138e0c8303 0xc1e48c85a30d5a 0x4f2184c57711d5))) (q (q (w 0x3ac0a0413d89e6 0x54e0a980288283 0xcc44fd86290179 0xfa41d781530052) (w 0x15d450c857711d6 0x2f60ac8a110052 0x306c10288f109c9 0x172c4fd840108e2)) (q (w 0x308c52285a70596 0x1f2455587f7108e 0x38440c187c30f8a 0x15dc47583e9075e) (w 0x5c36d813d1432 0x4ac4df80eb0d46 0x284416581530052 0x15dc1f4413d817a)))) (q (q (q (w 0x5c50b83791b92 0xa409589bf01d6 0x2d1a0c1ca11017a 0x19d433d806d1cae) (w 0x118c6888b630482 0x28c45228aab0f16 0xdd43e187c50f8e 0xebc17981411c22)) (q (w 0x15dc52788eb07d2 0x15d44f78a1903c2 0x28441658183027a 0x4ac4df80eb140a) (w 0x20205ec0bd0052 0x286409589bf0ac2 0xa40a980bd0aea 0x1f3465283088103))) (q (q (w 0x285c1bc8c2b10e6 0x1a8c2ba8a190102 0x5c014812b137e 0x5340a583068053) (w 0x5b40b78275029e 0x2b2c0cf87451b0e 0x1e943d587ad07e2 0x1a8c07782ff053a)) (q (w 0x13dc615408183c2 0x2f634e81b706f2 0x115c33e86950be1 0x368c61187ff0cb2) (w 0x2aac42385ef02de 0x1f245658a450ede 0x6b45e987c30f8a 0x3ac356862906ee))))) (q (q (q (q (w 0x158404b40ef8596 0x23147ab88e8827b 0x2cc2b180c88283 0x3262678ab10b0e) (w 0x25720a9c05f0051 0x6dc24c416f9b32 0x27b20c1c05b13ce 0x60c13ac9f90fc2)) (q (w 0x24a46ce41838752 0x1ad43038b6310d6 0x27cc60781510412 0xc1e17289ff142a) (w 0x364c01041838306 0x16c4ec89e7195e 0xea40c182750ba6 0xc8c11785df060e))) (q (q (w 0x324250405b8ba6 0xb2c4c0851d11aa 0x174c4be8977017a 0x9d65228bb88307) (w 0x1f3440c866d0b69 0x1b2415888331062 0xe7431486ad0cee 0xd82158c2cb04fe)) (q (w 0x27f445f88130ace 0x174c4f380bd14f2 0x238406489f0860f 0x2cc453430f936a) (w 0x62446440b38192 0x133c68d80b311da 0xe7419386fe8167 0x236c09387070562)))) (q (q (q (w 0x29e42d180b3130a 0x2f40db850f061e 0xb2c28e86290d5a 0x13cc0e385df060e) (w 0x502059c05b0306 0x133c68d82e3009a 0x23a40c488c4817b 0x2f45098f5b102e)) (q (w 0x177c4f681e1190e 0x16c00b81830166 0x132059c02902a6 0x232c6ab84cf1a36) (w 0x27cc6c98a791436 0x2cc50a89830bbe 0x136014815300b6 0x3244ec82f311bd))) (q (q (w 0x22fa059c5d30256 0x27644f380b514f2 0x22f46db8096816b 0x5c4eb89b501de) (w 0xa42e980b50db6 0x35bc63387fe812f 0x18a4356882b1086 0x2fcc28a40bd8b46)) (q (w 0x208425e83e306e2 0x1f6c40280bd1556 0xa3c41482050eb2 0x78435085a3149e) (w 0x2d43568629012e 0x16c0e385d30166 0x1342ef82cb09e6 0x219a04bc02902a6))))))) (q (q (q (q (q (q (w 0x1b0c4f38c2b04ea 0x256434e8d9306f2 0x174c00b85df012e 0x25e026802902a6) (w 0xa02040c3770101 0x69404088c50ac2 0x174c4fc857711d2 0x20609589bd1342)) (q (w 0x25641bc86c315d5 0x177c4f681e10102 0x4ac4de86a31902 0x71c00b809713be) (w 0x13cc014815300b6 0x4f40144081809a 0x181c0a582b2812f 0x1d145b18d8702da))) (q (q (w 0x1eb41d08b75033e 0x283c02c8a730f56 0x66c04b88cb06ee 0x1c842bb809b11de) (w 0x27cc0f08d9312b2 0x270c35180eb0bbe 0x28544f282cb0256 0x13404089ff135a)) (q (w 0x5c279805b038e 0x1360a980290ba6 0x1ad40a88d0119a5 0x27f44f882e50412) (w 0x270202dc5d31302 0x26044fe89f10132 0x2a7c6cc88bc8103 0x364c6e480d901c6)))) (q (q (q (w 0x354015409786f2 0x25f44f687e106ae 0x16c1bc809713f2 0x1bf42e98585099e) (w 0x364c6ac402b945a 0x28b40158c870102 0x177c0db85d3045e 0x29e40b788c88057)) (q (w 0x21a02dca1313e2 0x19ec56e8301004e 0x2e0c14e8aeb0e8a 0x78434e81b701c6) (w 0xde41e387c50372 0x231411e86e0804f 0x8a4696874f004e 0x23a41ab83c70f8a))) (q (q (w 0xde404b89f913da 0x7fc2c48d1b00b6 0x6dc2e98585099e 0x9e2798323038e) (w 0x130c3c584cb136d 0x1f143e381e10a1e 0x6dc2e98bd31ab2 0xd64227836715be)) (q (w 0x9c2bf85850022 0x321a02dc5df0056 0xac013805b1472 0x15d401840278bbe) (w 0x5c0a9804d004e 0x15dc47140178052 0x5a015c9d9004f 0x375a00bc0290bca))))) (q (q (q (q (w 0x151c406845f08b2 0x11642298dd68053 0x1b0c204818a809b 0x2063cc854080b7) (w 0x3a9a026c45f0099 0x2040d9837701c6 0x1a8402680290f3e 0x5ac3e787f08053)) (q (w 0x388c1e981b5093e 0xeb415f82970522 0x211c1738c110f02 0x10343e687a1105a) (w 0x220443c887b10fa 0x1b2428c8f290316 0xa3c2838cbf0052 0x18a435085a3009a))) (q (q (w 0x142c3f285408103 0x20bc365887d04c2 0x10d420487150316 0x9412040878a0e) (w 0x82c3c888210882 0x3ca4414888110f2 0xa416581e10d92 0xa3c02680870102)) (q (w 0x11c4f786a10b46 0x31c6b489fb0c52 0x28144d28a170a0e 0x286400b89d1154a) (w 0x142c4f589e0804b 0x21cc3e681011142 0x149c0fb89ef195a 0xde471b88eb0db6)))) (q (q (q (w 0xa600b89d11432 0xa44df80170b89 0x284401286db0e4e 0x1c1c0f08e84804b) (w 0x6d4167870917ae 0x18a414785a30d42 0x2ed408c89528053 0x23ac1f483af05e6)) (q (w 0x1c543ad404d9cd6 0x1f0c1d683a31596 0x2060da8101181a 0x20b4108840d1525) (w 0x2ebc43d82cb057e 0x17ec24f8d3712a6 0x1e543cf87850fe2 0xc0a043c6290fce))) (q (q (w 0x19e43a384f9026e 0x62c41988010cf6 0x21c204871507d6 0x2a9450289a50102) (w 0x142c314828f0d42 0x11c4f78a1909ea 0x274406389fb1ad2 0x389469f4081802e)) (q (w 0x2042278e6b11d6 0xc450c80c713f6 0x20600b89d10a16 0x1e7c50f847b1db1) (w 0x6d40148c690c02 0x27bc5528a05134a 0x28646b48369008e 0x39aa014c01713a2)))))) (q (q (q (q (q (w 0x10245df88eb032e 0x269401488a1010e 0x11c4f7828f140a 0x35a41bb88c70c52) (w 0x11400b89d11432 0xa4227804c8053 0xddc463895d008a 0xc42ac808106d2)) (q (w 0x27bc147850b09ea 0x18a46b48a05008e 0x274450b80c713f6 0xa650c8a11002e) (w 0x130c3c083ad1ca1 0x3d247888a1e809b 0x39042b3860107de 0xddc17d88c71b0e))) (q (q (w 0x1034173804d06ce 0xa3c0c58c110f42 0x11c4f786a10b46 0x21ec3e68821105a) (w 0x3ca465f888110f2 0xa421986c9098e 0x31c6b489fb0c52 0x28445028a170a0e)) (q (w 0x5c4e88aa51432 0x6fc5ef8e6a8053 0x5c4e8850b13c2 0x4044508507137e) (w 0x292443988eb0f9a 0x1a741bc8c2b0e4e 0x286401280290db6 0x96508801713a2)))) (q (q (q (w 0xe3a014c017092d 0x285c1bc804d913a 0x2b4c1b3804c8103 0x25fc040801713a2) (w 0x278400b802513a2 0x5d4548404d8052 0x39f41a681c917f2 0x2b4c2ac89af0442)) (q (w 0x274406386cf0e2e 0x13401489e1002e 0x1dc4504081804a 0x1de50882b9059e) (w 0x17040f3840d00e9 0x27ec14a85a30976 0x1d343c28aef0662 0x51c1d582c70f2e))) (q (q (w 0x43467783d507b6 0x20ac2be88eb07d2 0x47c0fc87c50ebe 0x27bc06c8d930c06) (w 0x1a741bc80471bf6 0x1341918081142e 0x9450889d1140a 0x95401489e1002e)) (q (w 0x2cca012c01713a2 0x27bc50c88eb0d42 0x3b942ed8e7d1cd6 0xddc01280171ad2) (w 0xa44f088c701c6 0x1d6c20584f8808f 0x14306852f0222 0x28bc3e5866b102a))))) (q (q (q (q (w 0x1d9455581f906b6 0x38c1bb875f0eba 0x14fc29780d2809b 0x21cc1858c2b0332) (w 0x26943d28747148a 0x2a9401285db13de 0xe8c361801713a2 0x285c34e8a191d42)) (q (w 0x38c1bb802f008e 0xcb45d54075918e 0x1ac02582d109f2 0x1ccc08887a3028e) (w 0x19ac5458a0f000a 0xeb41d1804d00ea 0x269450c8aa51d42 0xddc017864d140a))) (q (q (w 0x285c34e88c701c6 0x27442ed89ef008e 0x1082002c025002e 0x51c0348bbb0b9e) (w 0x64c50787ad0eca 0xfdc151810d02b2 0x15f473e88eb0386 0x27bc002871d024a)) (q (w 0x278428389bf0bb6 0x231c01780e30052 0x16012801713a2 0x1e5c2fd86350579) (w 0x11e03787350e72 0x21e43b38441028e 0x1bdc3608c011102 0x2ccc1b3837506d2)))) (q (q (q (w 0x28644758045021a 0x39ac1e688a1171a 0xd9463c87af1cfa 0xa44f087231dca) (w 0x176c4f786a10b46 0x35a42b389fb052a 0x28144d28a17018e 0x14012801713a2)) (q (w 0x5641a58340809b 0x269c73583f700ca 0x26fc1b28b811cba 0x3a844bf839d0a0e) (w 0x1a7400b89d11106 0x286401284b706f2 0x1402686db0172 0xa8a037c02913c2))) (q (q (w 0x156c7358197034e 0x6d44508507137e 0x5c4e880b900de 0x278402686db000a) (w 0xd2c19d406f8052 0x8846b5806502b2 0x2e6c71f81a712fe 0x39f447583f70546)) (q (w 0x141c4df855b0afa 0xa44f084b700de 0x2744026869d06f2 0x1360028025002e) (w 0x1be1ea82c50bf5 0x338a023c06b008d 0x6ac3ba86c90d96 0x1bc08683af0f86)))))))) (q (q (q (q (w 0x23ac45083670ed2 0x1ebc37b87350e72 0x9c439180451cd6 0x5944e88a05134a) (w 0x26fc2ad8a3b0546 0x1ac58d8a1680d7 0xa8c73588eb07d2 0x2864552802913c2)) (q (w 0x14012801713a2 0x26fc06e80e701b2 0x2782002c04d01d6 0x26fc00280291b7e) (w 0x1602680d901d6 0x9663c892f00ed 0x35a2014c1a105bd 0x372402f404d8ab2))) (q (q (w 0x1400b813913a6 0x274c0d783850a72 0x5c4e78c4f0272 0x22e2035c50b000a) (w 0xc403580170a16 0x387c2ee8cf280d7 0xe66118a590072 0x1f0c5658a45055d)) (q (w 0x17c002406f97a6 0x1d41178cae80eb 0x14035859512b2 0x1b045dc8ea280ef) (w 0x33c0688b7f153a 0x1f0c4f380ff148a 0x10845e98aed1b5e 0x64c0b185a10336)))) (q (q (q (w 0x15646d38cdb01b2 0x1c842ef85a5002e 0x1ac002805f0ba6 0x20453c8dce8103) (w 0x5c03b85df00be 0x1ac002859512b2 0x36bc07f407786ee 0x64c520842109a6)) (q (w 0x336c14e816307de 0x3642ef805f13da 0x27e44de85591b4e 0x141c390837700ee) (w 0x174c00b89590272 0x1de03580050b2a 0x265a043c507136d 0x25e00b89b1035a))) (q (q (w 0x1404cc0170b8d 0x177c4f3409b9b26 0x387a059cd930ba6 0xf842e085bd1bb6) (w 0x224330867d05d2 0x2b2c5558a3314b2 0x1f0c3e2852f0a7e 0x6b45d580591b92)) (w 0x1acc165838501c6 0x898166 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,16643981365),(3,1491011),(4,1769950938648330244),(7,472950223541218124266982146088),(8,14631420108),(9,9187446923794593243177),(10,633898146676320002531390759076),(11,14429388853),(12,1013428127350055059),(13,123709689528479),(14,12281348129),(15,38387896287284599861149758),(16,138555177050236),(18,5030631860934407621115674655858728),(19,1035951623782580254),(20,4686035992508430016541),(21,1035946118641090590),(23,136349911810081),(24,1835104),(25,824245601549320222),(26,123159732461689),(27,125909182669013),(28,17979507498200685140049347324646448852162400440125900479168516),(29,1026874047126208553),(30,9187446939737511731252),(32,71947041437491763859562157486280687620),(33,1117018615964434484),(35,21103644623539124068245342028495462409),(36,402943174017699983121423106850625906130985),(38,9335169517714511937656),(39,11437526295343385714695),(40,59488591613429783203977222564698316818),(41,262464748901864310168371920935),(42,7674638256168252833927),(44,2213848006016427524101),(45,38388006967746293205229647),(46,139652406165625),(47,2039848),(48,139649050722388),(49,896320791733747847),(50,114362363994247),(53,1080987066341195829),(55,38387564200834383208587296),(58,8053497896),(59,8855139785100228993053),(61,9195020328),(62,14430150777),(64,5132043905324781705228107555242037),(65,9731907624),(66,1139543211977056444),(67,126458065109079),(68,628948800201439163332474249245),(69,1117016417075445880),(70,131955623403632),(74,117659958976566),(75,64077680666073011488948253),(76,1121462284624511029),(77,4612226512510851129385),(80,7748194943147648886139772580872236),(81,37783101291044111454117917),(82,9408961005855784575124),(83,9335133490566223077428),(86,4868318109604165922084120947654791),(87,11437553339481138307113),(88,1026944424527822932),(89,9187041560790030524457),(93,1139534415615680718),(95,6789194543930004275240),(96,13134644785966536368173),(98,136355616063590),(99,139103723774005),(101,126033542186047456325828627),(102,4612235513113841410093),(109,1823994134915096582),(111,567611759503734255396903468784800263159852),(116,2150190459327278751542655389589525),(118,15101165727),(120,86321663205428),(121,1139537160098857056),(122,117107988783156),(123,86321663090740),(124,17114603724),(125,116556286443604),(126,117107988668468),(128,175929444237329),(135,65969227129989470451501852709714468868),(138,7646782895130054720405976321114141),(139,14130777965446639697951),(143,37783212016548397403242513),(146,1153061707440627872),(149,15101255893),(150,1139511322648936488),(151,117659959279767),(152,1121500773101920308),(153,1441185969645740053),(154,846777896961876020),(156,139104932773974),(157,968374534258720808),(159,4686017995155706404895),(161,136347495743528),(162,14430150752),(170,15101255884),(171,17114497145),(172,1974312),(173,14362271799),(174,7748474770410060284051),(175,76169300279688057769386131),(177,15101280465),(179,4686035992507154948113),(180,86441627476100410050322454),(184,140202833707094),(187,8376949640860850669282137370738732),(188,824246153117728854),(189,126458200227942),(190,1873559571419963424),(191,1148557008301170740),(192,10330361345905977884689),(200,138552693194873),(202,126456051998839),(203,923325345322639495),(204,1711436586065633325),(207,3481957),(209,968386629961130117),(212,9335178530960543432861),(213,4686022498752112590880),(216,1441185968370720785),(221,544994935452770372),(226,13208364209366676987945),(227,7181353014),(228,9408979014206778736845),(229,7464758664006353824780615682490384),(230,4686022496006420881456),(231,66497856856305024539598900),(232,572025877991653407),(233,38085258954455229361668140),(234,487303127007551872439725255637095915380780),(235,69827377963039),(237,1148557008301195350),(239,103915527053364),(241,21104030014093996422269803700605632556),(242,1441214006856851487),(244,567611759503734255397161606097245829398557),(245,10773348923201055662084),(246,13909669259035871125545),(247,95118829191208),(248,90718635196456),(249,140754199961652),(250,175925551824927),(252,1878069771338424340),(253,69827377963070),(254,1026915284114505769),(257,38387896309803694757904416),(259,572019281995685929),(263,107603732989098573951705156),(265,262474118076930293647676858374),(266,9445872508401713119451),(267,100617059360808),(268,96218475716648),(269,100616522227752),(270,127005875298344),(271,5050852360840381533085078569517104),(272,140200551833772),(273,8523220018653901873302),(277,1035927981531652137),(278,1035923583015108649),(279,101717039816745),(280,4686036006804967432233),(281,4612217475622701891606),(284,17114521721),(285,38388006981247193395232797),(289,9408969982263881269300),(290,1616862092596797462),(291,121510330744989),(292,32039855012066195602448388),(293,210015244607574),(294,1950087778729721876),(295,139100905914420),(296,12013690932),(298,136353669906519),(299,157233854013454),(300,176475307556895),(301,13909417057457275805775),(302,9445872508950931791924),(303,1032478867289171909012273487901),(305,38388006967746290587762729),(306,77380661434328480975609908),(308,1117016417076084856),(309,1387137825576951828),(310,13134604253569890000941),(311,6247705149970195509013553187291140),(312,1139534415078260870),(313,38388007003780587782053917),(315,132503634845841),(316,4686036011203886415964),(317,532378598981834072933434163320),(318,4686036011203886415932),(319,4685981958109128949792),(322,1387172460864380948),(323,77380661375801479444799633),(325,131957302001805),(326,7859141735599918260276),(329,1052357243690982082456530075695),(330,136354877857879),(331,108210667303197872906166304),(334,31133566403657354145243156),(336,119861197504711),(337,123709353992340),(338,9445881522748464226476),(339,76473819184913245789143092),(340,9445746390018416697501),(341,105015642783903),(342,9445872497402972569652),(346,42207857216468031953378351908386029718),(347,9445872508950931685428),(352,9445872513898734010420),(358,4353701847613021880351),(361,97318524297256),(363,1720545490481111071),(364,8707854114570127335564),(365,1139511871331786804),(366,1117024664420122665),(368,3763487110841554223108),(373,4612235513110284541984),(375,12282388532),(376,118210855846020),(377,572019281995571231),(379,35061062625840209923923988),(380,1876008),(383,1387141674136010772),(388,1117016417075396638),(390,101716839276596),(392,990909028358987828),(393,103916265185332),(394,101715899752500),(395,103914923008052),(396,846777896962129972),(397,846777896961998900),(398,828760198978109492),(399,846774597487591476),(400,846777896022474804),(402,1396149973036613654),(404,1396185707164614678),(405,14430077087),(407,108505778278837738218504214),(408,1892392),(411,1769950940997263366),(418,101717106917416),(419,136901614297140),(420,136901613223976),(421,136351857418281),(422,5192928284428276736200244093747253),(424,49183484575408754852618190178480177158),(426,11437512783995016241174),(430,13577366650333441073200),(434,123709353599109),(441,113945612394206486153519136),(451,38388006967745192753856543),(452,71947041444919403689405532169012740118),(456,117658214146076),(457,139100905906228),(458,139100905775156),(461,131956026753228),(466,77380403053824951515848824),(472,38387674912839417496821815),(473,1720444884563222559),(474,42540184510202357164639385862770950206),(476,68009751991578509574258824),(477,64379912125497863817306153),(479,11363739314100409442324),(485,13245334270803194994789),(486,9798992004),(491,519972560624373217060127809748227319988240),(495,138552827412601),(498,633901773121827541579848073269),(499,8053940326),(500,136350046027809),(502,4686036008454570074160),(506,1459212463857246212),(512,15237582624166085378086),(513,210015244656687),(514,1121500773102043188),(519,1468220762757849094),(526,9408879933364500881543),(531,7261795920196409974008161302020103),(535,66497856775238581174181940),(539,14020088513050675388461),(540,15053020595190753755202),(545,1013428127886114846),(548,1013426470162956318),(552,123709488201863),(564,77078356138425126470737972),(570,314474553264290115619352199216),(576,117108525670452),(581,3991994022591744993282408456310445323692900392),(582,4612231018857646776349),(593,1387175209375014941),(597,8412431456273702166628),(599,8892312537111576248453),(606,1387172460461588499),(608,16712081448),(609,1032472521240347729596321701894),(613,1333122117302255623),(614,8449617710279448502293),(616,117112150016204),(620,1017935026518900883),(621,75566202636138020875944085),(625,4686036006804967096351),(627,572023676686557213),(639,1148557009375371469),(642,136904230961248),(644,1441214007326769193),(655,117111142899764),(676,117661972242518),(683,123159530381396),(710,76472860080309007312625748),(718,1441221707330674705),(722,15436906723),(725,314473646569695678180823875606),(728,13134644792563807584292),(729,9335174023513430991036),(731,45036656199702146386829344),(737,1603420021110743107),(738,136353804124245),(742,206716307161189),(759,1720444884563640379),(760,37480722248663321169739820),(762,626470505961032921106491580502),(765,1819524075560099884),(766,8117504253867792105581),(767,309520677117799676372635090966),(773,1031448024021442708),(776,13429788193594314162220),(778,9335137994716412084412),(795,227057674412054),(796,13503584177088541343790),(798,1153060608197484757),(801,1040455772629491847),(803,4612194984564613259293),(809,1445725307763867710),(810,1121499673590276148),(815,262463237633895815541051154436),(824,69827377963063),(825,210015244410942),(831,572017631386066966),(833,945862058632498914051664822334),(834,136903559790678),(835,911231467998003576728762228781),(837,1134975282261442590),(852,126458199482487),(867,633901773822803814731207671928),(870,1126026365982359730),(875,4612235521360111583261),(886,1148541610506829852),(898,210015244632126),(899,572017629976723488),(901,4612194984565083021341),(920,1396185707164516383),(921,1751958533056086060),(924,1823994134176776196),(925,3318039),(927,959351393092788276),(929,4612235513113841639501),(931,3547445),(932,1153060606586691772),(938,3481873),(940,1769972931565568044),(944,3449113),(946,3514649),(947,3547417),(954,3383583),(955,828762946817654836),(956,3514655),(957,3547423),(960,262460819745340580137078677510),(962,3252519),(965,3449129),(966,1153045214430617760),(967,139102516387987),(968,3547433),(971,1783483730447679532),(973,1819512527466643500),(974,1842030525603495980),(979,3800484172986658922518),(983,1153045213960446097),(984,8855400995527280353366),(986,118211795263540),(989,3547447),(991,16644735073),(998,3547457),(1001,3252549),(1002,3318085),(1006,3318087),(1007,3318097),(1012,572023680914554911),(1015,69827377963118),(1019,3416405),(1029,4464643519734020833309),(1031,38388006967746293205024828),(1034,1441321209106374685),(1038,4685968447310246895654),(1039,1013428127953821748),(1040,3416421),(1047,3481959),(1051,4686017994052839145503),(1054,1080982120351064196),(1059,3481969),(1061,139652204839033),(1065,1040449725718257799),(1069,14363033721),(1070,1139534415078768788),(1073,38388006967746293204910118),(1074,38388006967746293205008422),(1076,4686022494356817502249),(1083,4422080338314117699579800034803847),(1091,1441185969176043549),(1096,1032519373351505834276999733268),(1105,11363685274753373151252),(1108,1139534415213011092),(1113,62870046294216368882516103),(1114,4464634516383526543389),(1126,4686017994052033839135),(1146,15385147566807593812028),(1147,126458199482470),(1149,113812608000135),(1151,4464643554369442545696),(1154,123159664599136),(1155,139652339056761),(1156,1116968032187777040),(1161,125358687854692),(1163,139654150996065),(1164,13134545706772720951337),(1165,9335178538108174434461),(1168,1153060607123234868),(1169,136353803845717),(1170,1040432129908023431),(1175,120410818715796),(1176,9335047914476721348704),(1193,4685981958111746310182),(1194,131955623329879),(1195,940927521757207830731604533268),(1196,138555176222816),(1198,990909026547056753),(1206,419247152002633912475140212972383449022470),(1213,37783101241478125596180500),(1219,68914527665196939723743260),(1225,38388006967745190941876272),(1231,117661972529180),(1233,126038634221539773659914281),(1236,126038375570805974517588009),(1237,140202833707143),(1245,4464643554372999430161),(1262,60819442221795472521890746632105213990),(1281,1333091880732491793),(1284,131956429471856),(1287,11363649242107258052628),(1294,1441184869798633501),(1296,828757449729155124),(1300,824256599484973119),(1301,31133049836269897246834719),(1303,3383639),(1304,3383607),(1305,3416445),(1309,138003474981012),(1310,139654150996088),(1314,3383679),(1318,1261054626854256648),(1322,38388006967746293205008432),(1325,1148557009912430812),(1327,8744711522236567945300),(1329,968375087236694163),(1330,3121473),(1331,1148557009912299708),(1332,9408979012007419551796),(1333,15385147569556372815908),(1342,210015244730423),(1344,1148557008301686972),(1345,828762940978290711),(1348,125358553669749),(1349,1387164214124453908),(1350,1153054010859290784),(1352,77380587588826834210037908),(1355,959370087072161844),(1360,1148557009039925468),(1361,120960574447668),(1365,3416373),(1367,9445872508949925167261),(1372,846777897297674292),(1374,1139540462862303411),(1376,9445872508950931677236),(1377,3449209),(1378,4464643554369576861728),(1379,176479737397364),(1381,3383655),(1384,950360688727212182),(1385,1148557008301629628),(1388,886463599936557923091402637390),(1389,38388006967746290587664416),(1392,1711436585663037499),(1394,1121499673590530100),(1395,13134969053386245947428),(1397,309521886338902304169849552916),(1401,117111746961556),(1402,279807395833728110513388732462),(1403,571990141716185120),(1404,38388006981251042021474335),(1406,4464634543874539012166),(1408,11363716796102272688133),(1410,1896106156053831718),(1412,38387859416311699048161321),(1423,1121496923536261172),(1424,1441221703438303264),(1428,139652339761278),(1429,6789226065278165745716),(1432,9334881264244320411700),(1433,4685995445267906945044),(1435,8855464076159572877366),(1439,9335137992517052792977),(1440,37783433390988081404280864),(1441,4686036004052832485408),(1443,262474118076966323544475885574),(1445,1720444884832075831),(1447,136353804632183),(1448,175933739221024),(1449,828760199582089268),(1453,1261090910939283464),(1455,1441185968370737169),(1462,828762948495392820),(1467,13577366650333441073193),(1471,1126024165952250003),(1472,959367336615452819),(1474,136903425654868),(1483,1391682112235356247),(1487,6287839163020111044943508718927876),(1493,175930249445405),(1494,38388006981251040142417949),(1496,1139527817807241268),(1497,1441220607818932253),(1498,572017629037068319),(1501,1013418780964036744),(1503,4685981958111746375711),(1505,139650795937950),(1507,3121509),(1510,118210789040275),(1511,9150553435095270719608),(1512,896317493198864519),(1513,1441214007192395808),(1514,314470321470415540720478142508),(1516,1950127365711798301),(1517,125358553636981),(1519,1153045213960839328),(1524,626468994951359375908891959348),(1525,963856090553565245),(1527,968361341596360756),(1529,13134536697925339521029),(1530,8855473099851636269140),(1533,9150670494044522881063),(1536,1720444884831887391),(1538,138551150108828),(1541,990910129816969268),(1544,13208400242012121243686),(1546,950360687451996212),(1549,13577375657532561612848),(1550,131951059410985),(1551,9187437916044307701812),(1553,1387137825308483604),(1554,886440029462144621684601004133),(1558,112713230590085),(1562,7674638256169058181253),(1564,14093884498194169970750),(1565,1135007172124975158),(1566,1135033560404377661),(1567,1860056472676524094),(1568,4686035992507624718367),(1571,77380107905922524633079953),(1573,1720444885033214014),(1575,963856087936049173),(1579,138553766912117),(1585,136353669718100),(1589,1819512527466668073),(1591,170427993604127),(1592,1459212463857246217),(1593,1396163717401862163),(1594,7261830582517509964676751480389638),(1596,123709353599123),(1598,108203214751036998244818985),(1604,307042075775538654741461844009),(1605,990909030104014900),(1606,1139527816062410804),(1609,9408979024651468054648),(1615,136351858475049),(1618,175930383761439),(1619,945824577910272768729101647916),(1620,13134644792563942072388),(1622,14020097521898996146236),(1623,139104932864184),(1626,860291444220592181),(1627,572025880273715260),(1630,4686036006804967432262),(1633,172882219891467661308025218158220500336679),(1642,139102516387973),(1645,9445872508401713111253),(1650,1441221708136013856),(1652,108312969494662),(1653,15385147574504980783164),(1654,140204444491960),(1658,1333121018260430853),(1659,13208413752811003355174),(1661,1400645875143065617),(1662,7932955736241568268447),(1665,76170591758968490734878868),(1666,1121528813467394100),(1669,9150553435095270621214),(1674,981902380337037398),(1675,2287612460464636952584),(1677,118211594346631),(1678,77078171670978891816689784),(1680,13208332683068297371689),(1682,4686036001304187576351),(1683,1787965338030366724),(1691,1720444884228038718),(1694,1468287283748200454),(1695,1720444884228038687),(1698,1080950232232017972),(1703,571987392467304470),(1704,13909417055807807037519),(1712,118211795796118),(1714,4685981958111746252841),(1715,1148554809278128180),(1716,136353804877944),(1724,1441220602986995729),(1725,125908847075538),(1726,945894393560890519292375187494),(1728,9445872506202488479932),(1730,1400652473152299037),(1731,13134604257418516668452),(1732,123709689569415),(1733,14093884496544902553647),(1734,9150598491986426708088),(1737,563012082606710825),(1743,123709354033357),(1747,9335174029560744943764),(1749,9335178530960543547549),(1759,9408956494008812732536),(1760,210015244754999),(1763,11437445230550092947487),(1765,38388006967746293205024816),(1766,125358553464919),(1767,125358688600164),(1769,1080994217999245484),(1772,1396185707164639254),(1777,125908511531156),(1778,139102651064525),(1779,1153060607593439420),(1780,1783483730783207455),(1781,115466288296764196480933943),(1782,175926021685277),(1783,175930249560093),(1784,11363739317949035880468),(1785,8302030215556687446044),(1786,175925887426591),(1787,125908847075476),(1789,1148549861476049044),(1791,309519165997544756919495245870),(1793,8117288054694580748349),(1800,175930383663135),(1811,7010591510957521100935),(1812,1819512527802261548),(1816,1914091971422289968),(1819,572025877991751711),(1820,1819512527668027438),(1824,13134604254669603110948),(1829,7261830582517509978187550362501126),(1838,9150409306713055330424),(1839,1116978477548609557),(1845,1117016416337518712),(1847,14020097521898996146268),(1853,1657386792527716400),(1854,1148554259522486392),(1856,1657394489444892719),(1861,2535563671855448907461402672087084),(1865,126456051982423),(1881,262463237855265752722788368388),(1882,139102919499972),(1892,206716575621238),(1895,125732085710601214736392230),(1897,314471832996706020120185929764),(1901,950363987329343654),(1903,1139534415614607388),(1906,1139543211977121997),(1918,136353669636180),(1922,9445872497405590012092),(1924,62870636662084321626095751),(1925,8892267488467496304775),(1929,5192923322689795528807560427765777),(1931,1459226208289464324),(1932,1441221702901375008),(1940,14093884491596093415511),(1941,1396185709312139317),(1942,5192923322690090753300322530435092),(1943,8855450585157201690654),(1944,8523251546600273862791),(1946,1657386792662171693),(1947,1333127614860394513),(1953,77380587570808036982833302),(1954,202326246514736),(1957,1720513054888632382),(1960,117661972742198),(1968,175925887311889)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2752789 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2aac297853f0071 0x1f0c3e2897b1596 0x26445e980e300b2 0x4942ef819b13d2) (w 0x2cc35980890e36 0xe1434e80050136 0x1dc6c982cb00d6 0x177c6e6403980ea)) (q (w 0xe404b80599b26 0x1403a80770596 0x1f146728bd48073 0x26a45cb852f0a7e) (w 0x78450782eb15d6 0x285436185df13da 0x174c4fc83850d3a 0x2260d680e31342))) (q (q (w 0x37a40a387d318e1 0xf542be88e9021a 0x3042d6860d1402 0x2aac0cf87650f8a) (w 0x283c14e87ab0f5a 0x177c4f685a303c2 0x137407181ad0112 0x174c4fc83850d3a)) (q (w 0x1d401c89cf12aa 0x1ac002801700ee 0x232c3008ed28073 0x2b4c6c086a103c2) (w 0x2042ef8367117a 0x32bc02f82cb045e 0x16544ac899f0e42 0x142e988bf002e)))) (q (q (q (w 0x1ae01c806b118a 0x1d403585df130d 0xe60028039118a 0x42035c13913a5) (w 0xc203bceb511f6 0x142c03540818a16 0x2260188005002e 0x373a04bc4a70021)) (q (w 0x174c0bd87a70bbe 0x38c2059c017000a 0x2f4c15287c90c4e 0x296c1b383970c02) (w 0x2d638982cb14ce 0x18f40ba878d07c9 0x2e639085610b66 0x7344f98f131149))) (q (q (w 0x36043608601016a 0x16840cd81751236 0x2e466d87af02c6 0x3cc2b082cb045e) (w 0x32bc39085d30b2a 0x8402f8da701b2 0x2f600280390112 0x1e2444f8c1d1405)) (q (w 0x27b40f088910f5e 0x36402f80bd0172 0x1c8401c85611b4e 0x2e604480050042) (w 0x2ca2059c1130165 0x6f405a88db05e6 0x8540b185a10336 0x1d40598f510bbe))))) (q (q (q (q (w 0x1ac28380b9137a 0x16540798561002e 0x8439080390ba6 0xf32044c089000a) (w 0x26c04440b38246 0x282401880750a16 0x2914794409b802e 0x2d0c3e184091bfe)) (q (w 0xb2c0da810100de 0xde413183a3075a 0x1e425588b280df 0x6f403788990972) (w 0x26441bc84e311c2 0x17f408f406f9b26 0x3640b9889907ee 0x37ec3d781631356))) (q (q (w 0x27cc38d856f024a 0x364c4e389e700de 0x174c00b80750bbe 0x144ae80890d3a) (w 0x1be01c809b0ab6 0x15ec0cb85710021 0x38dc7b088e9113e 0x227c0868180816b)) (q (w 0x37ec14388e901b2 0x2d450a871b0afa 0x31e41b283cd0ab6 0x27b44d187c50ebe) (w 0x273c1bc805f0bbe 0x5c04d855b00de 0xe60448039000a 0x22403a8d930131)))) (q (q (q (w 0x1d401c8059000a 0x255202cc0050112 0x5c02c89cf0072 0x3e2002c0050bca) (w 0x4cc181401789fe 0x224a01cc0050d2e 0x16645b88db0b1a 0x146ec81070081)) (q (w 0x14c2df40418f76 0x85c19d406f8b7a 0x1434b895680eb 0x19f46c5806e8113) (w 0x26631486a70cf6 0x26e4b882391305 0x2d64ff82391391 0x2e650d823913a5))) (q (q (w 0x23ba020cb010081 0x279205ec8dd0472 0x1a2a060c9c50472 0x3acc01c405980b2) (w 0xa4c1d48329009e 0x374073800505ca 0x272c11c8a0c8073 0x262411c89ac809f)) (q (w 0xe0c45180888193 0x1434b82848113 0x3362d180cc819f 0x3462f881cb0cb9) (w 0x34e4fe80f3117d 0x1a5c173836f0605 0x1644d940d5800a 0x27cc11c89c680b3)))))) (q (q (q (q (q (w 0x23dc09589b681bb 0x3ce288844881df 0x274a07cc5130062 0x4060c880ff8256) (w 0x3ba02ec05d13a9 0x144c28880310662 0x8e450a4107800a 0x4ac4de4111939e)) (q (w 0x47e28980048233 0x144c28880ef0061 0x4de1558cfc8267 0x40628981010061) (w 0x1434b87470081 0x106191800705ca 0x26f204bc4b1012d 0x7047088b3f0596))) (q (q (w 0x26cc44980591dbe 0x2d7c44384f3116e 0x3e4563813d875e 0x144c28880310256) (w 0x41c00286970d4a 0x1411c805d09e6 0x14279810109e6 0x4062e589c681f3)) (q (w 0x1a5c02088610d75 0x10600286a51396 0x1e5c3c280490201 0x29140678c230806) (w 0x218442b87910e8e 0x272c34b82cb0d76 0x271a024c0050d4a 0x273c2ed87231e5a)))) (q (q (q (w 0x156400286a50092 0x374c0d440498082 0x5e45e185cf0c86 0x1a245688edb09a2) (w 0x13c451d8cd5044e 0x37dc138885d0546 0x25c402480d9189e 0x216c2ac834b0082)) (q (w 0x1ae437e85130062 0x3e447b80c7020e 0x16dc5484041800a 0x66c4e7836701ba) (w 0x1c5c2bc8ad307ca 0xc42b781db002e 0x1044ea81570a26 0x3e447b8107018e))) (q (q (w 0x1407c83df000a 0x10628681c6802f 0x2ca2024c50d1395 0x144400240c782ae) (w 0x8141d68d7c81f3 0x51a080c6a70c6a 0xf5c39d804700a2 0x19f417480990bf6)) (q (w 0x35440583d50cf6 0x128c40a83bf09ce 0x1f340718377035a 0x2b2c43087470ece) (w 0x1aec42b8a450496 0x11e00286a70d2e 0x1bda028c3a90e09 0x3b7c06ac1190e46))))) (q (q (q (q (w 0x14431480311e96 0xea401c8df106ce 0x1d1c3dd87cd10be 0x13cc1258acb10c2) (w 0x1a5c35d8857148a 0x103a01cc0050d4e 0x41e0378c750c66 0xebc2008f4b01a9)) (q (w 0x8c1b381470236 0x1d1c3b383050606 0x1aec42b8a4510c2 0x13cc00286a70d2e) (w 0x41a001c0010006 0x1d643c1879b0fba 0x6d409580588047 0x19f400181a500b3))) (q (q (w 0x2b2c00087810046 0x33c3cd873b1dbe 0x13cc12588610e8e 0x1a5c35d8857148a) (w 0x1bea001c0050d4e 0xd9c391812b14be 0x7ac04c82ff0232 0x1ccc3be800304de)) (q (w 0x2914279824b1596 0x21843a380cf10ae 0x1435386970d76 0x1fa402c40039dbe) (w 0xc4001826b049a 0x1a5c35d88610e8e 0x11c01c80050d4e 0x13344eb400389e6)))) (q (q (q (w 0x185469f89bc80b3 0x15dc46d8ca506ce 0x16476f88a9136a 0x21843e6800301b2) (w 0x1a5c35d8857148a 0x13cc02380050d4e 0xfd430881ba8007 0x15b42b98011089e)) (q (w 0x20e431480010062 0x1e7403780230faa 0x1d1c0678a8b0f36 0x13cc1258acb10c2) (w 0x1a5c35d8857148a 0x62d180050d4e 0x1f547208f170b59 0x1434b8e3905fa))) (q (q (w 0x22a422140598b46 0x5144d9409981b2 0x39c02c8ca50132 0x21843e680030002) (w 0x291412588591042 0x1a9c34b86bb10ae 0x13cc0238039000a 0x1c12000c017023e)) (q (w 0x215c5228635075a 0x1435386970d76 0x8e54580228007 0x5c00185110001) (w 0x17d43d84001800a 0xc8c79589b100a2 0x215c52288610f76 0x1435386970d76))))))) (q (q (q (q (q (q (w 0x1d1c06780228073 0x1aec42b8acb10c2 0x168c00286a70d2e 0x134469e8e4a8047) (w 0x217457987830fb6 0x271c01180d9066e 0xd941e6804505f2 0x11c4d888b90f1e)) (q (w 0x1a5c35d88571596 0x241401c80490d4e 0xc002850d000a 0x47c00280010a22) (w 0x176c4e74001802e 0x2612011c50d0007 0x263401cc9890256 0x11e002850d0a22))) (q (q (w 0x25b433e806d084d 0x38c1bb81ad077e 0x2b2c43087470ece 0x1a9c34b86bb10ae) (w 0x4f42214049800a 0x21843e680310256 0x1435386970d76 0x196c22a80d080a3)) (q (w 0x16616586291836 0x146002851100a1 0x8e48980590045 0x51c11f8a8307b1) (w 0x8c03981b50592 0x308c067879b0fbe 0x1d1c3c887670f9a 0x404020885f108e)))) (q (q (q (w 0x25442b8acb148a 0x21843dd80af00a2 0x1435386970d76 0x3646fb885a8047) (w 0xe442b089130046 0x1eec05780410092 0x2b2c522810110c2 0x11c34b86bb10ae)) (q (w 0x1402889050d4e 0x130c64483508047 0x132c25e8d8708b6 0x11c01181e11232) (w 0x208443087470f22 0x2b2c522810110b2 0x1a9c34b86bb10ae 0x41a58511000a))) (q (q (w 0x5c08f80470d72 0x4ac4e14001800a 0xd32011c23913ca 0x13fc1518175196a) (w 0x1c5c0ed828902e2 0x24c44ea8aa11502 0x8c06389050a1a 0x47c0008511000a)) (q (w 0x600280170b72 0xf7a00bcbdf01d9 0x278c00289c10256 0x142888001023e) (w 0xf3403c80ac8003 0x8e445c4041986a 0x55c4e140479196 0x21843a380888093))))) (q (q (q (q (w 0x2722028c8591466 0xa8c076402b8056 0x1b6139800480b3 0x2264b8812b12dd) (w 0x20da04cc50d0009 0x141bc8697034a 0x4ac02c88dc815b 0x3ac056844901b2)) (q (w 0x5c2057c0010132 0x8c02489d50546 0x26408f8005015e 0x47c01880eb01b2) (w 0x1434b8b32815f 0x56439340cf86f2 0x22e446e81bd002e 0x1b6c35c84490256))) (q (q (w 0x1406780d18dfa 0x139c00240cf81f2 0x354198802a81ab 0x2bc04c811f019e) (w 0xe8c0bb40d58002 0x334297853f10ae 0x1a5c65b86bb158a 0x1b0c00286a506f2)) (q (w 0x33417c89c6819b 0x3e401c812b01aa 0x405780cf035a 0x5644de40398132) (w 0xe417c89b500da 0x2bc04c80f9019e 0xe608f80310002 0x212a036c67d00dd)))) (q (q (q (w 0x194403640cd82ae 0x1d1c0fc8acb0606 0x215c02882bf0742 0x23fc562886110b2) (w 0xcc405a86a90d76 0x69417b8159139e 0x4ac4ea857d11ba 0x1402783790d2e)) (q (w 0x2bc01c80c1019a 0x4002811f0132 0x23740cd80168073 0x1c9c16580ad11fe) (w 0xeec4e385db139e 0x1b6c34b86b906f2 0x4ac00286a50dfa 0x112200bc0390002))) (q (q (w 0x5c00080f9015a 0x1462898030802f 0x5e04c8005002e 0x1b6095857d13a9) (w 0xeec04cc5cf0d51 0x8c02485db01ba 0x1408885950a22 0x2b600b80390002)) (q (w 0x1405e857d00b9 0x172c35440af802e 0xb2c6c988ff01ba 0x1434b8379034a) (w 0xe400085110046 0x2b42ca8005002e 0x60028051015e 0x200bc0970081)))))) (q (q (q (q (q (w 0xf22000c0050a1a 0x298c0ae833d042e 0x36aa002c2f509ae 0x278a011c001072a) (w 0xe6286851301fe 0xe545d8868d063d 0x8a020c0010902 0x23da011c5671476)) (q (w 0x29145618deb0b96 0xb2c59087c30f8e 0x323445c81ad0006 0x1ae417c8323193e) (w 0x401c850d00fa 0x27540e48170812f 0x144c4e28931012e 0x25e03e80390a1a))) (q (q (w 0x2b600084811bed 0x10c40d880571451 0x213420a88950f9a 0x19460d8d1500ee) (w 0x2fa41e686010c3a 0x35ec0b1851f01fa 0xb2c1fe80371bee 0xe00082ef0006)) (q (w 0x15f40ed80770385 0x2fa44ea83cd0c3a 0x35ec001851f01fa 0x2b445c83fd1bee) (w 0x25c04a85cb11ee 0x1f428989c51262 0x401c850d05f2 0xe2ef80010086)))) (q (q (q (w 0x8e00084810045 0x273a01bc62910d1 0x361463740398232 0x304240805880cb) (w 0x1de00080bd008e 0x378c09584811175 0x1204305407d8002 0x22e204ac0510002)) (q (w 0x2f64430407d80fa 0x1a4435280978d76 0x2b626e80390006 0x2b405a86a7012d) (w 0x1442ed803900fa 0xc34884dd0a26 0x143404a82f90b96 0x91a001c0010086))) (q (q (w 0x42678c8b0b0e 0xe2ef80028087 0x1f6000855b1915 0xebc202817911b9) (w 0x27244ea8adb073a 0x256000801d0ba6 0x1efa04bc3a91611 0x1aa056c5df0006)) (q (w 0x1fc1e640af8a0e 0x418c40cf80f2 0x38e000831c81ab 0xc6a073c0011441) (w 0x418f40eb8002 0x3fe000832081f3 0x3d2080c0010901 0x418940f58002))))) (q (q (q (q (w 0x3f600080fc820f 0x94208cc0010629 0x4177411b8002 0x4f6000830c823f) (w 0xe520a0c001062d 0x41c941458002 0x54e0008a6882a3 0x2b920aec0011571)) (q (w 0x420241658002 0x5b60008b2a82d7 0x77a0b7c0011661 0x458f41718002) (w 0x5d6000865482e7 0x93a0bbc00116a5 0x4132417b8002 0x6260008b6c8307))) (q (q (w 0x90a0c5c00117dd 0x401d41938002 0x65e000828c8077 0x4d2098c0010261) (w 0x460541358002 0x686000873e833f 0x307a0d3c0010f69 0x456041a98002)) (q (w 0x6c60008920835f 0xb6a0d9c001054d 0x423441b58002 0x72600082ac8373) (w 0xada0e5c00104b9 0x416041cd8002 0x77e000881e83b7 0x34120f0c00103e5)))) (q (q (q (w 0x405341e78002 0x7ae0008aa2814f 0x359a0f9c001152d 0x43bb41f78002) (w 0x7fe0008c1483f3 0x3c2102c0011919 0x41a340f18002 0x8a600083108423)) (q (w 0x3da117c0011a89 0x40f440f78002 0x8f6000842e83d3 0xca11fc0010691) (w 0x40f840338002 0x76000801c83e3 0x7ba120c0010689 0x409641ef8002))) (q (q (w 0x87e000821e825b 0xf209dc0010275 0x40e7403d8002 0x6000817e839f) (w 0x312a0bfc0ad0061 0xbc11d4117822e 0x173c077423b918e 0x3dc1e640ef8a22)) (q (w 0x8ee34d823a8487 0x232125c00310b5 0x2842046c0030bb6 0x2362ed808d0bbe) (w 0x3ca126c51112fd 0x13cc3588629027e 0x23400180f38266 0xea469b413382fe)))))))) (q (q (q (q (q (q (q (w 0x5fe1d48c3e827f 0x23410385df13f5 0x285a046c13305f2 0x172c046413392b2) (w 0x26fa125c24b011b 0x1712127c0030bbe 0x177c125824f011a 0x92e34289d0811b)) (q (w 0x2782127c049137d 0x55c4ea42518182 0x55c4f0425d93a2 0x1444127426193ca) (w 0x996001808d04c7 0x22a0f2c25903c9 0x2b4046826104ca 0x31c2e2408b8006))) (q (q (w 0xc046824f0116 0x177c126408b8bbe 0x22e001808b12de 0x3842046c2a901d9) (w 0x176c50840ad8596 0x3b62878030818f 0xe741d78d0b0679 0xc2ed89bc849b)) (q (w 0x9862ab89be84b3 0xebc22442658006 0xb2c279801d04fe 0x96412782f904ca) (w 0x22c2e58003136e 0x1b041da42598bbe 0x966288825884cb 0xc06640c7818e)))) (q (q (q (w 0xc3df89e0819b 0xb2c5da426b84b2 0x9ac184826f8c52 0x742e5825913f6) (w 0x22e17c80c70116 0x15d413540c7819a 0x177c04580c71432 0x26c2063c9230117)) (q (w 0x22c06380cd9dfa 0xc06685070006 0x301411640038116 0xe2ef80028117) (w 0x31e35286b112fd 0xec01a81591421 0x144c4e840358006 0x33401a8c62819b))) (q (q (w 0x379419540358062 0x1b0c34c86d6819b 0x10c06688c7142e 0x2742021c00313de) (w 0x4d41e640cd80a2 0x3f41e6425983e6 0x7c4071426b81ea 0x5ec12c427381fa)) (q (w 0xaac1a082170436 0x9d6120811f025a 0xf3407a812103f1 0x47c120813b04e6) (w 0x63c24281d483f3 0x22043dd877b06aa 0x168c69b8bbf048a 0x27bc50289fb0c52))))) (q (q (q (q (w 0x31c19880030752 0x6dc59082c70076 0x42c31b87c31bea 0x10c00188eb12fe) (w 0xd4028897f0752 0xd601880cd18c6 0xc4001803b03f1 0x3b40668261006a)) (q (w 0xf3407382aa806b 0x47c093818b067a 0xf32021c13b0482 0x932066c1b502de) (w 0x7c407f40e7823e 0x3fa093c3cd01ff 0x49a07ec3cd01fa 0x7cc07e40ff845e))) (q (q (w 0x3c6078824281fb 0x5b419f821b04d5 0x49e08f827302f2 0x9ea01ac05f0069) (w 0xf635c811f007a 0x5b6104837f15ed 0xc4001803b0069 0x85c1e08340806b)) (q (w 0x86c713416f8482 0x5ec07e41798482 0x62e12082170436 0x8c020861903f9) (w 0x6aa011c00319aa 0x7f2020c6cb06d6 0x20401a41f382ee 0xc48989ee806b)))) (q (q (q (w 0xc28880b0845f 0xc4e380b1806a 0x93628889b48487 0x90c130c5e513dd) (w 0x162121c00313da 0x2cc0b740598202 0x47c13981971702 0x98428682428167)) (q (w 0x1bd20b7c00313da 0x90e01a872304ca 0x1aec42b8a451b81 0x986352816f0d26) (w 0x1a940ac809701dd 0xfbc2574097806a 0xa840dd83cd019e 0x21430084510032))) (q (q (w 0xae444983670486 0xebc3f48b5f194a 0x1a4c35d88610f9a 0x173c4db84b70d4a) (w 0x112401a856d0256 0x4ac4b789c102b2 0x1b3200cc511006a 0x48453181b3043a)) (q (w 0x4b409a83cd09ae 0xc08f82410276 0x4dc10b817a81df 0x47c096803301de) (w 0x25c00c816e8243 0xd409584488033 0x640eb8511012f 0x274c2fa885a8033)))))) (q (q (q (q (q (w 0x9841918019006a 0x4de1358270826b 0x6c42a441b390b6 0x21da10ec0350e46) (w 0x186437b80790a46 0x90c2ac8ee5026e 0xae44d88367112a 0x1fa42888ca516be)) (q (w 0xd425b8723075e 0x1aec10e88610f9a 0x8764e986a50d26 0x26c42b88ee50035) (w 0x56410e88dd0a22 0x640b7803513a6 0xd402c885a8037 0x6400d81d711ba))) (q (q (w 0x2842e789c8843b 0x2fac65b853f0a5e 0x33940cc821d1172 0x215c3e68a33148a) (w 0x1a9435d886110b2 0x744c4816f0d26 0x6c361813512e2 0x144401c40198032)) (q (w 0x9a200cc019006a 0x6e3918145155e 0x4cc2f2808504d1 0xcbc60840a18b2a) (w 0x27ec33282090c4e 0xb5413485cf0c2e 0x6c0e180a102f6 0x1c8c2f284b70d8e)))) (q (q (q (w 0xd42ca81330d62 0x3560fe80d48143 0x5640c3810b0141 0x179418440a18752) (w 0xd400c816f0142 0xb6404782f08143 0x58427d810701ae 0x7340e58f430312)) (q (w 0x55405d80850c2e 0x47c391856d0ae6 0xfe01f80f8810b 0x2145e781a304d1) (w 0x12dc363801b0386 0x165409987230bca 0xd42f2897f0aee 0x274200dc0190142))) (q (q (w 0x1654099801b0272 0x380a00dc019006a 0x167c0d585ab0292 0x312042c0350b36) (w 0x15dc0ac88eb1a4a 0x179400d8019006a 0x2f3c00283cc811f 0x1609d80f10482)) (q (w 0x704450865316bd 0xebc3568035074a 0x21402a80f08143 0x228415c8d270126) (w 0x2d7c7088bf30f2e 0xdb43e688211e32 0x1c0c0d5888110f2 0xebc05082690b3e))))) (q (q (q (q (w 0x26fc4d286c305d6 0x168c356803503be 0xd425b85cf13f6 0x345c14d870680ab) (w 0x349c39c879718d6 0x562042c3af0212 0x6c0b783e900aa 0x64475808f038e)) (q (w 0x214c65389fa80ab 0x291426784eb04d6 0x14f430787c3137e 0xf54293853f0a5e) (w 0xebc1bf8bad1682 0x6744d286990d86 0x25fc4758055118e 0x23c00d801902de))) (q (q (w 0x15601a85770bca 0x1b0c047c37f0355 0xdfc1d481aa8127 0x31c46386c3005e) (w 0x13044e840a192fe 0x6c692801900aa 0x25c400c80550496 0x23205dc05511ba)) (q (w 0x79c05d8725096e 0xd402a801913a2 0x13040d6816c8177 0x92c00d80bb1172) (w 0x644e881e712e2 0x284200dc055006a 0x15600d801900be 0x227c1048cfb1b8d)))) (q (q (q (w 0x784623897d183a 0x174c4fc87210ac2 0x2f541b681aa8177 0x1ab44d08c1d0406) (w 0x1b0c17585d313f2 0x14ec296816f034a 0x2ec01081df137a 0xd44e783af00aa)) (q (w 0x35e00c801b1422 0xdb415c8bd50405 0x7042b681ab002e 0x2684296853b01ae) (w 0x69436182eb0d5a 0x34944be82110026 0x26f41d780bb0042 0x273c0b789f903be))) (q (q (w 0x6c50885d3006a 0x5aa00bc0550032 0x59441e81fd1786 0x5c57c836702ea) (w 0x2ec0108d2512fa 0x1bf40ef89bd0d3e 0x6942e989f902de 0xd400c8a11075e)) (q (w 0x6c4748055139e 0x52c06540178006 0x1f6c00482ed098a 0x31f4526804b081e) (w 0x20bc3b28bf31a42 0x1edc3dc80e51042 0x42c6e380390f66 0x268439081e112fa))))))) (q (q (q (q (q (q (w 0x12e2e989f90b46 0x231402580930041 0x6941d78055002e 0x1ab401a816f11d2) (w 0x6450885d313f2 0x273c01a85770036 0xdfc01440178036 0x6e28680168033)) (q (w 0x1abc463802f011d 0xa636183a9002e 0x231a025ce5d04e9 0xd9c1bf80eb0202) (w 0x5dc0af81a080ab 0x9cc07e826b079a 0x3e414181fc811f 0xc0808185039e))) (q (q (w 0x70c04e8f0a8127 0x4dc54682291cd6 0x6bc0d884b71dca 0x1c8c0268d69039a) (w 0x23ac5fd81168177 0x327c05d8a170752 0x5c279897f02b2 0x952065c01b006a)) (q (w 0x285c065802900b2 0x13cc01a8c9f0176 0x5c00d897f02b2 0x32e34680928053) (w 0xd9c45081c10125 0x156c50b8e3702ce 0x3c22011c0350046 0x70c16a809d019e)))) (q (q (q (w 0x7340d781eb0016 0x13477281370b42 0x285a005c4b70e46 0x8c463800b0032) (w 0x95447584f3006a 0xc0f980e28017 0x56400580168047 0x2e014811f0036)) (q (w 0x6aa026cee51cd5 0x1b0c00b809d8d5e 0x121c05b40d786fe 0x14fc21c86ff08fe) (w 0x28cc3aa86e70a5e 0x1f0c3e287c9148a 0x1abc03982c91af2 0x2de3ce837f0d86))) (q (q (w 0xfdc218806304d5 0x7ac73580cf0546 0x15ec6c640e3823e 0xe8c05b88a101c6) (w 0xbac06b839d075a 0x13450b86c30d32 0x5bc25b8059118e 0x26945028159002e)) (q (w 0x6c01a800b003a 0x5c00d82550052 0x1434508400b8bca 0xa600580170037) (w 0x3cbc3dd88811801 0x1b0408983a9064a 0x13a44be82090e92 0x8fc0838de70dee))))) (q (q (q (q (w 0x369c2ac8cdb03c2 0x27e400b8721195e 0x2c01a80290ba6 0x37bc462404d8006) (w 0x23a451880590f86 0x27e41048117064a 0xd402680210ba6 0x5c00581130052)) (q (w 0x2de014805f0752 0x3aa06bc05f0051 0xd9c46280e38202 0x8400b8e370032) (w 0x84408f8035009a 0xa400580b712fa 0x74361809c8033 0x23a402c88c506fe))) (q (q (w 0x2dc4be80170032 0xd402680210016 0x22c12c409d8052 0x47c2e981310676) (w 0xe7404e408b8422 0x6447480590116 0x25f40148035009a 0x255406b800b016e)) (q (w 0x81c005c0170016 0x29f41f7820e802f 0x1aea00cc0cf0862 0x279a014c00317b6) (w 0x1360018975002e 0xb2c00b8c3d1325 0xcc4079409d8016 0x2de00580350256)))) (q (q (q (w 0x35e01a85110111 0x77c0c840b7816e 0x1f341ec81ad1192 0xd44f885cd10c2) (w 0x2c05b82cb018e 0x62072c0030752 0x37cc4538885036a 0x15b40b18577006a)) (q (w 0x6b40698035082e 0x291428483d906ce 0x216442b87cd1042 0x17343f489bb10c2) (w 0x5c07280b10d26 0x31c01a85950752 0x2dc64f800b0596 0x5a4272401981ae))) (q (q (w 0x1fdc21880e907de 0x30941d8877b0712 0x91433f888110f2 0x329409f84b9058e) (w 0x228448481f50216 0x15dc2ce88eb07d2 0x4ac4df869f140a 0x8344f785a3006a)) (q (w 0x2c1d48629103a 0x5fc3e140b18006 0x1c0a1800b0162 0xc22058c01912fe) (w 0x2c05bc035015a 0x291416b830881a7 0xd406987c31462 0x6600c80b112fe)))))) (q (q (q (q (q (w 0x37c4b740b18ce2 0x18c41b6837d03be 0x9f46a888591162 0x2cdc2e681150fde) (w 0x193401a81c712ea 0x1a4436180070016 0x6406380b10006 0x8ec0e083a48163)) (q (w 0x1c9c01a812b137e 0x1bf4005864d0db6 0x34e005859d1142 0x10dc7378ae103c5) (w 0x1f145228a331872 0x180c34c86c30f86 0x77c4df80d30016 0x28144bf83a90142))) (q (q (w 0x31c00c80b113de 0x660018035000e 0x3bc09083671949 0x1a1c2f7806e8143) (w 0x208431485a3052e 0x215c5228acb10b2 0x1a942e6885f108e 0x2840c8406f8016)) (q (w 0x15dc01a40b183f2 0x2c05880ad0066 0x4ac01440b18032 0x1a9405887c71586) (w 0x2dc05040b1806a 0x2c409980190016 0x3a050c0350b2a 0x2f3c52681f100d2)))) (q (q (q (w 0x85c0c4833b0206 0x3344df817b118e 0x90409d81f901de 0x15cc15a4069823e) (w 0x1bf40948d1b044e 0xd408f800b0c9a 0x76479b88a0816f 0x3c40e780f90382)) (q (w 0x31e00580350ac2 0x1cc0c081050109 0x10c4674803e810b 0xdac04288a100fe) (w 0x31c4638e5f06f6 0xb2c67a89a506ce 0x4ac4df89ef0016 0xfe00183cd006a))) (q (q (w 0x21203fc145018d 0x33d479b81dd0766 0x9a2063c00b0596 0x2f3405b83cd185a) (w 0x97c04240cd806a 0x31c0ee86750cde 0x397c06688a11e6e 0xf3401f807f118e)) (q (w 0x9bc1d789fb016e 0xc8c0e3801d023e 0x33d452287c5134a 0x4ac4df878b0596) (w 0x30942b68163179a 0x1a43e18acb13de 0x4cc05087c70ec2 0x64058800b0b2a))))) (q (q (q (q (w 0xd41848003006a 0x7e4126403f8162 0x3a2c06840698006 0x4547378d511d02) (w 0x170c21b80690c06 0x2084519884719ca 0x218442c885f0f9a 0x2c01a802903ae)) (q (w 0x1b6c19181c7003a 0xfc34886a50d86 0xa6001801903f2 0x25c06f857711c1) (w 0x1fa419181c7006a 0x23fc1b681ed04b6 0x1f3478c86910596 0x170c00c801d10c2))) (q (q (w 0x1a9476488591042 0x2c014803f0db6 0x3407f40298006 0xdfc4638043000a) (w 0x4ec0738b4106ce 0x7432686fd0482 0x27bc30186990d86 0x3a2a002c0030016)) (q (w 0x211c7378e811cf6 0x2b43e287c91466 0x4ac4df857711d6 0x7417589a5006a) (w 0x1416583ed0d86 0x2c4f786030d32 0x71c01f80290006 0x18da002c0190646)))) (q (q (q (w 0x2b44bb87c30216 0x3ea006c00b05e6 0x9a00cc96f002e 0x2352013c035002e) (w 0x3401380298aee 0x84390805f03c2 0x12006c0350ba6 0x33d45cf402780be)) (q (w 0x1e2c358810b05d6 0x25dc1f389e71462 0x2b456d87c30f8e 0xb2c36181a5075e) (w 0x279a01fc0030016 0xc0058975006e 0x1e2467a810e806f 0x2fd43cb80df0f66))) (q (q (w 0xdf40ef86310c5e 0x264c04e847507ce 0xd435883a9002e 0x180c1f686db0c9a) (w 0xa400582cb0d32 0x1c013803f006e 0x1b0c01a86b90ba6 0x238200bc005001a)) (q (w 0x174c4f3826f043e 0x5c02f82cb003a 0x9e001800b000a 0x211c73781e306b9) (w 0x1f244ca89b71466 0xebc0568dcb0f8a 0xb2c544860307da 0x2a014c0030016))))))))) (q (q (q (q (q (q (q (w 0x3402f80270462 0xbac014802b000a 0x17c009803d004e 0xc8c108801d038e) (w 0x174c00686c3002e 0x1601a8595000a 0x216c1098045026d 0x4fc15f82c706aa)) (q (w 0x20dc466810b0e62 0xd44e989cb034a 0x215c52288610f76 0x274434986b10d76) (w 0x2c00289c700d6 0x2d44061400d8006 0x1641c880a9035a 0x216c0df84b9026e))) (q (q (w 0x20c3e6800d11ba 0x26ec35d889510c2 0x1ac4e989d10d26 0x144e3800b006a) (w 0x3600183a90d62 0x341d481fb13a1 0x11f40ea4013800a 0x203c00f82c706da)) (q (w 0x168c65e83cb1b96 0x4c2e989c90c52 0x2c00686c30c06 0xea400289cb138e) (w 0x2af406a400d8006 0xf34459828b0122 0x6d425c80cf047a 0x6fc005864d0ac2)))) (q (q (q (w 0x274a009c003006a 0x6b445c801303f6 0x1f342848b2106ce 0x327c44a88dd10c2) (w 0x1a4c4dd87e90d76 0x35944e4824b0ba6 0x1ac41d4800d0596 0x144e3800b12e2)) (q (w 0xcc44e4400d8006 0x1aec43087cd00de 0x1ac4e886a50d26 0xc8c00289cb138e) (w 0x4e001800d003a 0x2fac06f80e31361 0x18c41b3836d06fa 0x1fbc13e88591aa2))) (q (q (w 0x272c4c486a50d76 0x1b0c0068241023e 0x2c00986030d32 0x5e0018005138e) (w 0x372c1b6837d0915 0x80419d839d1682 0x18a42d183cb1822 0x180c00b824b0d5a)) (q (w 0x90400986c30d32 0x144e589c70016 0x3400e811f0646 0x1f7456c40138006) (w 0x196c343847d0bf6 0x272c31485a315fa 0x215c56588591042 0x1f341ec885f108e))))) (q (q (q (q (w 0x1a4c35286bb10c2 0x144e3806b13a2 0x7400580130596 0x6ca00bc003001a) (w 0x237400b89c91e62 0x1f341ec839d0fd2 0x7434986bb10c2 0x274c03589d10d4a)) (q (w 0x3408f800b0596 0x4c00289c7006a 0x24c4d840178006 0x2fac29381e3037a) (w 0x23fc13c88dd06ce 0xd435287ef0fd2 0xbac08f89cb1312 0xfb4361800d003a))) (q (q (w 0x144e386990c06 0x5c00580130596 0xd9c0ba40278006 0x2744125809514aa) (w 0x4c1658017004e 0x1bf400289c7001a 0x1434002c0030016 0x27bc2e9804c801b)) (q (w 0x27bc02f8003001a 0x95a009c003001a 0x19c440809f0ef6 0x2c475812f1a7e) (w 0x344bf800509e6 0x2a425c83b8802f 0x1c1c2ce82b91142 0x3401a8c3f0f86)))) (q (q (q (w 0x5c00586290752 0x9142de8201080e 0x1abc31485a3103a 0xbc08983a90026) (w 0x4dc005864d014e 0xd4006800512fe 0x1ec19889fb0006 0x3411f8017826e)) (q (w 0x32bc00b4027806a 0x5e0068035004e 0x16b43f8802d0011 0x208424f8c731952) (w 0x21e416787430f76 0x2d2c6e5801f1102 0x1b0c01a85950752 0x18a402d86030d32))) (q (q (w 0x2c65e840d0b46 0x940e84009800a 0x34002864d006a 0x23aa00fc1010016) (w 0x3401a801f00b2 0xbc1bf8b40803f 0x25fc1d4801f118e 0x1a64361823f003f)) (q (w 0x3400b81330c06 0x4c00580350b2a 0x1a64361801e804b 0x3400b81330c06) (w 0x4c00580350b2a 0x16c45e38cac803f 0xfbc07581d906ce 0x1f4278868d03fe)))))) (q (q (q (q (q (w 0xd4005855b0202 0x30f40d685fe804f 0xea40898009117e 0x4cc30180050d5e) (w 0x2c01a8595001a 0x32f4661880e8013 0x25e44bb886514aa 0x174c01380091876)) (q (w 0x5c0998025003e 0x1400580350b2a 0x260098007001a 0x15ec115812f00cd) (w 0x108c21682530922 0x3c141fb8dd30736 0x41c1358cdb1b02 0x327c2e98da70e42))) (q (q (w 0x14279800b0c9a 0x5e00180350ab2 0x25fc01781131a9d 0x1400b8caf040a) (w 0x241658035001a 0x6f406540178016 0x238c2ad807d06ce 0xb2c6b2809d1326)) (q (w 0x165400681330016 0x25da00fc0350ba6 0x4c2e9801f0462 0x3400b813303a2) (w 0x1400582cb0b2a 0x231a00fc0350012 0x264c1bf802580b2 0x74400f897f11d6)))) (q (q (q (w 0x2416580170266 0x2c01a85950026 0x12004c00d000a 0x17c004800d04aa) (w 0x2428380188027 0x260098005001a 0xa6457a8f3500a5 0x6340c7814f029a)) (q (w 0x21f4204877b108e 0x34fc5df89531102 0xc8c00589fb0c52 0x744f789a5140a) (w 0x4341d78205118e 0x47c139804b11d6 0x141c4df80090482 0x3401a85950266))) (q (q (w 0x4e1988003000a 0x2c009864d05b9 0xb8427c40178006 0x6343398cf50296) (w 0x1dd45178a450f16 0x2b431787c30f8e 0x1abc1d7810d176a 0xb2c004801d000a)) (q (w 0x1045a340198016 0x1a0c37c86011d02 0x1f2468b8a45108e 0xf6413380730f86) (w 0xe7415588a102f6 0x48c79889250446 0x89c20d80190066 0x231c02280170b72))))) (q (q (q (q (w 0x1abc32680a7026e 0x27bc502811f0646 0x4cc2ac8009003a 0x1428389bf0b2a) (w 0x4c01a800d0596 0x203a009c0030016 0x23c4fd8179073a 0x23ac0598e5d0662)) (q (w 0x140058055070e 0x4c36d800d13de 0x24120811f04e6 0x1400682550006) (w 0x2c16581d0802f 0x6600b8013000a 0xdfc5d98a651959 0x2c009800d13de))) (q (q (w 0x23ac0128003002e 0x95401a800d0032 0x4ca009c00d000a 0x3401a8595195e) (w 0x3600480130422 0x5ca00bc05f0025 0x2f4c07887c7160a 0xf340ba8367180a)) (q (w 0x8b443188e1023a 0x5ac098833b0402 0x174c08f8adb073a 0x310436d80130422) (w 0x1400b800b0596 0xc004801d001a 0x30f41ce8b408033 0x1b6c10880270116)))) (q (q (q (w 0x2400e80170d86 0x644f386030d32 0x3400580130ba6 0x1400c80870006) (w 0x372002c0130ba6 0x1400189ef0a1a 0x144ee8cf68013 0x144569805c8017)) (q (w 0x26c05e8df506ce 0x98c28680050172 0x8e402e400d800a 0x15f40284013800a) (w 0x1434002801313aa 0x173443087cd001a 0x4e00485b9032a 0x28644e88c93142d))) (q (q (w 0x3b200bc0050026 0x274450c80198aea 0x5c0098005049e 0x70a00fc50b002f) (w 0x8642be80bf05a6 0x7240a0810700f6 0x4dc000812502a6 0x15645698dfb0e2e)) (q (w 0x28640ac801f13c2 0x285c00b84f31ad2 0x1342009c0050026 0x40403e82a30af2) (w 0x1409589d5002f 0x116401683f4803f 0x180c6548d8703d2 0x38a43ea81590222))))))) (q (q (q (q (q (q (w 0x2eac6f6837304da 0x7c0238beb035a 0x1a642d184dd0256 0x208443087cd009e) (w 0x98c00285cd10b2 0x242dc81950026 0x1428980c10136 0x96123819e803f)) (q (w 0x13ac681811b09b1 0x17fa013c26b079a 0x23ac3018103074e 0x10642c48a111ac2) (w 0x231c1bf80271a3a 0x161412881b7004a 0x1b6c09581a7099e 0x960028a1913a2))) (q (q (w 0x9e307837d0bfd 0x25fc35a80250f7d 0x16940048013003e 0x942012c0030b72) (w 0x274450c80250aea 0x143400fc005003e 0x284430185fe804b 0x4040ac8dfa8053)) (q (w 0xe9c0ac80288057 0x231c1bf88eb07d2 0x15f40028a190056 0x240408507049e) (w 0x28642dc82950026 0x7c012897f0226 0x64c5bf4009800a 0x88419d4013879a)))) (q (q (q (w 0x2e44ea812d0316 0x14340028241023e 0x1d200fc00903f2 0x96120811f0786) (w 0x86c009c26b0025 0x11c246839d0676 0x49c05e8025032e 0x1a9c2dc85a513aa)) (q (w 0x47c120827303f2 0x7c2868003000a 0x7e00282630012 0x8840f7800f02b9) (w 0x86c19f833b00ae 0x47c13981970026 0x972007c0250482 0x2864007824f0032))) (q (q (w 0x16e42d28009003e 0x93c2838003000a 0x2400f8a19001e 0xc00285b90b4a) (w 0x2419880b48013 0x50a007c50d000a 0x2602f800f0012 0x3e00289171429)) (q (w 0x8a009ca2b0011 0x1f41b28c9f0d1a 0x241a00cc0090202 0x285451e80050256) (w 0x3e002800f13ca 0x20400480030075 0x7c28289e0803f 0xa5c005402380a2))))) (q (q (q (q (w 0x22d403688dc8017 0x22e434980b906fe 0x2244e885f5138e 0x9600180050256) (w 0xa62f280190a1a 0x1d8403880e1028d 0xb3401387c70cbe 0xdfc1d38a1d00ca)) (q (w 0x5343ac40278012 0x348431c818d1076 0x1ee44178779038a 0x173c4fd8dc70f6e) (w 0x27bc50282c30576 0x2400283a70226 0x371c062402b8006 0xac1e887c31462))) (q (q (w 0x4940cd88eb074e 0x2ec50b837f0e3a 0x242f288c70256 0x94014897f0afa) (w 0x3c2f28c9f0032 0x10c200cc0090046 0xf44203823715ce 0x1d943e18c7d028e)) (q (w 0x1ee45188821105e 0x31bc03c8ecf0f6e 0x44c47481c3074e 0x66c10489ed0b46) (w 0xdfc2be80030012 0x231456980210d32 0x41c4fc812502c6 0x15bc06c810104d6)))) (q (q (q (w 0x37ec2e98ced0e36 0xe40ad850d1422 0x3c00c89ed12fa 0x6600180230256) (w 0x8d41a180db16b5 0x20ec00582010416 0x2b2c2e787591392 0xb0c63587cd0ece)) (q (w 0x215c1ce83ab0742 0x1aec24688ff10c2 0x71c064801d023e 0xc00489c70646) (w 0x22e446e8099000a 0x1462b80b917d6 0x6e4095850d0006 0x8c00c857d002e))) (q (q (w 0x7dc6df400b801e 0xa61fb8e7c804b 0x39f438782770029 0xef411081070232) (w 0xa45dd806317a2 0x2c012826b00f2 0x49400b857d0386 0x640fb811f0e3a)) (q (w 0xe2005c023001e 0x640fb800b0036 0x93a005c023001e 0x2e002800b170a) (w 0x74a007ca6b02f9 0x7c0184015853e 0x275456980b8802f 0xd9c2868019800a)))))) (q (q (q (q (q (w 0x1641c881ad11fe 0x173443087cd001a 0x4ac5a7822f0d26 0x106c0678066801b) (w 0x70c09782250156 0x4942be81db05ba 0x409b86cf01ea 0x4cc6fd87170ab2)) (q (w 0x2409585951432 0x193400680050006 0x23ba000c0090596 0x367c00980110af6) (w 0x379c0cd898313fe 0x362408385a115a6 0x32bc3908da7042a 0x840358559026e))) (q (q (w 0x193409580010ba6 0x2400180050596 0xb7432082a48003 0x6438b815102f6) (w 0x2409589d50172 0x193428680050006 0x3600b800b0002 0x1c5c56981070305)) (q (w 0x165450c81331bf6 0x4326800d000a 0x32ba006c00b002e 0x400680210422) (w 0x1da000c0170016 0x2c165808903ea 0x143400480050b2a 0x3b2443087cd1766)))) (q (q (q (w 0x922006c0090016 0x29ac423802d1cf6 0x14fc3e287c911ea 0xdfc3858bb30a5e) (w 0x37ec3018101118e 0x286400cca0513de 0xb2c3268b4f001a 0x5c095800b0002)) (q (w 0x3600280030012 0x29405181011171 0x19344ea824b138e 0xc00486b90256) (w 0x164477401b800a 0x28c10488cb03ca 0x1c4f9898313fe 0x7e0018009000a))) (q (q (w 0x22fc45880130dd9 0x9c4f340238ba6 0x4e001810d0026 0x1c4ba80a312ed) (w 0x2382012c0030012 0x52013c0030afa 0x2ddc73d85ff03ba 0x9c30180a314d6)) (q (w 0x9408982330026 0x1f143e488471e8a 0x66c011837f1766 0x1c6c05281250202) (w 0x174c00d8e93003e 0xb2c3268007001a 0x140058001002e 0x2862003c0030012))))) (q (q (q (q (w 0x1409589d50a1a 0x10740dd89c8801b 0x2574344801107de 0x1f44978af309e2) (w 0x4ac4e381010ab6 0x19bc67540118006 0x2fac5d988ff0f8a 0x1a4430180111172)) (q (w 0x4ac16589d1138e 0xc004801d001a 0x4428680188023 0x5c165864d001a) (w 0x24003800b0002 0x6a4465400d8006 0x26b44f980610146 0x342e981f713fe))) (q (q (w 0x2c0008017000e 0x60018009000a 0x16942ba86cf09b5 0x23446d40078006) (w 0x270405181e5116e 0x58c4b78209000e 0x15bc67681f7027a 0x174c00b871b014a)) (q (w 0x270c07d89b5130a 0x1934000824f0092 0x1400180090016 0x2862003c4dd0003) (w 0x2e00280071096 0x2c006c575002d 0x442e280008023 0x1e003800b02ae)))) (q (q (q (w 0x24279803b13c9 0x23ba005c0050006 0x82450a857703ca 0x27fc00280091306) (w 0x1c00585e50ba6 0xd9c0074011800a 0x47c0b980eb03b2 0x3e0048211003a)) (q (w 0x2f0c0b881fd02c9 0x3dc09481310312 0x232c2bb800f01e2 0x84465780210146) (w 0x179450a800b0022 0x174c4d689f313fe 0x140018009000e 0x23446e400b801a))) (q (q (w 0x180c32381e51172 0x15bc4e7820902c6 0x33b410885e512e2 0x275412589c70e36) (w 0x1c00580af0d72 0xc0008009002e 0x8507000a 0x0)) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  intro h12 h28 h32 h44 h64 h76 h100 h111 h116 h122 h123
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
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
  have u47 := (R u111 Z2382 111)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2752789 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3722,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z936,Z4154,Z936,Z936⟩,Z1755,Z2753⟩,⟨⟨(R u100 Z183 100),Z3886,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1107 85),(R u37 Z1962 37),(R u57 Z2929 57)⟩,⟨⟨(R Z507 u76 76),Z3991,(R Z507 u76 76),(R Z507 u76 76)⟩,(R Z1310 u28 28),(R u111 Z2214 111),(R Z3233 u64 64)⟩,⟨⟨Z721,Z4063,Z721,Z721⟩,Z1517,(R u111 Z2421 111),Z3495⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3776,(R u1 Z37 1),(R u1 Z37 1)⟩,Z979,Z1817,Z2799⟩,⟨⟨Z305,Z3915,Z305,Z305⟩,(R u21 Z1145 21),(R Z2034 u36 36),(R u57 Z2955 57)⟩,⟨⟨Z554,Z4009,Z554,Z554⟩,(R Z1340 u122 122),(R u111 (R u101 Z2313 101) 111),Z3302⟩,⟨⟨(R u32 Z780 32),Z4095,(R u32 Z780 32),(R u32 Z780 32)⟩,(R u32 Z1556 32),(R Z2487 u108 108),Z3540⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3826,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1015 u28 28) u52 52),(R u101 Z1892 101),Z2850⟩,⟨⟨Z403,Z3955,Z403,Z403⟩,Z1192,Z2064,Z3105⟩,⟨⟨(R u44 (R u12 Z578 12) 44),Z4027,(R u44 (R u12 Z578 12) 44),(R u44 (R u12 Z578 12) 44)⟩,(R Z1392 u123 123),Z2350,Z3331⟩,⟨⟨Z818,Z4122,Z818,Z818⟩,Z1596,(R Z2618 u52 52),Z3610⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3864,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1069 85),(R u37 Z1914 37),(R u116 Z2896 116)⟩,⟨⟨(R u12 Z470 12),Z3973,(R u12 Z470 12),(R u12 Z470 12)⟩,Z1231,(R u44 Z2128 44),Z3178⟩,⟨⟨(R Z668 u69 69),Z4045,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u85 Z1482 85),Z2371,Z3434⟩,⟨⟨Z898,Z4138,Z898,Z898⟩,(R u37 (R u1 Z1672 1) 37),(R u116 Z2688 116),Z3651⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3743,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z945,Z4158,Z945,Z945⟩,Z1782,Z2767⟩,⟨⟨(R Z272 u5 5),Z3899,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1111 85),(R u111 (R u101 Z1986 101) 111),(R u121 Z2942 121)⟩,⟨⟨(R u12 Z517 12),Z3997,(R u12 Z517 12),(R u12 Z517 12)⟩,(R Z1314 u28 28),(R u44 Z2229 44),(R Z3237 u47 47)⟩,⟨⟨Z736,Z4083,Z736,Z736⟩,Z1525,(R u111 Z2427 111),Z3509⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3784,(R u1 Z43 1),(R u1 Z43 1)⟩,Z983,(R u116 (R u100 Z1854 100) 116),Z2811⟩,⟨⟨Z331,Z3941,Z331,Z331⟩,(R u85 Z1158 85),Z2046,(R u57 Z3002 57)⟩,⟨⟨Z558,Z4013,Z558,Z558⟩,(R Z1364 u28 28),Z2332,(R Z3313 u96 96)⟩,⟨⟨(R u32 Z785 32),Z4099,(R u32 Z785 32),(R u32 Z785 32)⟩,(R u32 Z1560 32),Z2560,Z3566⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3830,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u116 Z1033 116),(R u101 Z1898 101),Z2856⟩,⟨⟨(R u1 Z408 1),Z3959,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u32 Z1199 32),(R u57 Z2080 57),(R u57 Z3117 57)⟩,⟨⟨Z618,Z4031,Z618,Z618⟩,Z1429,Z2355,Z3341⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4126,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R Z1603 u96 96),(R u116 Z2675 116),Z3617⟩⟩,⟨⟨⟨Z141,Z3874,Z141,Z141⟩,(R u21 Z1077 21),(R u101 Z1934 101),(R u57 Z2915 57)⟩,⟨⟨(R u12 Z474 12),Z3977,(R u12 Z474 12),(R u12 Z474 12)⟩,(R u57 Z1245 57),(R (R Z2164 u108 108) u122 122),(R Z3182 u64 64)⟩,⟨⟨Z681,Z4049,Z681,Z681⟩,(R u32 Z1501 32),Z2375,Z3445⟩,⟨⟨Z904,Z4142,Z904,Z904⟩,(R u101 (R u65 Z1698 65) 101),(R u116 (R u100 Z2692 100) 116),Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z957,Z4162,Z957,Z957⟩,(R Z1788 u36 36),Z2777⟩,⟨⟨Z287,Z3905,Z287,Z287⟩,(R u21 Z1130 21),(R u111 (R u101 Z1999 101) 111),(R u57 Z2947 57)⟩,⟨⟨(R u12 Z521 12),Z4001,(R u12 Z521 12),(R u12 Z521 12)⟩,Z1325,(R u44 (R u12 Z2239 12) 44),(R Z3259 u123 123)⟩,⟨⟨(R u111 Z757 111),Z4087,(R u111 Z757 111),(R u111 Z757 111)⟩,Z1543,(R u111 Z2432 111),Z3515⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3791,(R u65 Z63 65),(R u65 Z63 65)⟩,Z990,(R (R u100 Z1866 100) u108 108),Z2815⟩,⟨⟨Z335,Z3945,Z335,Z335⟩,(R u85 Z1168 85),(R u100 Z2050 100),(R u57 Z3012 57)⟩,⟨⟨(R Z563 u76 76),Z4017,(R Z563 u76 76),(R Z563 u76 76)⟩,Z1368,Z2341,Z3318⟩,⟨⟨(R u32 Z791 32),Z4114,(R u32 Z791 32),(R u32 Z791 32)⟩,Z1566,(R Z2567 u52 52),Z3572⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3835,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1906 37),Z2863⟩,⟨⟨(R u65 Z441 65),Z3963,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1205,(R u121 Z2096 121),(R u121 Z3137 121)⟩,⟨⟨Z631,Z4036,Z631,Z631⟩,(R (R Z1445 u76 76) u96 96),Z2361,Z3378⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4130,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u32 (R Z1627 u28 28) 32),(R u116 Z2680 116),Z3632⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3878,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u21 Z1083 21),(R u101 Z1938 101),(R u57 Z2920 57)⟩,⟨⟨Z491,Z3981,Z491,Z491⟩,(R u121 Z1268 121),(R (R Z2169 u108 108) u122 122),Z3200⟩,⟨⟨Z702,Z4055,Z702,Z702⟩,Z1507,(R u111 Z2412 111),Z3456⟩,⟨⟨Z923,Z4146,Z923,Z923⟩,Z1729,(R u37 (R u21 Z2710 21) 37),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3762,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z968,Z4166,Z968,Z968⟩,(R u100 Z1800 100),Z2794⟩,⟨⟨Z293,Z3910,Z293,Z293⟩,(R u21 Z1141 21),Z2025,(R u57 Z2951 57)⟩,⟨⟨Z532,Z4005,Z532,Z532⟩,(R Z1336 u122 122),(R u37 Z2281 37),Z3295⟩,⟨⟨Z771,Z4091,Z771,Z771⟩,(R Z1547 u96 96),(R (R Z2459 u47 47) u64 64),Z3522⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3817,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1010 u28 28),(R u37 (R Z1888 u5 5) 37),Z2830⟩,⟨⟨Z379,Z3951,Z379,Z379⟩,Z1182,(R u100 Z2055 100),Z3052⟩,⟨⟨(R u12 Z570 12),Z4023,(R u12 Z570 12),(R u12 Z570 12)⟩,Z1384,Z2345,Z3325⟩,⟨⟨(R u32 Z797 32),Z4118,(R u32 Z797 32),(R u32 Z797 32)⟩,Z1579,Z2594,Z3578⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3859,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1064 85),(R u37 Z1910 37),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z459,Z3968,Z459,Z459⟩,Z1224,(R u121 Z2109 121),Z3155⟩,⟨⟨Z647,Z4041,Z647,Z647⟩,(R u21 Z1455 21),Z2367,Z3403⟩,⟨⟨Z883,Z4134,Z883,Z883⟩,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R u116 Z2684 116),Z3642⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3882,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1103 85),Z1957,(R u57 Z2924 57)⟩,⟨⟨Z503,Z3985,Z503,Z503⟩,Z1288,(R Z2196 u47 47),(R Z3209 u122 122)⟩,⟨⟨Z715,Z4059,Z715,Z715⟩,(R u32 Z1513 32),(R u111 Z2416 111),Z3465⟩,⟨⟨Z929,Z4150,Z929,Z929⟩,(R u100 Z1750 100),(R u101 (R u85 Z2736 85) 101),Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3724,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z941,Z4155,Z941,Z941⟩,Z1758,Z2764⟩,⟨⟨(R u100 Z186 100),Z3896,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1108 85),(R u37 Z1970 37),(R u121 Z2939 121)⟩,⟨⟨Z512,Z3992,Z512,Z512⟩,(R Z1311 u28 28),(R (R Z2220 u108 108) u123 123),(R (R Z3234 u47 47) u64 64)⟩,⟨⟨Z722,Z4064,Z722,Z722⟩,Z1518,(R u111 Z2424 111),Z3500⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3778,(R u1 Z38 1),(R u1 Z38 1)⟩,Z980,(R u116 (R u100 Z1847 100) 116),Z2802⟩,⟨⟨Z308,Z3916,Z308,Z308⟩,Z1154,(R u100 Z2042 100),(R u57 Z2956 57)⟩,⟨⟨Z555,Z4010,Z555,Z555⟩,Z1341,(R u111 (R u101 Z2316 101) 111),Z3304⟩,⟨⟨(R u12 Z782 12),Z4096,(R u12 Z782 12),(R u12 Z782 12)⟩,(R u32 Z1557 32),(R u57 Z2490 57),Z3545⟩⟩,⟨⟨⟨Z87,Z3827,Z87,Z87⟩,(R u116 Z1019 116),(R u101 Z1894 101),Z2851⟩,⟨⟨Z404,Z3956,Z404,Z404⟩,(R u32 Z1193 32),(R u57 Z2070 57),(R u57 Z3106 57)⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z4028,(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,(R Z1393 u123 123),Z2351,Z3333⟩,⟨⟨(R (R Z824 u76 76) u96 96),Z4123,(R (R Z824 u76 76) u96 96),(R (R Z824 u76 76) u96 96)⟩,Z1597,Z2620,Z3614⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3866,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1073 85),(R u37 Z1915 37),(R u116 Z2903 116)⟩,⟨⟨(R u12 Z471 12),Z3974,(R u12 Z471 12),(R u12 Z471 12)⟩,Z1235,Z2135,(R Z3179 u64 64)⟩,⟨⟨(R Z670 u69 69),Z4046,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u85 Z1488 85),Z2372,Z3436⟩,⟨⟨Z899,Z4139,Z899,Z899⟩,(R u37 (R u1 Z1677 1) 37),(R u116 (R u100 Z2689 100) 116),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3745,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z946,Z4159,Z946,Z946⟩,Z1783,Z2768⟩,⟨⟨Z284,Z3900,Z284,Z284⟩,(R u85 Z1112 85),(R u101 Z1988 101),(R u121 Z2943 121)⟩,⟨⟨(R u12 Z518 12),Z3998,(R u12 Z518 12),(R u12 Z518 12)⟩,Z1315,(R u44 (R u12 Z2230 12) 44),(R u111 Z3240 111)⟩,⟨⟨(R Z746 u47 47),Z4084,(R Z746 u47 47),(R Z746 u47 47)⟩,Z1532,(R u111 Z2428 111),Z3510⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3786,(R u1 Z44 1),(R u1 Z44 1)⟩,Z984,(R u116 (R u100 Z1856 100) 116),Z2812⟩,⟨⟨Z332,Z3942,Z332,Z332⟩,(R u85 Z1159 85),Z2047,(R u57 Z3003 57)⟩,⟨⟨(R Z559 u76 76),Z4014,(R Z559 u76 76),(R Z559 u76 76)⟩,(R Z1365 u28 28),Z2333,(R Z3314 u96 96)⟩,⟨⟨(R u32 Z787 32),Z4100,(R u32 Z787 32),(R u32 Z787 32)⟩,(R u32 Z1561 32),(R Z2562 u52 52),Z3568⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3831,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u116 Z1035 116),(R u101 Z1901 101),Z2858⟩,⟨⟨Z429,Z3960,Z429,Z429⟩,(R u32 Z1200 32),(R u57 Z2083 57),(R u57 Z3118 57)⟩,⟨⟨Z619,Z4032,Z619,Z619⟩,Z1435,Z2356,Z3351⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4127,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u32 Z1608 32),(R u116 (R u100 Z2676 100) 116),Z3618⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3875,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u21 Z1078 21),(R u101 Z1935 101),(R u57 Z2917 57)⟩,⟨⟨(R u12 Z475 12),Z3978,(R u12 Z475 12),(R u12 Z475 12)⟩,(R u57 Z1248 57),(R (R Z2166 u108 108) u122 122),(R Z3184 u64 64)⟩,⟨⟨Z687,Z4051,Z687,Z687⟩,(R u32 Z1503 32),Z2379,Z3446⟩,⟨⟨Z906,Z4143,Z906,Z906⟩,(R u101 (R u65 Z1703 65) 101),(R u116 (R u100 Z2693 100) 116),Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3758,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z959,Z4163,Z959,Z959⟩,(R u100 Z1796 100),Z2778⟩,⟨⟨Z288,Z3907,Z288,Z288⟩,(R u21 Z1131 21),Z2011,(R u57 Z2948 57)⟩,⟨⟨(R u12 Z522 12),Z4002,(R u12 Z522 12),(R u12 Z522 12)⟩,Z1326,(R u44 (R u12 Z2242 12) 44),Z3291⟩,⟨⟨(R u111 Z760 111),Z4088,(R u111 Z760 111),(R u111 Z760 111)⟩,Z1544,(R u111 Z2433 111),Z3517⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3792,(R u65 Z64 65),(R u65 Z64 65)⟩,Z992,(R u37 Z1875 37),Z2823⟩,⟨⟨(R Z352 u69 69),Z3947,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1169 85),Z2051,(R u57 Z3013 57)⟩,⟨⟨(R u12 Z566 12),Z4018,(R u12 Z566 12),(R u12 Z566 12)⟩,Z1370,Z2342,Z3319⟩,⟨⟨(R u32 Z793 32),Z4115,(R u32 Z793 32),(R u32 Z793 32)⟩,Z1569,(R u116 Z2579 116),Z3574⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3841,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1060 85),(R u37 Z1907 37),Z2869⟩,⟨⟨(R u65 Z443 65),Z3964,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1214,(R u121 Z2100 121),(R u121 Z3138 121)⟩,⟨⟨(R Z643 u5 5),Z4037,(R Z643 u5 5),(R Z643 u5 5)⟩,(R (R Z1446 u76 76) u96 96),Z2362,Z3384⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4131,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u116 (R u100 Z2681 100) 116),Z3635⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3879,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u21 Z1085 21),(R u101 Z1939 101),(R u57 Z2921 57)⟩,⟨⟨Z492,Z3982,Z492,Z492⟩,(R u121 Z1271 121),Z2170,(R Z3205 u122 122)⟩,⟨⟨Z708,Z4056,Z708,Z708⟩,Z1510,(R u111 Z2413 111),Z3458⟩,⟨⟨Z924,Z4147,Z924,Z924⟩,Z1732,(R u37 (R u21 Z2716 21) 37),Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3763,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z970,Z4167,Z970,Z970⟩,(R u100 Z1801 100),Z2795⟩,⟨⟨(R Z296 u69 69),Z3911,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1142 21),Z2027,(R u57 Z2952 57)⟩,⟨⟨Z538,Z4006,Z538,Z538⟩,(R Z1337 u122 122),(R u111 (R u101 Z2304 101) 111),Z3296⟩,⟨⟨Z777,Z4092,Z777,Z777⟩,(R Z1550 u96 96),(R u111 Z2464 111),Z3524⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3820,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1011 u28 28) u52 52),(R u101 Z1889 101),Z2832⟩,⟨⟨Z400,Z3952,Z400,Z400⟩,(R u32 Z1187 32),(R u100 Z2056 100),(R (R (R Z3074 u28 28) u52 52) u64 64)⟩,⟨⟨(R u44 (R u12 Z572 12) 44),Z4024,(R u44 (R u12 Z572 12) 44),(R u44 (R u12 Z572 12) 44)⟩,(R Z1389 u123 123),Z2346,Z3326⟩,⟨⟨Z805,Z4119,Z805,Z805⟩,Z1591,Z2610,Z3579⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3860,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1065 85),(R u37 Z1911 37),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u12 Z460 12),Z3970,(R u12 Z460 12),(R u12 Z460 12)⟩,Z1227,Z2112,Z3158⟩,⟨⟨Z648,Z4042,Z648,Z648⟩,(R u21 Z1461 21),Z2368,Z3428⟩,⟨⟨Z894,Z4135,Z894,Z894⟩,(R (R u32 (R Z1632 u28 28) 32) u64 64),(R u116 (R u100 Z2685 100) 116),Z3644⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3883,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1104 85),Z1958,(R u57 Z2925 57)⟩,⟨⟨Z504,Z3986,Z504,Z504⟩,Z1293,(R u111 Z2207 111),(R Z3210 u122 122)⟩,⟨⟨Z718,Z4060,Z718,Z718⟩,(R u32 Z1514 32),(R u111 Z2417 111),Z3467⟩,⟨⟨Z930,Z4151,Z930,Z930⟩,(R u100 Z1751 100),(R u101 (R u85 Z2742 85) 101),Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3726,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z943,Z4156,Z943,Z943⟩,Z1763,Z2765⟩,⟨⟨Z247,Z3897,Z247,Z247⟩,(R u85 Z1109 85),(R u37 Z1971 37),(R u121 Z2940 121)⟩,⟨⟨(R u12 Z513 12),Z3995,(R u12 Z513 12),(R u12 Z513 12)⟩,(R Z1312 u28 28),(R u44 Z2226 44),(R (R Z3235 u47 47) u64 64)⟩,⟨⟨Z723,Z4081,Z723,Z723⟩,Z1519,(R u111 Z2425 111),Z3501⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3780,(R u1 Z39 1),(R u1 Z39 1)⟩,Z981,(R u100 Z1848 100),Z2803⟩,⟨⟨Z309,Z3917,Z309,Z309⟩,(R u85 Z1156 85),(R u100 Z2043 100),(R u57 Z3000 57)⟩,⟨⟨Z556,Z4011,Z556,Z556⟩,(R Z1362 u28 28),(R u111 (R u101 Z2317 101) 111),Z3307⟩,⟨⟨(R u32 (R u12 Z783 12) 32),Z4097,(R u32 (R u12 Z783 12) 32),(R u32 (R u12 Z783 12) 32)⟩,(R u32 Z1558 32),Z2537,Z3563⟩⟩,⟨⟨⟨Z88,Z3828,Z88,Z88⟩,(R u116 Z1022 116),(R u101 Z1895 101),Z2852⟩,⟨⟨Z405,Z3957,Z405,Z405⟩,(R u32 Z1196 32),(R u57 Z2074 57),(R u57 Z3111 57)⟩,⟨⟨(R u44 (R u12 Z583 12) 44),Z4029,(R u44 (R u12 Z583 12) 44),(R u44 (R u12 Z583 12) 44)⟩,Z1422,Z2352,Z3337⟩,⟨⟨(R (R Z826 u76 76) u96 96),Z4124,(R (R Z826 u76 76) u96 96),(R (R Z826 u76 76) u96 96)⟩,Z1598,(R Z2646 u123 123),Z3615⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3868,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1932 101),Z2909⟩,⟨⟨(R u12 Z472 12),Z3975,(R u12 Z472 12),(R u12 Z472 12)⟩,(R u57 Z1239 57),Z2142,(R Z3180 u64 64)⟩,⟨⟨Z671,Z4047,Z671,Z671⟩,Z1496,Z2373,Z3437⟩,⟨⟨Z901,Z4140,Z901,Z901⟩,(R u37 (R u1 Z1678 1) 37),(R u116 (R u100 Z2690 100) 116),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3746,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z954,Z4160,Z954,Z954⟩,Z1785,Z2770⟩,⟨⟨Z285,Z3901,Z285,Z285⟩,Z1128,(R u111 (R u101 Z1995 101) 111),(R u121 Z2944 121)⟩,⟨⟨(R u12 Z519 12),Z3999,(R u12 Z519 12),(R u12 Z519 12)⟩,Z1317,(R u44 (R u12 Z2233 12) 44),(R u111 Z3247 111)⟩,⟨⟨(R Z747 u47 47),Z4085,(R Z747 u47 47),(R Z747 u47 47)⟩,Z1533,(R u111 Z2430 111),Z3512⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3787,(R u1 Z45 1),(R u1 Z45 1)⟩,Z985,(R u116 (R u100 Z1860 100) 116),Z2813⟩,⟨⟨Z333,Z3943,Z333,Z333⟩,(R u85 Z1166 85),(R u100 Z2048 100),(R u57 Z3010 57)⟩,⟨⟨(R Z560 u76 76),Z4015,(R Z560 u76 76),(R Z560 u76 76)⟩,(R Z1366 u28 28),Z2335,(R Z3315 u96 96)⟩,⟨⟨(R u32 (R u12 Z789 12) 32),Z4101,(R u32 (R u12 Z789 12) 32),(R u32 (R u12 Z789 12) 32)⟩,(R u32 Z1562 32),(R Z2563 u52 52),Z3569⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3832,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1036,(R u101 (R Z1904 u69 69) 101),Z2859⟩,⟨⟨(R u65 Z434 65),Z3961,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1201,Z2086,(R u57 Z3124 57)⟩,⟨⟨Z621,Z4033,Z621,Z621⟩,(R (R Z1441 u76 76) u96 96),Z2358,Z3353⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4128,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R u32 Z1609 32),(R u116 Z2678 116),Z3619⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3876,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u21 Z1080 21),(R u101 Z1936 101),(R u57 Z2918 57)⟩,⟨⟨Z476,Z3979,Z476,Z476⟩,(R u57 Z1251 57),(R (R Z2167 u108 108) u122 122),Z3187⟩,⟨⟨Z694,Z4052,Z694,Z694⟩,(R u32 Z1504 32),(R u111 Z2409 111),Z3447⟩,⟨⟨Z908,Z4144,Z908,Z908⟩,(R u101 (R u65 Z1704 65) 101),(R u116 Z2695 116),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3759,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z962,Z4164,Z962,Z962⟩,(R u100 Z1798 100),Z2790⟩,⟨⟨Z289,Z3908,Z289,Z289⟩,(R u21 Z1133 21),Z2019,(R u57 Z2949 57)⟩,⟨⟨Z528,Z4003,Z528,Z528⟩,Z1328,(R u44 (R Z2244 u36 36) 44),Z3292⟩,⟨⟨Z761,Z4089,Z761,Z761⟩,Z1545,Z2435,Z3519⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3810,(R u65 Z65 65),(R u65 Z65 65)⟩,Z995,(R u37 Z1879 37),Z2824⟩,⟨⟨Z353,Z3948,Z353,Z353⟩,(R u85 Z1170 85),Z2052,(R u57 Z3014 57)⟩,⟨⟨(R u12 Z567 12),Z4020,(R u12 Z567 12),(R u12 Z567 12)⟩,Z1373,Z2343,Z3321⟩,⟨⟨(R u32 (R u12 Z794 12) 32),Z4116,(R u32 (R u12 Z794 12) 32),(R u32 (R u12 Z794 12) 32)⟩,Z1571,(R u116 Z2580 116),Z3575⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3854,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1061 85),(R u37 Z1908 37),Z2875⟩,⟨⟨(R u65 Z446 65),Z3965,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1218,(R u121 Z2102 121),(R u121 Z3143 121)⟩,⟨⟨(R Z644 u5 5),Z4039,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u21 Z1449 21),Z2365,Z3395⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4132,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R (R u32 (R Z1629 u28 28) 32) u64 64),(R u116 Z2682 116),Z3639⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3880,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u21 Z1086 21),(R u101 Z1940 101),(R u57 Z2922 57)⟩,⟨⟨Z495,Z3983,Z495,Z495⟩,(R u121 Z1277 121),(R u44 Z2179 44),(R Z3206 u122 122)⟩,⟨⟨Z709,Z4057,Z709,Z709⟩,(R u32 Z1511 32),(R u111 Z2414 111),Z3460⟩,⟨⟨Z926,Z4148,Z926,Z926⟩,(R Z1734 u36 36),(R u37 (R u21 Z2719 21) 37),Z3701⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3764,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z971,Z1810,Z2796⟩,⟨⟨(R Z298 u69 69),Z3913,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1143 21),Z2031,(R u57 Z2953 57)⟩,⟨⟨Z550,Z4007,Z550,Z550⟩,(R Z1338 u122 122),(R u101 Z2310 101),Z3298⟩,⟨⟨(R u12 Z778 12),Z4093,(R u12 Z778 12),(R u12 Z778 12)⟩,Z1553,(R u111 Z2470 111),Z3525⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3823,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z1013 u28 28) u52 52),(R u101 Z1890 101),Z2841⟩,⟨⟨Z401,Z3953,Z401,Z401⟩,(R u32 Z1190 32),Z2057,(R u116 Z3096 116)⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z4025,(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,(R Z1390 u123 123),Z2348,Z3327⟩,⟨⟨Z807,Z4120,Z807,Z807⟩,Z1592,(R Z2615 u52 52),Z3591⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3861,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1066 85),(R u37 Z1912 37),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u12 Z462 12),Z3971,(R u12 Z462 12),(R u12 Z462 12)⟩,(R Z1229 u96 96),Z2117,Z3167⟩,⟨⟨Z650,Z4043,Z650,Z650⟩,Z1470,Z2369,Z3432⟩,⟨⟨Z896,Z4136,Z896,Z896⟩,Z1659,(R u116 Z2686 116),Z3645⟩⟩,⟨⟨⟨Z179,Z3884,Z179,Z179⟩,(R u85 Z1105 85),(R u37 Z1959 37),(R u57 Z2927 57)⟩,⟨⟨Z505,Z3989,Z505,Z505⟩,Z1305,(R u111 Z2209 111),Z3211⟩,⟨⟨Z719,Z4061,Z719,Z719⟩,(R u32 Z1515 32),(R u111 Z2418 111),Z3488⟩,⟨⟨Z932,Z4152,Z932,Z932⟩,(R u100 Z1752 100),(R u101 (R u85 Z2745 85) 101),Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3730,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z944,Z4157,Z944,Z944⟩,Z1765,Z2766⟩,⟨⟨(R Z270 u5 5),Z3898,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1110 85),(R u37 Z1974 37),(R u121 Z2941 121)⟩,⟨⟨(R u12 Z515 12),Z3996,(R u12 Z515 12),(R u12 Z515 12)⟩,Z1313,(R u44 (R u12 Z2227 12) 44),(R (R Z3236 u47 47) u64 64)⟩,⟨⟨Z724,Z4082,Z724,Z724⟩,Z1520,(R u111 Z2426 111),Z3508⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3783,(R u1 Z42 1),(R u1 Z42 1)⟩,Z982,(R u116 (R u100 Z1850 100) 116),Z2806⟩,⟨⟨(R Z323 u5 5),Z3940,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1157 85),(R u100 Z2044 100),(R u57 Z3001 57)⟩,⟨⟨Z557,Z4012,Z557,Z557⟩,(R Z1363 u28 28),Z2329,(R Z3312 u96 96)⟩,⟨⟨(R u12 Z784 12),Z4098,(R u12 Z784 12),(R u12 Z784 12)⟩,(R u32 Z1559 32),Z2541,Z3564⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3829,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1023,(R u101 Z1896 101),Z2855⟩,⟨⟨Z406,Z3958,Z406,Z406⟩,(R u32 Z1197 32),(R u57 Z2076 57),(R u57 Z3112 57)⟩,⟨⟨(R (R u12 Z586 12) u28 28),Z4030,(R (R u12 Z586 12) u28 28),(R (R u12 Z586 12) u28 28)⟩,Z1424,Z2354,Z3339⟩,⟨⟨Z830,Z4125,Z830,Z830⟩,(R Z1600 u96 96),(R u116 Z2674 116),Z3616⟩⟩,⟨⟨⟨Z139,Z3873,Z139,Z139⟩,Z1076,(R u101 Z1933 101),(R u57 Z2914 57)⟩,⟨⟨(R u12 Z473 12),Z3976,(R u12 Z473 12),(R u12 Z473 12)⟩,(R u57 Z1242 57),Z2161,(R Z3181 u64 64)⟩,⟨⟨Z677,Z4048,Z677,Z677⟩,Z1500,Z2374,Z3439⟩,⟨⟨Z903,Z4141,Z903,Z903⟩,(R u101 (R u65 Z1692 65) 101),(R u116 Z2691 116),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3747,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z956,Z4161,Z956,Z956⟩,(R Z1787 u36 36),Z2771⟩,⟨⟨Z286,Z3902,Z286,Z286⟩,Z1129,(R u111 (R u101 Z1998 101) 111),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u12 Z520 12),Z4000,(R u12 Z520 12),(R u12 Z520 12)⟩,Z1319,(R u44 (R u12 Z2236 12) 44),(R u111 Z3257 111)⟩,⟨⟨(R Z749 u47 47),Z4086,(R Z749 u47 47),(R Z749 u47 47)⟩,Z1536,(R u111 Z2431 111),Z3514⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3789,(R u65 Z62 65),(R u65 Z62 65)⟩,Z989,(R u116 (R u100 Z1863 100) 116),Z2814⟩,⟨⟨Z334,Z3944,Z334,Z334⟩,(R u85 Z1167 85),(R u100 Z2049 100),(R u57 Z3011 57)⟩,⟨⟨(R Z561 u76 76),Z4016,(R Z561 u76 76),(R Z561 u76 76)⟩,Z1367,Z2339,Z3317⟩,⟨⟨(R u12 Z790 12),Z4102,(R u12 Z790 12),(R u12 Z790 12)⟩,(R u32 Z1563 32),(R Z2565 u52 52),Z3570⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3833,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1044 21),Z1905,Z2862⟩,⟨⟨(R u65 Z440 65),Z3962,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u32 Z1202 32),(R u121 Z2093 121),(R u121 Z3132 121)⟩,⟨⟨Z622,Z4034,Z622,Z622⟩,(R (R Z1443 u76 76) u96 96),Z2359,Z3372⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4129,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u32 Z1614 32),(R u116 (R u100 Z2679 100) 116),Z3620⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3877,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u21 Z1081 21),(R u101 Z1937 101),(R u57 Z2919 57)⟩,⟨⟨Z478,Z3980,Z478,Z478⟩,(R u121 Z1265 121),(R Z2168 u122 122),Z3188⟩,⟨⟨Z697,Z4054,Z697,Z697⟩,Z1506,(R u111 Z2411 111),Z3452⟩,⟨⟨Z920,Z4145,Z920,Z920⟩,Z1712,Z2700,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3761,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z967,Z4165,Z967,Z967⟩,(R u100 Z1799 100),Z2793⟩,⟨⟨Z291,Z3909,Z291,Z291⟩,(R u21 Z1140 21),Z2021,(R u57 Z2950 57)⟩,⟨⟨Z531,Z4004,Z531,Z531⟩,Z1331,Z2276,Z3293⟩,⟨⟨Z764,Z4090,Z764,Z764⟩,Z1546,(R u44 Z2446 44),Z3521⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3816,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1001,(R u37 Z1882 37),Z2829⟩,⟨⟨Z378,Z3950,Z378,Z378⟩,(R u85 Z1171 85),(R u100 Z2054 100),(R u57 Z3015 57)⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z4021,(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,Z1375,Z2344,Z3322⟩,⟨⟨(R u32 (R u12 Z796 12) 32),Z4117,(R u32 (R u12 Z796 12) 32),(R u32 (R u12 Z796 12) 32)⟩,Z1572,(R Z2592 u122 122),Z3577⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3858,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1062 85),(R u37 Z1909 37),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z455,Z3967,Z455,Z455⟩,Z1220,(R u121 Z2106 121),(R u121 Z3144 121)⟩,⟨⟨Z645,Z4040,Z645,Z645⟩,(R u21 Z1452 21),Z2366,Z3399⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4133,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R (R u32 Z1630 32) u64 64),(R u116 (R u100 Z2683 100) 116),Z3641⟩⟩,⟨⟨⟨Z173,Z3881,Z173,Z173⟩,Z1102,(R u101 Z1941 101),(R u57 Z2923 57)⟩,⟨⟨Z502,Z3984,Z502,Z502⟩,(R u121 Z1280 121),Z2185,(R Z3207 u122 122)⟩,⟨⟨Z711,Z4058,Z711,Z711⟩,(R u32 Z1512 32),(R u111 Z2415 111),Z3462⟩,⟨⟨Z927,Z4149,Z927,Z927⟩,(R u100 Z1749 100),(R u37 (R u21 Z2720 21) 37),Z3708⟩⟩⟩,⟨⟨⟨⟨Z35,Z3775,Z35,Z35⟩,Z972,Z1811,Z2798⟩,⟨⟨Z300,Z3914,Z300,Z300⟩,(R u21 Z1144 21),(R Z2033 u36 36),(R u57 Z2954 57)⟩,⟨⟨Z551,Z4008,Z551,Z551⟩,(R Z1339 u122 122),(R u101 Z2311 101),Z3301⟩,⟨⟨Z779,Z4094,Z779,Z779⟩,(R u32 Z1554 32),(R u111 Z2471 111),Z3534⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3825,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z1014 u28 28) u52 52),(R u101 Z1891 101),Z2849⟩,⟨⟨Z402,Z3954,Z402,Z402⟩,(R u32 Z1191 32),Z2061,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨(R u12 Z576 12),Z4026,(R u12 Z576 12),(R u12 Z576 12)⟩,(R Z1391 u123 123),Z2349,Z3328⟩,⟨⟨Z812,Z4121,Z812,Z812⟩,Z1595,(R Z2616 u52 52),Z3602⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3862,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1068 85),(R u37 Z1913 37),(R u116 Z2886 116)⟩,⟨⟨(R u12 Z463 12),Z3972,(R u12 Z463 12),(R u12 Z463 12)⟩,(R Z1230 u96 96),(R u44 Z2118 44),Z3168⟩,⟨⟨Z656,Z4044,Z656,Z656⟩,(R u85 Z1475 85),Z2370,Z3433⟩,⟨⟨Z897,Z4137,Z897,Z897⟩,(R u37 (R u1 Z1666 1) 37),(R u116 (R u100 Z2687 100) 116),Z3649⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3885,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1106 85),(R u37 Z1961 37),(R u57 Z2928 57)⟩,⟨⟨(R Z506 u76 76),Z3990,(R Z506 u76 76),(R Z506 u76 76)⟩,(R Z1309 u28 28),Z2211,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨Z720,Z4062,Z720,Z720⟩,(R u32 Z1516 32),(R u111 Z2420 111),Z3491⟩,⟨⟨Z933,Z4153,Z933,Z933⟩,(R u100 Z1753 100),(R u101 (R u85 Z2746 85) 101),Z3721⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
