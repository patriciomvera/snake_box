import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1597547) (lf 57349) (lf 57349)) (lf 7583703057) (lf 15101255893) (lf 8389615675)) (node (node (lf 1187857) (lf 17047576702) (lf 1187857) (lf 1187857)) (lf 11732696719070832476190) (lf 140202833862871) (lf 3326211)) (node (lf 990895282651873420) (lf 44535120453641) (lf 62129454243913) (lf 3195211)) (node (lf 57177826181156) (lf 1712209) (lf 110621361578709332567638062) (lf 138548935098396))) (node (node (node (lf 1089541) (lf 139651399532616) (lf 1089541) (lf 1089541)) (lf 32988906012708) (lf 14832853203) (lf 68727664902204)) (node (lf 5570207763) (lf 1630403) (lf 6510329936) (lf 3293463)) (node (lf 122058542669966) (lf 1679555) (lf 128108608659657) (lf 3309923)) (node (lf 1433763) (lf 101553901283135817486237712) (lf 62129856946225) (lf 138549069316126))) (node (node (node (lf 4764917767) (lf 131955757547606) (lf 4764917767) (lf 4764917767)) (lf 8254873627) (lf 139103322218653) (lf 69826438225983)) (node (lf 5838659603) (lf 125908377215173) (lf 59930430971973) (lf 3195179)) (node (lf 1351717) (lf 14832771277) (lf 68727060930661) (lf 3342715)) (node (lf 12684992677) (lf 8855378520966094717072) (lf 9445818464106941382832) (lf 15436374118))) (node (node (node (lf 95118293082253) (lf 15301804132) (lf 95118293082253) (lf 95118293082253)) (lf 11658900734477227884572) (lf 53332690001951) (lf 141304358904033)) (node (lf 120409073901723) (lf 56630687948871) (lf 495453140528414758) (lf 3244351)) (node (lf 6912532487) (lf 5302181903) (lf 132507057627309) (lf 139647641436176)) (node (lf 4058562945784431820814) (lf 5704925252) (lf 2023635) (lf 14362001460)))) (node (node (node (node (lf 286727) (lf 16913031292) (lf 286727) (lf 286727)) (lf 11879686289) (lf 1761481) (lf 114248139091603012690067514)) (node (node (lf 2951695233922430500872) (lf 16912449656) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 17114325167) (lf 140202833862815) (lf 3326217)) (node (lf 34636831121431) (lf 468414498119122952) (lf 7047274569) (lf 3342667)) (node (lf 385069) (lf 53331750412305) (lf 132507192058031) (lf 10603626526))) (node (node (node (lf 2483200005) (lf 126458065109076) (lf 2483200005) (lf 2483200005)) (lf 4228276247) (lf 14698569883) (lf 141304224653533)) (node (lf 14161240211) (lf 46734412161093) (lf 6510215200) (lf 3293467)) (node (lf 1297054836638056464) (lf 1794255) (lf 131957033582792) (lf 3244397)) (node (lf 1053944579064430754) (lf 132506252353743) (lf 4169459615997977296944) (lf 1597603))) (node (node (node (lf 13356032135) (lf 125359358771296) (lf 13356032135) (lf 13356032135)) (lf 12550824091) (lf 139103053652125) (lf 69826371108926)) (node (lf 5838659591) (lf 125908377182341) (lf 468429893160960036) (lf 3326251)) (node (lf 6778429477) (lf 15906480325) (lf 68727060930605) (lf 9664102416)) (node (lf 15906349229) (lf 5839167571) (lf 1007667) (lf 1925283))) (node (node (node (lf 112711552966797) (lf 15772467302) (lf 112711552966797) (lf 112711552966797)) (lf 12684992669) (lf 69825364451415) (lf 17249050865)) (node (lf 33537319477275) (lf 12027736546106405347334) (lf 9076870068535266394310) (lf 3350935)) (node (lf 6912532487) (lf 4058707078566841466894) (lf 8855504637150434525356) (lf 10469408796)) (node (lf 12819226791) (lf 14832804037) (lf 1859795) (lf 876596)))) (node (node (node (node (lf 1335429) (lf 123158724870216) (lf 1335429) (lf 1335429)) (lf 434227) (lf 123159665344712) (lf 17114816731)) (node (lf 114358941237388) (lf 1564861) (lf 140202699579599) (lf 3244303)) (node (lf 52231030431767) (lf 1044949476249747652) (lf 66527500738633) (lf 3277139)) (node (lf 483375) (lf 62128917192781) (lf 140203773452495) (lf 117658348077086))) (node (node (node (lf 13221601413) (lf 14228062292) (lf 13221601413) (lf 13221601413)) (lf 4161159190) (lf 123709890977949) (lf 9445872513900345131196)) (node (lf 29139004465157) (lf 46734143692805) (lf 1859683) (lf 3293473)) (node (lf 303139) (lf 1053962173398220994) (lf 909419) (lf 3244399)) (node (lf 3288702989) (lf 114912724066449) (lf 132507192074417) (lf 14228414548))) (node (node (node (lf 1140924421) (lf 131956428636256) (lf 1140924421) (lf 1140924421)) (lf 33539064504349) (lf 9298167940976811278492) (lf 9445881521099734106302)) (node (lf 32437539397651) (lf 8412670172895966150788) (lf 8707908163813707907236) (lf 3326257)) (node (lf 88255274414894044026257412) (lf 15906480269) (lf 110016382146554406048989228) (lf 117657408552976)) (node (lf 3288719399) (lf 5839151123) (lf 67076786634802) (lf 1335416))) (node (node (node (lf 96217938927759) (lf 139653412798566) (lf 96217938927759) (lf 96217938927759)) (lf 1564735) (lf 52232641437727) (lf 3162371)) (node (lf 33537050976269) (lf 127007083520135) (lf 9076870068535266164902) (lf 3293509)) (node (lf 2617548809) (lf 14027448463) (lf 69826572574823) (lf 117658213859356)) (node (lf 16040583343) (lf 52232641470487) (lf 16980549845) (lf 16912449588)))) (node (node (node (node (lf 1597575) (lf 15772221512) (lf 1597575) (lf 1597575)) (lf 417811) (lf 6376087579) (lf 68727732019261)) (node (lf 114361021636748) (lf 2105533) (lf 9371954918371161194702) (lf 3162391)) (node (lf 104464276209806) (lf 745551) (lf 8121098345) (lf 3318163)) (node (lf 1433773) (lf 62127843385361) (lf 9372026984762365821102) (lf 10604077086))) (node (node (node (lf 1543577607) (lf 125358687682646) (lf 1543577607) (lf 1543577607)) (lf 4094124083) (lf 139103322218709) (lf 9445872510601273245884)) (node (lf 10182836931262867980292) (lf 11953868503918762827780) (lf 1876069) (lf 3260709)) (node (lf 1351843) (lf 7315497029) (lf 1958123) (lf 3342703)) (node (lf 7315234853) (lf 132506252353737) (lf 9445818464107210014928) (lf 15033720928))) (node (node (node (lf 9740205138888510980100) (lf 126459138850916) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 68723570810925) (lf 69825498701915) (lf 9408965512754617893054)) (node (lf 87421711769747) (lf 43435608825863) (lf 1892455) (lf 3309885)) (node (lf 385063) (lf 6376005711) (lf 132507057823949) (lf 15771762704)) (node (lf 3154436111) (lf 14295916691) (lf 2007251) (lf 17046986878))) (node (node (node (lf 113810124955783) (lf 1925240) (lf 113810124955783) (lf 113810124955783)) (lf 4228243487) (lf 105785658228184424664121374) (lf 3252619)) (node (lf 121508719730843) (lf 8486430125394151096454) (lf 66527500755045) (lf 3227975)) (node (lf 3288637449) (lf 16040845519) (lf 69826572574767) (lf 10469859356)) (node (lf 7583703087) (lf 51682885648406) (lf 16577781975) (lf 14362894422))))) (node (node (node (node (node (lf 155653) (lf 1925315) (lf 155653) (lf 155653)) (lf 11216124826914795126800) (lf 1761493) (lf 8523833435)) (node (node (lf 26940249612297) (lf 16107110512) (lf 26940249612297) (lf 26940249612297)) (lf 12819325087) (lf 123710025162911) (lf 3350935)) (node (lf 120958896808076) (lf 44535120437257) (lf 7584161895) (lf 3244363)) (node (lf 57177155076104) (lf 53331750412361) (lf 110621361574202983892762670) (lf 139648446742556))) (node (node (node (lf 1409359877) (lf 117661971955796) (lf 1409359877) (lf 1409359877)) (lf 32988906012692) (lf 16846135515) (lf 8389492796)) (node (lf 5570224147) (lf 1728707) (lf 53332622835744) (lf 3326231)) (node (lf 53328528793629) (lf 1794253) (lf 132506789404873) (lf 3342691)) (node (lf 1925295) (lf 123709085573321) (lf 62129722499121) (lf 139648580960286))) (node (node (node (lf 4765048839) (lf 14362280022) (lf 4765048839) (lf 4765048839)) (lf 4501284810151336230938) (lf 139103053717709) (lf 69827176546398)) (node (lf 2080563207) (lf 125907571875973) (lf 59930162274341) (lf 3244331)) (node (lf 3557138469) (lf 15906513101) (lf 62129722662989) (lf 85771570872336)) (node (lf 11611185293) (lf 8855446076609906933904) (lf 9445818463007429755056) (lf 876579))) (node (node (node (lf 112710479126669) (lf 138553766936676) (lf 112710479126669) (lf 112710479126669)) (lf 12685107357) (lf 69825498701903) (lf 17249067249)) (node (lf 981886983818403986) (lf 56630151012359) (lf 468430992672604198) (lf 3277119)) (node (lf 3154436103) (lf 7449862223) (lf 139104127590605) (lf 86871887822876)) (node (lf 11879702695) (lf 5704925204) (lf 2023603) (lf 15033172020)))) (node (node (node (node (lf 286739) (lf 17047249022) (lf 286739) (lf 286739)) (lf 16174686381) (lf 1843413) (lf 17114833147)) (node (node (lf 2951695242168969052172) (lf 17046683768) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 17114325151) (lf 140202699612375) (lf 3178765)) (node (lf 52229017165847) (lf 468418346611163144) (lf 66528037642341) (lf 3293521)) (node (lf 368675) (lf 53331750395977) (lf 140203907735759) (lf 13087522846))) (node (node (node (lf 4630683653) (lf 14227955796) (lf 4630683653) (lf 4630683653)) (lf 3422871575) (lf 9224371956933029675162) (lf 139104664527069)) (node (lf 29139004465171) (lf 55530505183301) (lf 15101321437) (lf 3178785)) (node (lf 1297089471455674396) (lf 1925327) (lf 131957033566408) (lf 3309933)) (node (lf 1417261) (lf 123709085573265) (lf 508967238012370992) (lf 13422362659))) (node (node (node (lf 108862792384647) (lf 126458870415456) (lf 108862792384647) (lf 108862792384647)) (lf 16845856923) (lf 9298167940976811344076) (lf 572024230268092478)) (node (lf 10256777031044682629126) (lf 7822338331541218279556) (lf 486445941139210276) (lf 3178801)) (node (lf 6778298373) (lf 13758931085) (lf 62129722466349) (lf 13087408144)) (node (lf 15906218125) (lf 6107603027) (lf 811091) (lf 16107044899))) (node (node (node (lf 918828891648401540) (lf 131956831289446) (lf 918828891648401540) (lf 918828891648401540)) (lf 16980091053) (lf 52232909938719) (lf 17249050849)) (node (lf 33537051025429) (lf 12027736550504854511622) (lf 9076870068535266394278) (lf 3178821)) (node (lf 127005338427527) (lf 14027448519) (lf 9298240007368015970476) (lf 13087506460)) (node (lf 11745419407) (lf 1098999269653364932) (lf 1859763) (lf 1925172)))) (node (node (node (node (lf 1597573) (lf 125357748158536) (lf 1597573) (lf 1597573)) (lf 3959857203) (lf 1794139) (lf 17114816699)) (node (lf 936845489248256140) (lf 1564849) (lf 122609976598687) (lf 3178773)) (node (lf 52231030431759) (lf 647245) (lf 8121032805) (lf 3211615)) (node (lf 483363) (lf 53331750395921) (lf 140203773452463) (lf 123155906297886))) (node (node (node (lf 13221798021) (lf 138552693194836) (lf 13221798021) (lf 13221798021)) (lf 3355754518) (lf 139103053766869) (lf 9445872513900345000124)) (node (lf 46731190509573) (lf 55530236715013) (lf 6913040483) (lf 3178789)) (node (lf 319523) (lf 1679437) (lf 876643) (lf 3260783)) (node (lf 7315267629) (lf 132506252353741) (lf 132507191877809) (lf 14362001443))) (node (node (node (lf 40133315338245) (lf 15033368672) (lf 40133315338245) (lf 40133315338245)) (lf 68723570860085) (lf 9298167940976408625308) (lf 9445881521099733975230)) (node (lf 10404224882845128286226) (lf 1630279) (lf 9003056068993060733092) (lf 3178813)) (node (lf 125905692565637) (lf 8707854109071898083468) (lf 110016824881924623630434348) (lf 123154966773776)) (node (lf 4228259887) (lf 12470404365078758055954) (lf 2023669) (lf 16912449571))) (node (node (node (lf 113810124972175) (lf 16107044971) (lf 113810124972175) (lf 113810124972175)) (lf 4228341791) (lf 69825364418591) (lf 3187075)) (node (lf 270233571774644236) (lf 127008023109831) (lf 9076870067985174806694) (lf 3342661)) (node (lf 7046750245) (lf 14966972615) (lf 62129856897103) (lf 123155772080156)) (node (lf 16040452239) (lf 47834326425623) (lf 16443547861) (lf 17046683700)))) (node (node (node (node (lf 1335443) (lf 131954818023496) (lf 1335443) (lf 1335443)) (lf 12550824083) (lf 8255135771) (lf 8389607532)) (node (lf 1204243) (lf 2105521) (lf 8265145767599913156766) (lf 3211543)) (node (lf 122056462254222) (lf 876635) (lf 7584161865) (lf 3342687)) (node (lf 1417379) (lf 62128917192721) (lf 9372022478413690945710) (lf 15771877406))) (node (node (node (lf 2617319431) (lf 126458199326806) (lf 2617319431) (lf 2617319431)) (lf 8254890043) (lf 123709890928797) (lf 2089087)) (node (lf 10182981046450943836164) (lf 11953940561512800755716) (lf 59930162520133) (lf 3309861)) (node (lf 1368227) (lf 5167947789) (lf 1925347) (lf 3252619)) (node (lf 4094009357) (lf 132505178546321) (lf 9445818464107210014896) (lf 15301640227))) (node (node (node (lf 9887797121270329483268) (lf 15301697636) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 68723570810909) (lf 53332690034719) (lf 141304359002353)) (node (lf 102815008792731) (lf 56630687899719) (lf 61029808365639) (lf 3326269)) (node (lf 6912598055) (lf 7449747535) (lf 132507057823917) (lf 131951059927056)) (node (lf 7449468967) (lf 14698602707) (lf 2007219) (lf 1597492))) (node (node (node (lf 113811198828687) (lf 16912449643) (lf 113811198828687) (lf 113811198828687)) (lf 8523341871) (lf 105785658223678075989245982) (lf 3260675)) (node (lf 103364630364300) (lf 1646665) (lf 57731273498697) (lf 3260743)) (node (lf 7046832165) (lf 14966972559) (lf 69826438291535) (lf 15771861020)) (node (lf 62125695688721) (lf 47834259308566) (lf 2056315) (lf 15033983072))))) (node (node (node (node (node (lf 286725) (lf 16107724912) (lf 286725) (lf 286725)) (lf 11879702673) (lf 15101255881) (lf 8523833403)) (node (node (lf 1771031555610981269512) (lf 138554572243056) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 17114325179) (lf 140202833862863) (lf 3178761)) (node (lf 1302559) (lf 468418346611163204) (lf 66527500755017) (lf 3260747)) (node (lf 57177826181128) (lf 62127843434569) (lf 140203907735783) (lf 10603487262))) (node (node (node (lf 2483101701) (lf 123159530176596) (lf 2483101701) (lf 2483101701)) (lf 29140413874196) (lf 14832853147) (lf 139105067180221)) (node (lf 3025491222364862709779) (lf 1859779) (lf 6510329888) (lf 3244315)) (node (lf 53328528793617) (lf 1925325) (lf 132506789388489) (lf 3178861)) (node (lf 1532067) (lf 132505178595529) (lf 508967238281003088) (lf 426019))) (node (node (node (lf 11208351879) (lf 138552827412566) (lf 11208351879) (lf 11208351879)) (lf 12819341499) (lf 121510330736797) (lf 69827176546366)) (node (lf 47830836371463) (lf 125908377247941) (lf 486445941139456068) (lf 3260715)) (node (lf 6778363941) (lf 14027432077) (lf 62129722662957) (lf 86871082516496)) (node (lf 15906218149) (lf 8855446076609772716176) (lf 1007715) (lf 1925155))) (node (node (node (lf 95118293049477) (lf 139653278580836) (lf 95118293049477) (lf 95118293049477)) (lf 16980091067) (lf 53332689936415) (lf 17249067233)) (node (lf 1286173) (lf 56630687883271) (lf 495453140528185382) (lf 3309887)) (node (lf 6912598055) (lf 6375989263) (lf 139104127590573) (lf 10469269532)) (node (lf 11879702671) (lf 46734747664404) (lf 2056419) (lf 15301640244)))) (node (node (node (node (lf 1161947396767268868) (lf 116561655005256) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 16174686353) (lf 1745097) (lf 16980599003)) (node (node (lf 114908697059469) (lf 139654889193596) (lf 114908697059469) (lf 114908697059469)) (lf 140200551866527) (lf 122610245099679) (lf 3244301)) (node (lf 52231030448159) (lf 468418346611146760) (lf 62129454227529) (lf 3342673)) (node (lf 483373) (lf 62127843418185) (lf 140203907735727) (lf 109961766567966))) (node (node (node (lf 4630814725) (lf 15772319828) (lf 4630814725) (lf 4630814725)) (lf 4228177943) (lf 123709890978005) (lf 139104127525053)) (node (lf 46731190509587) (lf 42336097181701) (lf 15101305041) (lf 3211553)) (node (lf 1297089471455674384) (lf 1794243) (lf 1925227) (lf 3342701)) (node (lf 3288703013) (lf 132505178595473) (lf 508966138500743216) (lf 13423108168))) (node (node (node (lf 1140924423) (lf 15033262176) (lf 1140924423) (lf 1140924423)) (lf 9224227824150620029082) (lf 8265136760400524181660) (lf 140203773386943)) (node (lf 1269787) (lf 8412634141899923931268) (lf 9003074085041039229124) (lf 3244337)) (node (lf 55528894341157) (lf 15906611405) (lf 68726792429645) (lf 109960827043856)) (node (lf 8707709976289488437388) (lf 5704933395) (lf 811059) (lf 16107462768))) (node (node (node (lf 9961593105864873598982) (lf 15436021862) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 16980091037) (lf 69825364451359) (lf 17248952545)) (node (lf 33537319477269) (lf 127007486189767) (lf 8781695141208057757862) (lf 3195205)) (node (lf 95668720124038) (lf 14966989007) (lf 9298226494919463764140) (lf 109961632350236)) (node (lf 16040452263) (lf 1761367) (lf 9224480056518695862450) (lf 16107044916)))) (node (node (node (node (lf 1204359) (lf 126457259802696) (lf 1204359) (lf 1204359)) (lf 3557187603) (lf 6376087635) (lf 9372081034554964132026)) (node (lf 936845489248256140) (lf 2105535) (lf 140202699579551) (lf 3227925)) (node (lf 122606218076303) (lf 745549) (lf 7047258185) (lf 3277151)) (node (lf 876603) (lf 62128917192777) (lf 140203773255855) (lf 125354929586206))) (node (node (node (lf 107763146522757) (lf 139652204838996) (lf 107763146522757) (lf 107763146522757)) (lf 4161060886) (lf 121510733455517) (lf 9445872513899808129212)) (node (lf 46732801187861) (lf 55531042086981) (lf 13060772241828668530722) (lf 3195173)) (node (lf 417827) (lf 5436448837) (lf 1007723) (lf 3285391)) (node (lf 4094009381) (lf 123709085556881) (lf 132507057856689) (lf 14362632278))) (node (node (node (lf 4899020805) (lf 138553498501216) (lf 4899020805) (lf 4899020805)) (lf 68723570860061) (lf 1826911) (lf 9445881521099197104318)) (node (lf 10404368998033204142098) (lf 47834058006599) (lf 9003074083391570215076) (lf 3244349)) (node (lf 94569074278532) (lf 1695823) (lf 110016824868412175078228012) (lf 125353990062096)) (node (lf 7449485359) (lf 14430150867) (lf 2056437) (lf 16912769148))) (node (node (node (lf 113811198713999) (lf 16108052592) (lf 113811198713999) (lf 113811198713999)) (lf 8523341883) (lf 69825364353055) (lf 3195139)) (node (lf 270231922305826828) (lf 127008023044231) (lf 1908841) (lf 3162439)) (node (lf 3288653833) (lf 16040714439) (lf 62129856897071) (lf 125354795368476)) (node (lf 1450033) (lf 52232641372183) (lf 17114783975) (lf 13423370312)))) (node (node (node (node (lf 1597587) (lf 13422755912) (lf 1597587) (lf 1597587)) (lf 102266595197074) (lf 549490837693284378) (lf 68727664902204)) (node (lf 1543675923) (lf 140750240579760) (lf 1843297) (lf 3227927)) (node (lf 122058542669978) (lf 1486246157188972620) (lf 8121032777) (lf 3195235)) (node (lf 1532077) (lf 101553901350691461298487368) (lf 1974385) (lf 131951999451166))) (node (node (node (lf 4764803079) (lf 14362173526) (lf 4764803079) (lf 4764803079)) (lf 4228341787) (lf 139103322218701) (lf 69827243663455)) (node (lf 10182981059645083369476) (lf 11953940565911115702276) (lf 59930162520101) (lf 3326245)) (node (lf 1466531) (lf 486432745389064204) (lf 2056427) (lf 3187075)) (node (lf 7315365933) (lf 8855446076609906966728) (lf 8892402629997261095088) (lf 15302156388))) (node (node (node (lf 9887797121271134789636) (lf 15772450916) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 68723570745373) (lf 53332690001999) (lf 141304359002337)) (node (lf 120407194837147) (lf 47833655336967) (lf 61029808365607) (lf 3162431)) (node (lf 319495) (lf 6375989319) (lf 139104396091597) (lf 9664659472)) (node (lf 4228243471) (lf 1744981) (lf 2056439) (lf 13422362676))) (node (node (node (lf 927837190414786694) (lf 16913358972) (lf 927837190414786694) (lf 927837190414786694)) (lf 8523341855) (lf 140202833862875) (lf 3293443)) (node (lf 120956816408716) (lf 44535120453701) (lf 7047274597) (lf 3342663)) (node (lf 7046733833) (lf 16040714383) (lf 69826438291503) (lf 131951865233436)) (node (lf 3288702993) (lf 51682885550102) (lf 8523849851) (lf 15302418532))))) (node (node (node (node (node (lf 155655) (lf 1597560) (lf 155655) (lf 155655)) (lf 16174686383) (lf 1843415) (lf 8255135803)) (node (node (lf 2951623176328392572936) (lf 139654083887216) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 12819226783) (lf 123710025097375) (lf 3211529)) (node (lf 34636831121435) (lf 3837283095438648967176) (lf 8121032807) (lf 3293515)) (node (lf 57177826164744) (lf 62128917192783) (lf 132507192058063) (lf 10940039198))) (node (node (node (lf 4630585349) (lf 125358553464916) (lf 4630585349) (lf 4630585349)) (lf 32988905898004) (lf 14967070875) (lf 141304224719069)) (node (lf 12013756563) (lf 1613893) (lf 53332622835744) (lf 3277083)) (node (lf 53328528777233) (lf 1695939) (lf 128108541542600) (lf 3195245)) (node (lf 1925307) (lf 114912858284177) (lf 508967238281003056) (lf 1335348))) (node (node (node (lf 13355835527) (lf 139652339056726) (lf 13355835527) (lf 13355835527)) (lf 12819325083) (lf 139103053717661) (lf 69827176415294)) (node (lf 5838725143) (lf 125907840311429) (lf 486445941139456036) (lf 3309867)) (node (lf 3557072901) (lf 14832738501) (lf 68727060930637) (lf 10939924496)) (node (lf 12684992653) (lf 1728595) (lf 1007699) (lf 1335403))) (node (node (node (lf 112710479093893) (lf 15435915366) (lf 112710479093893) (lf 112710479093893)) (lf 139100906021021) (lf 69825498701855) (lf 141304224686305)) (node (lf 18143888236565) (lf 12027664488512367419398) (lf 131407277777095) (lf 3326271)) (node (lf 56628003266567) (lf 7449731087) (lf 139104127393965) (lf 10940022812)) (node (lf 16040468655) (lf 5704810516) (lf 2056403) (lf 15435874356)))) (node (node (node (node (lf 1106053) (lf 117661166649416) (lf 1106053) (lf 1106053)) (lf 1080961229026328720) (lf 1843401) (lf 16980598971)) (node (lf 96766755192972) (lf 140200551768223) (lf 140202699612319) (lf 3211535)) (node (lf 34636696870935) (lf 14027399367) (lf 7584161893) (lf 3227987)) (node (lf 385059) (lf 44535388905489) (lf 132507191861423) (lf 116558836432926))) (node (node (node (lf 11074117765) (lf 131955623329876) (lf 11074117765) (lf 11074117765)) (lf 4161159206) (lf 139103322218715) (lf 9445872513900345131228)) (node (lf 46732801122323) (lf 55531042054213) (lf 1153045214564942032) (lf 3244321)) (node (lf 1335331) (lf 1925339) (lf 893035) (lf 3211631)) (node (lf 4094042157) (lf 132505178579145) (lf 132507192107185) (lf 14227767331))) (node (node (node (lf 4899020807) (lf 15772418144) (lf 4899020807) (lf 4899020807)) (lf 1548349) (lf 9298167940976811344028) (lf 9445881521099734106334)) (node (lf 32437673631771) (lf 8412670170696942895236) (lf 9003074085041039229092) (lf 3260721)) (node (lf 55528894275589) (lf 14832738445) (lf 68726792429613) (lf 116557896908816)) (node (lf 1433647) (lf 6107619411) (lf 679987) (lf 983075))) (node (node (node (lf 87420906365063) (lf 138553901154406) (lf 87420906365063) (lf 87420906365063)) (lf 139100905906333) (lf 69825364418639) (lf 1157564759124345056)) (node (lf 33537319477261) (lf 127008023060679) (lf 9076843046387410583718) (lf 3227973)) (node (lf 3288653861) (lf 16040730831) (lf 1957999) (lf 116558702215196)) (node (lf 12819226767) (lf 52232641470535) (lf 16980549861) (lf 983092)))) (node (node (node (node (lf 1335431) (lf 13422649416) (lf 1335431) (lf 1335431)) (lf 483379) (lf 8255168603) (lf 2072701)) (node (lf 114361021636750) (lf 1548465) (lf 140202699514015) (lf 3277077)) (node (lf 122608365592731) (lf 876621) (lf 66528037642313) (lf 3293535)) (node (lf 10994736881380318609442) (lf 53331750363153) (lf 8855513644349823500462) (lf 126454441230366))) (node (node (node (lf 1105927) (lf 123159664394326) (lf 1105927) (lf 1105927)) (lf 4228358203) (lf 139103053766813) (lf 9335178535360133824700)) (node (lf 46732801122309) (lf 55531042021381) (lf 15504023779) (lf 3227941)) (node (lf 811043) (lf 7315529805) (lf 1941739) (lf 3309935)) (node (lf 3020201997) (lf 132505178579089) (lf 141303419314385) (lf 15033172003))) (node (node (node (lf 4899086345) (lf 139653010145376) (lf 4899086345) (lf 4899086345)) (lf 33538661785629) (lf 53332690034775) (lf 9445881518900173848766)) (node (lf 10404369013426501148690) (lf 56630151028807) (lf 9003074085041038983332) (lf 3277117)) (node (lf 1368103) (lf 5436465223) (lf 139104396091621) (lf 126453501706256)) (node (lf 4228243495) (lf 14698586323) (lf 2007267) (lf 17046683683))) (node (node (node (lf 96217938911367) (lf 983147) (lf 96217938911367) (lf 96217938911367)) (lf 69823216705567) (lf 105784551419033653416149022) (lf 3227907)) (node (lf 121506572230797) (lf 7896134315035445444742) (lf 62129454243941) (lf 3211591)) (node (lf 7046832167) (lf 13893165199) (lf 69826572574799) (lf 126454307012636)) (node (lf 3288719377) (lf 51682885648454) (lf 17114783959) (lf 14228676692)))) (node (node (node (node (lf 873787397950718084) (lf 138551887888456) (lf 873787397950718084) (lf 873787397950718084)) (lf 33538661720085) (lf 14967087323) (lf 8389607484)) (node (lf 3422724115) (lf 1614019) (lf 53332689952801) (lf 3277079)) (node (lf 999903581552459918) (lf 1695949) (lf 132506789404901) (lf 3228003)) (node (lf 1925293) (lf 101553310987325458780586000) (lf 62129856946257) (lf 10604183582))) (node (node (node (lf 2617434119) (lf 15772336214) (lf 2617434119) (lf 2617434119)) (lf 8254906427) (lf 123709890863261) (lf 69827243532351)) (node (lf 2080563219) (lf 125907840344261) (lf 55531981545509) (lf 3162411)) (node (lf 1859747) (lf 14027432133) (lf 1941613) (lf 3219847)) (node (lf 15906250925) (lf 8265082710607389065360) (lf 9445818464107209818288) (lf 15435874339))) (node (node (node (lf 86321394720901) (lf 131956697071716) (lf 86321394720901) (lf 86321394720901)) (lf 11658617006051033448476) (lf 69825498701911) (lf 17249067261)) (node (lf 120407194820755) (lf 56629748359175) (lf 495453140528414790) (lf 3211583)) (node (lf 843815) (lf 7449731143) (lf 139104396091565) (lf 138548129792016)) (node (lf 7449600047) (lf 46734814781461) (lf 2023651) (lf 14227767348))) (node (node (node (lf 927837191354310790) (lf 17046683755) (lf 927837191354310790) (lf 927837191354310790)) (lf 69823216607263) (lf 123710025195679) (lf 3318163)) (node (lf 120958896808090) (lf 40136939708425) (lf 66528037642343) (lf 3162443)) (node (lf 26390829498376) (lf 8781650092566125265038) (lf 110620845065368920025317422) (lf 10469965852)) (node (lf 7583703085) (lf 1108007568553951430) (lf 8389615707) (lf 15436636262))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfda304c5350c11 0x17f4323488f85b6 0xfe2449c27d1123 0x171c1f048958792) (w 0x143426548978c36 0x6a244cc541055e 0x191a142c2850512 0x175431a489b8b8e)) (q (w 0x173411946358c72 0xb6c1fe463989c6 0x227e2338892913b 0x134626885d709ad) (w 0x65c13d8159045d 0x3433b86790d86 0x22860f9807c89af 0x193a451c5710c89))) (q (q (w 0x8c2452c5e10bce 0x173c1fc48a78b92 0x22ae10882309153 0x182c31748ad818e) (w 0xf241f148af8be2 0x1fc42ab87e49163 0x155c41348b38fda 0x6a245ac82f1066)) (q (w 0x20c245bc283050e 0x22ee40e88b9881a 0x22f6429840f1039 0x1f7445fc40d0fbd) (w 0x182c32f86329183 0x231639f87009187 0x6a2463c60b0c65 0x103441248c9851e)))) (q (q (q (w 0x102c40648cb9022 0x232e46588cd881e 0x233e4088409106d 0x233c203840f101d) (w 0x222432f888a919f 0x234e2e584c891a3 0x13ba46ac5570999 0x90406b48d785de)) (q (w 0x171c32142418836 0x18c246cc3f70837 0x197446348db8c16 0x237634d80ca918f) (w 0x1ec441682851069 0x7740ec822e91bf 0x2386108822483b3 0x1a82471c5570c69))) (q (q (w 0x17c4418467f8cfe 0x1b1c38c87068d43 0x2362472c197063a 0x16ea1b3c36106ce) (w 0x1a0c36448d98b1a 0xa2c09046c9832e 0x23a62e684c891cf 0x1a72475c60f0351)) (q (w 0x23b6370869d8e76 0x7a351c6830d45 0x18d2403c7d1100e 0x191a477c4490aba) (w 0x155c2dd48f18c06 0x1b1e363819691e7 0xfe247ac48911cd 0x1e2c00f48f79136))))) (q (q (q (q (w 0x109c24c478b8f0e 0x23ee16084d291f3 0x1cba47ec5cf0445 0x23fe2bf831d118a) (w 0x193a480c2a70609 0x1cec33b49038c16 0x241e00686c3120b 0x133426981c50ad5)) (q (w 0x3448287029213 0x8441104905863a 0x243639d87029217 0x10aa487c45f07ed) (w 0x8ba215c0dd086e 0x9bc0d449118422 0x1a0c340426784ce 0xf842e584c484df))) (q (q (w 0x1a0e2cf86428d03 0x143c489c1490301 0x245e2fe861a922b 0xf8a48cc60d0bd9) (w 0x1454264491b816a 0x93c14e491d8292 0x24861e483f6923f 0x248e2e081bf0b71)) (q (w 0x129a492c6130351 0xabc1f049278736 0x19e433b800c9253 0x8942e783e28cef) (w 0x17041a1856c8cf3 0x36c08e456d8b76 0x1f7415787e49257 0x24be19c861a925b)))) (q (q (q (w 0x24c61ca851b0615 0x65a483c907032d 0x173411746c38d86 0xf8c2e3861a9267) (w 0x1c0e381831c926b 0xf8449bc5c70c3d 0xabc28683049273 0x29e053821c9277)) (q (w 0x8761ca839b0e99 0x191a49ec05f0205 0x19c4006493f8b92 0x36408e46718ce6) (w 0x249629e89248ce7 0x19424a0c2a707c1 0xf2448749438c16 0x251e1088232928b))) (q (q (w 0x25261fd85cf0465 0x60a4a5c2c909a5 0x3fa4a6c1490a2a 0x18404a494f81b2) (w 0x254e2e4861e92a3 0xa3432c49558446 0x256606e80fe92af 0x256e12d80b50445)) (q (w 0x186a4aec3950615 0x9242f6495f8a82 0x96430e424b8496 0x231438949618a92) (w 0x258e23d88c5863a 0x1f2309c61312ad 0xd24267495783d6 0x14fc2d3496589a6)))))) (q (q (q (q (q (w 0x25a62e684c692cf 0x2d4458496b844a 0x17041a185ba92db 0x25c62b8864292df) (w 0x6a24b9c0610205 0x9a40d449758b26 0x1224329426384c6 0x1bb639f86ec92ef)) (q (w 0x40a4bcc3750b31 0x15f4472497b8386 0x172c271497d8af6 0x26060af84e492ff) (w 0x190a449c4731125 0x150430e49838bfa 0x261e16984f2930b 0xe6418649898ade))) (q (q (w 0x187a4c6c0571317 0x25fc1fd498f8bfa 0x264e06d824c9323 0x3fa4cac2a70991) (w 0x141c40a499781b6 0x155c31849998a3a 0x20bc2b888289337 0x210416d881a933b)) (q (w 0x268622a8120933f 0x13ca4d1c4f30a51 0x9bc00649a58bf2 0x269e2fa84ea84df) (w 0x217a4d4c0570619 0x1d824d5c5190a26 0x1e724d6c8870402 0xb6c27249af818e)))) (q (q (q (w 0xe642b885aa9363 0x26d629f85be9367 0x169a4dbc4b309c1 0xbc08149b98ae2) (w 0x26f625984e29377 0x249432849bf85b6 0x1d3c100882e9383 0x206c100874c9387)) (q (w 0x217c10087548e9b 0x9ac13281a8938b 0x272625b84e8938f 0x19124e5c56f09e5) (w 0x163449249cd8bfa 0x194a4e7c6570ca6 0x243437749d184e2 0x151c486c2bb063a))) (q (q (w 0x146440d49d38a82 0x23244e749d58a3a 0x23262fa85850c26 0x13524ebc0c70f41) (w 0x276e31789d98bca 0x24940d4828d0ca5 0x19542ee865693bb 0x207c15788628cab)) (q (w 0x22861be88a08caf 0x18524abc04512ad 0x14e42cd46158a7a 0x165e29c85968b37) (w 0xbda17cc2a105f1 0xa7c16842f78542 0xb2e14f82ca85a3 0xb3a166c29f0599))))) (q (q (q (q (w 0x4ec0b642cf853e 0x166629c859882db 0x15aa2b4c5370ad1 0x4e40aa456b8a6e) (w 0x29e12480a682ab 0x1552124c53912f1 0x14bc2a945558a5e 0x154629785508aa7)) (q (w 0x160a2c0c5310b01 0x14c42bf45838a62 0x12d629984b48aff 0x23ea0a8c13102a1) (w 0x17cc4a548fb8be6 0x25e627d89be9297 0xd9a4dfc5ef13b5 0x14bc4e9436788de))) (q (q (w 0x25f6298897c93a7 0x135a4d9c5011365 0x19f400644d78262 0x19d633a800c8cfb) (w 0x65a006c67b0019 0x1b040cb467b8d7e 0x65e36281968d7f 0xc72360c6ff0639)) (q (w 0x1c1418e46c58e02 0x1c06383831c8dff 0xf4a18ec7090639 0x1c441e947058e1e) (w 0x1c1e38f84b487a7 0x12d2384c7230969 0x1c8425a470f8e3a 0x18263a08608896b)))) (q (q (q (w 0x1a6236ec73d0db9 0x1cf437a46998e7a 0x19ee39e867a8deb 0x1ad2360c73d0d81) (w 0x1cfc39346b58e7e 0x19d639f86748e23 0x1b1235fc73f0d7d 0x1cfc38746c58e7e)) (q (w 0x1a5639d86948e1f 0x1bba35bc73b0d6d 0x1cec37c46ef8e76 0x1c1639d87048df3) (w 0x1ae2383c73b0e0d 0x1cd439946b98e6a 0x1b3e39a86ce8e3b 0x3237dc7350df5))) (q (q (w 0x1cd40cb400d8e6a 0x1bfe39a86fe832f 0x1ac2354c7190d51 0x1c6437846b18e32) (w 0x1c2e38c870a8de3 0x19f238bc7190e2d 0x1c64380467d8e32 0x1b9e37486e68e03)) (q (w 0x1a2235ec6e90d79 0x1ba436d46898dd2 0x1b4637486d08db7 0x7a374c803003d) (w 0xa8c00f4327864e 0xa7e14f801e8547 0x7a38cc801003d 0xa9400f42a18542))))))) (q (q (q (q (q (q (w 0xc86190801e854b 0x7a196c32d003d 0x1fd400f471f8ffa 0x1c8e3fb801e8e43) (w 0x7a393c809003d 0x201400f47339016 0x1cee3fc801e8e6b 0x7a39ec7ff003d)) (q (w 0x1f6c00f473f8ff6 0x1d2e3a5801e8e83 0xcc200fc76b003d 0x1ea4198401d803a) (w 0x4e00983308ed7 0x1daa00cc0190661 0x1f2437443318f92 0x29e09e80a68dd3))) (q (q (w 0xa9238cc7c70e31 0x4dc38442a5827e 0x12d609b84b48e13 0x1c1a387c1370e1d) (w 0x1ef438f4707826e 0x1c863d687208e3f 0x1c9a391c7b10e45 0x1f6439947278faa)) (q (w 0x1cd63e687348e67 0x1cf239dc7b50e75 0x1ee439f473d8f82 0x1d063d387408e7f) (w 0x7a3a3c7470e95 0x146c4c6401f8ece 0x1dae0a4896a8e97 0x8823d4c1490995)))) (q (q (q (w 0x204a3edc14911d2 0x241a3fac51d0a26 0x51c3fbc2150426 0x201a3fcc2270446) (w 0x21e40098019003a 0x15a40e486328ff7 0x1ffe13e88ac8ffb 0x1f9a400c2110445)) (q (w 0x19da401c7dd05b6 0xfe41fe83d105ba 0x11c42358700900b 0x1fb42b887e69013) (w 0x1fb428587e49017 0x142c28b881291d3 0x1ff63fe862e92d7 0x26363ee85110fc9))) (q (q (w 0x276e28b83990b59 0x2624efc1490441 0xa9c1f549e18762 0x26142e489de93c7) (w 0x131c2e2861a930b 0xf341e5890493cb 0x279e1ca830c920b 0x18d431981bf11d5)) (q (w 0x56c0b0890691d7 0x27ae305865293d3 0x27b610482050351 0x13824f7c27d0f1d) (w 0x27c6259857102be 0xc724f9c45911e1 0x26da4fac3870722 0x116c25249f782be))))) (q (q (q (q (w 0x14bc29885a693f3 0x4cc098818093f7 0x12341ed842a93fb 0x27b43ae442b8c1a) (w 0x15524ffc7d110f2 0xf9a500c7010e56 0x8641184a038672 0x14642878860940b)) (q (w 0x282622c84a4940f 0x27aa505c49513d5 0xd342b44a0d8bee 0x122c3fd4a0f8c62) (w 0x284e2e782309423 0x128250ac06f0241 0xa2c5064a178c82 0x27d250cc65f092a))) (q (q (w 0x57c2714a1b9412 0x192250fc4b3143b 0x18ca510c27d08ce 0x10cc3fd4a23869a) (w 0x182c46d8633069a 0x124c24687fa944b 0x28a60ae8232944f 0x220400980190e65)) (q (w 0x28b632f89ea9457 0x23a517c28b0539 0xe442544a3180c2 0x9de13b86469467) (w 0x28d629785310b49 0x97a51bc5710b49 0x8ec33d8a398da6 0x28f62ff89f49477)))) (q (q (q (w 0x1b8a51fc6c11471 0x290611b8281032e 0x188c30d85351475 0x290e138829c9477) (w 0x29161a580310599 0x187a523c5350c35 0x292e12a8a498c02 0x1912526c5f70cb1)) (q (w 0x236a527c1d303aa 0x1c942a94a518cbe 0xa72529c52f0d82 0x198c5174a55916e) (w 0x80c33d86ca94af 0x296e01584ca94b3 0x1bca52ec1b30aa5 0x297e01582b904de))) (q (q (w 0x131a530c65b1205 0x196c5064a638a66 0x74c0e88234941b 0x299e0e9822e94cb) (w 0x60a523c52f148d 0x188a534c1330262 0xad43404a6b835e 0x1042714a6d8a9a)) (q (w 0x7540e889b694df 0x29ce2c2886e94e3 0x137a53ac4b3098d 0xfc5374a7786c6) (w 0x29e601584c894df 0xae253dc4950f41 0xcdc52e42b9866a 0x29ee53d888c94bb)))))) (q (q (q (q (q (w 0x1f644408a550f45 0x29f6138822e94ab 0x170253fc23f0501 0x12cc2624a818b0a) (w 0x296e0a58a5a9507 0x2a1629a85310c85 0x2a1e32f8669110d 0x2a1c44286631119)) (q (w 0x2a262c28654950f 0x148c545c2ef09d1 0x196c5054a8d8b0a 0xd6c3214a0b8bee) (w 0x2a4623184a7151f 0xc2a531c52f14c5 0xcc14f4a938706 0x2a5e0148182952b))) (q (q (w 0x4c00e80190e3d 0x29ae0d98a6a9533 0x2a5254dc2710c8d 0xcdc3404a958272) (w 0x118c3234a9d866a 0x1d841068886953f 0x14bc29984c49543 0x2a9630286449547)) (q (w 0x236a06bc0d701e5 0xbcc1bf4aa78abe 0x124c03983ad0b0e 0xcd419b889686ff) (w 0x273c105829c9553 0x1542555c6630516 0x6f4556c7010e56 0x2ac639c857e955f)))) (q (q (q (w 0x1c7a559c6f90e05 0x17fc30f4ab58026 0x148c2c284ea956f 0x4c00c873a9573) (w 0x13a255dc83f003a 0xbbc2c283ff0bd2 0x179432c4abd8a46 0x2af62fc8abc957f)) (q (w 0x1fea560c3cb07c1 0x273a561c449086e 0x2702562c663050a 0x198c1058207050a) (w 0x2b1e14586549383 0x1322564c2b30611 0x1cdc2bf4acb8966 0x2b3e106829c959b))) (q (q (w 0x13f44fb835f09c5 0x25ba568c15f0966 0x2704569c5230b0a 0x25a56ac6630b0a) (w 0x7b40d44ad780ea 0x179430784ef09d2 0x2b6631a86330abe 0x2b6e1d283af0ff5)) (q (w 0x2a5256ec60f0c61 0xa3c4e74adf8032 0x118c22c870095c3 0x118c22c870295c7) (w 0x220400e8a2a95cb 0x217400c8ab49457 0x20d424a878e956b 0x208424a878c95cf))))) (q (q (q (q (w 0x287e27e8a1e95d3 0x16b2575c5830b4d 0xe4c2544aed8a82 0x82c10381a88727) (w 0x14f4327888095df 0x1bdc1754af18a72 0x2bd616983fe95e7 0x1cd257bc5410d01)) (q (w 0x2be643a801d0032 0x3ea57dc5ff0c35 0x24641984afd81ba 0x2bfe15282a1027a) (w 0x7b627481ed02d9 0x7c42cb4b0189de 0x2c1603181029607 0x15762ae8443115d))) (q (q (w 0x1662583c0710129 0x13041f04b0986de 0x29de16b8a769617 0x2c36155854d0989) (w 0x1caa587c3490599 0x2c462a882bb0de2 0x2c4e1f181bd0056 0x2c562a682b5112d)) (q (w 0x129a58bc1690465 0x148c2744b1988ca 0x17dc5464b1b8b0a 0x19642b784e0951b) (w 0x2c7630f85fb0b8a 0x139e273837505f1 0x113a58fc3950941 0x1f2227c4530646)))) (q (q (q (w 0x114e08e811b03de 0x2702590c5570c5d 0xc22591c5f50b0a 0x14fc2684b25855e) (w 0x2ca62ac85c2964f 0x129a595c65f1285 0xe6c2d64b2d872a 0x2cc622a84a0965f)) (q (w 0x2252599c5710c91 0x1bac15d4b35818e 0x18144724b378ce2 0x1924323835f0af2) (w 0x18143234b3987ee 0x2cf623084a09677 0x133a59fc97f111d 0xe042df4b41896e))) (q (q (w 0x9b422388c29687 0x15bc0fa85a6968b 0x2d262bb8642968f 0xb541b3c36706d1) (w 0xabc1f343698aee 0x12cc27b84c69697 0x2d3620a83e289ef 0x2d3e0998135045d)) (q (w 0x4825a8c58d0ca9 0x2d4e144865503e6 0x13a25aac2110ba1 0x17d42c88b5785da) (w 0x2d6e03d812096b3 0x2d762fa85850c9d 0x19525afc5f91515 0x5245654b61890a)))))))) (q (q (q (q (q (q (q (w 0x7160e281549597 0x18ca5b1c26d0c69 0x122432a4b6584da 0x162c24b865496cf) (w 0x17c4223863696d3 0x2db6135863096d7 0x8c25b7c5ef0c16 0x15945b74b7184e2)) (q (w 0x2dce2ab84ce96df 0x2c0e3278b030ca5 0x88a5bac2c10999 0x17bc5904b7784b6) (w 0x2dde1088b769643 0x2bba5bcc489095d 0x155c56e4b7b8c1e 0x266e2f7899a95bb))) (q (q (w 0x19525a2c5f11689 0x13c25bec36d06de 0x2625bfc5f905de 0x2e0e1db8b8180c6) (w 0x1b525c2c3a50b81 0x2df42df4b878d2a 0x134c0e284cc9713 0x155c32d862e838b)) (q (w 0x22ba5c5c5ef0c16 0x193a32ec4390cba 0x70c0aa4b8d8902 0x2e464548232971f) (w 0x64009801d0e45 0xf241fd4b93905a 0x2e5e2fa84e8972b 0x2e662c285f509e1)))) (q (q (q (w 0x2e6e13a827b11c9 0x18d25cec03302a9 0x9ba5cfc26d0cd2 0x38a5d0c0af016e) (w 0x145c4354ba3848e 0x22a41184ba58a0a 0x91612281a8974f 0x2ea6319862f0392)) (q (w 0x2be643a801315f1 0x46a3fbc7f70445 0x96c30f4ba39746 0x1b245584bab8bfa) (w 0x190c13d827506b6 0x4942534bad8c8e 0x9b43184baf872e 0x28a25d8c5d70bca))) (q (q (w 0x1b1c33e8a298192 0x2ed620b86089767 0x165a5dbc1b90c45 0x8825dcc1f306fa) (w 0xfea5dbc259176e 0x2eee06482330086 0xff25dec35705d1 0xb6c2714bbf85a6)) (q (w 0x1eaa5e0c1370266 0xabc2644bc38812 0x2f1e09b8131178b 0x1eda5e4c20113f9) (w 0xee42de4bcb8cca 0x2f3e37c8730979b 0x2a3220dc41b07f1 0x17e45804bd1896e))))) (q (q (q (q (w 0x4d4099823297a7 0x16142fa894297ab 0x1a26344805897af 0xc12545c4b71515) (w 0x141c3df4bd98672 0x15bc22a865497b7 0x2f7e2f383fe97bb 0xf242e84be18cb2)) (q (w 0x190a5f1c137026a 0x194a5f2c5fd08be 0x12843db4be78bea 0x2fae17e84a097d3) (w 0x2fb63d7840d0f55 0xa74205859d0cdd 0x15c0fa863b0406 0x29a44fe82710502))) (q (q (w 0x14745ea80c7169e 0x64c0c7818b0f9e 0x1a5c36e86cf0c2e 0x93c12d80bb0d26) (w 0x145f682250442 0x1e943d781310016 0x7d44fe46cf826a 0x2fb616083ea94d3)) (q (w 0x162c5c24bef8be6 0x2fc628e87ce970b 0x2fa25edcb2317b5 0xa74271866507ea) (w 0x16b42d281f50b06 0x1f5c0c781370266 0x138459187be97d3 0x2fa43e5858114ae)))) (q (q (q (w 0x1c7415d83131552 0x131c36f86e30dda 0x18643eb828107c2 0x2f8c11085fd049e) (w 0x1f1409781350266 0x63c09b8131000a 0x1b3c1e487a50326 0x295a002c78504e2)) (q (w 0x17f412787d717b6 0x4bc09a8be30442 0x1b3c3d281310f8a 0x1c7428c87ca8e3b) (w 0x1e145a782fb000a 0x4cc3e78233018e 0x1c743e54005826a 0x194a38ec7ab0a2e))) (q (q (w 0xfdc22a845d1796 0x1b8c15486ff05aa 0xa043df83e10bea 0x17f42ff8bc10fae) (w 0x1eac38e8be30bf6 0x9c40638785000a 0x4cc3e78b4f0466 0x1f0c0c9818f026a)) (q (w 0x1332002c6cf0792 0x17bc2ab84b71282 0x141c3dd87cb0f7e 0x1b3e27a85130a32) (w 0x1eac37fc511178d 0x199c590840f0f76 0xf8c05a87648e3b 0x23823c2c7a50882)))))) (q (q (q (q (q (w 0x1e9409887bf816a 0x1e9409888e09783 0xd440e58568978f 0x18d408185ef1797) (w 0x884127863317b7 0x19ac3d28131026a 0x1e1438e8bc10eca 0x17442fd80050fa6)) (q (w 0x1c761e48137026a 0xa723b2c6f705d1 0x129a367c6cf14d2 0x27d45e487858252) (w 0x1b3c33487cb0a32 0x1ac4140845f0c06 0x1b4c36c86db0dba 0x8cc13880c704c2))) (q (q (w 0x63c0c58133169e 0x143e987c30326 0x88412781370ba2 0x1e943db891b0262) (w 0x4d43e7871d0792 0x1f2c4cd87ba8d9f 0x18ca36dc5190a26 0x179c1f546dd8882)) (q (w 0x1eee12782208e3b 0x1e940988135053a 0x2d3c4fe81f504e2 0x29a62c689c68f87) (w 0x146436d8b7b0f95 0x1f0c110824f053a 0x1e9409887c5025e 0x1f4c09a8b4f04e2)))) (q (q (q (w 0x1eaa097c7cf000a 0x1f2c22f840d163e 0x197c33487b70fae 0x1ebc00287d30cd6) (w 0x1742002c12f0d9e 0xcc165412f8c06 0x1b6e0fa829c8d9f 0x23ba3d5c271049e)) (q (w 0x14745e147c384da 0x8845a787ab13fa 0x143d98131026a 0x32a3d5c7a50f9e) (w 0x245ea8b4f04fa 0x1a643e2c0050016 0x197c13087d70da6 0x185c3d581930316))) (q (q (w 0x4c409a8bc10442 0x1ecc20187af0f4a 0x13841754131800a 0x2aa425083050c82) (w 0x1c4437d85510626 0x2d3c3e2869b0d3e 0x140c580090266 0x17441ef861b0dfe)) (q (w 0x2f1c09a85fd026e 0x19bc2ce8bf10f9e 0x1edc3e987ab0c76 0x32c47682808267) (w 0x245ea8b4f0212 0x140c9818f0016 0x198c3eb40098266 0x12a41ca87cb0266))))) (q (q (q (q (w 0x4c43d587b70012 0x1ecc20184070f5e 0x143d98bc3000a 0x262d18a5c800b) (w 0x2f5a005c65f16dd 0x19a43e141318cb6 0x4d627c89bc8267 0x295a09bc4f9136d)) (q (w 0x17bc56e418b841a 0x64e28189f0831f 0x289234cc4f914e9 0x14bc50046ff8be2) (w 0x1e962fa8ad48e23 0xda23d5c4fd13ed 0xc7c1e1436988de 0x177c27843c3878a))) (q (q (w 0xc943d243c589da 0xda61c2836889db 0x13c6283851310b1 0xf823d2c14911c1) (w 0xe2c1c1804f120a 0x1405b83050612 0x1ece00e8ade8f5f 0x40a3dbc4f91595)) (q (w 0x1f1631a87c39796 0x8dc04e8a6f120d 0x604112822103a6 0x57c10889110466) (w 0x6bc11047cb800a 0x57c10887cb0302 0x1f2c01182248f97 0x1f3e0c187cb8422)))) (q (q (q (w 0x524259815f09fa 0x1f5e3d585310fa7 0x60c3d585310f95 0x1f2e259815f09fa) (w 0x14c436185450b01 0x1742476c0050e62 0x8a413789078e12 0x224416e82db0182)) (q (w 0xac400283f707f2 0xf241f083c9055e 0x2dc059825e936f 0x27c60a78224937b) (w 0x2cda4fbc3c91251 0x57c11949fd800a 0x28961a486349403 0x1b3a52ec3810615))) (q (q (w 0x8e41174ad5868e 0x24cc2704add846e 0x2b7e0ea81d31267 0x12cc59bc2db09bd) (w 0x182c32f8be6969f 0x2a6642e8a9896df 0x2dee13684410f89 0x11e25e0c65f16c5)) (q (w 0xfea5e1c6c50e26 0x150c2624bc785b6 0xffa5e4c5cb0556 0xf825e5c5f707b6) (w 0x8641194bd593fa 0x24bc1f04bd78182 0x2f9e0ed858297c7 0x1433886930171))))))) (q (q (q (q (q (q (w 0x2fc60d6815097d3 0x211a5f9c3970951 0x1e8a5fac46708c2 0x2fd65fa879108be) (w 0x25ac42f85111035 0x2fde2c9865892d7 0x31c239827d11ed 0x1d14093876297f3)) (q (w 0x48c092874297f7 0x14e44ba4bfb97f6 0x206a4bac5f509e6 0x1d1a5fec39b072e) (w 0x1d6400c8013003a 0x3040648be897ff 0x17dc24083fe9803 0xecc21f84ae9807))) (q (q (w 0x7440ed85aa980b 0x2d262e38b48980f 0x27924bbc28b12ed 0x5242898c098a82) (w 0x16ac0d987109817 0x10541e94c0d8b4a 0x7bc0e3824487a7 0x47408d80fd01fe)) (q (w 0x8bc01f80ca81fb 0x151447241c78462 0x1426484c70672 0x180c2348642848b) (w 0x303e37e82e8882b 0x14234846f11c9 0x304e28883049823 0x1fe24bec00512f9)))) (q (q (q (w 0x144f447f9800a 0x19c6002867093d3 0x19d2006c0050019 0x144824675800a) (w 0x9be002826e920b 0x19f233bc0050ced 0x14363467d800a 0x1b2600286c88d8f)) (q (w 0x19ea361c0050d85 0x1435f467b800a 0x65e00281968d7f 0x28ea402c0051009) (w 0x144724a3b800a 0x29660028a5891cb 0x290252fc00514bd 0x1459c4a41800a))) (q (q (w 0x2eb60028bac9673 0x1fda5cdc0051735 0x145d047f7800a 0x160028bb29743) (w 0x210a5d9c41f0935 0x14845454c158806 0x305e0a488389517 0x1a1260ccba10639)) (q (w 0xe542d54c1b8ce2 0x4c00c873e983b 0xc7260fc84f003a 0x17342704c2184de) (w 0x9ec4884c238466 0xd1c5124c2582ca 0x18d4306844c944b 0x5241124c278c62))))) (q (q (q (q (w 0x29a65348b2a9853 0x182c4a185d30c5d 0x72c0e481029857 0x2a421480e2985b) (w 0x7240df829c8153 0x190c1ac85a48853 0x15f42724c2f8aee 0x2e8438382dd02ce)) (q (w 0x59e472831d0e06 0x30c623782d507ed 0xb6c16e8ba10e11 0x30d604e8be89867) (w 0x30de22e84570e05 0x255261cc1d50afd 0xaa46104c3b816a 0x22660a48898987b))) (q (q (w 0x17942f5c5eb0499 0x261e0ab8986987f 0x16e2620c16d09e5 0x310e29b85390772) (w 0x14dc29e85ef0c61 0x133436784ce988b 0x311e0ab84f28d9f 0x14dc2f9852116e9)) (q (w 0x17c43184b758a76 0x1332624c5370a7a 0x3022625c4cf173a 0x147c2754c098292) (w 0x313e0a48186989b 0x14e4275804909d1 0x101c55d4c518a76 0x1c0c37c82e898a7)))) (q (q (q (w 0x315e17a83fe98ab 0x26da62ccb350f35 0x244262dc5fd08be 0x17f44514c5d82be) (w 0xb042f984cc9147 0x12a262fc53b0a6e 0x2e742674c61824e 0x318e29d8537033e)) (q (w 0x15c632c15f0309 0x318c2928c679032 0xc94197832b17fe 0x206402b818698c7) (w 0x133426a85250282 0x2ffc29d853718c6 0x7d4192832f0656 0x318e43c8507041a))) (q (q (w 0x128422f84091575 0x16e46218381183e 0xcac19285390a4a 0x22046338537065e) (w 0xa6c29c853d0ca2 0x21e42838c630ba6 0xc940fa820d17fe 0x310e149832f0656)) (q (w 0x11542448c59107d 0x14f432886550bee 0x26c44864c598a72 0x30441f0815b0056) (w 0x14b41e488b1082a 0x15c42fe86430a06 0xd6430f823718a6 0x16ac32185470a92)))))) (q (q (q (q (q (w 0x15c42fe88a31372 0xcac1928c591102 0x20b443a8503065e 0xe1c22c8b9a82b7) (w 0x16ac32185470a92 0x15c42fe88a31372 0x2f52629c5030a5a 0x3241c883e10056)) (q (w 0x223c458815f17ae 0x20fc44a84a10792 0x194432a85f708aa 0x56c60f8c531102) (w 0x20b414b8c4510fa 0xc9429c853d03ea 0x21d4149832f0656 0x56e14d885d1886))) (q (q (w 0x133c26a82c10a51 0x314e2f9853b0a6e 0x504281815f0301 0x13640fa815b18a6) (w 0x56e42e8c4310ea 0x1faa621c54911c9 0x57c0fa81810292 0x1b1a0adc15b09fa)) (q (w 0xb6c1824c5984a6 0x319e2fa865098c7 0x303a634c2750009 0x151c5584c6b84de) (w 0x2d7c40c4c6d8d92 0x2a6402b8c4e96bf 0x13d4291851f1032 0x313e197832b064a)))) (q (q (q (w 0x13ac42e85d3099d 0x61c0ab81410292 0x147402b8c6f830a 0x8345ff853703ea) (w 0x14ec0ad886910f2 0x14e4192832b065e 0x14dc29c8c6e98e3 0x67c6254c6f8a76)) (q (w 0x16e2639c53b0a6e 0x206429b829b061e 0x14e41e2853918e2 0x5b2638c15b10d2) (w 0x133c2e98c5198a2 0x5040a48c7590ba 0x7d463881570302 0x56c43485370346))) (q (q (w 0x31442754c718a76 0x144c42e8c730ba6 0x21a443c81a318e2 0x314629c853b02b6) (w 0x31d2638c51910f1 0x55c0c089150282 0x31d629d85370346 0xa6c3188c0910f9)) (q (w 0x8440a48221049e 0x13ac2e98c731532 0x314443a8c7118ea 0xc9429c853d03ea) (w 0x14ec29b832f0656 0x20b2628c15b10d2 0x312433a8c71815e 0x302402c887d0d0e))))) (q (q (q (q (w 0x14ac0c3802305f6 0x13d425c81490f4a 0xf442e846878b3a 0x1b1c384867d1813) (w 0x88412c82530d92 0x263a624c17100aa 0x1c1c2e84c75843e 0x135c36183d118ef)) (q (w 0x51c63a822304a6 0x17f462481870286 0x1484622881910fa 0x5640ae868710ba) (w 0x84427a88690a5a 0x51c13d8c688d0f 0x6041178bd70286 0x84427a852d0d0e))) (q (q (w 0x1b0c0518c768d0f 0x13c13d827509ae 0x8cc1178143028e 0x31261088181030a) (w 0x31a64988407109d 0x19f438380a10ba1 0x96412986c70d86 0x5c402a88e10442)) (q (w 0x31240ac815d18d2 0x12e4622887d0bfa 0xb4c17788190a56 0x1a1c55d85f909e6) (w 0x7d42ce820f0102 0xc940d18539033e 0x14ec296832f0656 0x28610884f510d2)))) (q (q (q (w 0x21d41068c4f17fd 0xa5c63388810142 0x14e429e81f50536 0xa4c197832b064a) (w 0x286628815b10d2 0x29422a80cd0239 0x3041e883f90f36 0x17f4624420f97f2)) (q (w 0x319c622888110fa 0x148440c829b052e 0x55c0c0814910ba 0x14e429e81f50142) (w 0x56c43482930a5a 0xfe2050cc5109ea 0x17d4595415b8182 0x2ffe02381208d0f))) (q (q (w 0x1faa022c0450241 0x17c431740a18142 0x8ba622c5370a7a 0x26541f5493f927e) (w 0x312610f83e6932b 0x8d2627c4950cb1 0x131a628c13507ea 0x2e32634c1b5037a)) (q (w 0x2e3629c853d0bee 0x2b2a63ac26f0df9 0x19d446e4c79855e 0x2cfe16d8b3e91bb) (w 0x264260dcc1b00b1 0x2cfa4c8c2e50192 0x115441f8c7b82be 0x14f432886550bee))))))))) (q (q (q (q (q (q (q (q (w 0x149442e4c7d8a72 0x1b2439c4c7f9032 0x320e2ba88e49903 0x13de2a0814909ed) (w 0x1282642c5fd0c39 0x32261ca8c8788be 0x322e2a2854311c9 0x882023c04705f1)) (q (w 0x15ec3214c8d8426 0xabc5604c8f88c6 0x324e33d87249923 0x32560b082e50269) (w 0x19da64bc46f0639 0x8cc64cc6c302ba 0x32762f786369937 0x187264fc15f1721))) (q (q (w 0x3112650c60104a6 0x15e43614c458872 0x32962fe89709947 0x329e2d581b30b49) (w 0x14ec29b85ef09a9 0x32ae2a3861a9953 0x19da656c6650ca9 0x6040c280c9004a)) (q (w 0x30e40ed823517ae 0x1c0c362872f0afe 0xf245f14c398a5a 0x19ac2208b62995f) (w 0x32ce203883e9963 0x32c43bd80b51162 0x14dc3358c45105a 0x263c43e4c458fd6)))) (q (q (q (w 0x59a65bcc45196b 0x22c449489b708d2 0xf2465785d11862 0x103c2058819105a) (w 0x96410885fd0a5a 0x21f465b87eb04a6 0x59e4278cb3188a 0x9c414588ad0f35)) (q (w 0x57c0638232936f 0x1224434879b188b 0x14f44db865518ce 0x1fac10886650a72) (w 0x32ce0b38881109e 0x32cc41f86651719 0x59e42781671102 0x147443a8bcd1031))) (q (q (w 0x28429b85390a32 0x59c27a884f10f2 0x213e0d6822082cf 0x15c44b885c509c1) (w 0x145ba8c70971b 0xa40a4814310ba 0x84429688010442 0x2f360a3800496eb)) (q (w 0x98407688e1041e 0x844296867b0da6 0x83e13d827504e2 0x7fc0c0822d1129) (w 0x95c3bd8b6b105a 0x93c29b853d0286 0x83c50d84a69967 0x19bc30b8cb30d92))))) (q (q (q (q (w 0x284296824f053a 0x1fac0b3845f093a 0x220413d827504e2 0x57c5eb420f8b3a) (w 0x50c43480050cdf 0x20041108b750052 0x201250dc2110a5a 0x206400286c30182)) (q (w 0x88450d80290286 0x59c22f852d1002 0x286e13d82750422 0x1f44ab8bff0789) (w 0x14e429185bd0776 0x28429b832b0346 0x23844de882c96eb 0x21740a3852518be))) (q (q (w 0x26443eb8bd70cfa 0x2dd409049bd82be 0x127424c89bd10d2 0x59c1f6832f0656) (w 0x96433d86d30d8e 0x83c43a866910fa 0x9c4050824f053a 0x9ec29687eb1436)) (q (w 0xc2a4dec88104ea 0xb540948b7580ae 0x14b45d6857f094e 0x206463d816708be) (w 0x1b243588739137a 0x2f945d582590d8e 0x21d4334887d0bfa 0x286c127820f053a)))) (q (q (q (w 0x14b4138827504f6 0x59c440845f0142 0x912107c1050fd6 0x148443a885d0292) (w 0x59a4dec52d0a46 0xe2c2504a1b9912 0x26f440c8a1b1872 0x21a4169835f078a)) (q (w 0x56448785c50c0a 0x27cc3238c5d02ae 0x83c488889b0c92 0x59c440845f0a72) (w 0x1ffc3cd420f8fd6 0x83e3f58881041e 0x55c1168bbf12e9 0x14ec0d387c9033e))) (q (q (w 0x8c40d3c15f10d2 0x11840638b911152 0x314c42e47c982ce 0x88422681410292) (w 0xa74615824f04da 0xc9429c865f0d0e 0x12740508537065e 0x32433b48a982ce)) (q (w 0x16ac1cd8c1a92eb 0x187a4dec167183a 0x32413784a1147a 0x59c2968bd71722) (w 0xb4c49888189437 0x31bc2fa84f30a42 0x57c0b8816f10d2 0x51c42e8a1b02ae)))))) (q (q (q (q (q (w 0x14ec29c8221130a 0x59c3f58211041e 0x6040a389bc9437 0x7e40ef80c9030a) (w 0x69c5208bd71722 0x1fac3e4863b0a5a 0x1440c341a7841e 0x19f409481470402)) (q (w 0x56435f86c70d5a 0x8c411780c90182 0x94c12c825b034e 0x1f24108852d1436) (w 0x187a0d3c20f0fd6 0x17140ef89bd9482 0x8cc1fa84e309ca 0x17d44348c5d02be))) (q (q (w 0x69c22a8659176e 0x18ec29685390a7a 0x83c3f587c90422 0x286e2528166834f) (w 0x17140ef89611379 0x8cc1fa84e309ca 0x17d44348c5d02be 0x69c50d84550cb2)) (q (w 0x21d44db88a910fa 0x18ec29685390a7a 0x83c3f587c90422 0x31f40a48c7e834f) (w 0x16ec12788690442 0x26dc3318a5718ce 0x28429b85390a7a 0x1fac3e4879b0422)))) (q (q (q (w 0x26420d3c1a7041e 0x77c270420f82d2 0x100c63847c983ae 0x313a454c04f0cee) (w 0x1a7a4dbc5390a7a 0x1afa50dc1c7001a 0x28f6356827504f6 0x4144db81291102)) (q (w 0x326a4dbc2710a5a 0x1e6c13982790212 0x14b405a80af136e 0x100c41649b78422) (w 0x69c41f89b7105b 0x29644548c64936f 0x9d413d859d0d86 0x31cc44088690a52))) (q (q (w 0x26dc2e985f70bf2 0x102440c87eb0a5a 0x1282454c1a7107e 0x102440c88a9072e) (w 0x12940d3883f02ce 0x5240a1885d02ce 0x8444008221028e 0x147c42e48a98fd6)) (q (w 0xc2449882af10ea 0x17e427984eb05a6 0x14e40ab815f10d2 0x69c41f81670a76) (w 0x20644ae8874936f 0x217416982ef0a3e 0x5c42fc84f309d6 0x8840ab88690292))))) (q (q (q (q (w 0x14e4108891118ba 0x69c41f81670a76 0x21f2454c7eb1152 0x1dec226825b193a) (w 0x14dc19783250a7a 0x25761278167093a 0x2eb60d38409107d 0x2efe0ff81bd0b59)) (q (w 0x21f43348b1f10e9 0x93c0508271053a 0x107243ec1671152 0x22042fe8b9b0796) (w 0xe0c06688750cc6 0x128407f838b072a 0x256c12c844b0ef6 0x9c414e887d0c2e))) (q (q (w 0x284296832f064a 0xf74454824f093a 0x21f63f581670422 0xb4c3d783030941) (w 0x5c42fc84f311c2 0x31740ab89b710d2 0x2eb440c887d1222 0x20fc29d852d0a72)) (q (w 0x14b63f58167034e 0x1ebe0a484b30f9d 0x69c41f852d1059 0x1f3e15788d28a5b) (w 0x20fc29c853d1499 0x14f62968455034e 0x40c1de86690895 0x1ba403e805f0132)))) (q (q (q (w 0xcbc19583250346 0x68e0b3849d0142 0x112c4a68ca910b9 0x1d6402b8103136e) (w 0x1bc0aa82cb00d6 0x2eb440c81a3001e 0x1e6c08e812101b2 0x14f414e888108ce)) (q (w 0x2841978325033e 0x14b41ee8455093a 0x286a0cfc7eb02ce 0x89457880af08ce) (w 0x1540b885f9052a 0x20640ae89b710d2 0x9c45d6891118ba 0x14b422a81a7107e))) (q (q (w 0x32d20d1c1670422 0x67c440824f04da 0x67e3f581a30a7a 0x88c0a4895d10b9) (w 0x67c3bd80b511c2 0x20b41ee87eb0422 0x133a0cfc1a7107e 0x2dc33b41a38bde)) (q (w 0x198c6438880834f 0x21d42de85bb0702 0x28429b85390a32 0x21e40b3819f09ea) (w 0x2d7c43440a1907e 0x14ec29c85070a3a 0x2840cf84f510f2 0xf402181848143))))))) (q (q (q (q (q (q (w 0xd642d5416785d2 0x10461a419f86c6 0xc961e4889507ee 0x1bcc18e82bb1581) (w 0x61401c8b948657 0xf82197c16105ca 0xd7c4c1452d856a 0x14e623783f70a6f)) (q (w 0x11e229dcbbd07ed 0x3244174453d8e2a 0x3082374c6fd063a 0x57c3d58bd70a62) (w 0x1dee02181828eb3 0x2dba3cdc6df0501 0x169443947eb8516 0x31945f881829033))) (q (q (w 0x19f463586bb02be 0x60c5f88184905b 0x7e45358a3a907f 0x77c140485d8b5a) (w 0x9c17f89fc90d3 0x9840cb86d690eb 0x273a43cc1af0daf 0xc7243ecaab04d2)) (q (w 0x11a423785fd195e 0x27f401681829103 0x22a643a82db02be 0x234e15882d51841) (w 0xe7a4a6c66911c5 0x103c3ee495d8402 0x174251dc7e3136f 0x8c54b4a4d8476)))) (q (q (q (w 0x8c0148186952f 0x2bc6037804a9557 0x2d7e29a85330ba1 0xc725b7c5231731) (w 0x7dc3614b958552 0x234c11688f083ef 0x1aec15782a9107e 0xf241fb80410cfa)) (q (w 0x181413b48f1912a 0x2eb6301831c84ef 0x4ba0d9c1b3030d 0xabc15488d31866) (w 0x61a097c0af0792 0xbfc47840098012 0x26dc478c3c907ee 0x225404e87e90056))) (q (q (w 0xf241f088b10fc6 0x22e0458c1a9873 0x6bc0dd8c4f830e 0x9d4302864a8377) (w 0xd7c1b081bb04c2 0x19dc36a8bbd18d6 0x1f2c110892918a7 0x317e10886170292)) (q (w 0x1b40a181bb0441 0x317413d82750d86 0xaec189833518d6 0x1a445d086f3025e) (w 0x2d7c05780b70cee 0x2cea097c3c90422 0x50c26b4c6f84ea 0x4bc1f04c718422))))) (q (q (q (q (w 0x1abc59a812b18be 0x2bc5d086770dfa 0x10445880b5016e 0x30e444a83c907ee) (w 0x31ce17d841098bf 0x31f6298898310f5 0x224412c827b0d85 0x324617f83e098ff)) (q (w 0x61c0c0815f18a6 0x31fc0958261035e 0x1b546378c710442 0x2e8433b86fd0d5e) (w 0x30445880b5016e 0x30e463e8b350422 0x22541fb804118be 0x64c1d04c398792))) (q (q (w 0xd5c19a89fd177a 0xf84250812711e2 0x9bc25286fd0e1a 0xfdc0208a85186a) (w 0x64e44a809d0792 0x64c478c02b07c1 0x64e61c83c91162 0x314e30282370c8d)) (q (w 0x8b413081af0301 0x15fc6448c6a98bf 0x2444324815906be 0x88463f8c5f18ba) (w 0x1ce436a8c6f18e2 0x22c405b8ba10cee 0x64c48d82110182 0xf241fb8041150a)))) (q (q (q (w 0x16a20c9cc39112a 0x30e60fc818503b6 0x147c2c284b7172d 0x31fe38084b498fb) (w 0x174264dc2d505b6 0x7e43614c9d896a 0x7f40fb4ca983fe 0x155c29284d083ef)) (q (w 0x74460d818283fb 0x74633b86c303ee 0x1882646c2531919 0x80a12ac60104aa) (w 0x32d61ce8cb3810e 0x257665a895d0b49 0x602045c08b0309 0x1b0a65ac9e903a2))) (q (q (w 0xc4c5ea4cb782b2 0x32ee11d86089973 0x135265ec26d0f05 0x60265fc5ef0c5a) (w 0x602660cadd1952 0x51c4704cc382b2 0x74c0c24cc5816e 0x181c00281591222)) (q (w 0xf8417f82a9063a 0xb5410883c90286 0x6bc17f8186998f 0x88411d826107c2) (w 0x2d410883c9198e 0x17fc5ca83e0998f 0x2d7c61985d1198e 0xb5436a83c90422)))))) (q (q (q (q (q (w 0x19dc13783c91252 0x30406488b1198a 0x257602e895c972b 0x1692663c1dd00d9) (w 0x8fc10185d109b6 0x2b7c0bc8005010e 0xcd419c833b0116 0x50c09583e113fa)) (q (w 0x1b34357821116be 0x31ac62e8cc702be 0x1a441e480b51972 0x2b740e840878cee) (w 0x60411084db835e 0x32e4635815f010e 0x21e1e4821116be 0x169462781751965))) (q (q (w 0x32ce11d85d10976 0x174130819115ba 0xad41af83610376 0xf846358bbd0256) (w 0x21c0a487cb0442 0x9bc37e83c90422 0x1b5436686af0d1a 0x22a043c0b50cee)) (q (w 0x174402e8601196e 0x2ef425a831306c2 0x1bf433e8b5f18d6 0x1b3633b868d04de) (w 0xf8465bc3390c45 0x74c3614cc797aa 0xf2410f8cc69993 0x74465a86cc998f)))) (q (q (q (w 0x331c110825304b2 0xf241088b5f0256 0x1b3605a86770d5e 0x4ac1b081d1189d) (w 0x31ac5de805d04a6 0x1f2c58a8221176e 0x2e5404386cd0292 0x1a3435788b1016a)) (q (w 0x331413786770dfa 0x3041e4821116be 0x61a043c0c9018e 0x103c40143619922) (w 0xfdc63584d90fc6 0x225406480c10792 0x31ac2c087aa8d1b 0x1742366c26f0e72))) (q (q (w 0x12fc5cac22f047e 0x1b32648c21702de 0x3ca366cc6b14e2 0x8ac2e8812d0482) (w 0xbfc17e883f0112 0x6dc0c4806d07c2 0x1a441b08151036a 0x1aec33b86af0d4a)) (q (w 0x4b407940898cfa 0x1b0c0fb81af0362 0x8ac2e882410c0e 0xaa4469883f02b2) (w 0x2243f483e105fe 0x31c16a82db096a 0xfdc04388b1064a 0x19dc35786a50792))))) (q (q (q (q (w 0x324060867d0d76 0xc4c3464089912a 0x225406480c113fa 0x27f20d8c3c907c2) (w 0x8f407942418626 0x7dc10b8add045e 0x20b40af8c1b0106 0x27f4189833b18d6)) (q (w 0x2240d840838cee 0x22541e483f7010e 0x1b0c64886988113 0x29c40ff85310b42) (w 0x19dc63586cd0f56 0x2244fb8a3a8363 0x22541e483f7010e 0x2262e4861a810f))) (q (q (w 0x19945bc4361845e 0x22c447880868d1b 0x2fac1f040878792 0x1a961088b5e8d23) (w 0x1a461e4869107ed 0x7f44cd826d0ed9 0x10dc24b8ab483fb 0x93407f811d0436)) (q (w 0x9b414e8aef01b6 0x217c3ba87950c16 0x86e05088650f7a 0x2dc4fe83350941) (w 0x1041f183e1013a 0x1a4444a83c907ee 0x49c60d424d810e 0xc4c19a882d0946)))) (q (q (q (w 0x1041928beb13fa 0x2741f083f70056 0x22c404383c9112a 0x3c035424d849a) (w 0x36c08c80fb00fa 0x82c10387c10352 0x1ddc1458a570266 0x1ae0508b6f0f2e)) (q (w 0x1f1421b844915f1 0xa2c09846918efa 0x20b640a878d0d9b 0x23c60c08add03ed) (w 0x2562035c06b1059 0x1e8c0998a2b086e 0x1ae348806b0f06 0x221432b8b6f10dd))) (q (q (w 0x23c40ab806b111a 0xd5425181290102 0x8846358bbd049e 0x2a1c10880c70f96) (w 0xb4c48d84b90326 0x19dc3578ba10dfa 0x1041f180b7015e 0x52453183f7112a)) (q (w 0xf2404383e11252 0x2434c406b849a 0x12841cd8bbd1836 0x2dc0a4892900d6) (w 0x2e8439686fd015e 0x104043824d07c6 0x2644a83c907ee 0x32d418e8253156d)))))))) (q (q (q (q (q (q (q (w 0x12842a78357177a 0x2458a89e51252 0x2dc5d080af0dfa 0x298c1fb804107c6) (w 0x21c1e48149112a 0x1b343c44009849a 0x3192035c7e70fda 0xd5c5de8c1b0362)) (q (w 0x1bf425284a1024e 0xf8415b832504de 0x93404381931252 0x10400488b1013a) (w 0x2644a83c907ee 0x21e15482dd11a5 0xc741fd80c51741 0x2bc1e482a9010e))) (q (q (w 0x1dea062c47108d6 0xe40c14193807a 0x64c1fd803f0363 0x93619c85ac8327) (w 0xc9626a802f171d 0x9364fa824d0639 0xd5e32f866b10ad 0x1a460a18257044d)) (q (w 0x31aa052c0c10149 0xfec34cc23302be 0xf240638471018a 0x1602062c0af0422) (w 0x57c62e84e503be 0xcac2e88c33096a 0x2d7c18c8315082e 0x1b3639c83c90422)))) (q (q (q (w 0x1c242e8823f0c11 0x1dee108891109ca 0x1c241108cbb0ba1 0xc2c3bd815f02e2) (w 0xd741ac83631972 0x1dee38d821108f2 0x195443285ef09a5 0x32b442a482d86ae)) (q (w 0x8840a0882d111a 0x15bc2ba828115ba 0x317429484e504e2 0x12c425a84d902be) (w 0x17442ce82fb1866 0xc5420b86cd0656 0x2e8422a877b0632 0x2bc00686e30cfa))) (q (q (w 0x8445af80c5054e 0x1814121477b8792 0x50c10f84d704ea 0x1904272482d8422) (w 0x6ea469c15f18ba 0x8ec130818900da 0x88446987090ba2 0xc741548335105a)) (q (w 0x4bc234846f01aa 0x2d7c062812b0ef6 0x2e8405a83c90422 0x1a9c33886d30d56) (w 0x2bc33a868f001a 0x57c31f890681ab 0xf82097c2330462 0x331400488b101aa))))) (q (q (q (q (w 0x3561e482111776 0x86a34cc3f50d31 0x86e3ca88650516 0x26bc44387eb10d5) (w 0x319a0fec21b03fa 0x21bc145821b8b0a 0x7f4446888513ae 0x5040b785a9150e)) (q (w 0x8fc2c182211222 0x17ec30481910476 0x1ce410887090ba2 0x7f610081288323) (w 0x77c2c08a330b5a 0x6440af8c5d09ca 0xcd419c869907f6 0xccc1f082a70552))) (q (q (w 0x117422f8457186e 0x1ce435580d508c2 0x2bc5d086710cee 0x2422a88b1016a) (w 0x8445dd8b5f198a 0x5d44ae40d58792 0xe740dd805d189e 0x64633886cb0d16)) (q (w 0x16941cf82010b4d 0x5645f3806d0322 0x19d434781490f96 0x1aac09582af056a) (w 0x136c489406d8ce2 0x12ec03641918292 0x1c3418e84170ba2 0xabc0c882b50e72)))) (q (q (q (w 0x1b61e4821116be 0x6ec02e8cb304c1 0x1b41ac836506c6 0x314095819102b2) (w 0x8445af82af056a 0x2e8405a81490792 0x1b4c36586ab0d16 0x325a02ec0af0ce2)) (q (w 0xf8415a805d08d2 0x2e841e4821116be 0x1742968c3680bb 0x238411080af0cee) (w 0x2d7c5dd80d50292 0x241e48211198a 0x1b60cf855080bb 0x17d425b85851899))) (q (q (w 0x57c10f8cc081ab 0x1b342e88709156e 0x2bc33b867d082e 0x22c45d08881198a) (w 0xf241088b5f1776 0x7dc66186c68257 0x188c094821f04a6 0xcd419c84a9176e)) (q (w 0x1c6c108831d08f2 0x5e403686228323 0xc4c10882210286 0x24440e9818080db) (w 0x87c12c86c702b2 0x1c242e8860100da 0xd8c15d830b1302 0x644189835d06b2)))))) (q (q (q (q (q (w 0x1aac1f080c50256 0x19dc379872d1102 0x2bc5d086710cfa 0x17448d80091162) (w 0x8445dd8b5f198a 0x74c488406d8792 0x19f436381591226 0x884057825304b2)) (q (w 0x2eec036814911c2 0x1741088cc516be 0x15c464e405d8792 0x6e40c3406d8c7a) (w 0xaec37886ba818b 0xe401f830b107e 0x41ae835907f6 0x20fc01f83fa8257))) (q (q (w 0x243435d82dd009e 0x6000812b0e02 0x64623584711842 0x26020ddc5e50999) (w 0x19543f388030ade 0x182c4bb828b0bea 0x18fc2e8423b8cd6 0xe7e06a8872873b)) (q (w 0x281226dc51f0999 0x8641ce86098182 0xb40138182873b 0x1fb231ecbd704de) (w 0x1f943f987e701aa 0x21fc1cf88668d1f 0x21c635439f90b6 0x2b404346998056)))) (q (q (q (w 0x1b2e20787690fba 0x1b363f4863304da 0x1fa436684410d95 0x1b3613687688d97) (w 0x17bc30586cb07c1 0xf243f187e50fe6 0xf2406383fb06ae 0x1fc4458847308d6)) (q (w 0x1c3601e883e8d97 0x1c341fd477b82ba 0x1ad433a80c902ba 0x1f2e2b281548e1b) (w 0x18f437a815f05d1 0xaec35e86eb0ef6 0xcae18a831b0656 0x15bc2e68a7d0ca9))) (q (q (w 0x1bd60af898109c6 0x1a3c65480c50b51 0x55c0ac8be70d86 0x1acc2e8883f042e) (w 0x9bc33b86710e12 0xcac16e82fd05fe 0x1cbc23c831b082e 0x3161e4870d0e26)) (q (w 0x9c44f585f50fcd 0xac22a80c50c12 0x14f2062c7f306ae 0x2f1c5eb800d0656) (w 0xfd4062815f05ca 0x3ca062c02b0792 0x6040a881b7036a 0x15c096806b1952))))) (q (q (q (q (w 0x174410b822b107e 0xc5420b841913fa 0x1c2435984790636 0x19dc33886ad0e26) (w 0x324600870d04de 0x3141fd86f5013a 0xd5c01584550792 0x8ec3c4406b8fe6)) (q (w 0x2744fe82fb0822 0xc4c1ae812b07f6 0xfb41ee87f300d6 0x1ae01584550792) (w 0x17bc062c4b709b5 0x1f943f388b30fda 0x4b6050828481e7 0x22da0d4c0a10351))) (q (q (w 0x2842b641b78142 0x99e05082668477 0x98a142c0a11211 0x28446442638142) (w 0x136e05089c68833 0x4a29ec0a113b9 0x28447540138142 0x16a605089ec8adb)) (q (w 0x7200cc0a10031 0x28456c401d8142 0x22ce05089c0905b 0x2bba45bc0a11589) (w 0x28459148c98142 0x23c60508ba891d7 0x1eca07ec0a101f9 0x28453447b38142)))) (q (q (q (w 0x7dc0d68a588143 0x59c10b86b714ca 0x21c5dd81930ef6 0xf2438686f70d32) (w 0xa9c07949078056 0x85c35b8ca89213 0x1bdc5dd877b02ce 0xf243868699010e)) (q (w 0x32a44b340878056 0x190413a87071962 0x2b4304839d0ed2 0xf243f187e9010e) (w 0x1ac484846f08d2 0xf821cec8b10d96 0x22c436583c900d6 0x1ae004805d0c2e))) (q (q (w 0xf8234cc2170ba1 0x85c654477b8792 0xce42d285ad00da 0x1fa4079831d066a) (w 0x32413786770cfa 0xac1ce83fb013a 0x22c41e4877b054e 0x11bc234861700ba)) (q (w 0x26da1cec00900d6 0x1f8c3f4831d0552 0x11bc234805d0c7a 0x57c4c8800900d6) (w 0x1ae1e483e1073a 0x1f9a1cec2171729 0x1fae3c487f30fd6 0x1faa484ca7f0ba1))))))) (q (q (q (q (q (q (w 0x117c230845500ba 0x8ba4acc00900d6 0x138c2c085cd03be 0x306a2c0c15f1302) (w 0xc7419a82a918c2 0x24035845708ba 0x1acc41f863d17d2 0x1745eb89910ce2)) (q (w 0x2602035c02b02be 0x1ac18b85311152 0x25640af8bd71322 0xf241f183c907c2) (w 0xc5e10b8a4c80d7 0x56404f89090c11 0x1b9c015863d04de 0x30dc38380010c7b))) (q (q (w 0x117c22e8461063a 0x303c1fd48a988ae 0x3b45dd8c010c7a 0x188c25485c90b8a) (w 0xaa419c87f1195e 0x1ac02e83c9066a 0x2422f845d08c2 0x291c43d49098056)) (q (w 0xf2448488a892b3 0x1ac4ac805d0012 0x24260dc81509153 0x22a61e488a907c1) (w 0xfec01f8039107d 0x25760c98bf102ce 0x1f024b3c2e907f5 0x1ef43ec87cd01aa)))) (q (q (q (w 0x7e42d649b78276 0xcaa4e0c5a50b06 0x32400083fb05ba 0x602e80090792) (w 0x186c55b81bd0aa1 0x27044848180938f 0x20fc18189c71952 0x2420b805d0456)) (q (w 0x6e40d9422b842e 0x564363825d0c42 0x8ac1fd8875107e 0x1acc20b85d1042e) (w 0x1cb44408709063a 0x19dc338867d13fa 0x1cbc004800104de 0x6ce1e4805d0e1a))) (q (q (w 0x1fb414586651511 0x10443c487f30fce 0x67c5258ca88457 0x19dc4fe82fb0456) (w 0x2b40d9846f0256 0x1741e483ed07ba 0x4ae015800908aa 0x1b9c14082370c3d)) (q (w 0x2f0c20b85d10e12 0x245c0de8b9a8367 0x5640d98469131e 0x2fa404f8bd70c12) (w 0x30041fd835d0002 0x17400483c90256 0x1fc4523802b1152 0x18f2000c06b00ba))))) (q (q (q (q (w 0x1ad438786fb12ba 0x11e438987150e36 0x245c3f8412b8056 0xc5415483390256) (w 0x241e480010626 0x6454806b00ba 0x9cc3638ca70d1d 0xbf45f3815702b2)) (q (w 0x243439b8bd70c12 0x11cc01588090322 0x2402e846b08e2 0xf2400080c707f6) (w 0x217405680868257 0x31c1fd846b08e2 0x1fa40958339066a 0x2445480010d96))) (q (q (w 0x1a3a043c3c900ba 0x21c4838bd702ae 0x11c423583fb0fd2 0xf2400080c708e6) (w 0x1a62000c05d0012 0x41f040878c02 0x9742a840018792 0x24c42e2861b0c3e)) (q (w 0xb6c027872514de 0x2434360826f178e 0x3b4311412b863a 0x4ac19a83390952) (w 0x2422b845d015a 0x4ae1e483e10056 0x64c19786b917e1 0xf2405c8be90d2e)))) (q (q (q (w 0x7d40c041b380ba 0x19bc0d9422b8282 0xf843f4802b0256 0x1fc4000805d0792) (w 0xa02095c06b00ba 0x1604525822f0aea 0x260427183630b9a 0xcac23c41b382be)) (q (w 0x4ac0d9835d05b6 0x1c3439787130dbe 0xf84004826f1102 0x264402e8a9717d2) (w 0xf24000815f17ae 0x44c041808a8257 0xfec19a833b021a 0x31c0c88235178e))) (q (q (w 0x2a5c5f480090792 0x57c5eb899100ba 0x41e483e10256 0x1743f8805d0fd2) (w 0x4c3a0400180d6 0x600088b080d7 0x28e2041c0390309 0x8dc31041138cf6)) (q (w 0x1b9c31e82810976 0x1ba4235841708d2 0x18240ac815f18aa 0xf8c536800717ae) (w 0xf2400083e11252 0x612095c00906ba 0x85c11a81451992 0x2eec0ae8193007a)))))) (q (q (q (q (w 0x4ac05c8be90d2a 0xf8415b8c0107f6 0x402e83c907c6 0x23941398bc28257) (w 0x330c36141919736 0x153c04381b383a2 0x6ca0e8c6770976 0x97431041b38cee)) (q (w 0x95426381b30b8a 0x1c0a0d9c19303a2 0x19dc53684c315f6 0xf8c05680b30366) (w 0xf24095892907c2 0x74c1b041d18002 0x188c07680f10116 0x5640e8835906ca))) (q (q (w 0x51400486770d86 0x6cc26184bf010e 0x24a41f180ad0166 0x409583c907c2) (w 0x22c0448bba8117 0x2b405981b30986 0x4ac1f1892907c2 0x1743f480010792)) (q (w 0x3043ac89668117 0x74c363412b800e 0x85c11a814502ce 0x5740c98c9507f6) (w 0x4ac33b80c91776 0x115c61b87010df2 0x1fac3f8412b88ba 0x315423584690367)))) (w 0x2f5c1fd815f06ba 0x11541e480070182 0xf 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,544992736228073557),(2,262469584605124754286561083396),(3,2515281262856333965351760735666195),(4,544992735825420373),(5,140204712960173),(6,220453289377796),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(34,999903582089371783),(35,1035941177416278159),(46,544992735355641909),(53,8043708269820587851828),(54,1000293939306824141793743487026),(65,468400752075923463),(67,68726054076475),(68,8389492787),(69,563016480854827093),(80,77078356160951919157158050),(82,3210102791484442050579),(83,1466523),(84,116010960257179),(98,9003096605238333579460),(106,1148550411634647206),(107,5719862355572869688666277330173964),(121,76471789772810122735419444),(126,8191345249716175872154),(137,32038784983802034472189980),(149,164714279970299058439255055233583246016516),(150,140200551743650),(151,123315119524099093088845846),(152,1148557009375518910),(153,139104395829405),(154,544992186539229222),(155,544996034964398118),(168,10773348927599370608644),(170,11544076420),(173,51682885648403),(179,98531291680769657102983216),(182,11678310534),(197,1148550408748392593),(199,9445872508951535780027),(200,2150173131189928839054456491720748),(201,468422195505561607),(203,1806001728584532012),(207,508963938873499696),(209,9335115478367811158180),(211,14647097629632178044934),(212,102266259734690),(216,468395254383566855),(217,8190921890456656052254),(219,105014904504479),(221,9261364533069216522436),(226,9003056068993060733060),(227,10256777048638680711186),(236,3355828239),(246,74357498236005667501826182),(251,1783483730447704081),(254,10625833520154844315676),(263,57181517570055),(269,9445881521099398504638),(270,900799097895395409),(277,97317852872742),(285,633901471333153050184327233708),(288,30226060400226483006652420),(290,18777495633401980946102784999156989988),(292,1144046262788087982),(293,9076897086833086128283),(294,8275502924779131608366257556463664),(305,103915527094429),(307,1139514621251829917),(311,224851335888900),(315,69825297080351),(322,623995533130310267332200071364),(335,887298196832829572),(336,896305396087570564),(337,950348591616016516),(338,124804368744580),(348,11953868506667541897220),(357,954875284611965060),(358,1026932878649892996),(359,1026937276696404100),(360,1026937276964839556),(379,963883583378350214),(380,1035941177416278150),(395,53881573187643),(398,1837526928123871308),(400,923326993851793540),(402,9003074083391570215053),(403,932334193106534532),(406,986377388634980484),(408,119860593524899),(427,141304223744096),(432,68726725001254),(435,38387453479846891496267846),(436,572019280922140745),(447,8892371093253319286929),(457,53331481591825),(462,53881573171238),(463,6124886547604452458596),(481,1080987069898621072),(482,1071984270166769830),(489,14757823148216879308818),(522,69826371084375),(524,633902378027486230457500319903),(525,572017632124526614),(532,140753394712749),(533,1139531116677685405),(551,1135030266232471708),(553,8191282197671789592710),(602,222108194734179),(616,1062977070777794724),(619,2576128480483359901457799293485060),(621,139100905914530),(627,1076488417469587590),(630,9408924972109419585698),(632,126459139006569),(635,563012082741321781),(662,55531042127949),(667,572025878461669447),(668,572025877991931983),(669,807167736690847856388574085126),(670,633902378211913112409670434975),(680,13429734148748914294828),(681,13429788193594314162220),(682,13429788191944442740780),(686,9445881522748665798861),(692,1080994217999302828),(693,1135039063399170220),(694,633901773675207329297907171490),(703,13503521126143398363182),(705,13503584176538181550126),(715,1080995317645164718),(716,1144046262788145326),(717,1144045712428351662),(724,102266460979345),(757,9224394458436411547802),(772,5838979091),(777,9408947493956987871391),(778,1144052860663316666),(794,1153060608667254972),(796,468430990793293846),(810,1153061708313116862),(811,9298185943824139460677),(814,1148557009039925461),(824,213856219611140),(825,999903581552484499),(826,216055242866692),(827,218254266122244),(828,46732801245204),(829,1751958533056086060),(830,222652312633348),(831,3318039),(832,486445941139349572),(833,4686022496006487916625),(835,1148557009174192318),(836,15089760920264280948740),(838,1148541614803255455),(839,6124886547604116897844),(840,29140078272532),(842,3252501),(846,3252503),(848,139104663568468),(849,3350807),(850,7181320245),(852,3318043),(856,3318049),(859,3252517),(862,3350821),(863,1769972931565568044),(864,1751958535203831884),(865,1783483730447679532),(866,1769972933713313868),(867,1819512527466643500),(868,1842030525603495980),(870,139100904914972),(871,604186074354943536047022768328),(872,3350833),(875,37480611392548597035008028),(877,140750240579633),(878,77380587633871626576560285),(886,3219781),(887,3252549),(888,3318085),(890,9445881505697040752710),(892,3252551),(893,3285319),(895,77380661434341676591579256),(896,1824016129241759820),(897,1783483732595425356),(898,14647120165776485146642),(899,218259904036963),(900,224307217989731),(901,3318097),(904,37480722248671019093557292),(907,3318111),(908,80273342496875),(910,1130537661654278340),(911,1026900988382969956),(912,900800198816596040),(913,954843394345042004),(915,1134987379439861884),(921,1143994578694602878),(922,1080944183911415920),(925,963850593599782998),(926,1035908187637710950),(927,1008886589873487968),(928,80273342496820),(931,657604719426961424),(933,62127306473489),(934,1080973871395962929),(946,14462706763836066160646),(949,486445941139087380),(957,5839167556),(962,87046238103985947683291152),(965,711649014467035166),(973,14462814841979846115358),(978,6778429460),(980,486445941139210293),(981,7382818917),(983,3911178174619298734118),(985,981897982156251301),(987,544992186539212853),(989,103907406004260),(991,46732801245213),(993,8855504633851362640029),(994,77380587588826833874288797),(996,468430992672546863),(997,1139541013221908612),(999,3837377677628765970468),(1001,58281029312565),(1003,6913040437),(1005,468429891147628597),(1013,9335052369690387447838),(1018,125357748330601),(1019,262461424171356899302904479748),(1020,32038748067792590246936582),(1021,119860593524856),(1022,633901773896676373164203933900),(1023,69824827269151),(1024,4026966036),(1025,1035937871297044532),(1026,14647138180724011745284),(1027,80273342496888),(1028,14942340133497879494687),(1029,1080990362929848372),(1036,8854932610720404930640),(1046,348491185552484634634799332257669102141602),(1055,88255422205023813929861124),(1063,270245118056210477),(1076,11732696745459447185438),(1084,37480611392548597236351004),(1086,5192928282312693409317498884710557),(1095,463922444504809545),(1096,69827377741886),(1097,69827377684511),(1098,51682885672982),(1099,68726725189700),(1100,4612194980716322824245),(1101,69825297276990),(1102,463922444504735766),(1103,69827377766431),(1104,131401304367238),(1105,572025879736934462),(1106,1153061708313116883),(1107,8254898198),(1109,4161183766),(1110,47832916992031),(1111,9445881522748330311893),(1112,5839167508),(1113,9408947495607328972962),(1114,8744711522236567945300),(1115,9408947495606255190178),(1116,13489864788),(1117,8053751880),(1118,8053850184),(1119,13489569844),(1120,5637734452),(1121,1148557009576755388),(1122,1580821749363753036),(1123,9408979022453115945148),(1124,132503634845858),(1125,6443139144),(1126,15100182600),(1127,6443155528),(1128,141295700902008),(1129,4685941425714697388085),(1130,76473561187228334476247236),(1131,74357498236005668642955430),(1132,77380661380311127191584943),(1133,9445881522748867313852),(1134,3172975101312455720964),(1135,954868135906754644),(1136,3557064724),(1137,9445872508951536042172),(1138,32039854985043497118449708),(1139,140202632011918),(1140,1080989263015518260),(1141,1148550411634221218),(1142,980486596373007170792585642030),(1143,9445872508949925167261),(1144,633901773896676362166604251298),(1145,77380587593335931865440432),(1146,140202833338510),(1147,572008835561537558),(1148,9371954918370892693659),(1149,8560320698775009566884),(1150,45633759518740),(1151,277332120402588647808677019694),(1152,887266306565939270),(1153,9445881522749001547998),(1154,32039670540121858879045636),(1156,10773389486384832880644),(1157,4026966052),(1158,262473514794756239832910438404),(1159,572010484829143110),(1160,4161183782),(1161,468429890140897318),(1162,508962286787231782),(1163,8523849836),(1164,76473634987712128990462130),(1165,46734747541533),(1166,454917443333685301),(1167,140750240481341),(1168,51682885673030),(1169,9445818464106941382829),(1170,1148555905367113890),(1171,508960090515308561),(1172,55531042127945),(1173,999903583431549085),(1174,1026930671908069428),(1175,68727664648261),(1176,508960089106333704),(1177,495453140528119846),(1178,68726725189652),(1179,8389287996),(1180,68725181546556),(1181,4169419070955336572998),(1182,990895282651799685),(1183,69825297104934),(1184,13221142610),(1185,9445881522749001547966),(1186,572010484829167686),(1187,3557081110),(1188,47833453740054),(1189,8560320698775009263749),(1190,1139543212245614780),(1191,990895282786115731),(1192,7674638263315883761806),(1193,8389099571),(1194,68723503702036),(1195,113260906021007),(1196,2064491),(1197,562996686222671901),(1199,68727664943205),(1200,563017031214342189),(1201,311992929939422362203222278174),(1202,9003056068993060806820),(1204,486445941139071012),(1205,1080989268317249641),(1206,47834460495901),(1207,9445818464106941358256),(1208,572024230469492830),(1209,990895283725639825),(1210,1787976882365546500),(1211,9445881521099733999775),(1212,463926292795432998),(1213,990895283725705373),(1214,38387490413869084560539692),(1215,468430991665971238),(1216,60480119693382),(1217,69827377872990),(1218,563012082606768181),(1219,9076870067985173766183),(1220,9076838540034976899143),(1221,4169432575156343152648),(1222,1026930674324283444),(1223,8523849788),(1225,75564874335441879278280861),(1226,604181237950603167258781696036),(1227,990895284665180317),(1228,126457259958377),(1229,9445872513900143747260),(1230,8855473099851636269140),(1231,8855401035659521876039),(1232,104464276111455),(1233,609139043659283615058012717222),(1234,8781690634858913120422),(1235,9408911461862038323366),(1236,468418346611146769),(1237,131956697145449),(1238,1144046256412147761),(1239,1080950779504418839),(1240,4058752127208035786790),(1241,4685981958109867147281),(1242,9445818464105330507885),(1243,734156016010969188),(1244,4685981960860727042096),(1245,990895283188768901),(1246,311998673333261756619624382494),(1247,77380587570812985120686244),(1248,906210194089666828644727259214),(1249,1080980468465827889),(1250,1080989264558981169),(1252,9076870068535266418886),(1253,9076838540037124833391),(1254,69827377872958),(1255,633902378211998707192077582498),(1256,9445881521099733975103),(1257,309519165997544756919897989124),(1258,131954818097257),(1260,9261364533069014925476),(1261,4464621031974131597329),(1263,55529364168754),(1264,923348436341891212),(1265,1098999269653364805),(1266,563009334029361188),(1267,4169432588350818648072),(1268,32040334510299827558039556),(1269,9445881522749001416894),(1271,954849990944653375),(1272,454892702778163205),(1273,69825498669118),(1274,15053052129185513554001),(1275,55531176370249),(1276,53332421115935),(1277,62129588469808),(1278,30225949719762040749342724),(1279,102266460635152),(1280,6912622614),(1281,59929088598036),(1283,15301746793),(1284,69825498669088),(1285,9408979020803177169055),(1286,9408979020803647135934),(1287,5192923331761572848961158693486764),(1288,9408843898520101027960),(1289,5570543638),(1290,999903581552386183),(1291,572018182081609791),(1292,140204712845471),(1293,25994192743176142491533316),(1294,57181517660230),(1295,6913040454),(1296,69826371133471),(1297,77380587633871627382005948),(1298,1153060606586691772),(1299,1004420928095117432),(1300,5838880775),(1301,1144034165945630846),(1302,1148557009710989502),(1303,1153061704957296799),(1304,792728652710289550),(1305,62128917159968),(1306,62129588469840),(1307,4685981960860727042128),(1310,1301610118412492844),(1311,2150158270771006095723829834121244),(1312,38085074311364760144543774),(1313,140750106263615),(1314,125357748953229),(1315,1024107),(1316,8389099579),(1317,8389091357),(1319,69827176046639),(1320,1148557009576886460),(1321,37480832969667857997201452),(1322,77380624248099210146070558),(1323,1148550408748531871),(1324,33853833920188962826453008),(1325,486445941138825221),(1326,941309501624598536),(1327,25390246441303524251942918),(1328,9408979023553701462238),(1329,58830852235300),(1331,27491079413798),(1333,8389009453),(1334,563007134804648013),(1335,468430992672219143),(1337,9408974517205159870566),(1338,486445941273698340),(1339,3837386691975651647561),(1340,3837377684772437008389),(1341,9298163434072474353694),(1344,77380661380308928101482672),(1345,486445941273698372),(1346,8523702366),(1347,141295700902000),(1348,9445881516150925017278),(1349,9076870067985376272585),(1350,9408924972110828986569),(1351,572024229194244175),(1352,572024229395554336),(1353,3837359659931050491912),(1354,108312969494662),(1355,57177154953221),(1356,1026940575633997924),(1357,105011884277854),(1358,468429892288651341),(1359,572024229395554366),(1360,1144011620587798544),(1361,58830852235332),(1362,69826370846779),(1363,77380661434358721370620077),(1364,68725181653069),(1365,57177826041861),(1366,277331515939669833294834925612),(1367,277331515939669833294834925629),(1368,15053047628335000698926),(1369,1472735358306861132),(1371,8389353532),(1372,77078097884011393944461478),(1373,981902380337037398),(1374,9408924972110560551113),(1375,9408947493957323702462),(1376,6107603012),(1377,1139532215585316984),(1379,1153061708313116831),(1380,3837377671030823256069),(1381,468430992873914421),(1382,14905473675745324285998),(1383,1153054008510218385),(1384,6913040463),(1385,77380661380308376600780976),(1386,995412079304810661),(1387,936862533759131793),(1389,1085487370991116408),(1390,4094124070),(1391,468430989384081446),(1392,5192928282312693409309253218615455),(1393,14942434715138039472204),(1394,14610393321811267543116),(1395,8228216247351033626654),(1396,8228216240753963761694),(1397,7423673909982550660257605573017646),(1398,4612194982366664065072),(1400,891803996355960967),(1401,14462706768234515324934),(1402,1108007568553951303),(1403,4612194982366664106052),(1404,1080983771162443888),(1405,8389492827),(1406,986391683158745228),(1407,42041825443638678169279933591151755396),(1408,9076843046387410583686),(1409,633902378359595187678180262094),(1410,990904630581108881),(1411,7674638264415529607308),(1412,1144046262788169902),(1413,490950090522533970),(1414,4612154448320548937801),(1415,1067478469435760772),(1416,277331515718200808123054522372),(1417,2271899776763833106577235863183421),(1418,68726255427661),(1419,56628204453895),(1420,436893149621911583),(1421,77078097884011393944461510),(1422,5172623582532897679568863211520038),(1423,62128917299273),(1424,9445872513900143747292),(1426,3837377677628094857224),(1427,1044961020786016365),(1428,77380144830940816776732848),(1429,1148557009711120574),(1430,508960090515644448),(1431,4169450606599229276177),(1432,14966071376),(1433,572019281996005438),(1434,51682885672991),(1435,4058752127208774099017),(1436,21103786607842453527173196705943765036),(1437,69825297104955),(1438,53332153073695),(1439,3837386689776091471910),(1440,9003074085041173471396),(1441,9445818464107209556049),(1442,140204712829085),(1443,1076457625304793192),(1444,572019281391935567),(1445,55531042054164),(1446,52232909922324),(1447,4058752127208975425609),(1448,9445881516150320775343),(1449,1153061707238989983),(1450,67076786634805),(1451,74357719601440902302261449),(1452,9408884439714182586569),(1453,999912929481842847),(1454,9445881521099398504670),(1455,7181320242),(1456,9445881514501254799550),(1457,1153060608667254941),(1458,9445872513900345000093),(1459,9445881514501254660255),(1460,9445881516149314142367),(1461,9335178530960543547549),(1462,9445872513900345131181),(1464,12818202646),(1465,76473561187228334476247204),(1466,468418346611163153),(1467,68723033743380),(1469,9445872508401713160349),(1470,1153061706366836926),(1471,8781695141207319584934),(1472,936861434247356561),(1473,1085480221950582929),(1474,77380661380308926490812592),(1475,2597141),(1476,633902378027517763353822347440),(1477,1148557009375502556),(1478,4685981958661636603942),(1480,51682885287958),(1481,981901280825409620),(1483,9408911461862038323398),(1484,9408924972660920205478),(1485,38387305887874955239481388),(1486,13221855397),(1487,1139543212715376797),(1488,1842018980395655174),(1489,67103426629303007033049230),(1490,1080990362527146057),(1491,51682885484566),(1493,69827377405981),(1494,15053115188926749458508),(1495,436900845800644625),(1496,1153060608667312285),(1497,8265145769249180598430),(1498,15053110685878018891834),(1499,68723033915437),(1500,131957436235919),(1501,47834259144711),(1503,508963937866719277),(1504,1148557009039884445),(1506,3837377684775725768740),(1507,463918595878494230),(1508,4169432590550513066057),(1509,1148539965468762310),(1510,2150150837085292685595450418700306),(1511,3006791),(1512,9408924972111030313161),(1513,8560329705974398500998),(1514,247613700556351207093460582404),(1515,5838782483),(1516,4021858626415561875526),(1517,77380587611351429080907933),(1518,1153061705090981983),(1519,1130538761300140230),(1520,77078097870495646521802942),(1521,563017029335531597),(1522,572025879535558743),(1524,1918587496001439842308),(1526,9003042553245503996105),(1527,1031445275242807497),(1529,53331213156369),(1530,1144031963700273247),(1531,77078245480481981489201327),(1532,8523538463),(1533,711654512695975969),(1534,1080973868241920017),(1535,999908531435200647),(1537,1148541614467727558),(1538,9445818456959444689053),(1539,508963937866604583),(1540,549493036447842323),(1541,563016481458921525),(1542,2515298598550983041090666382344268),(1544,314468810017979606455237853228),(1545,4464566973385440542788),(1546,14295171158),(1547,1026938368556441637),(1548,262470492295739762521602695174),(1549,2656412220204165152772),(1550,4169459613798484222000),(1551,1008926177124515936),(1552,32039854985043494433767428),(1553,495453140527923222),(1554,69825901010991),(1555,5192923329947888899567644306800796),(1556,55528894382100),(1557,77380661434355422500454590),(1558,130306893258909),(1559,4686022496006420889679),(1560,572004986935435337),(1562,1918587497101152796676),(1563,14610298741271156154444),(1564,4169450606598088417288),(1565,562996686692458525),(1566,2150158272886700121074966288449540),(1567,1022421581635739802),(1568,74357719596934552016502918),(1569,2535581007852476998544657566089262),(1570,56630687711263),(1571,9076870067985174806567),(1572,382843355815911461),(1573,9003074085041039229100),(1576,36573806527537511708213286),(1577,69825297096763),(1578,262474119257666047147497807878),(1579,9076838537839242788999),(1580,122106119944511073196294188),(1581,4686035998007800537161),(1582,6912720949),(1583,6409548475318066502760617858007063),(1584,53331682893841),(1585,3837386685927331012676),(1586,57181517250568),(1587,9445881521099197178046),(1588,468429893160902701),(1589,30830486416546749686530052),(1590,20771439051508284711458845205685714988),(1591,8523595835),(1592,314468808652767401170239012868),(1593,123159665344585),(1594,179771359150084),(1595,14647264289761727758386),(1596,3837386693624247951413),(1597,468430992404308041),(1598,1148550411634647238),(1599,32040297805993104481304652),(1600,1652879341253935148),(1601,2292187139941694766760776815820844),(1602,69827377856572),(1603,69825498636368),(1604,572019281593294921),(1605,279807396018245097444260397102),(1606,68723436593188),(1607,572024229798355023),(1609,1643872141999194156),(1610,544992186539368455),(1612,32038674249289998169948164),(1613,262473515126851682402793234503),(1615,56631157776406),(1616,68726724976693),(1617,119688342123810798424244268),(1618,572025879736934494),(1619,508967238012370989),(1620,1783487581959700529),(1621,68727664943181),(1623,563017029469773901),(1624,139104060448925),(1627,68724644683836),(1630,1144053406257627164),(1631,76473007717346079250292900),(1634,5704687621)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x57c1ce886918a1 0xf240d984b30f56 0x11ac38141b388aa 0xad437081b308e2) (w 0x11ac36f81b283a3 0x59c0e981910d7e 0x85c11a814506ba 0x5740c98c9507f6)) (q (w 0x1be433b80c91776 0xadc095800703a2 0xf2449483e1056a 0x2402e808b0002) (w 0x51413d8c108257 0x5740c98217046a 0x1c0c33b80c91776 0x1c095846908de))) (q (q (w 0x24a41f082b7056a 0x402e80090792 0x7439340018116 0x7400c873c800f) (w 0x1fa400040098026 0x8445dd400180ba 0xd741ac830480bb 0x4ae30081128117)) (q (w 0x1ae00e801900d5 0xc2a0b3c55b099d 0xa3c5a841918072 0x74614781a88367) (w 0x95603c8ba30241 0x88215ac05f0069 0x1b2438442b78b92 0x4c00c80068657)))) (q (q (q (w 0xcbe15b861e800f 0x4821b2c2dd07f5 0x17d414686551772 0x2fda20bc53d0352) (w 0x105a147c5f5051e 0x3241b2441796a6 0x11ae2a084ca86cb 0x3fc03080db0351)) (q (w 0x264a238c2670206 0xde424d44798bb6 0x16fa25dc9eb1286 0x6400f44bf8b1a) (w 0x3f22c0c013003a 0x17fc20e462181b2 0x19be2f788c68c7b 0x24234bc5750b4d))) (q (q (w 0x15d42d5469980e2 0x99c4cb81a88d6b 0x1b2e1588c3c8d73 0x1882373c5790c89) (w 0xea425746218036 0x15e42d346e98cce 0x1c3e0d7884e8e1b 0x13aa389c8c90539)) (q (w 0x6f408942498492 0x12c4277471583be 0x1d6621887fa8e37 0x213e1d583b50ff5) (w 0x217606384611129 0x1ba2434c4870ff5 0x163c2df4875890e 0x22a624787fa9103))))) (q (q (q (q (w 0x11ce06384731129 0x2c82463c3370609 0x7a40d446678cce 0x25762b281a8920f) (w 0x13824b3ca4f0e19 0x310a2bac57502ca 0x10fc00e49918a8e 0x76c32249c78862)) (q (w 0x277606e87fa93af 0x14f24f6c0650069 0x10fc3ac4a0595c2 0x156415f84d08eb3) (w 0x22a624b88a89473 0x1aa51dc41f0899 0xf12526c42f087a 0xa9c59343c58ade))) (q (q (w 0x4845dc865894cb 0x29c60ab823294d3 0x8cc53ec1d71481 0x2ad6649855094ff) (w 0x24aa562c45f111d 0x14ec2504ad9851a 0x2b861d785c28a77 0x25a1e2c2d30789)) (q (w 0x117c4294aef80e6 0x2c8e30b88d10cd6 0x1fea4eec9dd0239 0xc125b7c42f087a) (w 0xb941fd4b798702 0x2e3e17b84f285cb 0x158c15f81bb0c5d 0x1b4c13041bb8bde)))) (q (q (q (w 0x2e560da86d684c3 0x134a5d1c0b50f05 0x51c6384ba98282 0xb9606482e49777) (w 0xf92469c8d307ed 0x14fc3d44bbd855e 0x2f9e17684ee9787 0x2fae27482d307f5)) (q (w 0x9d45dd8c5f0441 0x26a25f8c21118ba 0x5242634bf7872e 0x4b2607c4b31803) (w 0x30f63298c338016 0x22ca621c26d1185 0x164c32845b18b62 0x1ddc3b384db025a))) (q (q (w 0x3136305826b04da 0x27aa627c0571261 0x3146305865106f2 0x8243078a0f0ad9) (w 0x283e14e85a9040a 0x4ba62fc5a90539 0x1a443fc4c718d92 0xb4616883108ff3)) (q (w 0x6da648c55f0259 0x7040aa4c938abe 0x327622f8894992f 0x32b60988c9111b5) (w 0x2b6c46485870b81 0x1f44306860f0ff6 0x13a406d85ea9967 0xa7417685871192)))))) (q (q (q (q (q (w 0x157c21b81b70ff6 0x1e7c65986310c66 0x32b44458c9d018e 0x246c3bf826d0266) (w 0x43f787d10792 0x17ae000881d117a 0xfb41ee849d0821 0x1ba265cc2fb196b)) (q (w 0x20b430687fb06e6 0x32e442984410c66 0x2d43bf826d0266 0x1f441e485eb177a) (w 0x222a2f5c0010fde 0x2fac2c286e9993a 0x161c2dc482d8792 0x10dc31587fb15b6))) (q (q (w 0xa744c988c895b7 0x2e7c2af81b717d7 0x20b4063879f15b6 0x246c3bf826d0266) (w 0x17543f787d10792 0x214a416c5db0bae 0x32c2416c82d081e 0x1dfc65a88531786)) (q (w 0x20745de82af016a 0x1fbc1e485eb105a 0x22b43cf45eb8002 0xa7413881b715b7) (w 0x1f4465885b50abe 0xa2c56d45b584da 0x32d44294adb84e2 0x2ef405a877f0b6a)))) (q (q (q (w 0xf242f58523103a 0xb422dac0010fde 0x13a4580836f001e 0x10dc22487fb05da) (w 0x2ec429f84c685a3 0xf743e282d10962 0x43f781490972 0x27dc40e42d184da)) (q (w 0xf2448d877f05a2 0x1dfa168c0010fde 0x22522f5c0b516f6 0x16444818b0188aa) (w 0x31ac4904b7b9116 0x2dc4f8492188be 0x21b464e8b7a973f 0x1dfc21b84490ff6))) (q (q (w 0x2dee00083c91236 0x2484445828b18a1 0x31c06480c10f3e 0x2e7c3fd835516f6) (w 0x246c3bf84370892 0x41e487ef0422 0x246c3bf826d0f8a 0x43f784b90792)) (q (w 0x17ac1124b7b85f6 0xb442958b7b10a6 0x12e4108886d0b6a 0xb4600087ef0292) (w 0x225406480c11241 0x2e7c3fd83550b6b 0x246c3bf84370892 0x16d22f5c3c90422))))) (q (q (q (q (w 0x84411285b5816e 0x1dc0d449218292 0x19c190812116f7 0x3743fd849900d2) (w 0x3fc08180db01b2 0x248424cc3550fa2 0x11cc3cf83ed0bd6 0xf24429891b0efe)) (q (w 0xa6459189f70002 0x19ac468865f052a 0x43f7861705a2 0x2e746598b6c85a3) (w 0x155c26684cf057e 0x248629084b70bde 0x1fec1aa85b507c5 0x117c1e484370892))) (q (q (w 0x2f9a4fbc0010efe 0x6a43fd829d03c6 0x1594306860f036e 0x27dc0dd86350c66) (w 0x1fbc3e8877f04da 0x1e7c29084b70bde 0xb44430881d08e6 0xf2448d800110da)) (q (w 0x1fea0ddc0010fde 0x236c461834d083e 0x1a1c628859309b6 0x1f44005812d13d6) (w 0x4cc36741e38bde 0x12dc2f785570a3e 0x2e7e64488828d9f 0x22c405a877f0d9e)))) (q (q (q (w 0x78c44581bb05f6 0x21843f7886d07ba 0x16d20ddc00105a2 0x1e7c24e83ed0932) (w 0x27dc1f180010efe 0x23442398b230792 0x25b464480010c2e 0xa5414c88830933)) (q (w 0x6ec33488d10cbe 0x6ee00087ef0c2e 0x2e74165826b1449 0x147c26684cf0066) (w 0xce25b85ef0aae 0xa740f284870241 0x183c0db81a90ff6 0x18cc2b185650c1a))) (q (q (w 0x1f4413684411962 0x1dfa0f2c66b0bde 0x11cc3cf81e512da 0x222c0f2c7ef10c2) (w 0x6ec429866b03c6 0x443682d110c2 0xb4622f85ea8377 0x1dfc13686331972)) (q (w 0x17742e983c91236 0x21b40dd85f51116 0x1b722f5c0010fde 0x2ef405a877f04da) (w 0xf242f58853117a 0x1fbc0dd85dd0ba6 0x25b44fb45eb8002 0x266c31988831912))))))) (q (q (q (q (q (q (w 0x174c4b6877f04da 0x6ec2fa888b0bba 0x17ac43087ef10da 0x79442946cf8002) (w 0x17d444585eb0d9e 0x796000886d0376 0x214a2f5c0c907f1 0xa5414c88830932)) (q (w 0x222c0f286690cd6 0x21b43f781bb0bea 0x17d40f141bb8002 0x9b4168863283c7) (w 0x246c3bf81331966 0x20741e4892110c2 0x174c41641e590da 0x79640e886d03ca))) (q (q (w 0xf8405b82410b69 0x3041e485eb07c6 0x220c287845f193a 0x6ec27a81e50483) (w 0x13343e584d283cb 0x7943348240852b 0x17bc14a41e58376 0xa56239879e8483)) (q (w 0x16ea0f2c1e51179 0x23ac2c281311922 0xa6450388828533 0x794468888b03c6) (w 0x1f440dd84f50c2e 0xcc44141e390da 0xbec28a851b10c2 0x146c44141e587ba)))) (q (q (q (w 0x78c0f2866905a3 0x78e3f7886d0376 0x1bf20f2c56f0b75 0xf8c239c53b1742) (w 0x243c44a80410792 0x16d61e4849988be 0x1b3e289840f1091 0xafc3d983a50b85)) (q (w 0x133c266860d1192 0x155c4cd818f0dbb 0x13d436785ef096e 0x1b3c20787b88d9f) (w 0xce01987f48d9f 0x78c01985b50d9d 0x23ca367c3dd0376 0x144c26d87750b12))) (q (q (w 0x246c13684f50ece 0x78c1e486cf052e 0x17bc5b946cf8376 0x4e409f85130f7a) (w 0x103c42847b389ea 0x27542da85190f97 0x16d60dd81e30d9e 0x1b72367c5190ef9)) (q (w 0x17bc4cd818f0bca 0x246c3bb46dd8aae 0x146443586dd04da 0x20543e084f509e2) (w 0x78c0dd83c90b6a 0xa6428988648b6b 0x13d401987b30dba 0x20b628c88868067))))) (q (q (q (q (w 0x902479c519136d 0x6400e8013053e 0x30cc4f58c51083e 0x230c46d834d11e6) (w 0x17bc25b882d0bea 0x13d401989ab0972 0x16ec2ab88648067 0xa6426d85890a26)) (q (w 0x99427a87b31192 0x1a1e2c986868533 0x12e44798c3309b6 0xcc14c89ab105a) (w 0x27ac20f84ba8067 0x17bc2fa8c331186 0xce1ee80328533 0x99426d88c911b1))) (q (q (w 0x146443585571336 0x182c3e084f509e2 0x6ec2da803310e2 0x144c3f2403383c6) (w 0x16d436e87dc8b6b 0x78c0dd84f50f66 0x14643f648d98066 0x78c0dd88d91243)) (q (w 0x16242dd48d98066 0x248426d85571192 0x236413287a70b6a 0xcc0f181bb09ea) (w 0x6ec28e80330fce 0x1264428403383c6 0x20b433585190792 0x19a449086690cbe)))) (q (q (q (w 0x236628c886a8933 0xcc0f184990375 0xce0dd81e30a3a 0x6ee43087d70fdd) (w 0x78e40e87d10dba 0x20740f185250375 0x19c43698bf08377 0x3041f180b5016e)) (q (w 0x22f422f81e387f2 0x1fbc17288770c2e 0x7d448942e58792 0x1fbc62e8271053a) (w 0x22a420b449982be 0x118445e46d38fa2 0x1e7a45ec0c707f2 0x236c2b188bd0da6))) (q (q (w 0x126443085ef0016 0x6ec1e482e51116 0x220c36e88608377 0x13d43e8850309fa) (w 0x6ee40e80330376 0xf243f785eb03c5 0x220c281861710ee 0x6ec33488d11646)) (q (w 0x20ddc0330c2e 0xcc0dd81e38a0e 0xb9605a88008377 0x9b43bf86d3849e) (w 0x78c0dd88bd8fde 0xf2446941bb8066 0x21824fbc50905b6 0x287e305899b143e)))))) (q (q (q (q (q (w 0x230c20b834d1151 0x21842f7800b11b6 0x31c3cf8a1f0932 0x1f4416d83c907f6) (w 0xcc4fb888b0a12 0x126645e87ef0376 0x19ac4688ac510a5 0xcc30b83c90932)) (q (w 0x141400044998376 0xce01981bb0932 0x136c135812d0d0d 0x12662f788608377) (w 0x1f32343c5250db9 0x1c4a36ec5190f66 0x6439047b3836e 0x136a45ec01d0026))) (q (q (w 0x23224fbc5bb0b12 0x10dc3194a1f831e 0x16142c38a2a958b 0x2dce2af81a89647) (w 0x1fea5cec5231039 0x3fc08180dd00d2 0x2d5e2c38b5680d3 0xf1253ac4fd14e9)) (q (w 0xa340e843c582ae 0xa3628f8b4083a3 0x129a2cbc5971285 0x183c4ae4bc38712) (w 0x158c224862e92bb 0x123c24b88bc97cf 0x18bc2f28c4a97e3 0x32465dd822098d7)))) (q (q (q (w 0x99c319895d0c69 0x165e628859684cf 0x320a4aec04f1261 0x72c0804c838ae6) (w 0x327602781848203 0x1ec03b81f3171d 0x7ce2458bca80ef 0x28e2545c5f91515)) (q (w 0x13f45654a398a4a 0x2e3e2868bc89597 0x2d5a4bbc66512ed 0x17bc5f34b578a46) (w 0x26e627f89b89793 0x31e25e5c50718c9 0x185c0794be78a2a 0x29610c80a481e7))) (q (q (w 0x99a626c65f1899 0x5412a42678bde 0x9562978990802b 0x320a4c8c52f1915) (w 0x7ac03b4c658a62 0x5960b28ade80ef 0x303a0f5c28b10f9 0x298c122487d89fa)) (q (w 0x2b7e4828bd4848b 0x29227dc4fb169d 0x96c61d40a587a2 0x2f562998c9a969f) (w 0x7aa00ac3290029 0x27ec12641eb8cc6 0xe3402a8c20849b 0x18d43078b7293f7))))) (q (q (q (q (w 0x9c462e4b738c66 0x21a623f8868981f 0x169a46ac52511a9 0x2f3c2bf4c3b837a) (w 0xc144fd8308979f 0x288c46d49fb8a36 0x1d9635f87649447 0x1e7a63cc0dd0239)) (q (w 0xe543be4c838ffe 0x326e0f480d49917 0x1f72659c6cb13f5 0x12ba65ac76d016a) (w 0x141c4254cb990d2 0x330628c88509977 0x1922661c50710e1 0x117c487893f078a))) (q (q (w 0x331e20789d4921f 0x12dc14681c11895 0x1ef427c87c09993 0x1f642c289a69997) (w 0x1ef24d3c13b027e 0x1f9a666c7cd0a16 0x2052667c7ed09fe 0x2392668c81b09fe)) (q (w 0x11843f54cd3882a 0x2d8a3f5c45508be 0x6ec4614b63888e 0x23ec4dd824099ab) (w 0x12dc22385210582 0xa74102856c8483 0x1d9c22387228adb 0x26ee00d8011002e)))) (q (q (q (w 0x128429d83cf13e9 0x1dae289876a8a77 0x2e4a66bc0730241 0x23ea66cc42f087a) (w 0x25a66dc4b70a42 0x3376039812106da 0x17c42b182c509a9 0x10cc22187fa99bf)) (q (w 0x2c241b584f299c3 0x10cc22185809613 0x10e4220876e8b03 0xf3c301841c99c7) (w 0x95c3634ce588d2 0x84c1114ce784a2 0xf161e2841a99d3 0x17d466a8c5119c1))) (q (q (w 0x117c44d890e99d7 0x8cc02183fc921f 0x145c2d24ced8192 0x33c61c685aa99df) (w 0xcc400c801d053d 0x12679c2c9058a 0x22b2002c2110286 0x110c0354cf584e2)) (q (w 0xf3c1fc4cf78866 0x2ea67dc46919f3 0x328a67ec6710d26 0xe342d685ab0a96) (w 0x8822a5c7031952 0x56a651ccfd0052 0x3b44ef415b87a2 0x34060ac891099ff)))))))) (q (q (q (q (q (q (q (w 0x33fc2524d0384f6 0x19f2682c21108be 0x20142a54d078156 0x2e6a402c3f9079e) (w 0x33c6234864119e2 0x56c09781d70d91 0xf440608bd70c12 0x6d410887a51776)) (q (w 0x84451488e11002 0xfc433e806c825f 0x314c118860902ba 0x4bc13a8add154a) (w 0x84447087a5028e 0x19dc672854a9a13 0x94405880ab01d6 0x1ec4d0815a81d7))) (q (q (w 0x307c67e81b70d72 0x374010806700ca 0x40c4a780ff0e7e 0x93c68480eb0ee6) (w 0x1e4c3dc884d0066 0x28a41b485170ffe 0xfc403640678422 0x181455282310c8e)) (q (w 0x28a45dd867d04ea 0x5bc678407b8422 0x1ec5eb860902b6 0x200411080290286) (w 0x213403386b993be 0x19e1b485170422 0x342e4268d091001 0x8444268a2901d5)))) (q (q (q (w 0x8844ef807a9a1b 0x342c05880ab1a1a 0x213403384470ee6 0x232c1b485170422) (w 0x190461d40678066 0x3ac1304c3b99e2 0x6bc33d8a29025e 0x145c1b488051876)) (q (w 0x8c413a827b109a 0x19c42842618422 0x9840608cfc80cf 0x1d4a130c0330c2e) (w 0x262c0ab82d315e2 0xac0118a970612 0x213468480eb04c2 0x145c3ff8793006e))) (q (q (w 0x145c1b486b906d2 0x19c4658211109a 0x1f8c429885710a2 0x277a033c0330816) (w 0x1f6a075c14912d2 0x2ac2130c5f113c6 0x157c3d946b98d92 0x1ece31986350c1e)) (q (w 0x201605580b10cf9 0x1dcc1288ce7025e 0x17c412787b3088e 0x1ffc3c987b9109a) (w 0x25a668182111452 0x50442485570519 0x19a44b4822113be 0x102c42b85f10422))))) (q (q (q (q (w 0x102c3f1406780ce 0x2e4a033c06712d3 0x341c6734ab181ba 0x1f1429f876f14b6) (w 0x209c127882b0c6a 0x20164028ce695e3 0x6dc5c9848716b5 0x30b42b1826701ba)) (q (w 0x1dbc31a8af101fe 0x340c514880519c6 0x1ffc3c78cc71a12 0x1ec4415824f0422) (w 0xcc417866b0fbe 0x56c13a8c7095e3 0x1ec1e880c10c12 0x277c11080290286))) (q (q (w 0x2bc41088d031002 0x1f7c412882b105e 0x2ac407f4af18066 0x338c3b788750266) (w 0x21d6127882b100a 0x209c558c5ef0519 0x1e945adc141116a 0x30ee2ce861711c2)) (q (w 0x21d44ef8b5b0441 0x1ffc514878f1876 0x2bc42ce82111a06 0x20c441a88250c2e) (w 0x21d601980670fbe 0x27c2578c21113bd 0x2b6c6284b5b8162 0x1f442fa81bb0dfe)))) (q (q (q (w 0x89c10a8a5e95b7 0x31c64d78c9e9877 0x158c4574cc788c2 0x338e24b88a919c2) (w 0x2cfe4c08bdd167d 0x32b25eec2571481 0xdb42df4cad8376 0x327e0638c9e99e3)) (q (w 0x341e3e0878708c2 0x230c4cd84331531 0x342e2ae860b0be2 0x10cc3168b890935) (w 0xdcc17b4b898caa 0x4fc4d384f30a46 0x32b41b9c0170276 0x17d42c2860b16ba))) (q (q (w 0x320c4454d0d8c76 0x343e28f8cc89907 0xe5c2514d118aae 0x34564ef88609a27) (w 0x17c412782111a22 0x17c422387b29a2f 0xdac00a8c409a33 0x16fc2ee85e506da)) (q (w 0x6dc143855f0c62 0x2192620c587053a 0xfd414e8135143e 0x57c62e823304e2) (w 0x4d63ec88710422 0x33ae3e885f119d5 0x1e5a68dc1230945 0x33f23dbc7950f6e)))))) (q (q (q (q (q (w 0x2004676815b1a36 0x2c3c01087b70422 0x17041c083eb054e 0x178422a8b8b0a4e) (w 0x28432a8b891856 0x136c09688c90b1a 0xfb4127826b04ca 0x17c4206849d0066)) (q (w 0x157c096829c8f6f 0xe5c40a4b0f94a2 0xe5c3c647578eae 0x128c3ab8c9f0e8a) (w 0x16bc5fd865508aa 0x157c0968b0f041a 0x2d142f887b714a2 0x331c43545af881a))) (q (q (w 0x341c2d747578f3a 0x33d425d45af8eae 0x1f343ce8cd50866 0xfb42d785f51a1a) (w 0x2225dc49d0be2 0x11542478bf118f6 0xa2c5b484db0366 0x52453a80088b5f)) (q (w 0x294468584330a7e 0x17c44cc85af1186 0x16be1458b690aba 0x93c1304757881a) (w 0xf5c5c588c30f7a 0x1d5c36e83310866 0xa2c5b4855d0be2 0x267c0af8b3e8eaf)))) (q (q (q (w 0x21ac20685071036 0x1ede14583ed0eae 0x1ea24cfc0c707f9 0x142463d4b0f93c6) (w 0xf1c2e58994967f 0x46447c8120932b 0x61a47cc07119ba 0x1e22663c1490a2a)) (q (w 0x327c3c44d0788c2 0x17c41f68d0d0fce 0x123c0d94d079a0e 0x9943d3806b0352) (w 0x342e1458b6904d6 0x342c461843300d5 0xa2c2f8855d16d2 0x4b40504d0b8fda))) (q (q (w 0xf5c2f640a184d6 0x346e09e813f0662 0x2d9268ec39b0ea9 0x13ba5b2c5f1088e) (w 0x2da45c44a7194e2 0xa4414b8c1f0b16 0x2e2c528865d0866 0x19762ab85f10aba)) (q (w 0xfb432e840b10ad 0x238451488048cbb 0x242c5c4c2111a06 0x2d0c1824d1f909a) (w 0x135460f82a70b1e 0xb6c485814119be 0x179430685251022 0x1f8c2ab8b2118d6))))) (q (q (q (q (w 0x136c14b826b049e 0x344465d884b0f72 0xb6c5ba4b438be2 0xe941d688110ea6) (w 0x307c2c785bf0702 0x32ec5a184330886 0x344414b84db1096 0x163e3dc85570be2)) (q (w 0xa3414e8c0f1095 0x163c50f8d1f0282 0x2d8c3b987b90be2 0x163e3f188530aae) (w 0x22021bcc3790b7d 0x220613284db1192 0x25e25a1c47d16b9 0xacc2644cbb82be))) (q (q (w 0x2dca66fc5150296 0xa2c5b44b7389b6 0x10cc2218c1e96d3 0x34861448b609a3f) (w 0x2f5c2b989e313f5 0x8440af8a291302 0x3354425884d05b6 0xcc46585f10f72)) (q (w 0x158c60f83d70826 0x215c68f87e3115e 0x348e24b841693c7 0x84411980c70f26) (w 0x212c3f1815f0f72 0x33044f18c510bea 0x2c3dc8c3310a2 0x3ac42f49e390ae)))) (q (q (q (w 0x34862ca8d209a4b 0xfaa5d2cba519a1 0xcc415145e18bc2 0x349e456878e99a3) (w 0xb6c28e897f11a5 0x57c3d748d382be 0x25fe13a86c68f5f 0x1f042d7c5af0975)) (q (w 0x17c4686859d1096 0x29dc4764d2987da 0x13ec4bc888f03b6 0x84c0158a5f0cee) (w 0x277c11385cf013e 0xce429f8a51049e 0x52464a8acb098e 0x12ce31d80330966))) (q (q (w 0x12cc42487bd0b5d 0x34344cc859d1a52 0x341a2d7c3ed0be2 0x16bc3f188ed9a16) (w 0x298c3d745af8b3a 0x1e0a27cc4f90292 0xfe44028995088e 0x2fe445680c704f2)) (q (w 0x296a3d7ca630be2 0x1d8c67e8b630a7e 0x277c3d787a31a0a 0x33b428981490f4a) (w 0xcc1f68bf502b6 0xe0c18e47af8422 0x39c67284a10716 0x884014826f094a))))))) (q (q (q (q (q (q (w 0x844676815b1002 0x26561368d1892f3 0x19dc252838b186d 0x2ac05880ed0952) (w 0x93c4108d190f06 0x33f443c8aaa94bf 0x314c53bc15b10f3 0x28a422f8d031712)) (q (w 0x1f6452f4acb8422 0x277c5148a631596 0x1ebc28981490f4a 0x1ebe10880330c2e) (w 0x13e43d788751095 0x95c5e644f98b5e 0x1dd44bc8b8918a6 0x340c0ad8795132a))) (q (q (w 0x1ef442d821117f2 0x2124409886508be 0x25a27cc5af09f2 0xe043a487af80e2) (w 0x1d224bcc4a71a26 0xa1c4bc812711f2 0x17c41f68b73040e 0x1e9c4ca876908be)) (q (w 0x1d241068aee92f3 0x12840358381072e 0x117c4bc84330886 0x16bc3f98bf90f12) (w 0x1f8c27c87dd09f2 0xe2c25444f989f2 0x12ee3ab84ba8b5f 0x13e23abc59d11d9)))) (q (q (q (w 0x31c47b44f9881a 0x12cc42548ed84fa 0x5bc09b48f78fc6 0x2f3c174413794ea) (w 0x220416d8b7892f3 0xa9c1608cf31042 0x34441f588711986 0x238c3ec85e70c1a)) (q (w 0x155c2f88b8b1642 0x182c5ae84ba94bf 0x4d25c5c4550b3a 0x220450f85c30a3e) (w 0x155c5c587d91456 0x4d652f84430866 0x4d43f98d0b0f11 0x129425484610702))) (q (q (w 0x167425d41358b3a 0x155c2f888db1a22 0xa7460788708977 0x16fc4408b231717) (w 0x49c3b08aa1075a 0x12ec3ec87831456 0x10cc22385570b3a 0x4d609a8a5f0886)) (q (w 0x4d609a87570fe5 0x28a40ad82751921 0x93c54284bb8422 0x2c842fd864711c6) (w 0x2de23abc13508be 0xa9c2df87dd1006 0x31ac1f588c90a4a 0x17c41358d110f4e))))) (q (q (q (q (w 0x183c2f388e30aae 0x190c2b787571642 0x4d422f8b210bf6 0x28a459d8bba8eaf) (w 0x8440ad84bb0442 0x297e12784bb950a 0x49c3a34aa188be 0x6c00880170ece)) (q (w 0x15bc2df820d143e 0x2a844cd85fb0c86 0x2cee223845f0aae 0x22063d3888100d5) (w 0x15bc2df87a7143d 0x22044cd85fb0c86 0x2cec22184330aae 0x1d5c25284a10702))) (q (q (w 0x312a3abc13508be 0x2c8447185e504d6 0xe0459d48818aae 0x2cee22f84a50942) (w 0x2de62ab8cc90fcd 0x266445e85870b75 0x2cec5bc8687143e 0x1b7444084330886)) (q (w 0x1d5c27a85070a3a 0x13e42ab85f1026a 0x13e42c7865c826b 0x17845954135826a) (w 0x271227cc5f1025a 0x2ee40f385a70126 0x13e426d8cd50ade 0x349407587bd10ca)))) (q (q (q (w 0x14fc4d5824f0be2 0x15a41a483510686 0x32ec46040938392 0x1e9c66a87e70066) (w 0x24c3f287f30be2 0x1e242d48b068127 0x1da409381230e92 0x1e9c136826509b6)) (q (w 0x23b458387888693 0x99426d87490b52 0x2a843f687a7124e 0x7242b483510686) (w 0xd2227cc09308be 0xd4404984f91542 0x24e0e485690686 0x72643282610fe5))) (q (q (w 0x13ac274816b05ed 0x202c26d840d0a56 0x190c2b78a5f0f4e 0x179c2fd81c908be) (w 0x22bc31785dd0bca 0x93c2f883ed0126 0x2b5a049c1351356 0x14ac274416b8b52)) (q (w 0x1d404b836b074e 0x5ac3a442618b52 0x1e9c1c0839b09b6 0x117c55084a70fda) (w 0x182c12785e70392 0x17c418f87fd0c1e 0x9843a443499356 0x2d8c26d8769024e)))))) (q (q (q (q (q (w 0xd2452f87a71016 0x72422f86430ade 0x17942ee89ab049e 0x182c30785fb0bce) (w 0x17c418f87fd0c4a 0x22049c1350126 0x1ac51584b30376 0x1952004ca990662)) (q (w 0x9ac26d812d0b2a 0x1ef457887a68393 0xd2612781c904c3 0x173410981cf0489) (w 0x221c0a489df09b6 0xd2443287d90fe6 0x117422b824f0012 0x16a2122c45508be))) (q (q (w 0xdec5fd809704c2 0x9941278349092e 0x219457887f284c3 0x26127800904c2) (w 0x277c07585c90d05 0x98654c8af900d6 0xd26132816b09b5 0x1fb41cd87490f4e)) (q (w 0x2413084bb0702 0x91425284a10702 0x111c2198443049e 0x4d44d585f10126) (w 0x1cc14980968013 0x17c45874093941e 0x14fc2f387f3048b 0x230c31a863310ca)))) (q (q (q (w 0x2645fd42618be2 0x6fc0e584290516 0x12ce2f888db0ad2 0x48c3b080930f45) (w 0x221c3c18a2b0736 0x12841c084b30fb2 0x322a259c5f1094a 0x1bbc13782b90156)) (q (w 0x172c61b831d0326 0x298c2638a5b066a 0x11740a4876b0f52 0x1e543c4819388ae) (w 0x15a40df8a2f08c2 0x26ac01988db0a7e 0xe6c04987608573 0x1f644438a2b17ea))) (q (q (w 0x24e1f683810572 0x1d8c3d280ed01d5 0x6fc51787950f12 0x26ac46d853f0ad2) (w 0x84467f87a48573 0xae443287830fe6 0x12cc23080930952 0x110c21984470be2)) (q (w 0x12a2049c9ab04c2 0x1dac07684a50326 0x28941f5419381d6 0x191c13884290ad2) (w 0x17ec2f3863508be 0x2404985f10c66 0x10a42b44261826a 0x52456587a48573))))) (q (q (q (q (w 0x10a622f8a850976 0x1e9c1cd8a0f0e91 0x283c68e44b38fda 0x12cc21487bd10be) (w 0x1fb2214c0330c2e 0x13140a483351672 0x2ce2259c89b098e 0x6ac259885f0722)) (q (w 0x1714318853f0ad2 0x191c4f9889b0bf6 0x10a2259c45f150a 0x117c25084b304e2) (w 0x26ac2f882610886 0x2609a80090126 0x24e43587b718e1 0x8cc22a8b53135d))) (q (q (w 0x21ac108815f0126 0x221c26d81bb0fda 0x9ba049c1350f9a 0x8444008a290162) (w 0xf1c5f7426182b6 0x9844fa86a5102e 0x10a601988c084c3 0x884514814719f9)) (q (w 0x12ce0ad82111002 0x195414587871865 0x131e28c85a50ade 0x27d402d819501ad) (w 0x34137868b0d4e 0x2c405581430ce2 0x84440082211452 0x25a02dc39b0722)))) (q (q (q (w 0x16c26340d78b52 0x11542308457049e 0x26041fa8c22832b 0x131e0af86550ade) (w 0x6543d387eb1866 0x22bc29f84550a32 0x20842d7831c832b 0x2c4055840d04de)) (q (w 0x21fc10888011452 0x117412781950fe6 0x2f5c67e419588ae 0x13e61088a2902be) (w 0x9b462685f50eed 0x200454b84f88b1f 0x163e2c784f982be 0x1b342cac24f0066))) (q (q (w 0x14642528195197a 0x163a0cac0090126 0x12a4127803300b6 0x1464252846108ae) (w 0x1e9c0e4806a8bc3 0x129422a85e10c4b 0x99403980d68bc3 0x1f645fa8a2b0ec2)) (q (w 0x12a41c0839b0bc2 0x10cc22183ed094a 0x1b1a06bc093032a 0x17143038c5d0f92) (w 0xc6c1e7841d0a76 0x39c250839504c2 0x9bc33e81431002 0x51c0ad86750dee))))))))) (q (q (q (q (q (q (q (q (w 0x14641088a290442 0x160c6078654832b 0x16942d6856f03aa 0x115422e849f0e6e) (w 0x200405581950cfa 0x84411081471452 0x56c67e42618a32 0xcc130858e8637)) (q (w 0x22bc29f8519049e 0x14ee20683bc84c3 0x16a4038809716fa 0x1d243c48c3309b6) (w 0x22bc2b182650f4e 0x98436681270246 0x6dc4d0819484c3 0x48c3b087a300e2))) (q (q (w 0x136c3c187f3024e 0x9843ec826d04d6 0xd243a24195849e 0x32fa130cbb30f0e) (w 0x4c679801d054a 0x163e22184330032 0x1352130c49704c1 0x72409f87ad0582)) (q (w 0x17c41c0839504c2 0x47a130c58f0c5a 0x38c3a3828b00e6 0x6c00880170f0e) (w 0x98425084550392 0x49c09181410b1e 0xfb410885950442 0x10cc2238519049e)))) (q (q (q (w 0x1e22071c00904ca 0x48c312806b092e 0x110c21980e30d9a 0xa1c1b6812081c7) (w 0x1d843d180710692 0x28ac26d81270246 0x110c07187d90f06 0x4d40ca84470866)) (q (w 0x24e04980d70012 0x30cc32a837d0241 0x35e3e68af90f3a 0x23943cb81f90d2d) (w 0xfb43c387990532 0x169c0fa8a2e81c7 0x65614586550ade 0x16c12b825101c5))) (q (q (w 0x1294230845708ba 0x1d8c25483910a32 0x12942308455032a 0x115423080d70a32) (w 0x348c3ce405b894a 0x1f343be8af90246 0x38e206878c81af 0x10345f841c98246)) (q (w 0x115425083950392 0xa745a386548393 0x7240ca87871866 0x236c2b1853f0246) (w 0x125c3b141c98be2 0x15bc24f8655193e 0x17d42d385ad0eee 0x30cc14e8c5103ea))))) (q (q (q (q (w 0xcc0e485811376 0x18cc22388db0a7e 0x72628c85f10c16 0x14fc09a805b01ae) (w 0x2446d85630aca 0x182c3198433088e 0x21aa02dc0930be2 0x1e7414c8461193e)) (q (w 0x4d41f687cd1a16 0x16e02d80930012 0xa6461984c70f2d 0x65422a83ed0f0e) (w 0x14fc252845508c2 0x16c28c85f111b6 0x16a06bc0090126 0x35c00480930392))) (q (q (w 0x35e206882080b7 0x1d820cac461165a 0x72644389ad165e 0x14fc2b281b70ada) (w 0x482130c7d90c6a 0x1d8403987d9036e 0x70c26a42998f46 0x82431880950bca)) (q (w 0xb0403982990aca 0xe6c22a88210ec2 0x12945158381072a 0x98421984430952) (w 0x20b42f881950f46 0x33d42b64095910e 0x98429f87a30392 0x35a0cac7d90c6a)))) (q (q (q (w 0x18c429f85ad072a 0x29540fa85a90c1e 0x49c3b087d90be2 0x70e22387830246) (w 0x21c40ab8b09012d 0x17941388c5d1222 0x824318829d0bba 0x1cc0e181990aca)) (q (w 0x49c09187610f46 0x10cc22187831456 0x221c2f88195088e 0x16c41680950fe6) (w 0x16e00481350126 0x81447687af0f11 0x129c49383810e92 0x2a843f687a709b6))) (q (q (w 0xfb447c409388be 0x10343ee40958c76 0x8141438094832b 0x48c26d87490f12) (w 0x2a8436687a7024e 0x24e09a805b0126 0x2564b885c7111d 0x66602d845f0949)) (q (w 0x12ec684821f1595 0x70e22f8519150a 0x314c0978bbb1595 0x12ec1088ced02b6) (w 0x90436741c988be 0x275409788d901da 0x12ec0e48c530a0e 0x21cc22f80330c2e)))))) (q (q (q (q (q (w 0x7d452142418fda 0xcc30b81c284c3 0xa6464484288533 0x10a60af8b8c8693) (w 0x2409a83490481 0x260cc809300b6 0x23da02dc15f1845 0x17c442487b90376)) (q (w 0x278c09a80091982 0x24e09a800910ae 0x31ac2f38bed0a51 0x13644dc853f0c5e) (w 0x2a45f741998be2 0x115416d811f1022 0x242c0b78b8d09ca 0x1ffc3c981b700e2))) (q (q (w 0x15c40cc82010ea6 0x99431d80671096 0x9b43f18af11092 0x24c13587b909b6) (w 0x4d46608851049e 0x58413742418012 0x1a440c080ab0162 0xcdc18e87110286)) (q (w 0x15c44dc84150b56 0x5bc4d888108693 0x1d404b890b074e 0xd240fa82010ea6) (w 0xd54033884b0ae2 0x1f8c57882411a3e 0x185c13684db0ee6 0x214466087b9109a)))) (q (q (q (w 0x18ec12781350012 0x33d462840758126 0x212c51785f50f26 0x15a40a481bf14ea) (w 0x4d44f1853f1092 0x18cc68f88db069a 0x1d42f888570c16 0x243f140938012)) (q (w 0x9143f140938126 0x18d4319853f0bce 0x330442480750be2 0x212a120c1350012) (w 0x85401589e900ce 0x1f6c11385450426 0x245442680eb13be 0x18ec4268b890292))) (q (q (w 0x84c66943a78292 0x3ac4ef85430b42 0xe9c5c481ff03f2 0x1f8c1aa884d0292) (w 0x330442482411a3e 0x24049813510a2 0x664130864481d7 0x17ec033884b0ae2)) (q (w 0x17c431a86330aca 0x1d409a800910a2 0x19a0ccc0930c76 0x906049863b0012) (w 0xd240fa8c0f0539 0x347c1aa82411096 0x330442686170332 0x1d409a800910a2))))) (q (q (q (q (w 0x3ac3f184b90126 0x66442440758012 0x14fc3f185e7048a 0x1dcc2238b6316ca) (w 0x4d40048cc100ea 0xfac2068a448013 0x1f0c0818b6b0bce 0x1d613684470be2)) (q (w 0x172419b8a8f14a5 0x24e12b8c290ed6 0x3ae24e86690011 0x24a09ac40d1025) (w 0x3b407484a119ca 0x217c54387ed0976 0x3ac24e80090c2e 0x30ec3ed4093894a))) (q (q (w 0x1e920ccc14913be 0x61c01d819901da 0xe441ca85a31226 0x3940a484a10326) (w 0x6561ca81948333 0x26ac01981990942 0x66604984a501d6 0x197c43281c30fc9)) (q (w 0xcc30b80930332 0x19da049c49d0012 0x84405580b11452 0x52453187030f4a) (w 0x1fca0ccc45708ba 0x64a120c45f0cbe 0x39401981990a86 0x2430b845f150e)))) (q (q (q (w 0x3ac4d58241093a 0x64e24e80090126 0x117c0c9865f10c9 0x24e24e80090126) (w 0x1da432f82990f05 0x279a03ac0750efa 0x220c9c0550566 0x24c075849d00ea)) (q (w 0x24e542887e80eb 0x15fa0ccc3d107f5 0x226c120c64303be 0xcc0e442458b8e) (w 0x1fb44398617150e 0xfe40208c5484c3 0x70c3ee429987ee 0x2cb40e1c0330c2e))) (q (q (w 0x2cb432f80d7081a 0x15415e434984c2 0xe5449883a7860a 0x160c0c48710898f) (w 0x1cbc26382db1382 0x14c436086c50dd6 0x35a263c395181a 0x197c43f456d8cbe)) (q (w 0x7260e487ec8b03 0x70a2c7c40d1035 0x3ac1a441c3881a 0x15b2075c49d0012) (w 0x115c54384c708be 0x185c075845f08ba 0x12e424e80090066 0x28cc54340eb80ea))))))) (q (q (q (q (q (q (w 0x3ac30b84a508be 0x2752075c49d0012 0x3ac1a4c669081a 0x982075c49d0012) (w 0x72454342618cd2 0x24c33480330c2e 0x12dc29440938cbe 0x14fc0a084d509a2)) (q (w 0x26a42d68187054e 0x72617d820100ae 0x12740048b1f0125 0x5d427189c08127) (w 0xce433a85ad0e5e 0x24c41828055009e 0x117c2e583d107de 0x2ac3f9459588ba))) (q (q (w 0x1afc33a80d1014a 0x270461c81ff0e5e 0x279c19c82ad0b5a 0x5c45ee822081a3) (w 0x844118823302b2 0xfec16e80d10fe6 0x2f407a40d1978e 0x2b74117823d0442)) (q (w 0x19dc3498ca9042e 0x5d42d680c10ce2 0xcec19c85ad02f2 0x24c41828055009e) (w 0x165423080d107ea 0x117c22e8457098e 0x2f630b80330972 0x1c45ff80450095)))) (q (q (q (w 0x18842388733050e 0x1e0c223826d127a 0x1f640e48761017a 0x127c5fa8a870b02) (w 0x19a4049845508be 0x17c41f686170cbe 0x3ac03a849d0012 0x12e33886ea808b)) (q (w 0x1d624e82610011 0x11403a81c30ad9 0x22022c49d0012 0x116022849d0692) (w 0x25d203acca31001 0x14c440c40938182 0x197c56340bd8a5e 0x3ae1d3830a81a3))) (q (q (w 0x30dc33b80930331 0x83c18282b30556 0xfd453840f585b6 0x2ac400419985a6) (w 0x1d610880748387 0x9863f385050fb9 0xd5c40888d30fc5 0x11442580450012)) (q (w 0x2f1a19dc40d0816 0x14443d643499426 0x27467e43578f7a 0xcec32f8066874f) (w 0x2620580450012 0x244308cbb10d9 0x277a022c009103a 0x129a033cc29100a))))) (q (q (q (q (w 0x1d74263c397024e 0x3384620820d0adb 0x117c4ca87b30efe 0x2b6c4458c831a2e) (w 0x243f787d10be2 0x16060048045103a 0x1fba2cac009173d 0x16042ca888b15b6)) (q (w 0x2440e8853008a 0x220c6448852808b 0x207430b88d10012 0x11433480450012) (w 0xabc57b40458816 0x109422545818a1a 0x3ec1a084ad0b2b 0x216a2d0c0990206))) (q (q (w 0xe5405e45e19802 0x14545e240bd90e6 0x141c27046078292 0x2a8a312c5330a62) (w 0x161c4e4462d855e 0x197647e83e28c5f 0x2444341c1591931 0x90a34bc6010d17)) (q (w 0x146c60e40cf819e 0x1a9e19c85508d4b 0x5b223cc5d508f1 0x1b3e27584e90092) (w 0x178e2ee85e31325 0x17b236ec2b107c9 0x18d209ec13d027e 0x1d162af86f784d6)))) (q (q (q (w 0x1d5e3ef80330fc1 0x1dae42180330d41 0x1e6600480330e45 0x6c00880170f6a) (w 0x1ece1578a828f5f 0x268a1bac3750b7d 0x20e23dbc2d30ade 0x2e4a3e1c8430a26)) (q (w 0x31723f5cabb0066 0x6417c47fd84fa 0x84450047ff86d6 0x20b612e8a409033) (w 0x23b623185770c91 0x2e5a47bc50118c5 0x35247ec59105e6 0x186a024cc7d0092))) (q (q (w 0x722095c6230256 0x1cb42aa49158732 0x17fc12a49278d92 0x264e525861f12eb) (w 0x223a4bac60112e9 0x20924d0c3cf08d2 0x13ba4d1c0330012 0xbbc4d4c13b027e)) (q (w 0x1aa4d5c7b50bf2 0x1d5a4d6c4910916 0x26923abc7e10012 0x2ac24d2c13f0276) (w 0x17c409e49b98aae 0x29943de49bb87aa 0xe542c085a5060a 0x182c4dd45818272)))))) (q (q (q (q (q (w 0x11de46284769377 0x33cc16286111a35 0x1ec2162c53f09aa 0x17dc4dd48c58002) (w 0x141447d87ac9377 0x271609f813909ea 0xcc23fcc0b50ff1 0x124419849e387b6)) (q (w 0x196c4cd4a0f8916 0x155c26a4a138c16 0x291609f81390bde 0x84405780b71435) (w 0x1eb451c873494ab 0x6c28284ff1996 0x136409c80170022 0xddc1be8be094bf))) (q (q (w 0x102417c4a658bee 0x29c600b833103e6 0x69a532ca650241 0xb7c27241a7815e) (w 0xf341f14a7582d2 0x1b2c542c0af1507 0x190422c8a7517ee 0x2a3e1cb87c70942)) (q (w 0x1d1c20487210a0a 0x299409087d900e6 0x5c008801b0926 0xaa44724aa184e2) (w 0x20041f3872104ae 0x37400f80b50812 0x1f6408e827504f6 0xcc45388413091a)))) (q (q (q (w 0x5c008801b1542 0xcc613884d90f8e 0x172c1e587c911c9 0x6d41f18aa18f8e) (w 0x8444008225046e 0x2f0454787d89547 0x40c03183510e8e 0x4400d826d0892)) (q (w 0x482547ca5f002e 0x1d1c03e83971662 0x68400b80110036 0x1f6451e812880fb) (w 0x1f1c22a8495094a 0xf2c31e4a3d8f0e 0x4a435686c51563 0x8ca362c7c7094a))) (q (q (w 0x19d40b482df0322 0x127e094849f0d5a 0xe5439a820d0131 0x1b1424f84a90702) (w 0x18c51e811d019a 0x1f545db807d0102 0x9c41088721151e 0x1d9c05b80af063e)) (q (w 0xccc52f8aa3016a 0x6c008873b0662 0x1cec2048787002e 0x1f4400880170036) (w 0x6c39d84070f72 0x1f662e8011002e 0xcc626c89c51995 0x4fc09c852511f5))))) (q (q (q (q (w 0x1b162018722893f 0x4400d873b00fa 0x96c00f407d802e 0x17143e4869691f7) (w 0x2edc525861f0d8e 0x2c433e82110f8e 0x1a5e12d88010156 0x7a3e4c40b0f71)) (q (w 0x5c008801b0d2e 0x290234bc7d50662 0x234c4e2c98103be 0x13e4206872105b6) (w 0x1a5c0728c5d176e 0xcec19887d5041e 0x1f1c00b80110036 0x1f441ee821109b2))) (q (q (w 0x78c3e8433180fa 0x1f603e83310f62 0x100c1088c450f69 0x5c00d80110e46) (w 0x434254433180fa 0x41c20e433b8942 0x2a842ff845b13f2 0x1b2419d8aa913ea)) (q (w 0x13fc10887c7176e 0x1cea27cc27904e6 0xcc40f186978812 0x5c00d8011100e) (w 0x162c17c83fe91a7 0x17dc32986550bce 0x4cc31e87d4947b 0x2e843b38905063a)))) (q (q (q (w 0xccc55180b5016e 0x43c0888a3d141e 0x141426c87c70186 0x1ccc33182710e42) (w 0x4400b801b04fa 0x1cec03e82111402 0x201c469833103c6 0x317400b801b0022)) (q (w 0x17dc32f8902821f 0x13e420387b88ecf 0x201c19881e30e76 0x1f462e810f0f9a) (w 0x13e600880170036 0x13e43ea865f0b2d 0x9c413e87330bee 0x78c39d810f18ba))) (q (q (w 0x6c03e88070662 0x13640d080170022 0x43e1b582f880fb 0x1e9a17cc93707c5) (w 0xa2c3c3407d80fa 0xcc622a8465145a 0x190a27cc1e30f69 0x2604270835d0b8a)) (q (w 0x141c03e857b02be 0x5c00d8011100e 0x1eb417086968b2f 0x1f400d80170022) (w 0x29c427c87b091a7 0x15cc39a8a39093e 0x2b443de88d309ca 0x1f41aa84d90272)))))))) (q (q (q (q (q (q (w 0x1ccc403850702be 0x4400b801b0b2e 0x15642df44f98f5a 0x1d1c538820d076e) (w 0xfdc33180570e76 0xd8c2e587350616 0x1ef42b7857306b6 0xb5c56884e509c6)) (q (w 0x141c2cb873309f2 0x1f41aa880702be 0x5c008801b09b2 0x4fc09c896480fb) (w 0x239227cc4cf0ad6 0x278c57f45978116 0x4400d84f305e6 0x1ef609f813b002e))) (q (q (w 0x13e2469c07d0e79 0x13e609f81390336 0x2406169890109a9 0x17ec4af49658ac6) (w 0x1f0414585f50cb2 0x1f1c23080f50f0e 0x169458f856f08aa 0x3d62a083950a1a)) (q (w 0x3d44f1c4030e75 0x3d600b80110036 0x283e3ec845f13c5 0x5c008801b01ea) (w 0x4400d871f163e 0x278a07ac7d5002e 0x28f600b801b0022 0x5c17b83770241)))) (q (q (q (w 0x1e1c1f6845505f6 0xb142d24a5f88c2 0x484279837d0ade 0x4fc09d813914be) (w 0x1e1c2f98455072a 0x13d403e87c108c2 0x167407a85f309f2 0x2c7c23087870516)) (q (w 0x17d446942c5947a 0x5c008801b058a 0x4400d88d2858b 0x24042794a3d802e) (w 0xca419185990ad6 0x28f42fc813d0c2a 0x1f6422f873b07aa 0x17cc27c84f5058a))) (q (q (w 0x6c0cd859d01ea 0x4ec09c80170022 0xe540d281a1027e 0x283c58f40f5963e) (w 0x4f600b801b0022 0x26ec3da80090fa1 0xb1613a8aa4834b 0x3d607a81a50279)) (q (w 0x33bc13a827b1321 0x8c610413d8c8a 0x24a45a583cd171e 0x2c7c0458ac10f8e) (w 0x1434186893b007a 0x4400d871f055e 0xe5407a87b1002e 0x145c0368c0c834b))))) (q (q (q (q (w 0x13cc4b287bc80db 0x17bc09f813b0272 0xe54606856f11a6 0x4439d81a50972) (w 0xc8e3ea80170036 0x8c33a807d15e5 0xf841f3803d079a 0x419182a9060a)) (q (w 0x3d43d88517072a 0x118c19887d88647 0x1f6450c87868663 0xc8a286c45908b6) (w 0x1cec3ea850d0662 0x3d43d885170002 0x2c7c00b801b0022 0xc8c2fc88d28647))) (q (q (w 0x6c00880010e76 0x3d43d88517002e 0x9d413d82548647 0x228c22c8463122e) (w 0x17e42fb873d0fb2 0xcc600b80110036 0xf3402786cb0609 0x954279808705a6)) (q (w 0x1b9c3e087070ade 0x1c0c5cd88a30c8a 0x245c2fe85490a8e 0x12e43e3813f0276) (w 0x22ac3a0456b8a2e 0x4400d833b0216 0x225a2ccc4a9002e 0x258a30ac2a90a8e)))) (q (q (q (w 0x185400087c70ad6 0x139c1ff456b8a2e 0x139e2ea85d90cb2 0xa9c29f828b09aa) (w 0x22c2d285810fb2 0x4e41b1835d08c6 0x11541ca82fb027e 0x439d81a5163e)) (q (w 0x201c07a87b10a2e 0x1e1c00b801b0022 0x135427384d08b03 0x1f6429f82a70516) (w 0x15ac22c8afb1582 0xcc42cc87870b02 0x145c000873b0646 0x5c008801b100e))) (q (q (w 0xe5417d813f0272 0x3d43d88b1f08aa 0x145c0004323834a 0x5c008801b100e) (w 0x258a273c0f50f62 0x1f1c2b5c91715f6 0x13542ec83fe8b03 0xcc42cc85810a7e)) (q (w 0x69422a813f0272 0xaa415384e70e76 0xc2c1ae82d3061a 0x145c19180f50f62) (w 0x5c00d8011100e 0x234a198cb1f072a 0x1434606856f134a 0xb4c1ae83310faa)))))) (q (q (q (q (w 0x145c186830b0552 0x1ec458f8395100e 0xc8c0d284b901ea 0x6c00884e70e76) (w 0x2acc17340f5802e 0x1eb43cc8696834b 0x6c008880701ea 0x103439142e7802e)) (q (w 0x336c46289aa8647 0x1d02198c1390a42 0x1c7c17387d51816 0x1f43e085190662) (w 0x6c07a87ad100e 0x333207ac0170022 0x26a2173c4f509f2 0xb9c3e085d30492))) (q (q (w 0x4ec2ce84f509fe 0x4440381a1027e 0x1c8a09dc0170036 0x1e6409d80010816) (w 0x4400d8017100e 0x1f2209dc0f50f72 0x142c47941a181ea 0x6843d8800109fe)) (q (w 0x5c403813b0c76 0x1cea09dc01b0022 0x6c008813b080e 0x3d607a87b9002e) (w 0xffa09dc49507fd 0x1c820d0c2a30542 0x101c2048c1f163e 0x3d4190832d064e)))) (q (q (q (w 0x14a4266424988aa 0x1164231813d1532 0x169429f8b1f0c7e 0x2e9439e83950ae2) (w 0x17e460f88070e42 0xffc20384090ba6 0xa7c152859d0492 0xcb419382a30542)) (q (w 0x10a2173c0f50642 0x11540d044298a06 0x288452a83e28343 0x24440b485c707da) (w 0x1cf42b886450e82 0x100c39182e70bf2 0x5a42038c1e82d3 0x3d4190832d064e))) (q (q (w 0x19244e5873c82d3 0x55c1ff84551666 0xa8415287411222 0x5a417380f50546) (w 0xb9e5ed88c282d3 0xa8c150824907fd 0x5a439985f701ea 0x1464000832282d3)) (q (w 0xc9c0b48abb100e 0x22f407a832d0642 0x3d41908327065a 0x9640a682b68493) (w 0x7044bd414d92c2 0xe0cc2d09aa 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(2,262469584605138265084973432836),(3,1135026966690889852),(4,139102516093015),(5,140204712960173),(6,220453289377796),(9,119860593524869),(10,999912927401312391),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(25,16979255381),(34,1139536064346128471),(35,1035941177416278159),(36,1148550411634647175),(37,178671847522308),(45,60480119693334),(46,47834259169287),(51,32040260700808833587716102),(52,66498520984134821317156984),(53,119860593524788),(54,302320292730679838618371327675701394359064026262609970),(58,3099323249499784232966),(59,609136323133382041685091147919),(61,2576145826152864600228150277980164),(62,1335399),(65,468400752075923463),(67,68726054076475),(68,8389492787),(69,468426593351049284),(73,218258896773124),(74,4685981958111276752969),(80,9408979023553701060770),(82,47830500802579),(83,1466523),(84,116010960257179),(94,1080922741421121609),(98,9003096605238333579460),(103,36874525164759746403885085),(104,1148557009174118559),(106,1148550411634647206),(107,139652271947848),(113,117108592148510),(117,802216581217963559589350285382),(121,9334935268403494813748),(122,1335409),(126,8191345249716175872154),(128,8744747586222053105818),(135,1035942826683719814),(137,32038784983802034472189980),(149,37782916837087233863680028),(150,140200551743650),(151,4685950424115375939604),(152,1148557009375518910),(153,139104395829405),(154,125358620573768),(155,4464607521177263185969),(157,9408947481311798935711),(158,21103969186672830706344407708239249481),(166,563012082606710829),(168,10773348927599370608644),(170,11544076420),(173,6308945939),(178,57181517258799),(179,73753367372096930460311716),(180,968354193227153521),(181,7674777882052365926545),(182,11678310534),(197,1148550408748392593),(199,9445872508951535780027),(200,3837283095438648598535),(201,4169432590551452557317),(202,959328849547108404),(203,1806001728584532012),(204,609136625549358371544742027314),(207,508963938873499696),(208,74356870735914802328141919),(209,9335115478367811158180),(210,262470492332633250670297276422),(211,1787975784867209222),(212,102266259734690),(216,468395254383566855),(217,9445881516150320652447),(219,105014904504479),(221,1148557008704086178),(224,73752924623212613851259037),(225,32988905840659),(226,9003056068993060733060),(227,10256777048638680711186),(228,604187283169560201598096449553),(232,1148522919883980959),(236,3355828239),(241,66527366406229),(242,9445818463007429492847),(245,77078097884006441846825117),(246,74357498236005667501826182),(249,140202431144134),(251,1783483730447704081),(254,10625833520154844315676),(263,57181517570055),(269,9445881521099398504638),(270,900799097895395409),(277,97317852872742),(285,633901471333153050184327233708),(288,906210496653181138927253831743),(290,110621398472192531379150926),(292,657599221734449224),(293,9076897086833086128283),(294,1010193228048634083570570797104),(298,37783101318059662709833774),(304,1035937873579024436),(305,103915527094429),(307,77380587539282836839481501),(311,224851335888900),(315,69825297080351),(322,623995533130310267332200071364),(326,9003096605238333579428),(327,9408965504507206557855),(330,711638568166678613),(332,2150187986168168849249794175631432),(335,887298196832829572),(336,896305396087570564),(337,950348591616016516),(338,124804368744580),(346,882795697455374469),(348,9445813959957289730238),(354,8523726907),(357,954875284611965060),(358,1026932878649892996),(359,1026937276696404100),(360,131949449257033),(370,46733271146525),(371,77380661434356520938078365),(379,963883583378350214),(380,68725181480980),(395,53881573187643),(397,28412966872730374338822148),(398,1837526928123871308),(400,923326993851793540),(401,905303798443966548),(402,9003074083391570215053),(403,932334193106534532),(405,32040297805993102333558828),(406,986377388634980484),(407,68723503702052),(408,8523427196880339017832),(413,53331683172383),(420,463918595274424342),(427,1026930677142986857),(432,68726725001254),(434,47834259333127),(435,38387453479846891496267846),(436,572019280922140745),(441,609139345890729509867723448446),(442,77380144848943670346965168),(444,77380144848951916751347888),(447,8892371093253319286929),(457,53331481591825),(462,53881573171238),(463,6124886547604452458596),(467,3099179117818564100100),(481,1080987069898621072),(482,574473998380395573308752715798),(489,14757823148216879308818),(522,69826371084375),(523,77380661375799826956173471),(524,633902378027486230457500319903),(525,572017632124526614),(532,69826572509278),(533,1139531116677685405),(551,1135030266232471708),(553,8191282197671789592710),(565,4612194982366663966756),(568,76472675441733133778788497),(569,16949624572748256250098600053578047494),(571,262472306053458114634320543774),(572,9039760383413524357277),(588,139104663568484),(591,1085493418573504675),(601,3468379745208492269596),(602,222108194734179),(605,572008835561521205),(607,77380661380311125580972207),(611,436900845800628241),(616,1062977070777794724),(619,2576128480483359901457799293485060),(621,139100905914530),(630,9408924972109419585698),(632,126459139006569),(635,563012082741321781),(637,495452590638293065),(662,55531042127949),(667,572025878461669447),(668,572025877991931983),(669,8855446078809131565260),(670,633902378211913112409670434975),(677,8032148673972105556753681002078266),(680,13429734148748914294828),(681,13429788193594314162220),(682,13429788191944442740780),(686,9445881522748665798861),(692,1080994217999302828),(693,309517654729612296587758370846),(694,5313202778516258103325),(698,508963939410526255),(703,13503521126143398363182),(705,13503584176538181550126),(711,131955690438728),(714,9298167940976408625307),(715,17614380549984726189097014814050730028),(717,1144045712428351662),(720,76170148901982388362551436),(724,102266460979345),(727,53331481927712),(728,9408947495606993428642),(730,125352446599220),(752,8412201745202163761205),(753,9113547359708362563741),(757,51682885648391),(771,454917444139032629),(772,5838979091),(777,9408947493956987871391),(778,563012081533165641),(784,999920074226901139),(786,66527634972710),(790,481942341511979081),(791,74357830281905344760897734),(794,1153060608667254972),(796,468430990793293846),(798,563001636575395866),(810,1153061708313116862),(811,9298185943824139460677),(814,46733271146516),(819,9335178533710396661980),(823,9408979014206778736828),(824,213856219611140),(825,999903581552484499),(826,216055242866692),(827,218254266122244),(828,46732801245204),(829,1751958533056086060),(830,222652312633348),(831,3318039),(832,486445941139349572),(833,3910970976596685635588),(835,77380587593330981982404770),(836,15089760920264280948740),(837,32038821877290731512676356),(838,1148541614803255455),(839,6124886547604116897844),(840,29140078272532),(842,3252501),(844,936844940431990924),(846,3252503),(848,139104663568468),(849,3350807),(850,508967237542551600),(851,13429734148748914237484),(852,3318043),(856,3318049),(858,4169432591649823129647),(859,3252517),(860,277332120402588641210264829996),(862,3350821),(863,1769972931565568044),(864,1751958535203831884),(865,1783483730447679532),(866,968354193227153492),(867,1819512527466643500),(868,1842030525603495980),(869,262470492295739760873408970758),(870,139100904914972),(871,9076870068535266394286),(872,3350833),(873,103909553512477),(875,37480611392548597035008028),(877,140750240579633),(878,382851053202341893),(883,572024230469156911),(884,9371486474731889795094),(886,3219781),(887,3252549),(888,3318085),(890,9445881505697040752710),(891,1153060608667254957),(892,3252551),(893,3285319),(895,77380661434341676591579256),(896,1824016129241759820),(897,1783483732595425356),(898,14647120165776485146642),(899,218259904036963),(900,224307217989731),(901,3318097),(902,4685981960860726591535),(903,29140413980717),(904,37480722248671019093557292),(905,9445818437715709345954),(906,274855635860932423614562992156),(907,3318111),(908,80273342496875),(909,9076843046385531273315),(910,1130537661654278340),(911,1026900988382969956),(912,900800198816596040),(913,954843394345042004),(915,1134987379439861884),(921,1143994578694602878),(922,1080944183911415920),(925,963850593599782998),(926,1035908187637710950),(927,1008886589873487968),(928,80273342496820),(930,1153060609002799277),(931,657604719426961424),(933,62127306473489),(934,1080973871395962929),(939,139102583201844),(940,1013431426018943096),(946,2150187981331801415933833607741446),(947,1148557009174118615),(949,139104664338552),(957,5839167556),(962,87046238103985947683291152),(965,711649014467035166),(972,9334710100518767632471),(973,14462814841979846115358),(978,6778429460),(980,486445941139210293),(981,7382818917),(983,139102583545977),(985,3984965150914137202761),(987,609139043474784634827592032327),(989,103907406004260),(991,46732801245213),(993,125358687723606),(994,77380587588826833874288797),(997,131954885132384),(999,3837377677628765970468),(1001,58281029312565),(1003,6913040437),(1005,468429891147628597),(1013,9335034403677772824780),(1018,125357748330601),(1019,262461424171356899302904479748),(1020,32039670436525321541099526),(1021,119860593524856),(1022,69825901010975),(1023,8486484173537817460935),(1024,4026966036),(1025,1035937871297044532),(1026,32038784961280736659415046),(1027,80273342496888),(1028,14942340133497879494687),(1029,1080990362929848372),(1036,6912647190),(1046,311998672742772290377430056989),(1055,88255422205023813929861124),(1063,1013429776952729720),(1070,53332153114655),(1076,1013432525396369528),(1082,1144053409075953751),(1084,168797668373308219157782227323025587585030),(1086,59380540940341),(1088,77380587606848380014993628),(1095,463922444504809545),(1096,69827377741886),(1097,69827377684511),(1098,51682885672982),(1099,68726725189700),(1100,4612194980716322824245),(1101,69825297276990),(1102,463922444504735766),(1103,69827377766431),(1104,131401304367238),(1106,1153061708313116883),(1107,8254898198),(1108,1148540514217484408),(1109,4161183766),(1110,47832916992031),(1111,9445881522748330311893),(1112,5839167508),(1113,9408947495607328972962),(1114,8744711522236567945300),(1115,9408947495606255190178),(1116,13489864788),(1117,8053751880),(1118,981897982156275784),(1119,13489569844),(1120,5637734452),(1121,1148557009576755388),(1123,4021858624766025973828),(1124,132503634845858),(1125,6443139144),(1126,15100182600),(1127,6443155528),(1128,141295700902008),(1130,76473561187226685007274180),(1131,74357498236005668642955430),(1132,1080990362527146086),(1133,9445881522748867313852),(1134,3172975101312455720964),(1135,954868135906754644),(1136,3557064724),(1137,9445872508951536042172),(1138,32039854985043497118449708),(1139,140202632011918),(1140,1080989263015518260),(1141,1148550411634221218),(1142,572019281593229374),(1143,9445872508949925167261),(1144,633901773896676362166604251298),(1146,140202833338510),(1147,4169428079254102941764),(1148,628941247698933843128195735697),(1149,47153494017794987226800181),(1150,9408884439714182652111),(1151,277332120402588647808677019694),(1153,9445881522749001547998),(1154,32039670540121858879045636),(1155,860289794953240738),(1156,10773389486384832880644),(1157,4026966052),(1158,262473514794756239832910438404),(1159,8560329651540653170750),(1160,4161183782),(1161,468429890140897318),(1162,73753330465034204296585233),(1163,8523849836),(1164,76473634987712128990462130),(1165,46734747541533),(1166,454917443333685301),(1167,140750240481341),(1168,131949516365876),(1169,9445818464106941382829),(1170,1148555905367113890),(1171,307042076882518952194490089516),(1172,55531042127945),(1173,999903583431549085),(1174,1026930671908069428),(1175,68727664648261),(1176,508960089106333704),(1177,495453140528119846),(1178,68726725189652),(1179,8389287996),(1180,68725181546556),(1181,4169419070955336572998),(1182,990895282651799685),(1183,69825297104934),(1184,13221142610),(1185,9445881522749001547966),(1186,572010484829167686),(1187,3557081110),(1188,47833453740054),(1189,8560320698775009263749),(1190,1139543212245614780),(1191,990895282786115731),(1192,7674638263315883761806),(1193,8389099571),(1194,68723503702036),(1195,113260906021007),(1196,2064491),(1197,562996686222671901),(1198,508960089106333703),(1199,68727664943205),(1200,563017031214342189),(1201,311992929939422362203222278174),(1203,4686022496006420889647),(1204,14294974516),(1205,1080989268317249641),(1206,47834460495901),(1207,9445818464106941358256),(1208,572024230469492830),(1209,990895283725639825),(1210,4612240023311276949550),(1211,1148555360443572383),(1212,277332120254906598931869057030),(1214,38387490413869084560539692),(1215,14905541226988338266156),(1216,60480119693382),(1217,69827377872990),(1218,563012082606768181),(1219,9076870067985173766183),(1220,9076838540034976899143),(1221,4169432575156343152648),(1222,1026930674324283444),(1223,8523849788),(1224,34156176249234388490338350),(1225,37783101318053064432009245),(1226,77380587593322183271899293),(1227,990895284665180317),(1228,126457259958377),(1229,9445872513900143747260),(1230,8855473099851636269140),(1231,51682885550111),(1232,572013783632502857),(1233,1139533859148005463),(1234,1071983719337214115),(1235,1085495069048594558),(1237,1044962120633180246),(1238,1148540514956050484),(1239,1080950779504418839),(1240,4058752127208035786790),(1241,4685981958109867147281),(1242,9445818464105330507885),(1243,734156016010969188),(1244,1139543212379906212),(1246,311998673333261756619624382494),(1247,77380587570812985120686244),(1248,906210194089666828644727259214),(1249,1080980468465827889),(1250,2555846084784310628581787612577822),(1251,1013431426018943123),(1252,9076870068535266418886),(1254,69827377872958),(1255,633902378211998707192077582498),(1256,9445881521099733975103),(1257,309519165997544756919897989124),(1258,131954818097257),(1259,572024227046481959),(1260,9261364533069014925476),(1261,4464621031974131597329),(1262,67102983966009075791274104),(1263,55529364168754),(1264,923348436341891212),(1265,959346993972412502),(1266,563009334029361188),(1267,4169432588350818648072),(1268,32040334510299827558039556),(1269,9445881522749001416894),(1270,882800645727559813),(1271,954849990944653375),(1272,454892702778163205),(1273,69825498669118),(1274,15053052129185513554001),(1275,5192923329041194570895913798467746),(1276,53332421115935),(1277,2292174755704676220730233399164934),(1278,30225949719762040749342724),(1279,102266460635152),(1280,6912622614),(1281,59929088598036),(1282,633902378211998707190869541023),(1283,15301746793),(1284,69825498669088),(1285,9408979020803177169055),(1286,9408979020803647135934),(1288,9408843898520101027960),(1289,1148557009375502524),(1290,999903581552386183),(1291,572018182081609791),(1292,140204712845471),(1293,25994192743176142491533316),(1294,57181517660230),(1295,77380587593330981109899426),(1296,69826371133471),(1297,77380661434362020106969276),(1298,1153060606586691772),(1299,1004420928095117432),(1300,5838880775),(1301,1144034165945630846),(1302,1148557009710989502),(1303,1153061704957296799),(1304,792728652710289550),(1305,62128917159968),(1306,62129588469840),(1307,4685981960860727042128),(1308,1085493418036633764),(1309,8265145769249046364316),(1310,1884323),(1311,2150158270771006095723829834121244),(1312,38085074311364760144543774),(1313,140750106263615),(1314,1139543212245418147),(1315,1024107),(1316,8389099579),(1317,8389091357),(1318,1139534415615606836),(1319,69827176046639),(1320,1148557009576886460),(1321,37480832969667857997201452),(1322,25995041347459373848502278),(1323,1148550408748531871),(1324,33853833920188962826453008),(1325,486445941138825221),(1326,941309501624598536),(1328,9408979023553701462238),(1329,58830852235300),(1330,9408839394920540651679),(1331,27491079413798),(1332,631424986976148929156377723039),(1333,8389009453),(1334,563007134804648013),(1335,468430992672219143),(1337,9408974517205159870566),(1338,495453140528209927),(1339,1382790499314343819817329137139178415073697798),(1340,3837377684772437008389),(1341,9298163434072474353694),(1342,38085074311364760010285086),(1343,311992928758700117303125852182),(1344,77380661380308928101482672),(1345,5704417299),(1346,5704687635),(1347,141295700902000),(1348,9445881516150925017278),(1349,1071983720276877513),(1350,9408924972110828986569),(1352,572024229395554336),(1353,3837359659931050491912),(1354,108312969494662),(1355,57177154953221),(1356,1026940575633997924),(1357,105011884277854),(1358,468429892288651341),(1359,572024229395554366),(1363,77380661434358721370620077),(1364,68725181653069),(1365,57177826041861),(1366,277331515939669833294834925612),(1367,277331515939669833294834925629),(1368,563001636575420442),(1370,277331515939669825596911108140),(1371,8389353532),(1372,77078097884011393944461478),(1373,981902380337037398),(1374,9408924972110560551113),(1375,9408947493957323702462),(1376,6107603012),(1377,1139532215585316984),(1378,77380587633871626173907101),(1380,3837377671030823256069),(1382,14905473675745324285998),(1383,1153054008510218385),(1385,77380661380308376600780976),(1386,995412079304810661),(1388,1148539963320819869),(1390,4094124070),(1391,2150183031687485842192912420487172),(1392,77380144848956864352297136),(1393,14942434715138039472204),(1394,14610393321811267543116),(1395,8228216247351033626654),(1396,8228216240753963761694),(1397,7423673909982550660257605573017646),(1398,4612194982366664065072),(1399,936862533759000721),(1400,6778486837),(1402,1108007568553951303),(1404,1080983771162443888),(1405,8389492827),(1406,986391683158745228),(1408,122601385664534),(1409,633902378359595187678180262094),(1410,990904630581108881),(1412,5152341178370925285346085134778534),(1413,490950090522533970),(1414,4612154448320548937801),(1416,277331515718200808123054522372),(1417,2271899776763833106577235863183421),(1418,68726255427661),(1419,56628204453895),(1420,436893149621911583),(1421,77078097884011393944461510),(1422,5172623582532897679568863211520038),(1423,62128917299273),(1424,9445872513900143747292),(1425,8892407130847169839230),(1426,3837377677628094857224),(1427,1044961020786016365),(1428,77380144830940816776732848),(1429,1148557009711120574),(1430,508960090515644448),(1431,4169450606599229276177),(1432,14966071376),(1434,51682885672991),(1435,4058752127208774099017),(1438,53332153073695),(1439,56631157776457),(1440,9003074085041173471396),(1441,77380661420846272550281435),(1442,140204712829085),(1444,572019281391935567),(1446,52232909922324),(1447,68725181423645),(1448,9445881516150320775343),(1449,1153061707238989983),(1450,67076786634805),(1451,9076883578784056991945),(1452,9408884439714182586569),(1453,454892702778236933),(1454,9445881521099398504670),(1455,7181320242),(1456,9445881514501254799550),(1459,9445881514501254660255),(1460,1153061708514320543),(1462,9445872513900345131181),(1463,1139534415615606904),(1464,12818202646),(1465,77380587606848379209236642),(1466,468418346611163153),(1467,68723033743380),(1469,6862963503626974257287),(1470,1153061706366836926),(1471,8781695141207319584934),(1472,936861434247356561),(1473,1085480221950582929),(1474,77380661380308926490812592),(1475,2597141),(1477,77380624437256991833833525),(1478,4685981958661636603942),(1479,508962288800735305),(1480,51682885287958),(1481,981901280825409620),(1482,37480611392548597034950684),(1484,9408924972660920205478),(1485,38387305887874955239481388),(1486,1085495618804056136),(1488,1842018980395655174),(1489,9371648620261259255829),(1491,51682885484566),(1492,9003056068993060732965),(1493,69827377405981),(1494,15053115188926749458508),(1495,436900845800644625),(1496,1153060608667312285),(1497,8265145769249180598430),(1498,15053110685878018891834),(1499,68723033915437),(1500,131957436235919),(1501,38387305743746020650663942),(1502,454910297112125460),(1503,508963937866719277),(1505,436900846203306001),(1506,3837377684775725768740),(1507,463918595878494230),(1508,9445872513899338244253),(1509,66527366086664),(1512,9408924972111030313161),(1513,8560329705974398500998),(1514,30226798351064124178899015),(1515,5838782483),(1516,4021858626415561875526),(1518,311992928758700118952527511581),(1519,1130538761300140230),(1520,77078097870495646521802942),(1521,563017029335531597),(1522,572025879535558743),(1523,463926292661215285),(1524,1918587496001439842308),(1525,5192915901399261559971960650457245),(1529,53331213156369),(1530,1144031963700273247),(1531,468427692459982865),(1532,8523538463),(1534,1080973868241920017),(1537,1148541614467727558),(1538,9445818456959444689053),(1539,508963937866604583),(1540,549493036447842323),(1542,2515298598550983041090666382344268),(1543,12818636853),(1544,314468810017979606455237853228),(1545,4464566973385440542788),(1546,14295171158),(1547,1026938368556441637),(1548,262470492295739762521602695174),(1549,2656412220204165152772),(1550,4169459613798484222000),(1551,1008926177124515936),(1552,32039854985043494433767428),(1553,495453140527923222),(1554,69825901010991),(1555,5192923329947888899567644306800796),(1556,55528894382100),(1557,77380661434355422500454590),(1559,4686022496006420889679),(1560,572004986935435337),(1561,1148557008569884834),(1562,1918587497101152796676),(1563,14610298741271156154444),(1566,633902378470293669817414828194),(1567,1022421581635739802),(1569,1148557009576755357),(1571,9076870067985174806567),(1572,382843355815911461),(1575,508960089106333713),(1576,9445881522749001294014),(1577,69825297096763),(1579,9076838537839242788999),(1580,122106119944511073196294188),(1581,4686035998007800537161),(1582,6912720949),(1583,9445588753035067408529),(1584,53331682893841),(1586,34156250045217882449068076),(1587,9445881521099197178046),(1588,468429893160902701),(1590,20771439051508284711458845205685714988),(1591,8523595835),(1593,123159665344585),(1594,179771359150084),(1595,14647264289761727758386),(1596,999919526551478429),(1597,468430992404308041),(1598,1148550411634647238),(1599,32040297805993104481304652),(1600,1652879341253935148),(1602,69827377856572),(1603,69825498636368),(1604,572019281593294921),(1606,68723436593188),(1607,572024229798355023),(1609,9335137999112176418975),(1611,12684927108),(1613,9408924972111030116527),(1614,468414496642482183),(1616,68726724976693),(1618,572025879736934494),(1619,508967238012370989),(1620,1783487581959700529),(1621,68727664943181),(1622,77380661434358721370972322),(1623,563017029469773901),(1624,139104060448925),(1625,2292174755704934497666912871399430),(1626,900805693085909013),(1627,68724644683836),(1628,77379554481075717401731192),(1629,56631627538505),(1634,5704687621),(1635,454903698095996936),(1639,1080990362527146036),(1640,65894242622850078675615876),(1642,9408979022453518598306),(1643,999912929481711761),(1644,9335065932723455115348),(1646,932349588282794129),(1647,55531914469381),(1648,1139532216055480440),(1649,633902378470199081579782070392),(1650,69825095983130),(1651,14905446626656480772125),(1652,32989308690452),(1653,77380661434351572666007672),(1655,4464621033075992297545),(1656,77380144857966263838302384),(1657,1031444175731146949),(1659,1139532216055480372),(1660,51683154124822),(1661,69825095983126),(1662,3099179116718851145732),(1664,4161183791),(1665,8523259951),(1671,9003096605238333579453),(1672,9335151512112766689469),(1674,1026886689765105714),(1680,1153061707440578735),(1683,7822131103828367884341)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d0215bc40b183d 0x115c25044e791f6 0x1c8c2058c1f072a 0x5a455d85170002) (w 0x3d41968321064e 0x60227cc249100e 0x8e412a81f9180e 0x3ac1f78bd50ba2)) (q (w 0x17cc26a86ef0282 0x14fc2a3845d186e 0x187c30d84a11532 0xa7c38c82a512be) (w 0x1c9c28b80010e46 0xc9c0b48abb0f32 0x201c07a832d0642 0xadc124839509f2))) (q (q (w 0x92428b80010e46 0xc9c0b48abb100e 0x143607a832d0642 0x17cc26a81410441) (w 0x188c29f85411532 0xa9400f825b0b03 0x145c0008723053e 0x5a455d87990e4e)) (q (w 0x3d41968321064e 0x14342e48249100e 0xa7c15285808b33 0x172428b80010e46) (w 0x201c3cc87270a1a 0xc8419381691576 0x160612480f5065a 0x174c09481c91531)))) (q (q (q (w 0x239432c86ad161a 0x15bc0ea828b0d7e 0x186412c85a50b5a 0x1174230878b0b02) (w 0xe5425484a108aa 0x92428b87190b3a 0x18042e285fb09f2 0x1c9c28685fd0e66)) (q (w 0x5a455d88070f32 0x3d41968321064e 0x1c8c15b859901ca 0x201c12485170002) (w 0xc8419381691576 0x4aa0b4c0f5065a 0x16942d68a6b03aa 0x5a43a0412b8c32))) (q (q (w 0x186c2e3892882d3 0xade4a989de8493 0x1c0227cc7cf07c1 0xbcc317450d85aa) (w 0x2641b8808e8b03 0xcfe19f85be8b33 0xe82317c2530d05 0xe8625484a506b2)) (q (w 0x129234bca7f0461 0x49c5f947418246 0x1f1e19a82bc8f7b 0x12a23e4c6611501) (w 0x2b8c36347cf9552 0x228e2b08ae08fb3 0x231618f832908a1 0x234e16e80c907f9))))) (q (q (q (q (w 0x107c1b6834100d5 0xed41d5806a883f 0x23ce6198c50876b 0x24ec4f3804f05d5) (w 0x2b9247dc3950a36 0x1aa480c83f0d6e 0x2f2a49dc3a90766 0x1a0a4a9c74900ae)) (q (w 0x12540f54965842e 0x9d413d811292f7 0x79629f81e49353 0x26ee28d81ff0b59) (w 0x1f8a4e5cb710539 0x25e2507c45f081e 0x2244064835f04f6 0x283c44a83f71306))) (q (q (w 0xcc3f883c90b3a 0x184432849798fba 0x5b40358a0f8512 0x1245ac8ad30b0a) (w 0x1fcc34785f511d6 0x1f743f384b712f2 0x144c2da851d0a0e 0x1fbc3d3800109ea)) (q (w 0x101c3f1468f8b3a 0x297e20487e092f3 0x254c3f34a718d1e 0x1e9c0fa88eb041a) (w 0x25ec3c449538fde 0x1ef42548769024a 0x1e9c1c083b70e92 0x2d323dec7f30bee)))) (q (q (q (w 0x19c411e841d013a 0x5940d6867b0d82 0x20fc5e581830d66 0x14743f482b105fe) (w 0x19da0b2c2d702be 0xf943818a97013a 0xb5c11781651582 0x29d42e685c50b96)) (q (w 0x57c2708c2309ca 0x16fc2b785850fce 0x14743f487e50ab2 0x161429341658666) (w 0x2641a885bf0b86 0x12e41578bf70e92 0x1f844bc87bd02ca 0x1fbc28e89530d1e))) (q (q (w 0x5963f98a710fba 0x149c3d581e50f65 0x79625c87dd0fce 0x1ac1d689b50491) (w 0x2d7448186110fe2 0x2fdc3a481e50b0a 0x7963ee851d055e 0x8f62c2851f0b75)) (q (w 0x16fc30887ff07fd 0x9262fb864f114a 0x139403582d303e5 0x57c124856f0b16) (w 0x14742ad823d0fce 0x25e211ec9ad0fba 0x22dc11e87e503ca 0x1f744a98165135a)))))) (q (q (q (q (q (w 0x17dc3f787a714e2 0x59634787e10fe6 0x287a0f2c3af1651 0x3ea11ec20709b6) (w 0x17e42c0424981b6 0xbfe28e87dc85af 0x245a1d7c5070fcd 0x3143f8841d8a7e)) (q (w 0x13642f984b901e6 0x145c3f6455b8b3a 0x27c03645818fba 0x1a542db80b90fda) (w 0x24b45728ae3099a 0x24a415382a90562 0x1f7407283e107c6 0xf5420480a90fbe))) (q (q (w 0xffc12383c70bd2 0xe043f4811b0242 0xdc41b58355083e 0x18a4233878908b2) (w 0x241c279406d8c4e 0x1694496880b0aca 0x1e9c3f6851707c2 0x324c29f87df0fba)) (q (w 0x17641e385e90c62 0xffc07c82470bce 0xe043d3811b0242 0xdc41b5836f083e) (w 0x91e23384a0813f 0xe04226809f0f12 0x102419487e30682 0x10243ab409f8806)))) (q (q (q (w 0x16de203875687ab 0x9844c685f91391 0x28643ab45e989ea 0x202c09e87e48c4f) (w 0x157c2b285c90fda 0x9c40db822f0c62 0x4840af844d01f2 0xe043d384030236)) (q (w 0xdc41aa83290682 0x107c24e83d50fba 0x17e43f385dd0ba6 0x3dc04740f98eae) (w 0x107c201811b089a 0xdc419487570682 0xf0c40585ab03ea 0x17e407c86690fda))) (q (q (w 0xdac1ea85e90702 0x3e63ab836f093a 0x116407c806d013d 0xe0431384a10fe6) (w 0x25e43ab849d0c2e 0xe04123406d8eae 0x1fca04fc5b70fc6 0x1d5c1b7809f0ece)) (q (w 0x1b43c4409f883e 0x157c613406d813e 0x10242e983bd0cd2 0xabc079409f87fe) (w 0xc142ce84d9054e 0xe043ee83bd021e 0x202c4c040f385a6 0x3cc17783bb0fce))))) (q (q (q (q (w 0x6dc26d809f05a6 0x4743f9806f00e2 0x1e243a48a190236 0x1e9c2548123024e) (w 0x10943ab841f0702 0x1ac21b87690842 0x1f8c67b87df0682 0x1d2204fc06d149a)) (q (w 0x2484079c3bb18c2 0x1ac21b87690702 0x1b452687e30682 0x1b604f82ff013e) (w 0x321c3f0840905fd 0x2d7204fc7e30702 0xef413080f98cc6 0xca4211841f0812))) (q (q (w 0x1fcc03683410896 0x12417b410f813e 0x198c347413d98fa 0x1fcc08787e11242) (w 0x248204fc7df013e 0x27e04f82ff0772 0x1ac49d83a30b01 0x43e04f8341085a)) (q (w 0xb042f984b70509 0x3cc130c4f511d2 0x1f8c03683410702 0x10d43b482ff021e) (w 0x333a079c3af013e 0x3cc03583a504c2 0x1b41a0809f05fe 0x3ce1ee88be813f)))) (q (q (q (w 0x3cc3ef800114bd 0x1a0c119410f813e 0x46a130c5cf079a 0x16a404740f781ee) (w 0x1fcc2fa861301ee 0x1e9c59e8c890f12 0xdbc3f187dd0702 0xef446283c306e2)) (q (w 0x107c1a0810f095a 0x1f8207bc06d0fda 0xca422580f70806 0x1b41a084ad077a) (w 0x3e43f940f7821e 0x46c04680fa821f 0x93c25084670f12 0x1fc43f18425131e))) (q (q (w 0xca41df8381083e 0x1b422783410896 0x112c211810f095a 0x3dc0368341095a) (w 0x43e2018409083e 0x1142142c42301f1 0x1fcc2fa828503d6 0x2cf43c484a108be)) (q (w 0xe043d3810f0fc2 0x1f8c07b8341083e 0xf9a07bc06d095a 0x98c2d0410f8552) (w 0x4740f7808d050b 0x107c3d387890236 0x23621a842500da 0x1fcc0b2c66302c9))))))) (q (q (q (q (q (q (w 0x10d43ef808d08ce 0x8341a083ad00d6 0x1b4201844e811b 0xe04250808d093a) (w 0xca4201844a811b 0x127404683bf03df 0x236204806d0682 0x23604684ad0fc5)) (q (w 0x23425681ef0779 0x23603683410812 0x2cf41b888e70f11 0x10ec21a87e300d6) (w 0x1f7c1a0841f0702 0x27c04687e10002 0x1f744018b7483df 0x1ac1da83a30e92))) (q (q (w 0x1f7c1a08381085a 0x27c04687e10002 0x231429d42f781ee 0x1f7c1a081ef05ee) (w 0x27c04687e10002 0x24ea0f7c06d0b3a 0x109408e42f7885a 0xa2c3318b7d00d6)) (q (w 0xbdc3f18b3d0f12 0x107c1c081ef0fda 0x1f8400087df0682 0x30420f7c09f011a) (w 0x25c42a385ab03f6 0x1fb44058a4b0e92 0x10b417b8769076a 0x6f464387e30876)))) (q (q (q (w 0x1fcc2fe898f122e 0x1f8400087df03de 0x27c07b87e7011a 0xe043f4806d0fe2) (w 0x57c49f406d8fde 0x27e2018756811b 0x8f207bca6f162d 0xac48641ef8cd2)) (q (w 0x15bc545880a83f7 0xbde2fb88f2847b 0x1d0217fc5650ded 0x17dc61e436f88ce) (w 0x197c17b43a38cbe 0xe961ea87ee85ef 0x12441d7c5f714c1 0xa41f243b58b16))) (q (q (w 0xf821ddc1510562 0x147c16b43bf8552 0x118c1c184a085af 0x1f742ce8a530787) (w 0x28021eac617074a 0x1bf434d82eb0196 0x119c01e826f0cea 0x128418683050052)) (q (w 0x2a742e783cd07ce 0x6e41ea83130a5a 0x1d5c1f68bc5098a 0xe943ee85111582) (w 0x90432343d58fde 0xf542e589288483 0xe943ee87e5125a 0xc3401e82ea87ab))))) (q (q (q (q (w 0x1c544c1441f860a 0x22444c782370c36 0x17dc45b44218bfa 0x108c0508aa68847) (w 0x132a212c6690bee 0x1844581442d836a 0x112e3318a888877 0x240a228c65b0ab9)) (q (w 0x182c32988f103e2 0x14b61c18b18898b 0x14ee0c280570251 0xc6018834b0595) (w 0x3202165c32506a5 0x22441208c5303be 0xc962fe8469082a 0x4e407a89b90f99))) (q (q (w 0x5a439a43538faa 0x17a607a87cc8abb 0x1dc2309c3db1231 0x208c3f0884512b6) (w 0x207c4ad876c8c4f 0xb4440e4629901a 0x256c3bf42d193aa 0x18c641887ef1112)) (q (w 0x1f7c3f780010fc1 0x20c401988428cb7 0xd2c1a282ca8d1f 0x1a02165c34f06a2) (w 0xec4a44351855e 0x2b544dc403b807a 0xd9237bc557018a 0x24c33e82310b9e)))) (q (q (q (w 0x31a430e47158c12 0x171c2a785cb0a22 0x1d1c10680968e6b 0x2c9418280570702) (w 0xbcc3d6807f055e 0x269454684f505a6 0x1f044db89a70b0a 0x4400d863b00fa)) (q (w 0x3d43e6813f002e 0x269a03fc28b0512 0x1d9e07a87cd0a46 0x237c3d388ad13c5) (w 0x4400d82710c76 0x4b41458787002e 0x13d44d38a3c8f0f 0x1e1c03f87b50002))) (q (q (w 0x4b407a87cd0c76 0x155c29281a280ff 0x3d43e6813f0272 0x144428289b6827f) (w 0xab446341a381ea 0x25f4363867d122e 0x1374117457d8afa 0x15f41f88217010e)) (q (w 0x2244304834908d2 0xd2610782db0a62 0x56c44783cf0af9 0x83c1a482750c82) (w 0xc121a4c53105b6 0xda41ad85510566 0x31b2159c5310e02 0x1cb436382b30626)))))) (q (q (q (q (q (w 0x19f448b85310d92 0x15f4448827b0d8e 0xf4429880c907e2 0x245c19b8bd887e3) (w 0xd6c0c8867689bb 0xf3c1e888e50566 0x1cb44c183fd07ee 0x1b1c36486c31822)) (q (w 0xace0ef89828323 0x36c08f457d9122 0x3d607a89b6823f 0x17a23c3ca450bd1) (w 0x141c46c449f893e 0x1ece3318b688f57 0x348221cc43919b1 0x14940f247bd8cca))) (q (q (w 0x1f3632f8cac83cb 0x17a2343c6690d0d 0x17bc688437386e6 0x202e3348b728fff) (w 0x299245fc6691329 0x14bc49348c5892e 0x1ae629886b8918f 0x220220bc5e9082d)) (q (w 0x14540c948818cd2 0x236628389808327 0xfaa27cc2af09f1 0x2dc36e43eb8be6) (w 0x152e28d854a8dbb 0x722095ca350255 0x146444241c98a36 0xf8c52381fa91cf)))) (q (q (q (w 0x2c4c56041fb87c2 0xf2418a8ab715f6 0x4c1508c7c862b 0x23a6515801d0032) (w 0x23c633086111685 0x2bec18a84c11581 0x2c2c48b44c18002 0x144c43141fb83f6)) (q (w 0x1f2647587c891e7 0x22f447485111531 0x23c449183a90766 0x198431d84f50b0a) (w 0x1eb245ec9990336 0x266400041a38346 0x23ac11d48e9881e 0x12144748585027a))) (q (q (w 0x68c27a803307da 0x103c45e86610c76 0x326c492423b8002 0x16145ae86550fea) (w 0x68e330863b0346 0x2662242c07f0ca9 0x445e823b0346 0x199425741a3881e)) (q (w 0x12be009855c8477 0x103c00081a305a1 0x2d7c63f85d08347 0x23a61688000917b) (w 0x902483c51d103d 0x11a639c831d08d2 0x246620787f50001 0x7ea491c51d0001))))) (q (q (q (q (w 0xc542fe8539195e 0xf2400089231042 0x103c0d188e90b3a 0x11a20d1c9190972) (w 0x241c00041fb975a 0x68e20780330346 0x96464281b91215 0x11a612a8916862b)) (q (w 0x257a474c033104d 0x299c0c049198bfa 0x167c1ad86b89247 0x260c250897d03be) (w 0x8dc118459f9122 0x148446b42398472 0x266a46bc5f9096e 0x17bc334855713b2))) (q (q (w 0xcc0048828924b 0x14de1ae8536924f 0x24ee1ad83591305 0xe6c0928461094d) (w 0x6f42a38a3e927f 0x252630f861b0472 0x256e18587c70611 0xfea4bcc48f18f1)) (q (w 0xd3c04c41998332 0x141c0af8638931b 0x265611f8bb48c73 0x21ba4d2c1a31111) (w 0x269e44480010a0e 0x14743f88473025d 0x9d44a288950082 0x13d41e4887b121e)))) (q (q (q (w 0x2154444845f0002 0x22344d384d9134a 0x5b4507800688e7 0x17d43ea866309da) (w 0x12406a8b590b0a 0x241c283886f096e 0x13d423988e711e6 0x16aa239c8890002)) (q (w 0x123c32941fd83fa 0xe401d47d58c22 0x242c40288e08077 0x23ce3318a8091cf) (w 0xf8c1e583cd0d95 0x354437490787ce 0x71a4a2c15702be 0xf3418e8b9b0d46))) (q (q (w 0x3212351c5cf0796 0x10824d2c54f18d2 0x3394252898f01d2 0x117c2be442188be) (w 0x48c59687ec8afb 0x18cc3b484550142 0x182c3d38c43098a 0x13161d287dd0cbe)) (q (w 0x1094528834d1359 0x10962fb87a70142 0xe8c3f2892d0d01 0x1e9c29f834d135a) (w 0x182c1d284030fbe 0x24b609184a88ed3 0xe543b488db0d9a 0x131421287ed0b02)))))))) (q (q (q (q (q (q (q (w 0x197c50c87dd0f12 0x10962fb87ef074a 0x1fb42d681950fd9 0x27e04f87ee832b) (w 0x13163f785b70fe1 0x1f9c26485f90e35 0x16060ab815f02e2 0x1be41ce8c6511f5)) (q (w 0x1a941af8703120a 0x151427c8179097a 0x2b041f687e90a86 0xb4c2c0804f0326) (w 0x1f8c4f383951826 0x1d5c3ee82af098a 0x1fc41d2852b0fde 0x1a04287859d0972))) (q (q (w 0xe943ee850f055e 0x100c3ef41938fe2 0x1fbc3f887570326 0x196c0ca89688327) (w 0x1504287859d07da 0x10243ee41958326 0x15042878351073b 0x100c3ef819306a3)) (q (w 0x1f7a0cac1950fc2 0xf7432d840306a2 0x8ca1a8c1930a1e 0x5bc3008ca90126) (w 0x27944af80890296 0x6542a0850f0fd2 0xd443ef84030fc2 0x2bec4fa41938326)))) (q (q (q (w 0x13ec3f341958a82 0x2a4a1a8c56f0b0a 0x311c0c144bd85aa 0x145466f814b0962) (w 0x131623288e48297 0x1cb418e855115f5 0x143e2f9828c89f7 0x52a295c0551591)) (q (w 0x52e295805505a6 0x129a0b2c63b02c9 0xcdc30d452b8706 0x19a438945438942) (w 0xc341c586a28a8b 0x5044df82a707c2 0x14745e58183035a 0xb2c03541ad82be))) (q (q (w 0x1d240388cdd011e 0x1e240db81ad00ae 0x1fbc3ef87e90f4e 0x17bc1d287dd07da) (w 0x119c046406b85fe 0x1f9c647806b04fa 0x202c2f285fb0c1a 0x7bc4718b210ffe)) (q (w 0x1e9c1ea85ef0aae 0x19a43ef81650fe6 0x30d405688dc80d7 0x57c4838c23152e) (w 0x15bc3f38a2114ea 0x7bc1e185bf0dee 0xf5403685ef0aae 0x19a43ee851d00d6))))) (q (q (q (q (w 0x1fcc3f487a7074a 0xfb43f787df02ca 0x1b649588c880d7 0x23655686a31251) (w 0xf402a8be907cd 0xaa426e83cd061a 0x147404683bf0716 0x26a454f89f3113e)) (q (w 0x187c30d81bd0fd2 0x6b63f785fd0fbe 0x23435180e90c79 0x6f444f8543094a) (w 0xf0c2fe861f0c36 0xaa407683e681d3 0x3a422c808d0f9e 0x1fa41ce83c3035a))) (q (q (w 0x6f444f83ed0b3a 0x1fcc2fe861f0c36 0x1fc43ef87e302ca 0xa62035c7e300d6) (w 0x17f429c8be30982 0xf2422f85070a3a 0x1f843ab865b08e6 0x1fa40b287f300d6)) (q (w 0x16743f787df0fc6 0x172c57a84e280d7 0xf340e3408d878e 0x13c48040e98b9e) (w 0x241c15482b102ba 0x20fa0b2c7e907ce 0x1adc33b815d009e 0x9d410b8242835b)))) (q (q (q (w 0x39c0d6854b0c0a 0x59407680ad0166 0x1fa41e184a108b2 0x2fda073c3950326) (w 0x1c0c09481ad8552 0x15405c42178d5e 0xefc15483cd13ce 0xac448481868487)) (q (w 0x2fdc02b8201165e 0x90c36086ab0252 0x118c10b86950d6e 0x64c3f4846708b2) (w 0x39e1ca84a101ce 0x39c250846302c9 0x1fbc49081930fbe 0x1ac3f687e3072a))) (q (q (w 0x1ac3f683950952 0x32ac3ec40e78fc6 0x245c2a4898304f6 0x1fc44e682c50bfa) (w 0x39c3ee83a5047a 0x64c3f2865b0fd2 0x1f8c03587ed1242 0xb40c340e78fde)) (q (w 0x1ac429d4165804e 0x44c12f81f90db2 0x8e210bc7e915ba 0x5740ac8113186a) (w 0x2d3415880ed042e 0x1fa4560845b156e 0x8f61ca84a10952 0x42c09188a71291)))))) (q (q (q (q (q (w 0x12a43f489630676 0x180435f42438942 0x85c094861f0d5a 0x85e1ca84a90fd2) (w 0x19f41e680ad07c5 0x5d410b8a4b0d8e 0x8040fc830b009e 0x67c1ae84650562)) (q (w 0x1fa411e82430116 0x1fbc1ca84a10002 0x5d62a489ba8117 0x1092045c3950116) (w 0x185404542178bde 0x1fcc1ce82170fe2 0x64c32d87e501ce 0x1f7c03587ed1242))) (q (q (w 0x160a035c7ef0fc6 0x1bbc39b80eb05b6 0x117422b8c370e02 0x16b42d281d50942) (w 0x22e1ca83dd0fd2 0xec02a815b0095 0xb5425e845d01d6 0x30740ef82348077)) (q (w 0x21c12a81f902b2 0x3ac1f78bd507ea 0x2c7c22b8c370dde 0xf743f4808b0076) (w 0xab438a404b872a 0x3bc363882d067a 0x180409581f90d86 0x186c31185ad08c2)))) (q (q (q (w 0x12c2a384a90942 0x12e3f4839502ea 0x1f9c401856f11b1 0x1ecc145813d0caa) (w 0x1fbc22a84610f12 0x200a045c6630fc2 0x4f2073c2d318fa 0x1e243f380eb8f66)) (q (w 0xff42e580c7143a 0x1fb404580e707ee 0x1f843f982fb0096 0x23ca025c7e50806) (w 0x1e9c63e88eb061e 0x12c460408b8a4a 0x93c30f404b87ba 0x319c2fd8663145e))) (q (q (w 0x1f744a986630516 0x9cc39a868281cf 0x2e9c5c883f902b6 0x39c3c480c708c2) (w 0x32ec3f385f50296 0x1fb407987dd06a2 0x100c3f0804b0326 0x1f8c3f7806b0fd2)) (q (w 0x5d45cd404b8fe6 0xea073c3950aee 0x172c1fe83f1134a 0x23fc61882d50706) (w 0x3cc3ee80e718f6 0x10844488c6f0a86 0x1f8422f857d17ca 0x1fa402584030bfa))))) (q (q (q (q (w 0xee03583dd0fc6 0x141c3f3808b0fe5 0x16d428e87dd1242 0x1fbc04f87f10076) (w 0x1f74160855b00d6 0x248428e85b50fce 0x27c3f8803b0a0e 0x95201dc7ef00d6)) (q (w 0xa2c462404b88b2 0x22e205803a80d7 0x1f7c0d184070fc1 0xee01d87ef0116) (w 0x11a045c3290875 0xd6c5cd404786ee 0x200444d864304ae 0xf9c2e383cb066a))) (q (q (w 0x27e25080b51236 0xd141de836d0029 0x560378097011e 0x20da047c1591245) (w 0x8ac0f240e7881e 0x147c36740ef9472 0x3ce2fa8585096e 0x2eca095c1311075)) (q (w 0x3e4145862b19e2 0x4c43e6858511d6 0x148c3e441938c16 0x10f455d41d58772) (w 0x18443294217885e 0x1b244ca422b8bea 0x23a211ec23f0c7e 0x1b9c556423f8012)))) (q (q (q (w 0x2244322836311ca 0x95614382628487 0xab644d8b491735 0x16a410481b7023d) (w 0xac62488a10823f 0xa62160c21912c9 0x20ca14cc45f0a72 0x22a165c84508e6)) (q (w 0x1a9c1f3408b8916 0x176c2ea8bea85ff 0x17ac0d388b0861f 0x32bc2a8433d8792) (w 0x2edc19e87290c36 0xd4610885fd08be 0x31c4ef808f1481 0x21f462e854f0466))) (q (q (w 0x8440a4815f09fa 0xe0e4be86b886ef 0xc5444885431735 0xcc417439d8bfa) (w 0x94c52443a58012 0xf5619c8b108773 0x2edc19786230986 0x25542e380b707c2)) (q (w 0x20ba1f8c2110c3e 0x221440d83f1081a 0x19f40d882328843 0x2bc05b86c70d06) (w 0x144c0a487a5011e 0x69c47041b18422 0x75c0ae81730d86 0x109610888ab0466))))))) (q (q (q (q (q (q (w 0xa2c4bc8b5915f1 0x109444384b7135e 0x41a884f50f56 0x6c442f84091082) (w 0x96412988731036 0x2214210825b0efa 0xd46441858f105e 0xf9c01684c31621)) (q (w 0x5fa212c8e1126a 0x244411981d30072 0xaec375867b02c6 0x2bc108887313fa) (w 0x1024420442f816e 0x10bc1f083c90877 0x87c0d884251036 0x20bc1a88333084a))) (q (q (w 0x108412982590b1e 0x6c64418873110a 0x220c0d883a50875 0xec40d87cb1036) (w 0xd463e783a08363 0x46608e837b0231 0x228a10ac2151811 0x68c41a44218416)) (q (w 0x68c3b7442f908e 0x148c4d5443b8ee2 0x16fc2ac8526887b 0xf2c556445b8b82) (w 0x5241f183e7125e 0x24d430f8679037a 0x41c55844658bfa 0x314c25285430b3e)))) (q (q (q (w 0x6f42fe84671122 0x328447244bd922e 0x32140dc822689fb 0x98c4cb422784b2) (w 0x20ea293c2071192 0x268c41b453b924e 0x8fe11f88388a93 0x5a223ec47d0455)) (q (w 0x12922adc93d129e 0xcc3b8458188ae 0x172c1f2458f8ede 0x2e4a2cfc2af0c0e) (w 0x3ea2dac4370892 0x115c67c45958b2a 0x13f64b084fc8b6f 0x8c4117803f14a9))) (q (q (w 0x2e8448345db8422 0x8d22f5cb550e12 0x2d8211ac2310582 0xb4c18342c18b22) (w 0x23c5148066860f 0x18ba033c1490422 0x18ae110860784b2 0x18be05780b70c0d)) (q (w 0x18f60198045104d 0x12ba321c01319a1 0x271c21884af8032 0x742574431887e) (w 0xe3e1c7831c895f 0x196e2c884911205 0x8c411a85cd19bd 0x1a562a08b2e8d03))))) (q (q (q (q (w 0x190a357cbfd0eb5 0x112425746438032 0x110c2574437886e 0x18ac11944338866) (w 0x117425044438422 0x8345c04449870e 0xa2c24a86728c57 0xcec08588aa8ce7)) (q (w 0xe54085c4a10952 0x8cc108803a8d83 0x1b3e4648a568d9b 0x1c7236cc49719ad) (w 0x12f44c747138baa 0x24ec55888e4897b 0x150c0de827f020e 0x224430f84a50942))) (q (q (w 0x119c13b85fd122e 0x9fe2918b7e820f 0xea38ac2530075 0x130c1f3471b9222) (w 0x24ec23184a08e3b 0x11bc13d84688e6b 0x10544c189cd058a 0x187c5578916858b)) (q (w 0x118c22c85fd09ba 0x11a624a8a04882b 0x276239bc45d0a55 0x293c2d547498baa) (w 0x2441545798af2 0x1b6c352475790f6 0x4c44a1882f0ade 0x17d43d881bb0cbe)))) (q (q (q (w 0x209c06386808ed3 0xa2c61981ab0f1e 0x1a063d88271025a 0x209c2e582fd1239) (w 0xec1fc83fd0b4a 0x18d4063853f0ac6 0x11f421c878f095e 0x15bc22a854912ee)) (q (w 0x31444f58769105e 0x17d434081311286 0xfb432f81bb0c16 0x243d886170eae) (w 0x1a0643a82fd8002 0x12ec68188e714ed 0x31bc01d8bbb025e 0x1a0422f88d302b6))) (q (q (w 0xbf441a86170eae 0x1d1217ec0010012 0x303c01d44bb8cd2 0x1d162448b528d03) (w 0xcc17e840f1019 0x103c65d880c8ed3 0x32c445a87691052 0xfb42ce86170b1e)) (q (w 0x103c2a447698066 0xe34186478987da 0x7640f047a7925e 0x210c14a888a83b3) (w 0x2fc0a3860683c3 0x22ac488880111c2 0x14641008186852b 0x1f26079883a8f57)))))) (q (q (q (q (q (w 0x210428b81f91939 0x20e4472892502c6 0x20f448382af0552 0xf2c1f382a70282) (w 0x93c12888cf07c6 0x2d433c82e5036a 0x85c21d83550076 0x58e411849d0882)) (q (w 0x132a073c49d01cd 0x8fc28882af182e 0x39c01d880f1046 0x58c33586350a7e) (w 0x1d441d5816a842f 0x183c3f581a9122a 0x210431985170c1a 0x85c47185ef0aca))) (q (q (w 0x18d4073880f0f6a 0x85a073c1630cd6 0x19ac31a80e70ac6 0xb9421d40e782c6) (w 0xec073824f04da 0x259c27e40e79046 0x17f42a08c2f15f6 0x5ae5a6824282c7)) (q (w 0x58e2858b1502c5 0xec488862f08c9 0x20f4322889106c6 0x39c16585fd0c3e) (w 0x1b414e42179046 0x3fa036c7b50cda 0x121c23f8abb087e 0x84431380db00da)))) (q (q (q (w 0x19b414e88c90f22 0x9c413e803b0f6a 0x187c1278841042e 0x1b607382cb0bfa) (w 0x69c10bc0390465 0x2eea121c2110c5e 0x9c15d83cd009e 0x90c1f383e311c2)) (q (w 0xc2a121c5fd0c3e 0x1a8c1d5c93b0a6e 0x87c1f383e30576 0x18bc0c1443b828e) (w 0x90c21d843f91c2 0x19ec36186eb0076 0x20f413e827b04ea 0x14642fe861f037a))) (q (q (w 0x245c03685471232 0x90e07382cb1046 0x2444129862f02d5 0xec44881bd0bfa) (w 0x1b448c85470486 0x20f42fe861f122e 0x1b641180e70596 0x5ae07387150595)) (q (w 0x18bc14a80e907c5 0x208c07382cb0076 0x20f40ac86c70cfe 0x3a638d816b037a) (w 0x224117862f0075 0xb2c41e80e9126a 0x1a0a074c82301ce 0x2bc5db816b9492))))) (q (q (q (q (w 0x8444888801016e 0xb2c41e80e90076 0x8ca074c82301ce 0x2dc0578bb702d6) (w 0x20f401d82111002 0x5ae41180e70596 0x23840a3826107c5 0x20f401d82590c5e)) (q (w 0x8dc41180e70596 0x5ae36680e902d6 0x32c13982790d8d 0x36006867d0d3e) (w 0x2b64450826318bd 0x122447a865516a6 0x1ed401b80c30f22 0x28c1f142438cca))) (q (q (w 0x208c01d816b015e 0x28c662800c8147 0xec3138bb70486 0x3a4138816b0452) (w 0x208c41e806d085e 0x11da036c0e70596 0x1edc26840a3969a 0x16ac18585d702ae)) (q (w 0x61415381410a7e 0x1eac4ed8399122a 0x167410080571316 0xc2a073c51705f6) (w 0x12fa074c185130e 0x12ba0b5c263052e 0x2eea114c435088a 0xcc3c8424384ea)))) (q (q (q (w 0xcc41d443b8f1e 0x327433e44419062 0xf141fe44778d06 0x173450e43c59722) (w 0x203416d847f845e 0x1e2225fc15f0a0e 0x203227ec831093a 0x13f641884fd0a3a)) (q (w 0x208c27e82fd1195 0x13f64188829093a 0x2732285c25b065d 0x156441345119736) (w 0x844127816b13be 0x1dbc01d8acf076e 0x129409281230e9e 0x20945c986630f62))) (q (q (w 0x1204573848b0922 0x1ec421188df08aa 0x193a0b5c835105e 0x145e2fb86110916) (w 0x1092239c03308e5 0x15962fe83e7125e 0x109649a8a030849 0x321c9c1270725)) (q (w 0xf34119822f01ee 0x57c23f40f78b9e 0x173e28a84f888ff 0x6743ae89ff1461) (w 0x57406182328c1f 0x156429284cc8c4f 0xce43514633857e 0x210231ac3e307ce))))))))) (q (q (q (q (q (q (q (q (w 0x11c233fc51d122a 0x1b36038869f886e 0x3da025c5790095 0x1f2442040f78b96) (w 0x15e628c85070f86 0x305c14a8c331089 0x1e4413887b5107a 0x244214ac8e10516)) (q (w 0x16ac0edc1db03be 0x279a38ac51903f2 0x305c3dd4789857a 0x55c47580d514ae) (w 0x1ed462e822f1076 0x147c57888388f57 0x295c55d824f12de 0x112c4758585091e))) (q (q (w 0x1ecc14586630f6a 0x203c52e845a8f6f 0x123c2b78abb01de 0xe402086f51302) (w 0x2a5c04e8143001a 0x93c14b88010442 0x1eac3d98663107a 0x20e40af89470422)) (q (w 0x1edc41d85070fae 0x1dc222dc8430076 0x27455d8b7712f2 0x504407800d1472) (w 0x2edc02b8051009a 0x7d44228bcb0302 0x62c52b8a130ea2 0x251c3eb883908b6)))) (q (q (q (w 0x20ec0af85070f56 0x210c3d9883d0f6e 0x62e01d82110516 0x88454b81430019) (w 0x3222dc2111002 0x2f2c3a88bb700a2 0x284c0fa820d108a 0x20e422d824f053a)) (q (w 0x251c31387d7017e 0x20f40af850718ba 0x343a3d5c2110cc6 0x88430e8c170a7e) (w 0x21142ea85fb049e 0x16140988c67053a 0x1ed43d5883b11d6 0x203a30ec2110cc6))) (q (q (w 0x148c1c084f3060e 0x13242dd85bf0962 0x8c52d802b0a7e 0x12ec0368192860f) (w 0x181c67e884507ba 0x64e33187b5107a 0x239c0c985f5060d 0x20e460b8af11852)) (q (w 0x55c0ac858501e6 0x8c4117883b017e 0xa242bc8c5d0c4e 0x1874138807f0526) (w 0x198c41e803b0422 0x2104421818b0f22 0x13540e5803481e7 0x7e435a403582a6))))) (q (q (q (q (w 0x64e3fe879e8317 0x190a0e5c39b18c1 0x2afa183c3d907ae 0x117c20d43d78bbe) (w 0x15e601e826e8837 0x27ca30ec5f31681 0x2ab433d8ae30566 0x15441e187250e56)) (q (w 0x190e61788e48567 0x2c1213bc46704ed 0x6f415946b5888a 0x187c48b8543046e) (w 0x2392159c5fd1122 0x1b6c2d647ab956e 0x1ede1ca8cee8db7 0xc12065c09d0195))) (q (q (w 0x2fa23ddc2a90716 0x3b4011867d18b2 0x2f8c2d7830d079a 0x241c55682a90716) (w 0x105448b82df037a 0x141422c84630c3e 0x2a5426747c38bfa 0xfc45544cf899a)) (q (w 0xd1c2ca403f9222 0x31d2227c44f0062 0x107c1e6803d016e 0xefc3dd83e713ce) (w 0x241a01ec3950552 0x6f421643bf834e 0x165662484f8885b 0x154e2a981a70e51)))) (q (q (q (w 0x1b2394c51d1939 0xcc42183dd0066 0x1f2e62e803a8f93 0x1154243899f0875) (w 0x10bc320888e890f 0x236450e86f50b96 0xb6c2828487097e 0x1f24036880d09fa)) (q (w 0x102c207866b080e 0x121c203868e890f 0x100440744878816 0x203a200c81d0012) (w 0x10044068033080e 0x12fe28e8401881e 0x2202168c40f05a1 0x1dae27a876b16de))) (q (q (w 0x1dac28a863d1071 0x100425f840705a2 0x20c2168c487081e 0x33cc1f544018066) (w 0x11433385e70c1a 0x210c01984390802 0x1162038487081e 0xfae40b862d10b5)) (q (w 0x30ac4738243085d 0x9c406080c9116a 0x18e4033856f03be 0x203416d88d908fe) (w 0x1da421c84fd1056 0x185c20387c900da 0xb44243840f0cd6 0x11620580450b3a)))))) (q (q (q (q (q (w 0x1f24200c40b1061 0x19bc41a44bf880e 0x26043e9899d047e 0x203427e82fd05b6) (w 0x12fc20588231056 0x10e402282d1081e 0xb4624384070f92 0x31c41a87450f1d)) (q (w 0x88450087d300f6 0x19ac40080ab0162 0x17a426d824f0422 0x13f44158045105e) (w 0x208c168826d0b1e 0xec20584070f92 0xb461e88bc6808b 0x244221cc2731159))) (q (q (w 0x11ca243c27b13ae 0x174c07344bf98b6 0x11bc1b341c98392 0x15e21b3c93b0af6) (w 0x13f618683050046 0x15e613d831512fd 0x18b641a8033108d 0x1132227c44f0205)) (q (w 0x242a194c31f0652 0x10c39446398286 0x2fdc4f3895b0406 0x1034407851d009e) (w 0x2c441182bd0ce2 0x1bc411180b50156 0x1cb439582130da2 0x18e42aa88c70e4a)))) (q (q (q (w 0x210c30b826d0ee2 0x10e02288370972 0x12e430b8275118d 0x14fc0218a51108e) (w 0x203a021c6390bde 0xe4419c8039061a 0x208c021845b081a 0x57c62e82330156)) (q (w 0x14ec108880105ca 0x9b40dd81cf0ee2 0x14fc528824f09b6 0x20dc2f787b5107a) (w 0x10e02280f30a32 0x189c37a84970f21 0x208c22d80410866 0x57c62e82330156))) (q (q (w 0x20f4108880105ca 0x3cc28c859d0cbe 0x14ec1368771049e 0x19520e7c7b50376) (w 0xe542d2856f1662 0x2002101c40d101e 0x14fc1014433849e 0x10cc05a8823115e)) (q (w 0x9b40968771039e 0x20dc32f87b504d6 0x73e0798519008a 0x103440783950db5) (w 0x3cc32f87b51866 0x294429f8045106e 0x189c3c842038be2 0x6fc04788e7145e))))) (q (q (q (q (w 0x20f41018569182e 0xd345a287710cbe 0x17c4461821114a2 0x3cc28c859d039e) (w 0x14ec34184e0837f 0x113432a822b0ade 0x2944461834d1476 0x305c12885ef1866)) (q (w 0x19742e583cd028e 0x1dc41f186910cf2 0x73c32f87b5107a 0x146402281bf1046) (w 0x2b7436b420381e6 0x17d429d857502be 0x10dc1f18c510b96 0x8fc0a185ef1186))) (q (q (w 0x1e9440088e1052a 0x167432f8617107a 0x14640df8823039e 0x80e10180e501e6) (w 0x57c1ca82171835 0x14ec2d68bcb165e 0x314414e85f503ea 0x197c3da8c330086)) (q (w 0x146402281cf106e 0x84405780b701e6 0x10e0df88230406 0x12944a881250ea1) (w 0x11541b6837b0bb6 0x193c138807f0526 0x14ec2fa859118a2 0x10dc02188390fae)))) (q (q (q (w 0x167441b865f0c16 0x2d43b880f3008a 0xb9c0df88230406 0x208c10180b50ee2) (w 0x3cc2ce81cf037e 0x1a5441340438cbe 0x1a8a0dfc74f1386 0x1aba0e7c4bd0e6a)) (q (w 0xabc5fb4203843a 0xa40bf42178a2a 0x8ae50a8806843b 0x1c7c39185130001) (w 0xa5622f889084d7 0x7861f681a303c1 0x264a173c7671479 0x21a6c6230892))) (q (q (w 0x1034408437b8a32 0x138c2e2861e8867 0x212222dc15f05b6 0x80407389db0a82) (w 0x138e27f8000892f 0x1c2228ac25b0c45 0x96c28e808708b6 0x1f1c1f989fa810f)) (q (w 0x1c543758947070a 0x52400286710c0e 0xf441088a29028e 0xc2222dc253079e) (w 0x15401587a70a1a 0x23840478cfd0d8e 0xf3c03a825308b6 0x28a428e85c707a2))))))) (q (q (q (q (q (q (w 0x1c0222dc211176e 0xb541c685d10bfe 0xc24186846b0e12 0x15454b802b02be) (w 0x1c041c689c088d7 0xe362fe85ff0c32 0xe342e8895f0e11 0x56c1fd8bc706ba)) (q (w 0x1ce423586770126 0x323436186c70d92 0x1474470808f1216 0xe361088bb71452) (w 0x17442fe897515d5 0x2f5c383873902de 0x84400286c30d92 0x612235c149028e))) (q (q (w 0x1c540ac81f90602 0x147416d83b908d6 0x143622d8211176e 0x3214650821f025d) (w 0x31f414688570a7e 0x213416982db1096 0x4be0a488490282 0x112c33186f51095)) (q (w 0x2444138824310ae 0x19c4375895b02e2 0xfdc1fd84550182 0x52442485f3025e) (w 0x1474412884d028e 0x24a146c2111452 0xfde0af8a01152e 0x4f4475836b0b81)))) (q (q (q (w 0x147c3318c7d0b0a 0x13740c88916827b 0x1e4a0c8c84d10ae 0xa7452b8271115a) (w 0x15563dc88eb0cc6 0x1c242b4c54d0f51 0x7ec1f7892f0ba2 0x6442fe82d50482)) (q (w 0xfdc425855510ae 0x1b2412786c30e72 0x2384047890b191a 0x2edc28e859d109a) (w 0x4f442b41918422 0x212c0b889110486 0x4bc3758a1d12b6 0x172c1e885f30ce2))) (q (q (w 0x51c0a4828d1092 0x44128a290322 0x8443dc884d07da 0x307a097c51d05f6) (w 0x64616b851f12de 0x2ec3c980bf1395 0x96c33d8693145e 0x5244268c8d09f2)) (q (w 0x2bc412782111852 0x12ec1a085be8177 0xed403f8c1f0ace 0x23ac42985f71656) (w 0x161433185170f72 0x23c5db80ba83f7 0x214c28e82110296 0x179407c40bb8292))))) (q (q (q (q (w 0xffa0a5c49111fa 0x161424882f3114a 0xea146c6630bea 0x7ec42a85f50176) (w 0x204447581911092 0x145c1468c1f09da 0x2ee3dc85850cc6 0x1e4c13888ad0075)) (q (w 0x64605d88370516 0x25bc4798b7d183d 0x194430887b911d6 0x198c2c285f50322) (w 0x7ee0638b908323 0x152442a812f0075 0x20dc0c885231022 0x1f6a0c8c8530176))) (q (q (w 0x144c146c2af0b2a 0x124c2468c1e85ab 0x13e62af8b6c87ef 0x28da291c27b0dcd) (w 0xa41d345558a8e 0x15d63058a228acf 0x241a2cac7490c6d 0x16d230cc5db007e)) (q (w 0xb5439045b5888e 0x1e6439d840905ab 0x1e6439d86c50e3e 0x18f62f788d48c73) (w 0xa7c2ae843d1479 0x1c8c0d187d08c9f 0xa7c203873b0816 0xb3e32782ce8ccf)))) (q (q (q (w 0xb3e167826b100d 0x289412787db0075 0x139a327c2a70cd2 0x93c32787270206) (w 0xd5c1a3834b13be 0x10f41088807059a 0xa7c2ae8a3d0076 0x1ad43a343478e3e)) (q (w 0x93c39082cd17ee 0x1cfc3ed825b003e 0xa9c38f85130cce 0x201c00487270076) (w 0xc92166c2cf068e 0xbec17382990a72 0x6f42a685cb059a 0x1c9c3ed87a90992))) (q (q (w 0x201c28981490012 0x1c640b4807d0076 0x199c39f829f054e 0xb361a382cf0e3e) (w 0xa7c24f851d0e41 0xb3e14f87d1059a 0x1f043d6877b0879 0x1c8c40385070a3a)) (q (w 0x157414f82a7059e 0xb9e1a98a3c859f 0x113a1a3c29f059a 0x7c51e83310062) (w 0xec49c824f04b6 0xa9c39183470c2e 0xb3440382cf0cce 0x1074287401f853e)))))) (q (q (q (q (q (w 0x12e403e8a3d01ea 0xb3400f8a950aba 0xb3414f82e7053e 0x201c20187ae803f) (w 0xb5214fc7270f62 0xec51e8807087a 0x157400f87870e3e 0xa7e393829f08e6)) (q (w 0x278a166c6390e4d 0xb3e39388070012 0x17ec2a281a11535 0x157433484f90bba) (w 0x1c9c19682cf0fd6 0x67414f83270642 0x325c0aa8a130e66 0x15742f7855709aa))) (q (q (w 0xb34393801f054a 0x4ee2fb813a833b 0xc84196819d0ff5 0x1d5a0cec29f064e) (w 0x6c14f42cd88e6 0xb3e29d8440853f 0x1a1a16ac48307ed 0x17dc045413f827e)) (q (w 0x8f629a823c8117 0x18aa173c5f50cb5 0x32bc2394331876e 0xd2e2f786f6868f) (w 0x11a21a9c60b0745 0x14bc55a43578bee 0x62e281818a8747 0x23fa1fbc4c108e5)))) (q (q (q (w 0x14bc556441d8a62 0xb861708366887b 0xd22002c1470009 0xc6419243498a0a) (w 0xd9e2ce8914864b 0xea0e4c59d0391 0x444252419d833a 0x31744a384418212)) (q (w 0x307c01d846982be 0xcb4190878b080e 0x157428f873d064e 0xacc68187c28907) (w 0x101c09d8c1f0e66 0xa840ce81690e32 0xc9c19683210546 0x1c8c4038721093f))) (q (q (w 0x1cf424184b90076 0x100c2ae85250a3e 0x1b1424f803a8907 0x2f4a24fc78b0972) (w 0x130624182a1054a 0x139e30d81bd0745 0x150c637861f03be 0x115416a89831122)) (q (w 0x150c27344f98bfa 0x77c2028c1f0c3e 0x5a44c1889118de 0x17f4193832d0642) (w 0x174c04644e7833a 0x14fc21e84cd17c6 0x323c22c861b037a 0x139c2fe84b90c3e))))) (q (q (q (q (w 0x5a4152815f09f2 0x130439e84b9033a 0x7c2418405183e 0x1c8c1908327065a) (w 0x4ec3994405881a 0x1cf424f8721080a 0x1e2c15182a10982 0x235c2fc81ec8277)) (q (w 0x147428387210e7a 0x120c15082a50276 0x11a460f413b900e 0xc9c1968321080e) (w 0x260a09dc03b0276 0x13a4399856f0342 0x174c09d873d18fa 0x157400f82a5038a))) (q (q (w 0x4ee24182a1033a 0x1cf20d0c5f51635 0xa9415081a10a0e 0x1f4c38f41ed8aba) (w 0x7b4000873b0276 0x68439e87190076 0xc8c2ae82a50542 0x17140ed89bc8343)) (q (w 0x236462e8469176e 0x84428282db143a 0xa8e1cb830a83db 0x1c82191cae30481) (w 0x672193c51d081a 0x117c59f42b7856e 0x147c39e871903da 0xa9400f85f3038a)))) (q (q (q (w 0x6742ae840d0e42 0x102c39f41c593c6 0x1f5c38f41c5838a 0x7a40b64405838a) (w 0x23ac279829d03d3 0x1ccc59186630bea 0xc8415082a50aba 0xf0c20e42a1865a)) (q (w 0x2f9419289e50a9a 0xdcc24242a58afa 0x198c2fa85850336 0x1c8415287330542) (w 0x964202873d081a 0x102c39f82b7049e 0x15740ce81690e32 0x5244f183ed064e))) (q (q (w 0x66e01d81c50e3e 0x68639980f50341 0x110c36180930e75 0x340c05b80af0276) (w 0x13442b281390282 0x245c12c82530a7e 0x147439081a1131e 0x5a438c84f50a0e)) (q (w 0x1c8c38f803b003e 0x245a0b4c19d0336 0x28f407a851f164e 0x1cec09d813900fa) (w 0x7c2ae81690002 0x1c7c0cd8723033a 0x1f601c800c803f 0x10fc31784431222)))))))) (q (q (q (q (q (q (w 0x2bc4f2832f037a 0x5241358679016e 0x1c6400f84b90a26 0xec0cd8723033a) (w 0xbf429d401f900e 0x9344f340f587da 0x18341368ac48273 0x5a60a485ce8277)) (q (w 0x4842f3804707fd 0x11e2fb849514d2 0x20320cdc02f02a9 0x93c07f419d8012) (w 0x79c13387c48343 0x250c628829d086e 0x79e13881c584da 0x7a133c49319ad))) (q (q (w 0x48406c80db16f6 0x154408426b823a 0x90c206867d0306 0x83c62e8bd70af2) (w 0x4412803b02be 0x214c2a48855109a 0xa86429850707da 0x17f4152c2530c3d)) (q (w 0x1c2422d85d0856f 0x214415b86c91756 0xc54150884d025e 0x21542fe84870422) (w 0x12e41f688530a92 0xec412840d1022 0x2d5415b832a825f 0xf2401d8315090e)))) (q (q (q (w 0x17f442684b9025e 0xfb42a488550542 0x3044120412f90a6 0x1ce42fe854d0a82) (w 0x2124426861b0d92 0x17f42438315025e 0x214c2a488550542 0x53c53c42a187da)) (q (w 0xff4049851313e2 0x14e423785370b96 0x212442686c30542 0x121c1088315025e) (w 0x214c2a488550bfa 0x21542fe82a507da 0xec42983ed0a92 0x53e2898912825f))) (q (q (w 0x27ec36c841319e5 0x135413c8bd70f26 0xc0c18087530282 0x1ca402b83850302) (w 0x17cc25b8811030a 0x14fc2a08849081a 0x64442885a70b56 0xfb42a48855109a)) (q (w 0x74c138812f10ae 0x441281df03ae 0x10ca150c85309ea 0x214c00088251362) (w 0x75c27a82a11096 0x14144d842a183be 0x212c429840d1022 0xa940f18824854b))))) (q (q (q (q (w 0x77c0eb88531096 0x21441bd885283c7 0x4bc42b81e30322 0x50429f861c854b) (w 0x53c0c085a71092 0x214415288250a32 0x77c15081e30322 0x215c42981d303ae)) (q (w 0xec680803b025e 0xb401588e0829f 0x78e35f879a83bf 0x5362a0814d1942) (w 0xa864738a4b0009 0x159c152c45b0719 0x215442688cb0542 0xdec0a783ed0a92))) (q (q (w 0x30410888531452 0x200412980048543 0x30415082b791c2 0x152442a814f109a) (w 0x644428803b07da 0xa86429812f10ae 0x239c20682a51021 0xfb42a48855109a)) (q (w 0x20941088a29029e 0x33f217ec85306f6 0xbf40a380051496 0xfb42a48855109a) (w 0xdec1088a29029e 0x143421942fd90a6 0xfb42a48855109a 0xc06429837b104a)))) (q (q (q (w 0xc04646838d0ec9 0x56c1e883fb06ba 0x53c42682fd0156 0x152442a8bb71452) (w 0xbf610883ed10a6 0x56c1e8819f08d5 0x200415b816f04a6 0xa844a382fd11c2)) (q (w 0x21341088519176e 0x215426c803b029e 0x214442983ed0a92 0xa8609788570322) (w 0xfe217ec25319d1 0x21a180c3fb06ba 0xb6c1378a1d0b96 0x20440a380050ace))) (q (q (w 0x2904206890b1002 0x1f5c06380c1176e 0x21341088c5d1452 0x4412814f025e) (w 0xa84425803b0a0e 0x214c1f6854910aa 0xa84425803b1032 0x215c05d884a810f)) (q (w 0x21c41b40bb90a2 0x4be25b863c810f 0xd4c2ba848b183d 0x1ee40dd82e70bde) (w 0xa864d188ce829f 0x1dcc190c4370f89 0x212415783e7016a 0xc9e2018824864b)))))) (q (q (q (w 0x1ee40dd82e7064a 0xdd20a7c549029e 0xde41ff432586d6 0x60c0268a588657) (w 0x2ac3418913065b 0x23c12b825111ce 0x2d6c57881491852 0x17dc050432f8422)) (q (w 0xdae2fb897a86bb 0x340a38a9711c1 0x57c62e8bb706e7 0xdd605f80c30422) (w 0x1ee4426836b0f26 0xde61f681911096 0xde43b98b4f064d 0xec0c8884b1032))) (q (q (w 0xd74509432790aa 0x4400b829e86bb 0xde60a487be853f 0x1040a180bf0019) (w 0x7d44c0805b0302 0x57c2dc85c30ade 0x317442c405b98ba 0x156419f84d4871b)) (w 0x1bd422a8b3e867f 0x40585b6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(2,32039744214494417124630546),(3,1135026966690889852),(4,139102516093015),(5,140204712960173),(6,262469282558110257122470051844),(9,119860593524869),(10,594278926082371301625245606023),(12,119860593524871),(14,119860593524883),(15,9798992004),(24,116561655931021),(25,16979255381),(26,9003042556542897725573),(29,52),(30,18777455063629804117056425609992413237),(31,4161183751),(33,9408979005953461108789),(34,2072801),(35,77077876473534115690823839),(36,1148550411634647175),(37,172884214058004657791356654391719614857274),(45,2854823456830563456493512784545885944818163716),(46,47834259169287),(51,3911178173518847582237),(52,66498520984134821317156984),(53,140202162643103),(54,1013427578130604118),(58,3099323249499784232966),(59,609136323133382041685091147919),(61,2576145826152864600228150277980164),(62,262469282558110257122470076420),(63,140200551743609),(65,468400752075923463),(67,15034138720),(68,8389492787),(69,9445881515601102069975),(70,74357129228999522687541286),(71,57177960472612),(73,218258896773124),(74,4685981958111276752969),(79,38387305919408949327994909),(80,9408979023553701060770),(81,2150173131189781296628164590813204),(82,47830500802579),(83,1466523),(84,116010960257179),(93,8265109688218513358944),(94,1080922741421121609),(98,9003096605238333579460),(101,10256777031044682653702),(103,36874525164759746403885085),(104,1148557009174118559),(106,1148550411634647206),(107,139652271947848),(113,117108592148510),(115,9076829475107804618769),(116,4990062091780815244786373967085576),(117,77077913371533560258298015),(119,77380144817416823284498470),(121,140202094755926),(122,9334597494033395408969),(123,2150192940648261501944567957864452),(124,1148555360108077278),(126,8191345249716175872154),(128,8744747586222053105818),(131,4686036002956273950751),(133,53331683090463),(135,46734412161044),(137,32038784983802034472189980),(140,113812205461658),(143,67101913865684573723173006),(149,77078356138419077612617814),(150,140200551743650),(151,9335137995816191992004),(152,1148557009375518910),(153,139104395829405),(154,125358620573768),(155,4464607521177263185969),(156,8275502924174410412610116238311432),(157,1153060609204117661),(158,77077913371533560258298018),(159,1139543212245459132),(165,9408924972660920344783),(166,2555893129225997387241179591327774),(167,42540468506036443059863864224728555573),(168,10773348927599370608644),(170,11544076420),(173,6308945939),(177,314474553374970577862586441781),(178,57179235549189),(179,73753367372096930460311716),(180,55531042054197),(181,7933054809382566363220),(182,11678310534),(186,563012081197588525),(197,62129319837743),(199,9445872508951535780027),(200,1148550411634606176),(201,711638568166809653),(202,123315045795675641995862097),(203,1806001728584532012),(204,4990047236500343779694527425953814),(205,11544076429),(206,9334953287748799856712),(207,508963938873499696),(208,120956816408637),(209,123703179010133),(210,262470492332633250670297276422),(211,1787975784867209222),(212,102266259734690),(214,3837359663229853835281),(216,16107044936),(217,9445881516150320652447),(219,105014904504479),(221,1148557008704086178),(223,4868342869612696700033351727980628),(224,73752924623212613851259037),(225,32988905840659),(226,633902378470275652117752725661),(227,10256777048638680711186),(228,8449153783441662746641),(229,62128916766737),(231,2576175536713696764404301245808684),(232,1148522919883980959),(234,9408924972110761762978),(236,4058562946884010631206),(237,7449518127),(239,4630945797),(240,1144038011014144085),(241,38085074311363110877102110),(242,9445818459157327061168),(243,633902378470275652115873636415),(244,12819161222),(245,77078097884006441846825117),(246,2555893131643849035496331175075893),(247,1139543212245262498),(249,140202431144134),(251,1783483730447704081),(253,51682885287967),(254,713087618841535266176108838940),(257,1080973871396167761),(263,57181517570055),(266,549493036447866899),(267,454916894383218705),(269,9445881521099398504638),(270,216193674244063237),(275,572025875709927444),(276,1080985420899664029),(277,67102393467512543658410104),(282,477415648314703876),(284,4094124054),(285,1148541614937571536),(286,4575346525265165926444),(287,1139536064412590180),(288,110621398517234025747955790),(289,38387305766264018787516422),(290,110621398472192531379150926),(291,69825498578975),(292,846779544954445964),(293,9076897086833086128283),(294,1010193228048634083570570797104),(298,860291443549528221),(304,32039670540110861615415300),(305,103915527094429),(307,968387732090118289),(309,67102393526068135846977668),(311,224851335888900),(315,69825498406943),(319,8892402627247341117606),(322,623985859362308863247321800844),(326,468429892288585781),(327,9408965504507206557855),(330,572025878663061566),(332,21104029996760115457125443911306281032),(335,1335420),(336,1139533859148005448),(337,3837359656632313847816),(338,20771641885507840989070824064510361628),(342,314470926044023834573554679852),(344,1148540514956050552),(345,314474553042897656039619674185),(346,882795697455374469),(347,37782842964543095861051410),(348,9445813959957289730238),(352,9445881510652964102334),(354,572025879736991831),(357,138552828133500),(358,68177841971287),(359,1139537163924963430),(360,463918595274096659),(362,1004420928095117408),(363,1085494519158989007),(368,572025879065714767),(370,46733271146525),(371,9445881522747994726607),(379,9408979014206107541666),(380,68725181480980),(382,68723436593172),(383,110016382146551106507210772),(384,47834259382294),(387,117112150016204),(391,633899355712752527607472578717),(394,69827377405997),(395,53881573187643),(397,28412966872730374338822148),(398,1837526928123871308),(400,77380587588826832934764701),(401,67299590962999948925663343287913267276),(402,9445818463005751959728),(403,77078319244936429429391456),(404,1008927826794635420),(405,42540285934638239735802494555430371504),(406,18611342133915868701449855552813563911),(407,4132548111252823908381),(408,132504909750417),(413,53331683172383),(414,1787980734951759925),(415,5192901046120561207513713864999076),(419,67076048461901),(420,314474553374961569013124636716),(421,76473450461726246140805320),(422,37783101264014816705888285),(424,831933489464146070302791827472),(425,9408979014206577369250),(427,77380661380299578292846751),(430,9408979020804116897954),(432,68726725001254),(434,47834259333127),(435,9003042494414315921425),(436,572019280922140745),(437,9408924963310440538269),(439,69825498177565),(441,17614380527693644383996922844080652294),(442,309517050192951541773673685015),(443,38085775481317438519959605),(444,55531041890333),(445,66528037494869),(447,8892371093253319286929),(449,2576143351783574328584661903982636),(454,1035953265332174901),(455,123314344715804304164331537),(457,53331481567249),(462,314474552821496191459453943861),(463,6124886547604452458596),(464,101553901355192311743774736),(465,33853944789819433645621292),(466,1139542655241158743),(467,3099179117818564100100),(469,4686036001855554265096),(471,9408979020804720935127),(474,1148557009375387855),(476,8389091381),(477,722987209224468274106188791845),(479,119989798689344426193887238),(481,69825498570825),(482,8560329651540451844118),(489,14757823148216879308818),(490,33853944789817235360546820),(491,1148548762098712766),(501,1026930673384751189),(504,4612190468319729909813),(507,4464616519029595217992),(512,15100477524),(514,9445881440825787473993),(522,21104030011616605112669080365908435014),(523,9445881515600564813983),(524,633902378027486230457500319903),(525,572017632325853206),(527,807168341448901064183173947460),(528,9445818460806594502829),(529,9408924967162288111778),(530,37783064316475226951352340),(532,69826572509278),(533,1139531116677685405),(534,468429891147636781),(535,9371959417022582866041),(536,1080987620459790493),(539,1139542661952815261),(540,47832715665439),(541,1139528367697281054),(543,309517050192870463236485709832),(544,53330542059543),(545,37782842811411361070989316),(548,62128917241935),(549,1148550411634589886),(551,623989487468050393275779227788),(552,1148557009375371469),(553,8191282197671789592710),(557,20771641885507840989070829563410817052),(562,314474553042897647792007061524),(564,56631358824479),(565,11419241678048401636118102863660243590107810332709),(568,76472675441733133778788497),(569,8322211925),(571,8214638364202019818167205141561348),(572,9039760383413524357277),(574,9445881510652964200638),(575,57181517430846),(579,69827176079407),(587,609134203786536530595302416401),(588,139104663568484),(599,131956026753228),(601,3468379745208492269596),(602,222108194734179),(605,139104395952301),(606,572025878663045151),(607,572010484829167689),(610,2150175607070007400797910289711135),(611,436900845800628241),(615,73753182904656193364574342),(616,1062977070777794724),(619,2576128480483359901457799293485060),(621,139100905914530),(622,4686036001855420047430),(625,544997684231725141),(630,9408924972109419585698),(632,126459139006569),(635,563012082741321781),(637,1010196855121281370531652272172),(638,123616502338691271628070930),(645,68723033800733),(646,1393961290351249271869179603070685057858707484),(648,314474552969110674245948112940),(650,68726724927517),(651,1153061708313092311),(657,69827176570927),(659,8892321532763677384861),(661,436900846203641888),(662,436892599463444511),(667,69827377619015),(669,1139537163924217958),(670,633902378211913112409670434975),(673,563017030140936269),(674,9335137973273452036258),(676,1139533865389334624),(677,980486898678235533898521583674),(680,13429734148748914294828),(681,2515296122367971931044923889065990),(682,38388006967746843095203917),(685,66497856770734981546819697),(686,131951194325124),(690,314474553042803065051328905236),(691,3099219652964123844614),(692,4612154448319139577909),(693,309517654729612296587758370846),(694,5313202778516258103325),(698,9445881522748867059900),(700,14905541237436584550453),(702,572025878663061551),(703,13503521126143398363182),(704,53332421566496),(705,13503584176538181550126),(711,1139528367697264668),(714,626471413061293559543624073380),(715,17614380549984726189097014814050730028),(716,113811265822860),(717,1144045712428351662),(719,454910296507981844),(720,76170148901982388362551436),(724,102266460979345),(727,53331481927712),(728,9408947495606993428642),(730,1139532215585316948),(731,53332421566486),(749,3173222820734786846741),(752,8412201745202163761205),(753,9113547359708362563741),(756,1966243),(757,20272877123707948434871768472621588486),(771,37782842847449505079640068),(772,5838979091),(775,779209056728317968),(777,76473634987712128990503090),(778,563012081533165641),(780,262469283369920146243764789278),(784,999920074226901139),(786,66527634972710),(787,3355697159),(788,76170148956014583069712434),(790,1144053407936053374),(791,37782842955540295122739221),(792,1135023664799875122),(793,9003096601389707141321),(794,2576135922632033799358432328007700),(801,172883715414952171707952031599181647167532),(810,1153061708313116862),(811,9298185943824139460677),(814,46733271146516),(824,213856219611140),(825,1148536113151058067),(826,216055242866692),(827,218254266122244),(828,46732801245204),(829,1751958533056086060),(830,222652312633348),(831,604187283170015074506712358929),(832,1564775),(833,3910970976596685635588),(836,15089760920264280948740),(837,32038821877290731512676356),(838,1148541614803255455),(839,139102583947384),(840,29140078272532),(843,38085074302351513441517590),(844,936844940431990924),(846,3252503),(847,626470203028421570624050405521),(848,139104663568468),(849,2576128488947132086508292533485598),(850,508967237542551600),(851,13429734148748914237484),(852,3318043),(856,3318049),(858,959379433189515409),(859,3252517),(860,33854018585804027250196524),(862,3350821),(863,1769972931565568044),(864,508960089106194463),(865,1783483730447679532),(867,1819512527466643500),(868,1842030525603495980),(869,262470492295739760873408970758),(870,626470203028367525779120201871),(871,9408924948468644200607),(873,103909553512477),(875,37480611392548597035008028),(876,1148531717184938129),(878,382851053202612229),(884,9371486474731889795094),(886,3219781),(887,3252549),(890,9445881505697040752710),(892,3252551),(893,3285319),(895,77380661434341676591579256),(896,1824016129241759820),(897,1783483732595425356),(898,14647120165776485146642),(899,218259904036963),(900,224307217989731),(901,3318097),(902,4685981960860726591535),(903,29140413980717),(904,37480722248671019093557292),(905,138003474981060),(906,544997682687942703),(907,3318111),(909,507942),(910,490947890425143316),(916,544975690307780615),(923,436896997912944672),(928,53332622434333),(933,62127306473489),(934,1080973871395962929),(940,1013431426018943096),(957,5839167556),(962,87046238103985947683291152),(964,53836025999096060387258249343827771396),(978,6778429460),(981,309517049233599238457522503724),(985,140203907473567),(987,4464621033075992436809),(989,3837359663229853835334),(990,140202833731759),(997,843838),(998,9408979022454189777058),(999,563003285440143392),(1001,58281029312565),(1002,9445881518898898518175),(1003,6913040437),(1005,468429891147628597),(1018,125357748330601),(1019,262461424171356899302904479748),(1020,32039670436525321541099526),(1021,119860593524856),(1022,69825901010975),(1024,4026966036),(1026,32038784961280736659415046),(1027,80273342496888),(1028,14942340133497879494687),(1029,9335151512112028041378),(1036,6912647190),(1063,1013429776952729720),(1070,53332153114655),(1076,1013432525396369528),(1084,168797668373308219157782227323025587585030),(1096,69827377741886),(1097,69827377684511),(1098,51682885672982),(1099,68726725189700),(1100,4612194980716322824245),(1102,463922444504735766),(1103,69827377766431),(1104,131401304367238),(1106,1153061708313116883),(1108,1148540514217484408),(1109,4161183766),(1110,47832916992031),(1112,5839167508),(1113,9408947495607328972962),(1115,9408947495606255190178),(1116,13489864788),(1117,8053751880),(1118,302088200883787143912926838834),(1119,9335137985916090704029),(1122,1148536116372553887),(1123,37480722248663321169739820),(1124,132503634845858),(1125,6443139144),(1126,15100182600),(1127,6443155528),(1128,141295700902008),(1136,3557064724),(1137,9445872508951536042172),(1138,32039854985043497118449708),(1139,3910948459697859174406),(1141,1148550411634221218),(1142,572019281593229374),(1143,9445872508949925167261),(1144,1148550411634614491),(1146,140202833338510),(1147,4169428079254102941764),(1148,628941247698933843128195735697),(1153,9445881522749001547998),(1155,3911092592480604028934),(1157,4026966052),(1158,262473514794756239832910438404),(1159,8560329651540653170750),(1160,4161183782),(1161,468429890140897318),(1163,8523849836),(1164,69827377897573),(1165,46734747541533),(1167,140750240481341),(1170,9335137994714465665188),(1172,55531042127945),(1173,999903583431549085),(1174,53331682910237),(1175,68727664648261),(1176,508960089106333704),(1177,495453140528119846),(1178,68726725189652),(1179,8389287996),(1180,68725181546556),(1182,990895282651799685),(1183,508960090045538321),(1184,13221142610),(1186,9408974517204488781863),(1187,3557081110),(1189,8560320698775009263749),(1190,1139543212245614780),(1192,7674638263315883761806),(1194,68723503702036),(1195,113260906021007),(1196,2064491),(1197,802216581217963555740656402436),(1198,508960089106333703),(1199,68727664943205),(1200,563017031214342189),(1201,311992929939422362203222278174),(1205,1080989268317249641),(1206,47834460495901),(1207,9445818464106941358256),(1208,572024230469492830),(1209,990895283725639825),(1210,4612240023311276949550),(1212,1148538314254704797),(1216,60480119693382),(1217,69827377872990),(1218,563012082606768181),(1220,9076838540034976899143),(1222,995409880616927377),(1223,8523849788),(1224,34156176249234388490338350),(1225,37783101318053064432009245),(1228,126457259958377),(1229,9445872513900143747260),(1232,572013783632502857),(1241,4685981958109867147281),(1244,1139543212379906212),(1247,77380587570812985120686244),(1248,906210194089666828644727259214),(1249,1080980468465827889),(1250,2555846084784310628581787612577822),(1253,1153024870511427606),(1254,69827377872958),(1255,633902378211998707192077582498),(1256,9445881521099733975103),(1257,309519165997544756919897989124),(1258,131954818097257),(1262,67102983966009075791274104),(1263,55529364168754),(1264,923348436341891212),(1266,563009334029361188),(1267,4169432588350818648072),(1268,32040334510299827558039556),(1270,882800645727559813),(1271,954849990944653375),(1273,69825498669118),(1274,15053052129185513554001),(1275,5192923329041194570895913798467746),(1276,53332421115935),(1278,30225949719762040749342724),(1280,6912622614),(1283,15301746793),(1284,69825498669088),(1285,9408979020803177169055),(1286,9408979020803647135934),(1289,1148557009375502524),(1291,572018182081609791),(1292,140204712845471),(1293,25994192743176142491533316),(1294,57181517660230),(1296,69826371133471),(1298,1153060606586691772),(1299,1004420928095117432),(1300,5838880775),(1302,1148557009710989502),(1303,1153061704957296799),(1305,62128917159968),(1308,1085493418036633764),(1312,38085074311364760144543774),(1313,140750106263615),(1315,1024107),(1317,8389091357),(1320,1148557009576886460),(1322,25995041347459373848502278),(1323,1148550408748531871),(1324,33853833920188962826453008),(1329,58830852235300),(1333,8389009453),(1334,563007134804648013),(1337,9408974517205159870566),(1338,495453140528209927),(1341,9298163434072474353694),(1342,38085074311364760010285086),(1345,5704417299),(1346,5704687635),(1347,141295700902000),(1350,9408924972110828986569),(1352,572024229395554336),(1355,57177154953221),(1364,68725181653069),(1365,57177826041861),(1368,563001636575420442),(1371,8389353532),(1372,77078097884011393944461478),(1373,981902380337037398),(1374,9408924972110560551113),(1376,6107603012),(1377,1139532215585316984),(1382,14905473675745324285998),(1383,1153054008510218385),(1388,1148539963320819869),(1390,4094124070),(1391,2150183031687485842192912420487172),(1393,14942434715138039472204),(1395,8228216247351033626654),(1396,8228216240753963761694),(1398,4612194982366664065072),(1399,936862533759000721),(1400,6778486837),(1405,8389492827),(1406,986391683158745228),(1408,122601385664534),(1410,990904630581108881),(1412,5152341178370925285346085134778534),(1420,436893149621911583),(1422,5172623582532897679568863211520038),(1423,62128917299273),(1429,1148557009711120574),(1432,14966071376),(1434,51682885672991),(1435,4058752127208774099017),(1439,56631157776457),(1442,140204712829085),(1446,52232909922324),(1447,68725181423645),(1448,9445881516150320775343),(1449,1153061707238989983),(1450,67076786634805),(1451,9076883578784056991945),(1452,9408884439714182586569),(1454,9445881521099398504670),(1459,9445881514501254660255),(1467,68723033743380),(1473,1085480221950582929),(1474,77380661380308926490812592),(1475,2597141),(1477,77380624437256991833833525),(1478,4685981958661636603942),(1479,508962288800735305),(1482,37480611392548597034950684),(1484,9408924972660920205478),(1485,38387305887874955239481388),(1486,1085495618804056136),(1488,1842018980395655174),(1489,9371648620261259255829),(1492,9003056068993060732965),(1493,69827377405981),(1495,436900845800644625),(1496,1153060608667312285),(1497,8265145769249180598430),(1499,68723033915437),(1500,131957436235919),(1501,38387305743746020650663942),(1502,454910297112125460),(1503,508963937866719277),(1505,436900846203306001),(1508,9445872513899338244253),(1509,66527366086664),(1512,9408924972111030313161),(1515,5838782483),(1518,311992928758700118952527511581),(1519,1130538761300140230),(1520,77078097870495646521802942),(1521,563017029335531597),(1522,572025879535558743),(1523,463926292661215285),(1530,1144031963700273247),(1531,468427692459982865),(1532,8523538463),(1537,1148541614467727558),(1538,9445818456959444689053),(1542,2515298598550983041090666382344268),(1544,314468810017979606455237853228),(1546,14295171158),(1548,262470492295739762521602695174),(1549,2656412220204165152772),(1550,4169459613798484222000),(1552,32039854985043494433767428),(1554,69825901010991),(1555,5192923329947888899567644306800796),(1556,55528894382100),(1563,14610298741271156154444),(1567,1022421581635739802),(1575,508960089106333713),(1579,9076838537839242788999),(1582,6912720949),(1587,9445881521099197178046),(1588,468429893160902701),(1591,8523595835),(1593,123159665344585),(1595,14647264289761727758386),(1596,999919526551478429),(1602,69827377856572),(1603,69825498636368),(1604,572019281593294921),(1606,68723436593188),(1616,68726724976693),(1618,572025879736934494),(1619,508967238012370989),(1625,2292174755704934497666912871399430),(1626,900805693085909013),(1627,68724644683836),(1628,77379554481075717401731192),(1634,5704687621),(1635,454903698095996936),(1642,9408979022453518598306),(1643,999912929481711761),(1646,932349588282794129),(1648,1139532216055480440),(1649,633902378470199081579782070392),(1651,14905446626656480772125),(1653,77380661434351572666007672),(1657,1031444175731146949),(1661,69825095983126),(1662,3099179116718851145732),(1665,8523259951),(1674,1026886689765105714),(1683,7822131103828367884341)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x112a209c40d103d 0x1e8453d841d8516 0x10b431385528867 0x5242cf84cb0fb6) (w 0x147428f88630cae 0x1c40f833312de 0x112c2f28491151a 0xa7c475821118ce)) (q (w 0xf7416585850a2e 0x218c0b4881e887b 0x5b406a827f08df 0x1614219843d0512) (w 0x5b61ee82cb0076 0xedc0c180570ebd 0xcfc40f85bf0282 0x124400381e50ab2))) (q (q (w 0x194432a85d50bca 0x17dc14f88b30a2e 0x16cc36e805a8513 0x1e8414e881f0b62) (w 0xdac13180ef0ab2 0x246c0f98781000e 0x138427285cb05a6 0xa242b7858d0b16)) (q (w 0x1f4c488886304e2 0x5b4437850702be 0x11cc43d829f0076 0x1e1ee82cb0bee) (w 0x16e471813f0695 0x1e0a0b6c55713ee 0x7ce127826d05ca 0xf740f7805b1715)))) (q (q (q (w 0x5b202dc03b03e6 0x24920b6c1ef0a3e 0x93c0a08c27144a 0x155c2f7865d0cf2) (w 0xf741bc80b510ca 0xcfe1b683fe83e7 0xea195c3250655 0xbec42f896b051a)) (q (w 0xdb60af89328697 0x4c00c801d003d 0xb0423e84ae8027 0x16144528c028033) (w 0x15842df401d8902 0x7417980130766 0x4400b801e803b 0x2f440b40118036))) (q (q (w 0x6e0308598802f 0x1b5a219c3950951 0x4a241c27304f2 0x113a242c8c512f2) (w 0xa9c0188939049e 0xb8e17184de889f 0x11a24fc0730025 0x28643c944c18516)) (q (w 0xd743ba44cb90aa 0xd743ca44cd8f02 0x238214fc29f0f42 0x77c4f380250046) (w 0x8445db8424804b 0x137e1c38b18884b 0x13964bc86d90025 0x2adc38185470c45))))) (q (q (q (q (w 0x22c5e4801289cf 0x17a432f860b05ee 0x22c2ba801289d3 0x17a432f82f70bde) (w 0x212c271883685ef 0x27f42b982e289f3 0x187c2a389d30b8a 0xb8e49c8ab70c46)) (q (w 0x1212281c1a300d9 0x143e030806300fe 0x1c0c12881c30ced 0xd0c1de41c391ca) (w 0x18404c8599039a 0x122c21b844c839b 0x17bc1a98cd50aea 0x197c17380110376))) (q (q (w 0x53e32f814e8687 0x198c28b814b0025 0x194a0a5c96f0b0a 0x1bd413882d317be) (w 0x25721dec5f718ba 0x13a43b1444d85be 0x69229cca190f2a 0x1b0408484df13f2)) (q (w 0x1042e5891b0a72 0x15bc199898109c2 0x9c42488b2b0026 0x20643eb83bd0c4a) (w 0x14642fb815f18ba 0xcc021865f0116 0x216427487768117 0x1464219828d0246)))) (q (q (q (w 0x10c50c808b0f2e 0x102440a41098066 0x10c0458109034b 0x11543a0408b8066) (w 0x217c27483530efa 0x6c450c879d17ce 0xcc021808b10d6 0x2c7c57440338022)) (q (w 0x50c470408b88aa 0x11a436081a48213 0x11e02387a089bf 0xf8c520821f011d) (w 0x2340238bb7163a 0x17dc108863b0116 0x3174138815f0c4a 0x137c01984090a32))) (q (q (w 0x23620484c0808f 0x11e26f80470f2e 0x317422680250019 0x3da26fc5191032) (w 0x2edc47083e3028e 0x271207bc15f0422 0x2dc00682e30082 0x13dc1bd84df01ee)) (q (w 0x206462e8211176e 0x20f428c8a8508d2 0xdec02382cb1076 0x1e72019c0330c76) (w 0x40798469011a 0xce019886b0a0e 0x9e43b9824f0ff1 0x132c27482f70c4e)))))) (q (q (q (q (q (w 0x3174108884d10aa 0x2343c940479096 0x212c283884d06ea 0x20643eb8849008e) (w 0x212c42884e309f2 0x140c20380338066 0x69c3fb40338066 0x13c16c830a808f)) (q (w 0xb9c190408d870a 0x6ec07bc3430cbe 0xb6620480110eda 0x27f2171c0330d82) (w 0x42c5198147072a 0xde447083e7150a 0x84431380b50246 0x1b04204881e85cf))) (q (q (w 0x1e52171c2e705c6 0x28640198343051a 0x244216cc03305b2 0xe54341871517ba) (w 0xbde1288519017a 0x2864185c3430f29 0x146401982d906f2 0x16a4038828485b3)) (q (w 0x218c073875f0a1e 0xa16108801113be 0x1a9449884b71311 0x1e940b7817110c6) (w 0xfc52a815711c2 0x2efc52043219222 0x1e0456c828486eb 0x1c54190837505ca)))) (q (q (q (w 0x484204881f072a 0xb643d0887b0516 0xcc2fa863b05c6 0x2b7a142c51907da) (w 0x9bc1c38391032a 0x84431386c10216 0x6565428a47198a 0x78c00681f90105)) (q (w 0x20e3418911128e 0x291c54281950772 0xfb431d8285176e 0xa1666282110a32) (w 0x7620a7c14f0541 0x5640ed81f904f2 0xee436141d98422 0x7640edca850cee))) (q (q (w 0x8445db8cc50c4e 0xb1c0a982b48543 0x1c403781a9003e 0x226424b88490ea6) (w 0x19cc24284091022 0x1e4c1458ad90242 0x21545a787730542 0x44142884d029e)) (q (w 0x1d8a142c0330bea 0x1e941bc85db03ce 0xb8c53d830b0cbe 0xcc2fa80110c76) (w 0x79e142849507da 0x79c0ca84090115 0x2152045c2850c76 0x21340a787930542))))) (q (q (q (q (w 0xcc14284950116 0x6c41a1834a8117 0xce0458033110a 0x76c34182791221) (w 0xee45db8627150a 0xcc4398211198a 0x74c394414f8116 0x24444a381e3001a)) (q (w 0x33141dc8bb70d06 0x102440d8a850422 0x21cc1f6863b029e 0xce203808b0066) (w 0x20a045c37b0086 0x8440ca8cc5176e 0x22c1658a850772 0xcc41b883d0c76))) (q (q (w 0xcc281851906f6 0x428e81b08107 0xec01980831082 0x9cc13c86c28067) (w 0xf342e84083846a 0x1b04417408b8432 0x1024406414f8066 0x28643c78825029e)) (q (w 0x239a0a7c0330076 0x20320cac211011e 0x2094204882f0d82 0xdca0f3c0330076) (w 0x317440c815f017e 0x1e2211ac2110c4e 0x121437981710666 0x29043b786c91222)))) (q (q (q (w 0x20045bb88e105fa 0x20cc1088bb71056 0x1c54012878f0516 0x79c204880d072a) (w 0x20940a7803b0c76 0xa16019882f0a32 0x6a400f81530399 0x2b6433982630b52)) (q (w 0xa2c090806f00e2 0x2ac0f1868a803f 0xa1400f876f1496 0x4425c80e70e9e) (w 0x8445db85f71056 0x1c54012878f1066 0x2b9c204880d072a 0x53c01d863b03ce))) (q (q (w 0xcc4178519104a 0x22ac04e8606839b 0x2bc40a68c291222 0x9438a81cd104e) (w 0x79c204880d072a 0x20ac31d803b0422 0x14640a78833104a 0x53e2038033105e)) (q (w 0xcc0e6c0451065 0xec434c869e83cf 0xa1636c84e500c6 0x1e3c2b78b3101a1) (w 0x270c1cd893f0b56 0x209441785190e9e 0x3460a780331046 0x17d447381c50edd))))))) (q (q (q (q (q (q (w 0x9c40ad8829000a 0x11840ec84391032 0x20ac00880c7115a 0x8445148825105e) (w 0x197c0a780331046 0x3d620280f4838b 0x2632142c28b0509 0xafc13289bf0b52)) (q (w 0x197c1d885750ac6 0x123c00942658bde 0x2c13286d9082e 0x6540338141104e) (w 0x3d440682850ede 0x3440e2878f0516 0x20ac00888330cbe 0x844514882f0a32))) (q (q (w 0x3460a780331046 0x3040288cfd1001 0x317440c8bcb06ea 0x1461088a290a32) (w 0x251c0c08567056d 0x1484275815717ae 0x14441485f5096e 0x844514882b0c76)) (q (w 0x15bc0e4880d0e2a 0x208c41785190b56 0xd32028c033029e 0x1c5402880f584b6) (w 0x270c0df839b127e 0x209406885190e9e 0xcc417814f1046 0x1b244fa810a80a3)))) (q (q (q (w 0x31c0ec84390b6e 0x22f20dfc211176e 0x1124250897508ae 0x146457685ad0a8e) (w 0x1c54415845b0422 0x33f415b41c5872a 0x242a132c2111452 0x18245eb837502de)) (q (w 0x7b438a81c504ca 0x146431d8395004a 0x208c41280d1037e 0xcc415882f029e) (w 0x7b60a38c1a838b 0x57c5e580c10302 0xa161088a291032 0x3040ad83d10331))) (q (q (w 0x209c13284b70a42 0x8444158149028e 0x29f430486828333 0x242c64681811556) (w 0xad61088bb711c2 0x2f5c15fcc1b0309 0xad40a3819902b2 0x18ec14288290bea)) (q (w 0x28a441785191056 0x20340a788230422 0x51c13242858066 0x20640f180c1191a) (w 0xb1e1088bb718ba 0x93c27280630b41 0x20a42fa81991216 0xa140fa81f9058e))))) (q (q (q (q (w 0x18ec3b781c5101a 0xa2c02880810c2e 0x209406881bf0f1e 0x20ac417814f1046) (w 0x17fc61040518066 0xa405585470333 0x145428584490c3e 0x344028825b16ee)) (q (w 0x28a4412882f1056 0x53c01988230422 0x3460f380518076 0x56c33e8aab056d) (w 0x20a400c83331012 0x31c13886c71032 0x146445681d90872 0x8445db86651452))) (q (q (w 0x20bc0a7882301a2 0x71602880331056 0xa2c2448cd70861 0x2ac0cc861e83b3) (w 0x7643b7825b16ee 0x232c1c283990e9e 0x169c1c083370d1a 0x2d9c0a3856f0b56)) (q (w 0x7143c782b50516 0x18ec1088a290cca 0x34424e85191056 0x20bc0a7882300a2) (w 0x93c48541998066 0x251c14e816f038b 0x7d445680c704e2 0x203415e830c83b3)))) (q (q (q (w 0x1bac20785470b46 0x2f5c0f186711942 0xa40b781791222 0x93c4c288011216) (w 0x28a40ec878f145e 0x1464415863b0422 0x7d40a7882301a2 0x66433281ff03f2)) (q (w 0xec0288033105e 0x16bc29687008053 0x4c4425403393f2 0x4ac165405190aa) (w 0x2664098881e81a3 0x218a095c51d0052 0x144c01484f10262 0x2f441ae886e829f))) (q (q (w 0x44283812b029e 0xc9c41b41998052 0x1e5a0f3c00103b3 0x1a0a0ffc86f1416) (w 0x1a9c3114285815e 0x11c36142b59272 0x84413c82730c4e 0x21ec1ae885a808f)) (q (w 0xa7a163c0290022 0xb9402384cd06d6 0x3cc1638cc50022 0x11e014859d08e6) (w 0x1b1c05a8a830cf9 0x331413c86270906 0x28ba16cc2370422 0xb6414f83570416)))))) (q (q (q (q (q (w 0x441638047049e 0x11cc079863b150e 0xa12023c0290b3a 0x1e94489823714c6) (w 0x6640238af10292 0xa42ce847301e6 0x218a142ccc504e2 0x4426688ef128a)) (q (w 0xa42ce863b150e 0x12940928c1a853f 0xa0414f842d055e 0x574009867d0dca) (w 0x122c05780b5049e 0x6040c384550922 0x50c4e788e11216 0xa140d5818d0312))) (q (q (w 0x18ec5438011198a 0x11cc07981990bee 0xec13880290b3a 0x2a14662807c8333) (w 0x1092142c211176e 0x5fc28e83f1043e 0x1a0c4a38285030a 0x8441dc8a85176e)) (q (w 0xa1630b8959198a 0x19ec35e83bb011d 0x1804392872d07aa 0x188c49b8aab0b92) (w 0xbe430f8939056a 0xaea14fc61712b2 0x1bac09183e10066 0x1b1c08982611552)))) (q (q (q (w 0x9e4220833b0cf6 0xce11b861712b2 0xe8215ac2ff1269 0x19c423b87cf009a) (w 0x97c15a80ad01da 0x1adc385872d0daa 0x54435986bb0d7a 0xcc53e8181030a)) (q (w 0xa7c11b861712b2 0x59455583e68067 0x1a141c48058809b 0x19ec3d5815d0676) (w 0x23c0c0818703c6 0x172430082af0986 0x256430f89390c46 0x166536804d0c2e))) (q (q (w 0x48c4fc84c50949 0x59611b82790226 0x8ca14fc71d1269 0x2e210cc219013a) (w 0x2b0205cc25f170e 0xd642b589630986 0x2e407684a50952 0x29f40c0829f0432)) (q (w 0x29b402c823702ca 0xa1430b89590066 0xe243444033809a 0xc0c15d890d0de6) (w 0x16630b89590676 0xc0c02b81290951 0x1ac415d80ad0173 0x1b7c37286ed0cea))))) (q (q (q (q (w 0x61c0ae80590502 0x188c19c81b90302 0x13417c8939156e 0x162056c189031a) (w 0x128202cc33b1552 0xaec1898aa908f6 0x1bb435887170172 0x16414086df0dca)) (q (w 0x61c57d889702ba 0x6d412e81bd0302 0x6240c6804d015a 0x5142a789e4809b) (w 0xf52019c033009a 0xbe449c86230056 0xf843e782ba809b 0x44c13086ef0246))) (q (q (w 0x256413c84410106 0xd4202cc2370c2e 0x97c07880ed010a 0x1c2c39686d5056a) (w 0x54435d86bd0d6e 0x20e289851d02fa 0x21649a83d507cd 0x8cc1f083d50111)) (q (w 0x21410c807d04c2 0x78c0ee808302fe 0x185c4ac805914fa 0x144c0268237050a) (w 0xad202cc0330a3a 0x19ec08987250166 0xb4013817e8107 0xf9c011821c804f)))) (q (q (q (w 0x1640418159004e 0x185c4ac804d046e 0xcc289851d050a 0xfb4142803a804f) (w 0xb60cc80290b3a 0x1e5c3bb8ad90d9d 0x3b4250845501f2 0x28a44fe87cf1552)) (q (w 0x2f5c30d80890bf6 0x13453e83d5049e 0xa42ce80110c76 0x141c42e861712b2) (w 0xac00085130a3a 0x28a2019c8b10ef6 0xfec1a382e90b92 0x1bec04982bb0602))) (q (q (w 0x1b7c37186e10dda 0xcc0c681890502 0x141c28e85130056 0xf2442e88b10ef6) (w 0x66401680f30002 0xb6014859d0c76 0x17dc42480a11425 0x14441b803b0fa6)) (q (w 0xa4008847310aa 0x2f440434051909a 0x144c42588111092 0x16601485070a3a) (w 0xb4028861703ce 0x3ca016c2710052 0x68c041c59d080e 0x2f82016c029005a)))))))) (q (q (q (q (q (q (q (w 0xdb423f856f05a6 0x29cc32a40858bee 0x1dda042ca0d010a 0x7fc044c1330e82) (w 0x10f453d40a190de 0x2a1c62e80a10262 0x1154014859d0c76 0xec24584910026)) (q (w 0x18ec0288a87010a 0x1a0a042c0290b3a 0x256448883b9150a 0xec66280a18c2e) (w 0x2ce0168085015b 0x12606a804903d1 0xd741c6828d0349 0x3174014801110de))) (q (q (w 0xffc17a80068173 0x2e42c28903114a 0x167431d8a870bee 0x21ba003c03b0052) (w 0x11ba044c7970112 0x15842df83410976 0x12413f807f1166 0x317448881570112)) (q (w 0x18ec54385f70022 0x4c01d80290b3a 0x1254248848b0c9a 0x2b4003c00708aa) (w 0x2ea03fc0b3005a 0x18ec03f80898f96 0x3cc01680290b3a 0x1fe00080290b3a)))) (q (q (q (w 0x167407980070109 0x2eda003c0010052 0x1c01d80858422 0x3cc044807f005a) (w 0xb4014859d0c76 0x20c014407f8002 0x1fe03f80010107 0xa40958bd1029d)) (q (w 0x18bc09f886e8113 0x5cc48588e1049e 0x219c4cc84f11222 0xa401d80ad8a0e) (w 0xb2a059c07f005a 0xbbc2eb862f0f9a 0x13ac48588e10fea 0x5cc06a839f1732))) (q (q (w 0x4431d891102ae 0x141c27a802d0b3a 0x16142fa807f0a26 0xb601d80290166) (w 0x219a03fc0491071 0x14bc298885b026e 0xb438780468167 0x13842e6803b008f)) (q (w 0x21bc4a282890ade 0x3cc00884b906ba 0x167431d8a870002 0x2e600382710052) (w 0xde40ff81af0905 0x84402387d315e2 0xec138802d0052 0xb400380b90166))))) (q (q (q (q (w 0x4014859d01e6 0x212c3408050808f 0x11040f14047808e 0x28434181d3128e) (w 0x256466283b9150a 0xec028ca6b0c2e 0x764059c02d0c76 0xa400080470c2e)) (q (w 0x284c0e2803a808f 0x274405640b990de 0x18442fb803b0916 0x198c5c281e50026) (w 0x13d401681f509e2 0xd82056c9990052 0x1dec019802b07aa 0x29ac05680f31162))) (q (q (w 0x5ec27880590172 0x141c28e851302ee 0xb4014859d008e 0x29ec21e803a8057) (w 0x3cc13881310caa 0x167431d8a87000e 0x4014802b0b0a 0x2cc01580290322)) (q (w 0x1c05d8836800f 0x13642ce863b0002 0x342003c0290056 0x1c6a019c4d900fe) (w 0x11cc019808904e2 0x5dc289802b0052 0x2902019c02d000e 0x24444a381d30882)))) (q (q (q (w 0x2564535804d0076 0x167431d80330c2e 0x5dc289851d0052 0xac0c8802d000e) (w 0x23c400e40078052 0x20a00ec6610b0a 0x108a003c0070346 0x168200ec481003a)) (q (w 0x45407d402b80c2 0x8d457383bc805b 0x141c331882b0076 0x18ec0b581ab07da) (w 0xce014859d000e 0x3840a081670351 0x4742e985df032a 0x123c3ea876f16a2))) (q (q (w 0x1e3c3d9801312f2 0x209c06380ef0a4a 0x31743e9881904e2 0x198c41580110076) (w 0x57c28380070052 0x208c202820f101a 0x198c41485070066 0xc22019c0070052)) (q (w 0x181c01182d303be 0x2fc57887a509e6 0x22ac413878f02ae 0x124145880d1222) (w 0x2af441985e504e2 0x20ac1d78b5d0caa 0xa42c285f50cc6 0x1d3a011c0070076)))))) (q (q (q (q (q (w 0x20342df8baf076e 0x124400984ed0ac2 0x23ac31d845515ce 0x198c2c285170022) (w 0x8c02487f4808f 0x5ac0238655157a 0x2094331859d0c76 0x1c01480330b0a)) (q (w 0x9c41458d268047 0x75c1aa88e4808f 0x10e40fd849b0b6e 0x115408280c7115a) (w 0x2bc409e88268093 0x28bc009824f09da 0x4447586630f66 0x1243c7404d8076))) (q (q (w 0x18440428543009a 0x319c41984550bf6 0xec02381310896 0x161441286631056) (w 0x8c41180290066 0x247c5784023800e 0x208c331803b008e 0x23ac00e813d104e)) (q (w 0x8c014803303aa 0x100c003c0070022 0x1b1c046867c803b 0x145452589930156) (w 0x2002011c25b16ee 0x25a014c8e1172a 0x2b3a019cb83093e 0x22f2023c66904da)))) (q (q (q (w 0x29d415482af07be 0x1261088ba109fa 0xa44f9803f1831 0x19d2026c4bd04fa) (w 0x176c34d83e703be 0x2a14108803f038e 0x1fe15486a280b3 0x206c3a682030b55)) (q (w 0xe540258b1e8107 0x66c2ca404b8bfa 0x40c2f280310382 0x60a018c5ef0c6e) (w 0x7ca044c04f02c2 0x1e0c5a7888d150e 0x249204bc59d093a 0x2b61538141049e))) (q (q (w 0x1a942d6835f0e21 0x2b740b8816f1262 0x20044708029177e 0x482059c3950e2a) (w 0x1c458284af0926 0x2ca05cc42b08e2 0xa341f38b4d0552 0x1b32059c3950942)) (q (w 0x176c138812119ae 0x3941f6888d0166 0x21940e4876110fe 0x115408587a3051a) (w 0x7444383950942 0x78c05040bb8022 0x1c5405d83b9010a 0x331444383950216))))) (q (q (q (q (w 0x16a05dc01d10fe 0x442ce888d150e 0x14401380a080b7 0x2ec2ce805b010a) (w 0x331400e83ed10ca 0x137c01e4027851a 0x176c3208ca7181a 0xf0c1468a850166)) (q (w 0xe5425084590216 0x245c1dc804a807b 0x13201ec3c3007a 0xf0c13b810b0716) (w 0x241c0ae8adc8097 0xc72028c8010052 0x1164320863f0092 0x2e2024c3c30942))) (q (q (w 0x99c21b405b8022 0x6b4024405b80b6 0x9c402d82030eb6 0x221413680510bb6) (w 0x12c3ce83c3150a 0x9c00b803d1a06 0x251a050c3ed01ca 0x10540ed86070082)) (q (w 0x2ce4c783150566 0xfb400b803d0142 0xa3454280e5198a 0x1d52050c0271a06) (w 0x19a40238545031e 0x122023c01104da 0x1265fb83970552 0xca05cc0dd0065)))) (q (q (q (w 0x83405c811d091a 0x4c22a8c788067 0xeb41db84a10173 0x1e843af80330702) (w 0x176c1388049008e 0xa3454283ed00a2 0x9c681804b0786 0x2a1466280b301ca)) (q (w 0x16740138d03051a 0x9b43348a428067 0xfac4ac864503de 0x28401985350a62) (w 0x132013c011004e 0xe4451082770aee 0xce40e740338216 0xf8c0148227126a))) (q (q (w 0x20a023cd0307ce 0x16a026c203142e 0x2e3463b405184da 0x17f44af81cf15c6) (w 0x15e431786c30a8e 0x207c4c78315122e 0x9d4023804d00a2 0x1e3410883ed04e2)) (q (w 0x2084681881b0066 0x1360728817003a 0x23841f3816f0499 0x176c4f988ed04de) (w 0xcc026803f1222 0x340c07283ed1036 0x205c00e8821150a 0xd6c5664033998a))))))) (q (q (q (q (q (q (w 0x9f4085867d18ba 0x340c10886271442 0x4c06d8118809b 0x9b421581330a8a) (w 0xcb40ed40838022 0xc54142862f043e 0x11c041881f131e 0x3941f6827104ea)) (q (w 0x1343c688171a06 0x208454280330b3a 0x204a050ccc5003a 0x1e940a0881f1372) (w 0x176c40a88e1084a 0x167402680a118ba 0x9c4108a850066 0x9e662801d07da))) (q (q (w 0xb9444382e705ed 0x1e0c5d180970d22 0xdbc0254033998a 0x13601e877c8097) (w 0x1a4448d807f07cd 0x1ca203fc3c3016a 0x57c0a1824314b2 0x5b412787771216)) (q (w 0x9c46818669159e 0x25e008874304ea 0x1e0418a8a590509 0x9d40238049012e) (w 0x13401e828d0eea 0x340c542804b00fe 0xf0c681804b0c32 0x238405683e6807b)))) (q (q (q (w 0xfac4ac80b505ca 0xcc01e80bd0ef2 0x9c00e83ed150a 0x24942d2881a8067) (w 0x5041538635066a 0x93c231864115c6 0x23841f3881300b2 0xb9404f836f19ce)) (q (w 0x18a468183790d22 0x205c410876d196a 0xfb410880270066 0x7441354027803a) (w 0xce008805f00c2 0x108a01ec32507fd 0x4425d81330562 0xfb460a8830808f))) (q (q (w 0x12e1088d148093 0x4a026c3410131 0x1b0a02fc445086a 0x61203fc25304b2) (w 0x44096409794b2 0x2b600881a88143 0x98a059c011036d 0x4420c40bb8022)) (q (w 0x34600884da817b 0x16a206ac0110a79 0x4427640e18022 0x3be00888b681db) (w 0x23aa078c0111191 0x4407e40f98022 0x3f600881ea81f7 0x6ea085c0110f99))))) (q (q (q (q (w 0x4440541138022 0x4660088470822b 0xd4a095c011117d 0x440f7412d8022) (w 0x4de00885448263 0x47a09fc0110a4d 0x44187411f8022 0x53e0088254828b)) (q (w 0x4f20a8c0110d9d 0x44135413d8022 0x596008836a82c3 0x1a7a0b3c01102d9) (w 0x4400f416b8022 0x7e2b886a48023 0x23920b6c3ed1829 0x94412b80b5021e))) (q (q (w 0xb94250845908c6 0x207443b8d03072a 0x5ce2cf8860821f 0x220c429810f0091) (w 0x4b422a84a2821f 0x20c405a859f10c2 0x28643cf812302da 0xe543bf810f1116)) (q (w 0x43e4298883103a 0x5b4096cb4f1061 0x1dfc08781779112 0x1034096410f8812) (w 0x101c087412d8efe 0x166c0f8829c821f 0x309c19483410b7e 0x12640988557129a)))) (q (q (q (w 0x96c444417b8cd2 0x2184172824f02f6 0x18ec02483dd17ce 0x21b440e810f0efe) (w 0x96c509888882f7 0x1e9443082e5049e 0x222c0b68831016a 0x5b6087877f02f6)) (q (w 0xf7405a816702e5 0x43c3bf86690092 0x1dfc0b68177103a 0x43e67084ba8093) (w 0x286a024c4070091 0x5b610880ab0162 0x7a024c4090091 0x9c4028401f8402))) (q (q (w 0x12400f875d18ba 0x1e12028c8831116 0x1afc36386ad15c6 0x1444448555176e) (w 0x3174681801f04ea 0x39443b81050422 0x20741ca85010092 0x21b4441888b10a6)) (q (w 0x146445886d0326 0x2c7c254810d18b9 0x1e7c4368883072a 0x14440e88530982) (w 0x17742f3803c80a3 0x155c4cd8a270ff6 0x9b4099842b0262 0x6b4571403d8cd2)))))) (q (q (q (q (q (w 0x4361cb84a10a12 0x33740b9ca2713b9 0x4343ae820d1706 0x317413882750d8e) (w 0xf44448bb7184a 0x21dc1088be710c2 0x21b420188310092 0xcfc195410d903a)) (q (w 0x2b0c2ee85e7064a 0x4c42ab88e31336 0x2184444866904da 0x4343cf8be7113e) (w 0x207443684031062 0x2b0c023410d8092 0x9a40154047876a 0x8345c182b101de))) (q (q (w 0x11e20180470bee 0x317440c81110945 0x1d72077c397024a 0x5943cf80ef008e) (w 0x21b4086888b0092 0x10244298051103a 0x30c05f8676808f 0x11e203804680a3)) (q (w 0xffc2b182f30ff5 0x50415383c709aa 0x8941f383e308aa 0x100c41885f90942) (w 0x17bc02384b70422 0x100c41883950bb6 0xa3443040c387da 0x20c428d80c301df)))) (q (q (q (w 0x190435240c38806 0x1d7410083950942 0x30c138826d00b6 0x222c08280490856) (w 0x1854472405b9106 0x2c7c23184590772 0x22241088bb71a06 0x20c4441887700b6)) (q (w 0x16e429888b0806 0x1e7a061c395048d 0x214c44580c300b6 0x67c4b1405b9106) (w 0x146c2ed8b1f169a 0x4361dc81e28187 0x61c0ac81430186 0x1d7402b8201030a))) (q (q (w 0x226419988610022 0xa2c4448c790ff6 0x41450c849500d6 0x146c429887707da) (w 0x100c41880491106 0x4640e805b0c76 0x124023811301ed 0xf34341822e80d7)) (q (w 0x2edc11283e3028e 0x1a2a061c3b90422 0xee406180b7015e 0x20c443b8211176e) (w 0x14413040c39112 0x8441f18225028e 0x189c0d340f78d86 0x8445db86c301ee))))) (q (q (q (q (w 0x21dc061827304f2 0x1e7c03588891062 0x2074201805b0022 0x16e2b780e88023) (w 0x21841bf82170eb9 0x4cc215803d0ff6 0x89201ec0470092 0x14fc26881410bb6)) (q (w 0x17f4108844f0c36 0x2b8c250406b8a3e 0x9d436381730666 0xb5c035827104f6) (w 0xfb41cb821710c2 0x214c40e804710ee 0x20c402481050022 0x1ae4448211176e))) (q (q (w 0x2cc030c06115f9 0x2e0c3fd8173029e 0x1d72061c37f041a 0x20c401e80c300d6) (w 0x214c40e80470806 0x4402481651116 0x59c0b48860807b 0x11c20186691062)) (q (w 0x198c2c2814a8093 0x147c077406b81f2 0x227c445806b09ea 0x20c40248889008e) (w 0x4401e879f0806 0x1024203881d10a6 0x2b8c4fa85548023 0xbb4188403d88b2)))) (q (q (q (w 0x19542c980ba808f 0x1ae05d855a8093 0x30e18f83a91971 0x3be3368c0513b9) (w 0x210c445845f094d 0x3de40e83950022 0x28b450085f510d9 0x11843cf828b0422)) (q (w 0x129c008884308aa 0x20741ca888901ee 0x90c48540f79106 0x84416e823102b6) (w 0x21dc008884308be 0x210c40e845f07fa 0xa2c67541118022 0x21b4088888b11a2))) (q (q (w 0x222434782111402 0x2fe444541118022 0x48c3bf8b450227 0x210c07b81110f3e) (w 0x103400888890d1e 0x3de00888890d1e 0x16ec2c483e90229 0x4c42ab80c50a3e)) (q (w 0x1a3c44e886d0096 0x117c40e80111086 0x1a3a062c0111086 0x3140088111881a) (w 0x48e40c886c818b 0x19a4062888b0216 0x222423986a101ee 0x1da062c0111086))))))))) (q (q (q (q (q (q (q (q (w 0x1de2fa828f0bca 0x3de008885d1085 0x30dc33b80ab0149 0xf1c18383650666) (w 0x1dc06680ad0496 0x17d4090811d19ba 0x84164803508aa 0x132010c5f3096e)) (q (w 0x1fec6798713069e 0xf6405380df0bda 0x842ae811d19ba 0x11542f98877002a) (w 0x1d7430b82110c62 0x12dc2fa877f0396 0x207424e898510c2 0x5644180111086))) (q (q (w 0x814104829b01a9 0x11540e5875d002a 0x21b42fa877f163e 0x222c14582111402) (w 0x210c441881d1912 0x1e42ae40218022 0x2b4081806900ca 0x2b6409080770176)) (q (w 0x187a01ac28b0c42 0x1362fa86590bf6 0x139a01ac2290069 0xf244aa8365034e) (w 0x1342c880351062 0x21b458f845508ba 0x222c14582111402 0x210c441881d1912)))) (q (q (q (w 0x8601088770022 0x136050829112e5 0x1963cf8461163d 0x207400888430042) (w 0x24e2010c0c51106 0x115c4aa80b7121a 0x25e43fd407788ba 0xa2c43b80770666)) (q (w 0x2d6444a80111086 0x20644368521096e 0x4b417d898510c2 0x4442188b90dd2) (w 0x3dc45c40779106 0x31401080770f3e 0x117c20e888a8043 0x2edc35c407788aa))) (q (q (w 0x9d420d83fd06be 0x296108889104f6 0x222c066c13d1a29 0x21b403b859d014a) (w 0x4442182111402 0x2804066886c81ef 0x1e7c08980110422 0x336008884301ee)) (q (w 0x11843cf80770245 0x112a07bc0111086 0x44e14580ed1152 0x48c26c80a51116) (w 0x3342ce80111086 0x4043bf40a581ee 0x2841488bb3084e 0x184410d8b5d0a2a))))) (q (q (q (q (w 0x2e142dd87fb0a7e 0x198c2c280f901da 0x48c5ce8bf91116 0xbec24e80111086) (w 0x84052879f019a 0x32244454021818a 0x4440e88831086 0x31647c8118814b)) (q (w 0x197c0058ce3082d 0x2c03388608017 0x146c0528b450efe 0x31c3cf88771106) (w 0x210c444868f0042 0x342066c81d0022 0x3461068acf11f2 0x2cc08783ad15dd))) (q (q (w 0x346106868f01a2 0x1d72076cb3f10d9 0x222c22f84c701a2 0x1dfc24e8843103a) (w 0x44444868f0256 0x33840d9811481ef 0x3dc22887b31152 0x31c3cf80cd0cd2)) (q (w 0x2224350868f0042 0x1034008884308e6 0x33600888890d1e 0x207458f83f5189d) (w 0x3de00888431106 0x134c2ae80df19e5 0xf5c48581411296 0x21842f985291772)))) (q (q (q (w 0x105a06fc883130a 0x37a080c2090536 0x1bc22a80e5002a 0x1dfc114806a802b) (w 0x1bc0388101002a 0x220c22a811d0242 0xa2c07b875d0db2 0x4442180c70f3e)) (q (w 0x56441881d163e 0xf841548c37163d 0x20c41e48955034e 0x220c644888b002a) (w 0x33401080c910ee 0x560088843103a 0x2602035c98f1115 0x1954436856f0a12))) (q (q (w 0x198c22a807707ea 0x210c063879f0516 0x4f402540778022 0x1ac03b80ed0022) (w 0x540088843103a 0x27f200ac0cd0042 0x255405b877b196e 0x220c4c2840d1062)) (q (w 0x210c01080c90182 0x5417d80cd0022 0x55401782488097 0x28e421080f1052e) (w 0x18c44bc87fb03ca 0x1ecc33186170422 0x218420685250516 0x1e7c4c7888b15e2)))))) (q (q (q (q (q (w 0x12c0088843018e 0x5601080cd002a 0x30463780050441 0x2efc36b40218422) (w 0x15b400880d0805f 0x117c334812b0efe 0x1e7c40e84bf1062 0x210c445849d17f2)) (q (w 0x321a025c0a50022 0x4a4252406b872e 0x9ec36386b100d6 0x117c40e88771122) (w 0x2cc0b0406b9116 0x94c12c806a80ef 0x2fe4025888904b6 0x44421888b002a))) (q (q (w 0xa2c00582b88097 0x1e7a005c0110d1e 0x29442ba800b125a 0x1dfc42184730d42) (w 0x93c31d88d1168a 0x2224008868f002a 0x207444183950096 0x21b406388188017)) (q (w 0x2c3d9810b0f3e 0x234434786a10dfe 0x44421888908e6 0x12c31d8015049e) (w 0x15c10080e88017 0x1b643ae406b8a36 0xd42c883d700d6 0x17d41458883103a)))) (q (q (q (w 0xaa41df8c36806b 0xf241b2845d07c2 0x188449e822a80d7 0xd40358830814b) (w 0x96c3bf88770246 0x220c1ca80150016 0x210c22a804b103a 0x17c20840358022)) (q (w 0x313c3ae80a50db2 0x93c22a803507ea 0x12740088843103a 0x54005825b0efe) (w 0x2c7c025828b1106 0x210c0328883103a 0xd6441881d0022 0xa2c0a885e301f9))) (q (q (w 0x19622a84610f3e 0x1ae52b80f901d9 0x206443680f91395 0x194035879f018e) (w 0x1dfc01a86630422 0x2074025800b04b6 0x5412780111086 0xd608888888017)) (q (w 0x21dc62e818b1481 0x210c22f846104b2 0x12e1cd80150022 0x1ae4308a0715d9) (w 0x13ac27782f11141 0x148425b8b5912ae 0x12c43681210bea 0x1d74100839b00d6))))) (q (q (q (q (w 0x11843cf828b0016 0x44421845f1116 0x4044f0404b88aa 0xce14584e50066) (w 0xd412d877f0096 0x117c230888b0f3e 0x54008884308aa 0x2a01ac8830016)) (q (w 0x2224347804b881a 0xcf445d406b8022 0x21dc445857d0d86 0x44421800b05f6) (w 0x1ac12c8253006a 0xd425040a5802a 0x24205bc8830736 0x22a403183b1005a))) (q (q (w 0x29405b875d0066 0x93c035825b0efe 0x20c2016c00b002a 0x210c063804b112a) (w 0xb43cf80350022 0x103419e8830805b 0x15f4361845f0016 0x96400888431116)) (q (w 0x54035825310ee 0x1ecc02f813e8067 0x18cc430403594ae 0x21b406a83771152) (w 0x178c06d8479187e 0xa2c089820b040e 0x210c43b8a5702a2 0x12e331863b0022)))) (q (q (q (w 0x20c40258b350f3d 0x1dfc0198065081a 0x2c016806b04b6 0x444218015049e) (w 0x5622381188017 0x1002016c0dd01f5 0x210c005885312da 0xda42f540338022)) (q (w 0x25444c83c90bfa 0x114444887708aa 0xda44d985ea8097 0x1c43ae805f8402) (w 0x47409080db015a 0xd94449879f0bfa 0x226400888430792 0x214c022888910ee))) (q (q (w 0x12a032c8830016 0x2c42983c906ca 0x27b2025c0111086 0x36440381531282) (w 0x224c3cf811d00ca 0x218400888430792 0x12c02288891132 0x196441800b10a6)) (q (w 0xd9444c85fd00bd 0xac3ae405f8792 0xa44059829300be 0x224c3cf887700ca) (w 0x2c42980451112 0x20c400888431106 0x1a6218806880cb 0x1a403c805f0c1d))))))) (q (q (q (q (q (q (w 0x12c007807704d2 0x1dfc205883100ca 0x1e7c40e88770066 0x214c02288891126) (w 0x4442188830016 0x102c429400f9116 0xdf403440338016 0x2d4c20b8b670176)) (q (w 0x1994244828b11ea 0x17d42c880e88097 0x40c148804880bf 0x199411d83c1068a) (w 0xe6402f8b010862 0x146c04080570402 0x31c500886d096e 0x25b43bf804b0f3e))) (q (q (w 0x2c4298211001e 0x11cc40e889910c2 0x4442180331062 0xa4c01540499106) (w 0x1ef416080bb0142 0xa5c04c402b8cca 0x644278063160a 0xac218804d08fa)) (q (w 0x199434780490eba 0x1e7c0638a0110da 0x3c4b6877f0096 0x20c400588530422) (w 0x3e00888430066 0x66434802d0ff5 0x15642df856f0c95 0xae00588530766)))) (q (q (q (w 0x11542fe82751a2a 0x25b43bf866d180a 0x214c008884308e6 0x612016c2110016) (w 0xac2e1822d09ea 0x2c42983b30ab2 0xac66388608057 0x15c2fe802d03ee)) (q (w 0x301422a88950126 0x11cc4b6877f0cda 0x210c1e486dd10ee 0xae00588530022) (w 0x93c0d081170539 0x4fc00c8c050056 0x19b44b6877f0186 0x2c42980111086))) (q (q (w 0x3c4149892a8057 0x147c4948860805b 0x210c1e485870b82 0x268436540498022) (w 0x280406083c907c2 0xd54016804910da 0x21dc3ac84ab095a 0x1dfc33683c906ca)) (q (w 0x844005885312da 0x1d72016c0111086 0x30c01580190662 0x25b43bf866d005a) (w 0x44421800b10a6 0x2074007888b03c2 0xcc418800b10a6 0x3ba00cc0111086))))) (q (q (q (q (w 0xae244828b0f66 0x5242cf80af0885 0x2804436813d10c2 0x1b74239800f10ee) (w 0x20c41e48211103a 0x6400888430066 0x31c015879e805b 0x25b43bf800f005a)) (q (w 0x4442180331062 0x103c00c800b10a6 0x892005c00b10a6 0x1c32007c221100a) (w 0x256a008c71103f2 0x2ea411040198dde 0x3292015c5cd0962 0xce420f402d807a))) (q (q (w 0x2c013876e8067 0x2c01388348093 0x2c013882e8097 0x17e29d886e809b) (w 0x18e3c080090ee1 0xfec34b850d1215 0x99422d80c10602 0x6fc01287150046)) (q (w 0x2c1ca81750422 0x1a6022887a80cb 0x2112008c01111c9 0x2345cd406b808a) (w 0x174426b81c70796 0x1fc34e87070116 0x258440088e105fa 0x185468182110bfa)))) (q (q (q (w 0x1de66282a11132 0x238417e845b08d5 0x340c1b4808516ee 0x33ec45e40798016) (w 0x51c03d83d10182 0x844642890b0a8e 0x87c152407b8bfa 0x1ea045c00b04b6)) (q (w 0xda403c808b130a 0x1ee079884680f3 0x20d442b8027108d 0x2112045c00b000e) (w 0x20a2048c88d003a 0x178204ac00b004e 0x20ca04cc52f0a66 0x1442050c00b004e))) (q (q (w 0x2a44120857f08b2 0x912052c5fd0b5e 0x2b638283d30632 0x2de2988be51099) (w 0x2ee41b801d10ad 0x1c0204bc9e9012d 0x16bc5048ae30a56 0x14dc15583228187)) (q (w 0xe5c2fe82a3061a 0x3461f78304819b 0x3234118803f0acd 0x144206ac21104ea) (w 0xb6c26e82e10692 0x36600585051342 0x37e1c58cb70609 0x29409480570199)))))) (q (q (q (q (q (w 0x1afc36386ad0e5e 0x32345d58d03113e 0x336005851d0292 0x39610982510445) (w 0x2092035c06b106d 0x11442b40e9839a 0x246048806b003a 0x3b600580271019)) (q (w 0x3be40784731019 0x18b2078c2cd1079 0x11440840f3800e 0x1a6034884c808b) (w 0x1ac0d180090399 0x674407406b8a92 0x2c209800681ef 0x203c00e882081f3))) (q (q (w 0x1e0c00e877081f7 0x2c27f802c81fb 0x4060b1800a805b 0x2ac409483890705) (w 0x2b8c25284a11306 0x40e33d86ab0d8e 0x306a085c27100b1 0x165a087c18702ba)) (q (w 0x2e3c1e582ad0a46 0x4240728bbd0b8e 0x88a088c2af016a 0x1d42089c2210ace) (w 0x560058063002a 0x32610880c90225 0x14e1cb80530619 0x1d208ac66902cd)))) (q (q (q (w 0x141410780c905a2 0x49c06140758016 0x45e20387728187 0x2eec3028251019d) (w 0x189c1188195017e 0x1e4a067c21104fa 0x2c05d884b0ffa 0x21bc3eb88628177)) (q (w 0x9c4f78c5c8233 0x100c204800b012a 0x2ee1f684070176 0x2152091c0951095) (w 0x100c20384090142 0x1f416f80188143 0x2c40a18bbb0d86 0x93c400890b0156))) (q (q (w 0x4c4041829d0092 0x20ac413827104ea 0x9c40c8c5d0fae 0x10241f680ed012a) (w 0x66334800b1a06 0x20c14e86d3022d 0x317442482710262 0x233c425882517ce)) (q (w 0x100c05086690032 0x661f680bb080e 0x6404884030095 0x2c00e840907da) (w 0x16bc5fb81288033 0x1c9448b83a30d4e 0x49e363867b0d62 0x9c1dc87d71056))))) (q (q (q (q (w 0x102407680951756 0x256681800b010a 0x4b629b857b1301 0x11941df821f0111) (w 0x9d4361861f025a 0x2094426884b18ba 0x101c2018095119e 0x340c2fe80bb020a)) (q (w 0x64042859d07da 0x101c201808a8033 0x10241f680190113 0x5bc36481388033) (w 0x239c08480e502e2 0x244401f89f302da 0x133a045cd0311da 0x14fc258806f0136))) (q (q (w 0x1d3c00685ef0242 0x11543db84e1194e 0x11341ca8025104e 0x9c5c68571003e) (w 0x10241f6804d01da 0x57c31287d71032 0x360058c5d04e2 0x1c40b5891b022d)) (q (w 0x4842e5875319ae 0x17bc22a84e106ce 0x21444248b8d0ae2 0x9c400688cf01d2) (w 0xfb40af8c5d0fae 0x360508403080e 0x100c20384090245 0x25401e8970803f)))) (q (q (q (w 0x21436485fd0af2 0x9d4005815f0c4a 0xefa01ecd0318ba 0x2094428857114ea) (w 0x4b4361803d119e 0x343128275010a 0x41400f815f18ba 0x340c20384030176)) (q (w 0x2c00c852907da 0x10241f680890812 0x2fc43c8112801b 0x227c13b80291156) (w 0x844067827d0c4e 0xcbc41340199a06 0x19a409981670092 0x9c415800d0b3a))) (q (q (w 0x7e201800b0812 0x157c0ab8bb109e5 0x2cc17985871222 0x10ac041801304e2) (w 0x59c413832f0ede 0x17e40268669003e 0x20ac00c878f001a 0x1024013801d0096)) (q (w 0xc200fc4030016 0x4c13684090ac6 0xf62da842b0063 0x9d411c803f074d) (w 0x340c57887a5005e 0x25440ab8b088093 0xa1c059811f1222 0x124c133807304e2)))))))) (q (q (q (q (w 0x12dc073803d0e9e 0x17e43b78049104e 0x20ac00c878f001a 0x941ca859d0096) (w 0x3b40138833003e 0x2c00e84090806 0x264401988c6807b 0x152c3db8ca70df2)) (q (w 0x9d423184590c82 0xe5401e808b163e 0x13641f68833003e 0x6468180ed001a) (w 0x100c02580271056 0x7e005801d0812 0xc5fb892f0579 0x174405280ad0252))) (q (q (w 0x1bbc38386b10e5e 0x1b0c36386bf032e 0x13641f683b9019a 0x340c0768211001a) (w 0x214013882b0032 0x12c00f8bab0bfa 0x2c00e84090806 0x1ab41dc86be8007)) (q (w 0x209c0e484330252 0x2eac0018919072a 0x20ac00c801f010a 0x12c07680271a06) (w 0x100c005801d0812 0x7e20388548007 0x101c42881151091 0x342048045051a)))) (q (q (q (w 0x3a400f80030806 0x152a00fc4030006 0x191c32486030aee 0xbac659402798de) (w 0x1bf4013847508da 0x22ac05f805104de 0x233c3c9827d0c4e 0x3426c801f080e)) (q (w 0x3a466280910422 0xfb400180690806 0x10dc01840278016 0x5a442440318b3a) (w 0x102402284070062 0x2cc08f801a8063 0x212200dccd700e6 0x1d4c1b3874b055e))) (q (w 0x124c1ff85d90036 0x17e4215803105e6 0x9c20180e9001a 0x2840228407003e) (w 0xdc0030812 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,66527433515093),(1,118204480102453),(2,32039744214494417124630546),(3,17114497145),(4,139102516093015),(5,983093),(6,126458266452021),(7,32038489799864758894305286),(8,172884047721946165572152632271043576676396),(9,14631420108),(10,42041176329768196813401965545256091664),(11,1080973868913197153),(12,38387305950935795919921183),(13,968360239869788213),(14,17114521721),(15,968342097122623541),(16,314468809981086109511390183447),(17,20771479608899246246153840826998038532),(18,4169432588350818525189),(19,968360789625602101),(20,37480611379035049373696020),(21,73753035317174654340661301),(22,8276225888109709658741089422286901),(23,2515298597342057131388100264968220),(26,9408924962212673740957),(29,52),(31,4161183751),(33,9408979005953461108789),(34,139101643472968),(35,8560329696078257004740),(36,172884047721946165572189498738691199434756),(41,3837359656632179630085),(44,387356301359226910),(45,4990044759104865223807285714092040),(46,47834259169287),(47,1035945570361876582),(48,8080520676133156659345),(49,7896165816038547464220),(50,20937876514619370707113348735993192501),(51,3911178173518847582237),(52,8322375776),(53,1139528361791397984),(54,1013427578130604118),(58,31133049966888031611166748),(59,172884213875445638686710514212670529773588),(60,21104030014092485191248842616665088053),(61,117656200806486),(62,262469282558110257122470076420),(63,14610384314609596538926),(66,8389042221),(67,15034138720),(69,172882219891470140210971785317949110468637),(70,508963937799708679),(71,57177960472612),(72,567521730890563670),(73,218258896773124),(75,152464114761150213725895995035308821381124),(76,125351507066933),(79,38387305919408949327994909),(80,1135025311919702069),(81,2150173131189781296628164590813204),(83,1466523),(84,116010960257179),(89,12819202207),(91,1008876143908839511),(92,7600977397156595081311),(94,77380661380308377741394079),(97,122408425186410817879515153),(98,42208120870464439253304544822476120209),(100,3210111804183066935319),(101,10256777031044682653702),(102,21104030011616605038886607669221040172),(103,4685950433460889051165),(104,31435576583213166040260676),(106,38388006837117711533965333),(107,139652271947848),(108,314474552821523209207786414124),(111,37782769222615993248432188),(112,12483698833),(113,117108592148510),(115,9076829475107804618769),(116,116556554829908),(117,77077913371533560258298015),(119,963886881912619080),(120,117656066662507),(121,1139528367697019001),(122,37783101264014816236126237),(123,9335016381576574042184),(124,1148556451766665269),(125,900789202827526216),(126,702630819223224348),(128,38388006967747942472654901),(129,11602063195353064696316880441606484513988943249434),(131,4686036002956273950751),(133,860234813532446750),(134,311998672742772285979383660574),(135,257513290607175251758164344836),(136,2576145826153012237248729339830301),(137,25389656059914327735590918),(140,1135033565236396085),(147,11602063195353064838330892215760748233177109348380),(149,1139543211171373213),(151,9335137995816191992004),(152,139104396026033),(153,139104395829405),(154,125358620573768),(155,1139543209628106938),(157,1153060609204117661),(158,9408924972111030304968),(162,77380292445404361280184477),(166,2555893129225997387241179591327774),(167,105016045330589),(170,11544076420),(173,6308945939),(179,9445872508951670333652),(202,3911178147127145766918),(209,123703179010133),(216,16107044936),(223,37783101304552712722358303),(225,17614096554156081640967661227186634756),(228,8449153783441662746641),(230,123709286219860),(231,2576175536713696764404301245808684),(237,309517049491750065000505458692),(239,4630945797),(246,21762620274578221248356358),(254,713087618841535266176108838940),(266,549493036447866899),(286,4575346525265165926444),(287,1139536064412590180),(288,110621398517234025747955790),(289,38387305766264018787516422),(306,2535563670042023171950323676889092),(311,224851335888900),(315,69825498406943),(326,468429892288585781),(330,572025878663061566),(332,21104029996760115457125443911306281032),(347,37782842964543095861051410),(351,257513290607170738262798024708),(354,572025879736991831),(357,138552828133500),(359,1139537163924963430),(362,1004420928095117408),(363,1085494519158989007),(370,46733271146525),(382,68723436593172),(394,69827377405997),(395,53881573187643),(397,28412966872730374338822148),(398,1837526928123871308),(407,4132548111252823908381),(408,132504909750417),(435,9003042494414315921425),(442,2555863416549360472237094480494622),(444,55531041890333),(445,66528037494869),(455,123314344715804304164331537),(457,53331481567249),(462,314474552821496191459453943861),(465,33853944789819433645621292),(466,1139542655241158743),(469,4686036001855554265096),(476,8389091381),(481,69825498570825),(482,8560329651540451844118),(504,4612190468319729909813),(507,4464616519029595217992),(514,9445881440825787473993),(521,138552760303688),(530,4612190468319729852436),(532,69826572509278),(535,9371959417022582866041),(537,62128917127200),(540,47832715665439),(541,1139528367697281054),(543,309517050192870463236485709832),(545,37782842811411361070989316),(553,8191282197671789592710),(579,69827176079407),(601,3468379745208492269596),(602,222108194734179),(626,9408758316380131139729),(637,1010196855121281370531652272172),(650,68726724927517),(667,69827377619015),(673,563017030140936269),(680,13429734148748914294828),(690,314474553042803065051328905236),(692,4612154448319139577909),(700,14905541237436584550453),(702,572025878663061551),(703,13503521126143398363182),(704,53332421566496),(705,13503584176538181550126),(711,1139528367697264668),(727,53331481927712),(731,53332421566486),(749,3173222820734786846741),(753,9113547359708362563741),(771,37782842847449505079640068),(772,5838979091),(777,76473634987712128990503090),(778,563012081533165641),(787,3355697159),(790,1144053407936053374),(791,37782842955540295122739221),(794,2576135922632033799358432328007700),(801,172883715414952171707952031599181647167532),(824,213856219611140),(827,218254266122244),(830,222652312633348),(831,604187283170015074506712358929),(833,3910970976596685635588),(843,38085074302351513441517590),(846,3252503),(849,2576128488947132086508292533485598),(850,508967237542551600),(852,3318043),(856,3318049),(858,959379433189515409),(863,1769972931565568044),(864,508960089106194463),(865,1783483730447679532),(867,1819512527466643500),(868,1842030525603495980),(875,37480611392548597035008028),(899,218259904036963),(900,224307217989731),(906,544997682687942703),(923,436896997912944672),(934,1080973871395962929),(957,5839167556),(978,6778429460),(987,4464621033075992436809),(989,3837359663229853835334),(999,563003285440143392),(1003,6913040437),(1018,125357748330601),(1024,4026966036),(1036,6912647190),(1070,53332153114655),(1084,168797668373308219157782227323025587585030),(1096,69827377741886),(1103,69827377766431),(1104,131401304367238),(1109,4161183766),(1110,47832916992031),(1112,5839167508),(1123,37480722248663321169739820),(1126,15100182600),(1136,3557064724),(1138,32039854985043497118449708),(1139,3910948459697859174406),(1147,4169428079254102941764),(1157,4026966052),(1159,8560329651540653170750),(1160,4161183782),(1163,8523849836),(1164,69827377897573),(1165,46734747541533),(1176,508960089106333704),(1187,3557081110),(1223,8523849788),(1224,34156176249234388490338350),(1228,126457259958377),(1229,9445872513900143747260),(1244,1139543212379906212),(1248,906210194089666828644727259214),(1254,69827377872958),(1258,131954818097257),(1267,4169432588350818648072),(1273,69825498669118),(1274,15053052129185513554001),(1278,30225949719762040749342724),(1294,57181517660230),(1300,5838880775),(1305,62128917159968),(1312,38085074311364760144543774),(1323,1148550408748531871),(1324,33853833920188962826453008),(1346,5704687635),(1347,141295700902000),(1355,57177154953221),(1364,68725181653069),(1365,57177826041861),(1372,77078097884011393944461478),(1373,981902380337037398),(1376,6107603012),(1400,6778486837),(1423,62128917299273),(1434,51682885672991),(1435,4058752127208774099017),(1447,68725181423645),(1450,67076786634805),(1451,9076883578784056991945),(1467,68723033743380),(1482,37480611392548597034950684),(1485,38387305887874955239481388),(1488,1842018980395655174),(1489,9371648620261259255829),(1493,69827377405981),(1501,38387305743746020650663942),(1503,508963937866719277),(1505,436900846203306001),(1515,5838782483),(1518,311992928758700118952527511581),(1521,563017029335531597),(1530,1144031963700273247),(1532,8523538463),(1544,314468810017979606455237853228),(1550,4169459613798484222000),(1567,1022421581635739802),(1579,9076838537839242788999),(1582,6912720949),(1588,468429893160902701),(1591,8523595835),(1593,123159665344585),(1596,999919526551478429),(1606,68723436593188),(1619,508967238012370989),(1634,5704687621),(1643,999912929481711761),(1662,3099179116718851145732),(1665,8523259951)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570404 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x184c053810b0239 0xc608283ed091a 0xf942e383cb0c85 0x158c46384d5054e) (w 0x46a019c5ef0666 0x1cc1ff82830152 0xb5400982f319ae 0x5043a980310066)) (q (w 0x238425b85ef01ce 0x2d4424825704a2 0x6c3b9811105ca 0x7c0508407008a) (w 0x3a46818069004e 0x2c20483ed0122 0xc201800d0bf2 0x331431381da8037))) (q (q (w 0x209442687931a06 0x101c042821110ae 0x7420180030036 0xf2c5cd401f8016) (w 0x19f4383808d16aa 0x2bc13a85790d86 0xc62038824804f 0x27342ed83630145)) (q (w 0xcc43a940339122 0xa3427d403d80ae 0x9d4364803d0756 0x2141f683330066) (w 0x21442048811109a 0x215c6818b4f0ee6 0x114a01ec00b003a 0x315c059814f00c2)))) (q (q (q (w 0x4c1ed80dd18f2 0x2122022c2d50bf2 0xf402282d7051a 0x102440888510ee6) (w 0x7c0188b4f020a 0x6c00684030006 0x9c019403d880e 0x404662861500ee)) (q (w 0x21344088d030bfa 0x136420483ed10ae 0x7c01e8031020a 0x100c001801b010a) (w 0x101c005801d001a 0x19a420181668007 0xccc05c8542801b 0x121c48883a304e2))) (q (q (w 0xc5448b84250c5e 0x41c1f883b90f1a 0x2d3c3b684071022 0xb5c40b85130a32) (w 0x1fd4006881f0bfa 0xfb407d89d51332 0x14742048403101a 0x1e82001c00b0006)) (q (w 0xc00587910012 0x17c3eb823e801b 0x6e001800b0232 0x6200ec00301d5) (w 0x2c00180f107ba 0x23840078878803f 0x9e0ad80051216 0x22b421c846104f2))))) (q (q (q (q (w 0x844005800301e2 0xce02188468063 0x189c00f8031108a 0x8441ee800b0006) (w 0x117c6378026803f 0x2c00180f11452 0x1912013cd030422 0x1cbc1e18c5d0afe)) (q (w 0x266c35f82710bf6 0x93c12b8251053a 0xc609886691a06 0x9d436380c3012d) (w 0x17c40c8c5d00fa 0x2c40a081431372 0xc4400890b0156 0xcbc11f840d101e))) (q (q (w 0x3c4420812b0ee2 0x2114681801f001a 0xc00583dd004e 0x38414380c48063) (w 0x19fc06d80150ea2 0x9b4223823f01fe 0x18ec24e80630092 0x941ca859d0be2)) (q (w 0x21142068031101e 0x7c00683dd004e 0x56005800301e2 0x279c027817911cd) (w 0x329c4c880110672 0x116432086a50f6e 0x22c58f827508c6 0x10344078395002a)))) (q (q (q (w 0xf7468180270062 0x7c005800301e2 0x12cc22a80bc8023 0x1014127826900be) (w 0x2a1c44280f9006a 0x223400f800d07ba 0xc03188450022 0xfcc49840158016)) (q (w 0x1e943848171062e 0x182467e826f11c2 0xbc62e89111156 0x28a400180f106ea) (w 0xe5438a80250422 0x17d402d40318016 0x5c402f84b7183a 0x1d44a3886302de))) (q (q (w 0xc40648af11216 0x54206881f072a 0x2c001884507ba 0x5600f8011111a) (w 0x2214202801d00bd 0xc422800b150e 0x1824002401d911a 0x1a92018cbdd04a2)) (q (w 0x3174488858302de 0xf600583950e2a 0x14a450e82a70055 0x167426c82db11ee) (w 0x174419c80d08057 0x8f401584b51382 0x19dc33e8731007a 0x70c01888010156)))))) (q (q (q (q (q (w 0x2c7c38a845d08ae 0x51c2f9801d072a 0x103443184130286 0x28a400a8067032a) (w 0x3410880f1108a 0xc0058011003e 0x340048032801b 0x2600580030022)) (q (w 0x24006c40b010d 0x1b0440740098006 0x227c03d8003081a 0xee409340118006) (w 0x4a421940159756 0x765d586c70d62 0x33200fc0d505f9 0x340c04280150fae))) (q (q (w 0x20e40e4801c802b 0x203c00a8919072a 0x340c5d5801f081a 0x20f4005808507ba) (w 0x139200ac0030022 0x44a00ec24f0d6a 0x43410888ab007e 0xd9c3a8801d0057)) (q (w 0x20f404283dd0be6 0x103440788470f22 0x2c07e800300f6 0xfc34e80ca8063) (w 0x1e940a6807f0d2e 0x8c018883915e2 0x203c1ca80250e2a 0x211c03d828b081a)))) (q (q (q (w 0x20f40088791002a 0x2c04282110006 0xff429b839c8023 0x19dc54b822d0b6e) (w 0x7c0ad86c3056e 0x2eac14a845f016e 0x28a424e80851a06 0x4945e140158422)) (q (w 0x2aac2a18a5911ca 0x56c34185c7056e 0x9e44a385b707f2 0x31c21c8461037e) (w 0x322011c085115a 0x205401a8819049e 0x103409e878d0eda 0x35c09a83dd0006))) (q (q (w 0x1e5c2fa8ab8804b 0x35a018c7a30f1a 0x7d4258803114ae 0x77c55581570992) (w 0x1a5c52080931222 0x1e94047824f00fe 0x940a487d715e2 0x8c00a80850422)) (q (w 0xafa012c3dd0022 0x24442a881d30726 0x1413786830e5a 0x65405580b10772) (w 0x940338b770a2a 0x4451480850362 0x14c52c40058422 0x24c15b81df1556))))) (q (q (q (q (w 0x94c03f86970182 0xac012c0850422 0xc60118015010a 0x16bc39b85810639) (w 0x1aac0c280570252 0x51c137867103a6 0x5640478bd71222 0x8c1088a290062)) (q (w 0x2bc404780248063 0x1282012c2110292 0x154419b80df07ea 0x9bc341872d128e) (w 0x145405580b10772 0x940188b7704b6 0x8445148085000a 0xf740088023002a))) (q (q (w 0x1d34145801c800b 0x2aac206876d1042 0x1a5c04980c1056e 0x1674042821100fe) (w 0x54002806501c6 0xac1ee80110046 0x440118015010a 0x2f5c0f6401d87ba)) (q (w 0x56404781850736 0x84451481f90e2a 0x3d400e40238016 0x5400280650046) (w 0x219a002c3dd0022 0x205c00b8b37027a 0x14cc43f8099081a 0x4400a80050a62)))) (q (q (q (w 0x2962002c3dd0006 0x2aac1d5830d071e 0x9941e781df00aa 0x1c1c10a85d1056e) (w 0x84400f86c30d92 0x21406c85fd1a06 0xc002800c8023 0x31a448540058012)) (q (w 0x59c5dd8683047e 0x19a416780bf0b8a 0x317448888ab0c8e 0x9dc2338841198a) (w 0x189c5fc801904fa 0x18b407880870422 0x1400380030596 0xb943b840098016))) (q (q (w 0x9c414e824f04da 0x4c40b3805f18ba 0x208c165800b0cd2 0x30fc5ab40178006) (w 0x36c2f1880f1576 0x51409b828d0276 0x163c13881330cd2 0x1e941bc824f0bb6)) (q (w 0x5c00d823f15e2 0x10ec00588231082 0x6600280030596 0x2400c8001004d) (w 0x21c00382cb0c5a 0x260058003000a 0x2fd441a8b35108d 0x1c0018105113e))))))) (q (q (q (q (q (q (w 0x1eec2b240198016 0x34c21f8103043e 0x1aa44a380390082 0x2a14363868303b6) (w 0xee46628d03131e 0x20f44118847169e 0x2400c8085000e 0x2c0018005010e)) (q (w 0x400a88348033 0x1c04380090032 0x260058003000a 0x2424e806b0595) (w 0x66001800b000a 0x2c002806d0011 0x2eac008401b8006 0x6c000882b119a))) (q (q (w 0x2400c8007085e 0x4600580050006 0xc6c12080550755 0x7600580010bfa) (w 0x7460882ab0ad1 0x323435f872f119a 0x5243eb87a5065e 0x4514882b0022)) (q (w 0x340c00c80850036 0x8440038009085e 0x60058003000a 0x1a0c4fa8bbf1215) (w 0xa404e8ba11776 0x9dc48888ab13e6 0x844313827d019e 0x331441e80870002)))) (q (q (q (w 0x1c4238d031046 0x260058003000a 0x6bc1cd810f0301 0x45ca86d7005e) (w 0x2b044fa84a08023 0x50c26986c9054e 0x1484008890b0282 0xa416780af096e)) (q (w 0x21c0008c6f0852 0x340c4118cc5107a 0x17bc0058007108e 0x1400182cb101e) (w 0xa405780108033 0x208c662883d010e 0x1400388471a06 0x16200dc00b0006))) (q (q (w 0x24411801b04ea 0x2c0028007108e 0x7f4519401b8006 0x1b245cd86b113ea) (w 0x50c13a86410d8e 0x6c400890b0bb6 0x400c846308b2 0x340c411883d010e)) (q (w 0x8fc0048007108e 0x2c00280030596 0xcd432085a48033 0xf9c02c86350d46) (w 0x2d448d846304ae 0x21c000809f05ca 0x1c4238823107a 0x6e001800b000a))))) (q (q (q (q (w 0x140018c730031 0x4200cc0090036 0x176c13a802f072a 0x6457887a5015e) (w 0x21c00080090036 0x340c4118cc5107a 0xc0028007108e 0x73c5aa40098016)) (q (w 0x245c01687090a8e 0xee408086c70d92 0x340c00480850bfa 0x1c41e8823108e) (w 0xc00280870002 0x5401340098016 0x21c004837b106a 0x2c0018005000e))) (q (q (w 0x1403680098002 0x22008c00b0006 0x15c403c880d081e 0xdec41581cd058a) (w 0x4004842f0022 0xc0058005000e 0xc20680f68003 0xf7400580010a3a)) (q (w 0xc206880e800b 0x2600580010a3a 0x7c008c3a3122d 0x15f41ee8519010a) (w 0x2eac2fe845f0a86 0x144c00284130012 0x1600580010a3a 0x2664002813d01ad)))) (q (q (q (w 0x1474001840d13aa 0x1fd2002c00b0002 0x2c0008005081a 0x2102002c003001a) (w 0x140008519002e 0x1b5a004c00b0006 0x554010800f0356 0x31bc1e282430586)) (q (w 0x28a409789b902b6 0x241d2845f121e 0x3c428c84f51a06 0x3cc000850700be) (w 0x2c00180050596 0x103c04340098422 0x76a004c0030012 0xc54662857d1452))) (q (q (w 0x20ec43888670422 0x1c00085071052 0x36001800b000a 0x4c45083710b79) (w 0x31e4090808103ea 0xe422a812902fe 0x1ab419985430f9e 0x14fc1d18443006e)) (q (w 0x1afc138862f043e 0x109448b8a8503b6 0x340c3b8879100b2 0x41c1dc85fd062a) (w 0x211c5a783f1198a 0x13d441e88411046 0x428985190a3a 0xc0058005000e)))))) (q (q (q (w 0x31bc2a18010801f 0x17f418a8d0308be 0x2c00085130a32 0x11a008c009001e) (w 0x31e4090801306e2 0x2aa413884a108aa 0xa9c4fe89110666 0x84451487a30c0e)) (q (w 0x1dec4588ba3150a 0x21fc42e83f1198a 0x340078011106a 0x144c28c851d09ea) (w 0x2c00280070002 0x68c46640098012 0xc004808700da 0x2c00280010a3a))) (q (q (w 0x2f8c14c80868013 0xf240d183f70bfa 0x203c40688171042 0x141c28c851d01de) (w 0x2c00280070002 0x15f40ed400d8006 0xb2c18a805d010e 0x21941e481a3198a)) (q (w 0x209c42d823f1072 0x1c00085130012 0x34001800b000a 0x76) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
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
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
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
  intro h20 h27 h33 h44 h46 h58 h59 h64 h76 h92 h96 h108 h188
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u92 (R u76 Z601 76) 92) 108)
  have u74 := (R u108 (R u92 (R u76 Z607 76) 92) 108)
  have u80 := (R u108 (R u92 (R u76 Z610 76) 92) 108)
  have u68 := (R u108 (R u92 (R u76 Z611 76) 92) 108)
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u90 := (R u96 (R u92 (R u76 Z1432 76) 92) 96)
  have u124 := (R u96 (R u92 (R u76 Z1439 76) 92) 96)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4093,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u20 Z1201 20),(R u108 Z2250 108),(R u57 Z3112 57)⟩,⟨⟨Z353,Z4161,Z353,Z353⟩,(R Z1577 u32 32),Z2414,Z3327⟩,⟨(R Z721 u80 80),Z1825,Z2653,Z3663⟩,⟨(R (R (R u20 Z1011 20) u28 28) u148 148),Z2011,Z2830,Z3959⟩⟩,⟨⟨⟨Z35,Z4113,Z35,Z35⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 Z2307 101),(R (R (R Z3183 u46 46) u58 58) u190 190)⟩,⟨(R u1 Z415 1),(R u101 (R u65 Z1698 65) 101),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3428⟩,⟨(R (R Z775 u75 75) u80 80),(R u101 Z1890 101),Z2676,Z3773⟩,⟨(R u85 Z1065 85),Z2034,Z2863,Z3979⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4129,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1467 21),Z2371,Z3231⟩,⟨(R u27 Z528 27),Z1752,Z2553,Z3519⟩,⟨Z883,(R u101 Z1933 101),Z2764,Z3872⟩,⟨(R u85 Z1107 85),Z2060,Z2910,Z4004⟩⟩,⟨⟨⟨Z287,(R Z4145 u124 124),Z287,Z287⟩,(R Z1524 u32 32),Z2389,Z3298⟩,⟨Z660,Z1782,(R (R Z2616 u59 59) u179 179),Z3609⟩,⟨(R u20 Z946 20),(R u37 Z1971 37),Z2795,Z3917⟩,⟨(R Z1154 u151 151),(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),(R u121 Z2937 121),(R Z4040 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4100,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u96 Z1222 96),(R u108 (R u76 Z2258 76) 108),Z3129⟩,⟨⟨(R Z376 u136 136),(R Z4165 u124 124),(R Z376 u136 136),(R Z376 u136 136)⟩,(R u96 Z1588 96),Z2418,Z3359⟩,⟨Z730,(R (R Z1842 u44 44) u164 164),(R u20 Z2657 20),Z3670⟩,⟨(R u21 Z1044 21),Z2020,Z2839,(R Z3964 u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4117,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u27 Z1353 27),(R u101 Z2320 101),Z3198⟩,⟨(R u65 Z450 65),Z1723,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3447⟩,⟨(R (R Z798 u12 12) u32 32),(R u101 Z1895 101),(R (R Z2698 u84 84) u124 124),Z3813⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2045,(R Z2882 u184 184),Z3992⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4133,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1490 85),Z2375,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u27 Z532 27),Z1758,(R (R Z2565 u58 58) u178 178),Z3525⟩,⟨(R u20 Z898 20),(R u101 Z1937 101),Z2768,(R Z3901 u90 90)⟩,⟨(R u85 Z1111 85),(R u57 Z2067 57),(R u57 Z2925 57),Z4008⟩⟩,⟨⟨⟨Z293,Z4149,Z293,Z293⟩,(R u96 Z1540 96),Z2394,(R u96 Z3305 96)⟩,⟨Z674,(R Z1788 u33 33),Z2641,Z3613⟩,⟨(R u27 Z956 27),(R Z1983 u167 167),Z2802,(R Z3944 u90 90)⟩,⟨(R u85 Z1166 85),(R u108 Z2154 108),(R u121 Z2942 121),(R Z4044 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4105,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u57 (R u27 Z1239 27) 57),(R (R u108 Z2270 108) u124 124),(R u121 Z3143 121)⟩,⟨(R (R Z401 u68 68) u80 80),(R u96 (R u92 Z1633 92) 96),Z2425,Z3385⟩,⟨Z743,(R Z1867 u68 68),Z2661,Z3703⟩,⟨(R u21 Z1050 21),Z2025,Z2849,Z3971⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4121 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2359,Z3206⟩,⟨Z476,Z1727,Z2488,Z3473⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R Z1904 u69 69) 101),(R u37 (R u21 Z2716 21) 37),Z3821⟩,⟨(R u21 Z1079 21),Z2050,Z2892,Z3996⟩⟩,⟨⟨⟨(R u20 Z153 20),Z4137,(R u20 Z153 20),(R u20 Z153 20)⟩,Z1506,Z2379,Z3259⟩,⟨Z624,Z1763,Z2590,Z3551⟩,⟨Z908,(R u101 Z1941 101),Z2776,Z3908⟩,⟨(R u21 Z1130 21),(R u57 Z2080 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z4012 u124 124)⟩⟩,⟨⟨⟨Z334,Z4153,Z334,Z334⟩,Z1553,Z2400,Z3317⟩,⟨Z688,Z1801,Z2645,Z3639⟩,⟨(R u20 Z992 20),(R u101 Z1988 101),Z2811,Z3951⟩,⟨(R u85 Z1170 85),Z2183,(R u121 Z2978 121),(R Z4048 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4109,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u57 (R u27 Z1251 27) 57),(R u37 Z2291 37),Z3167⟩,⟨(R (R Z405 u68 68) u80 80),(R u96 (R u92 Z1645 92) 96),Z2429,Z3422⟩,⟨(R (R Z771 u75 75) u80 80),(R u37 Z1879 37),(R u20 Z2665 20),Z3756⟩,⟨(R u85 Z1060 85),Z2030,Z2856,Z3975⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4125,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1452 21),Z2367,Z3210⟩,⟨(R Z480 u12 12),(R Z1734 u33 33),Z2541,Z3493⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1911 37),(R u101 (R u85 Z2742 85) 101),Z3825⟩,⟨(R u21 Z1083 21),Z2054,Z2906,Z4000⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4141,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1518,Z2385,Z3263⟩,⟨Z645,Z1772,Z2594,Z3603⟩,⟨(R u27 (R u20 Z941 20) 27),(R u37 Z1960 37),Z2791,Z3913⟩,⟨(R u21 Z1141 21),(R u121 Z2100 121),(R u121 Z2933 121),Z4016⟩⟩,⟨⟨⟨Z344,(R Z4157 u124 124),Z344,Z344⟩,(R u27 Z1570 27),Z2406,Z3322⟩,⟨Z707,Z1814,Z2649,Z3645⟩,⟨(R u20 Z1001 20),(R u101 Z1998 101),Z2815,Z3955⟩,⟨(R u20 Z1189 20),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3039 121),Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4094,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1206 u32 32),(R u108 (R u76 Z2253 76) 108),(R u57 Z3117 57)⟩,⟨⟨Z370,(R Z4162 u124 124),Z370,Z370⟩,(R u96 Z1582 96),Z2415,Z3328⟩,⟨(R (R Z723 u74 74) u80 80),Z1831,(R u20 Z2654 20),Z3665⟩,⟨(R (R (R u20 Z1013 20) u28 28) u148 148),Z2016,Z2832,Z3960⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4114,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u101 Z2310 101),(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R u1 Z421 1),(R u101 (R u65 Z1703 65) 101),(R (R (R Z2457 u44 44) u46 46) u176 176),Z3430⟩,⟨Z781,(R u101 Z1891 101),Z2679,Z3774⟩,⟨(R u85 Z1068 85),Z2042,Z2875,Z3980⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4130 u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1470 u157 157),Z2372,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u27 Z529 27),Z1754,Z2560,Z3521⟩,⟨(R u20 Z894 20),(R u101 Z1934 101),Z2765,Z3896⟩,⟨(R u85 Z1108 85),Z2062,Z2911,Z4005⟩⟩,⟨⟨⟨Z288,Z4146,Z288,Z288⟩,(R u96 Z1529 96),Z2390,(R u96 Z3299 96)⟩,⟨(R Z669 u69 69),Z1784,(R (R Z2618 u59 59) u179 179),Z3610⟩,⟨(R u27 Z953 27),(R u37 Z1972 37),Z2796,Z3940⟩,⟨(R u85 Z1156 85),(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),(R u121 Z2938 121),(R Z4041 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4102,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u96 Z1223 96),(R u108 (R u76 Z2262 76) 108),(R u121 Z3132 121)⟩,⟨⟨(R Z377 u136 136),(R Z4166 u124 124),(R Z377 u136 136),(R Z377 u136 136)⟩,(R u96 Z1589 96),Z2420,Z3372⟩,⟨Z731,(R (R Z1843 u44 44) u164 164),Z2658,Z3694⟩,⟨(R u21 Z1045 21),Z2022,Z2840,Z3968⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4118,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u27 Z1355 27),Z2325,Z3201⟩,⟨Z465,Z1724,(R u108 Z2462 108),Z3469⟩,⟨(R (R Z800 u12 12) u32 32),(R u101 Z1896 101),(R (R Z2699 u84 84) u124 124),Z3816⟩,⟨Z1076,Z2046,(R (R Z2884 u64 64) u184 184),Z3993⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z4134,(R (R Z139 u68 68) u75 75),(R (R Z139 u68 68) u75 75)⟩,(R u85 Z1493 85),Z2376,(R (R Z3237 u59 59) u191 191)⟩,⟨(R Z534 u12 12),Z1760,(R (R Z2567 u58 58) u178 178),Z3545⟩,⟨(R u20 Z899 20),(R u101 Z1938 101),Z2769,Z3905⟩,⟨(R u85 Z1112 85),(R u57 Z2070 57),(R u57 Z2926 57),Z4009⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4150,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u96 Z1541 96),Z2395,(R u96 Z3306 96)⟩,⟨Z677,(R Z1791 u33 33),Z2642,Z3632⟩,⟨Z981,(R u101 Z1985 101),Z2803,Z3948⟩,⟨(R u85 Z1167 85),(R Z2168 u74 74),(R u121 Z2943 121),(R Z4045 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4106,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u57 Z1242 57),Z2276,(R u121 Z3144 121)⟩,⟨(R Z402 u68 68),(R u96 (R u92 Z1637 92) 96),Z2426,Z3412⟩,⟨Z744,(R u37 Z1873 37),(R u20 Z2662 20),Z3752⟩,⟨(R u21 Z1053 21),Z2026,Z2850,Z3972⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4122,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2361,Z3207⟩,⟨Z477,Z1728,(R u57 Z2490 57),Z3488⟩,⟨(R u21 (R u1 Z842 1) 21),Z1905,(R u37 (R u21 Z2719 21) 37),Z3822⟩,⟨(R u21 Z1080 21),Z2051,Z2895,Z3997⟩⟩,⟨⟨⟨Z154,(R Z4138 u124 124),Z154,Z154⟩,Z1507,Z2381,Z3260⟩,⟨(R Z639 u5 5),Z1765,Z2591,Z3598⟩,⟨Z928,Z1957,Z2777,Z3909⟩,⟨(R u21 Z1131 21),(R Z2086 u33 33),(R u121 Z2930 121),Z4013⟩⟩,⟨⟨⟨Z335,Z4154,Z335,Z335⟩,(R u27 Z1565 27),Z2401,Z3318⟩,⟨(R (R Z695 u46 46) u142 142),Z1808,Z2646,Z3641⟩,⟨(R u20 Z993 20),(R u101 Z1995 101),Z2812,Z3952⟩,⟨(R u85 Z1171 85),Z2185,(R u121 Z2980 121),(R Z4049 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4110,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u121 Z1280 121),(R u37 Z2296 37),(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z406,(R u96 (R u92 Z1650 92) 96),Z2430,Z3424⟩,⟨(R (R Z772 u75 75) u80 80),(R u37 Z1885 37),(R u20 Z2666 20),Z3757⟩,⟨(R u85 Z1061 85),Z2031,Z2858,Z3976⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4126,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1456 21),Z2368,Z3211⟩,⟨(R Z481 u12 12),(R Z1735 u33 33),Z2547,Z3495⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1912 37),(R u101 (R u85 Z2745 85) 101),Z3854⟩,⟨(R u21 Z1084 21),Z2056,Z2907,Z4001⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4142,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1519,Z2386,Z3292⟩,⟨Z647,Z1773,Z2606,Z3604⟩,⟨(R u20 Z943 20),(R u37 Z1961 37),Z2792,Z3914⟩,⟨(R u21 Z1142 21),(R u121 Z2102 121),(R u121 Z2934 121),(R Z4037 u90 90)⟩⟩,⟨⟨⟨Z346,Z4158,Z346,Z346⟩,(R u27 Z1571 27),Z2408,Z3323⟩,⟨(R (R Z718 u74 74) u80 80),Z1818,Z2650,Z3647⟩,⟨(R u20 Z1002 20),(R u101 Z1999 101),Z2823,Z3956⟩,⟨Z1192,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3105,Z4086⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4096,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u96 Z1216 96),(R u108 Z2254 108),(R u57 Z3118 57)⟩,⟨⟨(R Z374 u136 136),Z4163,(R Z374 u136 136),(R Z374 u136 136)⟩,(R u96 Z1583 96),Z2416,Z3351⟩,⟨Z724,(R (R Z1839 u44 44) u164 164),Z2655,Z3666⟩,⟨(R (R (R u20 Z1014 20) u28 28) u148 148),Z2017,Z2837,Z3961⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4115,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z2311 101),Z3193⟩,⟨(R Z429 u137 137),(R u101 (R u65 Z1704 65) 101),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3445⟩,⟨Z786,(R u101 Z1892 101),Z2685,Z3810⟩,⟨(R u85 Z1069 85),Z2043,(R (R Z2880 u64 64) u184 184),(R Z3983 u90 90)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4131,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1475 85),Z2373,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z530,Z1755,(R (R Z2562 u58 58) u178 178),Z3522⟩,⟨(R u20 Z896 20),(R u101 Z1935 101),Z2766,Z3897⟩,⟨(R u85 Z1109 85),Z2063,(R u57 Z2923 57),Z4006⟩⟩,⟨⟨⟨Z290,Z4147,Z290,Z290⟩,(R u96 Z1530 96),Z2391,(R u96 Z3300 96)⟩,⟨Z671,Z1785,(R (R Z2619 u59 59) u179 179),Z3611⟩,⟨(R u27 Z954 27),(R u37 Z1973 37),Z2797,Z3941⟩,⟨(R u85 Z1158 85),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2939 121),(R Z4042 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4103,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,(R u96 Z1228 96),(R u108 (R u76 Z2264 76) 108),(R u121 Z3137 121)⟩,⟨⟨Z383,Z4167,Z383,Z383⟩,Z1595,Z2421,Z3375⟩,⟨Z734,(R (R Z1844 u44 44) u164 164),Z2659,Z3696⟩,⟨(R u21 Z1046 21),Z2023,Z2841,Z3969⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4119,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u27 Z1358 27),Z2356,Z3204⟩,⟨Z466,Z1725,(R u108 Z2472 108),Z3470⟩,⟨(R (R Z802 u12 12) u32 32),(R u101 Z1898 101),Z2700,Z3817⟩,⟨(R u21 Z1077 21),Z2047,(R (R Z2885 u64 64) u184 184),Z3994⟩⟩,⟨⟨⟨(R u20 Z147 20),Z4135,(R u20 Z147 20),(R u20 Z147 20)⟩,Z1496,Z2377,Z3257⟩,⟨Z618,Z1761,Z2588,Z3547⟩,⟨Z901,(R u101 Z1939 101),Z2770,Z3906⟩,⟨Z1128,(R u57 Z2074 57),(R u57 Z2927 57),Z4010⟩⟩,⟨⟨⟨(R Z326 u5 5),(R Z4151 u124 124),(R Z326 u5 5),(R Z326 u5 5)⟩,(R u96 Z1542 96),Z2398,(R u96 Z3310 96)⟩,⟨Z683,Z1797,Z2643,Z3633⟩,⟨(R (R Z983 u84 84) u91 91),(R u101 Z1986 101),Z2804,Z3949⟩,⟨(R u85 Z1168 85),Z2170,(R u121 Z2945 121),(R Z4046 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4107,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u57 Z1245 57),(R u37 Z2287 37),Z3155⟩,⟨(R Z403 u80 80),(R u96 (R u92 Z1639 92) 96),Z2427,Z3415⟩,⟨Z765,(R u37 Z1875 37),(R u20 Z2663 20),Z3754⟩,⟨(R u21 Z1057 21),Z2028,Z2852,Z3973⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z4123,(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2362,Z3208⟩,⟨Z478,Z1729,(R Z2511 u33 33),Z3489⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1906 37),(R u37 (R u21 Z2720 21) 37),Z3823⟩,⟨(R u21 Z1081 21),Z2052,Z2898,Z3998⟩⟩,⟨⟨⟨(R u20 Z157 20),Z4139,(R u20 Z157 20),(R u20 Z157 20)⟩,Z1510,Z2382,Z3261⟩,⟨(R Z640 u5 5),Z1770,Z2592,Z3601⟩,⟨(R (R Z930 u84 84) u90 90),Z1958,Z2778,Z3910⟩,⟨(R u21 Z1133 21),(R u121 Z2093 121),(R u121 Z2931 121),Z4014⟩⟩,⟨⟨⟨Z336,Z4155,Z336,Z336⟩,(R u27 Z1566 27),Z2402,Z3319⟩,⟨(R (R Z696 u46 46) u142 142),Z1811,Z2647,Z3642⟩,⟨(R u20 Z995 20),(R u101 Z1996 101),Z2813,Z3953⟩,⟨Z1182,Z2188,(R u121 Z3036 121),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4111 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1282 u90 90) u91 91),(R (R Z2299 u46 46) u173 173),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u1 Z408 1),(R u96 (R Z1656 u80 80) 96),Z2435,Z3425⟩,⟨(R (R Z773 u75 75) u80 80),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u20 Z2667 20),Z3767⟩,⟨(R u85 Z1062 85),Z2032,Z2859,Z3977⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4127,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1461 21),Z2369,Z3225⟩,⟨(R Z483 u12 12),(R Z1737 u33 33),Z2548,Z3496⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R Z1931 u46 46) u166 166),(R u101 (R u85 Z2746 85) 101),Z3866⟩,⟨(R u21 Z1085 21),Z2058,Z2908,Z4002⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4143,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1520,Z2387,Z3293⟩,⟨Z648,Z1774,Z2607,Z3606⟩,⟨(R u27 (R u20 Z944 20) 27),(R u37 Z1969 37),Z2793,(R Z3915 u124 124)⟩,⟨(R u21 Z1143 21),Z2117,(R u121 Z2935 121),(R Z4038 u90 90)⟩⟩,⟨⟨⟨(R Z349 u69 69),Z4159,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u27 Z1572 27),Z2411,Z3325⟩,⟨(R (R Z719 u74 74) u80 80),Z1819,(R u20 Z2651 20),Z3651⟩,⟨(R u20 Z1005 20),(R u101 Z2000 101),Z2824,Z3957⟩,⟨(R u20 Z1194 20),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u57 Z3106 57),Z4088⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4098 u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u96 Z1217 96),(R u108 (R u76 Z2256 76) 108),(R u57 Z3124 57)⟩,⟨⟨(R Z375 u136 136),Z4164,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u96 Z1587 96),Z2417,Z3352⟩,⟨Z727,(R Z1841 u164 164),(R u20 Z2656 20),Z3668⟩,⟨(R (R (R u20 Z1015 20) u28 28) u148 148),Z2019,Z2838,Z3962⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4116,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u101 Z2317 101),Z3196⟩,⟨(R u65 Z449 65),Z1712,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3446⟩,⟨Z792,(R u101 Z1894 101),(R (R Z2697 u84 84) u124 124),Z3811⟩,⟨(R u85 Z1073 85),Z2044,(R (R Z2881 u64 64) u184 184),(R Z3984 u90 90)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4132,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1487 85),Z2374,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u27 Z531 27),Z1757,(R (R Z2563 u58 58) u178 178),Z3524⟩,⟨(R u20 Z897 20),(R u101 Z1936 101),Z2767,Z3899⟩,⟨(R u85 Z1110 85),Z2064,(R u57 Z2924 57),Z4007⟩⟩,⟨⟨⟨Z291,Z4148,Z291,Z291⟩,Z1536,Z2392,Z3304⟩,⟨Z672,(R Z1787 u33 33),Z2626,Z3612⟩,⟨Z955,(R u37 Z1974 37),Z2799,Z3942⟩,⟨(R u85 Z1159 85),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),(R u121 Z2940 121),(R Z4043 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4104,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1231 u84 84),(R u108 (R u76 Z2267 76) 108),(R u121 Z3138 121)⟩,⟨(R (R Z400 u68 68) u80 80),Z1599,Z2424,Z3384⟩,⟨Z736,(R u108 Z1849 108),(R u20 Z2660 20),Z3701⟩,⟨(R u21 Z1049 21),Z2024,Z2842,Z3970⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4120,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2358,Z3205⟩,⟨Z469,Z1726,(R Z2485 u80 80),Z3471⟩,⟨Z830,(R u101 Z1901 101),(R u37 (R u21 Z2710 21) 37),Z3820⟩,⟨(R u21 Z1078 21),Z2049,Z2889,Z3995⟩⟩,⟨⟨⟨(R u20 Z151 20),Z4136,(R u20 Z151 20),(R u20 Z151 20)⟩,Z1500,Z2378,Z3258⟩,⟨Z621,Z1762,Z2589,Z3548⟩,⟨Z903,(R u101 Z1940 101),Z2771,Z3907⟩,⟨Z1129,(R u57 Z2076 57),(R u57 Z2928 57),(R Z4011 u124 124)⟩⟩,⟨⟨⟨Z331,Z4152,Z331,Z331⟩,Z1546,Z2399,(R Z3311 u124 124)⟩,⟨Z685,Z1799,Z2644,Z3635⟩,⟨(R u20 Z990 20),(R u101 Z1987 101),Z2806,Z3950⟩,⟨(R u85 Z1169 85),Z2181,(R u121 Z2977 121),(R (R Z4047 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4108,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u57 (R u27 Z1248 27) 57),(R u37 Z2290 37),Z3158⟩,⟨(R (R Z404 u68 68) u80 80),(R u96 (R u92 Z1643 92) 96),Z2428,Z3417⟩,⟨Z766,(R u37 Z1876 37),Z2664,Z3755⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2029,Z2855,Z3974⟩⟩,⟨⟨⟨Z88,Z4124,Z88,Z88⟩,(R u21 Z1449 21),Z2365,Z3209⟩,⟨Z479,Z1732,(R u121 Z2516 121),Z3491⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1908 37),(R u101 (R u85 Z2736 85) 101),Z3824⟩,⟨(R u21 Z1082 21),Z2053,Z2902,Z3999⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4140,(R u20 Z160 20),(R u20 Z160 20)⟩,Z1517,Z2383,Z3262⟩,⟨(R Z644 u5 5),Z1771,Z2593,Z3602⟩,⟨Z936,(R u37 Z1959 37),Z2790,Z3911⟩,⟨(R u21 Z1140 21),(R u121 Z2096 121),(R u121 Z2932 121),Z4015⟩⟩,⟨⟨⟨Z343,(R Z4156 u124 124),Z343,Z343⟩,Z1569,Z2404,Z3321⟩,⟨Z706,Z1813,Z2648,Z3644⟩,⟨(R u20 Z996 20),(R u101 Z1997 101),Z2814,Z3954⟩,⟨(R u20 Z1188 20),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3037 121),Z4082⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4112,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1305,(R u101 Z2304 101),(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R u1 Z414 1),(R u101 (R u65 Z1692 65) 101),Z2444,Z3427⟩,⟨(R Z774 u80 80),(R u101 Z1889 101),Z2674,Z3769⟩,⟨(R u85 Z1064 85),Z2033,Z2862,(R Z3978 u124 124)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4128,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1462 21),Z2370,Z3227⟩,⟨(R u27 Z524 27),Z1750,Z2551,Z3517⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1932 101),Z2753,Z3868⟩,⟨(R u85 Z1106 85),Z2059,Z2909,Z4003⟩⟩,⟨⟨⟨Z284,Z4144,Z284,Z284⟩,(R Z1521 u32 32),Z2388,(R u96 Z3294 96)⟩,⟨Z657,Z1775,(R (R Z2615 u59 59) u179 179),Z3608⟩,⟨(R u27 (R u20 Z945 20) 27),(R u37 Z1970 37),Z2794,Z3916⟩,⟨(R u21 Z1144 21),Z2126,(R u121 Z2936 121),(R Z4039 u90 90)⟩⟩,⟨⟨⟨(R Z352 u69 69),Z4160,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1573,Z2412,Z3326⟩,⟨(R (R Z720 u74 74) u80 80),Z1822,Z2652,Z3661⟩,⟨(R (R (R u20 Z1010 20) u28 28) u148 148),Z2009,Z2829,(R Z3958 u124 124)⟩,⟨(R u20 Z1195 20),(R Z2222 u75 75),(R u57 Z3111 57),Z4090⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
