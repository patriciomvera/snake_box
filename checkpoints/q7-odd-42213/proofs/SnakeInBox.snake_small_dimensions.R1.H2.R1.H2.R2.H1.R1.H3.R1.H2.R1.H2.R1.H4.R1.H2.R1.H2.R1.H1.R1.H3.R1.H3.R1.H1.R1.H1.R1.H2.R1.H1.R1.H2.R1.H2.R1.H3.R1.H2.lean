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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126459138850916) (lf 57349) (lf 57349)) (lf 16174686381) (lf 14967070875) (lf 69827176546366)) (node (lf 96217938911367) (lf 140200551866527) (lf 13060772241828668530722) (lf 3244337)) (node (lf 103364630364300) (lf 745549) (lf 1941739) (lf 116557896908816)) (node (lf 57177826164744) (lf 101553901350691461298487312) (lf 9445818464107209818288) (lf 17046986878))) (node (node (node (lf 873787397950718084) (lf 1925240) (lf 873787397950718084) (lf 873787397950718084)) (lf 4228276247) (lf 5704884253) (lf 17249067233)) (node (lf 1204243) (lf 55531042054213) (lf 9003074085041038983332) (lf 3293509)) (node (lf 122058542669978) (lf 7315529805) (lf 139104396091621) (lf 117658213859356)) (node (lf 1053944579064430754) (lf 8855446076609906966728) (lf 2023651) (lf 14362894422))) (node (node (lf 2617319431) (lf 12550824091) (lf 52232909938719) (lf 3211529)) (node (lf 10182836931262867980292) (lf 8412634141899923931268) (lf 62129454243941) (lf 3277149)) (node (lf 1859747) (lf 6375989319) (lf 69826572574767) (lf 125354929586206)) (node (lf 8707709976289488437388) (lf 14430134419) (lf 8389615707) (lf 15772221512))) (node (node (lf 9887797121271134789636) (lf 16980091053) (lf 122610245099679) (lf 3178785)) (node (lf 120407194837147) (lf 127008023109831) (lf 66528037642313) (lf 3244399)) (node (lf 843815) (lf 16040714383) (lf 9372026984762365821102) (lf 15033172003)) (node (lf 16040452263) (lf 51682885550102) (lf 68727664902204) (lf 125358687682646)))) (node (node (node (node (lf 286727) (lf 15301804132) (lf 286727) (lf 286727)) (lf 3959857203) (lf 8389402715) (lf 140203773386943)) (node (lf 927837191354310790) (lf 2105535) (lf 59930162520101) (lf 3244349)) (node (lf 12617752716) (lf 1679555) (lf 1941613) (lf 15771762704)) (node (lf 385059) (lf 132506252353743) (lf 1007699) (lf 14362001460))) (node (node (node (lf 4630585349) (lf 17047576702) (lf 4630585349) (lf 4630585349)) (lf 4161159190) (lf 12839492374438240419868) (lf 17248952545)) (node (lf 1812127763) (lf 55531042021381) (lf 61029808136231) (lf 3342663)) (node (lf 53328528793617) (lf 630797) (lf 139104396091565) (lf 10469859356)) (node (lf 7315267629) (lf 8855446076609772716176) (lf 2056403) (lf 1597547))) (node (node (lf 4765048839) (lf 33539064504349) (lf 69825364418591) (lf 3244303)) (node (lf 5838659603) (lf 56630151028807) (lf 66528037642343) (lf 3342687)) (node (lf 3557072901) (lf 6375989263) (lf 110621361578709332567638062) (lf 10604183582)) (node (lf 7449485359) (lf 5704933397) (lf 114248139091603012690067514) (lf 139651399532616))) (node (node (lf 95118293049477) (lf 4228341791) (lf 140202699579551) (lf 3293473)) (node (lf 120409073901723) (lf 1646665) (lf 132506789404901) (lf 3252619)) (node (lf 127005338427527) (lf 62128917192783) (lf 508967238281003088) (lf 15436374118)) (node (lf 8781505959783715618958) (lf 1761493) (lf 1153060609606975724) (lf 131955757547606)))) (node (node (node (node (lf 1204357) (lf 15772467302) (lf 1204357) (lf 1204357)) (lf 102266595197074) (lf 8389353501) (lf 9445881521099197104318)) (node (lf 2951695242168969052172) (lf 140750240579760) (lf 486445941139456036) (lf 3162431)) (node (lf 52229017165847) (lf 1794255) (lf 68727060930637) (lf 139647641436176)) (node (lf 1417379) (lf 114912724066449) (lf 679987) (lf 876596))) (node (node (node (lf 4630814725) (lf 16912449656) (lf 4630814725) (lf 4630814725)) (lf 4228358203) (lf 69825498701915) (lf 3195139)) (node (lf 14161240211) (lf 125907840344261) (lf 495453140528185382) (lf 3260747)) (node (lf 1335331) (lf 15906480325) (lf 8855504637150434525356) (lf 138548935098396)) (node (lf 7315365933) (lf 5704933395) (lf 16980549861) (lf 16913031292))) (node (node (lf 108862792384647) (lf 68723570810909) (lf 140202833862875) (lf 3326229)) (node (lf 5838659591) (lf 56629748359175) (lf 8121032807) (lf 3309923)) (node (lf 55528894275589) (lf 14966989007) (lf 132507192058031) (lf 1335348)) (node (lf 4228243471) (lf 1761367) (lf 17114816731) (lf 126458065109076))) (node (node (lf 918828892453707908) (lf 8523341871) (lf 9371954918371161129118) (lf 3326245)) (node (lf 1946378261) (lf 44535120437257) (lf 128108541542600) (lf 3309947)) (node (lf 7046750245) (lf 44535388905489) (lf 508966138500743216) (lf 1925283)) (node (lf 62125695688721) (lf 1745097) (lf 1139548161054703804) (lf 125359358771296)))) (node (node (node (node (lf 1335431) (lf 139653412798566) (lf 1335431) (lf 1335431)) (lf 32988906012692) (lf 8389402701) (lf 141304359002337)) (node (lf 936845489248256140) (lf 1859779) (lf 9003074085041039229092) (lf 3350935)) (node (lf 122606218076303) (lf 1053962173398220994) (lf 68726792429613) (lf 10469408796)) (node (lf 1532079) (lf 132506252353737) (lf 2007267) (lf 16912449588))) (node (node (lf 13221798021) (lf 4501284810151336230938) (lf 69825498701903) (lf 3293443)) (node (lf 29139004465157) (lf 125908377247941) (lf 9076843046387410583718) (lf 3342673)) (node (lf 811043) (lf 1695823) (lf 69826572574823) (lf 109961766567966)) (node (lf 15906218149) (lf 14430150867) (lf 17114783959) (lf 123158724870216))) (node (node (lf 40133315338245) (lf 12685107357) (lf 140202833862863) (lf 3277079)) (node (lf 32437673631771) (lf 12027736546106405347334) (lf 7584161893) (lf 3260781)) (node (lf 1368103) (lf 16040714439) (lf 140203773452495) (lf 14227767331)) (node (lf 11879702671) (lf 52232641372183) (lf 8389615725) (lf 14228062292))) (node (node (lf 113809185431687) (lf 17114325179) (lf 53332622835744) (lf 3260715)) (node (lf 2214830093) (lf 468418346611163144) (lf 893035) (lf 10939924496)) (node (lf 7046832165) (lf 62127843385361) (lf 132507057856689) (lf 1335416)) (node (lf 11216124826914795126800) (lf 778331) (lf 69827243663423) (lf 131956428636256))))) (node (node (node (node (node (lf 155653) (lf 15301697636) (lf 155653) (lf 155653)) (lf 16174686353) (lf 14698569883) (lf 69827176415294)) (node (lf 113810124955783) (lf 140200551768223) (lf 15504023779) (lf 3260721)) (node (lf 10537353356) (lf 745551) (lf 1958123) (lf 117657408552976)) (node (lf 385069) (lf 123709085573321) (lf 9445818464106941382832) (lf 1597492))) (node (node (node (lf 1089541) (lf 16912449643) (lf 1089541) (lf 1089541)) (lf 3422871575) (lf 8389304349) (lf 141304224686305)) (node (lf 1543675923) (lf 46734143692805) (lf 1892455) (lf 3342661)) (node (lf 999903581552459918) (lf 630853) (lf 132507057823949) (lf 123155772080156)) (node (lf 1417261) (lf 8265082710607389065360) (lf 2023635) (lf 15033983072))) (node (node (lf 4764803079) (lf 16845856923) (lf 69825364451359) (lf 3178765)) (node (lf 10182981046450943836164) (lf 8412670170696942895236) (lf 66527500755045) (lf 3342685)) (node (lf 1351717) (lf 7449731143) (lf 69826438291535) (lf 126454441230366)) (node (lf 1433647) (lf 14698569875) (lf 8389615675) (lf 131954818023496))) (node (node (lf 86321394720901) (lf 16980091037) (lf 140202699612319) (lf 3211553)) (node (lf 102814874558611) (lf 127008023044231) (lf 8121098345) (lf 3285391)) (node (lf 6912532487) (lf 1712209) (lf 1974385) (lf 15033720928)) (node (lf 12819226767) (lf 16577716439) (lf 141304224768237) (lf 126458199326806)))) (node (node (node (node (lf 286739) (lf 138553766936676) (lf 286739) (lf 286739)) (lf 3557187603) (lf 6510305309) (lf 9445881521099734106334)) (node (lf 1187857) (lf 1548465) (lf 55531981545509) (lf 3277117)) (node (lf 1302559) (lf 1794253) (lf 68727060930661) (lf 131951059927056)) (node (lf 483375) (lf 123709085573265) (lf 1007667) (lf 15033172020))) (node (node (node (lf 1409392645) (lf 16107110512) (lf 1409392645) (lf 1409392645)) (lf 3355754518) (lf 12839492371139302883356) (lf 1157564759124345056)) (node (lf 5570224147) (lf 11953868503918762827780) (lf 495453140528414790) (lf 3162443)) (node (lf 53328528777233) (lf 14027432133) (lf 132507057627309) (lf 15771861020)) (node (lf 4094009381) (lf 1728595) (lf 1859795) (lf 1925315))) (node (node (lf 11208351879) (lf 68723570860085) (lf 69825364353055) (lf 3178773)) (node (lf 2080563207) (lf 43435608825863) (lf 62129454243913) (lf 3162467)) (node (lf 6778429477) (lf 7449731087) (lf 110621361574202983892762670) (lf 138549069316126)) (node (lf 4228243495) (lf 5704818709) (lf 17114833147) (lf 117661971955796))) (node (node (lf 112710479093893) (lf 8523341883) (lf 140202699514015) (lf 3326241)) (node (lf 981886983818403986) (lf 44535120453701) (lf 128108608659657) (lf 3187075)) (node (lf 95668720124038) (lf 53331750412305) (lf 508967238281003056) (lf 876579)) (node (lf 1450033) (lf 1843415) (lf 9445872513900345131196) (lf 14362280022)))) (node (node (node (node (lf 1335429) (lf 131956831289446) (lf 1335429) (lf 1335429)) (lf 33538661834773) (lf 6510256205) (lf 9445881518900173848766)) (node (lf 97316511015053) (lf 1614019) (lf 468429893160960036) (lf 3211583)) (node (lf 52231030431771) (lf 1925327) (lf 68727060930605) (lf 86871887822876)) (node (lf 1532077) (lf 132506252353741) (lf 67076786634802) (lf 1925172))) (node (node (node (lf 2508919334607006007301) (lf 17046683768) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 4094124083) (lf 53332690001999) (lf 3227907)) (node (lf 29139004465171) (lf 112713432342661) (lf 9076870068535266394310) (lf 3293515)) (node (lf 303139) (lf 13758931085) (lf 9298240007368015970476) (lf 139648446742556)) (node (lf 15906250925) (lf 6107619411) (lf 16980549845) (lf 17047249022))) (node (node (lf 1140924423) (lf 68723570745373) (lf 123710025195679) (lf 3162391)) (node (lf 10256777031044682629126) (lf 56630687948871) (lf 7047274569) (lf 3342691)) (node (lf 88255274414894044026257412) (lf 16040730831) (lf 140203907735759) (lf 1597603)) (node (lf 7449600047) (lf 52232641470535) (lf 17114816699) (lf 14227955796))) (node (node (lf 1171471) (lf 8523341855) (lf 1843297) (lf 3162411)) (node (lf 4093878299) (lf 468418346611163204) (lf 131957033582792) (lf 3342715)) (node (lf 3288653833) (lf 62128917192781) (lf 132507192107185) (lf 16107044899)) (node (lf 3288702993) (lf 1843401) (lf 1153060609204256956) (lf 126458870415456)))) (node (node (node (node (lf 1597575) (lf 16107044971) (lf 1597575) (lf 1597575)) (lf 29140413874196) (lf 6510190621) (lf 17249067261)) (node (lf 936845489248256140) (lf 1613893) (lf 8707908163813707907236) (lf 3178821)) (node (lf 122608365592731) (lf 1679437) (lf 110016382146554406048989228) (lf 13087506460)) (node (lf 1925295) (lf 123709085524113) (lf 2007251) (lf 17046683700))) (node (node (lf 107763146522757) (lf 12819341499) (lf 53332689936415) (lf 3326211)) (node (lf 46731190509573) (lf 125907840311429) (lf 9076870068535266164902) (lf 3227987)) (node (lf 1351843) (lf 5436465223) (lf 62129856897103) (lf 116558836432926)) (node (lf 12684992653) (lf 14698586323) (lf 16577781975) (lf 125357748158536))) (node (node (lf 4899020805) (lf 16980091067) (lf 123710025097375) (lf 3162395)) (node (lf 10404368998033204142098) (lf 12027736550504854511622) (lf 66527500738633) (lf 3309933)) (node (lf 385063) (lf 13893165199) (lf 140203773452463) (lf 14228414548)) (node (lf 16040468655) (lf 51682885648454) (lf 68727732019261) (lf 138552693194836))) (node (node (lf 96217938927759) (lf 12819226783) (lf 140752589668560) (lf 3309867)) (node (lf 4093911069) (lf 468418346611146760) (lf 909419) (lf 9664102416)) (node (lf 57177826181156) (lf 62128917192721) (lf 9445818464107210014928) (lf 16912449571)) (node (lf 11879702673) (lf 1007707) (lf 69827243532351) (lf 15033368672))))) (node (node (node (node (node (lf 286725) (lf 15772450916) (lf 286725) (lf 286725)) (lf 1080961229026328720) (lf 1126021967331868826) (lf 69826371108926)) (node (lf 113811198828687) (lf 1564861) (lf 1876069) (lf 3178813)) (node (lf 12617752730) (lf 1486246157188972620) (lf 1925347) (lf 123154966773776)) (node (lf 368675) (lf 132505178595529) (lf 9445818463007429755056) (lf 13422362676))) (node (node (node (lf 1409359877) (lf 16913358972) (lf 1409359877) (lf 1409359877)) (lf 4228177943) (lf 8389238813) (lf 17249050865)) (node (lf 3422724115) (lf 55530236715013) (lf 61029808365639) (lf 3211591)) (node (lf 122058542669966) (lf 7315497029) (lf 132507057823917) (lf 125354795368476)) (node (lf 3288703013) (lf 8855378520966094717072) (lf 2023603) (lf 15302418532))) (node (node (lf 2617434119) (lf 9224227824150620029082) (lf 69825364418639) (lf 3244301)) (node (lf 2080563219) (lf 1630279) (lf 57731273498697) (lf 3211615)) (node (lf 3557138469) (lf 5302181903) (lf 69826438291503) (lf 15771877406)) (node (lf 3288719399) (lf 1744981) (lf 8523833435) (lf 13422755912))) (node (node (lf 95118293082253) (lf 139100905906333) (lf 140202699579599) (lf 3244321)) (node (lf 120407060603027) (lf 7896134315035445444742) (lf 7584161865) (lf 3309935)) (node (lf 6912598055) (lf 53331750412361) (lf 62129856946257) (lf 15301640227)) (node (lf 16040583343) (lf 1108007568553951430) (lf 139105067180221) (lf 14362173526)))) (node (node (node (node (lf 1161947396767268868) (lf 139653278580836) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 483379) (lf 8389353557) (lf 9445881521099734106302)) (node (lf 2951623176328392572936) (lf 2105533) (lf 59930162274341) (lf 3309885)) (node (lf 18144022421519) (lf 1925325) (lf 62129722662989) (lf 9664659472)) (node (lf 483363) (lf 123709085556937) (lf 811091) (lf 15301640244))) (node (node (node (lf 2483200005) (lf 138554572243056) (lf 2483200005) (lf 2483200005)) (lf 4161060886) (lf 1826911) (lf 3162371)) (node (lf 3025491222364862709779) (lf 11953940561512800755716) (lf 495453140528414758) (lf 3195211)) (node (lf 1297054836638056464) (lf 15906513101) (lf 139104127590605) (lf 131951865233436)) (node (lf 7315234853) (lf 5839167571) (lf 1859763) (lf 16107724912))) (node (node (lf 13355835527) (lf 33538661785629) (lf 105784551419033653416149022) (lf 3227925)) (node (lf 47830836371463) (lf 56630687899719) (lf 7584161895) (lf 3195235)) (node (lf 6778298373) (lf 4058707078566841466894) (lf 140203907735783) (lf 139648580960286)) (node (lf 3154436111) (lf 46734747664404) (lf 16980599003) (lf 123159530176596))) (node (node (lf 112711552966797) (lf 69823216705567) (lf 9371954918371161194702) (lf 3227941)) (node (lf 981886983952621714) (lf 40136939708425) (lf 132506789404873) (lf 3219847)) (node (lf 3288653861) (lf 53331750395977) (lf 4169459615997977296944) (lf 1925155)) (node (lf 3288719377) (lf 1761481) (lf 1153060609606975676) (lf 138552827412566)))) (node (node (node (node (lf 1597573) (lf 15436021862) (lf 1597573) (lf 1597573)) (lf 33538661720085) (lf 8389402709) (lf 9408965512754617893054)) (node (lf 96766755192972) (lf 1630403) (lf 486445941139210276) (lf 3277119)) (node (lf 52231030431767) (lf 1794243) (lf 62129722466349) (lf 10469269532)) (node (lf 1925293) (lf 123709085556881) (lf 2023669) (lf 16107044916))) (node (node (node (lf 11074117765) (lf 139654889193596) (lf 11074117765) (lf 11074117765)) (lf 8254890043) (lf 69825498701911) (lf 3252619)) (node (lf 46731190509587) (lf 125908377215173) (lf 9076870068535266394278) (lf 3342667)) (node (lf 319523) (lf 15906480269) (lf 9298226494919463764140) (lf 10940039198)) (node (lf 12684992677) (lf 5839151123) (lf 16443547861) (lf 116561655005256))) (node (node (lf 4899020807) (lf 11658617006051033448476) (lf 140202833862871) (lf 3211543)) (node (lf 1269787) (lf 56630687883271) (lf 66528037642341) (lf 3178861)) (node (lf 125905692565637) (lf 14027448463) (lf 140203907735727) (lf 13422362659)) (node (lf 4058562945784431820814) (lf 52232641470487) (lf 9372081034554964132026) (lf 15772319828))) (node (node (lf 9961593105864873598982) (lf 11732696719070832476190) (lf 6510338129) (lf 3195179)) (node (lf 33537319477269) (lf 3837283095438648967176) (lf 131957033566408) (lf 85771570872336)) (node (lf 7046832167) (lf 62128917192777) (lf 132507192074417) (lf 16107462768)) (node (lf 7583703085) (lf 123159665344712) (lf 2089087) (lf 15033262176)))) (node (node (node (node (lf 1335443) (lf 16108052592) (lf 1335443) (lf 1335443)) (lf 32988905898004) (lf 8389402653) (lf 141304358904033)) (node (lf 114361021636750) (lf 46734412161093) (lf 9003056068993060733092) (lf 3227973)) (node (lf 104464276209806) (lf 5436448837) (lf 110016824881924623630434348) (lf 109961632350236)) (node (lf 1532067) (lf 132505178546321) (lf 2007219) (lf 13423370312))) (node (node (lf 1105927) (lf 12685107379) (lf 69825498701855) (lf 3350935)) (node (lf 46732801187861) (lf 125908377182341) (lf 9076870067985174806694) (lf 3277139)) (node (lf 1368227) (lf 6376005711) (lf 62129856897071) (lf 117658348077086)) (node (lf 15906349229) (lf 14295916691) (lf 2056315) (lf 126457259802696))) (node (node (lf 4899086345) (lf 139100906021021) (lf 140202833862815) (lf 3277083)) (node (lf 87421711769747) (lf 127007486189767) (lf 8121032805) (lf 3342701)) (node (lf 6912598055) (lf 16040845519) (lf 131407143362735) (lf 14362001443)) (node (lf 12819226791) (lf 51682885648406) (lf 8389615677) (lf 139652204838996))) (node (node (lf 113810124972175) (lf 17114325167) (lf 1859683) (lf 3326251)) (node (lf 4093878293) (lf 14027399367) (lf 876643) (lf 13087408144)) (node (lf 57177155076104) (lf 101553901350691461298487368) (lf 9445818464107210014896) (lf 16912769148)) (node (lf 16174686383) (lf 6376087635) (lf 69826438225983) (lf 138553498501216))))) (node (node (node (node (node (lf 155655) (lf 131956697071716) (lf 155655) (lf 155655)) (lf 434227) (lf 6510305365) (lf 572024230268092478)) (node (lf 927837190414786694) (lf 1564849) (lf 59930162520133) (lf 3195197)) (node (lf 103364630364300) (lf 1695949) (lf 2056427) (lf 125353990062096)) (node (lf 483373) (lf 114912858284177) (lf 1007715) (lf 14227767348))) (node (node (node (lf 2483101701) (lf 17046683755) (lf 2483101701) (lf 2483101701)) (lf 4161159206) (lf 12839366270349736509468) (lf 17249050849)) (node (lf 5570207763) (lf 55531042086981) (lf 61029808365607) (lf 3227975)) (node (lf 53328528793629) (lf 893005) (lf 139104396091597) (lf 126454307012636)) (node (lf 4094042157) (lf 8855446076609906933904) (lf 2056419) (lf 15436636262))) (node (node (lf 4764917767) (lf 1548349) (lf 52232641437727) (lf 3211535)) (node (lf 47830836371475) (lf 47834058006599) (lf 7047274597) (lf 3318163)) (node (lf 6778363941) (lf 7449862223) (lf 110620845065368920025317422) (lf 131951999451166)) (node (lf 4228259887) (lf 5704933445) (lf 8523833403) (lf 138551887888456))) (node (node (lf 112710479126669) (lf 1564735) (lf 122609976598687) (lf 3277089)) (node (lf 120409073885339) (lf 8486430125394151096454) (lf 8121032777) (lf 3342703)) (node (lf 6912532487) (lf 62127843434569) (lf 62129722499121) (lf 15302156388)) (node (lf 16040452239) (lf 15101255893) (lf 141304224653501) (lf 15772336214)))) (node (node (node (node (lf 1106053) (lf 15435915366) (lf 1106053) (lf 1106053)) (lf 417811) (lf 6107602973) (lf 9445881521099733975230)) (node (lf 2951695233922430500872) (lf 2105521) (lf 486445941139456068) (lf 3326269)) (node (lf 34636831121431) (lf 1695939) (lf 62129722662957) (lf 138548129792016)) (node (lf 10994736881380318609442) (lf 132505178579145) (lf 811059) (lf 15435874356))) (node (node (node (lf 4630683653) (lf 139654083887216) (lf 4630683653) (lf 4630683653)) (lf 1531963) (lf 53332690034775) (lf 3187075)) (node (lf 12013756563) (lf 11953940565911115702276) (lf 468430992672604198) (lf 3244363)) (node (lf 1297089471455674396) (lf 14027432077) (lf 139104127590573) (lf 10469965852)) (node (lf 4094009357) (lf 6107603027) (lf 9224480056518695862450) (lf 1597560))) (node (node (lf 13356032135) (lf 68723570810925) (lf 105785658228184424664121374) (lf 3277077)) (node (lf 5838725143) (lf 47833655336967) (lf 66527500755017) (lf 3228003)) (node (lf 55528894341157) (lf 14027448519) (lf 132507192058063) (lf 426019)) (node (lf 7449468967) (lf 134154714497220) (lf 16980598971) (lf 125358553464916))) (node (node (lf 918828891648401540) (lf 4228243487) (lf 8265145767599913156766) (lf 3309861)) (node (lf 1286173) (lf 44535120453641) (lf 132506789388489) (lf 3277179)) (node (lf 2617548809) (lf 62127843418185) (lf 508967238012370992) (lf 1335403)) (node (lf 7583703087) (lf 1843413) (lf 1153060609606910140) (lf 139652339056726)))) (node (node (node (node (lf 1204359) (lf 138553901154406) (lf 1204359) (lf 1204359)) (lf 32988906012708) (lf 6510256157) (lf 141304359002353)) (node (lf 114358941237388) (lf 1728707) (lf 9003074085041039229124) (lf 3326271)) (node (lf 3468132018089646800910) (lf 1925339) (lf 68726792429645) (lf 10940022812)) (node (lf 1433763) (lf 132505178579089) (lf 2056437) (lf 983092))) (node (node (lf 13221601413) (lf 8254906427) (lf 53332690001951) (lf 3260675)) (node (lf 46732801122323) (lf 125907571875973) (lf 8781695141208057757862) (lf 3178833)) (node (lf 417827) (lf 1062963875027648652) (lf 1957999) (lf 10603626526)) (node (lf 11611185293) (lf 12470404365078758055954) (lf 17114783975) (lf 117661166649416))) (node (node (lf 1140924421) (lf 11658900734477227884572) (lf 123710025162911) (lf 3227927)) (node (lf 17044376608787) (lf 12027664488512367419398) (lf 62129454227529) (lf 3244397)) (node (lf 94569074278532) (lf 14966972615) (lf 132507191861423) (lf 13423108168)) (node (lf 11879702695) (lf 47834326425623) (lf 2072701) (lf 131955623329876))) (node (node (lf 87420906365063) (lf 12819325087) (lf 6510338081) (lf 3244331)) (node (lf 2214830101) (lf 468414498119122952) (lf 1925227) (lf 86871082516496)) (node (lf 3288637449) (lf 53331750363153) (lf 132507191877809) (lf 983075)) (node (lf 7583703057) (lf 1794139) (lf 69827243663455) (lf 15772418144)))) (node (node (node (node (lf 1597587) (lf 983147) (lf 1597587) (lf 1597587)) (lf 4228276263) (lf 8389304397) (lf 17249067249)) (node (lf 114361021636748) (lf 55530505183301) (lf 9003074083391570215076) (lf 3260741)) (node (lf 122056462254222) (lf 663629) (lf 110016824868412175078228012) (lf 116558702215196)) (node (lf 1925307) (lf 132506252353681) (lf 2056439) (lf 14228676692))) (node (node (lf 1543577607) (lf 12819325083) (lf 69825364451415) (lf 3178761)) (node (lf 46732801122309) (lf 7822338331541218279556) (lf 1908841) (lf 3178845)) (node (lf 1466531) (lf 7449747535) (lf 69826572574799) (lf 123155906297886)) (node (lf 15906218125) (lf 14698602707) (lf 8523849851) (lf 13422649416))) (node (node (lf 9740205138888510980100) (lf 12684992669) (lf 140202699612375) (lf 3326235)) (node (lf 102815008792731) (lf 127008023060679) (lf 7047258185) (lf 3211631)) (node (lf 319495) (lf 14966972559) (lf 8855513644349823500462) (lf 14362632278)) (node (lf 11745419407) (lf 47834259308566) (lf 8389500989) (lf 123159664394326))) (node (node (lf 113811198713999) (lf 17114325151) (lf 6913040483) (lf 3178801)) (node (lf 103914386186381) (lf 647245) (lf 1007723) (lf 109960827043856)) (node (lf 57177826181128) (lf 101553310987325458780586000) (lf 8892402629997261095088) (lf 17046683683)) (node (lf 11879686289) (lf 8255168603) (lf 69827176546398) (lf 139653010145376))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf6a2e4c4ff0b91 0x10cc1ed4837859a 0x16fc301483985a6 0xf7241ec2731077) (w 0x135c24a483f875a 0x682420c50b0542 0x180a13cc27904fa 0x165c2f748438b12)) (q (w 0x163c11545ef8be6 0xb341f045f3895e 0x211e21e883c908b 0x126e24d85990941) (w 0x9c4250c15b044d 0x18cc31a8677031e 0x79c0434849801a 0x213629c86009097))) (q (q (w 0x213e2d185a90c15 0x8a2428c59107b9 0x21560678853840e 0x215e2d985cb0bd1) (w 0x1f5c3ed85210f9d 0x9dc13d81a090b3 0x21761f887d890b7 0x217e3fd83f30f89)) (q (w 0x1e14430c3f10f0d 0x172c30d85ec90c7 0x219e37686ac90cb 0x17b236cc6e30db1) (w 0xa0c0d048698b96 0x1ee41f887cc90d7 0xfcc1f787b490db 0x15ba436c86d10df)))) (q (q (q (w 0xfb43ef48718992 0xfcc3db48738f72 0x20ca439c87307d6 0x125a43ac8310c36) (w 0x16242ff48778a42 0x17aa43dc3db10f3 0x1864434487d8b96 0x1f5413c87dc8c33)) (q (w 0x734113487f8eb6 0x81c10d41cd83a2 0x220629085ee83a3 0x1aca441c5b30fb1) (w 0x63c182867b0d8e 0xd141a5887a910b 0x21ee2aa857c8697 0x19f60c7863d0cf9))) (q (q (w 0x124a443c27f0249 0x173c0d048898b1e 0x195e37486569117 0x1ebe3bc87af0041) (w 0x1faa446c5270bdd 0x17ba447c7c507da 0xeb41e648918a12 0x22562e286029127)) (q (w 0x15f244bc5cd0809 0x16441e648998a42 0x19ee33d818e9137 0x3961e180e50809) (w 0xf721e1c45d110d 0x100423648879086 0x49408e8357113b 0x228615a849c913f))))) (q (q (q (q (w 0x151c18288670dbd 0x229614d82f29147 0x18ca453c5cb0c15 0x3433b88a98dd2) (w 0x3445486ae9157 0x81c10b48a9860a 0x22be37486ae915b 0x1012458c43507b5)) (q (w 0x81c113440581c2 0x97413281a09167 0x99631e863a84bb 0x136431dc14b02f5) (w 0x22d62e685ae8c7b 0x22de0a584df0925 0xf6a45cc2470521 0x6cc2bd48bb875a))) (q (q (w 0x174c0d048bd8b06 0x23061bd8478917f 0x18ce31a86330019 0x18d60ee81d70521) (w 0x15f42c1832d0a69 0x230e06f81208a6b 0x23163c282a10f19 0x231e1ba84e505f1)) (q (w 0x63a464c0df020d 0xdd417948ab9156 0x19de33b818e9197 0xc12466c58f044d) (w 0x135c17946af8d5e 0x226c10d48cf8542 0x2be057821091a3 0x8461ba837b0dfd)))) (q (q (q (w 0x180a469c0630211 0x18b400648d58b16 0x374090462d8c5e 0x22fe28388be8c5f) (w 0x22c246bc5cb0c19 0x81c11548d9875a 0xf7c2c8822a91b7 0x237e06e810491bb)) (q (w 0x196a470c0650135 0xa0430a465b8dd6 0x27403383a091c7 0xcbc1d048e5812a) (w 0x412473c09d012a 0x2f410c48e981c2 0xdd417c48eb84a2 0x90c12085ae91db))) (q (q (w 0x144c12785e091df 0xc1443386c491e3 0x174e2e988e290cf 0x17fa471c1df010d) (w 0xcc424c48f38a82 0x163c24848f5893a 0x15f247cc21b11ef 0x22247dc583065a)) (q (w 0x14e42ff48fd83be 0x2406032810891ff 0x682481c55b0341 0x183a482c25904be) (w 0xa6c24f490788ba 0xd661ac85609213 0x2212485c1b70211 0x12ba2a2c5430a8a)))))) (q (q (q (q (q (w 0x584258490d8b1a 0x2446224883c921f 0x17fa489c2ef0add 0x23141e649158b7e) (w 0x178248bc2e9075a 0xb1425e49198a16 0xbea48ec5371237 0x248602e891f86f2)) (q (w 0xf7a0f4c07b03d1 0x37c1224923921a 0x249e14d8492924b 0x412494c5370965) (w 0x13443de492b81be 0x14842f5492d89ce 0x1f5c29c87d0925f 0x1fa416687c29263))) (q (q (w 0x24d621681249267 0xbea49bc4bd09e5 0x16ec25e49398536 0x996132800c9277) (w 0xbea49ec5b70969 0x1374403493f80ba 0x7dc388494189c6 0x33c3a34943905e)) (q (w 0x251e16684b0928b 0x25261bc85390add 0x15aa4a5c47f0959 0xd4084494d8a72) (w 0x254623f84ae929f 0x16f42f84953859a 0x22fc30649558a12 0x1c040fb87d692af)))) (q (q (q (w 0x1f0c0fb86fe92b3 0x201c0fb870692b7 0x98412d81a092bb 0x24a6162892892bf) (w 0x12f24b0c4830965 0x16fc30049638a6e 0x183c2aa88be92cb 0x22bc34e49678c26)) (q (w 0x1f0a457c2ad060a 0x259a4b4c4e709c6 0x16dc2a685d310d6 0x21ae2d3849e8ba7) (w 0xa04307496b8bd2 0x184a4b6c8bf0342 0x202a308c6110b3e 0x212a309c7c70542))) (q (q (w 0x12c47e484b86c2 0x12e02588e291fb 0x157a2eac5070ba9 0xa54173455f8a06) (w 0xb9614a82e485cf 0xb0215fc293057d 0xa4c16142c18526 0x5ae09e816a8587)) (q (w 0x14c22b0c5030ac1 0x140429945318a02 0x55e09d81568a67 0xd62057c241015d) (w 0x13e428f42418a06 0x147627c851c86b3 0x152228dc4f90a35 0x13ec2a5451f89f6))))) (q (q (q (q (w 0x151e27d85468a93 0x54a240c4fd0901 0x16d445041538266 0x228626289528a97) (w 0xd2a471c5b112d5 0x13ec2a2434b888a 0x252626589488a8b 0x32424c1331091)) (q (w 0x18c400646398c72 0x3631b800c8c63 0x63a31bc673031d 0x19e40c746738cea) (w 0x19d63558304831f 0xc1233cc6ad0609 0x1acc18246ab8d62 0xc1635a83048d5b))) (q (q (w 0xeda358c6bb076d 0x1b3c24043b78d7a 0x1ad636984808d67 0x120235dc6cd0901) (w 0x1b2c24046bd8da2 0x1b2e37785c88903 0x1722366c6f30b91 0x1bac34845c98de2)) (q (w 0x194e37586528d23 0x19d231bc6eb0c6d 0x1bac24046758dd6 0x1a1e37686868903) (w 0x19ca318c6ed0c61 0x1bb433c46738dda 0x1aee37686ba8cf3 0x19b2326c6e90c99)))) (q (q (q (w 0x1ba434e466d8dd2 0x1a9e37486a68d3b 0x1aca358c6e90d61 0x1b8c34f46b38dd2) (w 0x1a0e37186828d3f 0x63a006c6e30019 0x1b8c355418f8dc6 0x19a636386688d57)) (q (w 0x18e2350c6c70d41 0x1b1c35646398d8e 0x1a5e34c86968d5b 0x197a338c6990ce1) (w 0x1a64328465f8d32 0x1a3e34c868e8ca3 0x82335c6990cd5 0xc3c01046998f56))) (q (q (w 0xa5e14b8020861f 0x82149c2930041 0xa5401046c78f52 0xa6614c8020852b) (w 0x82184c3090041 0x1e940104315862a 0x1b463ce80208d9f 0x82369c79f0041)) (q (w 0x1ecc01046e38f62 0x1bae3d680208dd3 0x82376c7a10041 0x1e8c01046ef8f4e) (w 0x1bce3c180208de3 0x8237ec6fd0041 0x7c18c40218e36 0x1c6e3a98318803f))))))) (q (q (q (q (q (q (w 0xc6200ac0150631 0x1dc438d401b8036 0x1a663b886988633 0x1b1a057c13f015d) (w 0x50414c46c78ede 0x1ad609c86b48533 0x120235ec1390d79 0x4e435d44818272)) (q (w 0x1ace09c86b28d77 0x1b42367c7670d9d 0x1d6c36946d18eae 0x1b8e3be86e28da7) (w 0x1baa374c7810dd1 0x1d7c37646eb8eea 0x1bbe3b486ee8ddb 0x1bca378c7630de1))) (q (q (w 0x1be437e46f38ea2 0x8638b80208df3 0x23e237ec4e51241 0x142424f471b8296) (w 0x1e0e0a584948ea7 0x1e760a58889042d 0x1e7e27384dd0f75 0x1e8610582091155)) (q (w 0x5400d801f0f5d 0x33c11447a39042 0x14c40de85ec8f4b 0x1ea613988548f4f) (w 0x1e3a3d5c2070431 0x18ca3d6c785059a 0xf741f083b5059e 0x111c22086ac8f63)))) (q (q (q (w 0x1e5429c878e8f67 0x1e9e3d385e89113 0x23e640584db0f8d 0x248627083790ae1) (w 0xf3a4a9c14b042d 0x162c4a9496b8536 0xebc454496f9232 0xdd417d48a98762)) (q (w 0x226e44d821892e3 0x17bc2f681b31115 0x5740b188aa9117 0x25d62e5860e92e7) (w 0x25de0ff81fb0341 0x22524bcc2730e75 0xdcc182497b8862 0x2a406d497d86d2))) (q (q (w 0x25fe0b0894a8153 0x260627c84fb0ad5 0x260e09a813302f5 0x173423083bf0809) (w 0x26162038304880b 0x1de441089770e19 0x1ab436d8358930f 0x262e10782289313)) (q (w 0x263627184d91011 0x25d24c7c46912e9 0x164411449918b72 0x265624385929327) (w 0x26424cbc0770249 0x266630d846904fe 0x1c24cdc40b12f9 0x58425740718666))))) (q (q (q (q (w 0x9cc21e8604933b 0x119c23087a2933f 0x15a44aa85fe9343 0x268e0af822a92ab) (w 0x20a400a801b0dd1 0x269e30d8974934b 0xa424d4c5090ad1 0x19404a49ab84fe)) (q (w 0x9b61368602935b 0x123a4d7c5390ad1 0x1a1412a49b18a16 0x9d40c786949367) (w 0x99c14846958462 0xccc01b82c0936b 0x26e62dc8614936f 0x26ee0e381c90c01))) (q (q (w 0x26f60e381c90c09 0x14724dfc61b10f9 0x270627c86750daa 0x19fa4e1c61f1355) (w 0x125233fc1f90c6e 0x6a428e49c5805e 0xaac13286a2938f 0x185c45349c9805e)) (q (w 0x273627e84909397 0x89a4c8c6171321 0x4cc0be49cf838e 0x11c25749d1826a) (w 0x27562a6881693a7 0x12aa4ebc47f0921 0x1144e949d9868e 0x276e017849293a7)))) (q (q (q (w 0xaaa4eec4690e95 0xc844e342ab863a 0x27764ee88348643 0x160a4efc267044d) (w 0x11fc24749e18a9a 0x27160a689c493c7 0x12524f2c3650d5d 0x1b724f3c323064e)) (q (w 0x271e27c89c70cfa 0x27a627f84fb0bfd 0x27ae30d8625105d 0x20d24f6c3cb1391) (w 0x27ae4f5882d0c3e 0x18424f7c327091d 0xb7c25949f18a9a 0x263a4f9c54d09da))) (q (q (w 0x12524c7c5b90c2e 0xcfc2ff49f58a32 0x27324fbc43908f2 0xd9417c49cd89f2) (w 0x27ee01c829293f3 0x5f24fec5df0929 0x6c36749ff805a 0x180a500c015003e)) (q (w 0x4ec4fd4a0384ce 0x2816370854693f7 0x281e27c84fd091d 0xa42504c5c70c01) (w 0x187c13f89670402 0x1ab436d851a9417 0x283e3738546941b 0xb6c508c6a70d5d)))))) (q (q (q (q (q (w 0x13b42a684b49427 0x5400d86ec942b 0x12ca50bc7e7003e 0xb7c2a683e50b56) (w 0x17c250cc5bb09da 0x9e44b34a1b8b9e 0x9e44ab4a1d8c3e 0x255e30f820103fa)) (q (w 0x124a50fc2a505ed 0x17343d14a2188fe 0x289610182909447 0x131c4bf8343095d) (w 0x23ea513c16108fe 0x255c514c4ed0a9a 0x272515c61f0a9a 0x7840d04a2d80fe))) (q (q (w 0x169c2e784b90966 0x28be2f785ed0a52 0x28c61c2838f0f45 0x27ea519c5cf0bd5) (w 0xa0c4b34a358036 0x10e421886ac946f 0x10e421886ae9473 0x20a400f89a49477)) (q (w 0x1f74234873a934b 0x28fe2a4856a947b 0x682520c50b0ae1 0x20a2521c20103fa) (w 0x291628185070c16 0x207400f801b0dd5 0x4060708100948f 0xa5409f88b50631)))) (q (q (q (w 0x7840b54a498532 0x157a525c4b90966 0x19c0844a4d83ca 0x149e2938856949f) (w 0x152204dc07b0135 0xd4c2b04a5182c2 0xbcc1a0847894a7 0xb244ec4a5586ca)) (q (w 0x295e19882c093b3 0x27ca21dc43b08f1 0x78c04349f38b72 0x17a252cc121023e) (w 0x15344ab4a5b8a42 0xa8417b4a5d8b6e 0x2986291858494bf 0x235a531c9630c09))) (q (q (w 0xdd423c4a658c36 0x29a603d811c94cf 0x12aa535c37b0ae1 0x1812536c53b0592) (w 0x33c41f4a6f8a72 0x18b434d82ac94e3 0x29d629785f094e7 0xd0c2a085c71109)) (q (w 0x29de1ed86050c06 0x20da53cc5c70c05 0x120c24c4a7b921a 0x29fe1b1858094fb) (w 0x17fa540c26310c9 0xd2c1a64a838a7e 0x2a1629f82c70697 0x1242543c3990b09))))) (q (q (q (q (w 0x89a260c47f0982 0x16ba544c135026e 0x15543084a8b8906 0x18440f38124951b) (w 0x4a44604a8f84fa 0x2a4e10385929523 0x188c54ac39f08f5 0x2a6616e84b2952f)) (q (w 0x49254dc5b70ab2 0x15343054a9d810a 0x11643084a9f8b6e 0x2a8e0a58a209543) (w 0x17ba0dcc1b902ad 0x98c2f64aa584c6 0x2aa630d85b1154f 0x1842555c45d0c21))) (q (q (w 0x17c2556c55308d6 0x9842f54aaf8b66 0x2ace2d885cb1563 0x2aca55ac2670451) (w 0x8fc3074ab38a5e 0x148424c42438486 0x182c526860e956f 0x2ae615a8496949b)) (q (w 0x296a55dc2510431 0x81c55d4a5b8b62 0x2af622e847a9577 0x28ca55fc5cf1485) (w 0x6fc2994a338a42 0x24be2d8892e9583 0x1842561c5b31501 0x12ea1a9c35106a6)))) (q (q (q (w 0x27a562c5bb05be 0xe142c14ac780ce 0x12740dc84969593 0x148430b85e88373) (w 0x182a565c5b10b96 0x6dc0ab4acd88aa 0x2b3e428822a836f 0x6c00a801f0da5)) (q (w 0x76c2b04ad18faa 0x2b562db84b295a7 0xc9c56bc3f90609 0x15342db84ba95b3) (w 0x9ac138888495b7 0x2b7e01c815695bb 0x17ba536c4cb14d9 0x286a570c2630c4a))) (q (q (w 0x99250dc1a104ba 0x3aa571c0b7017e 0xe3400d423f847e 0x138440943838706) (w 0x2144114438d899e 0x8ee11d81a095cb 0x2b9e2f685e9037a 0x291e40e8015148d)) (q (w 0x1784016826515b1 0x86256cc2170432 0x8fc08f47a18f42 0xcfc33e8a0e847f) (w 0x180c2ff827104d6 0xddc094847895d3 0x169c13185ea95d7 0x3444d14aed8b32)))))))) (q (q (q (q (q (q (q (w 0x2bbe33d86391347 0x157a1ffc3ff0d99 0xf7a578c1e706c2 0x2bce068822b0092) (w 0xf8257ac33b05b1 0xfb43aa4af7858a 0x2bee150849295f3 0x260a57ec1390266)) (q (w 0x1a9c3704aff83ee 0x21e643c83dc9603 0x8aa581c48313e5 0x235a582c137026a) (w 0x2302583c54d0b6e 0x10b43084b098256 0x16a41f24b0b8a6e 0x164a587c615161b))) (q (q (w 0x2c4609c8137075a 0x2c4e2df84350bfd 0x1d5258ac5b70c1d 0x18aa58bc75907e2) (w 0x7e414883ef0ac6 0x9d402e81eb0bea 0x2a244e8898304ce 0x1ddc2738b05019e)) (q (w 0x175c0c68189030a 0x192c32786910d06 0x85c12382510186 0x2c0028b170436) (w 0x4dc3a787590266 0x193e0f58982800b 0x16d44e8c2b5079d 0x2b262a98ac8962f)))) (q (q (q (w 0x2c4458cc5dd042d 0x143a78133026e 0x1d9452d8772800b 0x2bf2588c4dd09c6) (w 0xfcc3b2875509b6 0x74257ec62314b6 0x2c6e3a78133017a 0x2c7619a81bf0a61)) (q (w 0x2c7e2f781090b62 0x4dc10b82470bda 0x1c54313874f0266 0x143bd8afd1636) (w 0x4e409b85930b7a 0x1a9416c4715875a 0x2c44327829095fb 0x2c4609684788c9f))) (q (q (w 0x1dcc271897d15fe 0x10d42e2864f0c4a 0x1a3c348866904ea 0x33c12b86850d1a) (w 0x4d4544822b04ce 0x1dac0c68189030a 0x164c2de80050ef6 0x4cc10b82470272)) (q (w 0xeb43a78761082e 0x4e609b87770e2a 0x13743b9892f0ec9 0x16a41e7418989c6) (w 0x1a3612382168c9f 0x1d3c09981370522 0x2a244c181eb04ce 0x1c562aa895e8d23))))) (q (q (q (q (w 0x138c0c48abf0ee5 0x1a4410b82470522 0x1d3c099876d0262 0x1dec09b8a8904ce) (w 0x198a098c777000a 0x3ec09682570d0e 0x2bfc1f8875514ce 0x1dcc21a821709c6)) (q (w 0x186c31287610efe 0x61409981370c4e 0x1d64002877b031a 0x4c43a787770272) (w 0x4dc09a822b019e 0x4c62e28592800b 0x27dc19d85891161 0x4e61238890826b))) (q (q (w 0xa420c4c039057d 0x99c123868783d6 0x15762ae84b28d23 0x2f410d475585c2) (w 0x1dae131888c8ecb 0x1a444c184e715f1 0x4cc09b82171512 0x1d3c3bb80050eba)) (q (w 0x2a2413980d28d23 0x140058009160a 0x95c3bf86850ca6 0x1a440c681850c36) (w 0x4dc58d82170bae 0xfa43ac874f0266 0x1d82004c0050eba 0x1d64004877b082a)))) (q (q (q (w 0x143ae83e907d6 0x2619a8ac0800b 0x2aca005c5670641 0x185c58341338c36) (w 0x616312876a826f 0x252a0c6c4c312a1 0x80c4e143218986 0x1a462d88a328ca7)) (q (w 0x26223a7c5b310d1 0x16dc515475989f2 0x1d8626a89b08ebb 0x28823b5c4c712fd) (w 0x1114542476d898e 0xea418383a68ee7 0x12dc2d084ba874f 0x12de186875c8753))) (q (q (w 0x200225dc3670ee5 0x7423aec4d109ba 0x2b8c4c247738296 0xbdc1b6836500aa) (w 0xc123bbc00505e6 0x28d23bdc4070826 0x130c551477f803e 0x1e7409c87829297)) (q (w 0x2c74084413989b6 0x22aa4bfc5ef12a3 0x71c11880a313a6 0x8ac0bd821b042e) (w 0x140b082071166 0x5ec0d382169157 0x22ae0b082071156 0x81c45580250435)))))) (q (q (q (q (q (w 0x131c4c1c17d1157 0x26160a5847f02c2 0x22aa4c4c76b09f6 0x131c0be876b09f6) (w 0x147a455c47f02c2 0x1b8427d86770a1e 0x1ad42c9451f800a 0x32411082651363)) (q (w 0xf7441d82cf059a 0x9524e9c00507b6 0x86a510c0bf0176 0x145394a2b82a2) (w 0x28d630e8a949467 0x17ba539c1610455 0xd8c17c4a858662 0xf34571877a9513))) (q (q (w 0x8cc1134a95800a 0x23342564ab38462 0x2afe0e481c7119b 0x11fc560c2cd0955) (w 0xbcc1d5896a95f3 0x186c58a4aff87b6 0x20145004b058b96 0x2c1e131897e9403)) (q (w 0x113a58ac61b1549 0xf7a58dc6790d8a 0x14342474b1d859a 0xf92590c58d053e) (w 0xc12591c5b9077e 0x141328b25881a 0x324107822a964f 0x2cae0e785489653)))) (q (q (q (w 0x14316864b0181 0x22ec19e82f8965b 0x6940a94b2f858e 0x7d40f983809663) (w 0x10f421b87ee8703 0x1cf421a874c9667 0x156c30a4b339666 0x11241398886966b)) (q (w 0x4ac3894b37819e 0x4a437a46f78dee 0x240a37ac6f7024e 0x1bde2db84bd0a06) (w 0x240e1bd83770f85 0x6c00a801f0df1 0x34459647098e12 0x11541f24b398192))) (q (q (w 0xe4c23d4b3b8b72 0x7140e7856e967b 0x2a0e2c48a82967f 0x1e0a483c27f120d) (w 0x2d06285871b0796 0x6a43ac4b4389ba 0xeda5a2c5690ade 0x6ec11d43b787fa)) (q (w 0x47c081810503c6 0x11406941bb8242 0x22120f1c229044e 0x124c24883250a1e) (w 0x10fc2ff423b800a 0x1aa416c43fd8b8a 0x10fc2228884968f 0x136c1794b49800a))))) (q (q (q (q (w 0x16642d583ce9697 0x2d3618f84788b57 0x25ca2a2c0050a89 0x143164973800a) (w 0x36002800c8c5b 0x22a2318c0050c61 0x1413248a9800a 0x18ce002863284cb)) (q (w 0x19ea31cc0050c71 0x1433e467b800a 0x19de00286768cfb 0x19ca31bc0050c6d) (w 0x140c74673800a 0x1ec600287b0831f 0x19fa442c0051109 0x144f6467f800a))) (q (q (w 0x272600289c893db 0x1a524e3c005138d 0x1453b4695800a 0x2ba60028ae894ef) (w 0x1e8256ec00515b9 0x1456c47a1800a 0x2b8e0028ae295b3 0x2212002c00515dd)) (q (w 0xfa43f54aef86ca 0x2d4635586c0969f 0x1b825a9c6390cf5 0xd0c16785470c66) (w 0x1f825aac8371162 0x2b8c1824b578296 0x18fe316863e96b3 0x15ba5adc4450c09)))) (q (q (q (w 0x6c3784b5d86ea 0x2d7e3fb801f002a 0xbca5b0c2650609 0x12b25b1c365058e) (w 0x86a5b2c22b0b1e 0x1c545324b678296 0x235c2ca85e88e2b 0x6f40844b698b96)) (q (w 0x100c0754b6b837e 0x1afc21340b18162 0x6cc14844038cea 0x8643cd41b3837a) (w 0x25940e788b296db 0x107c2068add110a 0x15a25b7c24f0496 0x2dc629f85ff067a))) (q (q (w 0x11145b9c2c707b5 0xb3c57186b496eb 0x28c5964b77859a 0x10cc21786ae96f3) (w 0x2df60e4854696f7 0x21025bfc29d16c1 0x16b412248418296 0x56448d45ad8b4e)) (q (w 0x140c1cc857a9237 0x16c42f54b818a02 0x12625c1c5010a0e 0x12f20c4c4970312) (w 0x17bc4124b8582b2 0x2ae25c3c501082a 0x141428085b509d6 0x141c2d985ea9573))))))) (q (q (q (q (q (q (w 0x2b7c24b4b898a02 0x18dc34d4b8b8932 0xa41e582ab039e 0x1c6c24a85710ad6) (w 0x93c125863d0302 0x2e360a5850b12de 0x6025c7c4e90969 0x13c2594b918296)) (q (w 0x14142818b93896a 0x1abc35382d8972b 0x2e6617183e4972f 0x22ca5cdca710e89) (w 0x16fc4264b9d82c2 0xad42da8496909b 0x24225cfc5050a02 0x2b7c24c4ba18286))) (q (q (w 0x2e8e2828501032a 0x1745d2c16102fd 0x2e8c2778ba78f82 0xc3418b83130e12) (w 0x1f0402e81809747 0x125c24f84ef0286 0x1c2428285011746 0x7ac18683170626)) (q (w 0x2e8e41084d10406 0x13bc5c0841516bd 0x2e9c18b8313061a 0x16c43ea8825051e) (w 0x20842688ba30b6a 0xc340f582030e12 0x1f9a5c0c3170626 0x16e4216845d1736)))) (q (q (q (w 0x140c283860d0c22 0xd8c216847a9737 0x14e42df856f0bfe 0x20742668b9b1052) (w 0x2e1c5af4b9b8faa 0xa2c5c188251736 0xc4c18681eb0faa 0x20145c08287062e)) (q (w 0xad42794b87851e 0x14142808499093e 0x5840bd4b9b8b6a 0x2e1c5cd8143099a) (w 0x2e0440e84a303d6 0x144c4424b81900a 0x5ec0a58792970f 0x2e04263816103d6))) (q (q (w 0x2e6e16682f29703 0x125d1c5b70c19 0x9945a34ba784d6 0x19f42888a0e968f) (w 0x280402e8b909753 0x12fc27684e90f82 0x2e4618b8313061a 0x12d440285950931)) (q (w 0x6040ac81430296 0x139c02e8bab82fe 0x80c384850103d6 0x14145c088111042) (w 0x140c1868313062e 0x14042818baa975b 0x6545c54bab8a0a 0x15ea5d7c5050a02))))) (q (q (q (q (w 0x1f04280828f05fa 0x140c1d48503175a 0x5aa5d6cb811022 0x12642ca8b95972a) (w 0x50c0a58bb1900a 0x7ac5d6815902f6 0x2e0440885010336 0x2e5425a4bad8a0a)) (q (w 0x13744028baf0b2a 0x2044410819b175a 0x2e5628185051702 0x2ec25d6c4e31041) (w 0x5640bd863d0286 0x18f628285010336 0x142c2b882f10f05 0xa3c2f58825171a))) (q (q (w 0x81c0a58217048e 0x12d42ca8baf1402 0x20745d68bab0c7a 0x140c28381eb172a) (w 0x13dc18b8313061a 0x2e0440885050a02 0x18f605b87d48bd7 0x20943208b890c62)) (q (w 0x941748b8d00be 0x52c3b984f50302 0x158c25f84f7090a 0x2e361da85929713) (w 0x19f433d86b50c72 0x16c10b824f0496 0x9ac5a44b9582de 0xed405189d30452)))) (q (q (q (w 0x20ea4e9c5bf09ee 0x274c0028ad904d6 0x13dc10a85e1064e 0x164a4e9c5bf040e) (w 0x19dc1da8bad8d66 0x274c10c824b1092 0x2e540c081450292 0x1f0441284bb0b7e)) (q (w 0x2e2440284eb1706 0x204427b815b02be 0x2e9a4e9c207097e 0x2ca40a2814904e2) (w 0x13dc4e9817b044e 0x2eb24e9c207097e 0x9ac42486770156 0x5140a4805504e2))) (q (q (w 0x5ec0bf822b044e 0xfac3fb40ab840e 0x29c2c94b89918e 0x19ec33b86390d66) (w 0x74410b824f0496 0x57c5c4816f00b6 0x20942df80ab02b6 0x1f0427a84851706)) (q (w 0x16ec25e82c505be 0x81404589d3142e 0x140c0ca81eb0ac6 0xc5c189830d0336) (w 0x12fc408850509ee 0x2e443844205840e 0x20a4102881d0406 0x7ac147828b1746)))))) (q (q (q (q (q (w 0xc4c18685030a0e 0x2e044088287062e 0x35409042058bd6 0xf743a280ad085a) (w 0x35659b80c9076a 0x20a441285bf0155 0xa3c1458ba31706 0x52c40284eb0f82)) (q (w 0x7ac102815902f6 0xa1c27b85030a0e 0x17ac25f8b811022 0x81606483dc8157) (w 0x4922f5c5b714c9 0x2ac3c949d3809a 0x141c2d985e88157 0x23541134b818a02))) (q (q (w 0x249e49383ce91ab 0x8b25c1c4690c29 0x12425c4c18d07b2 0x1f025c8c1ab0362) (w 0x130c2678805173e 0x141c2dc8acc972b 0x58431d4acd8a06 0xa845514ba7898e)) (q (w 0x29ee1668a7a975b 0x248a31fc63f00bd 0x29ea491c2d501a2 0x10b43f38bb182c2) (w 0x141c30686110b72 0x13bc4024bb38a06 0x19f43734bb58f82 0x2ee629e8884976f)))) (q (q (q (w 0x8725ddc5bf0bc1 0x14344424bbd8286 0x1341734bbf8a1e 0x2f0e12382189783) (w 0x11d420485450bfd 0x82410b4bc58b7e 0x10e42a185fe978f 0x58c16a818c9793)) (q (w 0xdb419182fa82c7 0xdb655c8804831b 0x2f2e33b815f0c65 0x16c42f84bcd8456) (w 0x2f460b08ace979f 0x2f4e2e1824b0bc1 0x17ba5eac5410ced 0x23fa5ebc219048e))) (q (q (w 0x6a42b44bd98b7e 0x104c4424bdb8ade 0x2f7e18f857097bb 0x2f86288831f0ad1) (w 0x18ca1b6c36d0f81 0x5ec0bf80d1004e 0x2df40e7822d1652 0x1abc33c86df0a8e)) (q (w 0x189c5524be389ee 0x81c2808bd697cb 0x2f9e1f587e697af 0x2f9439580bd17ad) (w 0x14043138b810faa 0x2bcc5b04b818f26 0xeb420680b716ea 0xfcc1f787c10faa))))) (q (q (q (q (w 0xc9c016820709ee 0x16fc3d585e1042e 0x1e4c5c08825040e 0xeb45ba8b6e97af) (w 0xfcc1f787c10faa 0x20945eb879309ee 0x2dbe3fb8be71702 0x99c13f88550e89)) (q (w 0x584067822a9703 0x1174408874517af 0x141c5c086111746 0x1e4c10386210a06) (w 0x2f9e5b788290fee 0x2f9c3f386211599 0x1fde3fb8b6f1052 0x1e720d2c1a5042d))) (q (q (w 0x161c2564acd8542 0x2f9e29c88ff16df 0x20140028ab90c79 0x85c016814b028a) (w 0x2ae610384f70f56 0x3545f4c1490009 0x1a1412b80f503a2 0x99c10384f70c6e)) (q (w 0x20fa06ac27104d6 0x1f540fa817b044a 0x14042838145155e 0x266c12b4beb848e) (w 0x18dc06a868508f2 0x18ac2eb8beb0cfa 0x2ac27b82470522 0x1e4c3fb843508e6)))) (q (q (q (w 0x20a4138826b04ce 0x58459440d58ac6 0xb40a28811000a 0x13dc3d582171572) (w 0x3243d8499b840e 0x5143e080050cee 0x1eac10b899b005a 0x81c3fb843509ee)) (q (w 0xea24cdc27104d6 0xe74043804b13a6 0x66c28184ed0afe 0x12e05585010626) (w 0x2e7c0e88a210fa9 0x18e4402814909de 0x58449189891652 0x20440258124873b))) (q (q (w 0xc4c239846d073a 0x19ec3fb83d1062e 0x209412786370d0a 0xa4406a881d0c4a) (w 0x266c13380ab048e 0x9ac13884f70f26 0x17417c404b9052 0x151c23c82c7025a)) (q (w 0x1fdc21a84f715d2 0x1b9c02587c11762 0x93c33d867d0cd2 0x20942df8b13083a) (w 0x354148881d0c4a 0x9ac138899b048e 0x10d405584f704ce 0x42c3c987f71052))))))))) (q (q (q (q (q (q (q (q (w 0x20140a5823a8097 0x13dc27684eb103a 0x1eac07b872a81ab 0x299c2f8824704c6) (w 0x1fdc21a85010a0e 0x5244f388048477 0x20745f18b5509d2 0x165406a87c10476)) (q (w 0xb141a183a9097a 0x161c2e388110192 0x20940ac815b1162 0x25ec3018b9d0452) (w 0x20ec45988430c0a 0x141428182070096 0x1e4c3fb8829086a 0x12c3d487448097))) (q (q (w 0x1bda025c7931052 0x6540ac822515ee 0x2044282819f0ee2 0x214411480d582c2) (w 0x1fdc21b80cf159e 0x140c30d8b68833f 0x344319423b8a02 0x15bc1bd863e862f)) (q (w 0x30a1cec7f716ba 0x192c3fb841d082a 0x2ca456780d10c5a 0xb1446387c08ee3) (w 0x2eac2db84bd09d6 0x5840b7816d1022 0x524402877102b2 0x140c3d5821712de)))) (q (q (q (w 0x1e4c103804b0a0a 0x5241ce47718fee 0x74c068817f02f6 0x1a545948acf03de) (w 0x67c2fa84f701aa 0x60206ac04b0f26 0x4b40a481f700ae 0x19cc33d86630c72)) (q (w 0x89c06880c902b6 0x93c12880d50452 0x81c27b87710496 0xe760258793033e) (w 0xe724cdc69515b1 0x19f21cec7f708ee 0x92c12780d50942 0x1dc42048369060a))) (q (q (w 0x81c27b8479169a 0x266a06ac7f70f26 0x12c42c381d311e2 0x2ca411583d9095e) (w 0x20445ce81611246 0x10b421986150b6e 0x8ec412839d01aa 0x140c283881d1702)) (q (w 0x67c10385f509ee 0x35602587f70f26 0x85c5d9814b1769 0x2e8c2be82471022) (w 0x141c5c0861f1386 0x81c05585010a06 0x12c3c9819f0e8a 0x59c491404b81aa))))) (q (q (q (q (w 0x18cc1f4863c81ab 0x141c5c1419f80aa 0x5b410b423b8a06 0x3432c439d9166) (w 0x9c433944a183c6 0x4b4414866304d6 0x99c27b810b0476 0x9bc0878bcc8477)) (q (w 0x2dc11d874504d2 0x8ee10384f7017a 0x8ec31ec3e90fa9 0x2e9211dc04b0fce) (w 0x158c33b867f033e 0x2044279826b04e2 0x16e42dd8baf1052 0x1e4c27b823b0b2a))) (q (q (w 0x12c3f383ed0f82 0x127c2da87d4833f 0x17417d829b0796 0xfb43e0819f06ee) (w 0x1f9c3fb85050a02 0x9ac5e2419f8096 0x189430f88251052 0x15fc27485811022)) (q (w 0x1fdc05585010a06 0xfb43e0423b86c6 0x2d3411d881d06ea 0x1f9c3fb819f08f2) (w 0x52c0a288050096 0x1eac10b81430292 0x20120cfc793040e 0x231c150881d09d2)))) (q (q (q (w 0x12f425a82c505ee 0x5640b088110b76 0x1f9c3fb85050a06 0x23b440e423b8096) (w 0xb1416f84e90f82 0x16ec25e84b5100a 0x564408814b02de 0x81c4598b9d042e)) (q (w 0x1f9c3fb85050a06 0x67e3c9819f0096 0x1a1441482710c6d 0x13dc41282570c36) (w 0x9445e788248aff 0x91c28085070e56 0x12c1f687e68ee3 0x7d40d8857091db))) (q (q (w 0xdd420b857f13a7 0x8c44128625103a 0x91c05582670522 0x1fdc20a87f7033e) (w 0xb141e58776833f 0x5bc2dd84bd03a2 0x2e740ac823b1022 0x23b43e0819f1166)) (q (w 0x1f9c28284f70a06 0x67e3c987f70096 0x13de0a5847f1305 0x12c3f3819f0c79) (w 0x140c28389b8833f 0x67c216804b0fce 0x1a6446980868a0b 0x4220cdc3130336)))))) (q (q (q (q (q (w 0x66c007807700de 0x1d14090812501ba 0x6542828829087a 0x1fdc0cf842d061a) (w 0x2dc21e84a0832b 0x16ec144821b148a 0x8ec408805b02de 0x22cc5ce87c102be)) (q (w 0x12c3f3826711da 0x1fdc103819f085a 0x67e20a88248337 0x1fdc0cd819504c6) (w 0x1dc440241958f26 0x2f40e882190296 0x1e4c10381950e56 0x12e02587e70c7a))) (q (q (w 0x18ca0cac5b10931 0x18940cf419b817e 0x140c271881d0afa 0x12c25f80ab0a02) (w 0xdb2055c8210fee 0x2e5440884dd09ce 0x12fc41080ab0faa 0x1240bf404b8096)) (q (w 0x15ba055c2d90086 0x2de20cfc347067a 0xeb441f83db008e 0x940a681808477) (w 0xc4e0688264861b 0x164a153c2a713dd 0xd0c48a436d87f6 0x140e22283db0a03)))) (q (q (q (w 0x141635586c10851 0x1802283c3030851 0xc145be82a70b0e 0xa9c33c457f8dce) (w 0x151c11c86df0b1e 0x19f406d8a090b8e 0xa9e58d857f0cbe 0x212a2bfc5190bc1)) (q (w 0x1844070839b0706 0x18841e1812108f6 0x19d21c1c04b08ba 0x1240be439b8682) (w 0x1a4e34982748c7b 0x15fa34cc27f1609 0x15fe21f8add1722 0x1aae2f885bd0bfd))) (q (q (w 0x206a395c5c30bc1 0x17242c947458ad2 0x5f4598817e8b93 0x1dde0e982748ee3) (w 0x1e4e01482ed1465 0x1a2a3e0c0df0239 0x69c345c257031e 0x282c12f89668fab)) (q (w 0x111420f83048fcf 0xfcc46247f7887e 0xe0a402c4850f16 0x20141e6438384fe) (w 0x88c3b84805875a 0x1ad433783fb0b26 0x28cc018817c9023 0x20763c982cd02c2))))) (q (q (q (q (w 0x208615182c716c1 0xdfa412c6251101 0x18e4408437f83ee 0xeb4151882104ca) (w 0x11c064881d0f26 0xfcc3c248118646 0xf6c408878b1053 0x1e12476c83f075a)) (q (w 0x1e6c38c87370706 0x23b41e643838f16 0x20163c88805075a 0x2d6a476c2350b25) (w 0xc41a1817d044a 0x20743c98a33172e 0x5ea3c9c0470192 0x89433b814703e6))) (q (q (w 0x2d6c096826b04e2 0x199419d834308f2 0x32413286330ef6 0xeb41ed804714e2) (w 0x1e5240ec417107e 0xcec1a185730ad2 0x9fc3bd8a650522 0x29c4064873704ca)) (q (w 0x98c2f685090b2a 0x1c642e5861b162a 0xaa440e87990f36 0x20fc1d683db008e) (w 0xf6a40ec417082a 0x1b6433347938f26 0x199e2b4812d06b2 0x1c6436cc5cb1551)))) (q (q (q (w 0x1e4c3cc879b0f1a 0xf6c41f881d1022 0x10542038323075a 0xf344028791082e) (w 0x10845b04793875a 0x27fa402c0bb081e 0xb40c04811804a 0x1dc028481d804a)) (q (w 0x13fc27e85929307 0xcec1a185689373 0x19da4ffc50913df 0x171c13641ed83da) (w 0x282e2e2830484db 0x288630286030686 0x2124410826b1129 0x7440a581451466))) (q (q (w 0xf6c02382070192 0xeb41e68323107e 0x1e740d88256948b 0x2ddc0984aa9892a) (w 0xeb4150829d1042 0xb1c4144131816e 0xf6c0238b79100a 0x20fc0518791075a)) (q (w 0x37400c86f29053 0xa445b5810510b6 0x1c640f58be504c6 0x20a401180bb103a) (w 0x1e2c3138a710e6e 0x1472414c04b0f26 0x52c38d821d0362 0x29160a48a449573))))))) (q (q (q (q (q (q (w 0x26e45224ae983a2 0x29161d6820703a2 0x60457bc0910c7d 0x6be0d381af160b) (w 0x95c13585c70c0d 0x2d1c1a18345035e 0x2d56319868915ea 0x2d5409cc2a10271)) (q (w 0x175c0a588ab042e 0x6bc10b48ab840e 0x9ac33b8075028a 0xc745a38b9d04e2) (w 0x1a8c09882ad05fe 0x2fc319864915c6 0xeb410389b9016e 0x2e061358a788263))) (q (q (w 0x2e0e10381451091 0x14c4383885b1449 0x17b42d887670e82 0x164c02e831b0b7a) (w 0x225435a8b550852 0x6040bd822502c2 0x95c2f781a3034e 0x2e045c18217048e)) (q (w 0x81c09789b91156 0x1b0c332868914e2 0x2dc57186330d52 0x189c52280bd017e) (w 0x20fc1d683db008e 0x225602588290bae 0xfd2455c7f515d1 0x5845aa8a4585d2)))) (q (q (q (w 0x85c12b81a702f6 0x81c5c0812f1706 0x1aa4332868914e2 0x2fc05b8ae30c66) (w 0x22543fa88ab017a 0xf441e285d71052 0x20fc1d683db008e 0x8944088b269053)) (q (w 0x20ec48a841f0686 0x1e4c3c887990146 0x20fc1d683db008e 0x245441148959052) (w 0x9c433b48ab89f6 0x1b8a593c83b049e 0x42406e80631306 0x2d5402e870f020a))) (q (q (w 0x6040bd815902c2 0x1cc40978257034e 0x85c1238b270e96 0x19943448b811706) (w 0x2fc57186330d52 0x81c0648ae9017a 0x20a444a88ab14e2 0x20fc1ed82c5008e)) (q (w 0x105c5bc4829875a 0x20fc1d683db008e 0x7d43728b7c912b 0xd0c2e3867d0d5a) (w 0x104c30286031442 0x101c4de822502c2 0x94016881d02fa 0xf6c41f8793112a))))) (q (q (q (q (w 0x225641489e9075a 0x22ae41c8837115d 0x171c4dec2310c05 0x1dec347825694e3) (w 0x95c0d3817a96ab 0x104c5104b95844a 0x2e0c10b8b27172a 0x2b8c31986891702)) (q (w 0x81c0648ae9017e 0x11c4f48895082e 0x20a441f83ad07b6 0x5fc0e7856c9053) (w 0x120c56a456d83de 0x21a44ac4e90a9a 0xe241cf83930036 0x21e025847b024a))) (q (q (w 0x19d434f82c70559 0xc8c21486bf0d82 0x1b0635686bc8d3f 0x1202510c2c7059a) (w 0xab4457869b05a6 0x1a7c2ee85931442 0xdf404844818646 0x17e0bf856b00be)) (q (w 0xb1c51086ad0b91 0x172635e85928123 0x2b560fa81ef0ced 0x1aba574c32706b1) (w 0x7b2593c41f081a 0x18fc0be41ed83e6 0x18cc33b81ed038a 0x7ce1258bc6838b)))) (q (q (q (w 0x7e2283c2ff0a0d 0xdf61be8b9f811a 0xdf61be837f0ad1 0x5ea1bfcaf702fd) (w 0x141a57bc973038a 0x2a8c3ce8b470bbe 0x2fc05e83cb0f06 0x7e25d5cae30d86)) (q (w 0xdb25d7c08d0ad2 0x52c19188210d7a 0x81c4dc81d1079a 0xbea1b6c2cd075a) (w 0x2ed64598bb382de 0x28ca5e2c15b0ced 0x1b325e3c3cd0646 0x1cca5e6c3fb046a))) (q (q (w 0x5240e84bcf84c6 0xdb45e34be3817e 0x2f8c31c83ad0ee6 0xc7c11b8bb497d7) (w 0xf2c1fd84290d9a 0x85a5dac0bd0d86 0x2c9c1038bb5179a 0x81c4dc8b770b26)) (q (w 0x6025bbc2c7075a 0x2c17d49139226 0x2acc2a4891302e6 0x6c4554851d0316) (w 0x2b343c18b2713ce 0xb345bb814b0542 0xeb410389b9058e 0x1a2413286e70dba)))))) (q (q (q (q (q (w 0x2fac05e8be30c66 0x141a005c0c901a2 0x17a489c2650d86 0xc7c1bf405f80c2) (w 0x74c02f8aa98652 0x191413286b9039a 0x2b3631886410c66 0x2aa42c984a500bd)) (q (w 0x2b340028075046e 0x191413286b91372 0x18c432086330c92 0xdf202fcb4702c2) (w 0xc7c5d7437d80c2 0x164c252837d0652 0x5dc0028075046e 0x26e4574805f157e))) (q (q (w 0x191413286dd0d72 0x2d1c0b086810c92 0x5143198665025e 0x244c5a38b9d040e) (w 0x71202fc3ad017a 0x5ec10b81a71566 0x244c5a3816100be 0x2f41d682071372)) (q (w 0x2c140b98b9e80bf 0x17e5d5805e8653 0x1842e18bc506fd 0x1af417f83450b26) (w 0x18e44dc8b4715ea 0x18cc32282650d52 0x12963198b2686fb 0x170c45981c70ced)))) (q (q (q (w 0x1af41be859302da 0x26e40a284a505a6 0x18e431983ad040e 0x2bdc1be44a5817a) (w 0x85c125824f038a 0x81c4dc812f094a 0x2f43198665075a 0x2fac005805f1756)) (q (w 0x34406780c917c6 0x17e2db89068017 0xdf63c587370f1e 0x88411181d50ced) (w 0x8dc2c944a5841a 0x188402f4641844e 0x1cdc3c787990b96 0x1e2c40282d30f36))) (q (q (w 0x34406780c90f22 0xf6c00587930476 0x108c414883f075a 0xf6c00587930476) (w 0x17e41f8829075a 0x1cdc324c6211579 0x2c067878b0f36 0xeb4414883f07b6)) (q (w 0x9401782fb06c6 0xf6c005879300be 0xe0c1d6883f1052 0x1e4c02f80bb019e) (w 0x20a441f83db0016 0x1b64411400b875a 0x17e41387291006 0x82c04888ed0431))))) (q (q (q (q (w 0x2461d68a211042 0xf321c1c2071371 0x104c3bd8ae30122 0xe0c16383ad080e) (w 0xeb441f83db008e 0x22ac35e46b9882a 0x95c11a89b90b26 0x1a8c35081450d1e)) (q (w 0x82c15682190436 0x2f8c51946d98006 0x11c20b83cb0db2 0x1ae441f83ad07b6) (w 0x2c4235cc413080e 0x22cc030816f011e 0x2f3411b8187042e 0x81c06785930d9a))) (q (q (w 0x20e419d83450d7a 0x18cc33286450c72 0x23e1ed80470146 0x1b345e682370739) (w 0x23c35e82070b26 0x18e402f877b1072 0xf3405180bf15c6 0x105c20384130d72)) (q (w 0x20fc1d683db008e 0x2c20a88290016 0x1e645658794811f 0x11e21a2c79b0f1a) (w 0x2e5c19d83430cce 0xd140fa81f712e2 0x5f41ed80cf02c2 0x4012802d0302)))) (q (q (q (w 0x101c1d6883f0476 0x23c3c983cb0826 0x2c20b841500be 0x1a2412b405f9052) (w 0x6c410582090c66 0x86c10e84150552 0x52c20b83cd0e36 0x7dc067812c811f)) (q (w 0x6c428e84790ade 0x1e0c3ce833b0686 0x105c20983cb0ef6 0x18cc3328ae30dba) (w 0x11c04780bf016e 0x27341d683db107e 0x1054005805f0296 0x2c543cd408f8016))) (q (q (w 0x142438c87990677 0x20a420b823b138a 0x23c3c9805f0016 0x242005c00b082a) (w 0xb3c410405f859e 0x334571408f853a 0xa74047830507be 0x111c22080b7075a)) (q (w 0x8ee021863c8123 0xf7c022803f02f9 0x1734384423b8476 0x11ec383838914b6) (w 0x2b821cec623152e 0xc942b8463d8a42 0x14141938bde8ccf 0x6de01a81b68d73)))))))) (q (q (q (q (q (q (q (w 0xfe435c46cd893e 0x199c18246b9833e 0x189c3ff466792fa 0x32431646d98c36) (w 0x10a434f86bf07be 0x324056469f8646 0xd1c25886bc8e0f 0xdb4182815b0b26)) (q (w 0x9945c180050d96 0x1c1c0068639178e 0x26e45f1824901e6 0x81c10c83f915e6) (w 0x5141d683cd0646 0x3241ef40f383a2 0x2dec457863300be 0x3cc34f8433086a))) (q (q (w 0x2f8c1e683f90646 0xeb41038af31372 0x3ce0b08b4680bf 0x111c04883df0456) (w 0x2dc10383ad019e 0xc0c1808ad68123 0xc061d682071372 0xdb63648913089d)) (q (w 0x2dc57180bd0602 0xeb410389b90122 0x9ac2e382388603 0x81c0a282151092) (w 0x2e742fe84b08d97 0x1d40d7470982c2 0x164c11a82570306 0x85c03ac7090d6a)))) (q (q (q (w 0xc1414e831d0d96 0x4c421f844501b6 0x26e4048812f0602 0x2b8c05e83ad040e) (w 0x197431686850cc2 0x2dc3188647001a 0x8ac5bb80f28123 0xeb41b680cf07be)) (q (w 0x18cc57180bd040e 0x17ec4d840f3816e 0x4c6115822902c2 0x4c41ec82f300e9) (w 0x4bc06d86cb042e 0x141c18f80f30892 0x26e404883f90852 0x198457186c3017a))) (q (q (w 0x3432e862d0d0a 0x17c05b86310c8e 0x81c5798be30016 0x15345d14075875a) (w 0x36e219877a8123 0x2c02f8ae300ea 0xeb41038af31372 0x279c1fc842880bf)) (q (w 0x2b8c36180bd0296 0x52c0e88ae301b6 0x81c4dc8af300be 0x12c202fc00b075a) (w 0x31c0ae844f0a8a 0x221413286b30d8a 0x1d618286af0cf2 0xab4258816f05f1))))) (q (q (q (q (w 0x2e3a06dc6a30d6a 0x3ce2db84830a9a 0x576167805505ed 0xcf41a3826501b5) (w 0x164c1ef80750192 0x51412585dd0902 0xfe410c8415083e 0x2f8c21183cd03a2)) (q (w 0xeb41038af31372 0x22cc0e3837e80eb 0x514030800502b6 0x2c643168643040e) (w 0x243c35a85930b86 0xd1c22382f3025e 0x2c9c1a0833d0692 0x108c20a83cb083e))) (q (q (w 0x19843198ae31372 0x2bcc03a80b70c5a 0x2c5f183ad040e 0x71c459407580be) (w 0x18e433d815b0c76 0x85c05b824b049e 0x2bcc03a814b03a2 0x17c1038be31372)) (q (w 0x31c056405f875a 0x14e42e4407581ae 0x1a8433740ad8bee 0x11417c8771055a) (w 0xd0419e83df007e 0x1141ef40c78002 0x19bc16780550ee2 0x406386ad115e)))) (q (q (q (w 0xf7c16a80aa818f 0x8ec0ae80cd1662 0x1a9405a80bb100a 0x1ab433c85050cde) (w 0x2d82055c3cb075a 0x2ee2208447018e 0x2012066c5a7092d 0x83c03a40b5816a)) (q (w 0x14dc48740758176 0x16dc308878f0f5a 0x189c2e5890704fe 0x36e2fd859281af) (w 0x83c1ef82291442 0x111418282650192 0x1d439b80d70f36 0xfcc3c282a30d3e))) (q (q (w 0x10b43c58791018e 0xeb41e6832307f2 0x8d6079881a80eb 0x262a156cb3d0739) (w 0x83c06d83018192 0xb6411183de81b7 0xc4151802902fa 0x1af406d859304ca)) (q (w 0x5f21b6c445075a 0x2ca413280310052 0x1d603a8798873b 0x1e6c3c780f30f29) (w 0x8d440744298f1a 0xbea11ac803104e 0x98c38c4481804a 0x2ac2f684210a0f)))))) (q (q (q (q (q (w 0x1e343cd85b10b96 0x111c22086d90f22 0x2ae3cc80750892 0x1842220c52f02ad) (w 0x12bc29b858f13be 0x1cda2e4c161121e 0x12c13c40d781ae 0x68602581a084f3)) (q (w 0x14d2321c04b10b5 0x12c12e45358096 0x191e025890484bb 0x257a2e9c04b0ba5) (w 0x12c4b6466f8096 0x5602580148d3f 0x25da351c04b1115 0x12c00d46c58096))) (q (q (w 0x7e025801e8037 0x255a365c04b145d 0x12c50e47938096 0x20a60258a429043) (w 0x2b9a41cc04b14b9 0x12c50d485b8096 0x6ee02581ba9117 0x1c523bfc04b0efd)) (q (w 0xf2c03a404b8096 0x172c36c837c8e2b 0x2c02f80ab0f36 0x15b413a437d8bae) (w 0x1b2410680250d2e 0x8ac5968327063e 0x201458d844f045a 0x2ca4491834107b2)))) (q (q (q (w 0xd141be81610b92 0x1b643cd83f90f22 0x175c03a80ab085a 0x120213ac00b00be) (w 0x8342c9437d863e 0x14141be8b2c889f 0x1e521bec15d016a 0x2ca40b982ad0d72)) (q (w 0xdf417d893f016a 0xfcc1b1878502ba 0x1e2c3c8862708f6 0x175c02f8075085a) (w 0x2c13a8445087e 0x2c2eb805f0e2a 0xab6106864084eb 0x1cdc3cd86990f1d))) (q (q (w 0x2ca440880c08903 0x19060b084808adb 0x1e4433a864b0ada 0x10b402f84170826) (w 0x10bc21a8433086e 0xe7234cc00b04ea 0x1e44063877b0c82 0xeb434c83cd0826)) (q (w 0x10cc21b842d00be 0x2c13a842f086a 0x190610688ec84eb 0x1e620a9c1ad02a5) (w 0x9d402f8699882a 0x1dd407987688d73 0x1b2609e87670f02 0x15a42a481ef0ae1))))) (q (q (q (q (w 0x201651a86fa8e2b 0xfe458d841f0f31 0x18040fa8b7c9157 0x83410f881d1692) (w 0x1b9406d8593165a 0x1ab4359815f02b6 0x107c59386510ada 0xeb43fb85bf0846)) (q (w 0x1e6400583f900be 0x9d402f800b1156 0x2a411c40db8d72 0x164c35a865f0cfa) (w 0x7d42b485d90bbe 0x56c11182250852 0x2ce440e881102b2 0xd1c1fc805f0846))) (q (q (w 0xd041ef833d088a 0x1e641d6800b01b6 0x15aa06dc27500be 0x176433d87150702) (w 0x294180859304d2 0x170c227421f8dca 0x20741c082fa889f 0x87c2144381804a)) (q (w 0x113c33d83810182 0x5640af815b172e 0x1b9435b856d1656 0x1ecc33a864d0d66) (w 0xf7c211841f164e 0x33c22484470156 0xfe435c805f01b6 0x1e4400583ad0796)))) (q (q (q (w 0x7ac0bd40ab80be 0x108c59640db8286 0x58459489231022 0x17c3cc80ab00be) (w 0x5841b640ab84ea 0xc0210fc39d0d4e 0x44e10787070226 0x3741b6c0150de5)) (q (w 0x4841ca807701c2 0x9fc02e86fb0786 0x2c6c39b8339165e 0x1e443c5800b085a) (w 0x2ea1c0c05f0f36 0x1e1415183810226 0x1c64310847b07e6 0x107c3c587910f36))) (q (q (w 0x10541e683f90846 0x2c216805f075a 0x9d402f87990156 0x1ab4063821e8177) (w 0x17c1d687f7164e 0x16fc0058445087e 0xeb41e68791083e 0x1d405d80ab00be)) (q (w 0x2c05580bb086a 0x2e4412a407580be 0x2ee2ec89948157 0x2c6a063c6371365) (w 0x44e56e888504d2 0xa84089814713e9 0x56c0b08341172e 0x324594830107be))))))) (q (q (q (q (q (q (w 0x1d420f83ad000e 0x87e00583f9082a 0x2ec22781c50949 0x2ee31984870a32) (w 0x1840c583291565 0x15a42f081af04aa 0x18cc34486810c8a 0x4bc05d84910b0e)) (q (w 0xd241a3844707be 0x19945938341067a 0x2c1d6823b0c66 0x87c02f8415083e) (w 0x2ee03a82a10552 0x71c113858b0bc1 0x111c0ad812f06fe 0x184055833d0692))) (q (q (w 0x19943448b270cee 0x107c00586330c8a 0xaa410f805f082a 0x113c24681470542) (w 0xeb403a80bb0916 0x44c1378b1a80c3 0x162c11683410afe 0x344579815f07be)) (q (w 0x2ec0a3848b00c2 0x105403a841f075a 0xa9a030c00b07f2 0x107c00581130f4a) (w 0x4bc04640ab80ea 0x19ec33f8669011b 0x198404681f88177 0x2a432e865b0d06)))) (q (q (q (w 0xf7c11280bb0472 0xd0419e8349088e 0xc34408815b0156 0x11fc59680250056) (w 0x146428585df0b1e 0x1254249823b0bb2 0x2c1fc841500be 0xeb403083cd043e)) (q (w 0xe6c325402b80ea 0xb459c80c107be 0x87c03083cd0056 0x17c00583ad07f2) (w 0x17c3c88423083e 0x18624087988057 0x58415687771711 0x1a5c030847f0ed6))) (q (q (w 0x10dc21984350ef6 0xac216805f075a 0x1c62030c0750016 0x111c40280b5160e) (w 0x23140ae893f122e 0xfcc1b1878501ae 0x1e643cd86d908f6 0x1d4242800b085a)) (q (w 0x17c01580610f16 0x14140b789e6811b 0x245c1be80b51652 0x1e14462815d05f6) (w 0x189c23d83f306c6 0x10b402f878b0f32 0x1d41fc802b090a 0x2c046844500c2))))) (q (q (q (q (w 0xae00f86e28017 0x5400f801b0ddd 0x17c3c8800a80c3 0x17e1038af28017) (w 0x1d61a0833d05e5 0x23600f801b06d9 0x2a32054c5250931 0x8fc09240ab8506)) (q (w 0x18c01d40b58106 0x2ee2c582168077 0xaa06bc67d0d69 0xf7a015c0150036) (w 0x2bc40924113859e 0x6842db82810c22 0xa0c59a412f8d3e 0x2a3c09741478b6e))) (q (q (w 0x44e0688112825f 0x2520c5c50b0929 0x37c0d041af80f6 0x974084810500ca) (w 0x7e62aa8580838b 0x5400f801b0041 0x8fe06e81ba843f 0x1cca12ac5b10c31)) (q (w 0x1ec04b4275882e 0x97449581a0812f 0xa9e1518b7e8507 0x8fa154c5410c01) (w 0x6b410b423f803a 0x188c1c4847a861b 0xd262a0856a8653 0xdb605b80bf16a5)))) (q (q (q (w 0x69218fc31f05e5 0x20a414841a5834e 0x90612084b486fb 0xdfe012802f12e1) (w 0x1e8a1c0c47d0971 0x1e8a1cac38b072a 0x116c194439b88b6 0x12062ab8580888f)) (q (w 0x20fa243c4630f45 0x296a224c0cf0892 0x14bc0d0448b8c46 0x129656984b2891b) (w 0x12b22b6c9bb0691 0x2e1a0b2c53d02ca 0x14dc4d4453d8a22 0x162e0e786008aff))) (q (q (w 0x15aa30cc0e10f45 0x1a7a311c571067e 0xac424d4645946e 0x11ac243464d8a46) (w 0x194629b83a8890f 0x196e0928af10c29 0x226a32ec2cf16c1 0x564115465f8062)) (q (w 0x107c20688848d03 0x1a260e586948d07 0x10d441b46978456 0xa0614088c28d3f) (w 0x2d4a35bc0e10205 0xb1432846b982ce 0x2f1c01883cc8ca3 0x10d43fd47078436)))))) (q (q (q (q (w 0x1dde2eb88750c4e 0xbca30cc6190241 0xb541ef47a586c6 0x1fde17284bc85ab) (w 0x17a2402c2470211 0x16c429682b1019a 0x226e3428256819b 0x1dea455c1ab0d15)) (q (w 0xdbc28248af8976 0x230e0a1849c8a0b 0xb52476c1491705 0x1c241ed42d581a2) (w 0x241615083cc8e13 0xf34203808f07b5 0x20fc1d684350192 0x14243c1408f886a))) (q (q (w 0x245e16e84b89227 0x248e25982c507bd 0x9ac4768b95042d 0x1c1a4abc207173a) (w 0xb924afc773040e 0xb3c54a404d809a 0xa841d684bb1162 0x25de1bb893e92db)) (q (w 0x11fc4c5c14b0921 0x26a60998278932b 0x15d43c949b18c1e 0x9e42ad860c8aeb) (w 0x98c39387170cde 0x231a4d9c5cb04c2 0xd744ba49df80ba 0xa424fac5cb0c1a)))) (q (q (q (w 0x19f40984a1b8d8a 0x28be2948278943b 0x20fa519c1b502ad 0x28bc43e4a35886a) (w 0x153c2c14a37826e 0x173c3d18a311052 0x6142f687790b9a 0x28c620b872f04c6)) (q (w 0x2c3e2885f0016 0xf1423983f49487 0x297617483f587a2 0x17343d183570651) (w 0x29743fd85ed0d96 0x2f43978263030a 0x1de41d68a43120a 0x20ca194c00b0f2e))) (q (q (w 0xeb4491854d146a 0xa4449288288d97 0x2b8429486431247 0x98c36580cf0e92) (w 0x165c3bc84170e5e 0x1fea365c59d0b32 0x2f92365c6cb07e6 0x1cbc1fa87fb1226)) (w 0x1f1448282a1017a 0x1e5c1d683290d96 0x3298016 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,262469584605124754286561083396),(4,138554573168781),(5,66527433515093),(6,220453289377796),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(21,1135026966690889852),(29,882795697455374469),(37,77078356160951919157158050),(38,963883583378350223),(47,47834259169287),(48,1035947774888738918),(56,887303695062114436),(58,468426593351049284),(67,633898146196781234302221664415),(70,119860593524788),(71,38387305919405101037461524),(72,9445881521099398504638),(75,936844940431990924),(77,7674638264415529607308),(84,73753367372096930460311716),(85,9445881516150320652447),(86,1000293939306824141793743487026),(87,1466523),(88,116010960257179),(90,67103426701360601070977159),(93,67623992074276),(99,32038784983802034472189980),(102,9445872504003733594313),(106,57181517570055),(107,32040297805993102333558828),(109,97317852872742),(114,1126021967331434643),(121,1148550411634647206),(128,986391683158745228),(137,47834259333127),(151,77380661375799826956173471),(152,123315119524099093088845846),(153,140204712960173),(154,4685909891720273322016),(155,1148557009375518910),(156,77380587052828650168197173),(163,9408965504507206557855),(169,10773389486384832880644),(171,11544076420),(174,468422194901843975),(177,544992186539368455),(178,508963939410526255),(181,11678310534),(194,139104395829405),(196,604186074354943536047022768328),(197,4612194982366663966756),(198,468427692728459272),(199,1806001728584532012),(202,9335115478367811158180),(205,14647097629632178044934),(207,508963938873499696),(208,102266259734690),(210,29140413980717),(215,792729752356135052),(217,140753394712749),(219,1351821),(220,9003056068993060733060),(221,999888188389695642),(226,9334836216703309029521),(230,3355828239),(232,3557064724),(241,10256777048638680711186),(244,71938096822548198350643345),(246,1783483730447704081),(249,68723436593188),(252,77380661380311125580972207),(258,51682885648403),(264,900799097895395409),(271,981897982155915292),(282,6124886547604452458596),(285,468422195505561607),(287,122056462278803),(288,5152341178370962201361576002699430),(289,9445881518899099820187),(298,1148557008570163388),(302,1139514621251829917),(306,224851335888900),(310,69825297080351),(314,1144000075715584085),(316,140200551743650),(320,1148539963320819869),(321,9334836222201068511389),(329,887298196832829572),(330,896305396087570564),(331,950348591616016516),(332,124804368744580),(339,262470492295739760873408970758),(340,572024230469156911),(341,11953868506667541897220),(342,53881573171238),(351,954875284611965060),(352,1026932878649892996),(353,1026937276696404100),(362,56630687973383),(370,963883583378350214),(371,1035941177416278150),(384,5838979091),(386,1837526928123871308),(388,923326993851793540),(390,490925348289396781),(391,932334193106534532),(393,1842020077893992452),(394,986377388634980484),(395,1787976882365546500),(396,119860593524899),(399,468416697343721540),(400,544996034964398118),(404,42540427923886377474907600138229440597),(413,1139540458633936948),(418,567521730286616628),(420,4685981960860726591535),(421,38387453479846891496267846),(425,1153061706366836926),(428,13429788191944442740780),(438,262468980142228457770855866374),(446,9445818437715709345954),(447,4169432588350818263045),(448,9076843046385531273315),(449,7181320245),(454,1080990362527146057),(458,1013429776952729720),(461,8302039255746660786296),(462,15089905074489046384646),(467,1080987069898621072),(468,1071984270166769830),(475,14757823148216879308818),(481,140202833338510),(506,109957673050197),(510,69826371084375),(511,15053110685878018891834),(513,32040076400019976550449180),(514,1139531116677685405),(532,6124886547604116897844),(541,436893149621911583),(544,1139541013221908612),(547,1139543211977072799),(548,69824827531295),(551,68726054076475),(576,77380144848943670346776751),(579,1148540514217484408),(581,1139548160853319905),(582,9335119980315284979874),(589,1062977070777794724),(592,25994192743176142491533316),(594,5152341178370962201361576472658097),(603,9408924972109419585698),(605,572019280922140745),(608,508966138433806372),(635,3911178174619298734118),(640,572025878461669447),(641,572025877991931983),(642,2515298597341762028529913644523548),(643,139100904914972),(653,13429734148748914294828),(654,13429788193594314162220),(655,980486596373007170792585642030),(659,9445881522748665798861),(664,1080994217999302828),(665,1135039063399170220),(666,633901471333153050184327233708),(670,309519165997616821111408246830),(674,38387490413869084560539692),(675,13503521126143398363182),(676,13503584176538181550126),(677,8560320698775009566884),(686,74357498236005668106059951),(687,1080995317645164718),(688,1144046262788145326),(694,4686022496006420889647),(698,9408947495606993428642),(703,1076490610653593680),(709,572024227046481959),(725,15235457220),(726,1022421581635739802),(740,9445881505697040752710),(745,633902378027486230457500319903),(746,1144052860663316666),(757,1148557009174192318),(759,140754468831420),(761,468430990793293846),(776,1153061708313116862),(777,9298185943824139460677),(780,67102983966009075791274104),(785,508966138500735024),(790,213856219611140),(791,999903581552484499),(792,216055242866692),(793,218254266122244),(794,140750106255527),(795,1751958533056086060),(796,222652312633348),(797,468429890140897318),(798,139104396026013),(799,2656412220204165152772),(800,53881573187643),(801,105014904504479),(802,633902378211998707190869541023),(803,103915527094429),(804,140202833739935),(806,8892375604549394178212),(807,138005085593796),(808,1044962118283944007),(809,1148550408748392593),(811,3252503),(813,631424986976148929156377723039),(814,2150158273491163044395282338037764),(815,3136216737647807332357),(819,8275502924779131608366257556463664),(820,3318049),(821,3350817),(822,3252517),(823,139100905914530),(824,3350821),(825,1769972931565568044),(826,1751958535203831884),(827,1783483730447679532),(828,1769972933713313868),(829,1819512527466643500),(830,1842030525603495980),(831,33853833920188962826453008),(832,11207589910),(833,37782842955549641307177004),(835,140750240579633),(836,38085074311364760010285086),(837,37480611392548597035008028),(838,103907406004260),(839,3350845),(840,9445872508951535780027),(841,14462814841979846115358),(842,38085074311364760144543774),(843,311992928758700117303125852182),(844,138544975355956),(846,3252549),(847,4685936918815998361673),(848,3318085),(849,77380587606819239265419426),(851,3252551),(853,76473561164686140237529182),(854,1824016129241759820),(855,1783483732595425356),(856,14647120165776485146642),(857,218259904036963),(858,224307217989731),(859,120407194837132),(860,262474420308385197304903254020),(861,216060880781411),(862,222108194734179),(864,32040297805993104481304652),(866,102266460979345),(867,80273342496875),(868,734156016010969188),(869,348491185552487110514877903007768304607317),(870,9003074083391570215053),(871,1026900988382969956),(872,900800198816596040),(873,954843394345042004),(876,141304223744096),(881,1134987379439861884),(884,1143994578694602878),(885,1080944183911415920),(886,963850593599782998),(887,1035908187637710950),(888,1008886589873487968),(889,80273342496820),(890,711654512695975969),(891,631419243840446821342454792354),(892,657604719426961424),(894,62127306473489),(899,2028451434957481429006239620284422),(900,38387232159450403762126901),(906,906210194089666828644727259214),(909,486445941139087380),(917,68726724984891),(930,8854932610720404930640),(935,1153061709319676092),(937,9003042556542897651821),(938,74357498236005668643004591),(940,37480722248671019093557292),(942,126459139006569),(944,4612231016111485501508),(946,382835108740366365),(949,7382818917),(950,56631627382820),(952,88255422205023813929861124),(953,6778429460),(955,1157564200508973143),(957,1837526928593690702),(959,981897982156251301),(961,486445941139210293),(969,9408947495607328972962),(974,468429891147628597),(975,125357748330601),(976,262461424171356899302904479748),(977,119860593524856),(978,941309501624598596),(979,77380587633871627583520972),(980,69824827269151),(981,4026966036),(982,1035937871297044532),(983,80273342496888),(984,14647138180724011745284),(985,14942340133497879494687),(992,855786744209186958),(1002,37480611392548597236351004),(1011,5192928282312693409317498884710557),(1019,4990062091780815740251610734182534),(1026,10537238589),(1032,57177154953221),(1038,57177826041861),(1040,9408947495606255190178),(1042,139104396026044),(1044,132503634845858),(1051,463922444504809545),(1052,1148550411634221218),(1053,69827377741886),(1054,69827377741855),(1055,51682885672982),(1056,4612194980716322824245),(1057,69825297276990),(1058,463922444504735766),(1059,69827377766431),(1060,2576128480483359901457799293485060),(1061,131401304367238),(1062,572025879736934462),(1063,1153061708313116883),(1064,51682885394454),(1065,4161183766),(1066,47832916992031),(1067,1153061709319864533),(1068,8744711522236567945300),(1069,77380587633871624294744226),(1070,13489864788),(1071,8053850184),(1072,13489569844),(1073,5637734452),(1074,140204713083068),(1075,1580821749363753036),(1076,1153061709319930044),(1077,9261364533069014925476),(1078,6443139144),(1079,15100182600),(1080,4464621033075656753200),(1081,6443155528),(1082,141295700902008),(1083,76473561187228334476247236),(1084,572017632124526614),(1085,77380661380311127191584943),(1086,9445881522748867313852),(1087,954868135906754644),(1088,1153060609002873020),(1089,139104663568468),(1090,32039854985043497118449708),(1091,572008835561537558),(1092,1080990362929848372),(1093,76473561164678446676459677),(1094,1153060609002676412),(1095,8053768264),(1096,140754468438125),(1097,47834460618772),(1098,1148550411634647238),(1099,1139532766213980314),(1100,77380587593335931865440432),(1101,14315231881091403317276),(1102,9371954918370892693659),(1103,76775054650753708889202830),(1104,463926292795432998),(1105,277332120402588647808677019694),(1106,887266306565939270),(1107,9445881522749001547998),(1108,32039670540121858879045636),(1109,37480611392548597034950684),(1110,4026966052),(1111,1010197459621084664344995340361),(1112,572010484829143110),(1113,4161183782),(1114,76473634987712128990462130),(1115,454917443333685301),(1116,140750240481341),(1117,51682885673030),(1118,9445818464106941382829),(1119,1148555905367113890),(1120,508960090515308561),(1121,9003056068993060732965),(1122,1026930671908069428),(1123,508960089106333704),(1124,846779544954445964),(1125,4169432588350818664516),(1126,495453140528119846),(1127,4169419070955336572998),(1128,382843355278901268),(1129,103364630290565),(1130,69825297104934),(1131,9445881522749001547966),(1132,572010484829167686),(1133,3557081110),(1134,47833453740054),(1135,103364764606611),(1136,7674638263315883761806),(1137,9445872506202756776100),(1138,594278926303840326246733062286),(1139,72543814246074258574942350),(1140,120409141010589),(1141,562996686222671901),(1142,38387305743746020650663942),(1143,9076897086833086128283),(1144,563017031214342189),(1145,572024230469419055),(1146,9003056068993060806820),(1147,486445941139071012),(1148,9298185943824139755625),(1149,9445818464106941358256),(1150,113260906135695),(1151,572024230469492830),(1152,103365704130705),(1153,1080973868241920017),(1154,454910297112125460),(1155,9445881521099733999775),(1156,9003074083391569952837),(1157,103365704196253),(1158,468430991665971238),(1159,60480119693382),(1160,69827377684511),(1162,69827377872990),(1163,74357498236005668106084518),(1164,563017031214735420),(1165,9076870067985173766183),(1166,9076838540034976899143),(1167,4169432575156343152648),(1168,4464621031974131597329),(1169,5192915901399261559971960650457245),(1170,75564874335441879278280861),(1171,73752334255280883057311780),(1172,9076843046387409870919),(1173,103366643671197),(1174,126457259958377),(1175,9445872513900143747260),(1176,8855473099851636269140),(1177,8855401035659521876039),(1178,104464276111455),(1179,609139043659283615058012717222),(1180,887266306565939208),(1181,8781690634858913120422),(1182,9408911461862038323366),(1183,468418346611146769),(1184,131956697145449),(1185,1144046256412147761),(1186,1080950779504418839),(1187,4058752127208035786790),(1188,4685981958109867147281),(1189,544992186539212853),(1190,4685981960860727042096),(1191,103365167259781),(1192,1080994217999171741),(1193,55529364168754),(1194,5132053801287243386682336797769808),(1195,430138015797780568934195062884292410621958),(1196,1080980468465827889),(1197,1080973871395962929),(1198,1080989264558981169),(1199,25692699257127269900107782),(1200,9076870068535266418886),(1201,9076838540037124833391),(1202,69827377872958),(1203,633902378211998707192077582498),(1204,131954818097257),(1205,134154714497093),(1206,2576145826152901538770988890136629),(1207,563012082606768181),(1208,4169432588350818648072),(1209,32040334510299827558039556),(1210,9445881522749001416894),(1211,468427692459982865),(1212,954849990944653375),(1213,69825498669118),(1214,15053052129185513554001),(1215,9445872508401712857245),(1216,62129588469808),(1217,891803996355960967),(1218,58281029312565),(1219,102266460635152),(1220,6913040437),(1221,486445941139456053),(1222,15301746793),(1223,9408979020803177169055),(1224,9408979020803647135934),(1225,5570543638),(1226,486445941273698357),(1227,999903581552386183),(1228,140204712845471),(1229,94295812969522609358311705649561614565418049139261446),(1230,57181517660230),(1231,69826371133471),(1232,1004420928095117432),(1233,5838880775),(1234,1144034165945630846),(1235,1148557009710989502),(1236,1148557008569884834),(1237,1153061704957296799),(1238,792728652710289550),(1239,4685981960860727042128),(1240,633902378470293669817414828194),(1241,77380661434359817391882268),(1242,140750106263615),(1243,125357748953229),(1244,7181320242),(1245,69827176046639),(1246,572024229194080315),(1247,1148557009576886460),(1248,37480832969667857997201452),(1249,1148550408748531871),(1250,486445941138825221),(1251,307042983687456031321362907180),(1252,25390246441303524251942918),(1253,9408979023553701462238),(1254,58830852235300),(1255,27491079413798),(1256,1099004217455689929),(1257,508963937866719277),(1258,9408974517205159870566),(1259,486445941273698340),(1260,3837386691975651647561),(1261,3837377684772437008389),(1262,9298163434072474353694),(1263,508960089106333713),(1264,77380661380308928101482672),(1265,486445941273698372),(1266,119687567288490562035482697),(1267,57181383270436),(1268,8523702366),(1269,141295700902000),(1270,2804229396311583113222),(1271,508966138500735047),(1272,9445881516150925017278),(1273,9408924972110828986569),(1274,9445881522749001294014),(1275,572024229395554336),(1276,3837359659931050491912),(1277,108312969494662),(1278,4612154448318535540772),(1279,1067415241073745991),(1280,1026940575633997924),(1281,105011884277854),(1282,14610325770565971460142),(1283,58830852235332),(1284,69826370846779),(1285,15053115188926749458508),(1286,277331515939669833294834925612),(1287,15053047628335000698926),(1288,1472735358306861132),(1289,262474119257702077044296835078),(1290,77078097884011393944461478),(1291,981902380337037398),(1292,9408924972110560551113),(1293,9445588753035067408529),(1294,21103644616120249430232042270942920726),(1295,3837377671030823256069),(1296,262473515126851682402793234503),(1297,1139548708260118648),(1298,1153054008510218385),(1299,6913040463),(1300,77380661380308376600780976),(1301,454892702778163205),(1302,936862533759131793),(1303,9408979020804653572258),(1304,42540427918934617317766132366222041173),(1305,12684927108),(1306,572010484829167638),(1307,633902378470266645471005474978),(1308,14942434715138039472204),(1309,14610393321811267543116),(1310,8228216247351033626654),(1311,7423673909982550660257605573017646),(1312,4612194982366664065072),(1314,123159665344585),(1315,1080983771162443888),(1316,42041825443638678169279933591151755396),(1317,9076843046387410583686),(1318,633902378359595187678180262094),(1319,112712559599761),(1320,13503584176536570675239),(1321,1144046262788169902),(1322,3837359659931050475552),(1323,1067478469435760772),(1324,8191282197671789592710),(1325,1153060609606951141),(1327,3837377677628094857224),(1328,77380144830940816776732848),(1329,609136323133309965396133789758),(1330,1148557009711120574),(1331,508960090515644448),(1332,855780147139395729),(1333,4169450606599229276177),(1334,508963389319012425),(1335,572019281996005438),(1336,69825297096763),(1337,6912622614),(1338,9335178535359663800493),(1339,21103786607842453527173196705943765036),(1340,69825297104955),(1341,3837386689776091471910),(1342,9003074085041173471396),(1343,9445818464107209556049),(1344,140204713083037),(1345,572019281391935567),(1346,1153060606586691772),(1347,77380144848956865694474416),(1348,941309501624598536),(1349,75566940623003906559590578),(1350,9445881516150320775343),(1351,1153061707238989983),(1352,508960090515300369),(1353,67076786634805),(1356,74357719601440902302261449),(1357,9408884439714182586569),(1358,999912929481842847),(1359,9445881521099398504670),(1360,9445881514501254799550),(1361,468430992873914421),(1362,140754468831389),(1363,1153060609606975645),(1365,9445881514501254660255),(1366,9445881516149314142367),(1367,1139548160517644476),(1368,9445872513900345131181),(1369,4094124070),(1370,12818202646),(1371,76473561187228334476247204),(1372,901257829432703996033602330644),(1373,68723033743380),(1376,4058752127208774099017),(1377,140204712829085),(1378,8781695141207319584934),(1379,936861434247356561),(1380,77380661380308926490812592),(1381,140204713058533),(1383,51682885287958),(1384,981901280825409620),(1386,1783487581959700529),(1388,20771662150582959212592493219796893702),(1389,9408924972660920205478),(1390,38387305887874955239481388),(1391,13221855397),(1392,139104396083357),(1393,1842018980395655174),(1394,51682885484566),(1397,436900845800644625),(1398,1153060608667312285),(1399,2150175605558518084894544191930412),(1400,131957436235919),(1404,4058752127208975425609),(1405,3837377684775725768740),(1406,14462706763836066160646),(1407,604179118308506206685010403398),(1408,3006791),(1409,9408924972111030313161),(1412,508960090515283985),(1413,1153061705090981983),(1414,1130538761300140230),(1415,77078097870495646521802942),(1417,572025879535558743),(1418,140204713017501),(1419,125908377288905),(1421,311992929976338370547801489438),(1422,463918595878494230),(1423,9445872511151297233053),(1424,4169432590550513066057),(1425,1148539965468762310),(1426,15053106172380236595276),(1427,1783494179029688398),(1428,5838782483),(1430,1918587496001439842308),(1433,1144031963700273247),(1435,8523538463),(1437,1148541614467727558),(1438,1153054010859307213),(1439,508963937866604583),(1440,4612194982366664106037),(1441,4612231016111485394997),(1442,2515298598550983041090666382344268),(1443,30830486416546749686530052),(1444,314468810017979606455237853228),(1445,4464566973385440542788),(1446,53332622811168),(1447,14295171158),(1448,1571814550109012044),(1450,2515281263460723056649335816421404),(1451,1026938368556441637),(1452,262470492295739762521602695174),(1453,572017631654699070),(1454,4169459613798484222000),(1455,1008926177124515936),(1456,32039854985043494433767428),(1457,3837359664329499680836),(1458,495453140527923222),(1459,55528894382100),(1460,9445881522748464660670),(1461,15906218141),(1462,1143983578611597332),(1463,554003234286264358),(1464,4686022496006420889679),(1465,423386199232208969),(1466,572004986935435337),(1468,1918587497101152796676),(1469,14610298741271156154444),(1472,8523595835),(1474,9076870067985174806567),(1477,9003074085041039229100),(1478,549493036447842323),(1480,468429893160902701),(1481,9076870068535266394247),(1483,262474119257666047147497807878),(1484,9076838537839242788999),(1485,3837386685927331012676),(1486,6912720949),(1488,9003074083391569174565),(1489,9445881521099197178046),(1490,57181517250568),(1491,56631627259952),(1492,20771439051508284711458845205685714988),(1494,3837386693624247951413),(1496,468430992404308041),(1497,3837283095438514511909),(1499,1652879341253935148),(1500,2292187139941694766760776815820844),(1501,69827377856572),(1502,90713736257556),(1503,279807396018245097444260397102),(1504,1035941177416278159),(1505,103907406004244),(1508,572024229798355023),(1509,32038674249289998169948164),(1511,1144053406257627164),(1512,56631157776406),(1513,68726724976693),(1514,119688342123810798424244268),(1515,56630687711263),(1516,572025879736934494),(1517,508967238012370989),(1518,262472608100423055156992917548),(1520,563012083211108429),(1521,5704687621),(1522,139104060448925),(1523,4685981958661636603942),(1524,2150150837085292685595450418700306)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x99c32188550e91 0x2f942bc85290522 0x1fea2bcc2630ef2 0x2f4397857907ea) (w 0xca427687c5120a 0xca60058797075a 0xfd6131848512fd 0x81c1fa87650e5d)) (q (w 0xfd600587970296 0x22ea2bcc42d107d 0xfd23b2c435168e 0xca600588150652) (w 0x20fc06880c90ec9 0x81c10d83f5817e 0x2040d047658296 0x1ac18481251177))) (q (q (w 0x3843d1846d00da 0x41408480df01ba 0x1d94489c3390ef2 0x1cbc224874907a2) (w 0x25b400587fb082e 0x1ddc41587fb0ecb 0x21d430d8289051a 0x175c19486250c4e)) (q (w 0x245a194c00b0f2e 0x6843d1829103ae 0x14bc2e685cf0c86 0x98c06685ef0bda) (w 0x120c2d887790e5e 0x1f14224874909d6 0x2c40a83291012 0x19bc43241d7882e)))) (q (q (q (w 0x4cc13c85eb0ab6 0x62248bc5b10ef2 0x16c429084e9030a 0x2b8c45741898906) (w 0x25b651a80d1115f 0x2f439781891056 0x20cc0eb82e9011e 0x1e5c40a83c5122e)) (q (w 0x62600583291012 0xfd20ebc94f0939 0x11cc1fac3d11226 0x244e005872f0e92) (w 0xf7406880c90e0e 0x11243bb8207075a 0x28d600585d710ea 0x105c51a896d011d))) (q (q (w 0x186c144828d1056 0x175c0c4862510ea 0x626194800b0f2e 0x2b7c15f82611509) (w 0x13a424b84990072 0xe624185b10a42 0xa440ec845b0249 0x173c32181a10f46)) (q (w 0x17b4296852f0b9a 0x16c43bc826317ca 0x764148496d8c4e 0x173c32181a1024a) (w 0x10b42f785ed0a5e 0x28d631385b1107e 0x17b419c852d1445 0xf3420782a70bde))))) (q (q (q (q (w 0xeb451a80d10192 0x2f431385b10ef2 0x11243a4896d0e5e 0x2f45e187971012) (w 0x103e42f896d0e5e 0x245c41984490e92 0xca440481890ff6 0x2c3cb8207102a)) (q (w 0xca6553872e8313 0x6242cf8595082e 0x2f4194496d8016 0xeb44b6885f120a) (w 0x1e5c0c4859f0b2a 0x103c3fd43298016 0x1d24194880912da 0x6242db88330892))) (q (q (w 0x2c3cb8207102a 0x1fec3b288328653 0x3441ee440f8016 0x20fc06487068ecb) (w 0x20cc20b84491226 0x2c10387770eca 0x22bc0474707875a 0x1fec20787650e0e)) (q (w 0xa2414687771056 0x20cc19486250c4e 0xeb43cb81890b6e 0x75a047c00b102a) (w 0x1f120c4c5b1056e 0x1b2a0ebc8151462 0x1f1440a81d70b2a 0x68416e855c83af)))) (q (q (q (w 0x167c2e685cf0f46 0x3342f785ed0a5e 0x120c20b872f04c6 0x75c415898d0b62) (w 0x20543bc808f097e 0x17d41fa40cd8f8a 0x11243a4843508e6 0x110424e41d78e5e)) (q (w 0xf3414d82dd892e 0x105c397818903ae 0x20ac4c685b10906 0x3343128289051a) (w 0x205404784bf075a 0x16c416e40cd8f8a 0xb76224874883af 0x15f2066c0cd10bd))) (q (q (w 0x20e42a68137145e 0xca44c6882a8653 0x33443a8833122e 0x1de404784bf0bae) (w 0xe441540cd902a 0xba426f84e51012 0x139441543f5878a 0x3341fa8625081f)) (q (w 0x3363cb8815011e 0x12ca1fac5370af9 0x17b42b985950b32 0x17fc13385bd0522) (w 0x17bc5cb834316b6 0xb140238413080e 0xeb421a88b1107e 0x13741f987f08883)))))) (q (q (q (q (q (w 0x1dfc1c285848abb 0x125c2e688290562 0x24bc34883858932 0x15742d884830a42) (w 0xfcc3b1455d897e 0x1e7a2aec55d0ae7 0x11042ae40398072 0x23c0668039097e)) (q (w 0x154444c4441878a 0x1c5c26e866f0e4a 0x1fc22aec263097e 0x15f41cc852109ba) (w 0x19ba365c4bf0b06 0x105c36585510ae6 0xe4220828b0aba 0x11061e2808f019a))) (q (q (w 0x13743b385b1156d 0x157625f813b0282 0xa442ca85990949 0x17fc13385bd0bda) (w 0x2e5c19c834316b6 0xb140238413080e 0xeb421a88b1107e 0xfcc3fc44a58bea)) (q (w 0x12fc25284e30ae7 0x23c066844112d2 0x1b2e271872c894b 0x224c14d8bbd0939) (w 0x91c13186cb017a 0x25042d88483094a 0x33404784bf0882 0x1a442d383848883)))) (q (q (q (w 0xe1629085b1125e 0x1c9c54384170fe5 0xe1412d82631052 0x1d7427188130a42) (w 0x11043de8769097e 0x2032220c0cd011e 0x15741c2832909ba 0x20ba01cc4bf0072)) (q (w 0x138c36444a589c6 0x16c443284a48e0f 0x203201cc0391282 0x154426e857d0a42) (w 0x157441483290cde 0x17aa194c25b097e 0x26a433785eb8ab6 0x250425284850e0e))) (q (q (w 0x219201cc0390652 0xf1401c43298b62 0x19bc414887a8073 0x204c290892f04b6) (w 0x1da425f875d09c6 0x110401c88190b96 0x1e3201cc0cd011e 0xe143c2444189ba)) (q (w 0x23c25f855d0882 0x1e523bfc039019a 0x23c3bf887b89c6 0x15f23bfc039019a) (w 0x1484449c8290aa2 0x1d44220887b0cde 0x23c25f877f04b6 0xe43c78039019a))))) (q (q (q (q (w 0xe6066808f09ce 0xce415888e9148d 0x101c0c48b9703ae 0x22c43a3872d0826) (w 0x1fe4224805f082e 0x189c25f84e3075a 0x250430d84a512d2 0x2504241887b0c4a)) (q (w 0x138c40941898c4a 0x9842f38b8a8893 0x16c422484830312 0x33404784bf1282) (w 0x33427380390c4a 0xe1440d4039811e 0x1dbc26e84e31006 0x1efc40f800b097e))) (q (q (w 0x138c40d408f8072 0x207c005808f0c4a 0x1894449408f8072 0x138c401881b0a42) (w 0x23c12d866f09ba 0x2c25f880f0ede 0x2c2738039103e 0x1e5a01cc039103e)) (q (w 0xe14047c8091312 0x23a066c7c50ef2 0x23e3e280cd09de 0x2fc316868512ad) (w 0xf74064895f017a 0x175c42f8435019b 0xeb43cb82d5103e 0xa440f5863a8313)))) (q (q (q (w 0x5843cb8b9d04ce 0x1de4243812e85ab 0xf7421b885e8bcf 0x179c3a44685819e) (w 0x4cc43e852d0d0a 0x20cc16a88090b62 0x23e04783ad0312 0x131c41583851011)) (q (w 0x23c25f8779099a 0x332047c7c50072 0x207c1d687970eca 0x1ddc41584cd0bae) (w 0x175c047862510ea 0x1344005408f8072 0x23e01c808f019b 0x91c0c4c0bd0f55))) (q (q (w 0x1e5c131872f0bcf 0xe4066808f0d0b 0xb341d68708811f 0xca4404476589a6) (w 0x1d9441984d305aa 0x1a143cb808f0072 0x21d434f87fa85ab 0x175c1d682d50c4e)) (q (w 0x2a16ac08f0072 0xe404782d5099e 0x23e12084b88073 0x19bc13082790bd5) (w 0xe16277838485ab 0x1576271855d0ee9 0x1b422f5c64306f9 0x1a1600f80150036))))))) (q (q (q (q (q (q (w 0x15462be85510cdd 0x2692348c6911051 0x68234fc54d0a9e 0x13b43e247658a52) (w 0x38403687a28eef 0x2a623bfc1050212 0x131c4eb485f8a9e 0x224e2e685f090fb)) (q (w 0x29f2328c1590ca1 0x157c46b489989d2 0xdae1b584788abf 0x17a2246c5cf0919) (w 0x11ac34248af8a5a 0x169c5c5491388c6 0x23b410b49178bd2 0x17b424685ee92af))) (q (q (w 0x27d42af425d84ba 0x157e02a88c6891b 0x85a4afc53b1771 0x6fc083496d828a) (w 0x263620080ec837f 0x1fda4ebc05502fd 0x206042808103ce 0x2c8a038c03700e1)) (q (w 0x13bc32647f788be 0x27b619189ec8c9b 0x2c82511c4c71545 0x18844834a2f89ae) (w 0x217e276885e920f 0x271a457c5b1115d 0x13244a649c78352 0x28c62688ba4929b)))) (q (q (q (w 0x26ca51ac4df1759 0x16c412e49b38c36 0x5e00b80b484bb 0x2efa05ac4f90a79) (w 0x13ec4af453d89f2 0x2060ef808092bf 0x26520efc27f0fcd 0x131457c44c7898e)) (q (w 0x1f9e27e8a20898b 0x77a00bc311002d 0x260433341df8c3e 0xdbc02d8b608ccf) (w 0x17bc2e787649303 0x99c5ce47658bda 0xe6e229839a932b 0x15aa229c4ef10ed))) (q (q (w 0x2c042a348778362 0xbcc4c082f69443 0x1b7428e498189ca 0x91607482449487) (w 0x482523c67315f9 0x1ea43a44a5d81c2 0x2a560ee80f2950f 0x11ea54bc2a71301)) (q (w 0x13443f94a998736 0x2aa627187f89547 0x181255bc4d11031 0x10d445888d50ca2) (w 0x2af61f989689163 0x120c44c81b51715 0x1d9c2618768957f 0x1e042a6893c959b))))) (q (q (q (q (w 0x17b249ec13d0282 0x1d9a569c5a70b32 0x1ef256bc77509aa 0x219256fc7c30992) (w 0x253c0eb4ae785aa 0x120c27582b50a96 0xa440fd86a283af 0x253e0fe82908d47)) (q (w 0x1aaa574c323055d 0x1c6a2b2c5090aca 0x1f409246ab89ba 0x120c275854a8e37) (w 0x2bd61a8809c95e7 0x127a57bc07d024a 0x2be62d9852d0572 0x294e529834f0979))) (q (q (w 0x2bf6124824d0cf5 0x1ec41d98a2f0d5d 0x82410c4b0187ba 0x19463288878960b) (w 0x22c621a88431161 0x344115804907c1 0x2c1e27085688093 0xa4a588c36f0add)) (q (w 0xae418c801b003e 0xa7c32e4b19857a 0x281232ec2fb05f2 0xf8443c87b10686) (w 0xf740e98842940b 0x12502ca0510f2 0x2152002c207028a 0x39400f4b2184ce)))) (q (q (q (w 0xc1c185846e81cb 0x2cae1d983dc9647 0x192c0614b2f887e 0x14545ea4b318c5a) (w 0x2b541b785710ade 0xb410b45158d5e 0xed41024ad59662 0x11e420589e4840b)) (q (w 0x3d44a949e5969a 0x2ce60ad88b2966b 0x2cd44f24b5384e2 0x10d450280d10c66) (w 0x281605980b9040e 0x5fa59ac0b30c71 0x14525adc1f700ba 0x2d861ee83b30f62))) (q (q (w 0x10fc2fe8b1115b9 0x4c40e5867c9623 0x3245948301040a 0x81c3b988ed076a) (w 0x268c0e887ab0356 0x18e40564131840e 0x8a4180815f07aa 0x9ac5598a0914e2)) (q (w 0x7443b981490262 0x24d41024b77840e 0x2cc43218283010a 0x8c035806916be) (w 0x237c08286f101c2 0x2ddc07e87230212 0x1d8c3fa8039048e 0x81c4d187a90e7e)))))) (q (q (q (q (q (w 0x180c1ea80ac810b 0x9ac2e38a090452 0x81c4d188ed0c72 0x8140b68b10815b) (w 0x5140568b290602 0x254c3d58217005a 0x81c3fa80850507 0xe443684bb09c2)) (q (w 0x2c442fe8876810b 0x4c407e889a90ef 0x2d8443b81a70c6e 0x9c43fa84e10976) (w 0x21de103822904d6 0x2cc2042c0850ff1 0xe42eb88770192 0xb144c1870490ef))) (q (q (w 0x204417b891f02b2 0x3f443b802f004a 0x1cfc01e87f516ee 0x12ec14184e10f52) (w 0x21b410387f509c2 0x1fec3ff87f9010a 0x21601c83ef0f16 0xa0e0a588f712a5)) (q (w 0x21de2d9896b0f39 0x17aa44dc67d141d 0x17b42f785cf0a52 0x2cc05c86388bd7) (w 0x16cc12385ea91ef 0x1ea439f8763126b 0x1fc429088989307 0x260c10b89530286)))) (q (q (q (w 0x1ffc2d982070c4a 0x1e2a042c08507de 0x216042898387de 0x2bf2507c0e115a1) (w 0x142438f89c5166a 0x91c3e985ef12fe 0x23dc57e4b118f9e 0x2b4422d8a9c91ef)) (q (w 0x14b412e80e10c86 0x17bc588810516d6 0x2d4c4d188f70e3e 0x1ea439d8abd16ee) (w 0x1d6c3e98247040e 0xe43eb86270f0e 0x24262848908957b 0xc04102826b1439))) (q (q (w 0x51405683b50192 0x1eac4a98217005a 0x1f5c55e820716a6 0xe43c387cd0fa6) (w 0x6145078104943b 0x1f4c47b871f088e 0x16c444c4447848e 0x50c42c87cf141f)) (q (w 0x175c0e88773157b 0x2af410b4b118ac6 0x1cec588844712a6 0x81c5a987a91346) (w 0x1f342eb8a1d0ac6 0x2143c387d90fba 0x81c4a944478072 0x2af605c8a2a943b))))) (q (q (q (q (w 0x2c463bc82d50e9d 0x10dc59ac94517a1 0x121c296885696fb 0x243c5858a7a96ff) (w 0x2c2e126869494f7 0x2f4251bc2d5146d 0x1cd421b8b83819e 0xd5c1724b878ed2)) (q (w 0x50449e84bd09da 0x28dc1abc019027a 0x16dc2a685cb153e 0x2a1c4194b898bea) (w 0x2afe2748abe950f 0x102c32e4b8f8a42 0x25dc17c82a5058e 0x197626f805d06ee))) (q (q (w 0x2e3c5cac9531011 0x2e7e2d98247040e 0x2b9a5d2c5b30bd5 0x45a5d5c7790b66) (w 0x45e09380cf01e2 0x252e3a0894b0e85 0x81459881170f55 0x252c10387ab0092)) (q (w 0x295c04a802300e6 0xe8c1e7829b00e2 0x2b2c278858306a6 0x18445b485a3085a) (w 0x9e441485550096 0x91c130825b0cde 0xfc456184730072 0x16cc43285b30a4e)))) (q (q (q (w 0x1d1c5be881280e3 0x1cc5c3807080e7 0x2e243ba8ae680e3 0x1c62d983d100e2) (w 0x118c4898bb100c1 0x2ab433780ab085a 0x16cc496886504fe 0x1ce1f880618a4e)) (q (w 0x21943b3824710ed 0x157418c83bb1596 0x2ab429385b300e6 0x58453d407384fe) (w 0xfc426887c31266 0x9fc1e880731026 0x45e06783e080e7 0x2ec21d1c96b0f05))) (q (q (w 0x1634493455d89a6 0x227409249138756 0x227603d8af7023a 0x249e0a584df0301) (w 0x1cda499c4370e6d 0xf445c4878f1706 0x2aa499c9330b66 0x1d4404681a108c6)) (q (w 0x9fc556826104b6 0x1e542d9852710ca 0x98413c804a9297 0x295e1dd85ae8097) (w 0x29ee09f81410632 0x1ffa5bec6810971 0x23da5c1cacb07de 0x81c5a981d11346)))))))) (q (q (q (q (q (q (q (w 0x2eb63fa88ad170f 0xa6c2ab8a7f05e5 0x50c57c849f16be 0x13bc3dc82cd115a) (w 0x296c48b85a70b9a 0x984123878b0a42 0x1fcc3b1866f0516 0x155e2d98b8f1546)) (q (w 0x226414889950fe5 0x155c3488bad0286 0x2a9439187630b66 0x155e3c587fb0a42) (w 0x96c33788290901 0x29fe2288a9e8903 0x124a551c1611141 0x2be626f814d054a))) (q (q (w 0x2ab23b2c66f0ec9 0x25ac4c04aad84fe 0x268c4878b290a76 0x1fd4166820702c2) (w 0x16cc3b18ae70fe6 0xeec1fb803910da 0x1e2c42b852d16be 0x11ac097496b8ffe)) (q (w 0x81c11580cf0e7e 0x1fcc3c581610ec6 0x2aa44b589f50b6e 0x4cc3b189a90ff2) (w 0xa0c403496b8ffe 0xe361c68ade975b 0xa5a56fc5a3079d 0x215439d4baf8632)))) (q (q (q (w 0x139c4868708976b 0x13da384c161059a 0x9ac33d44f782c2 0x1860308070921b) (w 0x2e242b187f30ed2 0x147a038c3d10b66 0x228441b81cf13b2 0xbc4e48633098a)) (q (w 0x8742c880a50412 0x14244df824712a6 0x58c5118491064a 0x17d401c847f0296) (w 0x1fc43b38060814b 0x24b42b18071014a 0x1861e885b31712 0x1843c5894b1265))) (q (q (w 0x273427b40618ac6 0xf72038c4c30296 0x58e2d980cf1226 0x2cc455285091389) (w 0x1d3439c8a050e26 0x52c3b989cd02c6 0x2ccc102804909ba 0x58e103803907a2)) (q (w 0xb431980f713c9 0x12410287ab042e 0x98c5d244c3840e 0x2cc43ea881c89ef) (w 0x29c43eac2050a3f 0x268c21a8b53170e 0x1e0449a4913840e 0x1dcc4a989cd1226))))) (q (q (q (q (w 0x175c0b184dd0296 0x58e10385630072 0x1c40b184470fe5 0x9345f4407180c2) (w 0x1c942618b8714e2 0x2d4c102874109ee 0x1d9c4018207166e 0x1fc43dd880d086a)) (q (w 0x272038c06100e2 0xd8c37d816380f6 0x197638c84790cba 0x1974095889d0df5) (w 0xf443b281fd04f6 0x10d44f482050b66 0x19763a884f70e32 0x534152805b0065))) (q (q (w 0xb1c16786af0c66 0x106c07c80f70816 0x197439b403395fe 0x1c4030879b166e) (w 0x1c43c580710f0a 0x1861f880710f1a 0x1c613980cf110d 0x2963c580a50fe5)) (q (w 0x3e643e816d0641 0x1e92190ca2105b1 0x2c643e48481059a 0x206455b829b056a) (w 0x16a42e68b8f079e 0x2b2c52d88810f02 0x255a240c5210b66 0x81c4d1820504d6)))) (q (q (q (w 0x220412389e90cbb 0x10d452d85bd0c06 0x1eb43d2487d8902 0x13bc14d85810f0a) (w 0x1d4448b83cf1052 0x14842d98261171e 0x296c2e785a91102 0x16f42ff853710fa)) (q (w 0x1206240843514b6 0x85c4d18a7911d9 0x27a410382050cba 0x10d43d2c2470cbb) (w 0x169c1308b8a90fb 0x221e2908a5b1102 0x1842d98481097e 0x1842ab8b828903))) (q (q (w 0x2b7c53240618902 0x2572240c5b304f2 0x2bc40ed856b0132 0x12043378ae70a6e) (w 0x2eb41418767101a 0x14244a082470b66 0x14c41988335065a 0x2a8c4314099837a)) (q (w 0x1d44573878f0072 0x2643c6879b0b66 0x1cdc362809a8133 0x1c6409581270df6) (w 0x1d44131825b0cde 0x1c404d87368507 0x96c33786fb0d8a 0x21f43ca87511182)))))) (q (q (q (q (q (w 0x6f42988335065a 0xa0a04dc099086a 0xcd404c809b10fa 0x2660de8531065a) (w 0x26e40688770f35 0x12d4259816905c9 0x222433783f109ea 0x17fc29b87a50ea2)) (q (w 0x16a42de809b086a 0x215c2f4859f0b4e 0x91c2d983d10132 0x28b204cc0611282) (w 0x13d425941bd8d8a 0x1fc04e834f070e 0x6f437d407f8d8a 0x1d441b1837b0cde))) (q (q (w 0x10d443e84790f2a 0x172c12385a90136 0x16cc18387a70b9e 0x1fc37d42839282) (w 0x2a9433787190256 0xa0c3d287511112 0x26c21a85ff0a6e 0x169c2cf8941048e)) (q (w 0x172c2e785bd0b52 0x16cc18387a70bca 0xe8a03fc0610132 0x16a43cd80998b66) (w 0x17bc2f6880d0a12 0x26e4a085b310ca 0x6cc2988a85079d 0x17bc21a860304ce)))) (q (q (q (w 0x16cc2f685bd0b52 0x1fe030807f0136 0x1ce40980731669 0x8ac2168a8f1289) (w 0x204c103816100e6 0x20bc33782d50f2a 0x992039c0610eea 0x81c3d589a30172)) (q (w 0xeac58b409b840a 0x26c4be83830f7e 0x102c23c8a67048e 0x6ce01c88628137) (w 0x2cc204dca670136 0x1eac10b89a30292 0xe4141c205040e 0x26e04d8507048e))) (q (q (w 0x184413f87351351 0x11d427185690a6e 0x215c284842d086e 0x99420d83048663) (w 0x1eac4d180b90166 0xcc43cd8827040e 0xcc62178433048e 0x268c0b08b291661)) (q (w 0x16dc3934383840e 0xe0a1c3c2631366 0xe0e0b087ab1022 0x91c01c8387870e) (w 0x26c1988bcf0a0e 0x26e03f807309c6 0x2cc2198c0f70f55 0xcc41c343a3840a))))) (q (q (q (q (w 0xe1e27182470072 0x2741a983f10741 0x26a433786c500f6 0x96c3a886fb0e6e) (w 0x4ac09388570a5a 0x1e6a1c3c3870a0e 0xe1c13187330662 0x26c03f8061048e)) (q (w 0xfc439c407380e6 0xe1e039874e8137 0x1c42240c3f10f91 0x14c6417894314d6) (w 0x142429786430d46 0x1a8a2abc7810bde 0x14243a685311642 0x155e3c085ef0aae))) (q (q (w 0x155a2f2c3751271 0xe1c252879b0b66 0x1ce03f806100e6 0x7ec03881630e6d) (w 0x11e446083630df6 0x21f43ca87510cde 0xf4444e4071886a 0xfc43c241638bea)) (q (w 0x7ec13d8162870f 0x49c33786fb0e6e 0x21f428387510256 0x1c6030807300e2) (w 0x58e47f8589106d 0x1a8c38583f11205 0x17b42de860304ce 0x10d43ba85b308f2)))) (q (q (q (w 0x1296030807300e2 0x19745bb82151225 0x155e21a84e313d2 0xfc43ab86a30dfd) (w 0x16f430182670b66 0x129453388c10bda 0x1c403984350b66 0x4c44768912894b)) (q (w 0x81c024820514e2 0x1b2a3a7c4350cba 0x4c422480f503ae 0x1d3c53884d112d2) (w 0x10d401c85d70cba 0x26d207ac7951036 0x15c430181d783d6 0x17bc2f685090b7a))) (q (q (w 0x155a224c43506ea 0x6ca365c0390bae 0x16cc36584e30892 0x11260b08be68367) (w 0x1fc03081b301e9 0x1c6252807100e6 0x292039c16116c9 0x16cc3f8876305aa)) (q (w 0x25ac03080711552 0x1fe03080710ffe 0x245c2d489d109e5 0x128c4a685090bd2) (w 0x2c458b40a58b66 0x10b416681230f72 0x22b40b68be70962 0x1ea439f864300f6))))))) (q (q (q (q (q (q (w 0x14e405281f70e0a 0x96c2fa80850fe6 0x98c3c58a1d0fe2 0x1fc13087630cde) (w 0x18455487f9048e 0x21a43ff407f80e2 0x3d6038807f0b66 0x14242d480990f15)) (q (w 0x1fc2d985ef0bda 0x1840388aa90fe2 0x2940eb86008133 0x16f404287f30a72) (w 0x16cc2f785ed0a5e 0x1fc03080710ff2 0x18604c80f50bea 0x16a41e783f1136d))) (q (q (w 0x16cc4a88109155e 0x10d4261407184c6 0x26605c82aa80ff 0x10aa052cab90f3a) (w 0x189403040f596a2 0x1fc05241b388e6 0x1a743ca8ab901fa 0x4d435686af0db6)) (q (w 0x175c40d880713d6 0x87203fc40b0072 0x2660a5879d0132 0x1e6c04c80fd0ee5) (w 0x29641386af0d3a 0x91c07e85650d55 0x1abc34e83870132 0x16cc01c80a513d2)))) (q (q (q (w 0x1eea04cc61b1282 0xda404c80a587e2 0x11cc030807f14ce 0x250423c840b169a) (w 0x3ec32e407f8366 0x1842eb89eb0f2a 0x26603f81b308e6 0x3f607d80f70439)) (q (w 0x81401941358296 0x25043cd89e90b66 0xe1c23980610c36 0xce0d9807f026a) (w 0xcc0ebc375070d 0xce04c807f026a 0x186c40685570f19 0xe42eb80990066))) (q (q (w 0x18ca019c47300c2 0x81c05980b91346 0x52c4e686af0ee6 0x1e6a03fc42f0866) (w 0x106c03f84350c36 0x6cc4a0847300c2 0x186c406407f8066 0x184019843500fe)) (q (w 0x1b2c399403388e6 0x1c439687190c36 0x16c152897080ff 0x11cc03f80608133) (w 0xc4a019c0330366 0x2144024407f840a 0x126102826500fe 0xf7a03fc9e9104d))))) (q (q (q (q (w 0x74c2a34135876a 0x1624421825b8bfe 0x27ac01c874e8557 0xc4e3ca881b0bae) (w 0xf6c1ee8047172d 0x175c2ab8784870f 0xfc4533842b8072 0xc4c533861b0902)) (q (w 0xbcc02d82ae894b 0x155e1ba88c70987 0x1c542a481830eb1 0x1a6c36f8557059a) (w 0x2d1427d86750cf2 0x186c240418386ea 0x17a63a787948acb 0x1292215c3f10855))) (q (q (w 0x6ce23980610366 0x60c252c4350ac9 0x10d4219842f13d6 0x18401c85d70366) (w 0x6ce019848508e6 0x1c5436f8b290c61 0x57402d8173059a 0xc8c17f818d05e6)) (q (w 0x27ac1b983270ae2 0x12942eb8b4d086a 0x11cc03081b3169a 0x18941f88968831b) (w 0x11cc030818d0367 0xc4e3128312831b 0xe42eb85e913d5 0x129630d807f0c4a)))) (q (q (q (w 0xb1c1ed859116d9 0x102c07d80f70306 0x1ec437045e98836 0xc9c4b8871500b6) (w 0xf5c1e781830536 0xb3416383ab0766 0x198a365c37515fe 0x81c09685930d76)) (q (w 0x60235dc08b019e 0x17449f85091742 0x14c64a187110a62 0x25c4373805b0091) (w 0x60c28483230e2a 0x1aec2de83fb0be2 0x120c36583dd0a62 0x1e6c16382cd1032))) (q (q (w 0x17a4399826315fe 0x12142d980390bae 0x7d456e418386ea 0x16c4b880310302) (w 0xc141da884304ca 0x8940fa8a7687f7 0x25c4018839d0302 0xf74182804900b6)) (q (w 0x155c16784bb07f6 0x106c20586750d36 0x12ec30d807f0072 0x9b4332812c8093) (w 0x16c1eb8b610c66 0x5744b886fd05e6 0xecc1da80f50646 0x7d40bf415d86ea)))))) (q (q (q (q (q (w 0xe76318867300b6 0xe743318b5b0259 0x43c102822504d6 0x126c24184f2873b) (w 0xa6c2848143093e 0x17449f85710302 0x2352298c2e903ee 0x25c42a08173073a)) (q (w 0xc9c19185690ae2 0xf741ed82cf01ea 0x1fc1ba84bb02ba 0x3d62eb80390c36) (w 0x25ec1fe81d30739 0xf6c1ee82cf01ea 0x60c25d804902ba 0xe42eb807f094a))) (q (q (w 0x186c0c68033090a 0x11dc23980610c4a 0x18b434d4033831a 0x11cc18980608093) (w 0x1fc215856480ff 0xce23980610066 0xcc23981b300c1 0x299c07d83308067)) (q (w 0x3d656a87aa80ff 0x2cc20aec2c71601 0x32418b418386fe 0x13e427d8744831b) (w 0xc4e26182f88367 0x2dec319818d0269 0x35417982a5053e 0xf645be4135859a)))) (q (q (q (w 0x2cc3d54317858a 0x3d610380f48663 0xa601380290929 0x1b643dc87090f15) (w 0xcc3f9803300c2 0x2c721bfc3f107de 0x5741f0439d9326 0x1d9c26d875682bb)) (q (w 0x12960518b308857 0x1841bf861b0109 0x2052019c3ef0066 0x1f1401988091546) (w 0x23dc4a940618066 0x4ac23c408596ce 0x155e38684c386ee 0x2c445438b9f0bd5))) (q (q (w 0xcc3cb87790b66 0x3f423c456580c2 0x52c07ec43506ea 0x20ac40480330f2e) (w 0x17a601980710e5e 0x15942f48b111065 0xcc3e287fb00c2 0x1c407e872e80c3)) (q (w 0x1e5c0a5882b0ff6 0x175c43a80331012 0x189403080330f8a 0x200a030c3ef00c2) (w 0xdd40d940719316 0x137c57d40fd9036 0x134425641b38296 0x12aa2b2c4fd09f6))))) (q (q (q (q (w 0xa8450345e989a2 0x18c62a789608bd7 0x2f2a35dc62908f5 0x104459846cb82b6) (w 0x1b6631986af164e 0x2d7206cc0d90471 0x13642b5471189ca 0x13c0b5472d8a16)) (q (w 0x24923a2c4b50966 0xf323a7c59f0b4a 0x5042d747a58546 0x9842f7413f827e) (w 0xe43c447a78a52 0xe444147a98f0e 0xe436948518fd6 0x643af88758066))) (q (q (w 0x278a43bc01d0026 0x14dc49b487d8542 0x13743f04889858a 0xe456848c18fd6) (w 0x9cc5ce48d5942e 0xd3c00d82e69227 0x24961038a72922f 0x24ce21c853f0c09)) (q (w 0x3ca265c4cb1735 0x25b2027c895009e 0x10241824935849e 0x24e61bc8530926f) (w 0x250633e86dd06b1 0x2d24a1c43502c5 0x20da4a2c5c30b82 0x1f324a5c3b3087e)))) (q (q (q (w 0x12e24a6c0390066 0xb7c4abc13d0282 0x2324aec75f0b76 0x1ea24b0c46508be) (w 0x24ea3d4c7890066 0x283a49dc141027a 0x16cc09f496b8a42 0xc8c18f496d8772)) (q (w 0x25b62e5896c863f 0x29ea226c8670899 0x127c58c82b90ba2 0x2c3ad48678a12) (w 0x25b62dc896c9317 0x12fc267854b0ead 0xc624c9c1410276 0x185c49749b3877e))) (q (q (w 0x148424f49b58b96 0x26de0a0813b0b62 0x81c05b80bf0941 0x1d5c32686ea937f) (w 0x7426784c9159a 0x128c09d80190026 0xd6c1b08b0e9393 0xfb417349d18b72)) (q (w 0x276600c83190fee 0x66a4e8c9d10249 0xb44258419b816e 0x98c08449e382ce) (w 0x3ac03784150efa 0x119c092812100fa 0x4c00e81910622 0x82075c267033a))))))))) (q (q (q (q (q (q (q (q (w 0x118409080e1082e 0x4c00e80eb0632 0x2d52075c2670032 0x8c40d58417082a) (w 0x81c3b787ab0436 0x279652786f88633 0xf2c3be897704c6 0x64009801d082a)) (q (w 0xc6405e87170da2 0x4c37680eb1392 0xfb439a8019003a 0x4c00c801d0dda) (w 0x1bb41f587630ef2 0x2e740098019003a 0x128c4c98acc81d7 0x4ec277854a9327))) (q (q (w 0xfa4369454b8282 0x7437680eb1393 0x82075c0190026 0xfbc3b149e984a2) (w 0x74010841d140b 0x281e3be80190026 0x1c2448781d30d29 0xe0c1f886d1059a)) (q (w 0x281c0778b9d126a 0x741bf89930efa 0x128c3b780190026 0x3ac3bc83c5040e) (w 0x1d6c066877886ff 0x1d7a075c0eb06fe 0x1b4c1f4820717ae 0x3ac00c801d0026)))) (q (q (q (w 0xe0e1f686ec86ff 0x4c3d7837f019a 0xf92384c019003a 0x18442d4855305ce) (w 0x1dea173c5b90c1e 0x11543b1831915c6 0x128c3b780cb05ce 0x9cc374861f04ce)) (q (w 0x29cc0098019003a 0x33437680eb040e 0x4c3d7870906fe 0xb9e5ce8019003a) (w 0x1bb420a83eb0ec5 0x743d7837f019a 0x1232384c0130032 0x16e4384877d0c36))) (q (q (w 0x2e7413382730dd2 0xdfc06686ed05ce 0x4c00e80eb0f5e 0x1d4425181970032) (w 0xb9e066875e81d7 0x12b41a085870bfd 0x3ac2a18161121e 0x7400987af09a2)) (q (w 0xb4c1c1437f8032 0x7400c80130eae 0xb9c3ad448d81d6 0x1bac326854b13b2) (w 0x1d9c24684b10a76 0xce4251813b144e 0x1ebc268816101d6 0x6400e837f0dd2))))) (q (q (q (q (w 0x1602173c7570026 0x276410183970a46 0x187c02e86ed0df2 0x163437582f907b6) (w 0x14dc29d833f068e 0x289c25884af0ece 0xdfc37482e70592 0xce43d7816109a2)) (q (w 0x4c00e84a301d6 0x4ec47a40eb8032 0xb9e24c85330282 0x29221bfc0751109) (w 0x7425e82e11366 0x50409e80190026 0x5763b7815c891b 0x1de2384c0eb0ddd))) (q (q (w 0xa94030877d0ec2 0x20fc0ae858d0da6 0x4c00e848507ba 0xb9a0aec2e90032) (w 0xb9e0a0813b0322 0xfec17d89090e29 0x1ab43d886e500b6 0xb1c16784190d5e)) (q (w 0x21141ee83b307c2 0xdd43b781410276 0x138400586d30b6a 0x6400e80130f5e) (w 0x1df20aec15d0ece 0x743d7815d10ea 0x1de20aec0190026 0x64009801d10ea)))) (q (q (q (w 0x1b3c3b986f287f7 0x1d8600c8013003a 0x1d9e10385dd0b25 0x1bcc1eb87e70f56) (w 0x1d8424285b515fe 0x107420c84090306 0x1ebc270800b0da6 0x34406483fb0efa)) (q (w 0x64009801d02ba 0x2724376415d86ea 0x6400e801302ba 0xb14452849e8307) (w 0x24ec3b0c52d07f7 0x14dc3b485bb091a 0x21943c089550a72 0x1df438b85b104c6))) (q (q (w 0x4ec0c18415082e 0x57437683750282 0x138400c801d0026 0x14dc49d87688f63) (w 0x21943c089550a72 0x12a418c88b2914b 0x12f418286ef15c6 0x4c00e85370686)) (q (w 0x1dbc0a0813d0032 0x161c45b4319858a 0x2c543c085ff0953 0x1bcc18c85690a12) (w 0x10c13188a50b2a 0x25c43be82c50e2e 0x233c2098417080e 0x57437682a1082a)))))) (q (q (q (q (q (w 0x4c00e87b10d9e 0x60c1ba84e10032 0x106433c415d8ef2 0x1dbc09a85490dbe) (w 0x7240ae834707f2 0xdd426b85710ad2 0x1bb209ac5f50a16 0x7409a818387d2)) (q (w 0x60a09ac0190026 0x4d418cc781086a 0x57400c8013003a 0x64009801d0d9e) (w 0x4c0c141358efa 0x4923d8c019003a 0xba400c82e506b6 0x10dc39a83d1085a))) (q (q (w 0x14dc4338568914b 0x229409284bd06c2 0xdd40a0813d0276 0x10dc39a85b5085a) (w 0xb9c25f80eb0ed2 0x9fc2b181350b6a 0x1ec40ae84370e6a 0x1ec42db87088f63)) (q (w 0x1ec600c8013003a 0x64009801d0e11 0x14cc1fd84bc8e13 0x1754188830b0ac2) (w 0xee438485bb027e 0x1ec43c084350dda 0x4d42da82e7097e 0x4c00e81910ac6)))) (q (q (q (w 0x50409e813b0032 0x5741ba819d032e 0x4c18c815c826b 0x1de209fc019003a) (w 0x6764b6875f0066 0x4fa18cc26b1411 0x14f209ac135033a 0x1804583826b04e2)) (q (w 0x1a9c07582da827f 0xbec02184130d5e 0x2c20388cf00ea 0x1b3c26b82a10f5e) (w 0x1dbc00c8013003a 0x4d43ad815d06ea 0x12f43b0848c80eb 0x14dc29c87690b76))) (q (q (w 0x10e43d784e1168a 0x16c437688650f02 0x1c5c3be82630072 0xfe42098417082a) (w 0x4ec00c8013003a 0x5741ba8141027a 0x1d424281350eb6 0x4d650882d680eb)) (q (w 0x1d43ab88750705 0x6400e80130f5e 0x6761f886d282bb 0x7400c80131686) (w 0x2bcc4c5895c85af 0x1bca1c1c13b09d6 0x1b3c0ae877d05ae 0x3ac3b484e30706))))) (q (q (q (q (w 0x7403a87570f5e 0x2b5a03ac0190026 0x255a0aec4bf05ce 0x5743b485950482) (w 0x4f42b184bf0992 0x4c3d781970282 0x1b4a09ec019003a 0x21d409e800b07de)) (q (w 0x4c00e80190f5e 0x281209ec0750ec6 0x1354383415d80ea 0x5743ad800b0992) (w 0x643d7813d0bea 0x1bb209ec01d0026 0x4c09e815d87d6 0x1d43b18019003a))) (q (q (w 0x1634448848e80eb 0x65e2dd86ee827b 0x90614b829507c9 0x8dc0d48a6d1109) (w 0x23fc2b481cb0b0e 0x138429c8be710e2 0x46447286f885af 0x158c0f5810503ee)) (q (w 0x24e208cc075061e 0x158c27a82e78b62 0x1b8c3d786d109c2 0x12cc182866b025a) (w 0x4642b785370a7e 0x87c13182d70dde 0x104c20384170dc6 0x13841ba8a67082a)))) (q (q (q (w 0x1ebc36986d10216 0xfa41f68b5f08e2 0xa54363829907d6 0x1d41848315061e) (w 0x4661f1842d0bea 0x23fc2c38a6d0ef5 0x2804279849685af 0x17ec2188439027e)) (q (w 0x14240d4867d05ae 0x9c429c8b5d0ad2 0xe34377837504d6 0x2d7c3d786d30da2) (w 0xfa41f685950b76 0x158c08c83e507d6 0xa5414986c70532 0xc2418a830f052e))) (q (q (w 0x7842b0411980ea 0x112209fc4b90966 0x10b412041a9899a 0x132409f86ee83c3) (w 0xa5414c8563097e 0x13240cb8075061e 0x2f7209fc7af0bea 0x26fc0e887ab0356)) (q (w 0x28241e886c7133e 0x22cc0b381650b8a 0x161c25583410de6 0x4fc29c8a6f0c02) (w 0x1b4c08c85bb0dde 0xfac5af413f87d2 0xc2418a830f027e 0x258c377413f80ea))))))) (q (q (q (q (q (q (w 0xf942168a6f0c0a 0xa6437988b302b2 0x46403a8297052a 0x2c7c4324119827e) (w 0x87c30d8263027f 0x158c20a84170dc6 0x464374845516be 0x1d418a8309061e)) (q (w 0xa5c14a83e51392 0x46437485b900ea 0x138c005819c8233 0xc3c08c8a170f5e) (w 0x1a1403a83150612 0x1d4184830f062a 0x1024219888482cb 0x15c423c81c90832))) (q (q (w 0x53c05d41678ad2 0x242a05dc8f1049e 0x65e5b5849f036a 0x6761d983f907b5) (w 0x10240dac3ef16bd 0x9064f486f2843f 0x1384005821f0da5 0x46450b88750dc6)) (q (w 0x1d418a8309061e 0x63210fc1650f5e 0xb1c5b183e1054a 0x59c33b888508ee) (w 0x15a42b88bd30392 0xf3c2da86cf0a16 0xdd420c86f311e2 0x1b4c14b82930d8e)))) (q (q (q (w 0x21d437184e10016 0xc241878119142e 0x5943d78075062a 0x2c36981b5043e) (w 0x285c3d7816509c2 0xc54184830f0232 0x11dc5b941b580ea 0x53c0e48167110a)) (q (w 0x106424885690ae2 0x16d45af86cf06ea 0x87c36383cf07de 0x17642e185890b0e) (w 0x1bcc43a86e3036a 0x594270800b0da6 0xc3c08c8a170f5e 0xa4c14b83150612))) (q (q (w 0x174452b411980ea 0x2d412985e0829f 0x10c50941658cfa 0xdd4467897113de) (w 0x59e1508413080e 0x1ab20dac4151069 0xb84318421f858e 0x27c1aa809484a7)) (q (w 0xd5621983e085af 0x16021c1c4e70f91 0x92c365432b8656 0xee634b8228871b) (w 0x141218ec31d055d 0x18744f043e386ce 0xb3c06883e087f7 0x79e0f380888893))))) (q (q (q (q (w 0x28ea238c9a913e9 0xb6a246c4790826 0x233c4b884ab80aa 0x28c2266c37509ca) (w 0x1b2a26bc6fb00ba 0x11a40ef4505841a 0xfd628483f48a67 0x15c22eac2471449)) (q (w 0xa422ecc4e503ea 0x24a41ed4631956a 0xfcc3c54697922a 0x9c419046f3886a) (w 0x245441d80d10686 0x158c379883f07b6 0x1e1401c8799075a 0x9f42e8860c8643))) (q (q (w 0x15340b5808d0de7 0x20e40278a9b1452 0xc843cd84290b6e 0x13443c2878f0906) (w 0x12fc26e844109ce 0x158c3cb87510016 0x10a61f5878a8643 0x1c1e19083ed0f11)) (q (w 0x20e410184d70f1d 0x135e3cb875103d6 0x25dc15084150689 0x139c2b183970df6) (w 0x19c43bd43458f2e 0x1e4415182ed0ee2 0xbb6164816109ce 0x1abc40880a30c65)))) (q (q (q (w 0xb241768407079a 0x2d9425889e30b1a 0x15343c78161095a 0x1e3429185810a6e) (w 0xbb618d84e70f22 0x16042c2854d09e1 0x25dc37d809f066a 0xd1417684850542)) (q (w 0x135c19087890852 0x1c1c3c2879709ce 0xfd443e42ed8f36 0x1e143c784f10ed6) (w 0x229c34c4335890a 0x1e1427383350a9a 0x1534274857c866b 0x174448b83e4868b))) (q (q (w 0x16e4305884f0b02 0x23416287f687eb 0xfd429b85530962 0x14941a2878f02c2) (w 0xd164b0878509ce 0xd143c683350851 0x135c17689611042 0x1e5c3a887070f0a)) (q (w 0xc843c4879b0b72 0xcd61c78a6085db 0xd160fe866f0d21 0xf3a129c5bb04a5) (w 0xd840f343f58b6a 0x1e24005878683cf 0x1ea2214c3eb07de 0xfac3d4452587da)))))) (q (q (q (q (q (w 0x225402782e48ce3 0x1c1e1e288608d23 0x16441d886cb0455 0x1d8632381088e2f) (w 0x1ea2176c61f05d9 0x18941a2476b87d2 0x11c62dc8470868b 0x1dbe30d85b91361)) (q (w 0x1e5a238c61b08e1 0x1ac19b45258a4a 0x16e44e542b38566 0x94e27482528f03) (w 0x142420b8ae10e31 0x14943c284db091e 0x96c30147b18f2e 0xb6c179847504b7))) (q (q (w 0x1a9c36f80c1000e 0x19d435786790c96 0x3061a182f2800f 0x218621c83650bfe) (w 0x401282db05ed 0x218435780070d4e 0x11fc2098905082e 0x101c3d885870b1a)) (q (w 0x1ea41e88791118a 0x1e143c684db0ac6 0xb6a003c7970a4a 0x11fe17982fb0086) (w 0x12523d8c5b91041 0x191c46448218356 0x2932433c1fb0d8a 0x187c4f848918ba2)))) (q (q (q (w 0x149e30b8526914b 0x183c42d81e5114d 0xd9421d41e58b96 0xdc19982be8c2f) (w 0x1b1413b87c0857f 0x1b3636683368f83 0x96c53881d3176d 0x16fc21f83fd1076)) (q (w 0x1d44b58774918b 0x1baa464c77d0276 0x1d43ba46eb8232 0x22d61df88b491eb) (w 0x53e2ac814f0035 0x1e243f688eb0e41 0x103c3e248eb8f96 0x10a43cb440f92d2))) (q (q (w 0x1e5c00587888853 0xe43f549098f0e 0x10446e490b8fb2 0xa417d40418086) (w 0x16440894029854a 0x136c5c885e08227 0x23762c485190b1a 0xd8c37c82030139)) (q (w 0xa8452f82f300ba 0xb1417087570112 0x153449d89f3097e 0x3ac3b486c9127a) (w 0x64009801d0bea 0x9f403a87750282 0x13b449e408984fe 0x60a37cc0750eea))))) (q (q (q (q (w 0x17d443f875110aa 0x64009801d04ce 0x1cd613c827f0e6a 0x2c25f893d0e11) (w 0x17d439a80890ebe 0x22613c80750eea 0x4ec29084ef0329 0x4ee03a87750282)) (q (w 0x1d426d84cf0d91 0x6562da8a8a8283 0x2d3423c840915dd 0x151618f85448e6b) (w 0x83422784a7044d 0xe7421f854507aa 0x15121cec2cd1076 0x9ac2fe88370766))) (q (q (w 0xbca1cec2cd073a 0x12ec19f851b054a 0x2ea2152c4fb0d5a 0x1b7433d82a505fe) (w 0xc4a152c4fb0cfa 0xc7c356833f0052 0x19ec3508639054a 0xf542a2883b04e2)) (q (w 0xed400584fb01a2 0x20ec0e989148053 0x48e06f8122854b 0x23d203ac0750d91) (w 0x152c47a42ff936e 0x129e30f8aac87ab 0x28da19ac4ef0669 0x18941c245458c36)))) (q (q (q (w 0xd5e1ab88f4870b 0x13da2a5c6250ec9 0x11ac4e844f78c4a 0x1d9627c89408d93) (w 0x4ba3bac4fb1135 0x1894443412f91ea 0x26626f8098910f 0xd5244dc4d1121d)) (q (w 0x2fc3d24355858e 0x145627285148f4b 0x20b2298c4e50a61 0xa5444a491789c6) (w 0x269400f801b002a 0x18742e88a7e9253 0x24f626e880a9277 0x28021fdc83907f5))) (q (q (w 0xe4c342892909b6 0x153449d88bd0712 0x64430e85f5097e 0x5043ab4685925a) (w 0xfcc496800a8283 0x1a4441c8534917b 0xf4422c88bd0a9a 0x17d40a084bf0072)) (q (w 0x2c1f986850c3a 0x1e7c54a88be88b3 0x5042a68a9f0c22 0x18420a0c61d0bea) (w 0x50449645358112 0xfcc005868508b2 0x1166310847a8283 0x103a23dc0150dd5)))))))) (q (q (q (q (q (q (w 0x5061f9800b0282 0x1a164dc86c10b25 0x1f1a360c40f0015 0x18a419048bd89ce) (w 0x1a1410383f30d82 0x107c24284a3081a 0xfcc45e85030b7e 0xe0c1d6800b0072)) (q (w 0x1e7c0a083f30016 0x96a0a0c3f30016 0x282c3738305087e 0xfcc0a0892c8643) (w 0x6b445641418016 0x109a1c1c24f1776 0x1afc18285bf02ca 0x13443e841658cea))) (q (q (w 0x1afe01c87ce887f 0x1b6036852b066d 0x127219bc9cf02f5 0x8a224ec4eb056e) (w 0x41a360c2330462 0xcc3e8410780ca 0xd0428049298072 0xcfc19e89148a03)) (q (w 0x4a421b8478867b 0xc7417b433f86f6 0x118c52e494185f2 0xc5e18b83de92af) (w 0x17ce26881610be5 0x20c21ffc23707fd 0x245c00549618282 0x134440b49639062)))) (q (q (q (w 0x20a24b6c8310016 0x1cc412382911256 0x99c3cc84170cba 0x1df459b88b10e96) (w 0x20c421a800b097e 0x258c4b689610ffa 0x19340154963906a 0x42408281b701c2)) (q (w 0x2fc1238b470672 0x208c3cc81310cba 0x139c45e893d0c56 0x134440b88b104d6) (w 0x2cdc3a5800b097e 0x2364023820512c6 0x1ff441a8435107e 0x1cc2315c83112c2))) (q (q (w 0x25843fe862b082e 0x5ac379802a8c57 0x16dc3be861f096e 0x13c0798a9b0a9a) (w 0x22f426888170906 0x12fc3158917127a 0x292a315c8310016 0x118c30742e585ca)) (q (w 0xfc02046f38ba2 0x22b447b81d08083 0x22f630f89e08efb 0x5640b080f3102d) (w 0x241419388a891b3 0x14645c88bba922f 0xa9621a82a48a33 0x12c0938a670f29))))) (q (q (q (q (w 0x7942f68719085a 0x186c2e587511502 0x266439b85250f0a 0x75c3ca41e58b72) (w 0x1e5a0ebc7950ae2 0x19c43cc476b8ed6 0x218419d46718f2e 0x245c20b85890e32)) (q (w 0x1e141508791120a 0xe0219dc5090a4a 0x5bc3c784930b76 0x8aa48bc15902c2) (w 0x124c2c7841716f2 0x257c266493d8542 0x1abc45486a7055a 0x5dc24487110686))) (q (q (w 0x1434287833b127a 0x26420383d10f22 0x2d2c162891700aa 0x19c43c5897106ea) (w 0x1e5c3d487850542 0x12143cc852509ea 0x59a04cc4d90ac6 0x19c43c5809910fa)) (q (w 0x13643d483d10f22 0x1e5c3cc85250f0a 0x2641f487868133 0x2663cb87990f52) (w 0xf4448481d71305 0x26428584d90ac6 0x1054214878a82cf 0xfa43c381d789b2)))) (q (q (q (w 0x59e04c81670f12 0x218a0ebc1d70131 0x22140bb89ef118e 0x1e442c385c30922) (w 0x59c0fa81ef09b2 0x26420c850b0812 0x7a439b42ad83ae 0x89c067855b02b2)) (q (w 0x7a63a8822904f2 0x7a43cd843514e1 0x8c411980650342 0x91c0638109045e) (w 0x107438c82ad1232 0x7ac3c787910ea2 0x7dc37d81f503de 0x1e1c1f4878902ce))) (q (q (w 0x1e1c4c1809903ae 0x5bc46340c783ae 0x1e243c282cd1142 0x10543c383e907e2) (w 0x130426c84290f16 0x26604c80c70a16 0x14dc2a684c50f1d 0x59e16389f8818f)) (q (w 0x53423e8b8502f9 0x22620a6c4df15f2 0x16c453a41d78b6a 0x8ce02d8a1e83d3) (w 0x8cc02d82c50299 0x8ce2fa82ec829b 0xdf2156c36508f1 0x105c28342ed8c4a)))))) (q (q (q (q (q (w 0x8cc3cd80071102 0x1e2a003c6250f0e 0x1c3cc8787082a 0xec40f140078f16) (w 0x1543b842338b22 0xcee336863302be 0x171c135820d0471 0x4b414e8976841b)) (q (w 0x6021bec6650d5e 0x7dc53582a302a6 0x1984096897700ba 0xdf433684130cea) (w 0x1e4421e84310872 0x12f20a9c4170132 0x2cb429b820f0d02 0x154162895516f2))) (q (q (w 0xbcc2d8850700b6 0x16ec241879912e2 0x6a43c784150796 0xdd404c878d02a6) (w 0x2a0c4544153882e 0x104c23b805b00aa 0x1d4a1bec971079a 0x22140d185d902ae)) (q (w 0x255446985410a7e 0x120c3cc85b10a0e 0x2e043c78415080e 0x2643c687910352) (w 0x1e62214c71906ea 0x10a420a86fb05ce 0xdf414d829d08ee 0x1e1c3c8841702a6)))) (q (q (q (w 0x21ec04c878d1212 0x1c3ca878b0f2e 0xa8c16d898082a7 0x1a14107833b0002) (w 0x14e42fe85f70466 0x105432b86a7168a 0x104c246843d0872 0xdd40a98a67080e)) (q (w 0x1e1c00580990f22 0x1e2c003879510f6 0x149434c40018f2e 0x1e2c3c380010f0a) (w 0x54e28985d88003 0x1e6c34c85b103c9 0x264484878d0002 0x1e1c003879510f6))) (q (q (w 0x1522000c7970f16 0x1a743728313059a 0x10cc2178b7b0d5a 0x1b945288ab2800f) (w 0x79644286ad0e56 0x10240f282c715fd 0x15c42b481c9000e 0x1e342da83c50f22)) (q (w 0x122003c37502a6 0xc4c020805b040a 0x10616381670866 0x127c0db8a330211) (w 0x1eb44b884830536 0xcec189802300b6 0x107435787190d3a 0x1e343c882050812))))) (w 0x1261ba804105d2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15034122292),(2,262469584605138265084973432836),(3,2375200886727919131410146936456918944216326196),(4,138554573168781),(5,66527433515093),(6,220453289377796),(10,119860593524869),(11,999912927401312391),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(20,11602063207604060814957280650131544786726201688087),(21,1135026966690889852),(25,139102516093015),(28,16979255381),(29,882795697455374469),(32,2109618216107292037615431373652041),(36,22290531627389657031664804689621864092482253955124),(37,9408979023553701060770),(38,963883583378350223),(39,1148550411634647175),(47,47834259169287),(48,1139536064346128471),(54,8892267504963593543837),(56,8412201745202163761205),(57,60480119693334),(58,89618654216292),(63,4169401061504159490077),(64,609136323133382041685091147919),(66,32040260700808833587716102),(67,633898146196781234302221664415),(68,140200551743609),(70,119860593524788),(71,628947897750361596845895303334),(72,9445881521099398504638),(75,936844940431990924),(76,7584129076),(77,117108592148510),(82,125358620573768),(84,73753367372096930460311716),(85,9445881516150320652447),(86,2576145826152864600228150277980164),(87,1466523),(88,116010960257179),(90,37783101318059662709833774),(93,563012082606710829),(96,4095645602710534299716),(99,77077913407491980009218100),(102,66527366406229),(106,57181517570055),(107,32040297805993102333558828),(108,36874525164759746403885085),(109,97317852872742),(114,9224371949235441213587),(117,1335399),(121,1148550411634647206),(122,3099323249499784232966),(124,4464607521177263185969),(126,1080922741421121609),(128,986391683158745228),(131,846771848238809233),(137,47833655173127),(139,51682885550111),(140,80273342496881),(145,8191210155471250104462),(151,9445881515600564813983),(152,4685950424115375939604),(153,140204712960173),(154,262470492332633250670297276422),(155,1148557009375518910),(156,77380587052828650168197173),(157,139103590490275),(158,77380587354571475543285828),(159,9445881522748598485149),(160,123703179010133),(163,9408965504507206557855),(166,74357719596867475296821253),(167,42374132442593672772134381995492262023),(169,563012081197588525),(171,11544076420),(174,1013390189500858454),(177,4685981958111276752969),(178,172884213875445636268416144114595807051822),(181,11678310534),(193,959346993972412502),(194,139104395829405),(196,46733271146525),(197,4612194982366663966756),(198,218258896773124),(199,1806001728584532012),(202,75566940564456010818404530),(203,9003042556542897725597),(205,1787975784867209222),(206,6107619398),(207,508963938873499696),(208,102266259734690),(210,29140413980717),(212,69826572509278),(215,792729752356135052),(217,454917444139032629),(218,1144052852273717333),(220,9003056068993060733060),(221,999888188389695642),(222,7674777882052365926545),(223,1067456477390938266),(226,9334836216703309029521),(230,3355828239),(232,3557064724),(235,8892393620049025999012),(239,77078097884006441846825117),(240,74356870735914802328141919),(241,10256777048638680711186),(243,131402243891334),(244,1139548160047677613),(246,1783483730447704081),(249,68723436593188),(252,77380661380311125580972207),(258,6308945939),(262,69823015378970),(264,900799097895395409),(271,122407650351096630683967559),(281,10256777061285279285278),(282,6124886547604452458596),(285,468422195505561607),(287,122056462278803),(288,5756041750219114651709),(289,9445881518899099820187),(290,75565944255605904046964895),(297,1085494519158989007),(298,1148557008570163388),(301,110621398517234025747955790),(302,9445872502350774812829),(306,224851335888900),(310,69825297080351),(314,1144000075715584085),(316,140200551743650),(320,1148539963320819869),(321,3468379745208492269596),(329,887298196832829572),(330,896305396087570564),(331,950348591616016516),(332,124804368744580),(338,572025878663061551),(339,262470492295739760873408970758),(340,572024230469156911),(341,110621398472192531379150926),(342,436900846203641888),(345,8707800064226833440901),(351,116561655931021),(352,1026932878649892996),(353,1026937276696404100),(362,1148557008704086178),(363,113811265822860),(366,711638568166678613),(370,609136625549358436973670891654),(374,9335137973273452036258),(383,139103590449315),(384,5838979091),(386,1837526928123871308),(388,923326993851793540),(390,490925348289396781),(391,932334193106534532),(393,802216581217963559589350285382),(394,986377388634980484),(395,4990047236500343779694527425953814),(396,8523726907),(398,11953940565911451246596),(399,57179772624966),(400,1010197459584191178946355249228),(404,140204712960188),(405,77380144857966262630260912),(408,32988905840659),(410,9445818459157327061168),(411,468401852191653924),(414,69827377635407),(415,508960090045538321),(418,1139543212245262498),(420,4685981960860726591535),(421,38387453479846891496267846),(425,1153061706366836926),(426,436896997912944662),(427,74357719596932903822712958),(428,13429788191944442740780),(437,436900846203306001),(438,262468980142228457770855866374),(447,17614380549984726189097014814050730028),(448,9076843046385531273315),(449,69827377405997),(450,9335137994714801209506),(451,2150187986168168849249794175631432),(454,309517048606306348362599907332),(458,1013429776952729720),(461,1013432525396369528),(462,314474553005995162341542010924),(465,28412966872730374338822148),(467,1080987069898621072),(468,1071984270166769830),(475,14757823148216879308818),(476,38085074302351513441517590),(481,140202833338510),(490,125908377215139),(497,307043285808320560123280433180),(506,125908377288900),(509,77077913376038260135559330),(510,69826371084375),(511,15053110685878018891839),(513,32040076400019976550449180),(514,1139531116677685405),(519,16107765865),(533,1026930677142986857),(541,436893149621911583),(543,1035944470648791124),(544,125352446599220),(547,1144053409075953751),(548,51682885574663),(550,262472306053458114634320543774),(551,68726054076475),(553,76473561187226685007274180),(556,140202833854672),(568,9408979014206107541666),(573,8855419053362740609158),(575,807168341448901064183173947460),(576,139652271947848),(579,1148540514217484408),(581,1139548160853319905),(589,1062977070777794724),(590,73752998423703006441930885),(592,25994192743176142491533316),(594,3099179117818564100100),(595,140203907473567),(596,553998284403277877),(597,98531217821735768293957641),(603,9408924972109419585698),(605,572019280922140745),(609,436900845800628241),(611,59380540940341),(613,4169428079254102941764),(619,1148550408009490484),(635,9335137985916090704029),(640,69827377619015),(641,572025877991931983),(642,3910939451399294042116),(650,980486898678235533898521583674),(652,4686036001857030864941),(653,13429734148748914294828),(654,13429788193594314162220),(655,168797668373308219157782227323025587585030),(659,1148557009375371469),(664,73753330465034202685972497),(665,77078097884002593556127901),(666,9445881514501053186169),(670,34156176249234388490338350),(674,9408979022454189777058),(675,13503521126143398363182),(676,13503584176538181550126),(677,1139544862317985954),(680,5192923329041194570895913798467746),(683,5313202778516258103325),(686,56631157776457),(687,508960089106333703),(688,1144046262788145326),(690,66527634972710),(694,4686022496006420889647),(697,131954885132384),(698,9408947495606993428642),(700,122601385664534),(703,1076490610653593680),(709,572024227046481959),(725,15235457220),(726,1022421581635739802),(740,9445881505697040752710),(745,633902378027486230457500319903),(746,1153054008509866045),(754,7268526128980571004936),(755,103909553512477),(756,544996034964373574),(757,481942341511979081),(759,140754468831420),(761,66527366266902),(776,1153061708313116862),(777,9298185943824139460677),(779,436892599463444511),(780,67102983966009075791274104),(785,508966138500735024),(789,138546787311701),(790,213856219611140),(791,999903581552484499),(792,1153024870511427606),(793,218254266122244),(794,140750106255527),(795,1751958533056086060),(796,222652312633348),(797,468429890140897318),(798,139104396026013),(799,2656412220204165152772),(800,53881573187643),(801,105014904504479),(802,633902378211998707190869541023),(803,103915527094429),(804,140202833739935),(806,1085493418036633764),(807,138005085593796),(808,574473998380395573308752715798),(809,1148550408748392593),(811,3252503),(813,631424986976148929156377723039),(814,572008835561521205),(815,3136216737647807332357),(819,1010193228048634083570570797104),(820,3318049),(821,3350817),(823,139100905914530),(825,1769972931565568044),(827,1783483730447679532),(828,1769972933713313868),(829,1819512527466643500),(830,1842030525603495980),(831,33853833920188962826453008),(833,37782842955549641307177004),(834,302088200883787143912926838834),(835,140750240579633),(836,38085074311364760010285086),(837,37480611392548597035008028),(838,103907406004260),(839,3350845),(840,77077913371533560258347208),(841,14462814841979846115358),(842,38085074311364760144543774),(843,4990047236500343923830607028346962),(846,3252549),(847,8892407130847169839230),(848,3318085),(849,77380587606820339515146385),(851,3252551),(853,544994935318159380),(854,1824016129241759820),(855,1783483732595425356),(856,14647120165776485146642),(857,218259904036963),(858,224307217989731),(859,120407194837132),(860,262474420308385197304903254020),(861,132506252460240),(862,222108194734179),(863,1139536064278200407),(864,4094124054),(866,102266460979345),(867,80273342496875),(868,1148536116372553887),(869,3910970976596685635588),(870,73753182891143744007545028),(871,1026900988382969956),(872,900800198816596040),(873,954843394345042004),(876,309517049233599217014361079812),(881,1134987379439861884),(884,1143994578694602878),(885,131951194325124),(886,963850593599782998),(887,1035908187637710950),(888,1008886589873487968),(889,9445881518898898518175),(890,711654512695975969),(891,631419243840446821342454792354),(892,127007083225214),(894,62127306473489),(899,14295834676),(900,1884323),(904,508967237542551600),(906,906210194089666828644727259214),(907,32039670540110861615415300),(909,999912929481711761),(918,563012083211083824),(922,2535563673064706745946961630036000),(930,9076870068535266394286),(935,9113547359708362563741),(938,74357498236005668643004591),(940,37480722248671019093557292),(942,126459139006569),(944,95668384538764),(946,37480722248663321169739820),(947,563003834994499637),(949,16980287540),(950,56631627382820),(951,77078356178959722744570018),(953,6778429460),(954,33854018585804027250196524),(955,1085495618804056136),(957,1837526928593690702),(958,3910948459697859174406),(959,7600905330216708317304),(960,9408979020804720935127),(961,486445941139210293),(969,9408947495607328972962),(974,468429891147628597),(975,125357748330601),(976,262461424171356899302904479748),(977,119860593524856),(978,382851053202612229),(979,140754468872365),(981,4026966036),(982,1035937871297044532),(983,80273342496888),(984,9408924967162288111778),(985,14942340133497879494687),(992,6530877072654526980238),(1002,1382790499314343819817329137139178415073697798),(1011,30226798351064124178899015),(1019,140202431144134),(1026,10537238589),(1032,57177154953221),(1038,57177826041861),(1040,3984965149812410785837),(1042,139104396026044),(1044,132503634845858),(1051,463922444504809545),(1052,1148550411634221218),(1053,69827377741886),(1054,69827377741855),(1055,51682885672982),(1056,4612194980716322824245),(1057,69825297276990),(1058,463922444504735766),(1059,69827377766431),(1060,2576128480483359901457799293485060),(1061,131401304367238),(1062,572025879736934462),(1063,1153061708313116883),(1064,139104664338552),(1065,4161183766),(1066,47832916992031),(1067,1153061709319864533),(1068,8744711522236567945300),(1069,77380587633871624294744226),(1070,13489864788),(1071,9076883578784056991945),(1072,38387896246746154290192452),(1073,5637734452),(1074,140204713083068),(1075,6530877072654526980236),(1076,1153061709319930044),(1077,9261364533069014925476),(1078,6443139144),(1079,15100182600),(1080,4464621033075656753200),(1081,6443155528),(1082,9334710100518767632471),(1083,139102583545977),(1084,572017632124526614),(1085,131949516365876),(1086,3984965150914137202761),(1087,954868135906754644),(1088,1153060609002873020),(1089,139104663568468),(1090,32039854985043497118449708),(1091,1139544862318461157),(1092,609139043474784634827592032327),(1093,76473561164678446676459677),(1094,1153060609002676412),(1095,8053768264),(1096,633902378211994207992644591822),(1097,1139544861982810300),(1098,1148550411634647238),(1099,1139532766213980314),(1100,9003096605238333579428),(1101,66527836299334),(1102,628941247698933843128195735697),(1103,76775054650753708889202830),(1105,277332120402588647808677019694),(1106,1148550411634589886),(1107,9445881522749001547998),(1108,32039670540121858879045636),(1109,37480611392548597034950684),(1110,4026966052),(1111,1153060609606852813),(1112,8560329651540653170750),(1113,4161183782),(1114,76473634987712128990503090),(1115,454917443333685301),(1116,140750240481341),(1117,6862963503626974257287),(1118,9408924972660920287408),(1119,1148555905367113890),(1120,125358687723606),(1121,9003056068993060732965),(1122,21104030011616605038841566175724806188),(1123,508960089106333704),(1124,127008962273404),(1125,4169432588350818664516),(1126,495453140528119846),(1127,4169419070955336572998),(1128,382843355278901268),(1129,103364630290565),(1130,9335034403677772824780),(1131,9445881522749001547966),(1132,9408974517204488781863),(1133,3557081110),(1134,4612231009513207570477),(1135,103364764606611),(1136,7674638263315883761806),(1137,9445872506202756776100),(1138,594278926303840326246733062286),(1139,72543814246074258574942350),(1140,120409141010589),(1141,9298122900028573532210),(1142,38387305743746020650663942),(1143,9076897086833086128283),(1144,563017031214342189),(1145,572024230469419055),(1146,1966243),(1147,32038784961280736659415046),(1148,9298185943824139755625),(1149,9445818464106941358256),(1150,113260906135695),(1151,572024230469492830),(1152,103365704130705),(1153,1080973868241920017),(1154,454910297112125460),(1155,1148555360443572383),(1157,139102583947384),(1158,14905541226988338266156),(1159,60480119693382),(1160,69827377684511),(1161,69825901010975),(1162,69827377872990),(1165,9076870067985173766183),(1166,9076838540034976899143),(1167,4169432575156343152648),(1168,4464621031974131597329),(1169,5192915901399261559971960650457245),(1170,6912647190),(1171,454903698095996936),(1172,1139537157682937943),(1173,103366643671197),(1174,126457259958377),(1175,9445872513900143747260),(1176,8855473099851636269140),(1177,572019281593229374),(1178,68723033915437),(1179,15053106172381041901644),(1180,73753330465034204296585233),(1181,1148550411634614491),(1183,468418346611146769),(1184,802216581217963555740656402436),(1185,4685981958111478079561),(1186,4612240023311276949550),(1187,4058752127208035786790),(1188,4685981958109867147281),(1189,572013783632502857),(1190,1139533859148005463),(1191,1153054008510218415),(1192,1080994217999171741),(1193,55529364168754),(1195,1148538314254704797),(1196,1080980468465827889),(1197,1080973871395962929),(1198,1044962120633180246),(1202,69827377872958),(1203,633902378211998707192077582498),(1204,131954818097257),(1205,1139543212379906212),(1207,563012082606768181),(1208,4169432588350818648072),(1209,32040334510299827558039556),(1210,9445881522749001416894),(1211,468427692459982865),(1212,954849990944653375),(1213,69825498669118),(1214,15053052129185513554001),(1215,9445872508401712857245),(1216,2292174755704676220730233399164934),(1218,58281029312565),(1219,102266460635152),(1220,6913040437),(1222,1004404982089474194),(1223,9408979020803177169055),(1224,9408979020803647135934),(1226,12818636853),(1227,999903581552386183),(1228,140204712845471),(1229,94295812969522609358311705649561614565418049139261446),(1230,57181517660230),(1231,69826371133471),(1232,1004420928095117432),(1233,5838880775),(1235,1148557009710989502),(1236,1148557008569884834),(1237,1153061704957296799),(1238,792728652710289550),(1239,4685981960860727042128),(1242,1148557009375502524),(1245,69827176046639),(1246,572024229194080315),(1247,25995041347459373848502278),(1248,37480832969667857997201452),(1249,1148550408748531871),(1250,486445941138825221),(1251,37480832969660160073408558),(1252,968354193227153492),(1254,58830852235300),(1257,508963937866719277),(1258,9408974517205159870566),(1259,468414496642482183),(1261,3837377684772437008389),(1262,9298163434072474353694),(1263,508960089106333713),(1266,61964384938166874834763792),(1267,57181383270436),(1269,141295700902000),(1270,324297107731267590),(1271,508966138500735047),(1273,9408924972110828986569),(1274,9445881522749001294014),(1275,572024229395554336),(1277,108312969494662),(1278,4612154448318535540772),(1279,1067415241073745991),(1281,105011884277854),(1284,69826370846779),(1286,277331515939669833294834925612),(1290,77078097884011393944461478),(1291,981902380337037398),(1292,9408924972110560551113),(1293,9445588753035067408529),(1294,6778486837),(1298,1153054008510218385),(1301,454892702778163205),(1303,508962288800735305),(1304,66527366086664),(1305,12684927108),(1306,463926292661215285),(1308,14942434715138039472204),(1309,14610393321811267543116),(1310,8228216247351033626654),(1311,7423673909982550660257605573017646),(1312,4612194982366664065072),(1313,15053101672080754704428),(1314,123159665344585),(1315,2150187981331801415933833607741446),(1319,112712559599761),(1321,5152341178370925285346085134778534),(1322,3837359659931050475552),(1324,8191282197671789592710),(1326,999919526551478429),(1329,609136323133309965396133789758),(1330,1148557009711120574),(1331,508960090515644448),(1332,855780147139395729),(1333,4169450606599229276177),(1337,6912622614),(1342,9003074085041173471396),(1344,140204713083037),(1345,572019281391935567),(1346,1153060606586691772),(1348,941309501624598536),(1350,9445881516150320775343),(1351,1153061707238989983),(1352,508960090515300369),(1353,67076786634805),(1355,2292174755704934497666912871399430),(1356,9445746390018349588600),(1358,999912929481842847),(1359,9445881521099398504670),(1360,9445881514501254799550),(1361,56631627538505),(1363,1153060609606975645),(1365,9445881514501254660255),(1367,1139548160517644476),(1368,9445872513900345131181),(1369,4094124070),(1373,68723033743380),(1374,454892702778236933),(1375,9003096605238333579453),(1376,4058752127208774099017),(1377,140204712829085),(1378,8781695141207319584934),(1379,936861434247356561),(1380,77380661380308926490812592),(1383,51682885287958),(1384,981901280825409620),(1385,140754468757692),(1388,20771662150582959212592493219796893702),(1389,9408924972660920205478),(1390,38387305887874955239481388),(1391,135806062338244),(1392,139104396083357),(1393,1842018980395655174),(1394,51682885484566),(1395,1148557009576845474),(1396,1459221260487139332),(1397,436900845800644625),(1398,1153060608667312285),(1402,1004416528169443470),(1403,932349588282794129),(1404,55531914469381),(1405,3837377684775725768740),(1406,14905446626656480772125),(1409,9408924972111030313161),(1410,32989308690452),(1411,4464621033075992297545),(1412,508960090515283985),(1413,311992928758700118952527511581),(1414,1130538761300140230),(1415,77078097870495646521802942),(1417,572025879535558743),(1418,140204713017501),(1420,1031444175731146949),(1421,311992929976338370547801489438),(1422,463918595878494230),(1425,1008928926440464542),(1426,15053106172380236595276),(1427,1783494179029688398),(1428,5838782483),(1429,51683154124822),(1431,69825095983126),(1432,3099179116718851145732),(1435,8523538463),(1436,4161183791),(1437,1148541614467727558),(1438,1153054010859307213),(1439,508963937866604583),(1440,4612194982366664106037),(1444,314468810017979606455237853228),(1447,14295171158),(1449,8523259951),(1451,1026938368556441637),(1452,262470492295739762521602695174),(1454,4169459613798484222000),(1455,1008926177124515936),(1459,55528894382100),(1460,9445881522748464660670),(1463,554003234286264358),(1464,4686022496006420889679),(1466,572004986935435337),(1469,14610298741271156154444),(1471,633902378470199081579782070392),(1472,8523595835),(1478,549493036447842323),(1480,468429893160902701),(1481,9076870068535266394247),(1482,1026886689765105714),(1484,9076838537839242788999),(1486,6912720949),(1489,9445881521099197178046),(1491,56631627259952),(1493,1148557008704282744),(1495,65894242622850078675615876),(1496,468430992404308041),(1497,3837283095438514511909),(1498,7822131103828367884341),(1501,69827377856572),(1504,1035941177416278159),(1508,572024229798355023),(1513,68726724976693),(1516,572025879736934494),(1517,508967238012370989),(1520,563012083211108429),(1521,5704687621),(1522,139104060448925),(1523,4685981958661636603942)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x56c5ae81d30459 0xf6422780b503de 0x1a7418983d30fce 0x104024842f16f6) (w 0xf143c880070a12 0x10641ba878d0b6a 0x1eb429b889a800f 0x9fc34886110f1e)) (q (w 0x10b421b8737094e 0x12630f87890f2e 0x59e16288950f59 0x1e3c0dbc4a70d21) (w 0x1634067899d0e6e 0x1240b383db07c2 0x1e6c17480070f2a 0x1e3c683e90f12))) (q (q (w 0x225441c82fd1179 0x218a024c4ef0ea2 0xf3a003c3c5000e 0x91c2f085090656) (w 0x16a42de861f1356 0x1bcc5d1808d0b2e 0x187c00084a704fe 0x2362db878509ae)) (q (w 0x81413488dd0d95 0x10dc5728acf07ba 0x5340468737019e 0x31c551878f0b6e) (w 0x2643ca87070f0a 0x1e441f48789000e 0x1e6c3c587970002 0x14fc0a98adc800f)))) (q (q (q (w 0x1464020408d86ea 0xd942c683e10052 0x2ec44518b75058e 0x10643838785011a) (w 0x2c4c204883b1702 0xfa43c48435054a 0x1e5c3c58791000e 0x1e6a003c001078a)) (q (w 0x21ec268878f0092 0x1c22084e70f0a 0x43cb876b0f32 0x168c1d586968053) (w 0x1e2401483f5086a 0x1e3c3c282b50906 0x1344273844107d2 0x1dac3cc8007097e))) (q (q (w 0x63cb878b0002 0xfac3c4400787de 0x1e5c00387870282 0xc4444840018002) (w 0xa61ad8bc0800f 0xcbc1d08351002d 0x5e03b809d012a 0x1f7a020c15b066d)) (q (w 0x36c19a404987e6 0x13a43a2408d8c9a 0x2562db854d0906 0xfea04cc1370fc5) (w 0x183a063c39909da 0x268a06dc5b70ba2 0x19f41ff41138226 0x1afa0b3c2370bf6))))) (q (q (q (q (w 0x219c0d741c98066 0x29a432341af8c8e 0x9ec32340ff81fe 0x210c5418adc83cb) (w 0x7fc3218122846f 0x24742b741238d8a 0x83c282429d85e6 0x10d428183868547)) (q (w 0x1fb431587da856b 0x1e22f800685cf 0xbf62ce85971245 0xe0c41d841915b9) (w 0xcc01c87d68623 0x1b040e588aa866f 0x1f5a19dc22b0452 0x20b43e1841507e2))) (q (q (w 0xe1e1f687e886fb 0x214c11581cb0d71 0xcdc1c34399840e 0x15cc3e1882b06fa) (w 0xd7c08e437d8f86 0x82c5c643878242 0xffe1288bba87f7 0x10a63f781410fb9)) (q (w 0x110639081410e3d 0x13c2244c4ed12b9 0x12362c185810a46 0x872260cbd31109) (w 0x6b61278bbb035a 0x7f441486471255 0x105420e871e83fb 0x133649487e2898b)))) (q (q (q (w 0x1f8226bc94d0fbd 0x114406d41c98392 0x1146479888481b7 0x136638f80390e41) (w 0xf32201c9e70805 0x6ce15081b30b1a 0x13c601c84150c55 0x1302282c42f1655)) (q (w 0x1144df44c191e2 0x141e1038229044e 0x143654986b3164d 0x8b611482a30459) (w 0xbd2151c5591541 0x57c1b642f5858a 0x22cc5b3893503e6 0xdb60a5820716a6))) (q (q (w 0x81c02089a30109 0x93c1c640858296 0xe32289c217071b 0x1f3a28cc0b7017e) (w 0x2eba292c03900c2 0x6c23d4573802a 0xdc4182447b803e 0x8b42c78af886e3)) (q (w 0x142c535459d8452 0x1766481870a8b47 0xb922b9c01b0ae5 0x8aa172c483001e) (w 0x1782289c2070a26 0x2186c24f061a 0xb241a645f790a6 0x17ee1018ac6869b)))))) (q (q (q (q (q (w 0x18be13f84690c5d 0x19b611582070001 0x1c6a338c8291385 0x165c327446b88d6) (w 0x19d62768ac48c9f 0x1ba340c8b30001 0xc2c47486b704be 0x111413881648617)) (q (w 0x24544b2831917c2 0x1b7c12d416587fa 0xc661b284750cf2 0xab21fec4690c89) (w 0x165c43544758866 0x15044dd856e8c8b 0x208c01987d28a83 0x14dc34387108d2f))) (q (q (w 0x186c09b88d70fae 0x1a1e2db875b05aa 0x1cec3e780cf0b39 0x9e413f89a90346) (w 0x22da2cec75b04ce 0x15a43e7858d05d6 0x14b400083dd07c2 0x11ec2f780cf0a12)) (q (w 0x135c48380db0e76 0x1a1c3eb8537085a 0x4dc46b89f512ea 0xb542e585b70b3a) (w 0x175c34b83d10c36 0xbae00580330eb6 0x1df43ea4447888e 0x23b4098865d16a6)))) (q (q (q (w 0x11241028b810002 0x175c34b8447086a 0x2c01982eb0fba 0x111e31287a685d7) (w 0x2a3a224c9950001 0xfcc3da459d88ba 0x1ed232ec03905d6 0x19743e883f31546)) (q (w 0x175c26c8be510b2 0x197601c83d10ac6 0x1a1e1e883f309ad 0x1a66191836f05f5) (w 0x20ca0e6c1cd03a9 0xe320eac7eb05ba 0x1eac0e880c50292 0x60216ec8531166))) (q (q (w 0x1f8a35bc4e303ee 0x120c24e46b9812a 0x1262398048893b 0x136c1508b570929) (w 0x43db87cb0392 0x189c2f785090092 0x1c0c1c581bc89b7 0x173c46a81a11272)) (q (w 0x1fa42f684e10b9a 0x136c44085b10a5e 0x17bc02487b70ebe 0x14b426d40498c4e) (w 0x12631385ef0092 0x91c13181890881 0x1263e580010092 0x2dc4206856d0981))))) (q (q (q (q (w 0x107c0dec5bf0a16 0xd1c226438b89aa 0x11062df86011076 0xf2c3d085d50e05) (w 0xbcc02d805500ba 0xfcc3db84e705f2 0x13563e587e50c52 0x1ad43d583c91525)) (q (w 0x14fc5b8889b0bbe 0x13543f484e3037a 0x1a0c33e833d0a02 0x9c413580010706) (w 0x107c2df87e504ce 0x6f63e5804905ce 0xdb416e83c90d09 0x107c20685bf040e))) (q (q (w 0x2134000883b0896 0x107c23981bd0882 0x12417387cb081a 0xb74000436d8fca) (w 0x1c0c273893f0796 0xfcc1b1839f0f6e 0x10b41b687e90d76 0x107c0de883b0882)) (q (w 0xb9c3f28473081a 0xbe20dec7cb0092 0x164a1b6c33d0a02 0xb7435a86550466) (w 0x1464355867d0ce6 0x88c000830d0496 0xb9c2ef85dd0fca 0x56c0b087cb0092)))) (q (q (q (w 0x113a111c6810bee 0x99436586b50792 0x2dc49a8a1d02be 0x22cc5ce87ab017e) (w 0x1f941118001040e 0x88e3e5804905ce 0x2b8c35a83c90b25 0x1b2c0af81610b86)) (q (w 0x2dc49a8a1d0456 0x410387ab017e 0x1f2c02482e70fca 0x52438b87668467) (w 0x19dc3b981d10d66 0x40b0824f0a32 0x12417387e50396 0x88c11982310f96))) (q (q (w 0x9bc33d42338cda 0x18e432c80d304d2 0x191c50d400d801a 0x184454782811096) (w 0x32c39e845d0786 0xb76310875f007a 0x21cc3f489210e05 0xa4404382810d8a)) (q (w 0x117452e81c3038e 0x1cf434a82470bbe 0x11cc05b80c50f56 0xb9c49a875f0fca) (w 0x124119822111d6 0x188411182670002 0x21e3e581bd0852 0xb740438be30019))))))) (q (q (q (q (q (q (w 0x88400088eb126a 0x10a411182670466 0xb9c3e587e5037a 0x197c10e40498092) (w 0xfe42264087817e 0x564444849a837b 0x14242b782f90b32 0x24e40bf829b0286)) (q (w 0x247c35b892106f2 0xba42b181f700ba 0x246c17c422189c2 0xa2c0fc422382fe) (w 0x9ac47641f98c8e 0x1cec01c873c8467 0x1f6401c87e285bb 0x2b3c32883e0861b))) (q (q (w 0x5965898164873f 0x1106113858f1339 0x58426887b5059a 0x1f642398686889b) (w 0x126c27387b48937 0xbac436449b8fb2 0x1f4423987cb0936 0x2b744b2449b8fb2)) (q (w 0x254c29187ce89ab 0x7e6103824703f2 0xd8c3808001144a 0x1ed4262847915d6) (w 0x226dc61f0eb6 0x58404687cf1312 0x136c25b87d1087e 0x271a21fc61f0eb6)))) (q (q (q (w 0x2e7426381c7045e 0x43e78ba70342 0x235c49787d10aaa 0x1f6c2e581370096) (w 0xc6c3eb861f0eb6 0x28941cb81f8898f 0x49c380871f0002 0x187c3ad843f0252)) (q (w 0x11943e68ad1098e 0x10b422a8a3d08be 0x1f5c3ad87b110fe 0x182a0fcc7dd0b72) (w 0x10fe2dc85d108be 0x1102263c0390c55 0x261c4d6444182c2 0x8aa26dc1930e1a))) (q (q (w 0x27f22b6c15f0196 0x24e43f445cf8542 0xc9c28d45d589ce 0x17b651c87348a37) (w 0x134446086b90fd1 0x74c45945f789c6 0x7bc2b78601839e 0xabc4b8460b89c6)) (q (w 0x19464f783128c57 0x7cc5e9814b0a35 0x2d5c346451b830e 0x56441c80f31386) (w 0x1d7c5ce82270fc6 0x13a450e87e08cab 0x270c50b824711f6 0x229441c854d08c6))))) (q (q (q (q (w 0x129c13f861f0ebe 0x1edc544848c8cb3 0x118c29b8a17011a 0xfc02385c9121e) (w 0x20440518145001a 0x91c14587ab042e 0x1954253861f0fca 0x1f840b088db040e)) (q (w 0x19643f184d11312 0x1c82246c7eb0002 0x28c50b8abb12ae 0x50c3db800d0c9a) (w 0x24d402e805700a6 0x7ac3f68a3102f6 0x194c4e189b50e06 0x236c4c487e1091a))) (q (q (w 0x1f8c0b084d10caa 0x1fac25387e50cb2 0x1236000820704fe 0x85c40881450019) (w 0x32329c2070f56 0x28c4381893500ae 0x26d40f582030fda 0x1f8432982470522)) (q (w 0x236c2b68989018a 0x1f940b084d1173a 0x2afa329c2070c3e 0x85c2f08b570a12) (w 0x1fb42cb85bd048e 0x153409b8ba30522 0x1d7c32987e31072 0x1eda2f0c2070c3e)))) (q (q (q (w 0x13b41b184bd05ea 0x124c2be858108fa 0x944e2802f0a12 0xe3422387ec85eb) (w 0x16dc17a46538fca 0x2d5c50e8b670ca6 0x5642a680950fc2 0x8a411387e3018a)) (q (w 0xa1c13e85f7173a 0x81c2f082670112 0x123439e861f0002 0x15ca04ac7e90fd6) (w 0x21e2113c3bd0776 0x10c13242f5886a 0x12362da8a7c8087 0x9b22b9cb711109))) (q (q (w 0xdd4583426d887a 0x34e05180d28bc3 0x14e42a08b3f16dd 0x125c4fd84988a83) (w 0x126621184c6892f 0x116459804510a5 0x20821f1c37507c5 0xc6423f45f78362)) (q (w 0x21f424786a50b0e 0x194e20989c10cf2 0x147628e819b0dad 0x161c179848f0596) (w 0x104c329886106ca 0x194e27389d6891f 0x1fac1e280390091 0x2e7400046558072)))))) (q (q (q (q (q (w 0x116c08b82dc8cb3 0x17f441b445b885a 0x26742e4858d0852 0x133c22d844d1136) (w 0x1243da849b059a 0xfcc31383eb0caa 0xfac485444d87de 0x1eda226c3ef089a)) (q (w 0xf9e3e2803307ce 0x1ed401c83eb0f6d 0x139c1f3c3f307ce 0x103e1f9840e88b7) (w 0x197e25f8851110d 0x197c26f85250fc1 0xf9c22d83eb081e 0xe43ec43e787e6))) (q (q (w 0x173458c83f4881f 0x103c030848b0b52 0xfac22683f30fd6 0x1efc2f5880280c3) (w 0x1df4119842887eb 0x324068885916d2 0x21429b81d304ce 0xb3444d84410be6)) (q (w 0x197424d87d30f6a 0x175c1f586550092 0x158c1f383f30c4e 0x1f62030c3ef00c2) (w 0xfac32a840f87de 0x72412a87dc889b 0xb3448789851262 0x1f4c3da849b05d6)))) (q (q (q (w 0xfcc22683ef0f96 0xfac32a806107ce 0x1f742ce873a84ab 0x29cc4c280ad019e) (w 0x1eac05980b9042e 0x19bc12382070c4e 0x1f4c03087d711ea 0x95413184d90936)) (q (w 0xfbc1f586550f96 0xed458e40618002 0xf9e134885484ab 0x1136138858b1165) (w 0x116e29885950441 0xcf42a184450695 0xd2e2e7879c867b 0xbec17980250085))) (q (q (w 0x9c41c1890c8087 0x126e20a87d88917 0xe43f745259062 0x3dc23c45318fba) (w 0x15a429b8611085a 0x1c841f887b706ea 0x162e12387aa81ef 0x1f2c42b850901ed)) (q (w 0x9e4390858b017a 0x186c3af826104c6 0x25427180610fbe 0x3dc2d9886481ef) (w 0x1dcc19481c884c3 0x4fc390432981ee 0x9843e58329017a 0x186c04a856301ee))))) (q (q (q (q (w 0x25642d187ce81ef 0x8442ec413f8e02 0x1ed420b871c8423 0xca64cb87ae84c3) (w 0x1b3c36984dd0015 0x167621a883a8b17 0x7561e8814103a9 0x2a2d1c6f90e11)) (q (w 0xfc43dc45d989c6 0x10442128b1a8bd7 0x12bc29d858d07b6 0x10960b082cd1136) (w 0x884490850b0fe1 0x132400544af83ee 0x113c21286b48be7 0x2602212c4e707ce))) (q (q (w 0x236c1b3831d07ae 0x18b41c6860b0d36 0x268c0a4814b000a 0x92c1d983b5040e) (w 0x1a6410f82f6863b 0x2cc433d805b005e 0x92c18e81d10082 0x139c1da83b301ea)) (q (w 0x87e10389351346 0xdbc2c985c10d59 0xbec0c586b5058e 0x2044017816105ee) (w 0xdbc38a431d80b6 0x16fc2e085db0d5a 0x1ad41fc840286df 0x2c741a0836f0b26)))) (q (q (q (w 0x18cc0c6820507be 0x19ec33e86e7063a 0x10445681f30cee 0x24d44d184e703a2) (w 0x251451f431d840e 0x1b9c0b685930b7e 0x19dc33e8b290d66 0x52c0a48207000a)) (q (w 0x14441fc87e686df 0x2f4c22787ab0746 0xfe610389a30496 0x56c0f782ef02fd) (w 0xb341fc836f0c16 0x87c103893509ce 0x4c21fcc14b0292 0x14245dd8bd3042a))) (q (q (w 0x1fcc44a88990ffe 0x50c3fa82c5059a 0x1fca098c14b0fe2 0x1ffc452861f0b92) (w 0x5bc45982670466 0x324316869b1282 0x4c41ed83df085a 0x5240a587f10b6a)) (q (w 0x268c27387cd0fea 0x20440c643db840e 0x160a201c16114e6 0x15343488839069e) (w 0xd3e274861f112a 0x2c18f819d084d 0x6763fa867d0d86 0x270c13388550e7d)))))))) (q (q (q (q (q (q (q (w 0x1d8c41c861f0522 0x160e28b8782884f 0xf4c19185930d6a 0x16fc163825b0642) (w 0x1fcc21387ff033a 0x91c33b86e70806 0x22b40f9877d0cfa 0x158c3fa81d10082)) (q (w 0x81c49a89a309ce 0x8cc1a787fe833b 0x25043f9816f1166 0x18b4098869b133a) (w 0x1fc42c683b50b6a 0x6740a4814b07b6 0xf4400587cd1346 0xba410387630fea))) (q (q (w 0x23ec5af413189ce 0x18c20cec25309d2 0x26ac061873f018a 0x173c12886370c96) (w 0x2d9c0a587f503e6 0x30e50e8247040e 0x16e453284470111 0x30a190c54d0ff6)) (q (w 0x81c0a68041126a 0x30e0a587fb09ce 0x1194170884f07c9 0x53630f85b70a9a) (w 0x1ff42db80c30001 0x20e40ce87f10642 0x5345af84b70f72 0x1d8c2a6861f087e)))) (q (q (q (w 0x99c42a80008187 0x30c3ef827f0e7e 0x22f41a98b5e829b 0x17443b1883911f6) (w 0x15342db814d0c1a 0x33c567414d8c3e 0x1ff40988000833b 0x53427687b909ae)) (q (w 0x5363fd80c30fbe 0x2d7a190c2311411 0x2ac21a9c46708c2 0x9c415443db8a52) (w 0x100e28889ae8553 0x11ea213c02d0949 0x17c2276c45f08ca 0x4e436845c18c8a))) (q (q (w 0x21d437683ed0b9f 0x21d437689c90d9e 0x114e2d884528bb7 0xa4c37584890e11) (w 0x1b4c0a087788c4f 0xa4c1f586ed07de 0xb0e31382c28c6f 0xb0e161858b0f5d)) (q (w 0x2a14123879d0001 0x9022c5c29b0c4a 0x91c2c586e30212 0xb04215833312a6) (w 0x424482070f5e 0x1b3c14986eb0e12 0xb044bb89e48483 0x94401082470da2))))) (q (q (q (q (w 0x137431b86f10f3a 0x1b8c000829b0d9e 0xb0c12087af0066 0xad428188c48043) (w 0x163401082e90b46 0x1e0c24981b10a2e 0x52c01986e30f3a 0x3ac00087af09ba)) (q (w 0xa4c14d86c70232 0xb0c36786370de2 0x139c36840218482 0x1de4010829307aa) (w 0x13c424442418526 0x134427387690eae 0xa4c12086d30f5e 0x90637586370de2))) (q (q (w 0x84160c8c90e11 0x1bc436984150526 0x29c02142c38c6e 0xc6410983050d0a) (w 0x14245dd84190812 0x1d40eb85bf10c2 0x121407587090002 0xa6c36381190dd6)) (q (w 0xb0c1ea86d113f6 0xa4c01086370de2 0x1a9c25540a78482 0x1abc17d82f3054a) (w 0x10642048319110a 0x6b4430850917a6 0x403a81d70b7e 0x1bac05380eb0e12)))) (q (q (q (w 0x27ec14d86c70232 0xf5436884850482 0x1bc401082930586 0x8414982c10c6e) (w 0x1ebc1f488768043 0x173a03ac6e30eb6 0x438487af0912 0x189401082ff0d9e)) (q (w 0x1b8c03a84c70dd6 0x1bac31285da80eb 0xcc0c140a78dc6 0x280a075c6e30f5e) (w 0x167c2de82ed03c2 0x2354375862507b6 0xc24371831501d6 0x1ba40c98075061e))) (q (q (w 0x127c5198157136a 0xa6437585b10a42 0x1e8c05386e30042 0x1d41878309062a) (w 0x3ae2638696814f 0xc3203ac01d00e9 0x115c1a94193899a 0x4ee09d8384835b)) (q (w 0x59a003c5b9000d 0xe5c2fd416789fe 0x7862e5876e83af 0x131a109c5b907f9) (w 0x13ec4514241881a 0xb0627c8a0c8527 0x53a07fc1e501fd 0xb4c19e414f8b6e)))))) (q (q (q (q (q (w 0x160a480048587 0x602169c4cf0739 0x2c0b242ff89ca 0xc362b1893882cb) (w 0x2187c56308b5 0x9bc39a40a7814e 0x24d40878269022a 0x5841038b9d11b6)) (q (w 0xc6620e8b30822b 0x2ca430084331335 0x2e7408a89350b0e 0x26740b0889b0aba) (w 0x81c26780d5059a 0xd4e1bb82f8867b 0x1b421c2ca3904b5 0x1bc21cec4e707e2))) (q (q (w 0xfbc017823b0632 0x1e7410e85910416 0xf14053814b12a6 0x87621a855c8417) (w 0x13a437786c7067a 0xa6401085b50372 0x29c37583f10da2 0xfbc37840218306)) (q (w 0x262436740218042 0x7740b5423b8042 0x20e425e829103bb 0x1ba434f861f0b6e) (w 0xc2414a82990dd6 0x16342484295862a 0x2c4c3ba85df16ea 0xd5c29a4299854a)))) (q (q (q (w 0x187c2db854d0322 0x1b4414c86e9052a 0x93c11d86ef07e2 0x1bc410581f3048e) (w 0x1bac053811907de 0x52c0c183d1073a 0x8600080210d9e 0x843698415014d)) (q (w 0x1bc40a0815c814f 0x8601086d3014e 0x32053c2a10695 0x843d7403f807e) (w 0x4662da849e8043 0x5761e882eb0999 0x15bc4f781f506b1 0x199c4b841838686))) (q (q (w 0x82e2e68aa68323 0x137c15088050f39 0x1740fb89268477 0x16a401483e4852b) (w 0x16e4234865b024a 0xa661b383128053 0x2d201ac03502ad 0x46205ac3ff0822)) (q (w 0xcc3da41198b56 0xc26123810485d7 0xa440ed825d12fd 0x99c0edc26311ae) (w 0xc56233871a8627 0x37406f88bb0041 0x1ee218cc121024a 0xfc431c817d00b6))))) (q (q (q (q (w 0x2e74594848b0466 0x1f34000816101aa 0x135c3fe87f50016 0x1fec26883d10ff6) (w 0x92c1808ad88697 0x81c2df8b8104d6 0x1ad410f859286af 0x12ec1ab867d016a)) (q (w 0x1fd409881130ff2 0x113410383830696 0x1fec26b87fd0b7e 0xfc43dc848507a2) (w 0x35a05ac0010f9a 0x113402f8a9306ae 0xeb428180010706 0x16fc3fa8485016a))) (q (q (w 0xf4426b87fd0696 0x2d241d1405f8ff6 0x1dcc0a589c513ce 0x113426e8bbb04a2) (w 0x1fc41c187f50b7e 0xf4426b87fd00be 0x2d2412d40b58ff6 0x1b9c2df85170a16)) (q (w 0x268c05a40d78cfa 0x1fc43fa80d70d06 0x1134103838300be 0x135c3fe834b0b7e) (w 0x276a05ac3d10ff6 0x63426e8a2b02a2 0x1114280858d07c2 0x1fd433b80b50a06)))) (q (q (q (w 0x81c1c1805f0fe2 0x135c3fe85bf089a 0x2b6202fc3d10ff6 0x92c2228301008a) (w 0x81c02f8b8104d6 0x135c3fe85bf0fea 0x17e00087fb07a2 0x2c6205ac4dd0c75)) (q (w 0x1cfc4c0846b07ee 0x50c24f826f1652 0x5ec17882ef0e0a 0x5fc329805d06ce) (w 0xfc42da84830f72 0x15bc284850b0fe2 0x1fd40a687f90ad6 0x1ffc1e884d70ffa))) (q (q (w 0x72c0e3826700be 0x12fc00587cd03a6 0x251c2f540d78ff6 0x1fcc3fd800b0f9a) (w 0x74c0e584bf01ae 0x1ee4267894681af 0x44e3f987fb07e2 0x1fcc08980cd0f99)) (q (w 0x3360e981cb0ff6 0x5343fc85d90ff5 0x44e02f87ff019a 0x1fc40a185090919) (w 0x138c05a817b0ad6 0x5343fc81130f9a 0x72c0e980d7019a 0x17c3ff87fb038e))))))) (q (q (q (q (q (q (w 0x73c31d40b58002 0x2ce2066c1ef0e5a 0x74205ac001016a 0x1a4a017c031005e) (w 0x2ec5e980d78ce6 0xf5c14c41138a16 0x109434d85110db2 0x1ee4316826517a6)) (q (w 0xfc40a48005084e 0x44c34a88ad0f56 0x268c27180b50fea 0xf4426b87fd126a) (w 0x17643e68001040e 0x17c3ff814d0ff2 0x54606480cf0ff6 0x142e180f10471))) (q (q (w 0x73e10382510efa 0x109c0e9c21f0639 0x1ff43fa886d039e 0x176405a83d109ae) (w 0x32410387fb1346 0x1eac1258004839f 0x5440e7823983a2 0x1ff405a87f50192)) (q (w 0x1fe400083d109ae 0x1fec02f87ff029a 0xfc40e987b882a3 0x135c3fe87f50efa) (w 0x81c4d180b507a2 0x73e3fd85d90f9a 0x1b643dc82c71281 0x2f4c1f8869b0a22)))) (q (q (q (w 0x524002816f0c5a 0x1ff43fa81cf0296 0x138c05a83d109ae 0x17643e682071346) (w 0x17aa0e7c7fb11b6 0x135c3fe87f507f2 0x1fec2ec87cd07a2 0x7cc18e8a468533)) (q (w 0xed41ef83410532 0x1fd40e780b3040a 0x24d44d185d9016a 0xf443fd84d70ffa) (w 0x67c1b741cf840e 0x5b41258205076a 0x73c0e887ab0472 0x138c49a815111b6))) (q (q (w 0x405a87f5040e 0xf4426b87fd0946 0x1ffc0a687f90ff6 0x92c582415180be) (w 0xf7c1a083dc833f 0x1fe42c68424839f 0xb340988265133a 0x1ee40a48005084e)) (q (w 0x1a541f888ad0f56 0x262406780c9126a 0x1fd41038b9d1346 0x2c3e680b500be) (w 0x5443f9800109a2 0x1fec1e884d70ffa 0x5443f98001124a 0x1ffc06187f280bf))))) (q (q (q (q (w 0x17c3ef40b58ff2 0x30e241845280bf 0x1d8c16a85b110d1 0x5464a688728263) (w 0xa6605e897f0e45 0xa8414c813d1209 0xfa43e6413d8fe2 0x1d8c16a813d0533)) (q (w 0x19fa098c4d70262 0x1b2c31d817d00a6 0x934124877d0166 0x28740a58b670082) (w 0x12a029c207157a 0x16e4299413d8b72 0x52440881d0858f 0x2e7449a82ef801a))) (q (q (w 0x314065820702c2 0x1fd4163873f05e3 0xf440a687f30ec6 0x1c8c2118298863b) (w 0x5343f98925063a 0x26d214cc7fd0002 0x6403a413d827a 0x31400640758026)) (q (w 0x1cc0bd8047028a 0x161429b81eb121e 0x1ce5ce81610af6 0x127a18ecb9d1001) (w 0x1572195c5230656 0xd0616685c9085a 0x22921a5c3f10f8d 0x1d2c4ee835784fe)))) (q (q (q (w 0x17dc2b6851c86b3 0x52c0d984950f3a 0x139c274880b0c26 0xac3e3831b11f6) (w 0x22942d3846513e6 0x1d441c82071746 0xf14173854d087e 0x12541938a42873b)) (q (w 0x2fc05b815f04ca 0x1f1c0a581b31166 0x19d4405861311f2 0x9f40d1816b01e6) (w 0xd641ce82670112 0xf1417380010a9a 0x5f402e870e84fb 0x1f1c2c08143072e))) (q (q (w 0xac19a85230656 0x18442cb85a708ca 0x1d43c9843f0c1a 0x1e9403943278b72) (w 0xa443e385750aee 0x191c04685230e96 0x1fdc398802b058e 0x12c42c682c5082e)) (q (w 0x14dc2aa8553095a 0x22cc4058267064e 0x205c2688161130a 0x208c03a800104fa) (w 0xf1417385b9098e 0x14842a888808057 0x98c0c4873280e7 0x13a4039427d848e)))))) (q (q (q (q (q (w 0x4e40004073868a 0x584466432b900e 0x6c00f8020866b 0x36c23d4015802a) (w 0x213c59d401b8546 0x160200fc4550a9a 0xb8400a83930a56 0x64010401f803e)) (q (w 0x1efa009c01d0026 0x19416b401981fa 0x2dc1e58042803b 0xa9c01389708087) (w 0x32c06282a384ca 0x10c3d581d10676 0x101c30b84170ef6 0xc1219dc375040e))) (q (q (w 0x104c0218bdb0a76 0x43c1348399080e 0x1eac05b808706ea 0xc1629d834c810f) (w 0x4340888ae30ef6 0x1eac0438853008a 0x9bc345408786ea 0xa8c3bd434d84d2)) (q (w 0x10c46842a3880e 0xc143bd82a70546 0x43408880c5080e 0x274c1a68853008a) (w 0xdd419d8127010e 0xebc1f182fa810f 0xbc0e883cd004e 0x255c00a40bf817e)))) (q (q (q (w 0x1e423d410d8d92 0x1e604f809d00ce 0x1c9204ec27f0051 0x1d02088c731027a) (w 0x1d603a874b027a 0x25c4013802503a1 0xda421d4027805e 0xa9e1d88a928547)) (q (w 0xc164ab846b0029 0x11c400388af0029 0xd6647a861b0b96 0xe663f985f30fbd) (w 0x4321eac1410091 0xf6e03280670112 0x1abc12483310c65 0x106c2058331910a))) (q (q (w 0xe821f1c1270546 0x27c16b81c1065a 0xb8c0f341c180ca 0xcb647e84b50972) (w 0x17d44f5832b1059 0x22cc087833a8657 0x2b9a115c2070456 0x4c21d0c0130b62)) (q (w 0x4c63fc84e10c36 0x2ec5e981f11109 0x11fc157850b1482 0x1024357869d0d4e) (w 0xdd409482a30832 0x183a05dc4e1004e 0x172413382c5161a 0x157a0f8c5b9173a))))) (q (q (q (q (w 0xd643a043f785a2 0x101c09a43fd9332 0xff4043810f0546 0x14dc18d890f008e) (w 0x99c2328a65002a 0x24944c481f10aca 0x16e42eb8161173a 0x3dc30d800709c6)) (q (w 0xd6440040078072 0x3dc003861b0272 0xfb43de40478072 0x3dc0038047026b) (w 0xd6440340078072 0x1c409837d146a 0x742003c03901ee 0x22145718039828a))) (q (q (w 0xa8c20984070ef6 0x1594134826f021e 0x15b40b08b9d124a 0x105440b4047840e) (w 0x1d2a023c007008e 0x2e7413384150052 0xa6023800707da 0x1d0c04ec3ed0139)) (q (w 0xb9a014c0470052 0x1c0148047882a 0x45404e87468053 0x20b4268800b012a) (w 0xa4409881b06fa 0xd643fe4007800e 0xbc404e873e8053 0xa43f984d10fea)))) (q (q (q (w 0xe6449289890fe2 0x1c3f987f90be6 0x1c1ea83eb000f 0x1a540f7817a800f) (w 0xcb447240298d12 0x43e0cd87a0813b 0xd9c02a82cb05f1 0x85c1e58bb28547)) (q (w 0x82165c2070f56 0x11ec07287f705c6 0x2c542bf88a681cb 0xbc627185b70c36) (w 0xe8430d81390e49 0x1c1ba82f1000e 0xe8430d897e85e3 0xfb4009871d05aa))) (q (q (w 0xbc600382f105ab 0x293c23d85d101c9 0x31431986af0672 0x274c1a688d310a6) (w 0x101c20982cb048e 0xdd411581290e1e 0x138c2b680bf0676 0x105c3988823040e)) (q (w 0x3961f687c6817f 0x1c20b82f1017e 0x186c09c8740817f 0xb544cc80070742) (w 0xe843a042f1800e 0xbc620b82f0865b 0x1c3c1ed807b0ec1 0x4c4a9880b0442))))))))) (q (q (q (q (q (q (q (q (w 0x120c48e433b840e 0x5bc4058711118e 0x5640e8877302da 0xd664598045137e) (w 0x1cc21b3c9d30d29 0xd641b381890676 0xfb43e383750c16 0x1d2c411827f024a)) (q (w 0x16dc2fa80bf05e2 0x105427183d1000e 0x4c60988150817f 0xf2433b86b5089d) (w 0x5463d5810f15c6 0x19dc35982a70c65 0x5460a8824b0bba 0x18040f7826f0399))) (q (q (w 0x5420e6c20702b6 0x2f8c2b681cd1682 0x54610384e3126a 0x8415d81550075) (w 0x1c1403d80770342 0x1ee442084af0fe2 0x494317810d07da 0x54439f827f0502)) (q (w 0x4c43fe84230e46 0x128c00980bf0fea 0xbca01dc0070b6e 0x1af40c18641078e) (w 0x2bec1628380817f 0x12140a588cf09ea 0x18e436a86af017e 0x1b04062862d0c66)))) (q (q (q (w 0xb2c20389d30d16 0x3f41ba822b02b2 0x15b45f184a305d2 0x73420b820709c6) (w 0x2fc16a80e4817f 0xc6c00385b7082e 0xec232845f002a 0x141c189871281cb)) (q (w 0xcb430d8773082e 0x4c2fa80e513ba 0x11a41e880070b6e 0x1ff2072c4150076) (w 0x1fd4098873f02a2 0x128c01d846901ca 0xe84195403b800e 0xec003882d06fa))) (q (q (w 0xfac01d87f9082a 0x11c2ec80f7000f 0xf542ec80070fbe 0x139c1be403b800e) (w 0x1c01d87e90016 0x101c3ac40078002 0x21c42b583690362 0x9a413786768077)) (q (w 0x1540be4047845a 0x83c1d8859281cb 0x2cc401387b481fb 0x56c062877d07da) (w 0x22cc429814b16ce 0x269c0f082670f9e 0x1f342dc87d30026 0x1cec3eb84e30ada))))) (q (q (q (q (w 0x1c00082071332 0x98c4578950821b 0x299c093871f162a 0x1c3eb861b0b96) (w 0x49c1f687b4824f 0x1c4cc873b0f9a 0x43608684ed085a 0x49e10380410ef9)) (q (w 0x22b4213816f11b5 0x14dc2ef82230f56 0xdd427187110ae2 0x22144f788c68263) (w 0x7440cf85df02ee 0x138c10389350f56 0x18aa0bec4190812 0x236c02381730d3a))) (q (q (w 0x4c40be8b31018a 0x9c1f184850906 0x73410389350ada 0x820bec4e30832) (w 0x14dc23e80a11726 0x15a42488b3111a6 0x142c0a58b67048e 0x5f43e784f5143a)) (q (w 0x1f441f18701098a 0xdd408a80270176 0x15b449a87d30f6a 0x1f5c0e684e3040e) (w 0x1f342dc83d107da 0x1c000810d0fb6 0x58406282ee8177 0x81c2b68b9d124a)))) (q (q (q (w 0x840aa81c0822b 0x18bc32386c50342 0x49403b807b0502 0x88438084c504fe) (w 0x1cec3ed85b90026 0x2ec51e83ed0f6a 0x1f5c3e6810d0bea 0x28c1c64155800e)) (q (w 0x44c5b388b310a6 0x182c0aa87cf143a 0xfb43da8375004e 0x17d400082070176) (w 0x4343ed87cd0fa6 0xfac00387d709c6 0x43603087da8177 0x27bc2604155800e))) (q (q (w 0x7120bec0cd0a16 0xc140338391012e 0x14dc13f8b68812f 0x29ac2b7873b0a12) (w 0x1c044ac837b067e 0x1f2c3e687d709c6 0x6c630d80bb000e 0x16dc3be81db0e3d)) (q (w 0x99c10287d1000a 0x10dc0e683e7124a 0x1f4c00980cf10aa 0x81c4d187cd0fae) (w 0x186c05d80070f96 0x5761a0815c8383 0x238a04bc27f012d 0x76e30d852d0562)))))) (q (q (q (q (q (w 0x11ac09784630029 0x50c3e7813303b6 0x25c38f8127010a 0x1cec13f815d0f6a) (w 0x1f6c30d81b10382 0x1f5c27187d30026 0x1c3e582071346 0x2cc43d540978176)) (q (w 0x28c41b380c900ae 0x268c2718b9d124a 0x109c11c4057840e 0x56459488db02f6) (w 0x16dc24184eb096a 0x1f4c2fa80570fa2 0x1ed430582071346 0x138c2b78537061e))) (q (q (w 0x1c05d87cb0fae 0x4fc1bd833f083a 0x25c271870112b2 0x1f5c05d87cb0f9a) (w 0x177c4f74057800e 0x87c35388ad05b2 0x8141ee8677000a 0xf9c20e8925022e)) (q (w 0x138c0678437039a 0x45e10389351346 0x29043e784830261 0xdd410389a309c6) (w 0x2cc411c41318fa2 0x22b209fc2071346 0xc04594836702da 0x1f442db8131027e)))) (q (q (q (w 0xdd4013833d0c16 0x25c08b84e30bea 0x1f5c05d87cb0f9a 0x18fa098c0070fa6) (w 0x3240bd815d8292 0x268c49281611462 0xed418b41b1840e 0x120c27580c9040a)) (q (w 0x52c0a487cf027e 0x1b2a0e0c2070fa6 0x5ec40e86890602 0x24d40e888ad03e6) (w 0x18fc0bf41db840e 0x5240e0815b1652 0x6c43e885b703b6 0x1f5c27187d30bea))) (q (q (w 0x2ec3e582071346 0x4fa0d8c0070f6a 0x35c06481f30292 0x81c49a8b9d124a) (w 0x91c527830483b7 0x16dc0e088ad03c3 0x6c40f781db0fa2 0x17d438f81310f6a)) (q (w 0x1cec13f80570116 0x1f2c3e68097022e 0x1c3e987d70176 0x1c3e68097083a) (w 0x25e0aa80578002 0x81431c881d0471 0x1f4400d831b0f66 0x33c133867b124a))))) (q (q (q (q (w 0x138c42a81cd07ce 0x81c49a86211346 0x1f5c05d87cb012e 0x4c602b80070fa6) (w 0x14dc2b783630c91 0x4c439d827f1556 0x1f5c02b84e30c42 0x91c4564131800e)) (q (w 0x236c148816d02ab 0x7ac42a80cf04ce 0x1ed415782fa8363 0x1a6c1f985110ace) (w 0x2ca406b862d17a6 0xb40b681771166 0x91c4b787ab115a 0x268c0d8873b1356))) (q (q (w 0x138c3e985f5040e 0x7ac05d87cb012e 0x4c431081f503de 0x402b80070fae) (w 0x1ff409b87f2800f 0x15e04c82e6805b 0x1c49681370f8d 0x4dc405409789ce)) (q (w 0x26626e80070eba 0x264581813d102d 0x1c00984d1012e 0x4c614c87de8177) (w 0x263c3a141b18016 0x2dc36541c1902e 0x15b4087867683b7 0x43e103826f04d2)))) (q (q (q (w 0x4c411813d1005 0xb1c03a41f5800e 0x4c0c4810f0222 0x131c04a81f517c6) (w 0xd32087c0070ac6 0x8044d54111882e 0x91c08880750426 0x27ac00981f5021e)) (q (w 0x158c26380950bea 0x27340ed4075800e 0x52c3b9863b0462 0x25405d8075143a) (w 0x99c0038563098e 0x2364405410f97c6 0x158c2fa89eb111a 0xf2c2fb4111800e))) (q (q (w 0x117c12380150222 0x744456817b08ca 0x43c0d1814512ce 0x16e42fa89eb0026) (w 0x158c26380950176 0x10540008267000e 0x1fc402589b48177 0x1f7c00089850b72)) (q (w 0x4c26387fd005a 0x17a016c7f5000e 0x1fcc3dc87f11606 0x1c26884e709ba) (w 0xb42eb81b10097 0x2ee13380070176 0x43e2b183eb0129 0x2ee00380bb0282))))))) (q (q (q (q (q (q (w 0x110429b82c5161d 0x1842088c5b9066a 0x4464c8811113aa 0x205c0c284170e4d) (w 0x4dc1ce89dc8363 0x17d44f58b9d0362 0x119400a80070ac6 0x27ac088800108be)) (q (w 0x1c2b185f5005a 0x2e7420a80b48223 0x17d408881db8002 0x7d605d80070ac6) (w 0x13e079804f03b9 0x4f418e81390269 0x17d44f58013102e 0x4d65ce80070ac6))) (q (q (w 0x213c1f282e30055 0x16e409a854d114e 0x1c2b185f513d6 0x8ec3e3402b8002) (w 0x11e437a84471016 0x16041b18397065e 0x19d404487930a56 0x22cc0ac81b1009e)) (q (w 0x27ac2dc8013173a 0x400385630bea 0x119422f8609002a 0xae015842d08d2) (w 0x1c2b185f503b6 0x2d2044c1f50176 0x158c2fa80890cb2 0x158c04a80bb000e)))) (q (q (q (w 0x442044c00b000e 0x1c2b180950056 0x81c49a402b8016 0x43e08780068223) (w 0x262044c0890016 0x25e00380971606 0x91c28c813b102d 0x22cc0b888ad03a2)) (q (w 0x1344407892d0eba 0x22405d80070002 0x14642a282e68133 0x7443cf82df0b32) (w 0x8d456d84b5115a 0x22cc0ac817101e6 0x2ec2b180130bea 0x22426e84d1097e))) (q (q (w 0x1c04c854d0b6e 0x13c3f040898002 0x200c07c880e8133 0x1d205dc4f909f6) (w 0x403ac089034a 0xc9c29b84ad0b1e 0x121409e881711b2 0x27ac00580950026)) (q (w 0x99c00385630bea 0x69c1a640f38056 0x261450e84170382 0x224003820700ea) (w 0x3cc05d800104ce 0x158c04a80890056 0xb203ac00b000e 0xb603a87f30892))))) (q (q (q (q (w 0xb42eb84150261 0x2016c0070016 0x105440b89b502aa 0x13440bc875d0096) (w 0xb60448007005a 0x18444ee839d0001 0xac04a8267026e 0x15342b185f513d6)) (q (w 0x5340058007005a 0xae20a802d000e 0x2c01580b50fbd 0xb425185630bea) (w 0x26402b402b800e 0x99c340404b8946 0x1c263804b012e 0xac0ba84dd005a))) (q (q (w 0xb40a684150112 0x24ec00f402b800e 0x43a00fc61d0a9a 0x1ec2015c02b0282) (w 0x55a00fc455003e 0x28f40f8402d8566 0x187c3e98001022a 0x7e40d183d109a2)) (q (w 0x1c2b1802b0bea 0x50c05481a08097 0x16542d0812701d2 0x1bcc38f8a8d0242) (w 0x129c00a895708c6 0x33c04684ef0e76 0x261449282670f9e 0x1f4c0098001173a)))) (q (q (q (w 0x134401580070c3e 0xd0406a87b502c2 0x1f44268804b0f96 0x12e01580070c3e) (w 0x94162802f05ed 0x28743b984bd071a 0x1f3c39d8159018a 0x9fc3da88b310a6)) (q (w 0x1f6c2d38267009e 0x1e0454f86111432 0x15342db861f0fa6 0x960158001000e) (w 0x160457583970e01 0x5425b852b0f6a 0x17d42168a3d08ca 0x153421f80131072))) (q (q (w 0x13c3cf40578c3e 0x15c3088a19004a 0x187c2b185f503f2 0x1c025854d0f9a) (w 0x9fc5da40258056 0xce4442404f84ce 0x67423785050396 0x42c067885507ce)) (q (w 0xd3c3e74057885a 0x5412384b7143a 0x20e430f84a71356 0x1cea03ac0010026) (w 0x44420c807500ae 0x22945d187db0ba2 0x1f4c000804f026e 0x12c2a687cd0c3e)))))) (q (q (q (q (q (w 0xac01287cb000e 0x13c45c8a1c804b 0x1f3c3e5861f0002 0x31c41c801f069e) (w 0x4c01280070096 0xb045e940078056 0xfa4003401f830e 0xae0b988c6804b)) (q (w 0x1f7440c80870e99 0x13e13a87dc8097 0x15e0e888ab0f55 0x1eac0e881ab04ad) (w 0x181203ac68f0086 0x21e02b82710c02 0x15c4bd804516b1 0x21a044c41504e6))) (q (q (w 0x21e23b84151702 0x1f0c4ad82110add 0x25e190868a811b 0xafc0cb80350b81) (w 0x16c42f881090b4e 0x2660a28256806b 0x150c16485870bd1 0x26410d40a99792)) (q (w 0x17dc3ce40998432 0x105415081b3091e 0x16ec05f40b5880e 0x20bc00c810b0096) (w 0xd0c3ac404b804a 0x5b446387110ae2 0x15c4e98ab302de 0xdd430587ab03a2)))) (q (q (q (w 0x232c4ff877a8177 0x2ec1e58043006a 0x104c20380ef101a 0x105441a827d06ea) (w 0x141c28780288087 0xa843b98783143a 0x20bc02580430296 0x104c20a802507a2)) (q (w 0xd9406040298032 0x9b402b80890796 0x10e2098415133e 0x114025c8a90d09) (w 0x171c13589f7173a 0x2f8c1038057010e 0x2d4c2098407082a 0x1b740c1877a810f))) (q (q (w 0x10541ba88cb00ea 0x119c09240758826 0x1ec527847b0177 0x98c05fc405038a) (w 0x1d441687470e16 0xf2c133826b12ee 0x10541e880870a0e 0x4c0778b530086)) (q (w 0x143c4308adc8183 0x22dc3c185070b0e 0x3041508773016a 0x640148b530086) (w 0x104c20380ef07a2 0x9f4440880c8053 0x158c41a89eb0272 0x9940af80e48183))))) (q (q (q (q (w 0x101c56e877b028a 0x66c33240c78826 0x295417d812d00aa 0xf2c4bb80c706ca) (w 0x10c04380b70a0e 0x2d65a98be3016a 0x2d41fa863d1045 0x105401485630182)) (q (w 0xa6077802507a2 0x22205fc013017d 0x2264cf826d0a7e 0x14e429f853d0d09) (w 0x1bfc0468a6b0bf2 0x15c1e480bf12b6 0x101c103826704d6 0x1ce420a87c704c6))) (q (q (w 0x2d4c20987c30112 0x3bc3df80250f92 0x21e3b98086811b 0x1f0c04680890a0d) (w 0xf44043841316a6 0x3bc3df80250f92 0x14843c187ba8113 0xf2c0448ae10a12)) (q (w 0x3bc20a87c7010e 0x22601287c90f7e 0xbb400a80df070d 0x4c1318405030a) (w 0xa60148088811b 0x31c03a84a910c1 0x2dc1e5850704d6 0x1ca404380b50086)))) (q (q (q (w 0xf44027841716a6 0x9840148be3004a 0xabc43040298052 0x1b6c0a482c10d42) (w 0x92c28d81f312a6 0x16fc0c3820917a6 0xb2021c4090832 0xb6158864d00da)) (q (w 0xa4400a81d90175 0x9742f7827b0a5a 0x13e00982630416 0x1b640b84150fa1) (w 0xaba03ac1b50fb9 0x3fc08140318062 0x21e00980dd11be 0x40a044c25f020d))) (q (q (w 0x234c0318259131a 0xd7c57a40118022 0x2d65a787d880c7 0x2a7400a40bb87a2) (w 0x14b429781a11342 0xa24082803501be 0x4c1f6840504c6 0x1cbc1e285b1009e)) (q (w 0x20c43fd80bb082e 0x3c0b58a62809f 0xf457180988183 0x66411780c10042) (w 0x10f420b83c101da 0x20542dd8273040e 0x26634787491226 0x178c0d086350979)))))))) (q (q (q (q (q (w 0xf942d788ef06ba 0xce4170877b0132 0x14b429788b5002a 0x207c0828035015e) (w 0x16ec1f68263078a 0x20cc48988150906 0x105c39785b11502 0x2ec00987491062)) (q (w 0x1db2027c04f0ff6 0x2660a587730796 0x1c3405f827b0389 0x1cbc131882b052a) (w 0x4c1e8888f082e 0x169c3aa8014817f 0x16ec2f888931116 0xd741f240c18026))) (q (q (w 0x2742dd82e10966 0x166c1f685bb051e 0x254403280c10b32 0x1c34527810912fe) (w 0x223c27a80bf052a 0x20c413183d107da 0x26440a84170e5e 0x20ac05d804f1012)) (q (w 0x105c05a404f8ff6 0xf4441282630e5e 0x137c15084948133 0x14240a583d1111e) (w 0x2ec20b872f15c2 0x20c402780991012 0x105405a404f8ff6 0x13e1e887fb009e)))) (q (q (q (w 0x13a04cc2071729 0x93c33b404f87d6 0x24c433409d8496 0x5fa049c0130f82) (w 0x4c13c40b58cfe 0x2fe00981a08177 0x22fa060c0130c85 0x4c32340c78026)) (q (w 0x3a600985d281cb 0x1b12076c0130cdd 0x4c14b40ef8026 0x3e600984b681e7) (w 0x216a07fc0131071 0x4c37b41038026 0x43e00981ba820f 0x152a098c01303bd))) (q (q (w 0x4c0e241358026 0x4ee00986a2826f 0xd1209ec01309ed 0x4c176414d8026) (w 0x5c600981fc82ab 0x48a0b9c013035d 0x4c17e41238026 0x5e600981e482eb)) (q (w 0xd3a0c1c0130ce1 0x4c18c41978026 0x4e00980728333 0x1282039c5390e21) (w 0x67610380b30172 0x18ca039c1f700e5 0x2fa065c0cb018a 0x14dc11141a18ab6))))) (q (q (q (q (w 0x4060328100834b 0x10c451c897d0805 0x102420c84508357 0x3920d7c5bf086a) (w 0x2a620d8c6110ab6 0x18620dac3070712 0x1320ddc629167a 0x22b20e0c89f06b6)) (q (w 0xb3c11482050466 0x13c3f58435040e 0x1f1421a83e1103e 0x20ca0e2c04f0fd6) (w 0x29cc40a81c51756 0x13c418890b040e 0x72e59b8832838b 0x20c448583f10389))) (q (q (w 0x249440a41c5809e 0x51c2d3808083b3 0xd4403c40818b6e 0xeec1de80f3044e) (w 0x23c425d8adc80f3 0x16fc41d84090832 0x107439740f3886a 0x1a404186ea828f)) (q (w 0x39405f81090efe 0x8fc14081250102 0xeac1ee408184fe 0x10b424382b9079e) (w 0x205429285b50102 0x13c3f5820714e6 0x20cc4b788090bae 0x1fac41587c501e6)))) (q (q (q (w 0x51e0a3881f009e 0x23c40e183e71109 0x185403285bd018e 0x16dc19c855905ae) (w 0x414057814e83b7 0x156c0f380e5149e 0x239c47e804d097a 0x4120edc5b703b6)) (q (w 0x3bc145828f0486 0x41a0edc5b703b6 0x6540448105047a 0x174420088fd009a) (w 0x1e4031846f11ce 0x4459185b70906 0x38c0a787ae809b 0x31c082860d015e))) (q (w 0x7fc077828b051e 0x2c8c008804d03f6 0x13c3f5881f03b6 0x16d43a485b70906) (w 0x46415896f1012 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,52),(2,32039744214494417124630546),(3,17114497145),(4,138554573168781),(5,66527433515093),(6,262469282558110257122470051844),(8,12806758908783245060153838128548792618797482271619317464793141),(9,1153060609002889445),(10,14631420108),(11,594278926082371301625245606023),(12,1080973868913197153),(13,77380661375804778315612350),(14,932341891500056721),(15,309518863434048459936100737077),(16,9798992004),(18,17114521721),(19,4169432588350818525189),(20,532378297340395715772730220597),(21,4169401049959086039079),(22,72846488526422876320506013),(23,4630945797),(24,11953940565911115702309),(25,139102516093015),(26,76473265985268962532229277),(28,3557138452),(29,1382810917752065132032530895726988833663197232),(31,262469282558110257122470076420),(32,57177960472612),(33,2576175538527343797782322415624245),(34,4161183751),(35,14610298712129802518532),(36,1013427578130604118),(37,166075409397415515089737482312093844684804),(39,14429388853),(41,4132548111252823908381),(43,37480611379035049373696020),(47,15034138720),(48,2072801),(54,1135033564162474081),(56,8412201745202163761205),(57,4685981958111477964817),(58,1144052858045317217),(63,4169401061504159490077),(64,5172608729973690341632344629420152),(66,3911178173518847582237),(67,87421711704209),(70,9335137987017481379997),(71,628947897750361596845895303334),(72,9445881521099398504638),(73,97317450653841),(74,140202094755926),(75,314474250737655754643588087836),(76,125352379121717),(77,117108592148510),(78,14610384314609596538926),(82,125358620573768),(83,37782769240634789804285988),(84,4686017986908496977993),(85,9445881516150320652447),(86,2576145826152864600228150277980164),(87,1466523),(88,116010960257179),(90,2271892350331526927583054273839112),(93,17114325164),(95,12483674284),(96,12819202207),(97,9335137995816191992004),(99,140204578291884),(101,218255138676740),(102,4612194982366663843887),(105,10256777031044682653702),(106,57181517570055),(107,38085074311363110877102110),(108,36874525164759746403885085),(109,9445881510652964200638),(114,12685000861),(116,77380661380308377741394079),(117,68177841971287),(118,16980091054),(119,12483698833),(121,314474553079791142537100075061),(122,3099323249499784232966),(123,9408979005953461108789),(124,1148550411634450633),(126,67076786659347),(127,140203907670193),(128,8080520676133156659345),(129,9445872513900344762542),(134,123709286219860),(135,122056462278810),(136,8389042221),(137,2555893129225997387241179591327774),(138,32040371606473048892735519),(139,2535600816102031415773830857531423),(140,1062975420436611236),(145,8191151593282797183118),(147,3911178147127145766918),(151,9445881515600564813983),(152,9408947495606255083677),(153,140204712960173),(154,139104597450926),(155,1139506373907947665),(156,77380587052828650168197173),(157,9445872510598185975953),(158,1139543211171373213),(159,2535563670042023171950323676889092),(160,123703179010133),(163,4868273528951528610042522666180630),(166,139104396026033),(168,309521583996830009556973559839),(169,563012081197588525),(170,1139543209628106938),(171,11544076420),(174,21762620274578221248356358),(177,4685981958111276752969),(178,314474553374970580061945397335),(179,4575346525265165926444),(181,11678310534),(184,132503030718621),(185,851267751284711564),(186,77380292445404361280184477),(188,105016045330589),(190,20771662167917445268007117058944327733),(193,1148550408748613791),(194,139104395829405),(196,46733271146525),(197,4612194982366663966756),(198,218258896773124),(199,1806001728584532012),(200,8275502924174410412610116238311432),(201,1139537163924963430),(203,9408924972111030304968),(204,8191210147224912896132),(205,1787975784867209222),(206,25994192756686942111965190),(207,68723436593172),(208,1148549312122667180),(210,4990044759104865223807285714092040),(212,69826572509278),(213,67798842475394741524407005097533120607),(214,1004420928095117408),(215,2576175538829649039663924150485036),(216,77380661335267431518019741),(217,454910296507981844),(218,9445818456958437679224),(219,77077913371533560258298015),(220,9003056068993060733060),(221,596755109204188830107010572408),(222,32040076422539074198929438),(223,1067456477390938266),(224,76775054650754259249250463),(226,4575333015565594173462),(228,1139536064412590180),(229,139646030503967),(230,62125964124191),(231,47834259382294),(232,3557064724),(233,170161290326080236102662014884418941124636),(234,1144038011014144085),(235,132504909750417),(236,126451890692118),(240,9408695248942783406141),(241,10256777048638680711186),(244,1139548160047677613),(246,1783483730447704081),(249,68723436593188),(258,6308945939),(261,1153060609204117661),(262,69823015378970),(270,572013784035156041),(271,20771641885507840989070829563410817052),(272,9076829475107804618769),(273,4990062091780815244786373967085576),(281,38387305766264018787516422),(283,314470926044023834573554679852),(284,37782842964543095861051410),(285,5792908198623673131061),(287,122056462278803),(288,6107619413),(290,75565944255605904046964895),(297,1085494519158989007),(298,463918595274096659),(301,110621398517234025747955790),(306,224851335888900),(310,69825498406943),(321,3468379745208492269596),(329,33854018585810625662386222),(330,508962288129450001),(334,40878446666603678975598469288791932976),(337,508963937799708679),(338,572025878663061551),(340,69827176570927),(341,110621398472192531379150926),(342,436900846203641888),(346,21104029996760115457125443911306281032),(353,572025879065714767),(361,314474553374961569013124636716),(366,1139528367697281054),(370,609136625549371947772553003141),(371,138552828133500),(373,9334953287748799856712),(378,572017632325853206),(383,508946893288800264),(384,5838979091),(386,9408758316380131139729),(388,10537353277),(389,986375740105818244),(390,9003042494414315921425),(391,8449153783441662746641),(392,314474552821496191459453943861),(394,968387732090118289),(399,57179772624966),(404,67102393467512543658410104),(408,17614096554156081640967661227186634756),(411,1139542655241158743),(416,9445881440825787473993),(420,4685981960860726591535),(421,138552760303688),(425,3837359656632313847816),(426,436896997912944662),(427,1148550411634589855),(435,2555863416549360472237094480494622),(437,436900846203306001),(438,4686036001855554265096),(439,11419241678048401636118102863660243590107810332709),(440,123314344715804304164331537),(446,16107044936),(447,17614380549984726189097014814050730028),(449,69827377405997),(450,67299590962999948925663343287913267276),(453,314474553374970577862586441781),(458,1013429776952729720),(461,1013432525396369528),(463,8560329651540451844118),(465,28412966872730374338822148),(467,1080987069898621072),(468,1071984270166769830),(475,14757823148216879308818),(476,38085074302351513441517590),(481,140202833338510),(499,47832715665439),(507,508963389251854343),(508,1393961290351249271869179603070685057858707484),(509,549493036447866899),(514,1139531116677685405),(519,15100477524),(531,3099219652964123844614),(532,9371959417022582866041),(547,16980517037),(556,140202833854672),(570,436896997912944672),(575,807168341448901064183173947460),(576,139652271947848),(579,1148540514217484408),(581,14905541237436584550453),(587,73753182904656193364574342),(588,5839167517),(589,116556622135393),(590,9003051565391755378821),(594,3099179117818564100100),(595,140203907473567),(605,572019280922140745),(608,20771662167918049804654354475398897710),(609,436900845800628241),(611,8322211925),(613,4169428079254102941764),(614,1139537163924217958),(618,314474552969110674245948112940),(619,1139533865389334624),(620,1139528367697264668),(621,779209056728317968),(632,6510272597),(640,69827377619015),(642,53332421566486),(643,3173222820734786846741),(646,2535603289866342241765889160101941),(649,37782842811411361070989316),(650,980486898678235533898521583674),(655,168797668373308219157782227323025587585030),(658,138552693162081),(659,1148557009375371469),(664,1144053407936053374),(670,34156176249234388490338350),(672,4685981958661636489263),(675,13503521126143398363182),(676,13503584176538181550126),(683,5313202778516258103325),(686,56631157776457),(688,1144046262788145326),(690,66527634972710),(694,3355697159),(697,172883715414952171707952031599181647167532),(700,122601385664534),(705,4612154448319139577909),(718,572025878663061566),(726,1022421581635739802),(746,604187283170015074506712358929),(748,66528037494869),(752,4464621033075992436809),(754,7268526128980571004936),(755,103909553512477),(758,551278538441917069414191875136854539206688),(759,140754468831420),(773,544997682687942703),(776,1153061708313116862),(785,508966138500735024),(790,213856219611140),(792,1153024870511427606),(793,218254266122244),(796,222652312633348),(799,2656412220204165152772),(800,53881573187643),(807,16846069956),(808,53836026009000789738041372813879246921),(811,3252503),(820,3318049),(821,3350817),(825,1769972931565568044),(827,1783483730447679532),(828,1769972933713313868),(829,1819512527466643500),(830,1842030525603495980),(831,33853833920188962826453008),(833,37782842955549641307177004),(834,302088200883787143912926838834),(837,37480611392548597035008028),(842,38085074311364760144543774),(846,3252549),(851,3252551),(854,1824016129241759820),(856,14647120165776485146642),(857,218259904036963),(858,224307217989731),(862,222108194734179),(864,4094124054),(869,3910970976596685635588),(870,73753182891143744007545028),(885,131951194325124),(894,62127306473489),(904,508967237542551600),(906,906210194089666828644727259214),(909,999912929481711761),(935,9113547359708362563741),(940,37480722248671019093557292),(946,37480722248663321169739820),(953,6778429460),(954,33854018585804027250196524),(955,1085495618804056136),(958,3910948459697859174406),(959,7600905330216708317304),(975,125357748330601),(977,119860593524856),(978,382851053202612229),(981,4026966036),(983,80273342496888),(1011,30226798351064124178899015),(1032,57177154953221),(1038,57177826041861),(1053,69827377741886),(1054,69827377741855),(1055,51682885672982),(1056,4612194980716322824245),(1058,463922444504735766),(1059,69827377766431),(1060,2576128480483359901457799293485060),(1065,4161183766),(1066,47832916992031),(1070,13489864788),(1071,9076883578784056991945),(1074,140204713083068),(1079,15100182600),(1081,6443155528),(1089,139104663568468),(1090,32039854985043497118449708),(1099,1139532766213980314),(1102,628941247698933843128195735697),(1106,1148550411634589886),(1109,37480611392548597034950684),(1110,4026966052),(1112,8560329651540653170750),(1113,4161183782),(1114,76473634987712128990503090),(1121,9003056068993060732965),(1123,508960089106333704),(1129,103364630290565),(1133,3557081110),(1135,103364764606611),(1136,7674638263315883761806),(1140,120409141010589),(1142,38387305743746020650663942),(1144,563017031214342189),(1147,32038784961280736659415046),(1151,572024230469492830),(1152,103365704130705),(1154,454910297112125460),(1157,139102583947384),(1159,60480119693382),(1160,69827377684511),(1161,69825901010975),(1170,6912647190),(1171,454903698095996936),(1174,126457259958377),(1177,572019281593229374),(1178,68723033915437),(1179,15053106172381041901644),(1184,802216581217963555740656402436),(1185,4685981958111478079561),(1188,4685981958109867147281),(1189,572013783632502857),(1191,1153054008510218415),(1197,1080973871395962929),(1202,69827377872958),(1204,131954818097257),(1205,1139543212379906212),(1207,563012082606768181),(1208,4169432588350818648072),(1209,32040334510299827558039556),(1211,468427692459982865),(1212,954849990944653375),(1213,69825498669118),(1214,15053052129185513554001),(1220,6913040437),(1230,57181517660230),(1233,5838880775),(1246,572024229194080315),(1249,1148550408748531871),(1250,486445941138825221),(1257,508963937866719277),(1263,508960089106333713),(1269,141295700902000),(1270,324297107731267590),(1275,572024229395554336),(1290,77078097884011393944461478),(1291,981902380337037398),(1294,6778486837),(1298,1153054008510218385),(1303,508962288800735305),(1306,463926292661215285),(1308,14942434715138039472204),(1309,14610393321811267543116),(1314,123159665344585),(1319,112712559599761),(1321,5152341178370925285346085134778534),(1324,8191282197671789592710),(1326,999919526551478429),(1331,508960090515644448),(1337,6912622614),(1351,1153061707238989983),(1352,508960090515300369),(1353,67076786634805),(1355,2292174755704934497666912871399430),(1359,9445881521099398504670),(1365,9445881514501254660255),(1367,1139548160517644476),(1373,68723033743380),(1376,4058752127208774099017),(1377,140204712829085),(1380,77380661380308926490812592),(1385,140754468757692),(1390,38387305887874955239481388),(1391,135806062338244),(1393,1842018980395655174),(1396,1459221260487139332),(1398,1153060608667312285),(1403,932349588282794129),(1406,14905446626656480772125),(1412,508960090515283985),(1413,311992928758700118952527511581),(1417,572025879535558743),(1420,1031444175731146949),(1426,15053106172380236595276),(1427,1783494179029688398),(1428,5838782483),(1431,69825095983126),(1432,3099179116718851145732),(1435,8523538463),(1438,1153054010859307213),(1444,314468810017979606455237853228),(1449,8523259951),(1454,4169459613798484222000),(1464,4686022496006420889679),(1471,633902378470199081579782070392),(1472,8523595835),(1480,468429893160902701),(1482,1026886689765105714),(1484,9076838537839242788999),(1486,6912720949),(1489,9445881521099197178046),(1501,69827377856572),(1513,68726724976693),(1516,572025879736934494),(1517,508967238012370989),(1521,5704687621),(1523,4685981958661636603942)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x2ec026c2851201 0x2a44386801100c7 0x1064292841d0e5e 0x51c3a484370812) (w 0x29cc40a80f31066 0x1fac2eb881f040e 0x20ac3e28473009e 0x105442e4011838a)) (q (w 0x460e2801100f3 0x10b421a83571065 0xd0c49a87748113 0x9c413582f507c2) (w 0x2e52071c2071076 0x38c4198107832e 0x29cc40a80890ac6 0x51e02787eb040e))) (q (q (w 0x81c53981071029 0x51c3a481cb009e 0x762083c04f0fd6 0x1fac21b87490112) (w 0x121c4524147809e 0x38c419827f01f2 0x13c3f581d90946 0x38e0a381070ac6)) (q (w 0xa1420081bf0e5d 0x24454f841d0176 0x2b242be87a30ba2 0x187c2a680ff01f2) (w 0x7643bb8b371066 0x41c174804f0fd6 0x71400880e30e92 0x1fac21a8b088023)))) (q (q (q (w 0x9143d14091809e 0x17c40f4852d017e 0x120c25e859f0b4a 0x3b42b083a909ea) (w 0x5c44e8af702d6 0x1fac26388311106 0xa3c09d40bb8382 0x220c23980bb0516)) (q (w 0x250c40a84c71062 0x1f1441587eb1066 0x14bc27a808e8177 0x40c2f78ad30b3e) (w 0xa14143801702d6 0x2ec13d82890182 0x11cc39780910e1a 0x220c00880cf0e92))) (q (q (w 0x250c40a84c71062 0x20ac02787eb1066 0x2ba437e40178f8a 0x8e011862d0d36) (w 0x1be296852f00dd 0x1bc55785e50c9d 0x17414a88090046 0x131c06880c90e1a)) (q (w 0x4408487c509ca 0x13c48582630fd6 0x227409b408f9062 0x4dc13d889c8123) (w 0x5c04780938126 0x44067874908e6 0x20ac02788310fd6 0x4cc5bf812e802f))))) (q (q (q (q (w 0x214404408f8c36 0x5c561872f011e 0x1d2440f882b09ca 0x20c44858011019e) (w 0x5e3e2804f0fd6 0x80c512889d01d9 0x23c22380c0811f 0x2ee2ae8814811f)) (q (w 0x10d4261808f0e19 0x11cc3f587c51066 0x20c4485813d0e5e 0x2ac09a40e3809e) (w 0x18940718527090e 0x440678749002e 0x131c41888831216 0x242c1f8804f0fd6))) (q (q (w 0x277a00bc04f1062 0x130c3e240ab87b2 0x3942ad8ba281c7 0x193c0048109051a) (w 0x20424382b90d9a 0x120c2da827f009e 0x1cbc2ae88150013 0x22c1d380ab01c6)) (q (w 0x11cc2eb80cf0e92 0x20ac4b788090f8a 0x5ca055c04f0fd6 0x1cbc1828a4f00ce) (w 0x9fc055870d083a 0x13c3f580cf0e92 0x20ac07988330936 0x1f1400b8011103e)))) (q (q (q (w 0x164a055c04f0fd6 0x81c17c83d70fce 0x102402e8a1d0b7e 0xa4c58940e386ee) (w 0x158c19c860304e2 0x16fc02787eb086a 0xaf456f82e481db 0xc2c58c40f38b6a)) (q (w 0x120c2da80f30372 0x137c40480ed01f3 0x1d2420c80e3097e 0x1cbc204808b019e) (w 0x205427887d9083a 0x1f1441984350aba 0x472071c04f0fd6 0x8458c807701c2))) (q (q (w 0x1d2407680f30372 0x13c43ec85b5019e 0x120c02787eb1066 0x302076c81509d2) (w 0x3b404c404d809a 0x10743978087009a 0x33c3a484090832 0x20cc10e80e30e1a)) (q (w 0x13602787eb0f8a 0x205429b84d3121d 0x10b404483d90c22 0x33c3a4827f0c3e) (w 0x262043c04f0fd6 0x21c05d804f032e 0x13c3f587c5009a 0x4600b80110156)))))) (q (q (q (q (q (w 0x460088079002d 0x3245c08005042d 0xd543564017840e 0x13657e841b0816) (w 0x4da043c9d30d15 0x20c028870d02d2 0xccc37587a30dfa 0xb141e7829b006e)) (q (w 0x4241ee83e10756 0x13439788e911be 0x10d40088247103e 0x2d4c59b87490fb2) (w 0x220c4158943102a 0x1fac3e284f11062 0x6ba01bc833009e 0xdc125824f0976))) (q (q (w 0x1fac4198011103e 0xde3e2882b009e 0xdd421a80fb08f1 0x234c011870c809b) (w 0x1740fb82fe8047 0xa5438640518e1a 0x91c3e288d30046 0x16f44de40238022)) (q (w 0x1bc0288aaf1156 0x10d438682951012 0x34441880230212 0x13439780370192) (w 0x91c40f882b16a6 0x1f1427887d90022 0x24c419804f0fd6 0x1d24008804d0e5e)))) (q (q (q (w 0x20cc4158473166e 0x20c402787eb0f8a 0x6bc29f8b128047 0x20ac011824b049e) (w 0x1fac4198011103e 0x3044a74023809e 0x23a01bc447026a 0x4f43978557009e)) (q (w 0x13c43ec84350c4a 0x11cc59b87490f8a 0x8c02787eb1066 0x1e8c03581988047) (w 0x2b7419c846d0efe 0x424419881f04ce 0x10d420484191076 0x94439788e9049e))) (q (q (w 0x11cc59b8749048e 0x13602787eb1066 0x20c2028c0c10331 0x8e0088023009a) (w 0x1fac263888310c9 0x20c40278011048e 0x234c194404d8046 0x2040ec406b847e)) (q (w 0x4402682510e5e 0x1be027842d0046 0xf644ef806b0e19 0x1f14123842d00de) (w 0x944397804f0fd6 0x9fc4158011009a 0x24404406b8046 0x293c38683a7052a))))) (q (q (q (q (w 0x13c0408525090e 0x8c3e2824708e6 0x134128872f0bae 0x1fac05d882b0022) (w 0x2603587c5009e 0x1d2421b8a911055 0x1ae02787eb0012 0x221430a81c3018d)) (q (w 0x1be2db83390ab2 0x174407381a10c29 0x16dc40f806f0f46 0x19e436f871480df) (w 0x1bc20087a30672 0x18c082810900ca 0x102420c85df149e 0x20542fa8247103e))) (q (q (w 0x33c422806b0e1a 0x8c0048749086e 0x944397824f0496 0x13c3f58011009a) (w 0x20ac3e284e506ea 0x60c3a781308013 0x10b421b874904fe 0x270c07f80ba80cb)) (q (w 0x205407f863080d7 0x1ac3a480cf124a 0x2430f820700ca 0x8c02682510e5e) (w 0x91c02787eb0f8a 0x242c1f880098022 0x22008c04f1062 0x270a004c01100f2)))) (q (q (q (w 0x384087401182e2 0x1fec24c840e8047 0x13602787eb0012 0xeb42df84bb0a19) (w 0x207c21681631082 0x1432032c0611062 0x1ae0fb84bb1292 0x37c05f807b0e1a)) (q (w 0x1d242df8121024a 0x13c3f583ad1222 0x184418881f1082 0x1be41580090ff6) (w 0x1fac00480650ff5 0x1a40844065809e 0x1bc06e825f0f5e 0x1fac48887490242))) (q (q (w 0x1940308831009e 0x1a641580090ff6 0xeb442085bf00d5 0x1ac480870c80d7) (w 0x207c03482850182 0x18441889110e92 0x1fac41580090ff6 0x136a034c7d9009e)) (q (w 0x97c3bf808300d6 0x1a4032800f00a2 0x13439783ef0fb2 0x24443a487c5103e) (w 0x243fd80611062 0x20cc02787eb1056 0x241f787fa801f 0x3941b0877e809b))))))) (q (q (q (q (q (q (w 0xf0c547812f1556 0x146310845d04fe 0x1962db85590445 0xcbc08482850361) (w 0x15e43108459074a 0x1740fb837900ca 0x205424184e50116 0x1443a480cf14e6)) (q (w 0x81c00784230e5e 0x210440480090ff6 0x1343ec84c70f8a 0x196415804f0fd6) (w 0x19c527828b013d 0x18c06d801b072a 0x205431080650e1a 0x1443a480cf14e6))) (q (q (w 0x3c26384230e5e 0x1f6400487fb040e 0x3e02787eb009a 0x6e1cd80230f45) (w 0x148c2c085370c0d 0x8e00487fb0726 0x10b42df826b172a 0x1fac2638629167a)) (q (w 0x81c00487fb009e 0x89425f817e80a3 0xe4c29180230b0a 0x2022011c0090ff6) (w 0x1440f68023124e 0x20fc0c6805d0b7e 0x131c3148b3d085a 0x1fac1d687a5103e)))) (q (q (q (w 0x8e00487fb009e 0x91c184811b0521 0x5c400d8b3d0046 0x131c211872f036a) (w 0x1fec02787eb0c52 0x75c38640238012 0x18a40da80230036 0x243fd84230e5e)) (q (w 0x75402787eb098e 0x1fec3e2800f1066 0x1fac02687d90012 0x129c0dd401b809e) (w 0x144a011c45d04fe 0x20240a581b3016e 0x207c5398815032e 0x1f143d284c7001e))) (q (q (w 0x1343ec83ad040e 0x14600d804f0fd6 0x14406780230e91 0x131c211872f001e) (w 0x13c3f5804d0fb2 0xfcc00d80090ff6 0x86a004c0090ff6 0xd22007c21711ee)) (q (w 0x250200dc75903de 0x230c10b40238d3a 0x1ab2026c58f08fa 0x19ec20c840916e2) (w 0x13e2df824b0a16 0x17fa028c1ab17b1 0x11fa031c53f0872 0xa438f4065864a))))) (q (q (q (q (w 0xa43ee40698012 0xa43eb406b8012 0x142c018406f8012 0x19ec260847f03e6) (w 0x10d420a869d0d4e 0x299c51d8a390862 0xc62df83750832 0x1c8203cc4cd102d)) (q (w 0x22b2040c7310066 0x73c1ef83b907f2 0x107409f821f0192 0x81c08b80270c16) (w 0x20e004837502a6 0x2212044c0611045 0x1843f6401b8036 0xebc1518adc8117))) (q (q (w 0x3f42c9884903c6 0x67c04e86570d66 0x16fc47887ab03a2 0x210420f8b53040e) (w 0x23e0048be302a2 0x7440cf821f06dd 0x2d4c25d81111576 0x2cbc34240938012)) (q (w 0x52405683b50192 0x81c5dd88ad0a22 0x8540e940998b7e 0x26204fc00904a2) (w 0x12ec049809f12de 0x25604a87ee8127 0x1f743ff80290fdd 0x1f8a04cc009000e)))) (q (q (q (w 0x1fb204fc819004a 0x1f42055c835004a 0x1c2056c0090052 0x1f6a038c4f909fa) (w 0x135205dc0090052 0x27dc12d85470862 0xaaa05fc5bf0832 0x31e35883b70606)) (q (w 0x36e27d8b130fe9 0x3763ef80250ffd 0x1ab205ac9730169 0x106c2058a39055a) (w 0x140414f838481c7 0xddc2df835305f6 0x39e1e982f281cb 0x7cc1148045084d))) (q (q (w 0x1352076c20704d6 0xb3418f82c305a6 0x3ce00484cf1296 0x2fc096805d01c9) (w 0x19cc33d86630dbe 0x7cc20e8b53108e 0x39600484e70296 0x10e00484e70085)) (q (w 0x3ee10482490431 0x1f32045c08b0fbd 0x1843ff40fd821a 0x2ae055808b004a) (w 0x3fe00480290f69 0x7bc2a083730075 0xee29c84d1012e 0x25e3db84c70f69)))))) (q (q (q (q (q (w 0x14c2075c0eb0fc9 0x1843dc4103800e 0x22604487f480c3 0x22c0a080330219) (w 0xbac3db408b89ae 0x241a58006820f 0x1ccc01287208213 0x242648050821f)) (q (w 0x46e20c893680a3 0x13a08ec38b0011 0x23c4271896f019a 0x462027c5bf0012) (w 0x7cc5e981430a12 0x6040af863e8233 0x8dc154837e8243 0x24142c48a2f075e))) (q (q (w 0xa8405e803901f6 0x85c2138218825f 0x20409b87028263 0x34409841338012) (w 0x16417d40d1840e 0x1894009405986ee 0x34412a80f4826b 0x35600484cf01aa)) (q (w 0x1c8a071c12b01c5 0x92406c412b87d6 0x49c06288ed0b8e 0x81c139856d0452) (w 0x1fcc489873e81b3 0x202a06ec00901ba 0x2e7209dc8171312 0x24056802912f2)))) (q (q (q (w 0xfac06e83e907da 0x2b43f940dd87a2 0xfb405d87fc828f 0x8a05dc3e907d6) (w 0x23b433b803f05a2 0x22b405980b9028a 0xa4403482470f56 0x99c135814d011a)) (q (w 0x2e744c487d30f9e 0x3fc0568029124a 0x245a983ed07a2 0x179c09540238c4a) (w 0x99c0a6808d0522 0x1f3451a8b9d0fe2 0x189401188730fe6 0x3741f583e90176))) (q (q (w 0xfa4035402387a2 0xfb41e880230156 0x46a011c009004a 0x2a402187d30cfa) (w 0xfb407f80ad0052 0x2a65a980090222 0x2b62808543121d 0x1fcc5ce826b0d06)) (q (w 0xfa405487cd0fea 0x4442b18b5307d6 0xfa404c40238046 0xf44011809987d6) (w 0x19f40c8402387da 0xe407d816f02da 0x1144bd819d0efa 0xe65a989331166))))) (q (q (q (q (w 0x11f403b80a1092d 0x342d881250a12 0x17842568bdb0e02 0xdd401387cf085a) (w 0x2f9c29c807307ee 0xf4403780ff0052 0x15944c4892507da 0x245ce826702c2)) (q (w 0x4ac21081bc801b 0xb24382807b026e 0x10b4487830d024a 0x1fc45f385390b62) (w 0x3443980fd0ff2 0x2e744c4856504ce 0xfac00483d102c2 0x3605d810b07d2))) (q (q (w 0xfa41f583ed028d 0x2a40d588fe80e7 0x44433e85bf0916 0x9ac00481610aca) (w 0x1f3203bcb53173a 0x44405680770d06 0x2e74006856504d6 0xfa406e807302c2)) (q (w 0x8c2798b5307d6 0xf4404c83ed0012 0x147c098400d87da 0x9b402b8853018a) (w 0x364139856d108e 0x1f3a011cb53040e 0x614009806900a6 0x1f4c00685630c4a)))) (q (q (q (w 0xfa400483ed0052 0x56457684bc80d3 0xb842a788b30a52 0x23400a82670182) (w 0x1f3c029871f080a 0x1bc31280690026 0x8c39d800d0b76 0xa4012806b0fa6)) (q (w 0x1a61f4800907da 0x98c1f6852d0069 0x1be2028035802a 0x9ac36080450949) (w 0x2d4c50e8773010e 0x23840ac8a5280e7 0x9ec06081231166 0x119c18a807d04ce))) (q (q (w 0x120c110806f0e02 0x16ec38f80730f9e 0x1f4c011873b001a 0x9c1ba856300d6) (w 0x3fc01487db00d2 0x2401283ed07d2 0x14f4032876480df 0x14542f08bdb0d4e)) (q (w 0x9ac21c84310bfa 0xdd4037803900fe 0x128c1e887db00d2 0x8c5a980ff001a) (w 0xfa403580290fa6 0x196004802507da 0x4b40018ae912ed 0x1b7c2c980bf018e)))))))) (q (q (q (q (q (q (q (w 0x63c34e86b30cd2 0x39433b867b0ce6 0x3425183d10086 0x8c5a980ff040e) (w 0x16fc08880290fa6 0xfa40358065083a 0xe004802507da 0xc4096866b0235)) (q (w 0xdd403187cf061e 0x16fc20e8003009e 0x1f4c01180650222 0x1ac07f802916a6) (w 0x128c004802507da 0x1ff2001c3e9001a 0x4d43f8402987d6 0x4e2032c3eb0ff2))) (q (q (w 0x18403287f90c4a 0x3400483ed07d6 0xc07e80290006 0x14fc28a402987d2) (w 0x2e0430186050b8a 0x110c16d8a9680cb 0x99435480650896 0x15b442980c50196)) (q (w 0xfac439873f04e6 0x81c00684a30052 0xfa407e8be30156 0x241e880030112) (w 0x1bf4033870480cb 0xd43f882a10476 0xfb403083eb002a 0x304091801c806b)))) (q (q (q (w 0x1fc200ec71b00fa 0x1c1418686fd0542 0x119c1f2859b003a 0x16ec202803505c2) (w 0x1941f480fd001a 0x2ec03083eb0052 0x225a00ec00307da 0xefc23088b5015e)) (q (w 0x16241d78572806b 0x1d9424f829b079a 0x19e2d8831b0a5a 0xf9413b80b1023d) (w 0x54170871b00fa 0x1c1401a8067035a 0x120c2d882210286 0x1fc4126824903a2))) (q (q (w 0x1c8c0978189017a 0x2ec1f58061003a 0x2d4c04480650052 0xfb41e880ab01fa) (w 0xfa400685bb0012 0x32c593401d8006 0x9cc41e88530896 0x1f343fa873f17c6)) (q (w 0xc00e83eb0ffe 0xa6004802507d2 0xa8c54983af15b9 0x122c33b86390d66) (w 0x1f3201ac0b704d6 0xd1c0de406187d6 0x1c12032c83b12ca 0x2c92033c05d03ae))))) (q (q (q (q (w 0x9ac33e806706da 0x4441e8831b00ca 0x1fe41f687b90fea 0x1ffc5a984230e46) (w 0x2962033c009004a 0x2e6406081790202 0x541df80e114ba 0x29a034c1ad0b76)) (q (w 0x1a412987f10296 0x1ee43fc872300ce 0x184211810b07da 0x341f480030052) (w 0x192033c3eb003a 0x2f8c20f808f006a 0x1ee45a985bf023a 0xfb41e887ff0fea))) (q (q (w 0x19c030810b0946 0xc00e81110052 0x24012800d07d2 0x10543dc400387d6) (w 0x1e7c09a87c707d6 0xfa43da8969125a 0x2400184e707da 0x1cf4019874a8007)) (q (w 0x722006c0030012 0x2409d80791312 0xc0db401d8006 0x3ac1e28022804b) (w 0x147a014c0090006 0x1445681d1001e 0x10dc1378035840a 0xc075885507ce)))) (q (q (q (w 0x1fba030c2070012 0x1843f6806581ee 0x24001856d0052 0xd2014c207078a) (w 0x3ac4d184351702 0x2d4c10380090006 0x18941238036806b 0x19ec07180b4806f)) (q (w 0x24945ce803f04d6 0x50c0a2896b00f2 0x1eac45680b30172 0x7241f887b7006e) (w 0x1fa409e872100a6 0x2d4c014800d01d6 0xf1401a87ed0b66 0x24201bc0030012))) (q (q (w 0x4cc38180ef04f6 0x72408285d501be 0x11cc040807304c6 0xdd42b185b30bea) (w 0xfc401b87b7004e 0x341e280350fda 0x2400180eb0052 0x1540bb877c807f)) (q (w 0x14f400d832512e2 0x17f438885e117b6 0x1fc13584390862 0x1edc1ba803f0072) (w 0x2d4c01a803707e2 0x2400180eb078a 0x10b4074401b8052 0x91c12f80790506)))))) (q (q (q (q (q (w 0x20b408480110682 0xa400683c513d6 0x2043f6801b106a 0x231a01bc0090006) (w 0x1ad40b7864107ae 0x2cc413281d10ee6 0x2e7445988530602 0xc0758367010e)) (q (w 0x182c01382071346 0x69201cc00906ea 0x1e42418b5d0b6e 0x236c405816d02de) (w 0x34450e88ad01aa 0xfc43e383750072 0xc3f683c5006e 0xa400d88350012))) (q (q (w 0xd040128078806f 0x1fb400489eb105a 0x12012c8350006 0x1658582490602) (w 0x22cc2a4816d0e21 0x241ba860b173a 0x267414d804c8073 0x128c16684cb09e6)) (q (w 0xc94073403f8ac6 0xfc35e87150b26 0x18e4370803902ce 0x143d580b30c66) (w 0x182c219842f0662 0x16d4012837500fe 0x202c1a581450292 0xdc042812707e2)))) (q (q (q (w 0x81c07587ed1346 0x2400d8029001a 0xcc03240058006 0x24001801b000a) (w 0x361f7805e800b 0x1942002c003000a 0x2742ef88850d3a 0xabc14e401b8496)) (q (w 0x11c0ac816d0d3a 0x6c456813111b6 0xdd401384190812 0xfc424187b7039a) (w 0x81c2b683c50fc2 0x44408a809f0b6e 0x2442387ef0fca 0xac46d401b8006))) (q (q (w 0x32c3db817d0c46 0x10244e28323110a 0x7cc04e85dd07e2 0x1dcc28580cd0316) (w 0x1f94088814b143a 0x107400d40258006 0xc4238095004a 0x961b6811a8037)) (q (w 0x17409684190bd9 0x19ec33e8669004a 0xc2012c41d0086 0x19f43348051025a) (w 0x67a013c41d0cf6 0x444012402981da 0xc3c013402596a6 0x13c03183750fc2))))) (q (q (q (q (w 0xa41f887b7004a 0xf145a9841d0b7e 0x6c3f280090222 0x11409840258006) (w 0xc12013c20710a6 0x9c06b81190572 0x16d4186870303c2 0x1cf43f28111078a)) (q (w 0x2541f887b70fde 0xae004810f0006 0xee4022865701a5 0x28743b98113013a) (w 0x182c20e802b0fc2 0x9fc1f887b706ea 0x1cf401287ef012a 0x81c00187e50036))) (q (q (w 0xc4200dc0090222 0x89428283e10a02 0x19dc11c86331022 0x10d406d8029040a) (w 0x4445a9841d0b3a 0x9610389a308e6 0x19fc442812906d5 0x1b2c11c881d0832)) (q (w 0x9bc46d8505040a 0x33c1f38437022e 0xae004811110aa 0x44492824701a1) (w 0x65c39c871d0f7a 0x2941e2800307e2 0x16dc50a40118902 0xc63a687390e86)))) (q (q (q (w 0x11f401889c30901 0x20740ac849303d6 0x1a540c688b3005e 0x104123809d0772) (w 0x52c4c48a1d0ee6 0x9408882070022 0x10741e2801b0056 0x16433f401186fa)) (q (w 0x63411c802f103a 0x92c04e83b90192 0x7a018c111040e 0x141406b84330832) (w 0xc406880270506 0x7e01580250222 0x4b420c8475126d 0x71c330817f00ba))) (q (q (w 0x22cc0a482650c5a 0x7c0ad80411652 0x7e01582071346 0x52c50e80410061) (w 0x107400f4031840e 0xac01280110062 0x782008c3c50036 0x1c743e4895b04fe)) (q (w 0x32411c881d07e2 0x81c04e83b9031a 0x20c04d85630222 0x6c01580250022) (w 0x1064342401f878a 0x35c1da84330b86 0x3d414189250a0a 0x44400f80d1004e))))))) (q (q (q (q (q (q (w 0xac01282071346 0x57200fc3c50036 0x1040bf837b1652 0x268c0f7860b02b6) (w 0x27b2013c009040e 0x1dcc0c581130602 0x9c20e801f0296 0x268c01580110106)) (q (w 0xf1400d8025040e 0x2b040cb880e8023 0x1c41f887bf0032 0x4427d84fd104e) (w 0xf14001801b004a 0xbec1b8867e8023 0xbc02d881d06da 0x164c11c813f0766))) (q (q (w 0x19dc33e86b307f6 0x16fc5a982070052 0x3200cc11101e6 0x1600280030022) (w 0x1b2c0e48b911159 0x3142c3801311da 0x214c30186250326 0x1fa45f18b9d1166)) (q (w 0x8c139826d087a 0x17c103856d166e 0xc173853101d6 0x460048005000e) (w 0x91c13181890e41 0x1e45ce82670522 0x24312814d0026 0x4e00187cb05ce)))) (q (q (q (w 0x1edc50b85ad10bd 0x4e410580df0e9e 0x614312817502aa 0x91c28384d904ce) (w 0x72450e8773082e 0x1f2c3f48013003a 0xc17382dd0012 0x2c01a401b800a)) (q (w 0xb9c29880110036 0xc002805f000e 0x10543e540118012 0x1402f80110037) (w 0x943ee401d8006 0x17c008801d0016 0x240018005000e 0x11cc04582e68023))) (q (q (w 0xc00480050022 0x140248010803b 0x83200fc0030012 0x49c05988ed01e2) (w 0x21bc00c8abb04a2 0x2c3e982071346 0x740038429003e 0x2400280030022)) (q (w 0x96c02d836c8033 0x2400585bf0746 0x2d2414f85828047 0x19cc36f886f0046) (w 0x26243b9805303e6 0x268c3e980190296 0x74088801f0016 0x1c008842916a6))))) (q (q (q (q (w 0x240018005040e 0x25f44e988ac8017 0x28c57188ed0d96 0x22cc429897b00ae) (w 0x15b413980d904da 0x1f9402f800b040e 0x1fbc5a987cb17c6 0x240018005000e)) (q (w 0xdec090817a8023 0x22ac3458087034e 0x237c01040198016 0x50c476849d007a) (w 0x64c05b8019115a 0x2c5c081a900ae 0x1f2c5f187e500be 0x2400387ef16a6))) (q (q (w 0x1edc2d8801105ba 0xc17384d904c6 0x2dc00c401d800a 0x2f8c3f2805f00ae) (w 0x1c3f78b530f96 0x7e0048003000a 0xec02284130095 0x7c0c3826b0b8e)) (q (w 0x2f8c3f2800b040e 0x7421884390f96 0x1c3f782e70392 0xc02f8009000a) (w 0x5142098adc803f 0x7c3d588ad0a0e 0x17c00e84390862 0x1c3f787cb0fca)))) (q (q (q (w 0xc17381c90022 0x17a00ec009000a 0xc00287cb082e 0xc522801c803f) (w 0x6200ec01f000a 0x141c135808706ea 0x7450e8773016e 0x17c0058011003e)) (q (w 0x2d4c3e58be30fca 0xc00280070fde 0x17c3e584150012 0xd2008c003000a) (w 0x442ec87dd004a 0xc002800700be 0x124008c00b0012 0x660048003000a))) (q (q (w 0x24c3da83f30021 0x1f4c08681650a72 0x11cc21480190bb2 0x14003800b0022) (w 0x52002c0030012 0x41a005c8e9149e 0x14273800307e2 0x1eda008c3c50012)) (q (w 0x14273800307e2 0x211c1a540198012 0x2400284e70022 0xce400580f8803b) (w 0xa41418775048e 0x138c25f80030222 0x2c4c49683c509a2 0x7404d8435054a)))))) (q (q (q (q (w 0xd2c00c841d0e3a 0x1427383f10022 0x65c240400b8012 0xfc44b4892d0016) (w 0x2400284e70006 0x2c1f8879e8017 0xc0068009000a 0x138c00987e88017)) (q (w 0x24001800b000a 0x3c0d1868a801b 0x8cc15b8157002e 0x25ac1028b81073e) (w 0x10d445889a30186 0x12fc5a9800d066e 0x134403c80eb09c6 0x2c1738103000a))) (q (q (w 0x3610380090006 0xc00683f300bd 0x14268806c801b 0x3e004800b0bae) (w 0x46001800b0035 0x54291838f0059 0x1cec38f810501c2 0x5c19c819b048e)) (q (w 0xe7c3ba82390cee 0x268c1be82051702 0x107421a8b13040e 0x36c488838316a6) (w 0x134427184e7097e 0x240058473000a 0x1d40068011001e 0x175c004800b000e)))) (q (q (w 0x504437400d801a 0xc006805f0092 0x24005800509ce 0x107c15a805e801b) (w 0x1f241d681410482 0x25c3db87b50f7e 0x1c00284d109ce 0x1e00180090016)) (q (w 0x504173841500bd 0x343e781c90fc2 0x24005800509ba 0x80070006) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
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
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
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
  have u110 := (R u46 Z2329 46)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4141,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u96 Z1223 96),(R u101 Z2317 101),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z343,Z1595,(R Z2511 u33 33),Z3547⟩,⟨(R (R Z718 u74 74) u80 80),(R u37 Z1875 37),(R u101 (R u85 Z2736 85) 101),Z3907⟩,⟨(R (R (R u20 Z1015 20) u28 28) u148 148),Z2035,Z2909,Z4016⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4157 u124 124),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u27 Z1353 27),(R u46 Z2347 46),(R u96 Z3300 96)⟩,⟨Z406,Z1726,Z2593,Z3639⟩,⟨(R (R Z773 u75 75) u80 80),(R u37 Z1908 37),Z2790,Z3951⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2058,(R u121 Z2936 121),Z4084⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1490 85),Z2395,Z3352⟩,⟨(R Z480 u12 12),Z1761,Z2648,Z3746⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1969 37),Z2815,Z3973⟩,⟨Z1128,(R u121 Z2106 121),(R u57 Z3111 57),Z4109⟩⟩,⟨⟨(R Z272 u5 5),(R u96 Z1541 96),Z2421,Z3469⟩,⟨Z648,Z1808,Z2664,Z3821⟩,⟨(R u27 (R u20 Z945 20) 27),(R u101 Z2000 101),Z2856,Z3999⟩,⟨(R u85 Z1168 85),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3180 u58 58) u64 64) u190 190),Z4125⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4145 u124 124),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u57 Z1242 57),(R u46 Z2332 46),Z3257⟩,⟨(R Z352 u69 69),(R u96 (R u92 Z1639 92) 96),Z2548,Z3601⟩,⟨(R (R (R Z723 u74 74) u80 80) u110 110),(R u101 Z1890 101),Z2753,Z3913⟩,⟨(R u21 Z1049 21),Z2045,(R u57 Z2924 57),(R Z4040 u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4161,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u46 Z2353 46),(R u96 Z3310 96)⟩,⟨(R u1 Z417 1),Z1732,Z2613,Z3651⟩,⟨Z786,(R u46 (R u37 Z1914 37) 46),Z2794,Z3955⟩,⟨(R u21 Z1080 21),Z2063,(R u121 Z2940 121),Z4093⟩⟩,⟨⟨(R u1 Z104 1),Z1506,Z2401,Z3385⟩,⟨(R u27 Z528 27),Z1771,Z2652,Z3757⟩,⟨(R u20 Z897 20),(R u37 Z1973 37),Z2830,(R Z3978 u124 124)⟩,⟨(R u21 Z1133 21),(R u46 Z2124 46),Z3129,Z4113⟩⟩,⟨⟨Z290,(R u27 Z1565 27),Z2427,Z3473⟩,⟨Z660,Z1818,Z2674,Z3854⟩,⟨Z981,Z2019,(R (R Z2880 u64 64) u184 184),Z4004⟩,⟨Z1180,(R u108 (R u76 Z2253 76) 108),(R Z3205 u110 110),Z4129⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4149,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1282 u90 90) u91 91),(R u46 Z2339 46),Z3261⟩,⟨(R Z377 u136 136),(R u96 (R Z1656 u80 80) 96),(R (R Z2563 u58 58) u178 178),Z3606⟩,⟨Z731,(R u101 Z1895 101),Z2767,Z3917⟩,⟨(R u85 Z1061 85),Z2050,(R u57 Z2928 57),(R Z4044 u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4165 u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1449 21),Z2385,Z3319⟩,⟨(R u65 Z450 65),Z1750,(R (R Z2619 u59 59) u179 179),Z3666⟩,⟨Z830,(R u101 Z1937 101),Z2802,Z3959⟩,⟨(R u21 Z1085 21),(R u57 Z2074 57),(R u121 Z2977 121),Z4100⟩⟩,⟨⟨(R (R Z139 u68 68) u75 75),Z1519,Z2411,Z3420⟩,⟨(R u27 Z532 27),Z1775,(R u20 Z2656 20),Z3773⟩,⟨Z903,(R u101 Z1986 101),Z2839,(R Z3984 u90 90)⟩,⟨(R u21 Z1143 21),Z2170,(R u121 Z3143 121),Z4117⟩⟩,⟨⟨(R Z298 u69 69),(R u27 Z1571 27),Z2432,Z3496⟩,⟨(R u46 Z678 46),Z1831,(R (R Z2697 u84 84) u124 124),Z3871⟩,⟨(R u20 Z993 20),Z2024,(R (R Z2885 u64 64) u184 184),Z4008⟩,⟨Z1192,(R u108 (R u76 Z2264 76) 108),(R Z3209 u110 110),Z4133⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4153,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u46 Z2343 46),Z3293⟩,⟨(R Z402 u68 68),(R u101 (R u65 Z1704 65) 101),Z2589,Z3613⟩,⟨Z765,(R u101 (R Z1904 u69 69) 101),Z2771,(R Z3944 u90 90)⟩,⟨(R u85 Z1066 85),Z2054,(R u121 Z2932 121),(R Z4048 u90 90)⟩⟩,⟨⟨(R u65 Z71 65),(R Z1470 u157 157),Z2390,Z3325⟩,⟨Z476,Z1755,Z2644,Z3696⟩,⟨(R u21 (R u1 Z849 1) 21),Z1958,Z2811,Z3969⟩,⟨(R u85 Z1109 85),(R u121 Z2093 121),(R u121 Z3037 121),Z4105⟩⟩,⟨⟨Z154,(R u96 Z1529 96),Z2416,Z3427⟩,⟨Z621,(R Z1788 u33 33),(R u20 Z2660 20),Z3814⟩,⟨Z936,(R u101 Z1996 101),Z2849,Z3995⟩,⟨(R u85 Z1158 85),Z2188,(R u46 Z3166 46),(R Z4121 u124 124)⟩⟩,⟨⟨Z333,(R u96 Z1583 96),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3522⟩,⟨(R u46 Z686 46),(R (R Z1843 u44 44) u164 164),(R u37 (R u21 Z2710 21) 37),Z3899⟩,⟨(R u20 Z1002 20),Z2030,Z2898,(R Z4012 u124 124)⟩,⟨(R Z1206 u32 32),(R u46 (R u37 Z2278 37) 46),Z3226,Z4137⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4142,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u96 Z1228 96),(R u101 Z2320 101),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z344,Z1599,(R u121 Z2516 121),Z3548⟩,⟨(R (R (R Z719 u74 74) u80 80) u110 110),(R u37 Z1879 37),(R u101 (R u85 Z2742 85) 101),Z3908⟩,⟨(R u21 Z1044 21),Z2042,Z2910,(R Z4037 u90 90)⟩⟩,⟨⟨⟨Z35,Z4158,Z35,Z35⟩,(R u27 Z1355 27),(R u46 Z2348 46),Z3304⟩,⟨(R u1 Z408 1),Z1727,Z2594,Z3641⟩,⟨(R Z774 u80 80),(R u46 (R u37 Z1910 37) 46),Z2791,Z3952⟩,⟨Z1076,Z2059,(R u121 Z2937 121),Z4086⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1493 85),Z2398,Z3372⟩,⟨(R Z481 u12 12),Z1762,Z2649,Z3749⟩,⟨Z883,(R u37 Z1970 37),Z2823,Z3974⟩,⟨Z1129,(R u121 Z2109 121),(R u57 Z3112 57),Z4110⟩⟩,⟨⟨Z284,(R u96 Z1542 96),Z2424,Z3470⟩,⟨Z650,Z1811,(R u20 Z2665 20),Z3823⟩,⟨(R u20 Z946 20),Z2011,Z2859,Z4000⟩,⟨(R u85 Z1169 85),(R u108 Z2202 108),Z3186,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4146,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u57 Z1245 57),(R u46 Z2333 46),Z3258⟩,⟨Z353,(R u96 (R u92 Z1643 92) 96),Z2551,Z3602⟩,⟨Z724,(R u101 Z1891 101),Z2764,Z3914⟩,⟨(R u21 Z1050 21),Z2046,(R u57 Z2925 57),(R Z4041 u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4162 u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u46 Z2354 46),(R Z3311 u124 124)⟩,⟨(R u1 Z421 1),(R Z1734 u33 33),(R (R Z2615 u59 59) u179 179),Z3661⟩,⟨Z792,(R u101 Z1932 101),Z2795,Z3956⟩,⟨(R u21 Z1081 21),Z2064,(R u121 Z2942 121),Z4094⟩⟩,⟨⟨(R u65 Z126 65),Z1507,Z2402,Z3412⟩,⟨(R u27 Z529 27),Z1772,Z2653,Z3765⟩,⟨(R u20 Z898 20),(R u37 Z1974 37),Z2832,Z3979⟩,⟨(R u21 Z1140 21),(R u46 Z2135 46),(R u121 Z3132 121),Z4114⟩⟩,⟨⟨Z291,(R u27 Z1566 27),Z2428,Z3475⟩,⟨(R Z669 u69 69),Z1819,Z2676,Z3866⟩,⟨(R (R Z983 u84 84) u91 91),Z2020,(R (R Z2881 u64 64) u184 184),Z4005⟩,⟨Z1182,(R u108 (R u76 Z2256 76) 108),Z3206,(R Z4130 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4150,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1294,(R u46 Z2340 46),Z3262⟩,⟨Z382,(R u101 (R u65 Z1692 65) 101),(R (R Z2565 u58 58) u178 178),Z3608⟩,⟨Z740,(R u101 Z1896 101),Z2768,Z3940⟩,⟨(R u85 Z1062 85),Z2051,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z4045 u90 90)⟩⟩,⟨⟨⟨(R Z61 u130 130),(R Z4166 u124 124),(R Z61 u130 130),(R Z61 u130 130)⟩,(R u21 Z1452 21),Z2387,Z3321⟩,⟨Z465,Z1751,Z2641,Z3668⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1938 101),Z2803,Z3960⟩,⟨(R u85 Z1106 85),(R u57 Z2076 57),(R u121 Z2978 121),Z4102⟩⟩,⟨⟨(R u20 Z147 20),Z1520,Z2412,Z3422⟩,⟨(R Z534 u12 12),Z1782,(R u20 Z2657 20),Z3774⟩,⟨Z908,(R u101 Z1987 101),Z2840,Z3992⟩,⟨(R u21 Z1144 21),Z2181,(R u121 Z3144 121),Z4118⟩⟩,⟨⟨Z300,(R u27 Z1572 27),Z2435,Z3517⟩,⟨(R u46 Z681 46),(R (R Z1839 u44 44) u164 164),(R (R Z2698 u84 84) u124 124),Z3872⟩,⟨(R u20 Z995 20),Z2025,Z2889,Z4009⟩,⟨(R u20 Z1194 20),(R u108 (R u76 Z2267 76) 108),(R Z3210 u110 110),Z4134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4154,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u46 Z2344 46),(R u96 Z3294 96)⟩,⟨(R Z403 u80 80),Z1712,Z2590,Z3632⟩,⟨Z766,Z1905,Z2776,Z3948⟩,⟨(R u85 Z1068 85),Z2055,(R u121 Z2933 121),(R Z4049 u90 90)⟩⟩,⟨⟨(R (R Z87 u68 68) u74 74),(R u85 Z1475 85),Z2391,Z3327⟩,⟨Z477,Z1757,Z2645,Z3701⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1959 37),Z2812,Z3970⟩,⟨(R u85 Z1110 85),(R u121 Z2096 121),(R u121 Z3039 121),Z4106⟩⟩,⟨⟨(R u20 Z157 20),(R u96 Z1530 96),Z2417,Z3441⟩,⟨(R Z640 u5 5),(R Z1791 u33 33),Z2661,Z3816⟩,⟨(R u27 (R u20 Z941 20) 27),(R u101 Z1997 101),Z2850,Z3996⟩,⟨(R u85 Z1159 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3167,Z4122⟩⟩,⟨⟨Z334,(R u96 Z1587 96),(R (R Z2485 u80 80) u110 110),Z3524⟩,⟨(R u46 Z687 46),(R (R Z1844 u44 44) u164 164),(R u37 (R u21 Z2716 21) 37),(R Z3901 u90 90)⟩,⟨(R (R (R u20 Z1011 20) u28 28) u148 148),Z2031,Z2906,Z4013⟩,⟨(R u96 Z1216 96),(R u46 (R u37 Z2284 37) 46),Z3227,(R Z4138 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4143,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1231 u84 84),(R Z2325 u110 110),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z346,(R u96 (R u92 Z1633 92) 96),Z2541,Z3598⟩,⟨(R (R (R Z720 u74 74) u80 80) u110 110),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u101 (R u85 Z2745 85) 101),Z3909⟩,⟨(R u21 Z1045 21),Z2043,Z2911,(R Z4038 u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4159,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u27 Z1358 27),(R u46 Z2349 46),(R u96 Z3305 96)⟩,⟨(R u1 Z414 1),Z1728,Z2606,Z3644⟩,⟨(R (R Z775 u75 75) u80 80),(R u37 Z1911 37),Z2792,Z3953⟩,⟨(R u21 Z1077 21),Z2060,(R u121 Z2938 121),Z4088⟩⟩,⟨⟨(R u1 Z102 1),Z1496,Z2399,Z3375⟩,⟨(R u27 Z524 27),Z1765,Z2650,Z3752⟩,⟨(R u20 Z894 20),(R u37 Z1971 37),Z2824,Z3976⟩,⟨(R u21 Z1130 21),Z2117,(R u57 Z3117 57),(R Z4111 u124 124)⟩⟩,⟨⟨Z287,Z1546,Z2425,Z3471⟩,⟨Z651,Z1813,(R u20 Z2666 20),Z3824⟩,⟨(R u27 Z954 27),Z2016,Z2862,Z4001⟩,⟨(R u85 Z1170 85),(R Z2222 u75 75),Z3193,Z4127⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4147,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,(R u57 (R u27 Z1248 27) 57),(R u46 Z2335 46),Z3259⟩,⟨(R Z375 u136 136),(R u96 (R u92 Z1645 92) 96),Z2560,Z3603⟩,⟨Z729,(R u101 Z1892 101),Z2765,(R Z3915 u124 124)⟩,⟨(R u21 Z1053 21),Z2048,(R u57 Z2926 57),(R Z4042 u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4163,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2382,Z3317⟩,⟨(R Z429 u137 137),(R Z1735 u33 33),(R (R Z2616 u59 59) u179 179),Z3663⟩,⟨(R (R Z798 u12 12) u32 32),(R u101 Z1934 101),Z2796,Z3957⟩,⟨(R u21 Z1083 21),(R u57 Z2067 57),(R u121 Z2943 121),Z4096⟩⟩,⟨⟨(R u65 Z127 65),Z1517,Z2404,Z3415⟩,⟨Z530,Z1773,(R u20 Z2654 20),Z3767⟩,⟨(R u20 Z899 20),(R Z1983 u167 167),Z2837,Z3980⟩,⟨(R u21 Z1141 21),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3137 121),Z4115⟩⟩,⟨⟨Z293,Z1569,Z2429,Z3491⟩,⟨(R Z670 u69 69),Z1822,Z2679,Z3868⟩,⟨(R u20 Z990 20),Z2022,(R Z2882 u184 184),Z4006⟩,⟨(R u20 Z1188 20),(R u108 (R u76 Z2258 76) 108),(R Z3207 u110 110),Z4131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4151 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1305,(R u46 Z2341 46),Z3263⟩,⟨(R (R Z400 u68 68) u80 80),(R u101 (R u65 Z1698 65) 101),(R (R Z2567 u58 58) u178 178),Z3610⟩,⟨Z743,(R u101 Z1898 101),Z2769,Z3941⟩,⟨(R u85 Z1064 85),Z2052,(R u121 Z2930 121),(R Z4046 u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4167,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1456 21),Z2388,Z3322⟩,⟨Z466,Z1752,Z2642,Z3670⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1941 101),Z2804,Z3962⟩,⟨(R u85 Z1107 85),(R u57 Z2080 57),(R u121 Z2980 121),Z4103⟩⟩,⟨⟨(R u20 Z151 20),(R Z1521 u32 32),Z2414,Z3424⟩,⟨Z618,Z1785,Z2658,Z3810⟩,⟨Z928,(R u101 Z1988 101),Z2841,Z3993⟩,⟨(R Z1154 u151 151),Z2183,Z3155,Z4119⟩⟩,⟨⟨(R Z326 u5 5),(R Z1577 u32 32),(R u46 Z2437 46),Z3519⟩,⟨Z683,(R Z1841 u164 164),(R (R Z2699 u84 84) u124 124),Z3896⟩,⟨(R u20 Z996 20),Z2028,Z2892,Z4010⟩,⟨(R u20 Z1195 20),(R (R u108 Z2270 108) u124 124),Z3211,Z4135⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4155,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u46 Z2345 46),Z3298⟩,⟨(R (R Z404 u68 68) u80 80),Z1723,Z2591,Z3635⟩,⟨(R (R Z771 u75 75) u80 80),(R u37 Z1906 37),Z2777,Z3949⟩,⟨(R u85 Z1069 85),Z2056,(R u121 Z2934 121),Z4080⟩⟩,⟨⟨Z88,(R u85 Z1478 85),Z2392,Z3328⟩,⟨Z478,Z1758,Z2646,Z3703⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1960 37),Z2813,Z3971⟩,⟨(R u85 Z1111 85),(R u121 Z2100 121),Z3105,Z4107⟩⟩,⟨⟨(R u20 Z160 20),Z1536,Z2418,Z3446⟩,⟨Z645,Z1797,(R u20 Z2662 20),Z3817⟩,⟨(R u20 Z943 20),(R u101 Z1998 101),Z2851,Z3997⟩,⟨(R u85 Z1166 85),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u46 Z3168 46),Z4123⟩⟩,⟨⟨Z335,(R u96 Z1588 96),Z2488,Z3525⟩,⟨(R u46 Z690 46),(R u108 Z1849 108),(R u37 (R u21 Z2719 21) 37),Z3905⟩,⟨(R (R (R u20 Z1013 20) u28 28) u148 148),Z2032,Z2907,Z4014⟩,⟨(R u96 Z1217 96),(R u37 Z2287 37),Z3231,Z4139⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4144,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u57 (R u27 Z1239 27) 57),(R u46 Z2330 46),(R (R Z3237 u59 59) u191 191)⟩,⟨(R Z349 u69 69),(R u96 (R u92 Z1637 92) 96),Z2547,Z3599⟩,⟨(R (R Z721 u80 80) u110 110),(R u101 Z1889 101),(R u101 (R u85 Z2746 85) 101),Z3910⟩,⟨(R u21 Z1046 21),Z2044,(R u57 Z2923 57),(R Z4039 u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4160,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u46 Z2351 46),(R u96 Z3306 96)⟩,⟨(R u1 Z415 1),Z1729,Z2607,Z3645⟩,⟨Z781,(R u46 (R u37 Z1913 37) 46),Z2793,Z3954⟩,⟨(R u21 Z1078 21),Z2062,(R u121 Z2939 121),Z4090⟩⟩,⟨⟨(R u1 Z103 1),Z1500,Z2400,Z3384⟩,⟨Z525,Z1770,(R u20 Z2651 20),Z3756⟩,⟨(R u20 Z896 20),(R u37 Z1972 37),Z2829,Z3977⟩,⟨(R u21 Z1131 21),(R u46 Z2122 46),(R u57 Z3118 57),Z4112⟩⟩,⟨⟨Z288,Z1553,Z2426,Z3472⟩,⟨Z654,Z1814,(R u20 Z2667 20),Z3825⟩,⟨(R u27 Z956 27),Z2017,Z2875,Z4002⟩,⟨(R u85 Z1171 85),(R u108 Z2250 108),Z3199,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4148,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u57 (R u27 Z1251 27) 57),(R u46 Z2336 46),Z3260⟩,⟨(R Z376 u136 136),(R u96 (R u92 Z1650 92) 96),(R (R Z2562 u58 58) u178 178),Z3604⟩,⟨Z730,(R u101 Z1894 101),Z2766,Z3916⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2049,(R u57 Z2927 57),(R Z4043 u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4164,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1447,Z2383,Z3318⟩,⟨(R u65 Z449 65),(R Z1737 u33 33),(R (R Z2618 u59 59) u179 179),Z3665⟩,⟨(R (R Z800 u12 12) u32 32),(R u101 Z1935 101),Z2797,(R Z3958 u124 124)⟩,⟨(R u21 Z1084 21),(R u57 Z2070 57),(R u121 Z2945 121),(R Z4098 u124 124)⟩⟩,⟨⟨(R u65 Z130 65),Z1518,Z2406,Z3417⟩,⟨(R u27 Z531 27),Z1774,Z2655,Z3769⟩,⟨Z901,(R u101 Z1985 101),Z2838,(R Z3983 u90 90)⟩,⟨(R u21 Z1142 21),(R (R Z2168 u74 74) u110 110),(R u121 Z3138 121),Z4116⟩⟩,⟨⟨(R Z296 u69 69),(R u27 Z1570 27),Z2430,Z3495⟩,⟨Z671,Z1825,Z2685,Z3870⟩,⟨(R u20 Z992 20),Z2023,(R (R Z2884 u64 64) u184 184),Z4007⟩,⟨(R u20 Z1189 20),(R u108 (R u76 Z2262 76) 108),(R Z3208 u110 110),Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4152,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u46 Z2342 46),Z3292⟩,⟨(R (R Z401 u68 68) u80 80),(R u101 (R u65 Z1703 65) 101),Z2588,Z3612⟩,⟨(R Z746 u143 143),(R u101 Z1901 101),Z2770,Z3942⟩,⟨(R u85 Z1065 85),Z2053,(R u121 Z2931 121),(R (R Z4047 u90 90) u124 124)⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1462 21),Z2389,Z3323⟩,⟨Z469,Z1754,Z2643,Z3689⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1957 u110 110),Z2806,(R Z3964 u90 90)⟩,⟨(R u85 Z1108 85),(R Z2086 u33 33),(R u121 Z3036 121),Z4104⟩⟩,⟨⟨(R u20 Z153 20),(R Z1524 u32 32),Z2415,Z3425⟩,⟨Z619,(R Z1787 u33 33),Z2659,Z3813⟩,⟨(R (R Z930 u84 84) u90 90),(R u101 Z1995 101),Z2842,Z3994⟩,⟨(R u85 Z1156 85),Z2185,Z3158,Z4120⟩⟩,⟨⟨Z331,(R u96 Z1582 96),(R u46 Z2439 46),Z3521⟩,⟨(R u46 Z684 46),(R (R Z1842 u44 44) u164 164),Z2700,Z3897⟩,⟨(R u20 Z1001 20),Z2029,Z2895,(R Z4011 u124 124)⟩,⟨(R u20 Z1201 20),Z2276,Z3225,Z4136⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4156 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u27 Z1352 27),(R u46 Z2346 46),(R u96 Z3299 96)⟩,⟨(R (R Z405 u68 68) u80 80),Z1724,Z2592,Z3637⟩,⟨(R (R Z772 u75 75) u80 80),(R u46 (R u37 Z1907 37) 46),Z2778,Z3950⟩,⟨(R u85 Z1073 85),Z2057,(R u121 Z2935 121),Z4082⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1487 85),Z2394,Z3351⟩,⟨Z479,Z1760,Z2647,Z3742⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1961 37),Z2814,Z3972⟩,⟨(R u85 Z1112 85),(R u121 Z2102 121),(R u57 Z3106 57),Z4108⟩⟩,⟨⟨(R Z163 u12 12),(R u96 Z1540 96),Z2420,Z3449⟩,⟨Z647,Z1799,(R u20 Z2663 20),Z3820⟩,⟨(R u27 (R u20 Z944 20) 27),(R u101 Z1999 101),Z2855,Z3998⟩,⟨(R u85 Z1167 85),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u46 Z3178 46),Z4124⟩⟩,⟨⟨Z336,(R u96 Z1589 96),(R u57 Z2490 57),Z3545⟩,⟨Z705,(R u37 Z1873 37),(R u37 (R u21 Z2720 21) 37),Z3906⟩,⟨(R (R (R u20 Z1014 20) u28 28) u148 148),Z2033,Z2908,Z4015⟩,⟨(R u96 Z1222 96),(R u37 Z2290 37),(R (R (R Z3232 u59 59) u64 64) u191 191),Z4140⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
