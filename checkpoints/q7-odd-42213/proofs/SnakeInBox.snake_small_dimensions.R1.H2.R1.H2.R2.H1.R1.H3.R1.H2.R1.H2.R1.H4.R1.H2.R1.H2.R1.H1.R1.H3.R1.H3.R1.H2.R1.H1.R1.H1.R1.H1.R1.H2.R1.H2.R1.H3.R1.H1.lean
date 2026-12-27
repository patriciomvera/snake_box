import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2608124 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 132504104607917) (lf 123709890977949) (lf 3326217)) (node (lf 12013723795) (lf 35738221912093) (lf 9445746397715736690848) (lf 3318163)) (node (lf 121508719730843) (lf 13758931077) (lf 62129856897071) (lf 123155906297886)) (node (lf 10920940892388331929636) (lf 14698602707) (lf 141304224768221) (lf 131955757547606))) (node (node (lf 13221666949) (lf 103915996995749) (lf 1826911) (lf 3506473)) (node (lf 117108525670547) (lf 9298023808194401632412) (lf 1612349146718330950) (lf 3457393)) (node (lf 8191075032088930599054) (lf 1695949) (lf 1144046262788145326) (lf 139649252048936)) (node (lf 7315267629) (lf 1761367) (lf 1720444884026638398) (lf 138555109113976))) (node (node (lf 2751537159) (lf 12282290327) (lf 140202833862871) (lf 3506487)) (node (lf 47832446984211) (lf 106115691405495) (lf 62129454243881) (lf 3383707)) (node (lf 1351717) (lf 8707854109071898083468) (lf 9445818464107210014896) (lf 123157516910646)) (node (lf 3288719375) (lf 999917328870719638) (lf 141304358969537) (lf 3288719375))) (node (node (lf 927837191354310790) (lf 4228341787) (lf 53332690051153) (lf 3227975)) (node (lf 102815008792731) (lf 9371810785588751548590) (lf 68727060930605) (lf 105563585773596)) (node (lf 10847144907794660253702) (lf 16040714383) (lf 696373) (lf 1753174)) (node (lf 35737416622121) (lf 14698569883) (lf 3162371) (lf 35737416622121)))) (node (node (node (lf 9798992004) (lf 12550840499) (lf 123709890928845) (lf 3408153)) (node (lf 1220629) (lf 139101174472891) (lf 15906709701) (lf 3490145)) (node (lf 8117288054694580748428) (lf 56630687948871) (lf 13503584176538181550126) (lf 138549069316126)) (node (lf 11879653543) (lf 1531274456545656852) (lf 141304224522429) (lf 126458870415456))) (node (node (lf 4764803079) (lf 103915996881045) (lf 53332690001999) (lf 3244331)) (node (lf 117110136283269) (lf 69823350956091) (lf 131407277777095) (lf 3252619)) (node (lf 88521357631633) (lf 1679437) (lf 62129856716849) (lf 116560312827956)) (node (lf 11879686309) (lf 1540282755446259734) (lf 140204578824383) (lf 11879686309))) (node (node (lf 9740061023700435124228) (lf 16711606453) (lf 140202833862815) (lf 3211583)) (node (lf 118208171532435) (lf 106115691372703) (lf 16712016103) (lf 3539327)) (node (lf 11611218085) (lf 7449747535) (lf 9445818463007429755056) (lf 138550679928886)) (node (lf 7449600047) (lf 136904298930389) (lf 141304224751841) (lf 7449600047))) (node (node (lf 6493974569610265067656) (lf 12819325107) (lf 123709890961617) (lf 3244363)) (node (lf 120409073868947) (lf 175926223028284) (lf 16175177901) (lf 123155772080156)) (node (lf 127004935774343) (lf 62128917192781) (lf 16712016089) (lf 2031736)) (node (lf 62126769446957) (lf 53332555817045) (lf 3252619) (lf 62126769446957)))) (node (node (node (lf 2483200005) (lf 12550824083) (lf 123709890863261) (lf 3522841)) (node (lf 1946329093) (lf 139101174472885) (lf 129757943185604) (lf 3424615)) (node (lf 10551960982613777399830) (lf 127008023109831) (lf 140203907735759) (lf 1376296)) (node (lf 163831125229612) (lf 121510599237781) (lf 1153060609606779068) (lf 139653010145376))) (node (node (lf 11208302727) (lf 170428463505446) (lf 69825498701855) (lf 3178801)) (node (lf 3691175955) (lf 35738356146207) (lf 131407143297191) (lf 3473785)) (node (lf 123705863954577) (lf 14027432133) (lf 13577312605488242360368) (lf 131953475846196)) (node (lf 11611185293) (lf 122610110881991) (lf 1153061708313116862) (lf 11611185293))) (node (node (lf 112710479126669) (lf 16711688373) (lf 140202699579599) (lf 3375425)) (node (lf 118209782210711) (lf 105015911309471) (lf 136904835915945) (lf 1179664)) (node (lf 12148056197) (lf 14966989007) (lf 1859763) (lf 117660629778496)) (node (lf 16040468655) (lf 1794139) (lf 141304224555201) (lf 16040468655))) (node (node (lf 7674638256168252850312) (lf 16845856923) (lf 141302345474209) (lf 3178833)) (node (lf 981886983818403986) (lf 106115691421857) (lf 16980484301) (lf 139648446742556)) (node (lf 127005875298439) (lf 12396716465226540220432) (lf 16980598971) (lf 123159530176596)) (node (lf 62126769446929) (lf 68725987057749) (lf 3350935) (lf 62126769446929)))) (node (node (node (lf 13221568645) (lf 1387141674136010772) (lf 139103053717661) (lf 3309863)) (node (lf 5704425477) (lf 139100905971885) (lf 129757942939812) (lf 3285391)) (node (lf 122606352326807) (lf 117661570228358) (lf 140203773452463) (lf 126455112319016)) (node (lf 12483674284) (lf 990910679573217428) (lf 69826438225983) (lf 139653412798566))) (node (node (lf 11208417415) (lf 12282388647) (lf 123710025195735) (lf 3522869)) (node (lf 5838725143) (lf 69823216705567) (lf 1071984270166769830) (lf 3219847)) (node (lf 123708011454621) (lf 15906480325) (lf 141303419363537) (lf 105565330604086)) (node (lf 15906218125) (lf 999917878962176198) (lf 141304359002337) (lf 15906218125))) (node (node (lf 96217938927759) (lf 136351657132200) (lf 9371954918371161194702) (lf 3506497)) (node (lf 18790662164) (lf 140200551833775) (lf 136905372803241) (lf 86871887822876)) (node (lf 30239321546759) (lf 16040714439) (lf 991317) (lf 136352327729216)) (node (lf 16040583343) (lf 14832853147) (lf 9482770506747171700928) (lf 16040583343))) (node (node (lf 10403094675) (lf 35738222026781) (lf 9445746397716005191888) (lf 3424599)) (node (lf 10478020865789331144716) (lf 9445602264933595480224) (lf 1135039063399170220) (lf 105563719991326)) (node (lf 1384489) (lf 1080978823360118928) (lf 1144052860663316666) (lf 138552693194836)) (node (lf 106114751783057) (lf 68725987057693) (lf 3547567) (lf 106114751783057))))) (node (node (node (node (lf 1106053) (lf 8855301943827497320616) (lf 139103053766869) (lf 3178765)) (node (lf 12013756563) (lf 68723839311917) (lf 9445746396616225063072) (lf 3375457)) (node (lf 103914654638229) (lf 14295801989) (lf 69826572574799) (lf 126454441230366)) (node (lf 10920940892388331929608) (lf 14430134419) (lf 139105067180253) (lf 136353804124246))) (node (node (lf 13221798021) (lf 12685058213) (lf 53332690034775) (lf 3522857)) (node (lf 117110136283283) (lf 1564735) (lf 1612349146718330918) (lf 3482023)) (node (lf 8191210140627843104910) (lf 1794253) (lf 1974385) (lf 100067638165556)) (node (lf 4094009381) (lf 188022797295686) (lf 141304358985967) (lf 139654620758136))) (node (node (lf 1140924421) (lf 855784546461073558) (lf 123710025162911) (lf 3522871)) (node (lf 47832447049751) (lf 106115691405471) (lf 66527500754985) (lf 3408255)) (node (lf 29140078370853) (lf 1695823) (lf 8892402629997261095088) (lf 126456051843126)) (node (lf 7449485359) (lf 123709622509781) (lf 141304358904033) (lf 7449485359))) (node (node (lf 1187857) (lf 12819341499) (lf 193520556818524) (lf 3293511)) (node (lf 120407194837147) (lf 9371806279240076607646) (lf 1639378441399271468) (lf 1277980)) (node (lf 10847144912193109417990) (lf 8781650092566125265038) (lf 2039929) (lf 1835104)) (node (lf 62126769446959) (lf 16846119067) (lf 3187075) (lf 62126769446959)))) (node (node (node (lf 872488965) (lf 12148170899) (lf 139103322218709) (lf 3424537)) (node (lf 1946329107) (lf 103916399665309) (lf 15906709669) (lf 3514795)) (node (lf 8117414157133615939732) (lf 56630687883271) (lf 140203907735783) (lf 98967321215016)) (node (lf 11342766217) (lf 121510330785989) (lf 139104127525053) (lf 131956428636256))) (node (node (lf 4764852231) (lf 846776247694688404) (lf 69825498701911) (lf 3260715)) (node (lf 810733704834072708) (lf 35738356211759) (lf 131407277777063) (lf 3375481)) (node (lf 106113677910173) (lf 6241787981) (lf 13577312605488510992464) (lf 117659824472116)) (node (lf 12685025453) (lf 1540282755446259734) (lf 1153061709118554334) (lf 12685025453))) (node (node (lf 92368171745412) (lf 16711688375) (lf 140202699612375) (lf 3277119)) (node (lf 118209782145171) (lf 106115691307167) (lf 15638257833) (lf 85771570872336)) (node (lf 12148088997) (lf 6375989319) (lf 2056419) (lf 139650191573046)) (node (lf 11879702695) (lf 123159866687700) (lf 141304224751809) (lf 11879702695))) (node (node (lf 7674566190327676371080) (lf 12819325083) (lf 123709890961569) (lf 3260747)) (node (lf 837756402579759250) (lf 1441187619047702576) (lf 139104396091597) (lf 126454307012636)) (node (lf 100617059360903) (lf 53331750395921) (lf 140754200363224) (lf 2064508)) (node (lf 35737416572945) (lf 68725987057755) (lf 3260675) (lf 35737416572945)))) (node (node (node (lf 78582687194285503361908741) (lf 837769598330101906) (lf 139103322218653) (lf 3522845)) (node (lf 3557007381) (lf 139101174472877) (lf 129757943185572) (lf 3457383)) (node (lf 10551960982613777367054) (lf 118211393151111) (lf 140203907735727) (lf 116559507521576)) (node (lf 1433773) (lf 119311307415701) (lf 1139548160517701820) (lf 131956831289446))) (node (node (lf 13355786375) (lf 170428463505430) (lf 69825364451415) (lf 3244337)) (node (lf 5838659603) (lf 69823350956079) (lf 1071984270166999238) (lf 3506553)) (node (lf 123708011454623) (lf 14832771277) (lf 13577312604388730732592) (lf 136351522422836)) (node (lf 15906218149) (lf 119311441649815) (lf 1148555359906676926) (lf 15906218149))) (node (node (lf 918828892453707908) (lf 16711590057) (lf 122609976598687) (lf 3408193)) (node (lf 118209782145159) (lf 140200551866551) (lf 16712081641) (lf 123154966773776)) (node (lf 810742502202318980) (lf 16040730831) (lf 1728691) (lf 123158187999296)) (node (lf 12819226791) (lf 14967087323) (lf 141303956250849) (lf 12819226791))) (node (node (lf 7674638256168252833928) (lf 9224227824150620029082) (lf 141302345441489) (lf 3244369)) (node (lf 981886983952621714) (lf 12953575585) (lf 16980484269) (lf 92369580261406)) (node (lf 819750800968704134) (lf 132506252353743) (lf 17114816731) (lf 126458065109076)) (node (lf 91882494582086001678942224) (lf 53332555767837) (lf 3449251) (lf 91882494582086001678942224)))) (node (node (node (lf 11074117765) (lf 12685058227) (lf 139103053652125) (lf 3408169)) (node (lf 5704687637) (lf 139100905971869) (lf 1892455) (lf 3309935)) (node (lf 122606352326799) (lf 126457663250566) (lf 131407143362735) (lf 131952670539816)) (node (lf 1417261) (lf 972894631594852500) (lf 210015244632158) (lf 136355548954736))) (node (node (lf 13355901063) (lf 12282388631) (lf 140202833862875) (lf 3359031)) (node (lf 3691175943) (lf 69823216672815) (lf 1071983720075411622) (lf 3391869)) (node (lf 123708011454609) (lf 13758931085) (lf 141303419363505) (lf 1490998)) (node (lf 1433647) (lf 999917878962176150) (lf 141304359002305) (lf 1433647))) (node (node (lf 113810124972175) (lf 136352328237224) (lf 8265145767599913156766) (lf 3522881)) (node (lf 18790662152) (lf 140200551833759) (lf 1117024664621465768) (lf 92369446043676)) (node (lf 56628540153895) (lf 13893165199) (lf 991285) (lf 138551351017536)) (node (lf 16040452239) (lf 14967070931) (lf 9482770506746634698944) (lf 16040452239))) (node (node (lf 12013707411) (lf 68723839311931) (lf 8302034753247350751392) (lf 3490135)) (node (lf 10478164998020038606860) (lf 1613893) (lf 1957999) (lf 1294366)) (node (lf 26940786663433) (lf 14430150867) (lf 2072701) (lf 139652204838996)) (node (lf 132504104607919) (lf 105181121517887267174711324) (lf 3383707) (lf 132504104607919))))) (node (node (node (node (lf 1204357) (lf 8855234388183685070992) (lf 121510733455517) (lf 3277077)) (node (lf 14161240211) (lf 68723839311901) (lf 1892579) (lf 3440993)) (node (lf 121506840682637) (lf 116561924366468) (lf 69826572574767) (lf 131951999451166)) (node (lf 10920940892388331913224) (lf 981902380739747986) (lf 139105067180221) (lf 138552827412566))) (node (node (lf 7231862348606289805445) (lf 12685058197) (lf 69825498701915) (lf 3162411)) (node (lf 117108525670533) (lf 35738356244535) (lf 1612345848116068390) (lf 3506545)) (node (lf 8191210140627843072142) (lf 1794255) (lf 62129856946257) (lf 105565196386356)) (node (lf 4094009357) (lf 188022797295638) (lf 141304358887647) (lf 139654889193596))) (node (node (lf 2751537157) (lf 12953510069) (lf 140202833862863) (lf 3277117)) (node (lf 47832446984199) (lf 140200686117051) (lf 66528037642281) (lf 3441023)) (node (lf 29139809902597) (lf 5436465223) (lf 9445818464107209818288) (lf 131953610063926)) (node (lf 4228243495) (lf 136903762043093) (lf 141304358904001) (lf 4228243495))) (node (node (lf 26939175854089) (lf 12685107355) (lf 193520556818512) (lf 3342663)) (node (lf 102815008776339) (lf 1581121) (lf 16980517101) (lf 116558702215196)) (node (lf 127005338443943) (lf 1712209) (lf 25233924200) (lf 1884262)) (node (lf 35737416605737) (lf 9224371956933029675162) (lf 3195139) (lf 35737416605737)))) (node (node (node (lf 1409359877) (lf 12550856883) (lf 123709890928797) (lf 3473689)) (node (lf 3556941843) (lf 139100906021045) (lf 15637979301) (lf 3539297)) (node (lf 8117414155484147122316) (lf 1468220762757849094) (lf 132507192058063) (lf 100066832859176)) (node (lf 8560081976655523119240) (lf 117112149942421) (lf 1153060609606910172) (lf 136354475212896))) (node (node (lf 4764917767) (lf 1499191) (lf 53332690001951) (lf 3309867)) (node (lf 1237015) (lf 35738356211743) (lf 128108608413863) (lf 3424633)) (node (lf 123705863954589) (lf 7315529805) (lf 13577312605488510992432) (lf 123157382692916)) (node (lf 15906250925) (lf 122610110882003) (lf 1153061709118554302) (lf 15906250925))) (node (node (lf 9887797121270329483268) (lf 16711606441) (lf 122610245099679) (lf 3326271)) (node (lf 100615985488007) (lf 140200686117039) (lf 136905372803303) (lf 92368640737296)) (node (lf 11342749829) (lf 7449731143) (lf 2056403) (lf 1572928)) (node (lf 12819243183) (lf 136354006221012) (lf 141304224686305) (lf 12819243183))) (node (node (lf 7674638247921714299016) (lf 16845889723) (lf 141302345474257) (lf 3293515)) (node (lf 981871590655615122) (lf 175926223028272) (lf 139104396091565) (lf 131951865233436)) (node (lf 127005875364007) (lf 62128917192721) (lf 17114833147) (lf 2080894)) (node (lf 62126769446953) (lf 53332555816989) (lf 3293443) (lf 62126769446953)))) (node (node (node (lf 9463472261) (lf 1482805) (lf 139103053717709) (lf 3490079)) (node (lf 5704491029) (lf 139101174472861) (lf 127558517031076) (lf 3309933)) (node (lf 88521357615255) (lf 127007486173319) (lf 132507191861423) (lf 117659019165736)) (node (lf 1532077) (lf 121510330671253) (lf 1153060608667254972) (lf 136354877866086))) (node (node (lf 11208351879) (lf 170427993604118) (lf 52232909938719) (lf 3391797)) (node (lf 2080563207) (lf 69823350956063) (lf 1071984270166999206) (lf 3539321)) (node (lf 106113677893777) (lf 15906513101) (lf 141303419363565) (lf 138550545711156)) (node (lf 12684992653) (lf 122609976631495) (lf 141304359002361) (lf 12684992653))) (node (node (lf 87420906365063) (lf 16711688361) (lf 140202699579551) (lf 3440961)) (node (lf 819742003734659206) (lf 140200551866527) (lf 16175145129) (lf 131951059927056)) (node (lf 1368103) (lf 14027448463) (lf 137454121795762) (lf 126456722931776)) (node (lf 11745419407) (lf 14832853203) (lf 141303956250817) (lf 11745419407))) (node (node (lf 1812111379) (lf 1548349) (lf 123709622460577) (lf 3391829)) (node (lf 1286173) (lf 12953559201) (lf 15906480301) (lf 98966650126366)) (node (lf 1035923583082487942) (lf 132506252353741) (lf 17114816699) (lf 131955623329876)) (node (lf 106114751783081) (lf 68725987057741) (lf 3514795) (lf 106114751783081)))) (node (node (node (lf 13221601413) (lf 12148170917) (lf 8265136760400524181660) (lf 3424553)) (node (lf 83418980840616371454885892) (lf 139100905906333) (lf 61029942616103) (lf 3342703)) (node (lf 122606218076311) (lf 647245) (lf 140203773255855) (lf 136350717116456)) (node (lf 3288703013) (lf 990909030104334484) (lf 210015244632126) (lf 138554572243056))) (node (node (lf 13356032135) (lf 12819292327) (lf 123710025195679) (lf 3424567)) (node (lf 5838659591) (lf 69823216672799) (lf 1908841) (lf 3416479)) (node (lf 1008911880453079196) (lf 15906611405) (lf 132507057856721) (lf 116560447045686)) (node (lf 3288719399) (lf 972895731106496662) (lf 141304358969585) (lf 3288719399))) (node (node (lf 113811198828687) (lf 136352328220840) (lf 9371954918371161129118) (lf 3547567)) (node (lf 18790645768) (lf 140200551768223) (lf 1941613) (lf 98966515908636)) (node (lf 30239724199943) (lf 16040845519) (lf 1024085) (lf 139650862661696)) (node (lf 8781505959783715618958) (lf 16846151899) (lf 9482770504547611443392) (lf 8781505959783715618958))) (node (node (lf 14161191059) (lf 35738221977645) (lf 9445746397716005191840) (lf 3539287)) (node (lf 88521223397525) (lf 178126521466949) (lf 69826572574823) (lf 116558836432926)) (node (lf 57727112241161) (lf 14698586323) (lf 1711436585126035516) (lf 123159664394326)) (node (lf 132503030833321) (lf 123709890978005) (lf 3178761) (lf 132503030833321))))) (node (node (node (node (lf 1204359) (lf 12282405043) (lf 139103053766813) (lf 3375385)) (node (lf 7748434236364146507923) (lf 95509714816837451367415836) (lf 15906660549) (lf 3473761)) (node (lf 121508719763613) (lf 1630279) (lf 13503521126143398363182) (lf 136350046027806)) (node (lf 11342766245) (lf 1744981) (lf 141304224653533) (lf 139652339056726))) (node (node (lf 2617319431) (lf 12148056213) (lf 53332690034719) (lf 3195179)) (node (lf 117110136348821) (lf 35738356244511) (lf 13208364209916567142438) (lf 3539313)) (node (lf 8191210140077751713934) (lf 14631420108) (lf 62129856913489) (lf 1474612)) (node (lf 7315365933) (lf 188022327394326) (lf 140204578824415) (lf 7315365933))) (node (node (lf 2751602697) (lf 12282405033) (lf 123710025097375) (lf 3326269)) (node (lf 100615985488019) (lf 106115691372719) (lf 16175145191) (lf 3506559)) (node (lf 99517413531813) (lf 6376005711) (lf 9445818464106941382832) (lf 136351656640566)) (node (lf 7449468967) (lf 136904298930391) (lf 141304224751857) (lf 7449468967))) (node (node (lf 44533509398537) (lf 16845873339) (lf 193520556802128) (lf 3162443)) (node (lf 120409073901723) (lf 1441187619047702576) (lf 16175177933) (lf 117658213859356)) (node (lf 127005875314855) (lf 62128917192783) (lf 17249018073) (lf 1966192)) (node (lf 35737416605713) (lf 1810525) (lf 3227907) (lf 35737416605713)))) (node (node (node (lf 2483101701) (lf 12282388627) (lf 139103322218701) (lf 3490073)) (node (lf 5704425491) (lf 139100906021021) (lf 15906414757) (lf 3359079)) (node (lf 8117414157133615890572) (lf 1468229558850871302) (lf 132507192058031) (lf 105564391079976)) (node (lf 385069) (lf 121510599237829) (lf 1153060609606910140) (lf 138553498501216))) (node (node (lf 4765048839) (lf 1396149973036613654) (lf 69825498701903) (lf 3326251)) (node (lf 2080563219) (lf 69823350956087) (lf 127008828350631) (lf 3449251)) (node (lf 106113677910161) (lf 7315628109) (lf 13577312605488510795824) (lf 126455917625396)) (node (lf 12684992677) (lf 119311441748167) (lf 1153061709118423230) (lf 12684992677))) (node (node (lf 95118293082253) (lf 12953493673) (lf 140202699612319) (lf 3350935)) (node (lf 118208171532423) (lf 140200686117023) (lf 132506789404841) (lf 100065222246416)) (node (lf 12148121765) (lf 14027448519) (lf 2056371) (lf 116561118134336)) (node (lf 11879702671) (lf 136354476007638) (lf 141304224686273) (lf 11879702671))) (node (node (lf 7674638256168252850316) (lf 12550824091) (lf 123709890896033) (lf 3342667)) (node (lf 981886983952629915) (lf 175926223011888) (lf 132507057627309) (lf 136349911810076)) (node (lf 127005338427527) (lf 12396644407632502292496) (lf 16980599003) (lf 117661971955796)) (node (lf 62125695639569) (lf 53332555767885) (lf 3326211) (lf 62125695639569)))) (node (node (node (lf 11074084997) (lf 33538661720085) (lf 121510330736797) (lf 3227943)) (node (lf 3556941829) (lf 103915996946589) (lf 129757540286628) (lf 3342701)) (node (lf 122606352326811) (lf 127008023044231) (lf 140203773452495) (lf 123156577386536)) (node (lf 1532079) (lf 990910679573217476) (lf 2089087) (lf 138553901154406))) (node (node (lf 13355835527) (lf 1396149973036613654) (lf 69825364418591) (lf 3506485)) (node (lf 3691241495) (lf 69823216705591) (lf 1044962122311188646) (lf 3187075)) (node (lf 123705863938193) (lf 14832738501) (lf 132507192107217) (lf 139650057355316)) (node (lf 15906349229) (lf 118211661586583) (lf 141304359002353) (lf 15906349229))) (node (node (lf 113809185431687) (lf 105565331554472) (lf 140202699514015) (lf 3473729)) (node (lf 1543675913) (lf 105015642808479) (lf 16712016041) (lf 138548129792016)) (node (lf 56628003282983) (lf 14966972615) (lf 1024121) (lf 131954281152576)) (node (lf 16040452263) (lf 16846135515) (lf 141303956119745) (lf 16040452263))) (node (node (lf 10134659219) (lf 35738222026805) (lf 141302345441441) (lf 3359063)) (node (lf 51131384569877) (lf 106115557105825) (lf 139104127393965) (lf 100066161770526)) (node (lf 1035927981128999046) (lf 1080987069898670284) (lf 16846119099) (lf 136353669906516)) (node (lf 132503030849705) (lf 53332555702301) (lf 3522821) (lf 132503030849705)))) (node (node (node (lf 11074183301) (lf 12148170901) (lf 9298167940976811278492) (lf 3457321)) (node (lf 99516339626131) (lf 7084401006900703232156) (lf 61029808136231) (lf 3375473)) (node (lf 7010483411371519295630) (lf 181425459019852) (lf 1080995317645164718) (lf 138549740404776)) (node (lf 4094042157) (lf 990910679573102740) (lf 210015244501054) (lf 139654083887216))) (node (node (lf 1122313) (lf 12819292311) (lf 123710025162959) (lf 3473719)) (node (lf 5838921751) (lf 96114251522628260181950494) (lf 66528037642343) (lf 3359103)) (node (lf 1008911880453062800) (lf 15906480269) (lf 9445818464107210014928) (lf 117659958689846)) (node (lf 4228259887) (lf 999917878962077846) (lf 141304358969569) (lf 4228259887))) (node (node (lf 927837190414786694) (lf 4228358203) (lf 1843297) (lf 3195205)) (node (lf 87421711769747) (lf 7084410014100092207262) (lf 68727060930637) (lf 100066027552796)) (node (lf 56628540203047) (lf 14966972559) (lf 1024053) (lf 1736788)) (node (lf 1450033) (lf 14967070875) (lf 9482761497348356702400) (lf 1450033))) (node (node (lf 10403111059) (lf 35738221977629) (lf 9445746397716005126304) (lf 3277149)) (node (lf 103914654638235) (lf 14295867589) (lf 62129856897103) (lf 117658348077086)) (node (lf 10920688686960707141640) (lf 14295916691) (lf 141304224768237) (lf 126458199326806)) (node (lf 106114751766673) (lf 139103322218715) (lf 3211529) (lf 106114751766673))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a123d3c2ad05d1 0x1eae30587a98d5e 0x6623d6c2bd0b3d 0xea2162c2c5059a) (w 0x11441dc47af885a 0x1ece36086768f63 0x181c3dac6c10c75 0x3643dcc2330f6f)) (q (w 0x1eb23dec09b0f77 0xcdc08647bf8862 0x76c02f47c18676 0x1f162a884b48f87) (w 0x16723e3c0bf01b1 0x52c11547c989fa 0x1b23e5c553071a 0x15e193805300ae))) (q (q (w 0x16323e6c54d0b55 0x1f462b787cf89ca 0x1e607e807901d5 0x167a07ec7b30c0d) (w 0x17ce33c85f30d8a 0xe6401080a10011 0x15341cc47d3872e 0x30c11947d58b1a)) (q (w 0x1f662b6858c8faf 0xe923edc6c10d7d 0x30c21b87dd8be6 0x1ebe05c87ae8fbf) (w 0x1d4a3f0c5b50fb1 0x1d6a3f1c5cb0b92 0x175e3f1878f0bae 0xb0e16182cb0331)))) (q (q (q (w 0xb2e2b685bb0b21 0x1e3438381330eb1 0x1f9e35e86528fcb 0x17062e085b50eb5) (w 0x17043d285cb0eb9 0x1fa62b685908b83 0x1a0a3f5c2910595 0x1fbe35f87ed8d82)) (q (w 0x14c23f8c5b50ad5 0x1af433a47f3897e 0x1fb63f686768ceb 0x1964344c68b0d11) (w 0x1fde2b6858e8feb 0x1fa23fcc6c10ca1 0x1ed432847fb8b72 0x1ffe17682310ffb))) (q (q (w 0x20061f384dd0b25 0x19b2401c4e50b29 0x64418f862d0d02 0x201e0518008900b) (w 0x18ba404c2910b21 0xe62317c1910be2 0xa6c2c8480b86f6 0x203e2b88198901b)) (q (w 0xe62408c2a305d9 0x105c19348138832 0x1af431a4815880a 0xb4e1698198902f) (w 0xbb435fc7f90d7d 0x1ab635786ac8ff3 0x1b0434748198caa 0x1b06272853e8d1f))))) (q (q (q (q (w 0x11e240dc56f07c9 0x13942a0481d881e 0x20862038326903f 0x1fea316c62d0321) (w 0x104c40648238816 0xf4c19b8326904b 0x20a635f87c8904f 0x20ae2fd86770749)) (q (w 0x10ac232882d8d06 0x20c61888760905f 0x9440b981970425 0x1ff4174483384aa) (w 0x20de1818008906b 0x201a41cc8150fa5 0xbfc19348078152 0xabc0f687fe9077))) (q (q (w 0x171c3c387810fff 0xc0c1cd483d8b6a 0xe6c4138398907f 0x24054883e904f) (w 0x8ba420c37b0192 0xbfc1cb422f8ffa 0x21162c08843864e 0x8c2423c2af0461)) (q (w 0x1aea424c2af106a 0x1af430d46bb8fce 0xf7c22c461b8c6a 0x47e092811f06ae) (w 0xe8a1efc5770aa9 0x8c432085f50cf6 0x19e222cc2af0856 0x1f9e36286798d5e)))) (q (q (q (w 0x212e2fd86770745 0x18f2426c56d0b55 0x8c431ec6c50d5e 0x6cc27c484f8b3e) (w 0x662428c491092a 0x8d2429c28d0532 0x214242ac5fb0c76 0x10ac1d148578606)) (q (w 0x38c20383e490b3 0x2176278849290b7 0x66410885710aa9 0x124c18081490012) (w 0x49242fc4f10922 0xa740cc48618252 0x106c410428f851e 0x48413582e09043))) (q (q (w 0x17c42f74121824a 0xb86105808684d7 0x19ea2f7c20d0aa9 0x8e412b45f18d16) (w 0x15bc2aa4863843a 0xc9c27b819890cb 0x16542c8856f0ae2 0xc9a27bc821051e)) (q (w 0xaf4427486789e2 0x1fd417448698862 0x13bc193486b88c6 0x13be2a38541069e) (w 0x21b62a381ad0a7d 0x1ebc437c7ed08c5 0x21ce1d8856a90e3 0x21cc2d548758b62)))))) (q (q (q (q (q (w 0x21de1e2856a90e7 0x1c9a43cc55f0e51 0x190411a487b8abe 0xea443ec67b0bea) (w 0x22060f682ec90ff 0x220e0e5818902e5 0x21fa442c5750331 0x10ac39d887f817e)) (q (w 0x1cea443c76d060e 0x222e3a6888988b2 0x1ce2446c155060e 0xa14424487f90fe) (w 0x18462fc8610911f 0x36a448c8770ebd 0xdb42324893815a 0x225e1b28466912b))) (q (q (w 0x179e2f485e70001 0x17a60e981cb05f1 0xf7a44cc04701b5 0x18bc34e43df8702) (w 0x119c3d4861c9137 0x188e2fc86228c3b 0x6623d4c5f90c85 0x17e431c489d82ca)) (q (w 0xdb430e817e8c73 0x1d9c36881ed008e 0x18a631481908c3b 0x662334c669063d) (w 0x1a82145c2970516 0x227e34386a18d46 0x21ca450c4670a66 0x21ce3b6876b0ada)))) (q (q (q (w 0x6640b985710bdd 0x151c43681cb0312 0x113c07183e49147 0x13d424948a58ae6) (w 0x15d40c383270332 0x8f42d581730ae6 0x15ac43a83b103a6 0x16d43b648a7807a)) (q (w 0x1822455c76b1153 0x21ca31ac6350d7a 0x1af625884ad1156 0x88c439c1af02a5) (w 0x8c18283370b2a 0x61c43148ab8922 0x61c1c388aa90c7 0x54c00288329157))) (q (q (w 0x155411c821d10c6 0x6cc27883270ade 0xebc0c3803d1156 0xc4425784ad0ad6) (w 0x218e2b087269067 0x1ffc39d48ab8492 0x1d343ffc7110ece 0x157435e88ab115b)) (q (w 0x20cc2e585c7030e 0x254371418782aa 0x14cc2fc86a69067 0x5c02548af8cb6) (w 0x22ce2b087309163 0x1ef605b82bd0f79 0x22cc2e38189103d 0x16442b383ba903f))))) (q (q (q (q (w 0x119c23283e70842 0x207a459c5530a9e 0x211a40fc4ad0962 0x22de2fd88b58c76) (w 0x49a40fc253103d 0x15c42aa826f04d2 0x22ee04182129173 0xf942aa826f0331)) (q (w 0xc9c2c3857f09e6 0x1c9242fc85f0926 0x217419348bd8ac2 0x217c460c381117f) (w 0xc4425784ad007a 0x22dc341485f82ca 0x1ef437c48b788ca 0x1c8a45bc8b70e4a))) (q (q (w 0x1b4245bc8b70ac2 0x1b445b88c386da 0xddc193844d00c2 0x125442e8305003a) (w 0x62c129885f0842 0xf40aa845f0312 0x61c1888387095e 0x12b412a816502ce)) (q (w 0x157435e881f0a46 0x1b8c13f88488313 0x1d3439d872709ee 0x9540c4825302aa) (w 0x1af4188816702ca 0x13cc2c941898aba 0x3743d584668317 0x1b8c023836d07e6)))) (q (q (q (w 0x494097812b0da2 0x7540e987bd0df6 0x1c9c0b9873b0136 0xec41d982510496) (w 0x1c4401e85cb0ad6 0x13de29188ac8257 0x6643d5c4f30925 0x55445c84f702da)) (q (w 0x61c18884af1182 0x157435e81890256 0x22ac0b944f7895a 0x62401e84f703aa) (w 0x55406887fe89ef 0x13dc22688be8fff 0x61c18884af0ffe 0x1af4095874d0a46))) (q (q (w 0x61e0c484ad0aba 0x1cea27bc0b7046d 0x218c27b87ff8492 0xbb432885fb0c76) (w 0x7b40c386fb056a 0x554388812b0e9a 0x6242ae86bd095a 0x22cc2fc868c8257)) (q (w 0x212442382750c86 0x1ef409386fa830f 0x1d3412887271176 0xc9c2b78555030e) (w 0x74c0e5854109d6 0x5cc39d819703aa 0x171c451836502aa 0x13bc0d58594830f))))))) (q (q (q (q (q (q (w 0xc9c0cc84eb0666 0x8e42aa856f0ae2 0xebc451818702da 0x171c2b583b10766) (w 0x12c4256803d0ece 0x36a0c3c311095e 0x1af21d7c2370f6e 0x624095855d030e)) (q (w 0x178c2f080008257 0x6262b08734830f 0x4ae2ae812b0ed5 0x2fc277c87d074d) (w 0x554183874909ef 0x178609587850492 0x18342f1c6a30c3d 0x1f1c07e83a68bf3))) (q (q (w 0x17840c4460d817e 0x178621688708313 0x62230fc0bb01b5 0x55443f41898aba) (w 0x1d442bd85c10856 0xc1c0c485cb0256 0x170412488bc8b83 0x182a2e0c1890b96)) (q (w 0x18ee32a860b8d5e 0x1164378464381b2 0xfc44946bd8dbe 0x1b3c0948071023e) (w 0x1a0c232836506da 0x1bdc33b85fb0c0e 0x10ac22c88590e8a 0x1d2a39ac45f060e)))) (q (q (q (w 0xc1c39a881f89ee 0x217e15682368e6b 0x1d1438682b51101 0x1944320885f0e96) (w 0x19dc33d85fb0bea 0x72c39a87af0172 0x94c0b981d503a6 0x55418382490d7a)) (q (w 0x17042b08727007a 0x4ac0c485b50b8e 0x10ac43788588beb 0x19ec124874a8cf7) (w 0x17d41f980950c1a 0x16d42b08727060e 0x20f438a45f58312 0x17d4124873f04a6))) (q (q (w 0x5542e085610e4e 0x16b20c4c12b0312 0xf2c2b545c18ada 0x4ac25681890beb) (w 0x19ea095c45f070e 0x2e437b418987ce 0x1d44215887e8d7b 0x20c444883188e6b)) (q (w 0x1ebe256812b007a 0x1ebc41ec88d0ed9 0x12c40e9816d0b82 0x21be0db829e8f5f) (w 0x72428382a91135 0x1d9a438c59b0b3e 0xe8418c834f0a8e 0x220625884ad007a))))) (q (q (q (q (w 0x9fc37d88610dc5 0x7b417682ef056a 0xd6c1ab87110da2 0xdb4393831910c3) (w 0x924328868308ca 0xf40b9823d0482 0xe84183842b1096 0x8f42e088810eda)) (q (w 0x12c401e87af02e6 0x6a43d5484b8e9a 0xc641a786c10406 0x1ebc257803d0742) (w 0x1b0642584b1095a 0x207a3d7c88910fd 0xc641ab884d1116 0x1b040b383a1060e))) (q (q (w 0x1b06258803d02aa 0x207e3af83c50ec1 0x12b42b5812b0d82 0xf1444387608d83) (w 0x74c3af85c10ad6 0x1b0412a824b02e6 0x12c4256803d02aa 0x19dc42c46c18256)) (q (w 0x4ac3af46778bf6 0x212e21587608257 0xcdc43fc403064d 0x21fa440c39b0732) (w 0x841cb8887882a 0xeec44080770012 0xf418883c506f6 0xeea425c4211096)))) (q (q (q (w 0x9043b0888986f6 0xa8c1b688609117 0x194434182ed08ca 0x159c36046778cee) (w 0x7b433b872690c3 0xe8418c8711060e 0x211233bc7670e9a 0xd5c1da85550ade)) (q (w 0xf433b888b0ec2 0x212c2e385cb095e 0x9040b386c10256 0x11920b3c8610472) (w 0x9fc39343b58a52 0x22d42fd865105d2 0x554371873b055e 0x1d822fdc5cb0e9a))) (q (q (w 0x17ec20c87d306f6 0x55418387af007a 0x172c0b3812b1096 0x11643b045fb8d82) (w 0xf1439a83070e76 0x55418381670bf6 0x59e09586c10b96 0x22a222cc4f70f0d)) (q (w 0x22020b3c6c102ce 0x17ee18c83c506f6 0x62618381890ec1 0xe641cf837f106d) (w 0x159c01e88070312 0xf440385fb0622 0x1b0409581671152 0x626124817282cf)))))) (q (q (q (q (q (w 0x118a2fdc2530e21 0x48c37d46778d06 0xf9c08381010bc2 0x16c42b387610732) (w 0x12c4183854d0af2 0xc641ab832502ce 0xc0c24a4101807a 0xdfc2f0c009020f)) (q (w 0x88c15081010aaa 0x12bc25682510436 0x65c0c98167100e 0x40601e81d303aa) (w 0xa8210dc20b0bc1 0xf141bd883904a2 0x59c01e81010622 0x352080c1970326))) (q (q (w 0xf5c2aa820b1082 0xe6c1dd8337064e 0xf141bd88270732 0xf440384af0622) (w 0x20f441846c182da 0xd5c25885670b62 0x2239ac03d0632 0xdfc11587af8046)) (q (w 0x201c1cc839f0aa6 0x5b40e9803d0e6a 0x86a3e9c6c10202 0x414036421b843a) (w 0x150c3a6861d00e2 0x241bf839b091e 0x8ac0a088b102a2 0xf9c20f87350436)))) (q (q (q (w 0x12c425681550fa6 0x59c1298807095e 0x74c0ea85fb08be 0xc84080816d0396) (w 0x1b0418c834f064a 0x36a080c251007a 0x4040c441058c76 0xe9a080c03d04a6)) (q (w 0x99c1504189815a 0x404095421b836e 0x4ae16d85b28203 0x1daa2a1c09701b9) (w 0x13dc3c2416782ce 0x59e2af816689ef 0x17ee1d487ed08c9 0xe7a30ec0b90df5))) (q (q (w 0x10ac390463b8606 0x83c2aa46c18e2a 0x59c393473586fe 0xdfc40941018202) (w 0x1f4e15e87de82cf 0x1dba3efc5610ef5 0x38c08547ed8ac2 0x9c4137855481c7)) (q (w 0x17e0ea805e84df 0x1b4a138c1eb05dd 0xd5c18c4827808e 0x20de43a85b11063) (w 0x74e01e817303a6 0x21e241cc55f0e59 0x15ac41c83c90aba 0x20e427b87489073))))) (q (q (q (q (w 0x13de18381550ada 0x16aa117c22f05d9 0x74c12984f71062 0xf425884ad0202) (w 0x8dc3db80d883a7 0x74c18888a689ef 0x74e25884af095a 0xf40e9823d106d)) (q (w 0x11620e9c4b1095a 0x1d2c183856b078e 0x4040e981550f22 0xf243ef4459895a) (w 0x116412487370ad6 0x40425681d30f22 0x116619c849283a7 0xbba257c4dd0a59))) (q (q (w 0x157c3c746438c86 0x1db42df87628f6f 0xbba0e9c10103a6 0xad42cf47df850a) (w 0x25436f4831886e 0x20e627e859a906f 0x12da357c6af0d89 0x43a41ec4c9090a)) (q (w 0x14640cc4841809e 0x212e21f83b8908b 0x21861c084390771 0x21d606583830779) (w 0x1b4243cc0cb0011 0x1ae432f4881808e 0x222e1ac85208cbf 0x1eb2446c4850969)))) (q (q (q (w 0x1abc34847ad886e 0x1a4e35186928d23 0xe6a351c4430901 0xc1c25d46af891a) (w 0x224e07082729123 0x22223f3c7e70749 0x130c3b248898786 0x228e2ac87789137)) (q (w 0x12da453c4e50b1d 0xcd424140338066 0x22b619f80529153 0xefa135c26b0001) (w 0xb6416948b18882 0xb6635f85a085a7 0x10dc15a84fd05d6 0x22ce27e852c85d7))) (q (q (w 0x1b5245ac4fb0b65 0x155245bc1ed03d6 0x197432d48b984ce 0x10dc3f388308cb7) (w 0x6a60d482028fcf 0x22ee3b381ef0da1 0x66245ec40b0731 0x12ca45fc2930512)) (q (w 0x12242c648c1890a 0x231e40c82ec918b 0x23263a482850dbd 0x16c42d785131109) (w 0x1dac14286e29197 0x233e2628766919b 0x1634468c54b092d 0x66416a85ae91a7)))))))) (q (q (q (q (q (q (q (w 0xd843e148d5910a 0x17e01a805e8f87 0x210dc5850435 0x179400045ed8bda) (w 0x62f580008bcb 0x642009c5f70025 0x189c0c845eb8c4a 0x64631581908bef)) (q (w 0xc7a312c667063d 0x19b418f46278cd6 0xc7e337831e8c57 0x1852307c68b0c1d) (w 0x197430946158d16 0x4e32e80128c27 0x18922f5c6b70bd5 0x1ae42f246258d6e))) (q (q (w 0x17de35c85f68bcb 0x198230bc6a90c2d 0x1a64000465d8d52 0x64634c81908003) (w 0x198a313c6990c4d 0x1a042f646618d02 0x18ae340862a8bdb 0x1802326c64f0c99)) (q (w 0x193c32346018c9e 0x15e00180568c8f 0x8ca327c2ad0fad 0x199e36486638f52) (w 0xba2335c1b70b21 0x76416f466d9032 0x19be2b6884d0b5e 0x1cea340c37308f1)))) (q (q (q (w 0x1652345c6fb055a 0x6b440746998832 0x16ba0d6c5950b22 0x7e40cc46a98ada) (w 0x2c42f341ff83fe 0x1ae6212859e8d6f 0x235e1b38369063d 0x8da46cc54d0779)) (q (w 0x24406e48db82f6 0x119c400853291bb 0x237e10488929003 0x216a470c1ed05dd) (w 0x216e2b7844d0702 0x21e1c180c9010d 0x27e04f80df0416 0x138a06fc1ff0d9d))) (q (q (w 0x118a34ac62b0d2a 0xfa421286b90fde 0x2396058823291c7 0xfa4473c42508c5) (w 0x23ae0b1818091d3 0x1642476c1410455 0x64432248ef8ae2 0xb3c3544645850e)) (q (w 0x6000860491e3 0x14a302c3ed11cd 0x56c25248e78676 0xaf421885a091e7) (w 0x23de053839891eb 0xcf42c848f98832 0x23f604585ec91f7 0x119a47fc5bb0d51))))) (q (q (q (q (w 0xae42cf490186d2 0x1ade05d86b68573 0x8ca46dc8db01b5 0x5ec06d4903816e) (w 0x241e3ed859e920b 0x242606480cf0011 0x168243cc0d310f1 0x1fda0dfc1bf0386)) (q (w 0x81c12d41c38b76 0x1894338490b8456 0x16dc426437186e2 0x243616d86a88ce3) (w 0x214a487c5b70d51 0x404e491183ae 0x11404c80dc8003 0x244e30886b4813b))) (q (q (w 0x151a319c5e70c65 0x173c3a249158a16 0xfea39cc7490e72 0x179c33f808f0116) (w 0x164248bc6690c4e 0x246e11589198a9e 0x1d5a48ec2a90b3d 0x1e7a48fc5b70b76)) (q (w 0x247e48f875d0b9e 0x1e743ad85c50f49 0x244c2b245c5923e 0xe72489c0db0f4b) (w 0xd242cd491f86f6 0x90a490c42f08ca 0x10430f492382da 0x3742fc81848c3f)))) (q (q (q (w 0x24960b882428bf3 0x249e1bd80a70739 0xbbc40cc8190ac9 0x24ae06882429253) (w 0x24b61cd8337083d 0x24be14c84ed0fed 0x90a498c5b70fd1 0x794316493382aa)) (q (w 0x5b425a493583c2 0x192c15f49378a1e 0x24e643c83ba8c97 0x16dc49782d30b5d) (w 0x196c174492f8ada 0x24f61bd83c09277 0xbb249fc91d1009 0x185408942d985b2))) (q (q (w 0x25063da82328227 0x1efa4a1c4fb0b35 0x15c42c747bf8c7a 0x214c276858e928b) (w 0x109431549478332 0x10943344949885e 0xf141cc4425885e 0x115437d494b86f6)) (q (w 0x1fd4231494d8eda 0x253e2da87f68feb 0x6624a8c3f908c5 0x1942100c20103f6) (w 0xabc4a049539282 0x12cc0eb81729283 0x19441764955896e 0x8ba4abc2af1282)))))) (q (q (q (q (q (w 0x76428f495982b6 0x2576354884d12b7 0xbb247dc8fb129d 0xf5c2bc48299052) (w 0x25861c1800892bf 0x1fbe23187ef0b35 0x1f624b1c051021d 0x16b24b2c4eb082a)) (q (w 0xb624b3c51305ba 0x25ae2188969856a 0x8aa4b6c5bd0ad5 0xf542aa496f872a) (w 0x25ce05b86fe92e3 0x8ca4bac3530a41 0xc324bbc0b7055a 0x79c177430d805e))) (q (q (w 0x25e622583b883cf 0x12d242fc0b710bd 0x165c0e9c4b303a6 0x25f61ac831a92f7) (w 0x1fc07944a98952 0x25fe34486b281e7 0x1bc038801500a5 0x1be2e6858c802b)) (q (w 0x102c1cf407189ca 0xc601880329303 0x5d2019c82d08c5 0x20b601e81d70962) (w 0xc6a4c1c5bb0b81 0x1c2a4c2c3bb06ae 0x53c24949878ab6 0x123c1ce498989d2)))) (q (q (q (w 0x12cc08084b49317 0x263624284928203 0x263e26484850921 0x264606380cd0011) (w 0x128a4c9c37b0779 0x106416546918d22 0x12140804995852a 0xc8420e49978992)) (q (w 0x202e1e1880a883b 0x4224ccc40b0b29 0xca08cc119023a 0xe9a08ec3eb0846) (w 0x12142aa499b817e 0xe5c0108398933b 0x268604980d8933f 0xe224d1c2ad05d9))) (q (q (w 0x17ca1c4c09507e6 0x19f21f9c42b055e 0x144c2d845f38cc6 0x26962b685b28cc7) (w 0x16524d3c50b0b55 0xa542c849a9852a 0x1fda4d6c5bb1357 0x115c2d849af89ca)) (q (w 0x10642c949b18a22 0x1aac3d9899a9367 0x15b4149858e936b 0x15b441249b789e6) (w 0x26ee279894e9373 0x20924dec56d12cd 0x3f406c48258b92 0xeec1ab83bc81fb))))) (q (q (q (q (w 0x27061e283ba937f 0x252a4e1c0fd0755 0x1ea43eb49c58832 0x1aa24e3c3ab0cfa) (w 0x19d41c449c98b6a 0xe2615782e90ca6 0x19d61cc83370735 0xba2496c92d0731)) (q (w 0x16fc2b5495392a6 0xab406189c69397 0x2736266856a938f 0xeaa4e7c4c90ad5) (w 0xaf448143ab817e 0xee401d83ba857b 0x33c18983be9207 0xdec1e2890293a3))) (q (q (w 0x44430a864093a7 0x44605b8977055a 0x12cc0b7835d0a41 0x33c1e04615896e) (w 0xf1c2e9856a93ab 0x22c41df861513af 0xc5c25b8039078e 0x276627284929163)) (q (w 0x124a4edc12d08f9 0x12242b549dd8446 0x16ba3eac7d51302 0xf024c0c5ab12b6) (w 0x9942c843138626 0x2786149859093bf 0x240a4efc9df01d5 0x22a42ca49e38a9a)))) (q (q (q (w 0x251627289449153 0x13e24f2c1cd0a89 0x121424a49e78372 0x206e21c881a93d3) (w 0xf924f5c5d11011 0x16c24f6c43b0ae6 0x224f7c35106a6 0x15342c649f19206)) (q (w 0x27d6157823293e7 0x6dc27c49f7817e 0x27ee1c0890293f3 0x16724fec1ed0a61) (w 0x2b411949ff855e 0x280e14d88029403 0x15024dec5b71379 0xd642d54a058a2a))) (q (q (w 0x28262168462940f 0x1512505c31b0771 0xe041dd4a0d93de 0x28464088242941f) (w 0x1632509c5cd1005 0x28562b684e50b6e 0x249250bc40b072d 0x185c0b149258546)) (q (w 0x6c60d881529433 0x258246fc2d511bd 0x25861df83bb062e 0x42620880510211) (w 0x54a50dc3c90ad5 0x12440d78a1d8046 0x16342a58493143f 0x28862e384e51006))))))) (q (q (q (q (q (q (w 0xb821f8c3f10fdd 0x206a511c37f0146 0x170240dc3ff0702 0x2fc1194a2585a6) (w 0x662514c7b5144f 0x16442c681b704c6 0x25e61c089789457 0xc3a516c4f5092d)) (q (w 0x10ac1d24a2f868a 0x28ce36487c89463 0x22323f3c0b90fcd 0x1e9406c488d82da) (w 0x28de02380dc946b 0x28e631f86930945 0xe9251dc1510609 0x53c3d5487d90fa))) (q (q (w 0x137413a8592947b 0x119c299892907ce 0x1a4251fc1f106da 0x16c2348c7c909fa) (w 0xc12520c4fb0842 0x139c1824a438672 0x291e1ac8318948b 0x25ea0c4c3070311)) (q (w 0xfbc4804a498a16 0x292e2db88a69203 0x1806024860111ad 0x263a526c5c91435) (w 0xfcc5184a4f871e 0x120a529c0bf14a3 0xad41744a5586a2 0x296619583fa94af)))) (q (q (q (w 0x1192449c20d1125 0x13345244a5b86ca 0x297601183049493 0x22f2454c40f1151) (w 0x279a52fc37b0786 0xdec4e049e7867e 0x26de2dd89b69383 0x23ea084c1370211)) (q (w 0x17242b548fb8ada 0x23ee2da88fa94c3 0xc7a510c4d31441 0x23f2531c3e907de) (w 0x104c50148fd8122 0x246c2a6898a9407 0x10644c5c5910b2a 0x1c42532c0a70536))) (q (q (w 0x16e44264a679136 0x29ae0ad823494d3 0x203207ec0fd0749 0x124a203c56f080e) (w 0x29b627288a70a96 0x2972537c3390b29 0x29ce2498a71866e 0x1552319c63303e5)) (q (w 0xa642ca4a758ada 0x2cc1d24a7789da 0x29ee060823494f3 0x15520e3c1c70a11) (w 0xfe436b4a7d8b46 0x10dc1d246cb8d96 0x12ea53fc0c30daf 0xdb43b34845908a))))) (q (q (q (q (w 0x295652a847c86db 0x285a540c5b51099 0x68434a4a838786 0x166a542c52b0a62) (w 0x2e436b44338866 0x2e421a83a48daf 0x2a1e332830e886b 0x118a544c4f30b19)) (q (w 0x15aa545c4650656 0x189c33f4a8d8b8e 0x1b2233fca590c4f 0x61c2fe493b9276) (w 0x2fc07e41878092 0x2966135831e8bfb 0xba417782a51269 0x43408b810e951f))) (q (q (w 0x45e19b8a6e821b 0x1b92537c54f0b19 0x43a372c09b0126 0x3f2548c1b9036e) (w 0x65c14f4a938172 0xc5c25b4a958326 0x19a254cc169152f 0x1e9a54dc4290846)) (q (w 0x1e9e15682330ffa 0x12d2448c1551121 0xf42594a9d898e 0x19741874a9f896a) (w 0xc5c4ea4aa18cd2 0x2a8e0ad823093ab 0x2a964e9837b1415 0x2152553c4e11009)))) (q (q (q (w 0x9ac5434aa9817e 0x124c50e8490950f 0x30606083a49557 0xea24abc0bf12ad) (w 0x19421f9c42b07e6 0x1592483c2ed120e 0x103423f48c7918e 0x2a0e1bd8a82955b)) (q (w 0x2abe205837b133d 0x1ad43d4815b108d 0xc2c06283a6908f 0x211e4238564818b) (w 0xbba558c5011009 0x20d45134217842e 0xabc33385a09567 0x213a333c42b017e))) (q (q (w 0x199c21583f3093e 0xbba1f9c0bf055e 0x1afc17347f58fea 0xdc18d42e78f92) (w 0x213e00f81528d7f 0x24d21d5c42b0755 0x1adc06c4ab58bda 0x2ae6154859c956f)) (q (w 0x17b255dc3450745 0x2afe06e8abd808a 0x235a292c5250b35 0x2b06231846507d6) (w 0x2b0e05980bd04d5 0x14aa562c8d708c9 0x20e20d0c5310342 0x2b263558ac78fb6)))))) (q (q (q (q (q (w 0x9e05f80270469 0x2b2e15982a90c59 0x15921a4c3491009 0xf9c233466d8cda) (w 0xa40178182959b 0x24cc0c04acf861e 0x9ac18583a69267 0x26e43cc4ad19586)) (q (w 0x26e63c486eb0f2e 0xd361d1834d0b35 0x10062008411064d 0x280a208c0470309) (w 0x7b40c14a038b9a 0x2b5614d87fa95a7 0x127e2ce849f046d 0xbe40d685e90485))) (q (q (w 0x15b44d645e98ba2 0x2b5e0b884b6935b 0x4600680110309 0x50e0a1827d0431) (w 0x125a2f4c9190bd1 0x142c460491989e6 0xac43144ad9898e 0x1fac3c742a7854e)) (q (w 0x1c123c7c7910e5a 0x173c3a94adb921a 0x6c0d84add8b9a 0x12142858a9c8037) (w 0x129e0ad84a68363 0x1d043a982450e59 0x2b7e2a58490953b 0x54a570c4c70921)))) (q (q (q (w 0x12145704ae389e6 0x23ae0d188ea95c3 0x1d4a572c2ab0c59 0x1a84296478f8f1e) (w 0x198e16e866295cf 0xb740cc4ae990a6 0x2bb627987f695d7 0x18b24f4c4cb13d1)) (q (w 0x24c2577c27704fa 0x27a2574c5b715d2 0x7f40cc49e98296 0x3840cc4af183ee) (w 0xa3c087810b009e 0x4b409c86f8809f 0x43e4f6832681c3 0xb4616b82d10331))) (q (q (w 0x1aa42e0835d08b5 0x113c22b832693db 0x2bc4289854495e7 0x163c199828d10a6) (w 0x2bd62b684eb0b1a 0x16dc57a8af315d1 0x2bde429859095eb 0xc7a160c2c10331)) (q (w 0x23a45458ac3068a 0x2be6215809908ca 0x66257dc0770011 0xb1c1604afd84e6) (w 0x23c04c826a8583 0x17341b9847e858f 0x2c06282852c95ff 0x1f3c26a84e515bd))))) (q (q (q (q (w 0x2c0e063800895bf 0x1bba582c88b0969 0x227c29846ef812a 0x2c1e04a86e8913f) (w 0x1a241d28af90745 0x25436c4af98be2 0x1fa62da87e89613 0x2c2e2f886c71071)) (q (w 0x1eaa586c19b1009 0x143c25a4b0f8292 0x66444288de9623 0x30c216803291bf) (w 0x2bfe2238afe9627 0x7dc58ac5150a89 0x124a58bc8530b16 0x66258cc4e509aa))) (q (q (w 0xcdc1824b1b89e6 0x12545218492963b 0x1a9e32d86a6963f 0x125424980211485) (w 0x1d262ae87489487 0x36a590c55d0ed5 0xc242fd4b23804e 0x2a9a2fdc42906ce)) (q (w 0x12e43ca4aa789be 0x190430787c68f2b 0xbb2592c0bf0466 0x17cc1d24b2783c6) (w 0x2ca62ac87688be7 0x2ca2595c51d0b65 0xc144284b2d84a6 0x2cb65968726965f)))) (q (q (q (w 0x66258cc4851631 0x78c5804b318412 0x2cce1c2899c9603 0x2a4a59ac1550469) (w 0x179c1534a93885a 0xb5e16b8242966f 0x276a59cc7d30e0d 0xc2452c49db8892)) (q (w 0x103c193430b8616 0xa945724b3b87fe 0x146416e85c095cb 0x2cfe1ba8326967b) (w 0x16425a0c7a913e9 0x250c0804b43851e 0x55418384ee9287 0x11fa277c4b50966))) (q (q (w 0x4825a2c357069e 0x48628d835d06c2 0x16bc4dbc9b70589 0x16b41ae86a8968f) (w 0x291c4aa4b498ada 0xc1c0aa883c9697 0x2d3e1288726969b 0xf4c1934b518ac2)) (q (w 0x2d465a8874c96a7 0x235259acb351079 0x1aa416e885315da 0x1041b3891691ab) (w 0xcc232890111d2 0x19f4308809901b6 0x10ac1d287b30d06 0xa4c1488a1c91d3))))))))) (q (q (q (q (q (q (q (q (w 0x47a50ec4910926 0x1584399411f83b6 0x1244571849495db 0x149e293859a95c7) (w 0x150201cc039096d 0x22fc17c4b5589f6 0x25164a2820096af 0x260a5acc8cf0e21)) (q (w 0x260e4db88bf0a32 0xb2c35483d313d9 0x146425a4b5b936e 0x2c660a58b1896bb) (w 0x2d7e38c84c50f25 0x12da5b0c6c91071 0x10ac3ee4b05960a 0x2d9621585fc96c7))) (q (q (w 0x1f140cc811f096d 0x2d8a08fc20d0472 0x13c43fb4b63817e 0x28e651c823496cf) (w 0x1c325a8cb510ed1 0x15645a84b69848a 0x18d631a821896a3 0x2d760cc889d16b9)) (q (w 0x6625b5c4ed0331 0x72c2a04b6d85aa 0x6625b8cb1116df 0x144c51248939126) (w 0x14fa5b9c28f053a 0x75c5b74b758a2a 0x2dde579890c96df 0x134c2428a73131d)))) (q (q (q (w 0x2bae16a8aea94e7 0x152c2b889370331 0x124c08b8a5c96f3 0x171c453854b0922) (w 0x263252ec4d309ca 0x152c4a1498d898e 0x2dee28c8a249287 0x80a28fc51f0b81)) (q (w 0x2df6039806b039e 0x47e1688551023d 0x2b6e210842d15b5 0x224a58dc5711635) (w 0x224e2c984f305a2 0x106e278841b0b19 0x2dfe2c6854b1555 0x1a525c0c62f1589))) (q (q (w 0x10406d4b83865a 0x6142608162970b 0x186456581a302fe 0xbb417785ed0566) (w 0x196431080bd01ae 0x255c047809911d2 0x2d440f6857b15f2 0xc5a5408f8856)) (q (w 0x5fe31c81428133 0x1652310c29d1375 0x18e614785911636 0x27f228fcb490a3d) (w 0x5b416b48e99706 0x2b8e1828ae29377 0x2bba57cc1af092d 0x104c31c4b1b83c6))))) (q (q (q (q (w 0x2e0e28c888c8c73 0xab41588a19054d 0x13fe27f8ab0854f 0x21604283e10709) (w 0xf8610685ef04e6 0x2aba473c01d11cd 0x12fc4594a198786 0x2a961e28aa4955f)) (q (w 0x2dca46fc28b11bd 0x145c0904ab18b6e 0xd1e1a38aba8243 0x2cd2449c28f1125) (w 0x183430383070f6a 0x18363a580bf0f8e 0x16441048971064d 0x15b4429819911f6))) (q (q (w 0x25ec28b85190b6a 0x13242428a3d0c1a 0x25c615182328c1b 0x108430386a90f6a) (w 0x16d42fe80bf0f8e 0x218c455860c8bfb 0x2cd642a86068c1b 0x1d2c0ad80bf01b2)) (q (w 0x19ba5b9c7990e42 0x17f439d466f91aa 0x108446a86f28bfb 0x22ac2fe8b72970f) (w 0xb544a345fd8c1a 0x112622488d485ab 0x229a306cb13170d 0x2c924a3c4e513ba)))) (q (q (q (w 0x2d445b9c73b055e 0x2daa2fec5fd1156 0xa3c2c885950ae2 0x17f412988629157) (w 0x2dae2a782428bfb 0x14b25c3c54b0b25 0x17f43b44b89834e 0x13f42608a388bfb)) (q (w 0x5645434b8b82b6 0x1b7c52986f082b3 0x56c42446df812a 0x1c3404787448de3) (w 0x1a0c562408f8e96 0xe9401987b307d2 0xb1c308861e87d3 0x2fc1d283e90cfa))) (q (q (w 0xa6c1c38a5c87d3 0x1db233ecb510dbe 0x19f404780bf14a2 0x218c3b1824916a2) (w 0x17d2047c7690bfa 0x17d62da838709a6 0x118c37b842111a9 0xbb432c86891412)) (q (w 0xc9c0f68b490546 0xf9c20d84070e8a 0x9242da856d101a 0x218c5a885fd106e) (w 0x10b446a87048cfb 0x2d2415185f30842 0x15b420d8407064e 0x14b22f9c0bf0b6a)))))) (q (q (q (q (q (w 0x1a8411b80db02fa 0x195432b87b50c16 0xa8c27d82ed0ca2 0xcc21089c9109a) (w 0x17cc05f85b503da 0xf9c5a883a10bea 0x1fdc26e856d101a 0x2c222f9c5b50536)) (q (w 0x16d4210842d11aa 0x2541f486ec8dbf 0x92433e85f30dbe 0x218c2fe83a10bea) (w 0x16d433743e9811e 0xf9c30680328be7 0x25405f86db101a 0x15b42fe82490e1a))) (q (q (w 0xfa404785b510c6 0xb7459540958ed2 0x145c4bd43e988ae 0x23b2306c4850992) (w 0x178c2f981810412 0x8dc43e863f0842 0x18343c4815b0982 0x106c1938b490546)) (q (w 0x2c1c05f829b080e 0xb942da856d0112 0x17d43c581ed0e82 0x218c1248b510742) (w 0x2543c687170bfa 0x146c0e9408f811e 0x4b423f4095864e 0x12cc37d8421069e)))) (q (q (q (w 0xc9c28d87d30fba 0x2d442e48095055e 0x8da04ac0bf0826 0x1d9c0ad87c90c7a) (w 0x1db4157876503a7 0x101c5a880bf012a 0x1c442e488250a96 0x1654278848b0c72)) (q (w 0x104c501829b1236 0x2243ff88330b92 0x256431808f0bfa 0x2542b688251065) (w 0x23e04785fd10c6 0x1da204ac50505b1 0x28a4328408f811e 0x171c4e6440785da))) (q (q (w 0x23c04d8b2c8a0b 0x146c18c408f8bfa 0x1c5c26187888137 0x12fc261871a8bc7) (w 0x1c5c262878a8be7 0x1c8426187988beb 0x23e2ac808e8bfb 0x18e62428a1f1319)) (q (w 0x13ec12182a30b41 0x2b425b84b90aa2 0x1f6c42c83a5060e 0x66231ec42b0f66) (w 0x1642337c85311de 0x12fc3b2467d8a96 0x286c3b144bf8ece 0x18b236fc7690ebe))))) (q (q (q (q (w 0x3f204acacb012a 0x9f404a474b8166 0x28bc1d1427784ee 0x2c6c13b47c98cc2) (w 0x1f7605e83a484ef 0x106437147ff8f92 0x172436f480d8b22 0x5fc36448258ec6)) (q (w 0xb642f6859b1596 0x1040f6842b0e96 0x10cc5c0417f808a 0x205c3ed868d0286) (w 0xacc30486070c22 0x5fc16c80dd0552 0x293c1e5417f8856 0x20ce28284e51442))) (q (q (w 0x20320bfc1ed02fd 0x2172406c27504fe 0x243410c8af30282 0x2e432986fb102e) (w 0x16d4406864305de 0x1d7c0bf876d0ada 0x20cc3b381ed0e76 0xe8422f899709f6)) (q (w 0x5fe2648485011e 0x28844198a1b14e5 0x190e26485c709ca 0x1324047817f1049) (w 0x1c9c38882e504ba 0x97644f846482ff 0x1c92050c0a102cd 0x1cea0b3c7230496)))) (q (q (q (w 0x5fc3a6880d8496 0x20ce20c89a882ff 0x1da241bc9830595 0x7c1cf417f82fe) (w 0x6b200fc303020e 0x1e7a0d6c2f903f2 0x1e9406e484995b6 0x1c8e2ad87228f4b)) (q (w 0x19ae2b6866b0fb1 0x1c9a44fc55b0e49 0x5fe0bf88ed8ab6 0x1cda477c55b0e51) (w 0x5b40cc491b8ab6 0x26a627989989307 0x280e2e685b70f21 0x2b2c1748b1b05d9))) (q (q (w 0x16e02d8124943f 0x28be27882ff092d 0x6b2527c55b0e59 0x192a539c5d10816) (w 0x7340cc41918322 0x5fc12687688c97 0x7a4565417f8e76 0x12140a68106958b)) (q (w 0x5fe476817e95b7 0x2c1e13c82810c59 0x2b161748ac505dd 0x287c562818f15dd) (w 0x287a584c5ed143f 0x5fa50fc42b0f92 0x2fc4154b1b8f8e 0x8640ce82ee9057))))))) (q (q (q (q (q (q (w 0xbc4cd419d84fa 0x674314861702c2 0x182440b81790936 0xa9430786590f66) (w 0x1ed411a8a270556 0x5fc05f8b1b0c0e 0x586215882a805f 0x1da2017c02f0e99)) (q (w 0xbe476802f04aa 0x1c9a30bc2ad1565 0x8b412b402f805e 0x962415c02f02fe) (w 0xbe0bf802f045a 0x1b7a12cc3c9139d 0x172c04788ed0992 0x1b7e017845f1056))) (q (q (w 0x181c58dc7b31461 0x2cb65a488869657 0x1d7c2e5876d106e 0x181c3da8a270546) (w 0x2fc3b18b6501b2 0x20ac017817f011e 0xca4402402f8dbe 0x9662e4825882ff)) (q (w 0x1b8236fc4191685 0xd6419340e181c2 0x227417f84b7096a 0x15342b8856f073a) (w 0x1f12370c4cb090a 0x2c22415ca6f0a7a 0x20de04680970082 0x23404b80bd1611)))) (q (q (q (w 0x2c262ad876894df 0x1c9a04dc09b096d 0x2f45c24b439612 0x2d9605f8a3096a3) (w 0x2e0639d824d1685 0x61233bc42b0ced 0x9643b14217842e 0x224a5c6cb43170b)) (q (w 0x5b437186fb0832 0x24c264863d1286 0x2c6c05c842b0fb6 0x1d9c41b87108c7b) (w 0x1d34303865101b6 0x15a440948378c7a 0x64c4dd8553023e 0x1c1436a8129009e))) (q (q (w 0x29bc3a6404f8dda 0x11941f3836d009e 0x20dc05680b908c6 0xe8431e86510d06) (w 0x117c04985970112 0x2d0c01782570856 0xe843218b8d1702 0x2d0c4068b811686)) (q (w 0x47e047875e809f 0x9543a6404f809e 0x36a1b6c0bf14a2 0x5641d545698c0e) (w 0x56605f87b310aa 0xb0c17181d9132d 0x1b4409a81ad1522 0xd0c0ac86071132))))) (q (q (q (q (w 0x15bc1ce8117064e 0x20cc2c8854d0ae2 0x1c443718419052a 0x29441b6874d0b96) (w 0x165c044849b171a 0x23404b80931686 0x13c05f822d005e 0x9e404a404f823e)) (q (w 0x25656281ed0502 0xbbc17482a91269 0x13e0278726826b 0x5662b68b3d0dbd) (w 0x1b7a14ac1c9095d 0x15b420c866b16f6 0xdb628b883a85c7 0xeae3868027030d))) (q (q (w 0x85a257c0bf0d79 0x1db210bc65b0c46 0x24c371404f809e 0xb8e2da82e30c7b) (w 0x18f2321c4571501 0x1d4a0acc5b502b2 0x185e38087410c2e 0x16d44cb85190dbd)) (q (w 0x164413a86170ada 0x5643718419132a 0x13c2b685b505c6 0x2c24017809304b2) (w 0x13e393802f823e 0x47e0f681f10d99 0x56608f88b70e35 0x16442c6820d10dd)))) (q (q (q (w 0x1aa0f8cb6b0486 0x186c10c405580aa 0xa4c5bf420d830a 0xb8e269896c84b3) (w 0x185e201837d072d 0x116a30dc9b71691 0x16c4201858b141a 0x3f222dc513142a)) (q (w 0x1af605f863d8126 0x1b3627284c70c71 0x22fc162820108b5 0xe8422f82930512) (w 0x3b60768272858b 0x9ce2b682c5114d 0xc9c0cc844f0cc5 0xb3c4d882930512))) (q (q (w 0x1faa162c965135e 0xb3c1628731165a 0xb3e4b78496858b 0x155222dc7b50c9d) (w 0x6ac2a2464f86fa 0x442276c35109da 0x65416f407580ea 0x144432141118326)) (q (w 0x18d631a80dc85bf 0x20ea321c38f0921 0x204e3e78adf0ade 0x14341c787d11075) (w 0x14142728997131e 0x1f4628c8996871f 0x20ce24b884f0739 0xa2445f82011629)))))) (q (q (q (q (q (w 0x2894276884c8403 0x10ec4d342898a22 0x102c50a891a89db 0x213e22b8662906f) (w 0x102c437ca150ed9 0x2bc450281989133 0x13942a58571161e 0x102c3e7881309aa)) (q (w 0x221c2ad878e9027 0x1e444db8b490af6 0x156c398478f8ea6 0x102c3f588ec9287) (w 0x48c03f80f092db 0xc5425d40f1824a 0x2aa091c51b02de 0x152c4ee496f80ee))) (q (q (w 0x13943e788031442 0x153450b49af89a6 0xf2420587d493bb 0x15bc46286168fab) (w 0x164424489dc8c2f 0x285a244c40b1332 0x102c41d886713e6 0xf242448a4c918b)) (q (w 0x1d9c260876493bb 0x281653b866e93e7 0x2db2139c2c504e5 0x2ba250bc9b1109e) (w 0x2c1c5474a21889e 0x2a3e1fb846694df 0xaac0f0c1e105d9 0x2445614a6f94de)))) (q (q (q (w 0x9ce29182729523 0x28da56fc2150e9a 0x5f42b44a919522 0xb522b4c87d02c2) (w 0xb562b689b1109e 0xb5419388871441 0x1c8438586f312ca 0x81c32789ec85ab)) (q (w 0xa040f3484f8ada 0x24840f3c371100a 0x1a242328a8b0c0a 0x247435a86b30cb6) (w 0x2afa43ec42b0fb6 0x782510c8fd0e96 0x156c13941e18566 0x261a55fc70f0e42))) (q (q (w 0x2d524c3c8030522 0x12f414887ef128a 0x1ab42ad85650e16 0xf9c27284630d0a) (w 0x1c3c55f842b130e 0x1c941398736930f 0x2b7c3b642738ab6 0xa44393427384e6)) (q (w 0x156c3a68803157f 0x806100832695bf 0x1a2456f83e708c5 0x9cc21585650d66) (w 0x200c2a58a1c84e7 0x1cba50ec4e50f9e 0x18e627282910c72 0x299c193850d0a81))))) (q (q (q (q (w 0x10542ad8639128a 0x130c3a68a1d0806 0x13944c38273097a 0x234c114839c84e7) (w 0x1a2452d85448453 0x159449486b303be 0x12f45b88a668c73 0x8a441d85150c72)) (q (w 0x152c272870b140a 0x9d43e7856f0a9a 0x156c437842b1006 0x166c27d8638930f) (w 0x18e62b286ab0fb6 0x1394366872f0986 0x21bc215880304ea 0x18e24c3c9870ab6))) (q (q (w 0x14345b846398856 0x18e425e8a67140a 0x21bc4c382291076 0x152c2a6856f04ea) (w 0x18e627287cf1006 0x2824386845b0d05 0x1c8416a88870512 0xa8c506428987ce)) (q (w 0x130c494866d03be 0xc9c36685110e5e 0xb5613a84e50e6e 0x151239bc51510a5) (w 0x1acc0ef8689112e 0x17f2437c5651252 0x72c1a789ef0972 0x150429f8853039a)))) (q (q (q (w 0xc9c39b886f097a 0x100c1f384e505aa 0x156c1448275082a 0x1fdc3b641cd8c72) (w 0x166a0e6c4e5039a 0x1ab42b284bd16aa 0x1a0c34281df0fb6 0x9d421584630fea)) (q (w 0x12cc533428987ce 0x159425e867b060e 0x1fbc34284fb0d5a 0x229c2a5842b08c6) (w 0x18e41f381cd0512 0x7363b184e504e6 0x1cea139c9910485 0x1f1c37b4289817e))) (q (q (w 0x28dc05f86ce85ab 0x1f1c06f44b981b2 0x12e4031812f05f2 0x16442b88a9305aa) (w 0xf3c1cc4063848a 0x14a4219862a81bf 0x14b216ac2ef158a 0x1a5440284b98392)) (q (w 0x254302862a8a7f 0x186447540959516 0xb450f87c90c8a 0x18e6148874c8bfb) (w 0x2cb4165464591da 0xb2e3878721136e 0xe843ab82c516b5 0xb162ad8645039a)))))))) (q (q (q (q (q (q (q (w 0x108447883a116b5 0x1594359868908c6 0x13142b6859107ce 0x19ee32282cb058a) (w 0x108421688d50df1 0x1594359868908c6 0x16441f3867b0e4a 0xb14262855b0ada)) (q (w 0xb163b686450596 0x30444a800d0755 0x1ecc34480db0f8e 0x1aac35987a90c22) (w 0x2fc116842b0d6a 0x1b1c293882e8597 0xb2c2b283a50be2 0xb2e215871b017e))) (q (q (w 0x156c385852796d2 0x15a605f85688cf7 0x18a367c1cd0ecd 0x1d9402780df0112) (w 0x153441c859f0546 0x1a2423183e70b22 0x1aac35986110fb6 0x1b3c26285650d6a)) (q (w 0x7342b183a10cf6 0x1d3432282c50856 0xc9c1518b4880c7 0xf9c201841510d6) (w 0x215448282ee81bf 0x1ad4355865b0c22 0x146427742c5817e 0x12f42f98b5f090a)))) (q (q (q (w 0xb1605f82c50aca 0x213c1be84870739 0xb4c5bb89ed044a 0x250c42982c50e8a) (w 0xe8433587d909e2 0x18c13a879f0e36 0x9d43cf80df039a 0x28e206fc1cd00c6)) (q (w 0x13ec2f982c582b6 0xb7459e85b10f26 0x1d1405f894310a6 0x108421688490e0a) (w 0x73438d879f01be 0x1814490862a81bf 0x1acc3ed86891516 0x15940f28acb0d56))) (q (q (w 0x121e21589290cda 0x1cc453286ed119e 0x37c38d82750ab6 0x24a206fc063039a) (w 0x1c44277c1ed098a 0x37e06f827500c6 0x36c048808b0755 0x243438680bf0f8e)) (q (w 0x282436d86f308ae 0x28fc1f38419110e 0x1ea4390856d0b22 0x1acc34486b50c22) (w 0xeae2b286b10d42 0xf9c2968a4108c5 0x15b43fb859109ba 0x196c17682a30eda))))) (q (q (q (q (w 0x1ac435081ed0d6a 0xeac2b286b30d12 0x2d6436780df00c6 0x1ffc58340df839a) (w 0x2c0453288390db6 0xd9c292870b05aa 0x196c54584650ab6 0x1aac3ed87b30d6a)) (q (w 0x1acc34486b10d42 0xb565ac842b0aca 0x2abc1d285fd0745 0xabc1b38525012a) (w 0x13bc0f0890708ca 0x188c32d81ed0af6 0x1a8435986890d6a 0x1f6c48e87b30d62))) (q (q (w 0x10ac26285650d56 0x18c36780df05aa 0x29945274063839a 0xa4452740958dd2) (w 0x17d449440df80c6 0x37c3a981ed04ea 0x18c38b81cd0f16 0x13ec40885ac81bf)) (q (w 0x1ac432d86a10a5a 0x15940f6856d0d6a 0x1e2c2fa87170f1e 0x1e443fb84dd039a) (w 0x36a16ac06301be 0x2aba1d5c12f104e 0x15943c486b10d42 0x19bc19380090246)))) (q (q (q (w 0x13c42b780a30152 0x19f44c584dd09e6 0xb12292c5950b22 0x22441d442c589fa) (w 0x167e24280bf046a 0x13ec2cf85991451 0x1ad43d484dd0a5a 0x1ac435086ab0f66)) (q (w 0x2fc16287890aca 0xbe40fc86d28b3f 0x6141618199008e 0x15c41678141029e) (w 0x12142cf858f0a9e 0x1c041d582c50f12 0x188c30880bf14fe 0x159435587b30d6a))) (q (q (w 0x1d4c3968a9d0a4a 0xeac4b882f883f3 0x1ea405f8a7f0e02 0x1aac3d986b50c22) (w 0x7e40ef8a9d0aca 0x1e2c2fa87170ab6 0x1d4c16a80df039a 0x1f7451041df80c6)) (q (w 0xbbc2968b070b32 0x1ecc35082ed03c2 0x1aac358865b0c22 0x7b426e85650d6a) (w 0xb1615788c683f3 0xb444c886231265 0x1f9c2b287010d6a 0x53c0a882c50e82)))))) (q (q (q (q (q (w 0x152c2a782cf0282 0x1cb429281f90b1e 0xb5406f85f50ab6 0x7343c581df03da) (w 0x18c04a80630e2e 0xba40f48ae480c7 0x6fc176409585de 0x1c84360887d0566)) (q (w 0x196c1d085230b6e 0x37e35587db0d6a 0x9d458382950b25 0x3e20e6c92905da) (w 0x184404880dd0016 0xda4400400b8c26 0x24a40e682750c56 0x3ec005804c8123))) (q (q (w 0xda4547404d84c2 0x3ee31383fa81f3 0xc7c5188a9106e1 0x181454584651242) (w 0x7e62e281df8856 0x150a14ac04511b9 0x1f6c49042c5808a 0x1acc34486ab059f)) (q (w 0x784302893e85ab 0xa0432d87db0d12 0x1ad435586b305aa 0xeae2158565090e) (w 0x1ecc3ed860b03bd 0xacc0f386510caa 0xdc40f589070552 0x77e215860508ca)))) (q (q (q (w 0xe942838ac30d39 0x1f6c0f082950b36 0x1a0c32d86110f66 0x130c21581df0d1a) (w 0x19e442c41df8756 0x119449083450d8a 0x1f6c1a641e78856 0x10ac0f386830f66)) (q (w 0xa040f282ee83cf 0x15942618871069b 0x1a1432d87db0d5a 0x10ac545868d0d06) (w 0xfb4048431d863a 0x1a2435a865b07ce 0x159435886a10d66 0x1c64122804e8123))) (q (q (w 0x1aac165870d158e 0x16ec36087210aca 0x1c3c2e7871b0742 0x13a165c45f00c6) (w 0xb2c2f98b5f0a4e 0x1c3c2e785bb0e42 0x1d32165c45f00c6 0x117c03183718b9e)) (q (w 0xe940168aa087f7 0x2cc14a830b0746 0x1ad430883a3074a 0x118c1f686ab0f66) (w 0xd9c2b286b30d12 0x18442bd846503f2 0x1aac3ed87b30d6a 0x7e62b286b30d12))))) (q (q (q (q (w 0x22c0208ad1150d 0x2b0c1d380d901b6 0x184414a86ab0f66 0x10a4211831f0d6a) (w 0x1db20fcc56503f2 0x121e3a6830b8b76 0x2fc39c82451285 0x1140c145078af6)) (q (w 0x199405f8ac302c6 0x14a43e4830f0c32 0x72401685071072 0x1ae421983a3074a) (w 0x165c16a85dd0cfe 0x15ec2318465090e 0x1ad43118563011e 0x1a2435587db0f66))) (q (q (w 0xfec0fc85650d66 0x58e22f80630596 0x60e3a6842b0615 0x58e22f806302c6) (w 0x1a240b181831515 0x117c03185650d66 0x9142b4874482c7 0xdc43ab8b5f009e)) (q (w 0x131426185c50856 0x18c2bd82cb02c6 0x156c397416388be 0x7e6116825a8307) (w 0xb2e21183ed08c5 0x18bc16ac6950971 0xd9c176828104f2 0x196c0f684ef11ae)))) (q (q (q (w 0x119435886a10d6a 0x159435986891516 0xc3e2db876c8617 0x2a2c18587670756) (w 0x1acc34482cb0af6 0xb54583430b8aca 0xc2c06f42d58502 0x117c03185650ece)) (q (w 0x10ac18740df82c6 0x18c06f830b8ece 0xa448b40df88be 0x2b0c06c80db0752) (w 0x201433682610016 0x7340f181e9160e 0x196c2bd88d70c56 0x1ac435086b50c22))) (q (q (w 0x1aac3d980f90596 0x11941b3846307ce 0x2e2b286b30d12 0x4ac58380950e19) (w 0x2a1404884fb03c6 0x1ad432d857b08ce 0x18ac2b686b10d42 0x1594359868901f2)) (q (w 0x2014026866c8053 0x184c0f181e9160e 0x1894301862b0d6a 0x1594359868901f2) (w 0x24a416a82ec809b 0x18ac0148461009a 0x1ad432d857b0de6 0x1a242b68a3f01f2))))))) (q (q (q (q (q (q (w 0x159435886a10d66 0x9e429f40298842 0x7b427782ed0502 0x2c214842d0052) (w 0x148c07c85dd0ada 0x158c2bd82cb01be 0x58c172845f00c6 0x1acc34486b50cb6)) (q (w 0x2e2b286b10d42 0xa6c47c854d1365 0x1b8c2ad87270053 0x117c2b183a1079e) (w 0x22dc177404d89ca 0xd044d9805104ea 0xfa4193883b09e2 0x1c1405f87451126))) (q (q (w 0x19fc1e88435074a 0x1774376856d1576 0x23c2bd8711009a 0xb9422f80630ac6) (w 0x2a2c00586b50cb6 0x118c1f386ab0f66 0x1a24232836502c6 0x4a026c5650d66)) (q (w 0x6940d180450022 0x197c2fb85e505fa 0x2cc05f82bf0c92 0xb429681c9086a) (w 0x164c1d283a309ba 0xbb433f827504be 0x15b438881ed09de 0x148c1b385dd0b2e)))) (q (q (q (w 0x119454583e7009a 0x158c047857b08c6 0x58c172845f00c6 0x1ecc35a86230cb6) (w 0x1a8435986890d56 0x2e00585650d62 0x604296815b038d 0x69c326869b057e)) (q (w 0x235c315818f0346 0x20041b4825f0a7e 0x177417682750ada 0xc2c29181ed09de) (w 0x10a4211842d0e22 0x158c2bd800b0856 0x58c172845f00c6 0x1a2435a86230cb6))) (q (q (w 0x159435886a10d66 0xc740f381de8017 0x58c38886e30eda 0x117c03185b70a46) (w 0xf3c014804e8023 0x442b183a114ce 0x2d64005845f09ca 0xfb446b400b8016)) (q (w 0x10ca008c46508c6 0xaac593401389fa 0xa63158095160e 0x252016c2470e75) (w 0x25fc2b2404d960e 0xa607c802880a3 0x3ea048c0bf1341 0x9aa04ac52b065e))))) (q (q (q (q (w 0x245a06fc097011a 0x2a2c1d4834507da 0x2a3a07dc46508c6 0x12407d8a9b06d6) (w 0x22c2f385e50bfe 0x265436e4049801a 0x9c024874d049e 0x5e42bd80d901b6)) (q (w 0x1f2c1cf40fb817e 0xf3c053841911f2 0x1ecc34480fa8257 0x1aac35987a90c22) (w 0x2c2ad85650d6a 0x4ae14d812a81f7 0x61c07b80671251 0x30423284630002))) (q (q (w 0x1acc34486ab0f66 0x122033c00d0aca 0x1ecc00581790af6 0x36c35986890d56) (w 0x3062b286b50c22 0x1c1436c85b714c9 0x1b7c36e41638dea 0x61c4438af4830f)) (q (w 0x15b42db86631362 0x1cc409586ec830f 0x23941518163030e 0x158c1d080c10002) (w 0x1084006845b08be 0x1aac3d4802700ce 0x1ad430880d901b6 0x3ec2ad80bf0aca)))) (q (q (q (w 0x306047800b02f2 0x1a2435587b30091 0x25423340498d66 0x1ac435086b30d12) (w 0x239415188b50c02 0x30451f80490002 0x19c21084290846 0x36406d8027001a)) (q (w 0x5e4047857b017e 0x18443d4856d0016 0x1a8435986890d6a 0x156c07d85650d62) (w 0x1ecc5b2876c804f 0x1cec01385650d56 0x9e00588ed048e 0x126005824f0e99))) (q (q (w 0x2c5c28883511099 0x15b450a88a7110e 0x1db2033c00b0b6e 0x23b4033804907e6) (w 0x12447640958e76 0x19c52887988093 0x19e0058b19017e 0x1240338b190e85)) (q (w 0x19e476800b012a 0x155204ac4bf004d 0x2d7414682090f96 0x294c3b680c18ada) (w 0x2544f48485147a 0x1cec01384bd0016 0x9e47680670092 0x9c005824711d9)))))) (q (q (q (q (q (w 0x2b744238a028017 0x18c38b85e30e82 0x20ea013c00b0f12 0xa4c099883315fe) (w 0x1ecc53f86fb113e 0x152c4cc85650d56 0x1bc2a68a670ade 0x173441b840b09ca)) (q (w 0x266431c8723004e 0x12601384e50b9a 0x1cec031c2af0cd9 0x9d453380491132) (w 0x139401385cd1332 0x1260058762804f 0xbfc41d83730401 0x13942e682931066))) (q (q (w 0x15bc2a6854b1426 0x1243a6840b00e2 0x19c31c8a1280cf 0x1b42033c0490816) (w 0x2bfc09882ef03d6 0x284c13a883b0df6 0x1be20580710ade 0x1c440378af91065)) (q (w 0x20dc2a5854d1062 0x1f6c2728a1300e2 0x159435a86ab0cb6 0x19c53380490816) (w 0x14540e58544812b 0x264450282d116d6 0xdcc0378a770de6 0x8a441883031076)))) (q (q (q (w 0x1c444c854d0ade 0x196c3ed84e51426 0x2542b286b50d56 0x102c0138a6700ce) (w 0x2662013c0490b9a 0xd9429584dd04b2 0x4cc564842108fe 0x1d9c27e86d70df6)) (q (w 0x1aac35887b30d42 0x2d644b6891b0aca 0x136c0c1874d0816 0x19e0248563004e) (w 0x19c037c5d10e99 0x4ec53940678092 0x2abc2ce88bb0546 0x1d9c388876d09fa))) (q (q (w 0xa444cc84dd0fd6 0x1ac435086ab0fb6 0x124033840b0aca 0x1d343b2802716b2) (w 0x1db2033c04900de 0x26643fd84dd155e 0x196c35082ef04ea 0x7b42b286b50d62)) (q (w 0x9c5ac87110ece 0x1be03380490816 0xd1c34a81a705dd 0x10cc55789fd065a) (w 0x196c3d987db0d42 0x159435a86ab0d62 0x1d9c3b684fd03da 0x15ec03785b90e22))))) (q (q (q (q (w 0x19c024802716b2 0xdf445240278eca 0x1be066824280cf 0x2fc157849f1369) (w 0x1aac3ed86b50f52 0x36447e804c812b 0x31605f80c501f7 0x1c9a095c5cd1025)) (q (w 0x156c3a6813b849e 0x2b543714163804e 0x31606287270eda 0x184432d8a3902be) (w 0x4ac3b386ab0f66 0x159435a80bf0816 0x1404062415f8092 0x1ad4308865b02be))) (q (q (w 0x1d9c2b286ab0f66 0x316024840b0256 0x314016c02d0e4d 0x31404a802c818b) (w 0x58c01385650ab6 0x9c024812b097e 0x2fc1238742812b 0x2541278182818b)) (q (w 0x2c8c07d415f804e 0x214c3a181bb017e 0x156c39789b9048e 0x15ec3cc85b90ff6) (w 0x1e2409587930816 0x1ea432d80270016 0x1d542b286b50c22 0x1d0a07dc09502be)))) (q (q (w 0x1cbc062824713ea 0x1ad43d480fb0ab6 0x9c0af87550aca 0x4ac25f40c5812a) (w 0x9c04a8789018a 0x7bc208400b8016 0x2561578a28804f 0x31637989911375)) (w 0x1ba07dc8e10ecd 0x123c115406f82e2 0xafc5930257 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,25389360799403214108672004),(5,1139537163857109079),(8,15054128493344745832477),(9,14093884491596093415511),(10,515044718053547161499015979150),(13,98967322140813),(15,8560307184677793996933),(19,10920981455571303825425),(20,7140200496266264110435793509998621),(22,11341840436),(23,1139537711398051893),(24,1044962122310688903),(25,436900847076171798),(28,8560329705973257265287),(36,1139533865322225751),(38,122113314206227216470491165),(39,139103724535895),(40,23690420328),(42,62870046294216368882516103),(43,4422080338314117699579800034803847),(45,67103020796430335752716433),(47,113260906021007),(49,4686017987456105152567),(51,9408830389920711565469),(55,8523251546600273862791),(56,1139548160853287132),(58,3468280650071825096723),(60,837758051981418645),(66,117661972979867),(67,7932901679850289528979),(71,16979255381),(72,1261055728110968861),(74,1860056470931382327),(76,591805464999363113123472277637),(77,591805464999363113123002499206),(78,153937332477957),(79,968373436358566035),(80,1139529467276009619),(96,42374274389747919354812997440434962601),(98,571983613073922168831363842078),(111,224853684822022),(112,8301899612812734611484),(113,66499000599473590939918484),(118,5071142200200959281524266887250066),(120,549711270910478344857154977934),(121,981886983952621719),(124,1585329197751574557),(125,1441283826516459561),(126,51682885156884),(128,9187550532977523703905),(130,21542125576),(131,1044959372659425413),(132,8301958157414907936913),(134,67405731857672160349945996),(135,77077323026173159754268826),(136,864796144030818462),(137,15827729787694709129230),(139,1153060606586691772),(140,67405731727066671241920652),(142,563003285842878486),(143,756683909819277361),(144,591805161882311353947127013526),(145,1040455772629491847),(149,8744644003431160627348),(154,14906410433261427195945),(157,12953395252),(161,11363487112520941248532),(172,1080956279209861169),(175,626473225859583038347411865748),(176,1860056471602651191),(179,1121495267557163060),(191,7563570437072225681452),(196,188029844250711),(197,1139548159443697837),(200,38083487868852574695555102),(206,11807303351597028188180),(208,13577312605488242360365),(212,8855301943827497287845),(214,633901772789642017670159401105),(216,140203907670182),(223,1720444882952527919),(225,1148557009039663292),(233,72540235113777322879426582),(240,1441221704109383721),(248,42540427859498684541034913448173207702),(252,136352328122423),(255,106115355779217),(262,257509664014224383754369138696),(267,1072087508490764745174706987016),(269,1130533811484336284),(279,2398355982998929981462),(302,34156213156237184156172336),(309,224851335888900),(311,124258908332187),(312,1441187618913329169),(313,7010587004609114660996),(315,122106193763030708173381685),(324,12214525975),(325,103915996954781),(327,139100905914525),(330,153934379589637),(339,30830006760653594594369542),(348,1720444882952609823),(350,170432825581599),(352,106115691372716),(353,106115691282591),(354,153935184994309),(355,224855832305670),(359,1860180168674123855),(360,105015642783903),(361,140200551833772),(363,6752310067929776644246),(364,4685968442362645954608),(367,9408979025202968649887),(368,7748447747163028619411),(369,140204444623064),(371,38387564200831634563891248),(373,314470925933311831188466696223),(390,1468220762757849127),(393,8191322758109539254407),(399,224306412503116),(420,33551012273072582468943916),(422,1441187617906696221),(438,9408915964911037358277),(452,314466089565865017625304031261),(455,77380587629366378084606049),(471,279253416017051656),(474,12987016795678822875185),(495,1017933926738911410),(496,619038331847659695132846284983),(500,1148555357825917087),(504,4686036005155297280085),(505,4685936918815998222391),(512,123709890871453),(515,391848905870336048),(525,1153060609606656157),(526,8265136760400524206236),(530,1783495277937418316),(548,9445881522747591794847),(556,1044959372122824868),(557,1860034479222349855),(580,77380587557299986947023036),(595,108202919607636518030991401),(596,131407277514886),(599,100066162040855),(607,131956831363177),(630,77380661420846272550281435),(631,544997681681367081),(635,279253416017051668),(639,34156250045217882449068076),(642,1139547611097522392),(655,77380661434356521609183406),(736,1153061709319880894),(747,1157562001754161216),(752,8560307180826013089926),(755,218254266122244),(756,42540427871886547525338012640223690902),(757,213858904293420),(758,222652312633348),(759,1126024165750956215),(760,3514711),(764,3837138962656104972296),(765,4169428084752130891798),(773,3449113),(774,140204444541135),(775,3514649),(776,3547417),(778,628946084066479763374172848263),(779,77380587557297238369304789),(781,1153061709319626945),(782,10603913239),(783,153935319212039),(784,1148557009911914653),(785,3547433),(788,217707194990636),(789,222657145061452),(790,222105241501740),(791,224854020571180),(793,2271751207637107473949635981131780),(794,270245117116448776),(797,990910679572709509),(798,423386197285642262),(801,8707908162164105093333),(803,3350845),(805,105015844151468),(807,1126024166355148978),(813,3547457),(814,3252551),(816,3318087),(819,4685968444013389815863),(820,217709342736460),(821,1153061709319733421),(822,544992733879058492),(823,9445872497403442348204),(824,1148557009375576286),(826,972894631594926228),(827,1855552871975321687),(828,3449175),(831,307037240588872628475169177628),(832,77380144799411771899838671),(836,3514721),(837,100066161860671),(839,3383655),(840,4685981958661636341798),(841,3481959),(844,9445872506201682968733),(848,3481969),(849,77379554463065167451390111),(851,3023169),(852,1153061709319749822),(855,8597155632980245651604),(859,218256749289476),(860,1720444883154198590),(861,3121473),(862,423386197420056605),(863,126457663250575),(869,9297861653862831333392),(870,9335137995813507465384),(875,188025011888159),(880,626473528496969908161036492948),(882,116558701961237),(887,1116978477548609557),(888,4685936901222000156713),(922,1126024165952250003),(932,138550679609398),(933,51682885140499),(970,74962182511230070920511590),(978,66527432966152),(979,292766964819157014),(980,3547447),(981,1139538264241578148),(982,1720444882482815007),(983,108312969494662),(984,9408812373322977894598),(985,3383639),(986,3383607),(987,138553498271797),(988,154485544902678),(989,34088551628820),(990,572003885611655199),(991,1400689309610598431),(992,7564052382712138514580),(993,131401304367238),(994,1071984270166614182),(998,1153061708313116883),(999,1153060609606951132),(1000,1148554809680715873),(1001,69824827285535),(1002,9445872513349314060436),(1003,1396163717401862175),(1005,3383679),(1007,1441220604597764125),(1008,1148557009912430812),(1009,1157564209166024768),(1010,9150310206077084893214),(1011,69824827367455),(1012,1148557009912299708),(1013,1148557007965921461),(1014,117661971955765),(1016,1148557009912398040),(1017,111225640025578959729721392),(1018,3579091739246523285552),(1019,1153061709319864508),(1020,210560839303216),(1021,1148557008301686972),(1022,2629943),(1025,1153060609002799292),(1026,3320765255823988736044),(1027,117110136283270),(1028,9445872513898734166197),(1029,1013430876867567764),(1030,16711688246),(1031,139105066664108),(1034,121510330744989),(1035,3416373),(1036,21542936680),(1037,1139534415481462938),(1038,77380587521269540660576461),(1039,136903760986196),(1040,139103053660317),(1041,1148557008301629628),(1042,9335174025155651043412),(1044,4685981958109330391088),(1045,5192923329041268353362563037552806),(1046,131404995559591),(1048,1720444882482896927),(1050,170978420703292),(1052,1720444884228038750),(1053,119861063303365),(1054,136904701427878),(1055,972894631594459269),(1056,66497856833787026402869393),(1057,8117549295912521187534),(1058,77077544414117043620905126),(1061,8302007728900404797638),(1062,1153061709319880926),(1064,9298240004618700030148),(1065,139100905971886),(1066,227052842434582),(1067,76171182117836391251017861),(1069,1139531116677685405),(1070,1139538264241840292),(1071,1396151622304055327),(1072,1013430327178879174),(1073,1474645),(1074,1139534965237235890),(1075,139104127500494),(1076,572010482681298975),(1077,3579091739246523301948),(1078,9445818464106941382829),(1081,851279296895164548),(1082,972895730301067411),(1083,1153058409375523029),(1084,118209782145156),(1085,1474685),(1087,1139532216055480524),(1088,9664012297),(1089,100067437764742),(1090,140204578291884),(1091,139103053717710),(1092,1013431976379195542),(1093,1144046262788087982),(1094,1071984270166646959),(1095,4686035980413466624029),(1101,126451958226985),(1102,1040433780048076967),(1104,34156139369260889183748144),(1105,138552693194873),(1108,77380587521266241387331744),(1109,9445872508950931685533),(1110,1067447680156934276),(1111,11843318661460032880688),(1112,75264192600716641195188359),(1113,111225861386506744800010288),(1116,1017928977191755954),(1118,9335065929974743187604),(1119,139101174472878),(1120,130857454854342),(1121,79172421296209),(1122,77380587521267341637361870),(1124,9297978754048064987190),(1125,9445881516150320775340),(1126,138548934615101),(1127,131949516365865),(1128,138004548583588),(1129,9445872506202152796324),(1131,1837530776884428881),(1132,1130522268155822230),(1133,93702081476068455144038422),(1135,9408654724793481027741),(1136,1441214007528095785),(1137,572010485097603134),(1138,170428463505427),(1139,108313439338637),(1140,500916249433740749382464885348342731997225),(1142,1474681),(1143,116560313131092),(1145,13208337187766832390185),(1146,14093884489946423025695),(1147,8117540287063797440669),(1149,1148557009912176828),(1150,222653050953734),(1151,1148557008100139198),(1152,1585329197751640141),(1153,999917878962176135),(1155,572008834085142576),(1156,118208171532420),(1157,74960485212607560323203220),(1158,9445881522747390484639),(1159,1148557009375445182),(1160,1139542110049312935),(1161,66527432982536),(1162,77380661380308928101482672),(1164,1139534963693428900),(1167,990910129817288852),(1169,8523251546600273993878),(1170,8523220018652223955007),(1171,8117535783463230546077),(1172,544992733879042096),(1173,7932955736241568268447),(1174,623989487689483388551901184148),(1175,9408979020803646873781),(1176,1148557009375428796),(1178,1819489987478298665),(1179,8892375605650314944687),(1180,8191327264458147291268),(1181,210560839303228),(1182,999917329072046230),(1184,1860056469454905366),(1186,9445872508949119860913),(1187,77380587633869977779191989),(1188,1824027674583752780),(1189,1121517267924459668),(1190,122609975935006),(1191,1148557009912430780),(1192,1585335794821480477),(1193,292768064666525718),(1194,70126220951332925597876358),(1195,572004985794388016),(1196,31132238211059700178690070),(1197,1080995317645164735),(1198,77380661434356521609445582),(1199,1144052860663341242),(1200,8523395679932774531204),(1201,66498484090639526938181777),(1202,9445881522748665798861),(1203,9445881521099398045855),(1204,4685968442362645839903),(1205,4685968444011913281567),(1207,810733704968315012),(1209,963857187447693335),(1210,1144046262788169902),(1211,170428664832031),(1212,1148538315999994054),(1213,9408961004756541432034),(1214,131407076188294),(1216,77380661420845722727334094),(1217,1040433780786299047),(1218,69521204589670402033369222),(1220,1085495068713197741),(1221,77380587498746592842129556),(1222,132506990731428),(1223,136905037242564),(1225,972895731307823254),(1226,1148557007496159389),(1227,136905171460193),(1228,9445872506202488479932),(1229,188022327394359),(1230,137454457340082),(1231,990910679573217413),(1233,1441187618577842207),(1234,1148557009174118590),(1235,9445881521099398504670),(1236,9445872500154369015981),(1237,9445872513898734166173),(1238,1148557007965921437),(1239,9445872513350387859624),(1240,9445881516149314142367),(1241,9335178530960543547549),(1243,140204712665279),(1246,1148557009375060127),(1247,972895731106570390),(1248,1121518367436087446),(1249,423386198426435604),(1250,9335174015816043831444),(1251,3468379737512246435871),(1252,1148557009912316094),(1253,1148554809748234456),(1254,1153058409979633880),(1255,140754200355032),(1256,8191327264457945768071),(1257,1121518367436087431),(1258,8523395679382683246727),(1259,1121528813937500375),(1260,1139543212446990500),(1261,77380661308244735986753693),(1262,9445872513349314060476),(1263,633901773896568241688337932434),(1264,9445872513898734166189),(1265,1130525566757953671),(1266,77380144857966262831538351),(1267,138554573168781),(1268,127006747828393),(1269,9335178524913699397813),(1272,8191327264458146988164),(1273,131956831232041),(1274,1396185707835744278),(1275,1396185709312221239),(1276,1135039063399170237),(1277,999919528296767623),(1278,111225344864159681416273961),(1279,1720444884026400823),(1280,170434436251703),(1283,9445881521098123239623),(1285,69521425955105635693084806),(1287,999919528296767638),(1288,96720817879233314876301360),(1289,1139543211977179324),(1290,140204713058524),(1291,9445881516149313994911),(1292,1139534415213011077),(1293,1153058409375604949),(1294,77380587593332632524955816),(1297,959366236768223379),(1298,9445881522748464226476),(1299,170430141284407),(1301,9445872513898734149806),(1302,1017926228882333860),(1303,1139534964834541732),(1305,1945624865596563518),(1306,66527432982548),(1307,153934379515921),(1309,954875284410507429),(1310,1139538264241643693),(1311,61151627840759837748313717404443615249),(1313,1044959372592316565),(1314,1085497816552874116),(1315,131406002446470),(1316,1148554810352263394),(1317,1148557009979580604),(1318,1139547610493493461),(1321,572010484829003831),(1322,9445746396616225054880),(1323,1441221704109490207),(1324,3320765255821304053764),(1326,1139547611097366716),(1327,1139534415213011092),(1328,1139547610493493464),(1329,1837521980522930254),(1330,1153060607123431581),(1332,1148557009174143198),(1333,1396172513025007638),(1334,9445872508951737106596),(1335,14906410399175895490589),(1336,121510263562405),(1338,1148557008368713906),(1340,188022797295635),(1341,1396163716931960851),(1342,9482775003198496850098),(1344,1148557009912447198),(1345,1139534415213011140),(1348,1153060609606779053),(1349,193520556818509),(1350,1139547611097530584),(1354,864795044384989340),(1355,8560329705974398238855),(1356,8560329705974398263431),(1357,1783478785128718412),(1359,1071984270166999175),(1360,3763541157889266212870),(1361,1396172513494884393),(1362,9187514498681872752846),(1363,37783101318059662709833774),(1364,227054990057510),(1365,8707908162161353261224),(1366,77379554490085665703985309),(1368,9408979020801432281245),(1369,391848905870377015),(1370,19647184611749197334495236),(1371,1788082987385126916),(1372,1720444884026400827),(1374,1823980390281453574),(1375,139101174472756),(1376,15054128499942889365598),(1379,1860056472676524126),(1381,1819524072808636460),(1382,193528878342224),(1383,807226369962101599172454383657),(1384,15090976939997661380612),(1385,89464680084053315413131272),(1387,8560329705973257527431),(1388,140203907670214),(1389,1044962121438535813),(1392,132506990731460),(1393,626467785914823264191076696196),(1395,15680241429891399876656),(1397,140200551743647),(1398,136351522422869),(1399,1819489987679658030),(1401,140202699489439),(1403,9445872513898734067886),(1405,83023128215684),(1406,75564874335436931207626906),(1409,824246153117745284),(1410,76775645027646455489609894),(1411,1819489987679600669),(1412,2031669),(1413,1544804498760589406),(1414,6382978816356022435886),(1415,1139538264241578153),(1416,8892375605650314879142),(1417,436899747228737567),(1421,1860056471602651158),(1422,121510263562372),(1423,1044959372592316548),(1424,2064469),(1426,47832917008404),(1428,2031701),(1429,1265581320789745686),(1430,9445881522747323621566),(1431,76171182117836391183908996),(1432,99517816225964),(1433,75566387103578757971460242),(1434,154485075001366),(1435,19647369056666438735020036),(1436,9150296699128104280119),(1437,139103322218702),(1438,9445881522747994398879),(1439,1085491219885859022),(1440,1950128462002315286),(1442,9445746396615621009568),(1443,9445881522749269852353),(1444,1153061709319626942),(1445,591805464999363113123472277638),(1446,136904700387367),(1447,16711688244),(1448,153937466695687),(1449,122610379243724),(1451,77380587377136757714043040),(1452,131952670613609),(1456,1945624865596563550),(1457,572010484828979255),(1458,1540300898059345975),(1459,1153061709319610556),(1463,9445818463007429484711),(1465,819724957008797716),(1466,77380144848956864553672879),(1468,76473819441645366543835308),(1470,4868293345967529398097962876371080),(1473,1148545463831945391),(1474,1139547610426286176),(1475,1139540463332327612),(1476,111225344864159680141066285),(1477,4685981958108659130390)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2608124,get4 s2608124 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2608124 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x58e172856303f1 0x125a0c1c04f0015 0x48c33741878606 0x13c42798009064e) (w 0x16542b780a30152 0x174414889eb1316 0x2c24281830e9a 0x2c420c7c0490816)) (q (w 0x121426384e516de 0x5440c341a38b9a 0x2d6440c80fa830f 0x1c4413a88530346) (w 0xb440aa827281f7 0x5040a781510302 0x2b449241a3840e 0x2a406c800905da))) (q (q (w 0x68c48580890146 0x1bec32d86110c46 0x15940f687e70d6a 0x1fec5ac87670eda) (w 0x1cec10380fb1426 0xb940c1871102c6 0x102c0058563031e 0x7440c640fb8092)) (q (w 0x22740cc80310f8a 0x63e32882e882c7 0x82c10481630011 0x25413a818e82c7) (w 0x1b84016815f055e 0x8543a68adb02c6 0x3043b6840b049e 0x132c58780490296)))) (q (q (q (w 0x121407d818313d2 0x91c5b9402d8016 0x3043b6802d0112 0x60c4f4824f0e9a) (w 0x121407d84cb161e 0xf1c4e5400b8016 0xdec1e183b8805b 0x2562698a8c8093)) (q (w 0x12ca060c50d1181 0xdec42140fb8992 0x58e0f6896a82bf 0x5ca0c1c5c7071d) (w 0x5ce25a84b3007a 0x1fc13280ff01d5 0x206c5078591022a 0x3fe1ff847d0ade))) (q (q (w 0xc8c192807106f1 0x14ba038c56f07fe 0x1c423c41158d4e 0x1c61ff847d0262) (w 0x1d82098c2410969 0x1d420c7c08f01fe 0x1e20d1c74f0016 0x22f439583e5051a)) (q (w 0xffc2b7800b06fa 0x1c42b785910ebe 0x63c07f83ff08fa 0x99403c41a58ab6) (w 0x15bc1be88bd07ca 0x7b4175407987fe 0x26043b987130ef6 0x1dd43a789cf09ae))))) (q (q (q (q (w 0x11e42b5853d05ea 0x164413a858d08fa 0x1e437e876f0eee 0xc9407f81a50b22) (w 0x1c41ff847d0ade 0x156c3954071831e 0x3fe01e824280f3 0x6620c7c56f13bd)) (q (w 0x27840d2c2c11246 0x3a404183c10636 0x4e40c7800700fe 0x206c1ff83250266) (w 0x174421c83810ade 0x20c0d2831a831f 0x20e192800701d2 0x20c07582650bd1))) (q (q (w 0x15bc1d98a890582 0xffc2e8881b00e2 0x32c4ef40838872 0x206c2b780830782) (w 0x174421c83ff0702 0x1640ff8b568107 0x1f0c415824280b3 0xc6c02c837900be)) (q (w 0x34409283c1006e 0xc8c19280e70592 0x26ac04140378702 0x11fc40d856f006e) (w 0x63c21c83ff0ba2 0x1ca4047872a806f 0x1cac2ad878280b3 0x156c02c405f9012)))) (q (q (q (w 0xbd42c840598016 0xffc125805e8107 0x17e01b85d10ade 0x17c02c824b0ed1) (w 0x15bc01b83ff1012 0x2c39940378ba2 0x1dda02cc72902ce 0x1642ad805f8496)) (q (w 0x1da202cc2e5045a 0x2c3b440e78792 0x16612280590496 0x3a627882f50b29) (w 0x17e12288ef00bd 0x286449c843f1189 0x1e0c075c37b0786 0xdc075824b00f2))) (q (q (w 0x164122805f0ba2 0x1661ac8544806f 0xdc125824515d9 0x12144c184ba80bf) (w 0x3ae440871080f3 0xde01b855900bd 0x1d1a02fc34f064d 0x10e403841678ab2)) (q (w 0x69646c858c831f 0x168206ac00301a9 0x19a0ddc42f0a06 0xc442594067880a) (w 0x3406c41c78a2e 0xabc4a9400d81b6 0x2394006826a8393 0x194432a87b50c16)))))) (q (q (q (q (q (w 0x164c2b685dc801b 0x121407d41cd8b2a 0x6540cb820481f7 0x2b6401e81b083bf) (w 0x20ec204839683cf 0xfac18f41e9864e 0x7e6053880a83df 0x273a0dec1bd0461)) (q (w 0x23c39e41ff8ba6 0x15640d142018e7e 0x18bc34b84e28453 0x9662648494849f) (w 0x147a130c1ed05cd 0x13944c642658b6a 0x9ce278849684d7 0xc6a148c56d1495))) (q (q (w 0x26942ef4293869e 0xadc2ce42bf8b62 0xb0627e896a856f 0xb26251830d0941) (w 0x2222165c1ed0bf1 0x272c44542d58882 0xbae264883d096a 0x260217ec33308f9)) (q (w 0xff423e430b8ae6 0x7e620681f8861b 0xee2187cb450631 0x16d443b431d878e) (w 0x12cc0eb85208683 0x1ea45b041d7896e 0xc76220831c868b 0x240a1a3c43f1205)))) (q (q (q (w 0xf8c19343518872 0xdae24283110aaa 0x242c24a84c713f1 0xc0c0a88187048a) (w 0x125a1b8c485048e 0x9ba10dc2230436 0x1e821bcca2306fe 0xe8e047838f8aba)) (q (w 0xa821d4c5730c9d 0xb361318193059a 0x23821d5c5bf13b5 0xa141d9c57d0d76) (w 0xf961fa846687a3 0x12421f5c3110181 0x104626983fb89ce 0x17a219c44d141d))) (q (q (w 0x11f424083fd0812 0xf4c1ab883a80bf 0xef61bd8961077a 0xf4e259835d0771) (w 0x10d61ac835d077d 0x212a01cc03912a9 0x46c039447f8622 0xd2c550411b80da)) (q (w 0x137c54d836e890f 0x19cc284852d0a62 0x2b3c330865d0d36 0xe9c0ad817b0696) (w 0x289c53c8a7b038a 0x11402080bf0002 0x71652a88c482f7 0x9621a5c439141d))))) (q (q (q (q (w 0x113441d4259890a 0xdfc051839886df 0x11362e18914874f 0x127e0f089490c59) (w 0x107e1908325083d 0xc2a25cc2af05cd 0x76c030430b864a 0x2384353852c80c3)) (q (w 0x56c1a282348987 0x136e0648008868b 0x2aa26fc90912c1 0xad441440ab8006) (w 0x278c254831c8a07 0x344444431d8a9a 0x141e042826e8953 0xdba253c307094d))) (q (q (w 0xf4187436f88a6 0x132424280fb096a 0x12d401e8882861f 0x22fc4a245098966) (w 0xf742aa41fb83f6 0x1ee03b807b0776 0xf5c1de80810aa9 0xdec03d83990736)) (q (w 0x139c570407b890a 0x27ec18d40819076 0x3441e0439b92f2 0x1861b08060877b) (w 0xc62028c05108cd 0x1ec20f3cad903ce 0x119e1a9834f0f9a 0x139e1e2837b0771)))) (q (q (q (w 0x14562c985350b21 0x149621882b50b41 0x2d1a0fdc5cf03f5 0x114433845278b76) (w 0x131c1f545318a22 0x12142658a9887d7 0x14fe1bd883e8a7b 0x150e4e98afb1381)) (q (w 0x21a2a2c409064d 0x1c055408781ca 0x15945a086b48157 0x15a6181891e81cb) (w 0x21322bec5b712c9 0x15b42d78a2b03b2 0x1a422cdc5b70b33 0x764290459f855e))) (q (q (w 0x171615782ec8b77 0x178e24284cb161d 0xcee00e833b0609 0x98e13181ab0c95) (w 0x179605780b5166d 0x2be05780b50bcd 0x2c7a05ac24105c1 0x90a170c485029e)) (q (w 0x5b444681d983b2 0x121452384b68bd3 0x2c7a2f9c383000e 0x1424283e10446) (w 0xf861c1837f0a9a 0xf8411e85f30969 0x32c18c423d890a 0x12d4121835907c3))))))) (q (q (q (q (q (q (w 0x15541368007096e 0x17ce2428207047a 0x28c2fac2271485 0x8f413785f3016a) (w 0x28c17040b5890a 0x53c24981b70456 0x81c242816d0332 0x16ea11ec0b5000a)) (q (w 0x89c2d4849309d2 0x17a412185550332 0x2d4103807700fa 0x8f425a84b706b2) (w 0x6dc115407d890a 0x1dda137c14f0926 0x1e82170c5570aba 0xf842f445f39146))) (q (q (w 0xd6403e826f0332 0x2d411e84b7096a 0x1f61038485000e 0x8ac0cc83851171) (w 0xc6452184e9064a 0x2d600181510926 0x2de428a8b1d0921 0x17a4290885309ca)) (q (w 0x12dc25a803b062a 0x121451e820702e2 0x1e8a11ec07d0012 0xfc21f0c77b0ab2) (w 0x155c3bb878d0856 0x13a42ab878289d3 0x26c44643e187c2 0x290c115885302da)))) (q (q (q (w 0x121411e800302a2 0xf842f9809b840e 0x13e41468198847b 0x290c180826f0456) (w 0x54405a84950926 0x12cc44681710012 0x1f41038485096a 0x2144298afc816b)) (q (w 0x29d42b6851905a6 0x81c2428a3d0136 0x28ec2494085816a 0xe1419184f910a2) (w 0x81c24288850aaa 0x2d4285808500fa 0x53c521826e8137 0x11e21f0c207090a))) (q (q (w 0xc1424885350a6e 0xe141ed83d50646 0xf3411e826d0aaa 0xec44582490486) (w 0x81c2428171096e 0x2405a84fb00fa 0xf8404d819900fa 0xf6c1ea847889d3)) (q (w 0x14d429b8555064e 0xf3427c82670a1a 0x924180822b047a 0x54424a84931486) (w 0x12140cc809b09d2 0x21405a84fb040e 0xec18c408587c2 0x5b428d85e9096e))))) (q (q (q (q (w 0x2d41038485010a 0x20ec1fd8326810b 0x90c136855506fa 0x81c25883190076) (w 0x121449b89890332 0x2204dc50d010a 0x17840b880b582a2 0x26c25b823d82e2)) (q (w 0x26e042848500fa 0xf3600481510bc1 0x1f4242823d0969 0xe3424a423d810a) (w 0xb4c2aa814f04de 0x17a4121888b0b52 0xf340b884b70076 0x21403e8207090a))) (q (q (w 0x21611e809b047a 0x26e242807d0799 0x13e211ec31715ad 0x124c193828d0a1a) (w 0x843d783010456 0x1252010c4850012 0x6641ef8021016a 0x12dc259816d07c2)) (q (w 0x8f404d807d040e 0x13e2010c485010a 0x15540b68b110b0a 0xc9c1ef83810332) (w 0x124c52183010456 0xf840048151092a 0x8f404d807d040e 0x2140108311090a)))) (q (q (q (w 0x1f62ab879c8043 0x13d427882d30af1 0x2192042c32304da 0xc04139409b8702) (w 0x2ca2136c151064e 0x1d6a139c0210992 0x23843a643db8aae 0x41447043e18e22)) (q (w 0x9ce139875e820b 0x841fdc4c90ed1 0x90c01d8b028963 0x81c0a8814f05a2) (w 0x9cc005807c89d3 0x8426384c90f36 0x13d601084c70f02 0x145600585570e3d))) (q (q (w 0x132c26481ed0e3a 0x13d627a82730042 0x62229bc05316f9 0x12f42b286ab0f66) (w 0x1ad432d8a110042 0x12b425e82070aca 0x13243b484f50042 0xf6a0c4c7610042)) (q (w 0x9140c487590346 0x9cc1c380210992 0xf5c19e83268313 0x3ba0d1c569030e) (w 0xe7424b841709d2 0xdac1f182ff010a 0x32c51183790486 0x201c2aa81a30012)))))) (q (q (q (q (q (w 0x62418b831106f6 0x81c24284ad04e6 0x115407740858042 0xe7420a84170af2) (w 0x6261f1837b05fe 0x13cc12284190399 0x1e42bc80ef053a 0xc9c1ae845108a6)) (q (w 0xf041f183c30312 0x32c511837910ea 0x21401084c9098e 0x1214103837b0aaa) (w 0x160c19e89f88197 0x15a40a881870456 0xd742d385ba8313 0x5c41e084bb0486))) (q (q (w 0x2a40c441a381a6 0x2405180ca8313 0xdec2aa81a30312 0x842638207090a) (w 0xa6411540cb810a 0x5b40ec4189829e 0x214103819900f2 0x1da408f89288347)) (q (w 0xa661ed875883b3 0xa640ec807d0f35 0x177c236847100e6 0x1d5c13886d480fb) (w 0x7643a642718e36 0x9c635a865b04e2 0x15943cd81d90eb1 0x11dc03981d984e2)))) (q (q (q (w 0x177c03e83a708e6 0xb6c28b84570b62 0x12c24b80ef1076 0x6dc14b81ab036a) (w 0x8ac122857904ea 0xf8c0d1814f0312 0x12f41038a2306f2 0x8426584c9098e)) (q (w 0x1cd40518007000a 0x15943b44073890a 0xd944fe876680fb 0xe9c1e78137155a) (w 0x15e44af85d907ba 0x1ac435082670542 0x9c6517832681df 0x20c439042998ade))) (q (q (w 0x81c0778715018a 0x1f6c1338199000a 0x1b5c3ae40c58d56 0x1ecc06287510df2) (w 0x146c14c807d0d56 0x12ec27d8199108a 0x9140ec80850482 0x132c0658073018e)) (q (w 0x8425e84c70992 0x88c242873504ce 0x4f4237810e80fb 0x1a417f897506a6) (w 0x6ac0da821b00da 0xdfc03e8193052e 0x14025807f0e6a 0x121412084bb00c2))))) (q (q (q (q (w 0x9140ec8007010a 0x13242658073018e 0x1a601084bd098e 0x102420684690a6d) (w 0x1abc1ce83cf08d6 0x1a4115848d029e 0x131c25e820703b2 0x12c1bf80cb0992)) (q (w 0x1401080070996 0x36a034c0a3048a 0x14c3088b7d01d6 0x102420684690d6a) (w 0xe741e7856508d6 0x12340a786af07f6 0x81c03482750456 0x32c26484c7097a))) (q (q (w 0x1cc02580ad06fe 0x1401080070996 0x2112029c0a3048a 0xc9429040698aea) (w 0x15cc1b640738af2 0x240b884bb00e6 0xa5c0db821b030e 0x64c0ca814f0456)) (q (w 0x842638207090a 0x1db2039c053010a 0x1f6c3b086fb1062 0x242b280cd0d56) (w 0x68c2bc832306e2 0x155402980cb097a 0x13241ed8485040e 0x23340ec407d8042)))) (q (q (q (w 0xf3c235840d002a 0xd8424686af073a 0x14844ba822b0642 0x1f40cb82670406) (w 0x132425e84bb00d2 0x21401084c70996 0x121410385550196 0x2d4115401587b6)) (q (w 0x12ac0b8807904ce 0x2140108073002a 0x1214103855500a6 0xc9c20a839c802b) (w 0x1e40cc851b1076 0x542b785710312 0x12141038555010a 0x2ab200ac02107f6))) (q (q (w 0x762034c119025a 0xf3c03480f30212 0x279c20b8335073e 0x9d415085d913f2) (w 0x20ec111849704e2 0x10542c9406986fa 0x155c3f3878480e7 0x1f436b875080fb)) (q (w 0x1f62b286ab0f66 0xc9c1fd80730df6 0x122c3b68009019a 0x146c034822b02a2) (w 0x1e40d181990a32 0x132425e8207090a 0x21401084c70996 0xdf42a680530196)))))))) (q (q (q (q (q (q (q (w 0x155c3844069802a 0x1d9a039c6ff0016 0x159435a865b07c2 0x1e60a0822b04ea) (w 0x2c15382830ed5 0x6140c087610082 0x1fe0f688e105da 0x1d9c03f85150e29)) (q (w 0x159435a865b0c46 0x12f4103849b00f2 0x32c01084c70996 0x1fe11483da80f3) (w 0xfec065807300f2 0x155c3b540798042 0x1e02062c00b016b 0xf6c062871515a6))) (q (q (w 0xc84136824302aa 0xcfc012803f06fa 0x188c06584cb02a2 0x240c385650d6a) (w 0x54029820700de 0x12f417f8485098e 0x53c51640158042 0xb4c0378078818b)) (q (w 0x81c0b884bb0a42 0xc840428021098e 0xbfc0628069032e 0x244a063c245090a) (w 0x9400a803f015a 0x1e419f84b105a2 0x31c0048151030e 0x14c01084bd048a)))) (q (q (q (w 0x5624282ff018a 0xb4c037822501d9 0x81c0cb85210aea 0x1c1c3f387a2804b) (w 0x91451a87830eb2 0x21140d180ad019a 0x240b884bb004a 0x5404480a9014e)) (q (w 0x8426384c9097a 0xc8402980cb010a 0x121417f80c50646 0x9603f8758802b) (w 0x1e619383a90b75 0x1aac3ed859d0ed9 0x1fe42ce407f8aca 0x1c743cd87a303da))) (q (q (w 0x9403c851700fe 0x12f410382a3048a 0x13ec00a84c70996 0x21424281710976) (w 0x9601084c90196 0x7b415a843705b1 0x1c743cd87a30e0e 0xad403940798f06)) (q (w 0x13ec03c876d00fe 0x12ec26584c7097a 0x13240658085090a 0x5c4012806f0042) (w 0x1f43ae4073840e 0x1cc3ac82290df2 0x8426480cb097a 0x81c012824500de))))) (q (q (q (q (w 0x145c1d48326804b 0x5c425d802500df 0x12141038015010a 0x13cc1468068804b) (w 0x61c1b882450456 0x9400480a902a2 0x13241038485002a 0x1d8200ac0530042)) (q (w 0x963af8021811e 0x9ca029c5590ebd 0x53c48c4015802a 0x1ce41d849080d3) (w 0x1dda03cc55f0ed5 0x15843bb407d871e 0x222c0cb857880ff 0x8140e780f0810b))) (q (q (w 0x2d442f340c583be 0x29c413540c7852a 0x1662065c4e515c2 0xe8a066c4130b72) (w 0x132c56d40eb8ab2 0x3be22184a881db 0x1f52043c211010d 0x17244ee40f18b92)) (q (w 0x30626380c081e7 0x119a084c38106a1 0x100c30b410f88a2 0x4f618883d28233) (w 0x28720b8c5631049 0x121417541818b9e 0x68e195867e830b 0x13b20d5c2bb0379)))) (q (q (q (w 0x12d20dac5c30ae6 0x6de2a588850396 0x1cec0dec0150e4d 0xce05f8032839f) (w 0x104419383150181 0xf241d540c1890a 0x23c59041d9881a 0x816220890283bf)) (q (w 0x86e157893b13fd 0xe92114c4d313ad 0x99e05f899b090e 0x9ae22182fd0d45) (w 0x9b6047800b0ee5 0x1202138c43d0619 0xccc2404273821e 0xcf44c7429988fa))) (q (q (w 0xaee28c8884854f 0xbae260815b0b3d 0x22ca124c2490e4d 0x1a3416742fd8982) (w 0x2cba186c6070c22 0x75c4aa83210006 0x10ac1a24317890a 0x113c2d74335817e)) (q (w 0x94c393433f8ae6 0x23f40588a34868b 0xa5432d8a6f0bda 0xd462b286b50c22) (w 0x10c0f981bb0051 0x17b447e86310f4a 0x1ae40d58b070bd6 0x1ea43ed86890b8a)))))) (q (q (q (q (q (w 0xa0405d80b10cb6 0x1ad435586b304f2 0xabc2b2806301ca 0xa607280bb06a2) (w 0xf92021c419124d 0x10a4211831f11ae 0x55c25140639582 0x9ec4a940b18a02)) (q (w 0x1a2400680628177 0xbb4117865902ba 0xb3a006c0bf03c6 0x39632886590d12) (w 0x79a0abc2af05d1 0x22142f7415d8c1a 0x6e445641ab8332 0x78e1ad86be8377))) (q (q (w 0xd220f3c55d0edd 0xae45458465033e 0x295c29281bf0d72 0x1acc32d87db0d12) (w 0xad448386b50d56 0x7ce4db88fe837f 0x9e621d8445064d 0xa060848347064d)) (q (w 0xae624284c71311 0x2072167c5730b5d 0x1014071431f8b9a 0xd1e0ef876081c7) (w 0x2d3a185c44b0615 0xd4c19343498abe 0x100c20a85410a92 0x134c0c081fb09ca)))) (q (q (q (w 0x6062ea81df0ebe 0x21dc1a8c5610ebd 0x6060c087610baa 0x6021adc6b70849) (w 0xd243b5825509a6 0x1dc20c0c767169e 0x1efc15e43498ac2 0xdb62ae877086d7)) (q (w 0xdc62b684410a4d 0x1c9a1bcc44b141d 0x114c1de4381848a 0x91612288ec873b) (w 0x1dc21d1c5590ee5 0x9b43bf43a98ab2 0x124c17f84f884db 0xeae264848504b2))) (q (q (w 0x26ba1e7c86700e5 0x14242a340cb8196 0x2aaa1ebc47507a7 0x13e4182849302a2) (w 0x5bc18c832110a2 0x5cc25a84b30326 0x45417743db890a 0x60e0c180ca822b)) (q (w 0x4d60f08aef0269 0xf763b5801510f5 0x7c42b8303054d 0xb3a153c4c9090a) (w 0xb3e16d844f0ace 0x16ba1f0c4f91555 0x221416983ad0ace 0x13242428b830356))))) (q (q (q (q (w 0xc9c16785208357 0x1214080836100c2 0xdda030c0030992 0x18403642cf86a6) (w 0x13242428101059e 0x2b342c8406188be 0x1a94344811504ea 0x18408f88c30a5e)) (q (w 0x6c00b81a900c3 0x13ec4c7825909ba 0x5457182e50202 0x121426483dd049a) (w 0x13741018060802f 0x6400e84930f56 0x15341c180170f5e 0xd741e08ae30ace))) (q (q (w 0x5b41208321086a 0x40427d84b703ae 0x5412683dd05ca 0x5e2648485047a) (w 0x49c42d83d903e1 0x1db40b186fa8037 0xec400d801d8e22 0x7200dc2e50ace)) (q (w 0x26c11d801b0866 0x76c55584f1064e 0x20b444585bb0326 0x40427d80170622) (w 0x9341ee84c9090a 0x6bc4a74017802a 0x1fc40d587ab09e6 0x13242428761002e)))) (q (q (q (w 0x5e00a83dd009e 0x10d200dc01510c5 0x6c3ba401d8482 0x2200bc73b002e) (w 0x15fc2c38735003e 0x4f429081931556 0xf1443b823d06f6 0x12142648015049a)) (q (w 0xf7402787608037 0xd0400d401f802a 0x12140808017003e 0x5e39d83dd0992) (w 0x5c2e3824d0305 0x297200bc73b07ba 0x6e00a824d0d9a 0x1ebc10783831339))) (q (q (w 0x7e2648485047a 0x5e40680170e99 0x63a030c0790e4d 0x1d8c080c5c9078e) (w 0xc444c784f1064e 0x9041df411587ba 0x12dc0d589cf0b4a 0x47e24284c90966)) (q (w 0x74093c3c70ec5 0x12dc259811f03ae 0x263c12c81b3022a 0xf8200ec4c9090a) (w 0x29f404d888b0326 0x20f418883b7064e 0x12144e7823b0482 0x49c09880150992))))))) (q (q (q (q (q (q (w 0x132424288790602 0xd2c2ed4115803a 0xc04193411f8136 0x15e42e487628263) (w 0xce42aa8aab032a 0x4c400483050706 0x273c11c811f1076 0x7400a824b047a)) (q (w 0xc444bd84b5022a 0x49c24284c90966 0xf1c1e28348823f 0x23642d1888a8263) (w 0x124c555801f0326 0x273c00a84c9090a 0x10844b48700803f 0xde450784330f22))) (q (q (w 0x1e2c3a981ed064e 0x64c44541638e2e 0x17244e583e103ae 0x10d400f833902c6) (w 0x47c27d8131139e 0x1324242801d022a 0x5c12580150e4e 0x15743a7401d8e76)) (q (w 0x542e48060803f 0x13c2ed4061939e 0x92c4e780610efa 0x16fc3db4061802a) (w 0x1c9c26480610fe2 0x15e2030c9cf002a 0x1cea08ac99d032a 0xf243f6411f87ba)))) (q (q (q (w 0x18408f804f0efa 0x5c00a8727003a 0x190c00d40178e76 0x171c2728505135e) (w 0x267200dc4c9090a 0x1e200ec57707aa 0x5439380170036 0x5639d824d0e76)) (q (w 0x18ba00bca79018d 0xfe41e8401b8506 0x141c3e08a3a809f 0x66414584910926) (w 0x12144c4850f0a6a 0x82c051822a80c3 0x47e21183a4818f 0x4c61bd83c5072d))) (q (q (w 0x18c31782ab0019 0x18e15280ba801b 0x272205dc7db13fd 0x26e225809b04d2) (w 0x58e2b882111339 0x8b41e98469061d 0x273c2648485002a 0x1df40ef877082db)) (q (w 0x65610a82568307 0x6a628c8b3114f9 0x164a0d5c45904b1 0x100c1be899d0442) (w 0x16d42cc41af8ade 0x76e529801e8367 0x19441fa87b304cd 0xa0c27088e10766))))) (q (q (q (q (w 0x2fc08e8063001a 0x5f453d41f18082 0x1f7c06c800102f6 0x184431187b30d42) (w 0x1a0c343865b0f52 0x10402381f10d1a 0x60f680bf008a 0x1844141868d0019)) (q (w 0x18c00080db020a 0x3605f89728003 0x11e1578159045d 0x19da082c2850435) (w 0x2a431d415982c2 0x1d320b0c3a70012 0x14d42ed417b94a6 0x29f44ce84930afe))) (q (q (w 0x15ac1cc821f044e 0x3020bec48504a2 0x4aa060c50d1076 0x962095c553071a) (w 0x164a0f8c39f044e 0x6642ed828d0256 0xe3417f826f00de 0x154c1be80c103e2)) (q (w 0x20f40b7817d0a9a 0x15ac128848501f6 0x7c2060c1610992 0x30418a837d1076) (w 0x5f425a412b82c2 0xf409584850992 0xeaa060c1610182 0xdf40c98399044e)))) (q (q (q (w 0xc5401e883b030a 0x7fc1d38485079a 0xf62648a6103e2 0x89c10f81150755) (w 0x4143a841158732 0x11c3a641058dce 0x15e02b8105017e 0x11c3a887d301c1)) (q (w 0x3d40968137001a 0xe34137820300ae 0x55423d81150aa6 0xc94091835309f6) (w 0x75c07d883d0c2a 0x9443b5876d007a 0x22c40188a611396 0x13241e681f105fe))) (q (q (w 0x94c1d38015090a 0xf639380c103fe 0x5cc4ce819712bd 0x8b40048b4b0416) (w 0x3062648485002a 0xc400a820300ad 0x13242428a9f09f6 0x1b243d686f880af)) (q (w 0x3411a87a9008e 0x124c0dc806b020a 0x5540908057029e 0x61427d83610072) (w 0x48c54f8031062a 0xe2c41d847f0182 0x121426482a710a2 0x16fc23684710eda)))))) (q (q (q (q (q (w 0x7fc1298015045a 0x1dac206840907fa 0xe612889cf0816 0x8744ce40478ec6) (w 0x161c4c784930716 0x15e26484850b02 0x1bc1be833d00e5 0x12140a7821d0352)) (q (w 0x1dac02786e280d7 0x124c26e874d0ece 0x15c264848500d6 0x176c20f8047132e) (w 0x273c02b803904a2 0x72023c2530e22 0x26340398199043a 0x1214266850f0a6a))) (q (q (w 0x554447401d8572 0x12d437487530ed6 0x54242801d132e 0x16f43b6841f099a) (w 0xe40238505139a 0x11e393803d04a2 0x1d8c4cb850d0039 0x20ea00ec039139a)) (q (w 0x273c42885db0c1a 0x8aa027c4850992 0x16ac3e6854f0d5e 0x105c00e804e80af) (w 0x9440238419080a 0x76393803d0072 0x2cba01cc9770df5 0xf624283db0132)))) (q (q (q (w 0x11e3b5855d0ebd 0x240452c404f803a 0x10bc472809d0c3e 0xb643da860b0d12) (w 0x13ec32886550cb2 0x7b44cb88e305da 0x1d9c3af8763055e 0x1ae00a874d0e22)) (q (w 0x168417681e5093d 0x183c3ed8659056e 0x1db2037c2af0c0e 0x13c2e487f100d6) (w 0x1c9c12984c90ad6 0x13e3938251003a 0x26340a884df0df5 0x1db44cb84310a6a))) (q (q (w 0x1d8c21089cd0b7a 0xdb43b5407383fe 0x46a04cc50503fe 0x43400486cb0062) (w 0x236a018c45d010e 0x118c0188961015a 0x7ac3d486110d12 0x168416c86c90d8e)) (q (w 0xfc43ad4031855e 0xcdc19d80310e9e 0xfc438f4031860a 0x6641ef80310e26) (w 0x544113821d0446 0x14e429a898f131a 0x265c27d853b0a1e 0x7fc1f580730132))))) (q (q (q (q (w 0x94c26682510a0a 0x544e685bd0eda 0x182018c2b9090a 0x14d4082898d044e) (w 0x9440ed899709f6 0x27342de876d002a 0x1c9c018876b099a 0xdb40278505003a)) (q (w 0x13c0ff85050ed6 0x2d344cd401d803a 0x1b143d48679046e 0x2fc15789ff0d92) (w 0x3840854031802a 0x1f4c01880f50802 0x7a027c1e7002a 0x141c02781050062))) (q (q (w 0x13ec286850f0332 0x29243b682b9002a 0x132400e83cb0bea 0x5b200fc727090a) (w 0x121400a822d07ae 0x962018c5d30992 0xc1118493148a 0x1dac0188b4b003e)) (q (w 0x8b42e982530196 0x13242428727002a 0x6aa00fc01d0796 0xc5a018c4c9090a) (w 0x8744ce82bb010a 0xc8c1c28031029e 0x94c5a58007007a 0x5411684c9090a)))) (q (q (q (w 0x103c11185948063 0xc9a01ec85d09e2 0x19bc2c8851b0ade 0xffc2c18b32809f) (w 0x263c10e8223009e 0x28f401e830504b2 0x2d2c00380030062 0x13242428015045a)) (q (w 0x941ed403184a6 0x8b412985670062 0xf2c2648727002a 0x74093801f003a) (w 0x7c1e48762803f 0x7e3938251003a 0x1d840bd815d0ed9 0x7c00a875f078a))) (q (q (w 0xc600e81810ece 0xae44a3850f101d 0x13342e38485132e 0x2c8400f87270ece) (w 0x438940318062 0xc424d855d0e9a 0x94400a80bf003e 0x4388403d8e4e)) (q (w 0x94401e83870e9a 0x7c01887270936 0x1d32000c015017e 0x294c01ec72704a2) (w 0xd1400a801f0002 0x2741638ab68003 0x157440f404f8c3e 0xc9a000c01d0002))))))))) (q (q (q (q (q (q (q (q (w 0x214c0cc88fb0136 0x1ac3b6860d0a32 0x12144cb8b4f147a 0x148c00f845f0e4e) (w 0xe1c3b584c90062 0x1c9c12980618002 0x43b5808f0ec2 0x2bdc47d887e80d7)) (q (w 0x1bec59e860d10a6 0x117c393856d0796 0x7c589876d0742 0x5400e806b103e) (w 0x43b5876d0b6a 0x54035881f02b2 0x1d32035c01f003a 0x1a0c1da40738cce))) (q (q (w 0x1cc3a6894112ae 0x298a039c0bf0856 0xb642178425009e 0x13ec15781ed00de) (w 0xfbc03089970ea2 0x54039881f0e22 0x7c018806b003a 0x763938253169e)) (q (w 0x16d42b687d115ed 0xf9c3b5801d0eda 0x1c9c00f800100d6 0x23ec5a985908003) (w 0x207a00ec56d0b6a 0x410a802f0ac2 0xdf42b7899c803f 0x58a017c213079e)))) (q (q (q (w 0x134412b403186fe 0x85400a822d0ad6 0xaf2027c01f0002 0x20ea030c6c90f52) (w 0x1ae098800900f6 0x1be00f85cb139d 0xc640cb8007005d 0x1e24281d70a42)) (q (w 0x6640b480310011 0x8b4003851b160a 0x14140008215002a 0x178c2648485003e) (w 0x221c035400781da 0x1c1bd813d0a7a 0x13244cb825701da 0x1bc02785b5090a))) (q (q (w 0x85400a822d170a 0x1e3af801f0002 0x1e00385610001 0x1d3200ac13304d5) (w 0x1c03c401f8302 0x281c4c040018002 0x16bc18e85b0800f 0xbe22083c70b7e)) (q (w 0x14b4299832b09fd 0x13e2e480708063 0x1ae1c180c90775 0x17e1e3805f09cd) (w 0x4c2030c06111e9 0x1af2037c8871076 0xd6442640718842 0x15a2039c4510f62))))) (q (q (q (q (w 0x10c40df407b814a 0x26605d86aa810b 0x1c9a04dc1f90e4d 0xdd418f409d814e) (w 0x144c4f285ac814f 0xc94225839a8177 0x32e10587268183 0xcfa070c5bd1361)) (q (w 0xa5c39340ed85b6 0x4160a3872681f7 0x1c9a085c22b0e4d 0x89439340a38146) (w 0x2a60548726821b 0x1c9a08ac2270e4d 0x81c393411b848e 0x48e10a829e8243))) (q (q (w 0x1c9a093c2090e4d 0x53c393412b8296 0x4c60a88726825b 0x1c9a09bc21502a5) (w 0xa6c393413d8446 0x52e1458726828f 0x1c9a0a7c8530e4d 0x24bc393409f813e)) (q (w 0x54e493872682a3 0x1c9a0acc7eb0e4d 0x201c393415d9222 0x58e404872682c3) (w 0x2a520b6ca650e4d 0x237c393416f842a 0x5ee224872682e7 0x25ba0bec1870e4d)))) (q (q (q (w 0xe9c3934185842a 0x6a610a8872830f 0x1c9a0d5c9890e4d 0x85405541898312) (w 0x1a603487268157 0x1c9a021c0430e4d 0xae439340c7818e 0x6be0d787268373)) (q (w 0x1c9a02bc0570e4d 0x43b941bf91ee 0x23c3bf41d78eee 0x49c2aa41db83ae) (w 0x21040b941e58aea 0x1ff442f414b8296 0x57e1e1815e83cf 0x7720f5c68f11e5))) (q (q (w 0x65c15082cd05ee 0x22f403b89f083e3 0xb54220837b1432 0x9ec00d40778786) (w 0x1ecc30580168037 0x2b2a00bc6510caa 0x19a400b82e9069a 0xfdc1f6842b0c56)) (q (w 0x179c47e874a802f 0xaa4565862916a2 0xba41a681e1052a 0x10ac00b80e5061a) (w 0x22e045874a802f 0x3962b9844b0b55 0x20ea0fcc08f0ed5 0xf0c54189bf0696)))))) (q (q (q (q (q (w 0xff419341ff86f6 0x81e22082728407 0x254a104c6470d2d 0xfa4147420b84fe) (w 0x15b42c6858f1042 0x17041318540841f 0x12bc006873e8423 0xee01d80fe8427)) (q (w 0x3fe0aa815b0f29 0x8562c48b75029d 0x2cd210dcb390f45 0x42a10ec0d902aa) (w 0x105c4b1421f825a 0x1be039806e8443 0xf1c43081090635 0x6ca039c001064a))) (q (q (w 0x16d4185895d083a 0x1406a41098002 0x1c442ad80fe800b 0x8d40aa81dd03ea) (w 0x1eec30382a30f6a 0x13cc2b8819901b2 0x26642c8848901e6 0xd5c10982f501ab)) (q (w 0x8b421f835f06ba 0x17442058a550266 0x102c2e880d481ff 0x22fc10e81dc81ab) (w 0x84c06a82f105ee 0xefa06ac133045a 0xd3c06a8a19030a 0x3fc23c835506a6)))) (q (q (q (w 0x17442058a550272 0x153404140d58112 0x102c52a80d50732 0xd442ad80e70ba2) (w 0xf0c0c781e88107 0xf2446240d586f6 0x156c04185d10ed2 0x3407e40e78646)) (q (w 0x22417a82710842 0x2c2407883c9009e 0x39c193856f0b22 0x102c04185d10ec2) (w 0x3604185d101aa 0x13e3bb87bd0f45 0x35620785d101d1 0x15bc293804f0fc9))) (q (q (w 0x354193843900e6 0x35604182e508be 0x343838371009d 0x1418d81a4809f) (w 0xcc446981a90006 0x103c45484f10906 0xf1c0808255064e 0x1744116804f0002)) (q (w 0xe00680d50106 0xf1c0808015064d 0x20c006807f0ba2 0x1d7a001c55b0006) (w 0xc0104005801a 0x4ec3884003800a 0xc55f89a8800b 0x111c43340158ba2))))) (q (q (q (q (w 0xb0c17c81ad018a 0x2afc4cc816d002a 0x174420581630ade 0x200c00181330276) (w 0x102c0018abf0ba2 0x2c079821a802b 0xc55f88230ec2 0x2200ac75f002a)) (q (w 0xf0c08b81870502 0x153400a8a831432 0x17443af840b02c6 0x2d3c5948003157e) (w 0x5bc2c840038006 0x147a00ac56d0a3e 0x2894169851d0a2e 0xb142f681348043))) (q (q (w 0x34c0b582d6809f 0x20e08d871080ff 0x110411f87cd0775 0x256a062c5bf078e) (w 0xf1c062823f086a 0x15740eb40c58002 0x1dec047878681a7 0x25c022863481ab)) (q (w 0x3a609e8a5c81cf 0xe2207ec12b0e21 0x106c09140ff85f6 0x64c0cb801d064e) (w 0x9945a489c9067e 0x762da856d0002 0x70a080c5590f19 0x45e55f8159067a)))) (q (q (q (w 0x46e3b8842d0df9 0x1c42091c3450e21 0x135c388412b84aa 0x30c08986408267) (w 0x1d8a061c42d0fae 0xdec48180091432 0x201427d8b888227 0x118c21084270b66)) (q (w 0xd9c1b486890d42 0x159402886b30d62 0x4e64688592826b 0x76a09dc45313a1) (w 0x4552413d84da 0x206190808082c7 0x5ea058c4c10161 0x415f416b8b72))) (q (q (w 0x4a6094814a82df 0x8520a5c5b70421 0x64c0f8417b8b16 0x64e26c8710830f) (w 0x1c420cbc1fd0e21 0x13543884105820a 0x6a62658710834b 0x1c420d6c4cf0e21)) (q (w 0x7dc38841c3849a 0x5960b2871083b7 0x1c420b4c1690e21 0x53438841498292) (w 0x6360c68710829b 0x5d20bbc17902ed 0x5e409b417582f2 0x7760bc825a826f))))))) (q (q (q (q (q (q (w 0x652025c1790095 0x3f424a417982f2 0x5ba0f4c1a5032b 0x6620b7c2dd0a32) (w 0x268a0cbc19703b6 0x76e0f68aa30ffa 0x1ba0f8c00b0ebd 0x26144c9406f86f6)) (q (w 0x12140a6810683eb 0x7b44ac41078352 0x2840528008829b 0xdec0fa40a1938a) (w 0x1140a2820c814b 0x7b456582e683eb 0x183c329804e83ef 0x7dc0a18637102e))) (q (q (w 0x7b426081f50bda 0x1661a78058809f 0x16340a783330175 0x2ee2b684eb16ce) (w 0x43e288810f0a8d 0x2c420fac54b13b1 0x163a0fbc1ad02ca 0x10fc34041fd957e)) (q (w 0xc01b873c841b 0x5ec53642118e9e 0x4da0bdc1a501fa 0x3f424c40238046) (w 0x8145054137834a 0x21b40db42138882 0x84a0dbc50b089a 0xf0c02485b106b2)))) (q (q (q (w 0x80a10ac44106f6 0x5860b083990cea 0x52627981490925 0x93a101c55b0105) (w 0x13ec29581a1065e 0xa8c15282ab0b66 0x25f41dc41a18842 0x16bc2d8854d13c6)) (q (w 0x33420d82788437 0x12066c56d0b72 0x71c59f421d8ab6 0x11044d3854b036e) (w 0xc9a0dac1b50b86 0x14c42db80bb01ca 0xefc18381ea8177 0x7540ba40e5815a))) (q (q (w 0x7560f28198836f 0x69c2718209050d 0x13ec3f9852d065a 0xbb4151825f0b66) (w 0x69e0f684c511c2 0xa8c12f82b10269 0x159435a865b05da 0x3ee07d821e826b)) (q (w 0x79614c8207064d 0x28d20f5c12707bd 0xbb42f2813501ee 0x3de2b286b50cb6) (w 0x6da09ac1ed1345 0x144c0a74035806a 0xc4a05dc2910176 0x147419341b7819e))))) (q (q (q (q (w 0x4a403389b30672 0x15b4021809d028e 0x68402841298832 0x1a84359868908ca) (w 0xb220d0c5650d62 0x13433081a106ce 0x16cc27d81290dc6 0x15ec1d082a30556)) (q (w 0x28fc36886ab0d1e 0x14c35986890ada 0x1a843b389770df6 0x1ad432d87a90d62) (w 0x62c575404d8aca 0x137429584fb0b66 0x158c02883e7039a 0x159435886a10ada))) (q (q (w 0x1282094c6fb0ece 0xf0418381290a52 0xbb413a8233015a 0x1d944bb804d0cda) (w 0x156c029837b0ece 0x196c2b185df0e76 0x1aac34786b50f52 0x2532094c4bf0aca)) (q (w 0x1cec2cb812912ee 0x12fc2b286b50f52 0x24f2094c74d0ec6 0x213402683591402) (w 0x25343b2805312ba 0x1ad43d4873b12ee 0x2d42cb84bf0aca 0x1d343b181290ab6)))) (q (q (q (w 0x21fc2cd404d8406 0x1dac029857d0a62 0x2d2094c557009a 0x84c024835914d2) (w 0x14c1bd804d0786 0x13603d80088093 0x1cea024c21d0091 0x159435a87a90072)) (q (w 0x31c08281988073 0x2203dc0a3010e 0x53c03d8087820e 0xdec01c816f13aa) (w 0x1d34029855b0092 0x58201cc21d016a 0xdec1e1820508fe 0x240b48a9680f7))) (q (q (w 0x20ec2b9899d0196 0x3f424281c7092a 0x1ec01c84bd020e 0xdec024855b0106) (w 0x14094403980a6 0x5940ea40498ab6 0x156c0d884850372 0x14c01c837b0092)) (q (w 0x65c0d2810e8093 0x84c28885ab0aea 0x1ee2e183c306f6 0x12403d81ad0369) (w 0x77401cc0530072 0x3dc0c840498ac6 0x69c12f8295069a 0x1a3c35082ed0162)))))) (q (q (q (q (q (w 0x1aac358865b0c22 0x159427781ed0d6a 0x6f446787670eca 0x1dac3a6856d02a2) (w 0xe42cb8049045a 0x7cc3b540398ab6 0xe63b185570072 0x14c01c80770169)) (q (w 0x12641d891e8073 0xab43dc80d90112 0x112c1938415016e 0x1de029803908a2) (w 0x1ee46780811135 0x20c05a80770e75 0x165c4a6855b0e9a 0x45c05a40778072))) (q (q (w 0x1144225832700ee 0x1d9a03bc0390ab6 0x1dac334857d06ce 0x254414a83ed015e) (w 0x54c04486e3146a 0x118c23283e70092 0x1ad435986110d12 0xc9c19484210aca)) (q (w 0x1dc41d8597129a 0x1144029844b0ab6 0x14c03b807b0072 0xe4228844b064e) (w 0xe601c84410ec6 0x1dac2728b8713b1 0x2dc3d34049897a 0x61405580a480ef)))) (q (q (q (w 0xdec1e2894b133e 0x2060d4849280f7 0x1da4052c0010ec9 0x276401184908157) (w 0x134c27287cf0a96 0x1ee000807a8047 0x2982011c5c70045 0x1b0c41c40af8266)) (q (w 0x12e415a86f68163 0x7fa07bc1ed04c2 0xc9a082ca1910f2 0x1734053818f041a) (w 0xdec4ea8086814f 0x10e421f815e810f 0x2de05b87ba820f 0xef42a980350485))) (q (q (w 0x41c053403583c6 0x210a053c3c30816 0xdec4df8433110e 0x45e01a8124821f) (w 0x1d7a092c27d049d 0x4a62b08769078a 0x2baa08bc0d1022d 0x54e107815189e6)) (q (w 0x43a0afc1330ad5 0x57a050c0a1019e 0x4ec00441618b6a 0x1be2da806e82d3) (w 0x82c371416f8182 0x1bec08780a1015a 0x70c39d8061055e 0x1d9427e812b0e9a))))) (q (q (q (q (w 0xd443b487670002 0x4ac2ed41858252 0x4a43b6818502be 0x1e20c2c76908be) (w 0x1da4094818502c2 0x1a4c25384e682c3 0x29ac443863f08a6 0x43c05080ad00f6)) (q (w 0x27cc09480610df6 0x43b284fd02c2 0x43a030c7670ed2 0x7b416086fb01a2) (w 0x18439d824b0e9a 0x1d9c00087650252 0x1861a8876902c2 0x1db4060806f06a1))) (q (q (w 0x4a43b4800100c2 0x43c380406180f2 0x1ea44fa8977015a 0x1e243c882af1466) (w 0x70c53087e30e82 0x1e2c000813302be 0x1ee000816f015e 0x1ec0998a610691)) (q (w 0x1e43b4812900c2 0x102c083854280f7 0x151408340a19432 0xc03c40af887e) (w 0x1bea099c24b0e76 0x7b439d80ef0a06 0x1d8c099874d05d6 0x43b287670eda)))) (q (q (q (w 0x1da403d806106a2 0x304037834881df 0x4a407780790002 0x792030c76900c2) (w 0x86c062817905e6 0x406084410b7e 0x4a403d80ef00c2 0x2a3403c40618ed2)) (q (w 0x1da41a884d3078a 0x1214040406180c2 0x1ee45782ee80df 0x2ad2040cab11261) (w 0x106404040c58552 0x3be1448b1a8103 0x374008800f15a1 0x205c30386830432))) (q (q (w 0x9fc0588b0b158e 0x10ac31e80b30126 0x1d3400087650ece 0x1cec3038090801f) (w 0x1b8c007824b01de 0x1db43b480610ec2 0x2cb400a400f8ec6 0x1c44e4401185b6)) (q (w 0x24c05f87bb0546 0x10b448686fa80e3 0x4430e40918842 0x1cec12580910c7a) (w 0x4371875f00e2 0x1d84047800f0b6a 0x1e43b1876900c2 0x460308760801f)))))))) (q (q (q (q (q (q (w 0x362038c14501cd 0x2f4062408f9656 0xb2a048c86b0fea 0x9dc2f68045028a) (w 0x23c3a580bd009e 0x57a022c42b0982 0x7e410883c90bae 0x3c22f876b0022)) (q (w 0x3439d404f8ed2 0x7e4108804f02f2 0x157c007876b0022 0x1dac01b874c801b) (w 0x36007800d0abe 0xa8c15780150ed9 0x1d7c05f820b0816 0x1dac0fc85c90e76))) (q (q (w 0x3c006801105ca 0x562af87690002 0x13f400988e905f9 0x19ac010403783da) (w 0x23141a180370eda 0x1d7c1e4840b0232 0x1a840a1876502e2 0x194c32b87db102e)) (q (w 0x70c4f988e10ca2 0x43b581f90b92 0x1da4049827f08be 0x543b3855f0022) (w 0x36371800d001e 0x3e3b4812b0e99 0x1d8c3b683350e75 0x343b589950496)))) (q (q (q (w 0x1da400780610ec2 0x80200ac74d0156 0x409e83350496 0x26b430d8820806f) (w 0x1d3c2e5803701aa 0x3c00a87790ee2 0x1da43b081f9001a 0x1cea007c76700c2)) (q (w 0x2943b183f30386 0x76151801c802b 0x9d403b89530df6 0x1db439d87e9017e) (w 0x3400a841905ca 0x3c03087690ec2 0x563b587690386 0xaa4470812505f9))) (q (q (w 0x194434f83690566 0x10ac58d825d05b2 0xde26081ed09fa 0x19440d187b3023d) (w 0x137447087f500f6 0x6cc3f082750842 0x7b40fc876d0fd2 0x106407a85fb006e)) (q (w 0x4a027c0a50982 0x37c10b88d70d92 0x97405e804501ae 0x7b4260842b09fa) (w 0x137427d84c28027 0x1f8416d85c104ea 0x187439d85b50fd2 0x2fc00981ed0eda))))) (q (q (q (q (w 0x106405284c1009e 0x1da40308761001a 0x1d8c3b5800f002a 0x2acc00e86fc802b) (w 0xb943f4827500ee 0x2d240a986fc803b 0x741f388211626 0x341f980d50b6a)) (q (w 0x7e43bc8001027a 0x7603087690ec2 0x1de400e81c30401 0x1843b4876103f2) (w 0x7e400a8771001e 0x5e200ec0610ec2 0x13ec5734045845a 0x13744708a250cae))) (q (q (w 0x1fa43f08275053a 0x82027c5b503da 0x80402788210c42 0xdc06a85b5008a) (w 0x7426082e5001a 0x1de4000813d0ee2 0x1d840fc8015001e 0x2082010c0610ed2)) (q (w 0x13c16d85b51692 0x4c10086fd01aa 0x130401080bf0172 0x4f4007800d003a) (w 0x543b887790002 0x1843b4876103f2 0x40c0e2400f8ece 0x172420980f30232)))) (q (q (q (w 0x1dac0788a4d0792 0x1d7c3b4800d001e 0x157c030876103f2 0x34291801e801b) (w 0x2d943b1400f8ed2 0x3c4fb86410be2 0x2bcc38140138022 0x5615182ad121e)) (q (w 0x7613a84191261 0x541058ab30dd6 0x1e5c09e87990afa 0x343b4800100c2) (w 0xc9a00ac011017e 0x14440cd857302fe 0x10a42d888cb0b5e 0xa9415584210846))) (q (q (w 0x3459289c30546 0x1f3a00fc011017e 0x2bcc487402183ea 0x1b8a01bc2a30d16) (w 0xdc1058ab3003a 0x343b6876b0afa 0x7600880bf001e 0x6742108a8b1009)) (q (w 0x1964346890f023e 0xa9415588170f66 0x183c30883090546 0x7c59286090c0e) (w 0x4405f800d01b2 0x26f441088aa803f 0x19406d403785be 0x271c01581c10c66)))))) (q (q (q (q (q (w 0x30c203860704fa 0x46c156845b00ee 0x23437280370dfa 0x1dc43bd801f012e) (w 0x148c00a801d0ef2 0x4c05f800f001a 0x232a009c7690022 0x562108429161a)) (q (w 0x21fa009c55f0025 0x15f454085990a22 0x4e009873a803b 0x1da400681931435) (w 0x1da40e180130ebe 0x7e0ef80108027 0x171c03c40138026 0x4e3b4800d0026))) (q (q (w 0x1042015c18102f1 0xaa01bc3271076 0x4c3b4800d0a46 0x1a6414e80228057) (w 0x13943b485c70832 0x1c40484023801a 0x9fc31e808b002e 0x8c37140178856)) (q (w 0x4c00780170026 0x286a007c0790022 0x4e26987630ba6 0x1d7c3b4800d001e) (w 0x3e3b6801103be 0x384193857d00f1 0x3c2de80ed05b6 0x5e00687690056)))) (q (q (q (w 0x18f4371808100f1 0x5c37d861d085a 0x3400780110056 0x4c006400f8ebe) (w 0x7c3af800f0ed2 0x3e2a58036801b 0x2e22006c55b0019 0x8443bc4011833e)) (q (w 0x7e4ea8008802f 0x8e3be80390f21 0x24aa00bc0170ee1 0x114c02d402b85a2) (w 0x116082873a806f 0x13e3a682450e75 0x15a41b781b70011 0x1d7a02dc37b1076))) (q (q (w 0x7c43b04045808a 0x1d8401c876c80c3 0x1c61fa81ee80cb 0x1de3a781df0ea1) (w 0x2ba03cc49d13fd 0x88419340818696 0x51c4d9408b81c6 0x340f5408d801a)) (q (w 0x7a441d808f8332 0x12140dc83eb03ee 0x2642b24091801a 0xe54085409389fa) (w 0x8c2024c00d0092 0x19443da87db00f2 0xa4024827502ae 0x143a64049855e))))) (q (q (q (q (w 0x2343718049000b 0x4dc3b2854b0aa2 0x69404889d90ec6 0x19407e80a709ca) (w 0x126006876b0016 0x32c06385851339 0x1bc24a836f010e 0xa425e84bf090a)) (q (w 0xdac0b686fb0dc6 0x3f42b187630bba 0x2c032803906f6 0x44a014c00d05ca) (w 0x102c1e180a3020e 0xa422f806f94be 0x1dac0248005001a 0x340414005801a))) (q (q (w 0x182002c0050e76 0x1dac0028029870e 0x12617281dc800b 0xf02030c22d0ac6) (w 0x16422981b709b6 0x200c2a5888702fa 0x173c0fd8abf03fa 0xdac37d80610e9a)) (q (w 0x29c272876d0ec6 0xe6006803906f6 0x106404e805b0085 0x10e00680c710b6) (w 0x1665c5835b158d 0xdec181836f003d 0x146c1b28362803f 0x144188845300ba)))) (q (q (w 0x247c1f388870332 0x146006810b024e 0x4bc02a845306ed 0x6ec368803f13aa) (w 0x2a451b87a50012 0x125c03480510112 0x1d942428a2f003e 0x1b8c07c829500b2)) (q (w 0x117c1bd80c70086 0x2afc35986890d56 0x2c032836b0df6 0x233c2b286b50c22) (w 0x3f801a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2040039),(1,139103321989175),(2,117106310848552),(3,77380661420845722727334087),(5,139102516093015),(6,53),(7,9261387053815192789198),(8,13577312605488242204717),(9,136905372639328),(10,348491517757937791794881835936488932982830),(11,954831297166606400),(13,1842040971433844782),(14,77380661434361470149968085),(15,8523364153084907610258),(16,9445872508951737368740),(17,1008875593884500054),(18,16980295892),(19,10920981455571303825425),(20,139102583955577),(21,7932924208294994952351),(22,1148554809748234455),(23,9408961002007292469438),(24,61146779985817827149733313980473409580),(25,436900847076171831),(26,4665503919204100297630403827720233),(27,64987400612104734696980625),(28,76473450389659849297682473),(29,896320791733747847),(30,16710631476),(31,344405636525108758079688803538242135056425),(34,1139534415211954230),(35,2064596),(36,136351656189993),(37,75325540171817),(38,8117535783460613013638),(39,8120696886),(41,1736825),(43,42540468468896125929040758836617707572),(44,8376949637234073241963446499876868),(47,77380439947316950917095584),(48,66524816007209),(49,562985691509088278),(50,8456708182),(51,1148538315798208669),(53,999917878961758355),(55,9335065929424986439732),(56,1837537373954220110),(57,136904298946775),(58,3468280650071825096723),(59,117661972824128),(61,34156139369251541522808880),(62,138555109834872),(63,7932924208295196221575),(64,8302039254647887798422),(66,1697926885017133087),(69,527424723351978585586406686865),(71,1017933926738804908),(73,38387859393794253418668087),(74,139104932995288),(77,1013428127953821748),(78,117108525670452),(79,968361341596360756),(80,9335174021313736646805),(81,117107988783156),(82,2039910),(84,117107988668468),(87,1013432526336352469),(90,2064505),(91,34088551702548),(93,1148557009375387700),(96,1148544363515281623),(102,140204712927389),(105,116556622135398),(112,9408961006404130816159),(114,8377184876975509421504930320293911),(116,9335174030109627949108),(117,16643711061),(120,1139547610023633044),(121,1139547610023633084),(123,450657931555735156025012486185),(124,1585329197751574557),(125,801735851965055028),(126,11073388584),(127,487786762452263784792686256157),(128,136354475016277),(132,5172640921855542077620071496843420),(133,846774597487591476),(134,12684795956),(135,9335025397028340621462),(136,864796144030818462),(138,11074183220),(139,569519521387219274613153587241),(142,563003285842878486),(144,12282388532),(145,16710533160),(147,12550823988),(150,11611185204),(152,11074052148),(154,11806425149669825126431),(156,9335115471768526487716),(157,972895730904850567),(163,139100905775156),(164,1139538264241578024),(165,77078356138432274840223933),(166,34155954726160522683949078),(167,139100905914420),(168,1148557009106755743),(172,1148557007965921332),(174,1139542110049198132),(177,1121518367436087502),(178,127005338427432),(179,136351656353846),(180,7969961827572535935108),(181,1148557008301187124),(183,77078356174456672470360277),(185,9408623198495705374772),(186,1035923583015108649),(187,1035927981061619753),(189,633901773564531379452405776424),(193,123159665344608),(195,5172638442649035714316601402818702),(196,1139508573870653492),(198,8560081975006121230376),(202,1044959371517657128),(210,16175145000),(212,15638257704),(213,1085495068713132084),(215,76473265994280010949894196),(223,8117540287063797243956),(228,571992890830938134),(231,15502590004),(233,72540235113777322879426582),(235,116556286443604),(236,9408960997608440193181),(237,34155954726160522683949087),(238,136352328237097),(240,1441221704109383721),(241,15436669071),(243,1445691218205130783),(252,8322211925),(256,1139528367697477686),(266,77380661330765482836009150),(276,136905372737751),(290,12953510009),(292,16711606324),(295,4575283464424686731308),(328,140204713058492),(329,126457864577158),(330,153934379589637),(352,38387564200849226951163935),(353,106115691282591),(360,105015642783903),(368,16644735101),(369,140204444623064),(373,4685981958109330333737),(382,111225861386506744732450857),(415,1153061707037786271),(419,1753173),(437,69825498374175),(439,1004420928699408543),(448,12953509940),(455,138555109081173),(462,7933045821429597528223),(465,126458065264742),(468,123159530381408),(471,279253416017051656),(473,37783101313557161721692201),(478,8191322758108935544991),(505,4685936918815998222391),(607,131956831363177),(621,968361341193601156),(627,1121518367436087494),(631,544997681681367081),(635,279253416017051668),(671,972895731307413637),(673,9187478466036428349572),(765,4169428084752130891798),(776,3547417),(785,3547433),(813,3547457),(836,3514721),(837,100066161860671),(839,3383655),(848,3481969),(852,1153061709319749822),(887,1116978477548609557),(888,4685936901222000156713),(932,138550679609398),(1005,3383679),(1007,1441220604597764125),(1008,1148557009912430812),(1019,1153061709319864508),(1034,121510330744989),(1050,170978420703292),(1066,227052842434582),(1076,572010482681298975),(1090,140204578291884),(1091,139103053717710),(1092,1013431976379195542),(1101,126451958226985),(1104,34156139369260889183748144),(1124,9297978754048064987190),(1126,138548934615101),(1127,131949516365865),(1131,1837530776884428881),(1136,1441214007528095785),(1139,108313439338637),(1153,999917878962176135),(1167,990910129817288852),(1174,623989487689483388551901184148),(1178,1819489987478298665),(1196,31132238211059700178690070),(1203,9445881521099398045855),(1243,140204712665279),(1252,1148557009912316094),(1257,1121518367436087431),(1258,8523395679382683246727),(1273,131956831232041),(1278,111225344864159681416273961),(1290,140204713058524),(1291,9445881516149313994911),(1313,1044959372592316565),(1326,1139547611097366716),(1327,1139534415213011092),(1363,37783101318059662709833774),(1364,227054990057510),(1372,1720444884026400827),(1374,1823980390281453574),(1375,139101174472756),(1401,140202699489439),(1410,76775645027646455489609894),(1424,2064469),(1430,9445881522747323621566),(1437,139103322218702),(1444,1153061709319626942),(1447,16711688244),(1457,572010484828979255)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2608124 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x13404580cf006d 0x3420c809d013e 0x32401b83268087 0xbfc247801f035e) (w 0x275426d401f801a 0x247a01bc453006e 0x7c01b8887022a 0x3e414a80590eca)) (q (w 0x1b4409780430dc6 0x4b409880270586 0x2afc37d803f0282 0x1a24032874d06d6) (w 0x1acc3b386110c46 0x159403086b50d56 0xe4467837b0016 0x1bc3b1401f801a))) (q (q (w 0x34002876b003e 0x239c036813e803f 0x12c0ba809f0396 0xd401d82930012) (w 0xc0c1b783bd022e 0xac16880d106f6 0x1292013c00d0242 0x247c443839d060e)) (q (w 0x6240158155004e 0x1aac347812106f6 0x9e006889b0aca 0xdec1c9836f1205) (w 0x3405180a90012 0x221c1c8813a8057 0x3405180a90012 0xd408a8138806b)))) (q (q (q (w 0x2403f814f0056 0x1bec01380a30152 0x13940278245010a 0x1d943b1800b00ca) (w 0x1142b2873b0242 0x7c0e7889b070e 0x9e006876b000a 0xbf41b48011049d)) (q (w 0x2ae44fe81e109de 0x1f6c35a865b03da 0x159435886a10d56 0xe043a6401189fa) (w 0x1d9401387670022 0x73c39d87631136 0xe1c00f8065008a 0x34002876b0016))) (q (q (w 0x2cb2002c76b0052 0x48a005c159136e 0x2a429f4011801a 0x140088768803f) (w 0x1aa40a887f6804f 0x1600287688053 0x297a015c00102dd 0xabc0a640358142)) (q (w 0x924087873b015a 0x1d940f682c10df6 0x43b6874d0ece 0x341e280950056) (w 0xac01a87628057 0x9e013876b000a 0x340138b4f0009 0x17340d28020804f))))) (q (q (q (q (w 0x3ca010c00d01fa 0xae00680f1021a 0x740a5835d110d 0x13942698291142a) (w 0xfcc39d401d8b6a 0x2d3c3a687650ec6 0x3401580010492 0xd6124873a8057)) (q (w 0x14013802b0ec1 0x743b6402b8ed6 0x221c27887e0803b 0x1a2c4e48b4915e6) (w 0x16d4116814d0546 0xdc005874c806f 0x2fc3b687670b6a 0x2e0068011003a))) (q (q (w 0x1d9200ec00d0069 0xac000801d0016 0x9c00287610ed6 0x2e0068b4e800b) (w 0x6aa00ec5570009 0x3400f40278aa2 0x7600e8768803f 0xae1e180811111)) (q (w 0x3ea01ac1ed0fbd 0x205201bc00d013a 0xdec0df809f02d2 0x23343784039801a) (w 0x56c43486fb0072 0x1cec2bd87650ec6 0xf1400f80110002 0x72201dc005003a)))) (q (q (q (w 0x3da01fc57b119a 0xfc3a187451192 0x2b44e9800900d6 0x1cc04d802b015e) (w 0x142bd803b0452 0xf1400f80110002 0x1db2015c00d003a 0xac00e83c505c6)) (q (w 0x1a2c0ed86fa8077 0xe42a1892c807f 0x1d9c060803f08aa 0xdec000857b0eda) (w 0x43b2873b078a 0x15c0c388848073 0x15ac02f80070222 0x26c1e285bf042a))) (q (q (w 0x139c1ac800103c6 0x1ac3b6800d02c6 0x274c2a181770012 0xec01c8073015e) (w 0xf14008801f0056 0x7400080050af6 0x4400e400785ca 0x1e00387608013)) (q (w 0x742698027006d 0x3c4b3401f801a 0x19c00f8173142e 0x3e006801d0b7a) (w 0x7400fc00d0079 0x4c00e4007800e 0x9e157800716c6 0x56c4668835046d)))))) (q (q (q (q (q (w 0x2fc0e9402b817e 0xabc00e80010eca 0x9e0048007004e 0x24d403a80411579) (w 0x256427b83af085a 0x56c05f868b0df6 0xca400a8032806f 0xfe4070833f064e)) (q (w 0xac37182a30556 0x4740318037001e 0x2fc002857b0026 0x24013876d0b7a) (w 0x74052801d000e 0x118c1418030801f 0x1944341869f11c2 0x2a9c0f6815b1552))) (q (q (w 0x2fc2fd814d0556 0x1c400d807a8027 0x6c46b401588c2 0x4c00a83b31142) (w 0x17ec0a682ab154e 0x18c4f9876703da 0x740008005023a 0x1c004800f017e)) (q (w 0x1d9c0ec803e8027 0xd442a8650802b 0x1d9c3b180150dc6 0x7400280130eda) (w 0x1c00780bf004e 0x43b2800902b6 0x72002c73b003a 0x9240068005007a)))) (q (q (q (w 0xb84002c00d003a 0x260028052800f 0x1f2007c0050ebd 0x1da2009c009000a) (w 0x3fc37140158012 0x9d40a384990eda 0x297427280e90176 0x1d8426980050ed6)) (q (w 0x1d34007800d03f2 0x5439d800d169e 0x3e2ae800e8037 0x5200dc7670036) (w 0x1d8200ec00d0246 0xbac3b6402783f2 0x51c22a80288057 0xac3b5803f0b6a))) (q (q (w 0x7400a875f004e 0xa6006801b000a 0xa43b584550211 0x1db401f855d004e) (w 0x117c00e82eb0ebe 0x1400d8523002a 0x1cec00a80010eca 0x6c00f80148037)) (q (w 0x76006810a8037 0x922013c00d024d 0x340ae4029801a 0xc6006816a8057) (w 0x3f2019c00d0329 0x340bd4035801a 0x1e240008100801b 0x6c00283a8806f))))) (q (q (q (q (w 0xee00d87628073 0x8459d83730019 0x2d43d0400d8b9a 0x3601d8229001a) (w 0x3401d8229000d 0xb9411481dc800f 0x1daa003c03b000e 0x1c0078005004a)) (q (w 0x142ac8016800f 0x155c007c01b001b 0xc1c74017800e 0x5c3bb80070eb2) (w 0x5e01d8229000a 0x1da2010c00500ed 0x5c00480210016 0x59a003c767000e))) (q (q (w 0x1d14002873d0452 0x5e00d80070e82 0x1cf400b82010e91 0xda003c007000a) (w 0x443c6401785d6 0x1a010c01b0072 0x840028771002e 0x2c3c640178036)) (q (w 0x6c00b87530072 0x3c0498006802f 0x155c0038523097e 0x443b480050746) (w 0x664013801c801f 0x5940478326803b 0x8625984b50622 0x7601581650039)))) (q (q (q (w 0x7458281d10319 0x243d081490042 0xc1400c8a430022 0x1401a84930672) (w 0xcc00385230b2e 0xb8400784850352 0x1d92007c0050022 0x66007800705d6)) (q (w 0x643b580030e99 0x1240074019802e 0x3400ec0190002 0xc3ac400d8036) (w 0x400e800d0ed6 0x155c001c0170032 0x1417580d3001b 0x3e0038003001e))) (q (q (w 0x5e3a7800b0eed 0x3400b855d0005 0x1dda001c005001e 0xd1a006c0050022) (w 0x36004800d0006 0x75c175800b0e9d 0x241a380050eee 0xe0038003001a)) (q (w 0x1e32004c0530eed 0x1564004400d8046 0x334009400f800a 0x3c001800d0f46) (w 0x2dc38340138036 0x16e435480310546 0x2437787a31642 0x110400980050006))))))) (q (q (q (w 0x3400787830f46 0x2407580030036 0x360088009800a 0x1942007c1e70269) (w 0x7b4176814d01ca 0xe001876c8023 0xf1c00080110ec9 0x12f401782a30882)) (q (w 0x2401d8003005a 0x2c3a68007001a 0x140c1400b8012 0x1bea005c00b0036) (w 0x3e3b2815b001e 0x40078031008d 0xc0028007001a 0x2400f80090016))) (q (w 0xa400a40018e76 0x2 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h16 h28 h36 h44 h58 h59 h64 h92 h100 h114 h123
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have good : Claims4 f s2608124 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1223,Z2359,Z3359⟩,⟨(R u65 Z446 65),Z1514,Z2486,Z3756⟩,⟨Z707,(R u114 Z1757 114),Z2813,Z3972⟩,⟨(R Z1011 u28 28),(R u121 Z2102 121),Z3187,Z4129⟩⟩,⟨⟨(R u65 Z70 65),Z1319,Z2382,Z3514⟩,⟨Z492,Z1550,(R (R Z2615 u49 49) u59 59),Z3829⟩,⟨Z772,(R u101 Z1889 101),(R Z2856 u117 117),Z4033⟩,⟨(R u21 Z1080 21),Z2170,(R (R Z3236 u59 59) u64 64),Z4165⟩⟩,⟨⟨(R u12 Z149 12),(R u92 Z1375 92),Z2414,Z3578⟩,⟨Z528,Z1580,Z2654,Z3881⟩,⟨Z883,Z1957,Z2907,Z4056⟩,⟨(R u21 Z1132 21),(R Z2222 u123 123),Z3297,(R u21 Z1132 21)⟩⟩,⟨⟨(R Z352 u69 69),(R u21 Z1461 21),Z2437,Z3645⟩,⟨Z647,Z1601,Z2768,Z3946⟩,⟨(R Z959 u17 17),(R u101 Z2000 101),(R u58 (R u57 Z2956 57) 58),(R (R Z4104 u36 36) u100 100)⟩,⟨Z1187,(R u101 Z2320 101),Z3317,Z1187⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u121 Z1268 121),Z2366,Z3433⟩,⟨Z459,Z1530,(R u114 Z2579 114),Z3762⟩,⟨Z719,Z1782,(R Z2832 u53 53),Z3979⟩,⟨(R u92 Z1020 92),(R (R Z2139 u41 41) u44 44),Z3200,Z4134⟩⟩,⟨⟨(R u1 Z92 1),Z1331,Z2387,Z3521⟩,⟨Z505,Z1557,Z2626,Z3854⟩,⟨Z805,Z1905,Z2869,Z4039⟩,⟨(R u85 Z1103 85),(R (R Z2195 u44 44) u59 59),Z3252,(R u85 Z1103 85)⟩⟩,⟨⟨(R Z164 u36 36),(R u92 Z1424 92),Z2418,Z3608⟩,⟨Z551,Z1585,(R u114 Z2675 114),Z3886⟩,⟨(R u114 Z922 114),(R u37 Z1961 37),Z2911,Z4063⟩,⟨(R u21 Z1144 21),Z2261,Z3302,(R u21 Z1144 21)⟩⟩,⟨⟨Z400,(R u85 Z1484 85),Z2472,Z3665⟩,⟨Z663,(R (R (R Z1629 u16 16) u28 28) u64 64),(R u114 Z2792 114),Z3952⟩,⟨Z972,Z2025,(R u92 Z3098 92),(R (R Z4111 u36 36) u100 100)⟩,⟨Z1197,Z2330,Z3322,Z1197⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u121 Z1280 121),Z2370,Z3439⟩,⟨(R u12 Z470 12),Z1539,(R (R u114 Z2588 114) u122 122),Z3787⟩,⟨(R Z747 u16 16),Z1808,Z2840,(R (R Z4022 u36 36) u100 100)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2156,(R Z3207 u122 122),Z4140⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R Z1363 u25 25) u28 28) u59 59),Z2392,Z3545⟩,⟨(R u12 Z515 12),Z1561,Z2639,Z3862⟩,⟨Z812,(R u101 Z1932 101),(R Z2884 u64 64),Z4046⟩,⟨(R u85 Z1108 85),Z2201,(R Z3262 u123 123),(R u85 Z1108 85)⟩⟩,⟨⟨Z288,(R u92 Z1433 92),Z2425,Z3614⟩,⟨Z557,Z1591,Z2682,(R (R Z3906 u36 36) u100 100)⟩,⟨(R u114 Z929 114),(R u101 Z1986 101),(R u121 Z2943 121),Z4069⟩,⟨(R u85 Z1159 85),Z2276,Z3306,(R u85 Z1159 85)⟩⟩,⟨⟨Z404,(R u85 Z1493 85),Z2477,Z3689⟩,⟨(R Z669 u69 69),Z1635,(R u114 Z2796 114),Z3960⟩,⟨Z982,(R Z2034 u36 36),(R u121 Z3138 121),Z4115⟩,⟨Z1202,Z2341,Z3328,Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z1309 u25 25) u28 28),Z2374,Z3505⟩,⟨(R u12 Z474 12),Z1544,(R (R u114 Z2593 114) u122 122),Z3823⟩,⟨Z757,(R (R Z1813 u97 97) u100 100),Z2850,Z4027⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z2166 u122 122),Z3231,Z4153⟩⟩,⟨⟨(R u65 Z128 65),(R u92 Z1369 92),Z2409,Z3570⟩,⟨(R u12 Z519 12),Z1569,(R Z2645 u123 123),Z3868⟩,⟨Z819,(R u101 Z1937 101),Z2893,Z4050⟩,⟨(R u85 Z1112 85),(R Z2217 u123 123),Z3293,(R u85 Z1112 85)⟩⟩,⟨⟨Z334,(R u92 (R Z1444 u76 76) 92),Z2429,Z3618⟩,⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z1597,Z2691,Z3940⟩,⟨Z944,(R u101 Z1996 101),(R u58 (R u57 Z2949 57) 58),Z4076⟩,⟨(R u85 Z1170 85),(R u101 Z2311 101),Z3312,(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z437 65),Z1503,Z2482,Z3719⟩,⟨(R Z692 u16 16),Z1656,(R Z2803 u117 117),Z3966⟩,⟨Z989,(R Z2060 u100 100),(R Z3155 u117 117),Z4122⟩,⟨Z1216,Z2345,Z3339,Z1216⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1230,Z2361,Z3372⟩,⟨(R u65 Z449 65),Z1515,Z2487,Z3758⟩,⟨Z709,(R u114 Z1758 114),Z2814,Z3974⟩,⟨(R Z1014 u28 28),(R u121 Z2106 121),Z3192,Z4130⟩⟩,⟨⟨(R u65 Z71 65),(R u92 Z1325 92),Z2383,Z3515⟩,⟨Z495,Z1553,(R (R Z2616 u49 49) u59 59),Z3830⟩,⟨Z774,(R u101 Z1891 101),Z2859,Z4034⟩,⟨(R u21 Z1081 21),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3239,Z4166⟩⟩,⟨⟨(R u12 Z152 12),(R Z1393 u123 123),Z2415,Z3579⟩,⟨Z531,Z1582,Z2656,Z3882⟩,⟨Z894,Z1958,Z2908,Z4058⟩,⟨(R u21 Z1133 21),Z2250,Z3298,(R u21 Z1133 21)⟩⟩,⟨⟨Z353,(R u85 Z1475 85),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3649⟩,⟨Z648,Z1605,(R (R Z2778 u50 50) u53 53),(R (R Z3949 u36 36) u100 100)⟩,⟨(R Z962 u17 17),Z2009,Z3052,(R (R Z4105 u36 36) u100 100)⟩,⟨Z1191,(R u101 Z2322 101),Z3318,Z1191⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u121 Z1271 121),Z2367,Z3434⟩,⟨(R u12 Z460 12),Z1532,(R u114 Z2580 114),Z3763⟩,⟨Z720,Z1785,Z2837,Z4017⟩,⟨(R u92 Z1023 92),Z2148,Z3204,Z4137⟩⟩,⟨⟨(R u1 Z101 1),(R Z1339 u122 122),Z2388,Z3522⟩,⟨(R Z506 u76 76),Z1558,Z2627,Z3858⟩,⟨Z806,(R u37 Z1907 37),(R Z2880 u64 64),Z4040⟩,⟨(R u85 Z1104 85),(R (R Z2196 u41 41) u59 59),(R Z3258 u123 123),(R u85 Z1104 85)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R u92 Z1427 92),Z2420,Z3610⟩,⟨Z554,Z1587,(R u114 Z2677 114),Z3896⟩,⟨(R u114 Z924 114),(R u37 Z1969 37),(R u121 Z2939 121),Z4064⟩,⟨(R u85 Z1156 85),(R (R Z2271 u76 76) u100 100),Z3303,(R u85 Z1156 85)⟩⟩,⟨⟨Z401,(R u85 Z1487 85),Z2474,Z3666⟩,⟨(R Z665 u69 69),(R (R Z1630 u16 16) u64 64),Z2793,Z3954⟩,⟨Z979,Z2026,(R (R Z3099 u122 122) u123 123),(R (R Z4112 u36 36) u100 100)⟩,⟨Z1199,Z2332,Z3323,Z1199⟩⟩⟩,⟨⟨⟨Z61,(R Z1282 u81 81),Z2371,Z3458⟩,⟨(R u12 Z471 12),Z1541,(R (R u114 Z2589 114) u122 122),Z3789⟩,⟨(R Z749 u16 16),Z1809,Z2841,Z4023⟩,⟨(R u85 Z1060 85),Z2158,(R Z3209 u122 122),Z4150⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R Z1364 u25 25) u28 28) u59 59),Z2394,Z3547⟩,⟨(R u12 Z516 12),Z1562,(R Z2641 u123 123),Z3863⟩,⟨Z813,(R u101 Z1933 101),(R Z2885 u64 64),Z4047⟩,⟨(R u85 Z1109 85),Z2205,(R Z3263 u123 123),(R u85 Z1109 85)⟩⟩,⟨⟨(R Z298 u69 69),(R u92 Z1435 92),Z2426,Z3615⟩,⟨Z558,Z1592,(R u114 Z2684 114),Z3909⟩,⟨(R Z930 u81 81),(R u101 Z1987 101),(R u121 Z2944 121),Z4070⟩,⟨(R u85 Z1166 85),(R u101 Z2304 101),Z3307,(R u85 Z1166 85)⟩⟩,⟨⟨Z405,Z1496,Z2478,Z3691⟩,⟨(R Z670 u69 69),(R u92 Z1638 92),(R u114 Z2797 114),Z3963⟩,⟨(R Z983 u81 81),Z2045,(R u121 Z3143 121),Z4117⟩,⟨Z1205,Z2342,Z3333,Z1205⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u92 Z1315 92),Z2375,Z3509⟩,⟨(R u12 Z475 12),Z1545,Z2594,Z3824⟩,⟨Z759,(R (R Z1814 u97 97) u100 100),Z2851,Z4030⟩,⟨Z1076,(R Z2167 u122 122),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4162⟩⟩,⟨⟨(R u65 Z129 65),(R u92 Z1370 92),Z2411,Z3572⟩,⟨(R u12 Z520 12),Z1571,(R Z2646 u123 123),Z3874⟩,⟨Z823,(R u101 Z1938 101),Z2894,(R (R Z4053 u36 36) u100 100)⟩,⟨Z1129,(R Z2219 u123 123),Z3294,Z1129⟩⟩,⟨⟨Z335,(R u92 (R Z1445 u76 76) 92),Z2430,Z3619⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z1598,(R Z2698 u100 100),Z3943⟩,⟨Z945,(R u101 Z1997 101),(R u58 (R u57 Z2950 57) 58),Z4077⟩,⟨(R u85 Z1171 85),(R u101 Z2313 101),Z3314,(R u85 Z1171 85)⟩⟩,⟨⟨(R u65 Z440 65),Z1504,Z2483,Z3722⟩,⟨(R Z695 u16 16),Z1712,Z2806,(R (R Z3969 u36 36) u100 100)⟩,⟨Z995,(R u121 Z2093 121),Z3158,Z4123⟩,⟨Z1217,Z2354,Z3341,Z1217⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1231,Z2362,Z3417⟩,⟨(R u65 Z450 65),Z1516,(R u121 (R u114 Z2516 114) 121),Z3760⟩,⟨Z712,(R (R Z1760 u97 97) u100 100),Z2815,Z3977⟩,⟨(R Z1015 u28 28),(R Z2112 u97 97),Z3193,Z4131⟩⟩,⟨⟨Z87,(R u92 Z1326 92),Z2385,Z3517⟩,⟨Z503,Z1554,(R (R Z2618 u49 49) u59 59),Z3831⟩,⟨Z775,(R u101 Z1895 101),Z2862,Z4035⟩,⟨(R u21 Z1084 21),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3245,Z4167⟩⟩,⟨⟨(R u12 Z155 12),(R u92 Z1421 92),Z2416,Z3602⟩,⟨Z532,Z1583,Z2665,Z3883⟩,⟨Z897,(R u37 Z1959 37),Z2909,Z4061⟩,⟨(R u21 Z1140 21),Z2252,Z3299,(R u21 Z1140 21)⟩⟩,⟨⟨Z359,(R u85 Z1481 85),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3651⟩,⟨Z656,Z1606,(R u114 Z2790 114),Z3950⟩,⟨Z969,Z2011,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),(R (R Z4107 u36 36) u100 100)⟩,⟨Z1193,Z2325,Z3319,Z1193⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u121 Z1274 121),Z2368,Z3436⟩,⟨(R u12 Z462 12),Z1533,(R u114 Z2583 114),Z3764⟩,⟨Z722,(R (R Z1787 u33 33) u36 36),Z2838,Z4018⟩,⟨Z1038,Z2152,(R Z3205 u122 122),Z4138⟩⟩,⟨⟨(R u1 Z103 1),Z1341,Z2389,Z3524⟩,⟨Z512,Z1559,Z2630,Z3860⟩,⟨Z807,(R u37 Z1908 37),(R Z2881 u64 64),Z4041⟩,⟨(R u85 Z1106 85),Z2197,(R Z3259 u123 123),(R u85 Z1106 85)⟩⟩,⟨⟨(R Z270 u5 5),(R u92 Z1429 92),Z2421,Z3612⟩,⟨Z555,Z1588,Z2678,Z3900⟩,⟨(R u114 Z925 114),(R u37 Z1970 37),(R u121 Z2940 121),(R (R Z4067 u36 36) u100 100)⟩,⟨(R u85 Z1157 85),(R (R Z2273 u76 76) u100 100),Z3304,(R u85 Z1157 85)⟩⟩,⟨⟨Z402,(R u85 Z1488 85),Z2475,Z3668⟩,⟨(R Z666 u69 69),(R (R (R Z1631 u16 16) u28 28) u64 64),Z2794,Z3957⟩,⟨Z980,Z2031,(R u121 Z3132 121),(R (R Z4113 u36 36) u100 100)⟩,⟨Z1200,Z2333,Z3325,Z1200⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1288,Z2372,Z3465⟩,⟨(R u12 Z472 12),Z1542,(R (R u114 Z2591 114) u122 122),Z3816⟩,⟨Z751,Z1810,Z2842,Z4024⟩,⟨(R u85 Z1062 85),Z2161,(R Z3210 u122 122),Z4151⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R Z1365 u25 25) u28 28) u59 59),Z2395,Z3564⟩,⟨(R u12 Z517 12),Z1563,(R Z2642 u123 123),Z3864⟩,⟨Z817,(R u101 Z1934 101),Z2887,Z4048⟩,⟨(R u85 Z1110 85),Z2207,Z3291,(R u85 Z1110 85)⟩⟩,⟨⟨Z331,(R u92 Z1438 92),Z2427,Z3616⟩,⟨(R Z559 u76 76),Z1595,(R u114 Z2686 114),Z3914⟩,⟨Z936,(R u101 Z1988 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4072⟩,⟨(R u85 Z1167 85),(R u101 Z2307 101),Z3308,(R u85 Z1167 85)⟩⟩,⟨⟨(R u1 Z411 1),Z1500,Z2479,Z3708⟩,⟨Z671,(R u92 Z1644 92),(R u114 Z2798 114),Z3964⟩,⟨(R Z985 u81 81),Z2051,(R u121 Z3144 121),Z4120⟩,⟨Z1213,Z2343,Z3337,Z1213⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u92 Z1316 92),Z2377,Z3510⟩,⟨Z484,Z1546,Z2601,Z3825⟩,⟨Z763,(R u37 Z1873 37),Z2852,Z4031⟩,⟨(R u21 Z1077 21),(R Z2168 u122 122),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4163⟩⟩,⟨⟨(R u65 Z130 65),(R u92 Z1372 92),Z2412,Z3575⟩,⟨(R u12 Z521 12),Z1572,Z2647,Z3875⟩,⟨(R Z826 u76 76),(R u101 Z1939 101),Z2897,Z4054⟩,⟨(R u21 Z1130 21),(R Z2220 u123 123),Z3295,(R u21 Z1130 21)⟩⟩,⟨⟨Z346,(R u92 (R Z1446 u76 76) 92),Z2432,Z3620⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z1599,Z2753,Z3944⟩,⟨Z953,(R u101 Z1998 101),(R u58 (R u57 Z2952 57) 58),Z4078⟩,⟨Z1180,(R u101 Z2316 101),Z3315,Z1180⟩⟩,⟨⟨(R u65 Z441 65),Z1511,Z2484,Z3724⟩,⟨Z698,(R (R (R Z1733 u33 33) u36 36) u50 50),Z2811,Z3970⟩,⟨Z999,(R u121 Z2096 121),(R (R Z3182 u61 61) u64 64),Z4124⟩,⟨Z1221,Z2356,Z3351,Z1221⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u121 Z1265 121),Z2365,Z3432⟩,⟨Z455,Z1525,(R u114 Z2573 114),Z3761⟩,⟨Z713,Z1765,(R Z2829 u53 53),Z3978⟩,⟨(R u92 Z1017 92),Z2117,Z3198,Z4132⟩⟩,⟨⟨(R u1 Z91 1),(R u92 Z1328 92),Z2386,Z3519⟩,⟨Z504,Z1556,(R Z2619 u59 59),Z3832⟩,⟨Z776,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2865,(R (R Z4038 u36 36) u100 100)⟩,⟨(R u21 Z1085 21),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3251,(R u21 Z1085 21)⟩⟩,⟨⟨(R u12 Z158 12),(R u92 Z1422 92),Z2417,Z3604⟩,⟨Z550,Z1584,(R u114 Z2674 114),Z3885⟩,⟨Z920,(R u37 Z1960 37),Z2910,Z4062⟩,⟨(R u21 Z1142 21),Z2255,Z3301,(R u21 Z1142 21)⟩⟩,⟨⟨Z372,(R u85 Z1482 85),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3661⟩,⟨Z660,(R (R Z1628 u28 28) u64 64),(R u114 Z2791 114),Z3951⟩,⟨Z971,Z2019,(R u92 Z3097 92),(R (R Z4110 u36 36) u100 100)⟩,⟨Z1196,Z2329,Z3321,Z1196⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u121 Z1277 121),Z2369,Z3437⟩,⟨(R u12 Z463 12),Z1536,(R u114 Z2586 114),Z3784⟩,⟨Z723,(R (R Z1788 u33 33) u36 36),Z2839,Z4019⟩,⟨(R u21 Z1044 21),Z2154,(R Z3206 u122 122),Z4139⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1362 u25 25) u28 28),Z2390,Z3525⟩,⟨(R u12 Z513 12),Z1560,Z2636,Z3861⟩,⟨Z811,(R u37 Z1913 37),(R Z2883 u64 64),Z4043⟩,⟨(R u85 Z1107 85),Z2198,(R Z3260 u123 123),(R u85 Z1107 85)⟩⟩,⟨⟨Z287,(R u92 Z1431 92),Z2424,Z3613⟩,⟨Z556,Z1589,Z2680,Z3902⟩,⟨(R u114 Z927 114),(R u101 Z1985 101),(R u121 Z2941 121),Z4068⟩,⟨(R u85 Z1158 85),(R (R Z2274 u76 76) u100 100),Z3305,(R u85 Z1158 85)⟩⟩,⟨⟨Z403,(R u85 Z1490 85),Z2476,Z3670⟩,⟨(R Z668 u69 69),(R (R (R Z1632 u16 16) u28 28) u64 64),Z2795,Z3958⟩,⟨Z981,(R Z2033 u36 36),(R u121 Z3137 121),Z4114⟩,⟨Z1201,Z2340,Z3327,Z1201⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1305,Z2373,Z3501⟩,⟨(R u12 Z473 12),Z1543,(R (R u114 Z2592 114) u122 122),Z3817⟩,⟨Z754,Z1811,Z2849,Z4025⟩,⟨(R u85 Z1066 85),(R Z2164 u122 122),Z3211,Z4152⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1366 u28 28) u59 59),Z2401,Z3569⟩,⟨(R u12 Z518 12),Z1566,(R Z2644 u123 123),Z3866⟩,⟨Z818,(R u101 Z1936 101),Z2888,Z4049⟩,⟨(R u85 Z1111 85),Z2211,Z3292,(R u85 Z1111 85)⟩⟩,⟨⟨Z333,(R u92 (R Z1441 u76 76) 92),Z2428,Z3617⟩,⟨(R u12 Z567 12),Z1596,(R u114 Z2688 114),Z3916⟩,⟨Z943,(R u101 Z1995 101),(R u58 (R u57 Z2947 57) 58),Z4075⟩,⟨(R u85 Z1168 85),(R u101 Z2310 101),Z3309,(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z434 65),Z1501,Z2480,Z3716⟩,⟨Z690,Z1646,Z2799,Z3965⟩,⟨(R Z986 u81 81),(R Z2058 u100 100),(R u121 Z3150 121),Z4121⟩,⟨Z1215,Z2344,Z3338,Z1215⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u92 Z1317 92),Z2379,Z3512⟩,⟨Z491,Z1547,Z2613,Z3826⟩,⟨Z771,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2855 u117 117),Z4032⟩,⟨(R u21 Z1078 21),(R Z2169 u122 122),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4164⟩⟩,⟨⟨Z141,(R u92 Z1373 92),Z2413,Z3577⟩,⟨(R u12 Z522 12),Z1579,Z2652,Z3880⟩,⟨(R Z829 u76 76),(R u101 Z1941 101),Z2906,Z4055⟩,⟨(R u21 Z1131 21),(R Z2221 u123 123),Z3296,(R u21 Z1131 21)⟩⟩,⟨⟨(R Z349 u69 69),(R u21 Z1449 21),Z2435,Z3633⟩,⟨Z645,Z1600,Z2767,Z3945⟩,⟨Z954,(R u101 Z1999 101),(R u58 (R u57 Z2953 57) 58),(R (R Z4103 u36 36) u100 100)⟩,⟨Z1182,(R u101 Z2317 101),Z3316,Z1182⟩⟩,⟨⟨(R u65 Z443 65),Z1512,Z2485,Z3746⟩,⟨Z700,(R u114 Z1755 114),Z2812,Z3971⟩,⟨(R Z1010 u28 28),(R u121 Z2100 121),Z3186,Z4126⟩,⟨Z1222,Z2358,Z3352,Z1222⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
