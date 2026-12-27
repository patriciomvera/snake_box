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
private def s2611507 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 91882494582086001678942224) (lf 69825498701915) (lf 3219847)) (node (lf 113810124972175) (lf 1564735) (lf 68727060930605) (lf 1597603)) (node (lf 18790662164) (lf 963883583311200390) (lf 1148555359906676926) (lf 12885778496)) (node (lf 810742502000967812) (lf 1744981) (lf 3506487) (lf 17046683768))) (node (node (lf 2483200005) (lf 103915996881045) (lf 140202833862871) (lf 116557896908816)) (node (lf 10134659219) (lf 106115691372703) (lf 131407344681134) (lf 17046986878)) (node (lf 33537050976269) (lf 1053962173398220994) (lf 3350935) (lf 1597552)) (node (lf 385069) (lf 122609976631447) (lf 3211591) (lf 385069))) (node (node (lf 9597689991) (lf 12685107355) (lf 53332690051153) (lf 10469818396)) (node (lf 117108525670547) (lf 175926223011888) (lf 991317) (lf 100067638165556)) (node (lf 10551960982613777399830) (lf 6376005711) (lf 3424537) (lf 123159664394326)) (node (lf 11879686309) (lf 9224371956933029675162) (lf 3539287) (lf 11879686309))) (node (node (lf 9731907717) (lf 139101174472891) (lf 1941669) (lf 123155906297886)) (node (lf 5838659591) (lf 14295867589) (lf 1153060609606910172) (lf 13087719478)) (node (lf 123708011454621) (lf 62128917192721) (lf 3457321) (lf 917606)) (node (lf 11745419407) (lf 121510733455517) (lf 3342701) (lf 11745419407)))) (node (node (node (lf 1597573) (lf 97318457409680) (lf 53332690001951) (lf 3383707)) (node (lf 927837190414786694) (lf 35738356211759) (lf 15906480301) (lf 14362632278)) (node (lf 1269787) (lf 1777873) (lf 141304224555201) (lf 138551351017536)) (node (lf 56628540153895) (lf 990910679573217476) (lf 3211583) (lf 56628540153895))) (node (node (lf 11074084997) (lf 170428463505430) (lf 140202833862815) (lf 9664593936)) (node (lf 1220629) (lf 140200686117023) (lf 1657386792662171696) (lf 548904)) (node (lf 10478020865789331144716) (lf 7315628109) (lf 3522821) (lf 16913031292)) (node (lf 1433763) (lf 999917878962077846) (lf 3162443) (lf 1433763))) (node (node (lf 11208351879) (lf 35738222026781) (lf 193520556802128) (lf 138548935098396)) (node (lf 117110136348821) (lf 12953559201) (lf 696373) (lf 116560312827956)) (node (lf 8191210140627843104918) (lf 16040730831) (lf 3326235) (lf 14362214486)) (node (lf 15906349229) (lf 53332555816989) (lf 3440993) (lf 15906349229))) (node (node (lf 42333143965709) (lf 106115557138605) (lf 196819964190790) (lf 10604183582)) (node (lf 100615985488019) (lf 1613957) (lf 1153060608667254972) (lf 12214689846)) (node (lf 303139) (lf 14027448465) (lf 3195179) (lf 917611)) (node (lf 1450033) (lf 123709890928797) (lf 3441009) (lf 1450033)))) (node (node (node (lf 1335443) (lf 12550856883) (lf 69825364451415) (lf 3539327)) (node (lf 6493974569610265067656) (lf 69823350956079) (lf 62129856897103) (lf 1925283)) (node (lf 87421711769747) (lf 972891882010476680) (lf 3162371) (lf 14362001475)) (node (lf 100617059360903) (lf 990910679573102740) (lf 3375425) (lf 100617059360903))) (node (node (lf 7231862348606289805445) (lf 12953510069) (lf 140202699579599) (lf 10469310492)) (node (lf 1946329093) (lf 105015642808479) (lf 2056419) (lf 15033172008)) (node (lf 88521223397525) (lf 14832738501) (lf 3178765) (lf 123159530176596)) (node (lf 1417261) (lf 15101272279) (lf 3293515) (lf 1417261))) (node (node (lf 1122313) (lf 35738221977629) (lf 8302034753247350751392) (lf 10603528222)) (node (lf 1237015) (lf 1597507) (lf 16980598971) (lf 12080472116)) (node (lf 88521357631633) (lf 16040845519) (lf 3522845) (lf 15033221216)) (node (lf 4228259887) (lf 68725987057741) (lf 3539297) (lf 4228259887))) (node (node (lf 112710479126669) (lf 139101174472861) (lf 1925227) (lf 1335336)) (node (lf 118208171532423) (lf 1630279) (lf 210015244632126) (lf 138550679928886)) (node (lf 1466531) (lf 123709085556881) (lf 3326251) (lf 16912449643)) (node (lf 35737416605737) (lf 139103053717709) (lf 3252619) (lf 35737416605737)))) (node (node (node (lf 872488965) (lf 1387141674136010772) (lf 123710025195735) (lf 98965710602256)) (node (lf 7674638256168252850312) (lf 69823216672799) (lf 69826438291535) (lf 1335416)) (node (lf 837756402579759250) (lf 1794253) (lf 3252619) (lf 835651)) (node (lf 1333091880732508196) (lf 188022797295638) (lf 3506497) (lf 1333091880732508196))) (node (node (lf 4764803079) (lf 4228358203) (lf 8265145767599913156766) (lf 13087506460)) (node (lf 5704425477) (lf 7084410014100092207262) (lf 1859763) (lf 917544)) (node (lf 8117414157133615939732) (lf 15906480269) (lf 3522833) (lf 14227996756)) (node (lf 7315234853) (lf 6376104027) (lf 3359063) (lf 7315234853))) (node (node (lf 2751537157) (lf 33538661785629) (lf 9445746396616225063072) (lf 10603749406)) (node (lf 2080563207) (lf 1630403) (lf 1711436585126035516) (lf 138550545711156)) (node (lf 123705863954577) (lf 62128917192783) (lf 3309861) (lf 15033368672)) (node (lf 7449600047) (lf 123709890978005) (lf 3539303) (lf 7449600047))) (node (node (lf 9961593105864873598982) (lf 139100905906333) (lf 1958123) (lf 12215148598)) (node (lf 963870386419851410) (lf 12027736546106338197510) (lf 1153061709118554334) (lf 116561118134336)) (node (lf 29139809902597) (lf 14295916691) (lf 3522869) (lf 983152)) (node (lf 35737416572945) (lf 8265136760400524181660) (lf 3473785) (lf 35737416572945))))) (node (node (node (node (lf 1106053) (lf 106114751783057) (lf 53332690034719) (lf 3391869)) (node (lf 113811198713999) (lf 35738356244535) (lf 13429788191944845393964) (lf 14227767331)) (node (lf 153933104447496) (lf 1777863) (lf 141304359002337) (lf 15772155968)) (node (lf 1368103) (lf 121510599237843) (lf 3522871) (lf 139654889193596))) (node (node (lf 78582687194285503361908741) (lf 846776247694688404) (lf 123710025162911) (lf 117657408552976)) (node (lf 10403094675) (lf 140200686117047) (lf 62129856946257) (lf 12080021544)) (node (lf 51129237020685) (lf 1679437) (lf 3449251) (lf 983107)) (node (lf 10994736881380318609442) (lf 999917878962176198) (lf 3227975) (lf 10994736881380318609442))) (node (node (lf 10134560903) (lf 9224227824150620029082) (lf 193520556818524) (lf 15771861020)) (node (lf 117110136283283) (lf 106115691421857) (lf 991285) (lf 105565196386356)) (node (lf 88521357615255) (lf 7449747535) (lf 3473689) (lf 14362132566)) (node (lf 15906250925) (lf 1810525) (lf 3277149) (lf 15906250925))) (node (node (lf 79174032212100) (lf 103916399665309) (lf 15906414757) (lf 10604036126)) (node (lf 5838921751) (lf 1679557) (lf 1153060609606910140) (lf 116560447045686)) (node (lf 123708011454609) (lf 12396644407632502292496) (lf 3506473) (lf 983142)) (node (lf 16040452263) (lf 139103053766813) (lf 3285391) (lf 16040452263)))) (node (node (node (lf 1204359) (lf 12282405043) (lf 69825498701903) (lf 3441023)) (node (lf 927837191354310790) (lf 35738356211743) (lf 1135037413930401964) (lf 15033720928)) (node (lf 32437673631771) (lf 14564335753) (lf 141304291885280) (lf 139650862661696)) (node (lf 56627600613383) (lf 990910679573217428) (lf 3277119) (lf 56627600613383))) (node (node (lf 11074117765) (lf 170427993604118) (lf 140202699612375) (lf 9664659472)) (node (lf 1946329107) (lf 105015911309471) (lf 13577312605488510795824) (lf 1597480)) (node (lf 10478164998020038606868) (lf 14027432133) (lf 3547567) (lf 17046683715)) (node (lf 1532079) (lf 999917328870719638) (lf 3195211) (lf 1532079))) (node (node (lf 13355901063) (lf 68723839311931) (lf 123710025212065) (lf 139648446742556)) (node (lf 117110136283269) (lf 17248559281) (lf 3080313) (lf 117659824472116)) (node (lf 8191210140627843104910) (lf 14966972615) (lf 3391773) (lf 14362280022)) (node (lf 15906218125) (lf 53332555767885) (lf 3473761) (lf 15906218125))) (node (node (lf 9887797121270329483268) (lf 106115557138589) (lf 196819964190758) (lf 138549069316126)) (node (lf 118208171532435) (lf 14295867589) (lf 2089087) (lf 15772074038)) (node (lf 319523) (lf 123709085573265) (lf 3244331) (lf 1925232)) (node (lf 35737416622121) (lf 139103322218701) (lf 3457393) (lf 35737416622121)))) (node (node (node (lf 1597587) (lf 12282388627) (lf 52232909938719) (lf 85771570872336)) (node (lf 7674566190327676371080) (lf 69823350956063) (lf 62129856897071) (lf 917539)) (node (lf 102815008792731) (lf 12175328519692063703106) (lf 3187075) (lf 14362894422)) (node (lf 95668720124038) (lf 1761367) (lf 3408193) (lf 95668720124038))) (node (node (lf 1105927) (lf 12886393012) (lf 122609976598687) (lf 98966515908636)) (node (lf 3557007381) (lf 140200551833775) (lf 2056403) (lf 835624)) (node (lf 103914654638235) (lf 15906480325) (lf 3211535) (lf 14227914836)) (node (lf 4094042157) (lf 15101272277) (lf 3342667) (lf 4094042157))) (node (node (lf 1140924423) (lf 35738221912093) (lf 9445746397716005191840) (lf 98966650126366)) (node (lf 2080563219) (lf 565315) (lf 17114816731) (lf 15772057652)) (node (lf 106113677910173) (lf 16040714383) (lf 3490079) (lf 15033262176)) (node (lf 4228243495) (lf 53332555702301) (lf 3359079) (lf 4228243495))) (node (node (lf 918828891648401540) (lf 103915996946589) (lf 893035) (lf 12080021539)) (node (lf 118209782210711) (lf 56630687948871) (lf 210015244501054) (lf 139650191573046)) (node (lf 1859747) (lf 15101206673) (lf 3178801) (lf 16913358972)) (node (lf 62125695672361) (lf 121510330736797) (lf 3375481) (lf 62125695672361)))) (node (node (node (lf 1409359877) (lf 12685058213) (lf 140202833862875) (lf 100065222246416)) (node (lf 7674638256168252833928) (lf 96114251522628260181950494) (lf 110621361574202983892762670) (lf 16912449571)) (node (lf 981886983818403986) (lf 1695939) (lf 3260675) (lf 1597542)) (node (lf 1333088032240467976) (lf 188022327394326) (lf 3522881) (lf 1333088032240467976))) (node (node (lf 2617434119) (lf 4094124059) (lf 9371954918371161194654) (lf 116558702215196)) (node (lf 5704687637) (lf 1581121) (lf 1728691) (lf 983080)) (node (lf 8117414155484147122316) (lf 8707854109071898083468) (lf 3277077) (lf 14228062292)) (node (lf 4094009357) (lf 6241869851) (lf 3424599) (lf 4094009357))) (node (node (lf 2751602697) (lf 95509714830349899919622172) (lf 1859749) (lf 13087522846)) (node (lf 3691241495) (lf 1728707) (lf 141304224768221) (lf 139650057355316)) (node (lf 123708011454623) (lf 53331750412305) (lf 3309863) (lf 138553498501216)) (node (lf 12819243183) (lf 139103322218715) (lf 3178861) (lf 12819243183))) (node (node (lf 87420906365063) (lf 7084401006900703232156) (lf 2056427) (lf 12885426211)) (node (lf 963870386419851398) (lf 14430101703) (lf 1153061709118554302) (lf 117660629778496)) (node (lf 10773132750418740527108) (lf 14698602707) (lf 3359031) (lf 16912449648)) (node (lf 62126769446953) (lf 9298167940976811278492) (lf 3506553) (lf 62126769446953))))) (node (node (node (node (lf 1204357) (lf 106114751766673) (lf 53332690001999) (lf 3416479)) (node (lf 113810124955783) (lf 35738356244511) (lf 16980484301) (lf 14228414548)) (node (lf 18790662152) (lf 1630345) (lf 141304359002305) (lf 12885819456)) (node (lf 30239724216359) (lf 121510599237781) (lf 3277117) (lf 30239724216359))) (node (node (lf 9463472261) (lf 1499191) (lf 140202833862863) (lf 123154966773776)) (node (lf 10403111059) (lf 106115691307167) (lf 62129856716849) (lf 12214255656)) (node (lf 51131384569877) (lf 6241787981) (lf 3482023) (lf 1597560)) (node (lf 1433773) (lf 999917878962176150) (lf 3293511) (lf 1433773))) (node (node (lf 11208302727) (lf 1548349) (lf 1585320401457348688) (lf 10469900316)) (node (lf 99516339626117) (lf 12953575585) (lf 1024085) (lf 12080144436)) (node (lf 105014166282391) (lf 14027448519) (lf 3490073) (lf 14362173526)) (node (lf 11611185293) (lf 53332555817045) (lf 3318163) (lf 11611185293))) (node (node (lf 1155085) (lf 139100906021045) (lf 129757540286628) (lf 15771877406)) (node (lf 47832446984211) (lf 1745093) (lf 1153060609606779068) (lf 117659958689846)) (node (lf 864779649745649808) (lf 12396716465226540220432) (lf 3522857) (lf 16912449638)) (node (lf 16040583343) (lf 123709890928845) (lf 3309935) (lf 16040583343)))) (node (node (node (lf 1335431) (lf 12550840499) (lf 53332689936415) (lf 3473791)) (node (lf 10035389090457605750792) (lf 69823350956087) (lf 1957999) (lf 835619)) (node (lf 50029859676187) (lf 1712265) (lf 141304291655872) (lf 14227767363)) (node (lf 56628540137479) (lf 972894631594852500) (lf 3326271) (lf 56628540137479))) (node (node (lf 11074183301) (lf 1396149973036613654) (lf 122610245099679) (lf 139647641436176)) (node (lf 3556941843) (lf 140200551866551) (lf 1657386792661942320) (lf 14227767336)) (node (lf 10478164998020038606860) (lf 14832771277) (lf 3383707) (lf 17047249022)) (node (lf 1925295) (lf 123709622509781) (lf 3244363) (lf 1925295))) (node (node (lf 13356032135) (lf 33539064504349) (lf 141302345474209) (lf 10603487262)) (node (lf 810733704834072708) (lf 17248559265) (lf 17114833147) (lf 123157382692916)) (node (lf 8191210140627843072142) (lf 16040714439) (lf 3440925) (lf 138552827412566)) (node (lf 1433647) (lf 68725987057749) (lf 3490145) (lf 1433647))) (node (node (lf 86321394720901) (lf 139101174472885) (lf 196819494158374) (lf 139648580960286)) (node (lf 118209782145171) (lf 13758931077) (lf 69826438225983) (lf 12214730806)) (node (lf 1351843) (lf 15101206733) (lf 3260715) (lf 983147)) (node (lf 62125695688745) (lf 123709890863261) (lf 3482023) (lf 62125695688745)))) (node (node (node (lf 873787397950718084) (lf 12550824083) (lf 69825364418639) (lf 86871082516496)) (node (lf 7674638247921714299016) (lf 69823216705591) (lf 69826572574799) (lf 1335408)) (node (lf 120407194837147) (lf 1695949) (lf 3195139) (lf 15033172035)) (node (lf 26940786663433) (lf 52232641372183) (lf 3440961) (lf 26940786663433))) (node (node (lf 1543577607) (lf 1573046) (lf 140202699579551) (lf 105563585773596)) (node (lf 5704491029) (lf 140200551833759) (lf 2056371) (lf 876584)) (node (lf 121506840682651) (lf 15906611405) (lf 3440913) (lf 14227955796)) (node (lf 7315267629) (lf 123159866687700) (lf 3178833) (lf 7315267629))) (node (node (lf 2751537159) (lf 68723839311917) (lf 9445746397716005126304) (lf 100066161770526)) (node (lf 3691175955) (lf 581699) (lf 17114816699) (lf 12080513076)) (node (lf 123705863954589) (lf 8781650092566125265038) (lf 3522847) (lf 15772418144)) (node (lf 7449468967) (lf 68725987057693) (lf 3424615) (lf 7449468967))) (node (node (lf 918828892453707908) (lf 139100905971885) (lf 909419) (lf 12080930868)) (node (lf 118209782145159) (lf 56630687883271) (lf 1720444884026638398) (lf 12885450816)) (node (lf 1351717) (lf 14430150867) (lf 3391797) (lf 17046683755)) (node (lf 35737416605713) (lf 139103053717661) (lf 3424633) (lf 35737416605713)))) (node (node (node (lf 2483101701) (lf 12685058197) (lf 123710025195679) (lf 105562780467216)) (node (lf 1204243) (lf 106115691405471) (lf 140203773255855) (lf 16912769148)) (node (lf 981886983952621714) (lf 1794255) (lf 3293443) (lf 1925187)) (node (lf 1333091880732508168) (lf 1540282755446259734) (lf 3547567) (lf 1333091880732508168))) (node (node (lf 4764917767) (lf 4228341787) (lf 9371954918370892693662) (lf 117658213859356)) (node (lf 83418980840616371454885892) (lf 175926223028284) (lf 137454121795762) (lf 16912449576)) (node (lf 8117414157133615890572) (lf 1695823) (lf 3375385) (lf 138552693194836)) (node (lf 7315365933) (lf 14967087323) (lf 3473751) (lf 7315365933))) (node (node (lf 9740061023700435124228) (lf 95509714816837451367415836) (lf 15906660549) (lf 116558836432926)) (node (lf 5838725143) (lf 1859779) (lf 141304224522429) (lf 105565330604086)) (node (lf 106113677893777) (lf 62128917192781) (lf 3375401) (lf 139653010145376)) (node (lf 11879702671) (lf 123709890977949) (lf 3260781) (lf 11879702671))) (node (node (lf 113809185431687) (lf 9298023808194401697948) (lf 1941613) (lf 12886237248)) (node (lf 1543675913) (lf 13893165191) (lf 1153061709118423230) (lf 123158187999296)) (node (lf 12148121765) (lf 14430134419) (lf 3424567) (lf 17046683760)) (node (lf 62125695639569) (lf 1826911) (lf 3539321) (lf 62125695639569))))) (node (node (node (node (lf 1335429) (lf 105564995961004) (lf 69825498701911) (lf 3359103)) (node (lf 113811198828687) (lf 69823350956091) (lf 16980484269) (lf 14362001443)) (node (lf 18790645768) (lf 1777861) (lf 141304358772929) (lf 12885884992)) (node (lf 56628003282983) (lf 121510330671253) (lf 3326269) (lf 56628003282983))) (node (node (lf 10000343173) (lf 170428463505446) (lf 123710025097375) (lf 9664512016)) (node (lf 7748434236364146507923) (lf 140200686117039) (lf 1657386792662171728) (lf 12885426216)) (node (lf 51131384569869) (lf 7315529805) (lf 3514795) (lf 16912449603)) (node (lf 1532077) (lf 972895731106496662) (lf 3342663) (lf 1532077))) (node (node (lf 13355786375) (lf 35738222026805) (lf 193520556818512) (lf 10469965852)) (node (lf 117108525670533) (lf 17248559295) (lf 1024053) (lf 13087703092)) (node (lf 7010483411371519295630) (lf 14966989007) (lf 3522841) (lf 15772336214)) (node (lf 12684992653) (lf 68725987057755) (lf 3375457) (lf 12684992653))) (node (node (lf 24740957921293) (lf 139100906021021) (lf 61029808136231) (lf 10604118046)) (node (lf 47832446984199) (lf 14295801989) (lf 1139548160517701820) (lf 123157516910646)) (node (lf 1008911880453062800) (lf 15101206735) (lf 3162411) (lf 17046683750)) (node (lf 16040452239) (lf 139103322218709) (lf 3375473) (lf 16040452239)))) (node (node (node (lf 1597575) (lf 12148170899) (lf 69825498701855) (lf 3506559)) (node (lf 10035389090457605734408) (lf 35738356146207) (lf 69826572574823) (lf 1335398)) (node (lf 10404369013426366930962) (lf 1777801) (lf 141304157438144) (lf 14228676692)) (node (lf 88859811120685952352403462) (lf 990909030104334484) (lf 3350935) (lf 88859811120685952352403462))) (node (node (lf 13221798021) (lf 855784546461073558) (lf 140202699612319) (lf 10940022812)) (node (lf 5704425491) (lf 140200551866527) (lf 1657386792527724592) (lf 14362001448)) (node (lf 10478164998020038557708) (lf 15906513101) (lf 3178761) (lf 117661971955796)) (node (lf 1053944579064430754) (lf 14564384981) (lf 3260747) (lf 1053944579064430754))) (node (node (lf 7305658333200028598407) (lf 35738221977645) (lf 9445746397716005191888) (lf 10940039198)) (node (lf 954848892909928580) (lf 9445602264933595480224) (lf 16980599003) (lf 12080431156)) (node (lf 8191210140077751713934) (lf 13893165199) (lf 3490077) (lf 139652339056726)) (node (lf 3288719399) (lf 53332555767837) (lf 3514795) (lf 3288719399))) (node (node (lf 95118293082253) (lf 139101174472877) (lf 1612349146650951718) (lf 327715)) (node (lf 100615985488007) (lf 14295801989) (lf 210015244632158) (lf 12214796342)) (node (lf 1368227) (lf 14027432081) (lf 3309867) (lf 1925240)) (node (lf 62126769446959) (lf 139103322218653) (lf 3539313) (lf 62126769446959)))) (node (node (node (lf 1089541) (lf 1482805) (lf 69825364418591) (lf 9664004112)) (node (lf 7674638256168252850316) (lf 69823216672815) (lf 69826572574767) (lf 983075)) (node (lf 102815008776339) (lf 1679555) (lf 3227907) (lf 15033983072)) (node (lf 10920688686960707141640) (lf 188022797295686) (lf 3473729) (lf 10920688686960707141640))) (node (node (lf 2617319431) (lf 1573044) (lf 140202699514015) (lf 10469531676)) (node (lf 3556941829) (lf 140200551768223) (lf 1859795) (lf 1925160)) (node (lf 121506840682645) (lf 14832738445) (lf 3457297) (lf 15772319828)) (node (lf 4094009381) (lf 1794139) (lf 3211601) (lf 4094009381))) (node (node (lf 1140924421) (lf 68723839311901) (lf 9445746397715736690848) (lf 105563719991326)) (node (lf 5838659603) (lf 1614019) (lf 2072701) (lf 12080578612)) (node (lf 106113677910161) (lf 1712209) (lf 3227941) (lf 15033303136)) (node (lf 4228243471) (lf 105181121517887267174711324) (lf 3457383) (lf 4228243471))) (node (node (lf 1171471) (lf 139100905971869) (lf 1941739) (lf 12214255651)) (node (lf 819742003734659206) (lf 12027664488512300269574) (lf 141304358887615) (lf 13087801408)) (node (lf 29140078370853) (lf 14698586323) (lf 3506485) (lf 17047576702)) (node (lf 62126769446957) (lf 139103053652125) (lf 3449251) (lf 62126769446957)))) (node (node (node (lf 2483134469) (lf 12148056213) (lf 123710025162959) (lf 9664225296)) (node (lf 1543675923) (lf 140200686117051) (lf 139654017663150) (lf 17046683683)) (node (lf 1286173) (lf 1794243) (lf 3326211) (lf 917571)) (node (lf 1333091880732491784) (lf 1540282755446259734) (lf 3195205) (lf 1333091880732491784))) (node (node (lf 4765048839) (lf 12819341499) (lf 1843297) (lf 123155772080156)) (node (lf 99516339626131) (lf 175926223028272) (lf 1024121) (lf 17046683688)) (node (lf 1302559) (lf 5436465223) (lf 3408153) (lf 139652204838996)) (node (lf 7315234829) (lf 14967070931) (lf 3490135) (lf 7315234829))) (node (node (lf 9731907719) (lf 106115557187765) (lf 1941701) (lf 117658348077086)) (node (lf 3691175943) (lf 1459212463857246274) (lf 139104127525053) (lf 12214362166)) (node (lf 123705863938193) (lf 53331750395921) (lf 3424553) (lf 1925222)) (node (lf 16040468655) (lf 139103053766869) (lf 3309933) (lf 16040468655))) (node (node (lf 96217938927759) (lf 9298023808193998979228) (lf 68727060930637) (lf 1335363)) (node (lf 153933104447496) (lf 14430036103) (lf 1153061708313116862) (lf 12885737536)) (node (lf 12148056197) (lf 8043744303020015894674) (lf 3473719) (lf 16912449656)) (node (lf 62126769446929) (lf 53332690034775) (lf 3187075) (lf 62126769446929))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x94427383f50c8d 0xe8421c4785848a 0xe8625d83bf045e 0xefe2a085f70b91) (w 0x6ba3c3c29909e5 0xd5214fc29f054e 0x474213814d0096 0x76e0d581db03be)) (q (w 0xe723c4c50708b1 0x10c41d1478b8812 0x1e3e30485b88f1b 0x16f429285d708d9) (w 0x1496304857a88db 0x16f608082290a7a 0x4023c8c40f0f0d 0x123c278479381c6))) (q (q (w 0x1d403e80948f2b 0x12cc27c40958642 0x1e663c7853c8f2f 0x16ec291860b09e5) (w 0x1e6e26684e08a47 0xea23cec6090c0d 0xe323cfc41f05f6 0x46a3d0c0cb05ce)) (q (w 0x1e2a3d1c2130422 0xa940d7478b81ba 0x18142a542a5853a 0x133428284e48a97) (w 0x164e30285928f4b 0x13922eec5e30bb9 0x9b43d247a7899a 0x1eae30485c68f53)))) (q (q (q (w 0x1ebe22387ad8c0e 0x1c1a3d8c2a909f9 0x1ece3bf87810a0a 0x17323d5c7ab0b71) (w 0x1ede2cc87b58b9e 0xb841c447b9888e 0x1ef626684e28f77 0x10843dfc2ff0751)) (q (w 0x1f0e30485908f83 0x16423e2c5030f4d 0x11f427347c78a4a 0x18242f347c98786) (w 0x153e293854e8f97 0xc4c2b785c50b61 0xbfc00a47cd8346 0x1f4613684e48f9f))) (q (q (w 0x15c60d185210ae1 0x13923e9c3750715 0x13440d747d584ee 0x1f6614082be8faf) (w 0x15d23edc3f50715 0x1c9400a47dd8c0a 0xbfc1d347258d32 0xab615681ae8fbf)) (q (w 0xafc3e1c7c30c0d 0x1f3e16c87ce8fc3 0x16542fac5f70be9 0x1f9630485d28fc7) (w 0x4a23f3c4cf0781 0x153e10c85770a9e 0x1f122b7c56f0345 0x1f2c303457787ce))))) (q (q (q (q (w 0x1f2e1f787d48c0f 0x1e523f4c2b50299 0x16e41cc47eb8f86 0x1fb62e385b98a5a) (w 0x196e327865b0029 0x89a3f7c2e50719 0x164c30147f1851a 0x157c2fb85948b27)) (q (w 0x182c2fb85ba8c07 0x1fce26684f88b77 0x182c2bec5f70af9 0x1fde27982270feb) (w 0x42b585f10a2d 0x1fee13a81ae8ff3 0x17a42afc5f70abd 0x1fee13287fa8ffb))) (q (q (w 0x14b6296857b0455 0xf023ffc407072d 0x6ba400c11507c6 0x13ca133c26704f2) (w 0x148428f42798f5a 0x14862e785be8a3f 0x200e22187b70579 0x16fc29385810455)) (q (w 0x16fe1fe839d0a4f 0x6ba402c1fb057d 0x54431b480789aa 0x14ac2a348098c3e) (w 0x202e1b084468a8f 0x2406c3570891 0x52228bc5190a2e 0xa3440245198226)))) (q (q (q (w 0x203e02d8104900b 0x160a2b2c52b0ac9 0x14ac2bc45838a56 0x15e63fc81a28a57) (w 0x14022b5c56b0345 0x16b418947f98502 0x97e12f81ae8b5b 0x98e1398263035d)) (q (w 0x172c2f5c5ed0bd5 0x204e22484af1023 0x10bc40ac1150781 0x181429f481789a6) (w 0x165415f45758aea 0x144c28880008c0b 0x144e2f685608a23 0x1e641cd45618a86))) (q (q (w 0x206e07188198f26 0x412403c47b100d 0x17dc2a0481d81be 0x207e08085950a83) (w 0x8b2410c4cd09f5 0x129422348238502 0x209e15a8500904b 0x4e2414c0b7020d)) (q (w 0x1eac223482b8222 0xbbc1c847ab873a 0x20be1728388905b 0x20c608280d10299) (w 0x20ce35784070d7d 0x84c0608111014d 0x1edc224421386f2 0x15ec304855c906b)))))) (q (q (q (q (q (w 0x1f6e1bc87da8af7 0xb02044c1e10111 0x11242e685cf0b32 0x97e134825e83c3) (w 0x69e13e81a704fd 0x9a627786070951 0xb0213ec47d0951 0xdd41c6427f903e)) (q (w 0x181e12b82c08b9b 0x207e20b829309e5 0x1f3241bc48f09dd 0x182a085c10b021a) (w 0xdf41d3410d8bee 0x1c9241dc0ed1073 0x108427e483d81da 0x1dcc12f483f8546))) (q (q (w 0x10a427e484184da 0x167e300859e9087 0x175425485f70bd1 0xa5c20887cc8bd3) (w 0xd041938481052a 0x12b425484f109de 0x18242fb85e70c16 0x62423785d30baa)) (q (w 0x17a42354481891e 0xfac1b684588ba7 0x43608685d48bd3 0x175a110c22108c9) (w 0x108c22b45d78bda 0x21163c785f28c13 0xe62423c1130485 0x141c41f45bb8b76)))) (q (q (q (w 0x12fc260873c907f 0x147e28f80009093 0x4ac09780670215 0x42e21083a880cf) (w 0x18b2095c1c308c9 0x532425c77d03fa 0x1ec04c484d80fe 0xab615982ac909f)) (q (w 0x13d2428c48d09f5 0x123c25447c38f86 0x88611084e690a7 0x21560fd81f90c51) (w 0x4f22cdc59d0b35 0x16ec40f48578056 0x2041aa45bb882e 0x3ec00580f890b3))) (q (q (w 0x2c00180ce81f3 0x17562fb85d481f7 0x6ba2fbc3e70715 0x155242dc26f04c2) (w 0x1f8c15f45558b3a 0x207c14987e090bb 0x217e2588464903f 0xabc27e486189c2)) (q (w 0x222431c807035e 0xb6418040498092 0xc0623c84a08113 0xdfa24fc479093d) (w 0xec43cf437f85b6 0x64e0b781928943 0x602245c4770915 0x11cc241418182da))))) (q (q (q (q (w 0x63e0b5818e8907 0xbda169c2d305bd 0xb5417c42df85aa 0xbe623a849a85ef) (w 0x1f020bdc16902f5 0x7740ed449b8762 0x256007809483b7 0x228ec51d0001)) (q (w 0x146c00045158a2a 0x8e29480228003 0x68a28dc5670345 0x15b40d145298ad2) (w 0x159e2d483128347 0xc4a2b4c5ab0625 0x16c4189456d8b5e 0xc4e2d983128b53))) (q (q (w 0x151229bc5ed0a6d 0x173c2a945458b9e 0x15462ce85508aa7 0x8a29cc59d0a71) (w 0x17fc28d40238b3a 0x159e2ff85668a37 0x14a228ac6010a29 0x18042b445298c02)) (q (w 0x155e2f885568ad3 0x22cec5f10b45 0x178c0d140018bc6 0x15b62f1856c8347) (w 0x14722d1c5c50b49 0x17142d4451d8b8a 0x16362c7858c8b4b 0x161a2a4c58f0a91)))) (q (q (q (w 0xc6c00a45878b1e 0xb6e16d80148637 0x5216bc2d70029 0xb6400a42d185a2) (w 0xb7616e801485b3 0x5218bc3170029 0x1aac00a431f863e 0x16a638780148b1f)) (q (w 0x522d5c6f70029 0x1cb400a45af8e52 0x16ce39080148b63 0x522e2c7130029) (w 0x1c6c00a45cf8dc2 0x17b638b80148bc7 0x522f8c6c70029 0x4c19040158c72))) (q (q (w 0x17fe34083208027 0xc82004c0090641 0x1a442ff400f801e 0xb4633f82d08643) (w 0x163a16ec17305b9 0x1a142d4458f8ce2 0x16ae33e85aa8b53 0x16c22d7c69d0b5d)) (q (w 0x1a542d945b18d42 0x171634485c48b67 0x178a2e7c6790b9d 0x1a2c2f645e38d1e) (w 0x17c633a85f08bdb 0x76a00ac62f0029 0xc04a41db8016 0x3c0098724812b))))))) (q (q (q (q (q (q (w 0x8a22ffc76f0012 0x1392300c6110b06 0x1f8c15e462f8392 0x1b5424786ce8c73) (w 0x67c3fe84ae8cf3 0x1a060fe805b06c2 0x1f5a348c3af0719 0x1aae27484e50386)) (q (w 0x15e60c3818b0af1 0x6ba363c4cd09f9 0x145a102c2050406 0x100427946e181aa) (w 0xd641ae83128def 0x1c4e05f85a88e1f 0x41a38bc4b3074d 0x1f24257471b8162))) (q (q (w 0x100c22147218892 0x1cb610688468e53 0x1e7e167820509a2 0x12a23e0c1fb0581) (w 0x6623e4c47308ea 0x20020b4c16b02d2 0x1f5e267842d06f6 0x29a3fec5470bdd)) (q (w 0x444107837d01d6 0x17c39240a7817e 0x177c241480180c2 0x1eb422145df8b4a) (w 0x21961e284010dee 0xf14433c4010885 0x21ae0c7819890d3 0x1952436c4350d8d)))) (q (q (q (w 0x19b232ac6f30552 0xa8632a82a10546 0x40232ac3c50e51 0x17fa394c0af01a6) (w 0x68c2c2486f8856 0xaa4363487184ba 0x21d6282843510e7 0x219a000c0010a75)) (q (w 0x54431a453b8792 0x32c16848678c3a 0xbf418848778186 0x21ee17d878c90f3) (w 0x17fa43ec3f10f75 0x1472216c433085a 0x4c2d5487f8156 0xe92440c009001e))) (q (q (w 0x3c2d8488381a2 0x26a442c7770012 0x1b1a443c06d00c2 0x17c42748898a0a) (w 0x222e2478468909f 0x24446c3690135 0x1122447c06d00c2 0x364082489186ba)) (q (w 0x37c370489380aa 0x8ac1d788828dc3 0x1852441c37502d6 0x8a244ac15d02a6) (w 0x3c43df489781b6 0x6560ca81048f7f 0x1f7a44cc79d09e5 0x213c39247df81e2))))) (q (q (q (q (w 0x3c4392489b910e 0x3d441e489d81d6 0x227e28287bc907b 0x2286111820b0469) (w 0x228e1b285670b69 0xe92452c7690e3e 0x1b1a453c375075e 0x78c3fd48a9856a)) (q (w 0x2f20b7c16f08f2 0x2e408340018002 0x151c2fe40bd80b2 0x2bc05583d69157) (w 0x16b42b685170b86 0x88c25a84e4915b 0x13ba458c26d115f 0xa1c27948b388ea))) (q (q (w 0x1c043d48774916b 0x141438248b78ee2 0x132a45cc77b0efa 0xd0c27748ab9156) (w 0x245dc40b088e 0xa1415e409f813e 0x15440e424b8496 0x22f606585ae903b)) (q (w 0x22fe2a185130339 0x23060838561033d 0x2106136869d1081 0xe3a08ec1530239) (w 0x132a461c3750192 0x8ba3f1c2c10fc6 0x1c0c44048c581e6 0x231e14782be9103)))) (q (q (q (w 0xb62464c183045d 0x134442348cb8026 0x233e1df8104919b 0x23460f581f10add) (w 0x234e06482771141 0x4c004800f0b89 0x54444d48d58e8e 0x162e2c5829a9137)) (q (w 0x180e15f86030339 0xe9a41ec83d0749 0x1f3246bc2ff01ea 0x1e7427a48d9916a) (w 0x1f0e3e182be91b7 0x23761fb83e30bfd 0x237e06882f10751 0x145a3c8c7f50f21))) (q (q (w 0x1ca64498729017a 0x224e20584010b49 0x238620584010b59 0x22163bb80131109) (w 0x197246dc8db0b8d 0x110a471c73f086a 0x151407f47b78f6e 0x158408248e58b02)) (q (w 0x239e1ea84428ac3 0x41c474c3bf088d 0x324065801491d7 0xbec17f88ca91db) (w 0x4c00785b29197 0x1c3c22448ef8ed6 0x23ce06182d891e3 0x1e82222c8110889)))))) (q (q (q (q (q (w 0x30c47647a186ea 0x18162a0860491db 0xc0247ac0c30719 0x1b1c3f988f783ca) (w 0x23ee021831091f3 0x13ba3f5c7eb057d 0x123c3d6c4430f5a 0x103c14987c291fb)) (q (w 0x24061fe87ac91ff 0x8a2481c3870445 0x11a2482c0db0516 0x25a1a1c343067e) (w 0xb02483c099004a 0x103422341f583ea 0x242621583a2881b 0x25c04c802500e9))) (q (q (w 0x242e1b38456804b 0xe42134c48f04d1 0x1fb4221490d87ce 0x243e24384e28fdb) (w 0x134488c1e30325 0x245628288209227 0x204a48bc361095d 0x13d2409c1ff06c2)) (q (w 0x2466149840f091e 0x246e25688110891 0xe3a104c1df0411 0x130c351491d86ee) (w 0x118e231838e923f 0xe9a490c409088d 0xb941c8492386ea 0x436086846a924b)))) (q (q (q (w 0x249e13883f50f49 0x20ba494c3750711 0xecc492482f8766 0x1f4e1d687d2924b) (w 0x13a2495c78f0735 0xffc3f6492d87ce 0x23ec250492f878e 0xe1c1f2800f06ce)) (q (w 0x89a47dc2ff07b2 0x38c1cd493182d6 0x24d617383889267 0xafa49bc0b30201) (w 0xa3429149398516 0xb544994523880e 0x24f6260870c9277 0x20b249fc9330e21))) (q (q (w 0x130c362482d818e 0x1e3c1d7893e9283 0xe3a49fc2d50be6 0x2114265494385ca) (w 0x251621284fe908b 0xb46009800905a1 0x1c324a3c2e90621 0x12fc260872707ce)) (q (w 0x252e13884e89293 0x14144a6c27109c9 0x25461fa84e6929f 0x121c266826f09c5) (w 0x1e663cc810092a7 0xe9a40dc81b0e21 0xe6a4aac3a50696 0xb5440c49578f32))))) (q (q (q (q (w 0xcc41c6481981c6 0x7e415f438b8716 0xe7e071839e92b3 0x1e524adc299112d) (w 0xf941c8495d851a 0xe8c02583a492bf 0x154e2a9858092c3 0x258e1ab83fd089d)) (q (w 0x23de27c88f709f9 0x1a424b2c407106d 0x1c34348c2e506ea 0xebc43e49678982) (w 0x17cc265487d86ea 0x17242fa84ca92d3 0xdd41d783888b93 0x10cc3df496b8e22))) (q (q (w 0x5042a982288867 0x1efe21187be8aa7 0x24f24b6c2e30621 0x3c168493d8766) (w 0x72c24542d18e3a 0x25c61bc87ee92df 0x206c1ba88fb0711 0x1c7416a80a910ee)) (q (w 0x206c4a483909037 0x1b7c260870d05ca 0x109c228481b927a 0x1f9e20c87e691f7) (w 0x13fa49ec5090fa1 0x25024a4c3470692 0x258416c481b9036 0x25ce25984e09283)))) (q (q (q (w 0xcae195832f0712 0x122a197c28d0451 0x206c39149758392 0x25de0fd84ac9037) (w 0x13d24bcc28d09e1 0x12fc39147af8f5e 0x1724406831092f7 0xbf41c283c305ca)) (q (w 0xb4426186c510ee 0x25ec39383f107be 0x206c38a84c10e1a 0x22ac08342d18e46) (w 0x2a416880510d8b 0x211449d42d18e46 0x1b7c16889670e22 0x24fc26542d18e46))) (q (q (w 0x130438682e50722 0x203616887230dbe 0x2034054881912d5 0x130438682e505a2) (w 0x1f8a168c7230dbe 0xd3427c46df84a2 0xd1c188480d8696 0x206e20484429033)) (q (w 0x8ba422c2e51251 0xdec1d248778502 0x24ee1f383889253 0x24fe1f385030f35) (w 0x602445c2d51115 0xad411741c5838a 0x45e08b824292cf 0x16a2121c0610621)))))))) (q (q (q (q (q (q (q (w 0x1cdc00780090026 0x1cb6157872c92d7 0xee619483b90625 0x21624bdc2770c69) (w 0xdec3f3485986d2 0x140c42147e787b6 0xdb4007497d8966 0x12cc110497f86ce)) (q (w 0xab44104221896e 0x72411f81ae9303 0x23ba0e4c4e509c2 0x2422477c76b0012) (w 0x1224232490986f6 0x1eee1f287ba8913 0x260e0f383530601 0xe624c2c33f05ed))) (q (q (w 0x123c2354987880e 0x5ac349868d8d1a 0x262e25f86969313 0x15940b481fb0d25) (w 0xebc3d041698bfa 0x19ec0b484ca8f43 0x5a634b866f0462 0x4022ddc0dd0b75)) (q (w 0x16c083466f9156 0x175e2eb846a9157 0x14944b4457f8afe 0xecc1f3884492d3) (w 0x263e259882e931b 0x8aa293c5270731 0x1a7a4b4c16b12d2 0x24c4140886d1312)))) (q (q (q (w 0x17f42f985830fca 0x36c343864d0996 0x5a433b896901c6 0x914273486d8d2e) (w 0x1f8c1e1847d12d3 0x7fc1b08449095e 0x17cc26586969313 0x123c08649918a4a)) (q (w 0x1f94346410d8f2a 0x5ac34b84cb0be6 0x1a1c21a88828d1b 0x1304326868301c6) (w 0x141433d86970516 0x24c4115868d0d3e 0x5a433b816b1322 0x13fa0b4c69310da))) (q (q (w 0x13c20b5c48d07fa 0x12cc1d5464d8fea 0xff441b46778a02 0x5a44c5869a8cf7) (w 0x1a0e1e5889082d3 0x1162343c4b3071d 0xa4c15e4459868e 0x1a4e19283d68d1b)) (q (w 0x111a108c211108d 0x1a5a34dc3fd06ae 0x5a60b486730986 0x1efa19cc33912dd) (w 0x14144a946738762 0x1a7e1d788448d2f 0xee2195c32d0655 0xc740ed43b988e6))))) (q (q (q (q (w 0x177e23985de83b7 0x10f23cfc1530f3d 0x1e7a21dc43b063a 0x28441c443d84e2) (w 0xf141e583128f3f 0x5a4058887e8f7f 0x22bc25984628feb 0xfd4231c4e509d2)) (q (w 0x66a41cc0c904ee 0x1fca0c5c18b00aa 0x62411548458a06 0x1e663cc839890db) (w 0x21fe26783e30fa9 0x12f2199c33309d1 0x35c1cc4883899a 0x23ce06588f29123))) (q (q (w 0xbe2498c37b0755 0x10243a741d583aa 0x101c33642f9881e 0xe6217cc2f90cbe) (w 0x11642294953882e 0x25be1f784e688b3 0x177a4c5c3ad1275 0x6d625384ad036a)) (q (w 0x11e02180470751 0x13ba121c2e70485 0x3744a949918822 0x374209839892a7) (w 0x264e2d382f68827 0xdae1b8836b0011 0xe3a1b8c5031151 0xc942214995896e)))) (q (q (q (w 0x5a40334997888e 0x12060b4848080cf 0x14422bcc1690af1 0x5a428a451182d2) (w 0x147e0b4851e8a2b 0x147228bc1690a2d 0x5a42b7451d82d2 0x15c60b485708adf)) (q (w 0x146a2b5c1690ad5 0x5a4294451b82d2 0x68e0b481a28a53 0x1f3246cc16911b1) (w 0x5a446847cd82d2 0x21c60b4887091a3 0x22b2394c1690e51 0x5a400048ad82d2))) (q (q (w 0x27e0b4809e8003 0x170a0b4c1690dc1 0x170e349856d8ada 0x17602e85110a5d) (w 0x17b2288c51d0ab1 0x1d540098009001e 0x1a4e28f83128a5f 0xaf4160828311a1)) (q (w 0x17cc3f2846a8dc3 0xe924ccc4cb0312 0xcca4cdc37d01da 0x133c1fc43318662) (w 0xc42199c4e309d2 0x24d4013899d865a 0x18ea4cfc2e10716 0x1e624d0c0bb0166)))))) (q (q (q (q (q (w 0x6ac13d49a381ba 0xffc2d641ab834a 0xab428049a5880a 0xe440138310934f) (w 0x130c3b742e785ce 0x11dc23d84e29353 0x26b6260876e9357 0xbda4d7c4bf0ee5)) (q (w 0x1cda2cec5ad0b3a 0x15ec0ce49b18982 0x26ce0c482268af7 0x1dcc369826d09c5) (w 0x11dc23d84bf0986 0x26de2a38102936b 0x26aa4dcc1890339 0x6b43b988410a0a))) (q (q (w 0x26ee071852c9357 0x264a1dcc51f0771 0x11ec27049938a3e 0x3941cc49bd88ee) (w 0x101c291839c81cb 0xafc44c85908a47 0x26fe42e84ca9133 0x24d24c5c3751315)) (q (w 0x1fc249ac3e706ea 0x1fc62fe85830312 0xe6a12ac2550f99 0x210a073c2f501ce) (w 0x15e40cc4843856a 0x270624987cc8af3 0x38c146860109e9 0x119c3fb4601880e)))) (q (q (q (w 0xa3430084070a46 0x5d410c446781c6 0x18063db82c08a47 0xe7a3dbc02d0301) (w 0x3cc453439f880e 0x229e14384f08fef 0x26c24e1c33f072d 0x11dc23d84e707ce)) (q (w 0x1d5416082450ede 0x1dbc26585fd0b36 0x26bc3b586b703f6 0x14244da49b18ede) (w 0x16c1b149b58ede 0x41c02c851c86c7 0x271e1b98450938b 0x26c438189b5135d))) (q (q (w 0x1c3a3aac7550ede 0x128c27749b18ae2 0x26d63b584470947 0x11244e4c3c30d3d) (w 0x1dbc26585fb0f6a 0xfd409786429397 0x1a7c0df81bd0152 0x11042ef83af0fde)) (q (w 0x154438e89cb06ba 0x102c20087730bfa 0x26d4203874706ea 0x17cc3ce85fb0f6a) (w 0x1cdc3b5876f0996 0x190e4d486d2837f 0x26b40df46d39082 0x123c3af41bf8eaa))))) (q (q (q (q (w 0x132c2fc85eb094e 0x14324d4c76f0ed6 0xf0c4de84e70da6 0x11dc0d6847b0886) (w 0x17ec3da843f09d6 0x6b63b9876f0996 0x1baa369c8530ebd 0x1f3427882950fee)) (q (w 0x7cc4d4835d094a 0x1d1c33286d303da 0x10042058407081e 0x26b439b81ad07fa) (w 0x1e7438e8471037e 0x132c2fc85eb0be6 0x1dbc3b586b70eaa 0x21b20d6c76f097e))) (q (q (w 0xf0c4b441bf81c6 0x11dc23d84430582 0x17ec3da85fd0b36 0x10063b787550996) (w 0x11e420089150e05 0x26bc14081ad0eee 0xf1c38744018ede 0x190a1e3c443088e)) (q (w 0x11c60d687771356 0x11de06b80e10a3d 0x11c638184bf08e1 0x17f42cd8643857e) (w 0x10063b784010996 0x1ddc23c847b0ff1 0x190c20083fd035a 0x1dbc26585fd0b36)))) (q (q (q (w 0x6b40fd8470835b 0x6b63b7876b0d6e 0x17cc200c79d106d 0x8aa23cc4cb08e3) (w 0x15ba01bc0e3006e 0x252a23dc291050e 0x1efa321c50907de 0x764235466586b2)) (q (w 0x18e426546b783a6 0x15407081028c73 0x1b4e46481988207 0x1b1a1b8c42906e1) (w 0x6dc2b746eb8a06 0x147c17a839a8e07 0x9b44bd471d88ee 0x1d1e02d819e8e6f))) (q (q (w 0x222201fc03f0335 0x82c4b347558552 0x1bc433587830ebf 0x1dbe08981468ed7) (w 0x10f427f8209059d 0xaa413585050d2e 0x1612104c1ad02a6 0x1ca12dc25b0346)) (q (w 0x133c1b383730012 0x115409e81cb090a 0xfbc321827109ca 0x72e0d681610a12) (w 0x253a22ac1fb0f91 0x8c43784643899a 0x6c010819e8ee7 0xa5614a84f28043))))))) (q (q (q (q (q (q (w 0x13ca027c07b009d 0xa8c33e47778472 0x1efe0d688211302 0x6b4151867d0559) (w 0xa14147856a8f93 0x75e0eb8078850b 0x1d7436687a90eb5 0x21b645b86d08fef)) (q (w 0x1402291c2450a45 0xfa464c14d06a6 0x22a4333403f8072 0xec01a819a922b) (w 0x71201ac03f0736 0xee232802b8056 0x1d7201fc2a31111 0x140c37e419b8a12))) (q (q (w 0x66c38541c58a0a 0x209c32b419b838a 0x252e26685050dba 0x253e36e88a90cad) (w 0x5de0bb82590431 0x11ba4b4c2a309f9 0x8c4366497b8312 0x12ba4c0c6e70dfa)) (q (w 0x6b414f49a983f6 0x6be0d681ae853f 0xa9204ac1ad0129 0x6b413342a5835a) (w 0x98e0d6826284cf 0xab212fc1ad04bd 0x6b442d42ad835a 0x1fee0d687fa90b7)))) (q (q (q (w 0x22431c1ad10c5 0x6b421e4009835a 0x1aae0d686aa887b 0x3a102c1ad0409) (w 0x6b4009400f835a 0x223e0d6888e8027 0x722465c1ad1195 0x6b44bf41c9835a)) (q (w 0xdae0d6836a92ff 0x1b6a0d6c1ad134d 0x269e32986c30eaa 0x17c2435c1b710d5) (w 0x61c0cc49ab8012 0x26be144856e935b 0x22123fbc7f70df9 0x178a4dac36d06ce))) (q (q (w 0x26f60048013001e 0x219c0ab81530c25 0x219e178839a8c27 0x26ae009800f1355) (w 0x163a4e5c5eb0951 0x6ba4e6c0090026 0x1f2427e49cf856e 0x274e24387bc93a3)) (q (w 0x15ba4eac06d0061 0x1e9a123c247049e 0x24da3d3c50304ce 0x44c0d749d781ba) (w 0x99c09e813900de 0xac415581ae80df 0x1dce3b986d88557 0x10e2044c80d0111))))) (q (q (q (q (w 0x10e6363882106a2 0x203621784371101 0x24009800f0029 0x276e242888093b3) (w 0xc4a4e6c00f1399 0x21a44cb8477067e 0xb5420380b9088e 0x3a407785ec93bb)) (q (w 0x277e24b84f08bdb 0x14661558519035d 0x1c924f0c4970951 0x191a4f1c0ef01d2) (w 0xc7418049e5816a 0xdfe25e850106fe 0x19a2408c8110959 0x27741cb49e78812))) (q (q (w 0x277629087b50732 0x20da4f4c9830295 0x27ae1cc85210c1e 0x1cb60d788070e59) (w 0x24ca4f6c4090731 0x10243f6446d88da 0x27c621385fe93df 0x18aa4f9c42f0bfd)) (q (w 0x26431549f583fe 0x27e624381ae93ef 0x1eaa4dbc9b70b81 0x1eae202835905e6) (w 0x27ee1ee83ed0025 0x18ce31982710d85 0x1e4a302c6050209 0xafa4fec5810a8a)))) (q (q (q (w 0x127428049ff83de 0x106c21285fe9403 0x27ce21b89f29407 0x2782502c3bd07f1) (w 0x260c28049e183de 0x3bc2d74a07829a 0x10244d140e981d2 0x282e1b084489413)) (q (w 0x8ba506c5170509 0xbcc3494a0f8562 0x7fc15f42f385ea 0x142420387588d27) (w 0x284626b87070f66 0x26ba509c51d08f5 0xfbc3d349af8506 0xcbe2c1832e8f4f))) (q (q (w 0x255e07082f512ad 0xbca50ac0dd0201 0x285e1cb86830caa 0x1b1a34bc697053d) (w 0x286626684fb06a2 0x286e40583bf1155 0x287607181890a4d 0x218a4dbc9b70731)) (q (w 0x1b1c15b87fb13a6 0x287e1ac88ac90c7 0x111c341886900aa 0x151c05c81050fda) (w 0xe643c785c70b82 0x132436b4869880e 0xcce17183329443 0x1e9436383bd0871)))))) (q (q (q (q (q (w 0x184441b4a238d2e 0x4bc0348066944b 0x1a606e866880cf 0x4be2ff83691135) (w 0x4f408a811100e2 0x12143de4a278272 0x2a40e589e49453 0x15fe2bf822a8397)) (q (w 0x6243bc8a2b891e 0x8c43774a2d81c6 0x28b65108a2d145f 0x28761188a1d0ddd) (w 0x1d6420482090cd1 0xff434c89e50396 0xa044fe822c8397 0x72c2bf848d09fe))) (q (q (w 0x6240718a1d07fa 0x28b43c082310dde 0x27aa0e5c6bb1442 0x1ecc5108a2f01c6) (w 0x72c3bc8a1109ae 0x8c435241cb8ec6 0x72e26081ca8413 0x1c1a116c5750431)) (q (w 0x6ba0e5c1cb0982 0xabc4e742118422 0x15d61f787c4855f 0x174a3d9c3011041) (w 0x109c22749cf8306 0x77410349eb86ce 0x111a0eec09b0126 0x102448a435b86b6)))) (q (q (q (w 0x10dc477491587fa 0x27e24fec8a9085e 0x11dc08049f989a2 0x121c15582109423) (w 0xfdc270421189ce 0x169423d4a1d890a 0x272e24789ca945b 0x7ec15f80bd1425)) (q (w 0x26da509c5470b36 0x8ba4dbc0e100aa 0xc9c2ef49cf939e 0x111c23b8664945f) (w 0x1ed408080bd0886 0x19962ca85990a82 0x67a518c0550209 0xb0428e847b036e))) (q (q (w 0x158c07080fd057e 0x2bc05c88690b32 0x72c0fd84d713ba 0x17642344869880e) (w 0x28ce06b83951426 0x99c27289f909d1 0x1ece50c87b293f3 0x25da13dc23f04f5)) (q (w 0xdac4834a2f945e 0x28d60f7824686d7 0x27e251bc7e512f5 0x12444e04a3987de) (w 0xdbc038833a8923 0xb8e24282e307ee 0x9141b087b90581 0x121417184e70c56))))) (q (q (q (q (w 0xff421b89f311ba 0x1ed450b47b9899a 0x10242ae85630f1e 0xac423e89ce8abb) (w 0x12c425c821112de 0x10ac49849c187de 0x24d61d689349263 0x1cb24c9c2d51325)) (q (w 0xb542ce472d84c6 0xbce16a82f28b3b 0x270a23ac4750921 0x54451343418682) (w 0x273e06e89ee8923 0x14f2108c2670421 0x218a133c1010a5a 0x11f42e949ef8852))) (q (q (w 0x121424e85fe8ba7 0x4d408a84e70422 0xad434c814d029e 0x8ba50bc4cd104e) (w 0x10744f84a27896a 0x1ee417189f493e3 0x6f425447b993e6 0x17ac51dc2c113eb)) (q (w 0x1844306859b1426 0x35c3b1848f09de 0x7ec391876d0f32 0x26dc3c081cb0ef2) (w 0x213428c460d8d76 0xc1c23245198556 0x270428c817d090e 0x9dc34c8763091e)))) (q (q (q (w 0xdcc17189f108a2 0x179c51d430787de 0x11a42ec87e50b36 0x255c0fd83951466) (w 0x6f451645d9891e 0x25dc25482bf064e 0x150c2a285eb0b32 0x123c2ec810104fe)) (q (w 0x1d8c208841503f6 0x1c8c3b686bb0c1a 0x10563bc87810396 0x209a2ecc1891455) (w 0x191c10887b903c6 0x133434c83c3079e 0x1c0a306c3710eb2 0x2f40cc86b70a3a))) (q (q (w 0x171c2a385650fca 0x1d8c30684430ba2 0x199415f82c10472 0x60c0fd87230eda) (w 0x1d64510820b12ce 0x1de420a86ef06e2 0x1174273460d8396 0x1141fc831106fe)) (q (w 0xc741a48a170016 0xc044c18193062a 0x209c0f1816f1226 0x35c070860d07fa) (w 0xad41b88967076a 0x1aec26683810726 0x1bbc510820b01a2 0x1a60718069082a))))))))) (q (q (q (q (q (q (q (q (w 0x161c14d81a104b9 0xf3c1e2870f0b1a 0xdfe11c8443088e 0xa6c0d084830951) (w 0x159c246858d0bb6 0x10141ff88270626 0x1a0c11c837f07fa 0x17ac2cc85d1057e)) (q (w 0x150c2a2854704fe 0x4fc1b887590202 0x85c391876d09ae 0x105426684eb1442) (w 0x1bbc3bc81cb03f6 0x9fc504866884ff 0x274a1b8c6bb00d2 0x13f415982ad0ff6))) (q (q (w 0x1d6428189a307fa 0x1bbc13f866906e2 0x10542668a210d32 0x1d8a13fc0690d76) (w 0x14f4292822b0312 0x9fc03486bb0202 0x9fe02d860480d3 0x7ac0f8877710e1)) (q (w 0x65a1b8c2bf057a 0x8bc28e818311a2 0x3f606880fd01c2 0x203c22384991145) (w 0xf2c2a385c709de 0x1fb42e0878f078a 0x1d8c07e84070732 0xa042b180af0172)))) (q (q (q (w 0xa34377820b050e 0x27742cc860f06e2 0x1b5c26b8407016a 0x1a40e588690176) (w 0x22840ba876d0e46 0x279405d86d704ee 0xaec35d80690152 0x2d63ac87810396)) (q (w 0x278c28081e7142d 0x9dc26687b90e5a 0x3f634c82ad0ef2 0xf141e5818b1159) (w 0x3744e7855d0f56 0x19a21b8c0af0172 0x135c3b1837101fa 0x1de4391876d00d2))) (q (q (w 0x5f40bf82350396 0x279413b88a102ea 0x72c15d80690152 0x2d635d80b51442) (w 0x3f61b088350d25 0xdc621b82b71401 0xae205ac0b50eb1 0x6ae0d587b3047e)) (q (w 0x53211fc4970f85 0xaac4f8808713c6 0x8d42dd866902aa 0x1e040bf84850bfe) (w 0x21fc2ba88af09d2 0x1b5c0d282bb04ee 0x2ec1f78a390396 0x2d403480a913ca))))) (q (q (q (q (w 0x12144b741cb8d32 0x6441838a2700e6 0x9dc34c89e30556 0x76c2ff42b982aa) (w 0x9fc31582e30922 0xae4377828d01c6 0x44c39281af12fe 0x4e409e81150222)) (q (w 0xfbc0fd869902aa 0x5fc40f866904ee 0x279413b88a102fa 0x140c3c080690152) (w 0x1aec284870703f6 0x288405a81cb0ef2 0xf6c20e845280d3 0x72e1b388fa816b))) (q (q (w 0x228a034c4c100d1 0x265c223853b067e 0x11ec11f856e83b7 0x9fe06b8798847f) (w 0xae62d18985072d 0xae4183c0e10731 0xdfe1bb85fe867f 0xed61ef83f11399)) (q (w 0x1f6a20ac811088d 0xa8c50c441d8182 0x101c20489a68923 0xefc080449787fa) (w 0x126620480dd088e 0xe422aec40711d5 0x80c355402d805a 0x11f44304575859e)))) (q (q (q (w 0x176e48a877c8b47 0x1816266862f0f35 0x1b6a306c4c30d91 0xb543ff462f8986) (w 0xaf451a82be8ccb 0x31c09e46ab88f6 0xfac4b546b780da 0xbac232470387b6)) (q (w 0x130c36647b3890a 0x1f0e1dd870e8f73 0x17fa0d1c1a30b15 0x11ea2c5c3df07e2) (w 0x94c2b747db83ee 0x1f6c16047ff8492 0x9642b747db857a 0x684123456f849a))) (q (q (w 0x101c15c86ab0fb6 0xde44a680cc8d57 0xf9c41783910966 0x204617285090766) (w 0x1c9240fc0c11055 0x1e3c4c3482b8182 0x21361f3898e906b 0xc84007801305ad)) (q (w 0xe5a434c2ef05d6 0x2134272487f85aa 0x23c29c85d0909b 0x23ee0708a30915f) (w 0xfd426783771029 0x24561f38924902b 0x7ec1298249047d 0x76413e423f8fb6)))))) (q (q (q (q (q (w 0x255e06e89ec84fb 0xb44352803700b9 0x265c01c8a1e806f 0x104c40d8105088e) (w 0x25be06e84090f16 0x26aa474c8e90209 0xe624c2c3df07e2 0x54403744118822)) (q (w 0x263e0fd86de80df 0x269e0fd81ff0c2d 0x26de1ef83770711 0x268a4e0c6971431) (w 0x2cc3cc49a38166 0x38c407479981c6 0x240e481846493a7 0xe3a4eec3770979))) (q (q (w 0x2400782db019a 0x121443483210026 0x133415b81c893db 0x8b6116810693e3) (w 0x1e02500c3f51299 0x12cc1c44a138c5e 0x105e20b89a2942f 0x1ede23287b7071d)) (q (w 0x287e1ef83f10a5d 0x1fda153c2a71289 0x286426b8a1f0986 0x1bf43ae868b0d2e) (w 0x251626186d48fef 0x20ba515c18908d9 0x249c49f89ed06ee 0x2512516c3e70f52)))) (q (q (q (w 0x28c61f384cf127a 0x9b425884b30f6d 0x121449684e104de 0xf9c51888ef10d2) (w 0xf9c49e862e8f6f 0xa9e24e82a6925b 0xa9c42d84c30ce9 0x28c61f387c50f52)) (q (w 0x5340a580a50235 0x56c21382a5010e 0x191436a84170cce 0x9c4136826110b6) (w 0x46e34a831d04de 0x21320a5c2310dd9 0x46e1f3877d0236 0x113a426c26d0c5d))) (q (q (w 0x28d61d98a3386ce 0xdfa51cc0a10199 0x113a1bfc82f146a 0x191a51dc3b306da) (w 0x47409d49a39346 0x24fc21289da823b 0x27b44b9893a8277 0xb6a4b9c3e710d2)) (q (w 0x287400789db8642 0x24ec20e882d0966 0x10761f3886912e6 0x1b824b9c08506a9) (w 0xf4c22446e18ffe 0x7ae0f582be943b 0x11da370c6e10512 0xe7a51ec8ab0162))))) (q (q (q (q (w 0x1e3c3da880f03b6 0x17f42f985fb0a8e 0x13fa0edc0e3080e 0x277421c439f9046) (w 0x7d2411c4cd0416 0x22ec45187cd04a6 0x1ed422389970a76 0x22d42fe85fb0b36)) (q (w 0x27120fac4070f3a 0x7aa4e2c7f504fe 0x9b448f41eb8522 0x25c0e3802493bb) (w 0x40405888ac838f 0x195a51fc0e3103a 0xff420484ff056e 0xa7c24e84fe9483))) (q (q (w 0x110a521c26f10b6 0x1a92522c49d1482 0xd7445487cd0506 0x1ae435f865103ee) (w 0x7460e886a90d6a 0x1f6c25289910b49 0x76425447db8582 0x29262ef87cd148f)) (q (w 0x265c11f853b0b49 0x21c42ad886a847f 0x1aae01e86ab0572 0x2512435c9dd0d4d) (w 0x28224eec70504da 0x250c3298a4b8152 0x26ac0e3837702ae 0x814410849d1306)))) (q (q (q (w 0x1864130869710b6 0x47c26186c30cea 0x1ed4223836106ae 0x1e6c24284cb0bf6) (w 0x27644938880949b 0x293e3e48a1893b3 0x18ce52684c30c65 0x8740b783a11285)) (q (w 0x1f243df8a4f101a 0xf2451f86dd13a2 0x18cc1368737116e 0x1334302879b090a) (w 0x110c2fe854709ae 0x1ed42238359132e 0x17cc3c7887f0bf6 0x2134385416f8996))) (q (q (w 0x71a0b7c16f0743 0x15fa319c20502ae 0x125a39bc97b072a 0x62439b44978986) (w 0x6bc52086ff091a 0x9b4132867d129e 0x17cc3f28605092e 0xe8420483fd0996)) (q (w 0x5be43589dd02de 0x9b433a8a431355 0x220452287fa84cb 0x130c132867d0d86) (w 0x17ec3da844307fa 0x20431942658996 0xbe4442862d04c2 0xd84132870b0d42))))))) (q (q (q (q (q (q (w 0x1ed4221844906ae 0xfc41c984cb0bf6 0x5bc1e183f507be 0x28641da416f93ba) (w 0x1a9c35f86970f4a 0x193c51142658ce2 0xff420488730726 0x132c2fd87b50886)) (q (w 0x5bc26684e50786 0x102443186568743 0x17ec3da844307fa 0xe8433e86c30996) (w 0x130c26684e50786 0x292c1c743a182de 0xf0c17284e50966 0x18b224bc4090886))) (q (q (w 0x18ce3be884b122e 0xa9431981570ae9 0x1a84274847d090e 0x2c405585168c9f) (w 0x8c43798793103a 0x10141ff835d0b5a 0x193c1e184430892 0x1ed42f584970cda)) (q (w 0x17f42fd85f90a8e 0x1df439587750996 0x130c36d88390c96 0x5bc1d0870b04ca) (w 0x12140c0886082df 0x1fc0ab81c7120e 0x186410189530ca6 0x111c40583c306ae)))) (q (q (q (w 0xb943c787b50886 0x216c26585f30bf6 0x101c26186d50cea 0x5bc136826f04e2) (w 0x2824058896e8303 0x1e7441b86fe84cb 0x1c1420384cb0be6 0x6060b7818104df)) (q (w 0x394405801b006d 0x1e3c3da81050f26 0x17cc2fd85830a8e 0x38c11284070bfa) (w 0x1a8c10486b90996 0x76c0a540e58986 0x191426587690e3e 0x39426186d51072))) (q (q (w 0x282433140e582de 0x15d44a181570152 0x139425986270d1e 0xf0c41b84f30502) (w 0x1e743da84431016 0x39426585f30bf6 0x3960c0816f080e 0xb940a5ca1709c9)) (q (w 0x5bc072826e8303 0x23bc1408a1881cb 0xf0c1ef83f11006 0x14b40ca82c082df) (w 0x17f42f9859b0a8e 0xe3a0cac4cb01c6 0x874411837708ba 0x1bb415689fd0872))))) (q (q (q (q (w 0x1e6c2428945032a 0x1ae434a83930c0a 0x5bc07282450efa 0x5be07282450efa) (w 0x1d8424681890afd 0x25143fd82b709fe 0x176c33386ed01c6 0x1df40b783fd0812)) (q (w 0x16920b7c6b90d2a 0x1ed44cb853b1176 0x11ec2f985fb0f3a 0x1f8c31c84cb03e2) (w 0x1b5441c8645080e 0x1da438f82450986 0x5be072816f0d72 0xf0c4ca87b31399))) (q (q (w 0x87410d8651085e 0x110c1328a190d8e 0x17ec2a3878f0f6a 0x132c14085fd0be6) (w 0x247c41c86310c72 0x1aa412284d705ca 0x1ed450e41958d6a 0x74414185fb0f9a)) (q (w 0x1f8c31c84cb03ee 0x20e43fd8631039a 0x194445486a5123e 0xff420283ff0812) (w 0x19c435a86bf032a 0x5bc12280e50d52 0x7460fd87e2832b 0x7dc4d841db923e)))) (q (q (q (w 0xb0445a84470a76 0x17ec2cd879d0f6a 0x73426585fd0be6 0x76c41c87fb0c62) (w 0x19c435a8195080e 0x91407281d10d52 0x218c4a2416f82de 0x206c221866707fa)) (q (w 0x1a5426585fb0f6a 0x1df426684e50786 0x191441c8236832b 0x1c7c15d81eb03ea) (w 0x5bc0ca86b90ed2 0x132c2f985fd0b36 0x2ac01b419581ca 0x38c3c981050162))) (q (q (w 0x194421b88a90d4a 0xfd41da881b0c62 0x133427289890786 0x17f42a385830d7e) (w 0x17e42f585fb0f6a 0x5ac22140378996 0x139423e83c30952 0x29220b5c4cd0f7a)) (q (w 0x112420283ff06ba 0x68a0edc3c30886 0x2a4254879303b2 0x76c274846308fa) (w 0x135c4c782530db6 0x1cac11c84550a8e 0xa040b581d1092e 0x7ec2fe859b057e)))))) (q (q (q (q (q (w 0x17ec3da85f90bd6 0x20e431741db8996 0xa040b581db0c96 0x1ed42fe859b057e) (w 0x17e42f581fb0bf6 0x5bc07280370996 0xcfc3ff4037832a 0x278441c88370c62)) (q (w 0xd6425186a30fb6 0x1aa44cb84470986 0x1e3c2fe859b0d6a 0x17e42f585f30f3a) (w 0x101c26585fb0f6a 0xe64355839682d7 0xd64251823f10a6 0x7ac44c8447051a))) (q (q (w 0x166c0fd84d703a2 0x17ec3da85fd0aca 0x1e3c33285f90bd6 0x17cc3ce88b3116a) (w 0xdc0b584070996 0x1ee201bc0e5032a 0x1ee2072c63f1072 0x1f8a0b5c03704da)) (q (w 0x1bf40fd816f848a 0xdc358875702d6 0x155c00e817a82d7 0x6244dc856b0332) (w 0x1f6427d41958926 0x166c2f584a9091a 0x7ec26685fd0bf2 0x1d5c35887f70996)))) (q (q (q (w 0x5ac3ae87bd08fa 0x272c2fc41db806e 0x13a423e84cb0ea2 0x38c2ec875083eb) (w 0x1d5c35884c31302 0x2712104c03703b6 0x12a43ff84ed060e 0x17ac15f81eb0582)) (q (w 0x17e42cd85470f1e 0x11f426585fd0be6 0x8fe0fd87530e2a 0x1b4a132c28d137d) (w 0x17f415585ed0aca 0x1b9c2dd84cb0cc2 0x5d40be817f04ca 0x138c25884b51206))) (q (q (w 0x130c36681f5047e 0x7ec0ed816b0d16 0xdc35887570412 0x26ba01bc03701ca) (w 0x39616082bd03ee 0x9143ff827d09cd 0x4a20b5c7e3057e 0x151c05881070032)) (q (w 0xd7439041db8aa2 0x1f8c0b582450b4a 0x4b40ed806a83eb 0xd7450e406b847a) (w 0x221c427858e825b 0x644027420982a2 0x70c2c7820700be 0x1f8c12289510d6e))))) (q (q (q (q (w 0x1a94109820903d2 0xbc406880e302a2 0x104c1cb83990ca2 0x111c1ab83590b86) (w 0x1a426b89970886 0x18c41fa86b50d52 0xaec28684cd0d72 0xf5a027c43f006e)) (q (w 0x28f445141c38ada 0x111c45d8313130e 0x22e4203853b132e 0x84e02c84768413) (w 0x1c6a104c7690411 0x1e7445d423f80b2 0x17ec3da85f304cb 0xade22a876884df))) (q (q (w 0x7c612981f10581 0x166c1e183c903e9 0x17ac2fd87b50bfa 0x1aca0fac4cb0bf2) (w 0x1afc26585f30802 0x1ae41c985051066 0xc1e21f80370d4e 0xe5c1cc803d0b39)) (q (w 0x1dd21c7c479067f 0xcfa1d0c7010a0a 0x21b406b823f05e6 0x135c26183970732) (w 0x17cc3c785fd0a8e 0x1ed422183c90786 0xe3a19fc4cb0bf6 0xf241ac833f1166)))) (q (q (q (w 0x21fc22184470412 0x1e3c2fe854709ae 0x17ec3da85f30f3a 0x1c744c942098996) (w 0x40408280ab00aa 0x17cc3c784770736 0x1562fe8547047e 0xfc37a433f8626)) (q (w 0xe8419f82d10e56 0xff4203840507fe 0x812104c4cb0412 0x17c04c81470226) (w 0x207c44285b1010a 0xb8c33682a10d6e 0x3740718271112a 0x141432586a10c5a))) (q (q (w 0x184c3f4411381a2 0x195c36e84370102 0xb8c06e80e31102 0x44c286861d0c6a) (w 0x170c1db839901a2 0x22e41d0835906c2 0x21fc21f806909ae 0x25120a3c3570786)) (q (w 0xa8607186ed0462 0x11dc0c780590339 0xbdc2ad85a701c6 0xa8441b84a50572) (w 0xe5c1cc81d9007a 0x14342e186f71322 0x51c27588b304de 0x135c43f8443088e)))))))) (q (q (q (q (q (q (q (w 0x1e3c2fe856500d2 0x17ec3da85f30f3a 0xdc18382090996 0x80c0374147887e) (w 0x20402f80a90132 0x44c44285b10202 0x18b41ab82e30d6e 0x207c0e18a0b0892)) (q (w 0xfd4138881502a6 0x192c17c86a10e56 0x1a41c984d70a0a 0x17ec3da85fd0a8e) (w 0xffc202840707fa 0x2640ef88588227 0x2a402882f100de 0x151c08081050736))) (q (q (w 0x2042f9878f0bfa 0x53427b894a80df 0x20403780d101c6 0x184c1ab82e31102) (w 0x205450584490c3a 0x18d432b81c307ea 0x44c37a867d0a1a 0xffc20488b90742)) (q (w 0x51c1fe8407080a 0xdc03484d70412 0x17ec3da8307087e 0xbf442c41138996) (w 0x223c40f88850b62 0x18cc1388815112a 0xe4c282864b05f2 0x51e204840707fa)))) (q (q (q (w 0x2764037c36900dd 0x252c40a861301c6 0x143431a86570c3a 0x7f424681470cfa) (w 0xca425784a703d2 0xd7409684490786 0xff420384091172 0x17ac0898323132e)) (q (w 0x132c2fd85f90f6a 0xc1c21f803709ae 0x51e25b84648227 0x63e1ff83c90885) (w 0x15c4104c5df148d 0xd6415f82530492 0x166c0fd81d10e1e 0x111c2fc85eb0bfa))) (q (q (w 0x132c2fd87b5132e 0x94c10487fe84df 0x229423b880e8413 0x270c150c7690626) (w 0x17f42a386b9047e 0x21fc4cb8447031e 0x17ec3da85f30f1e 0x1c7c19f42b98996)) (q (w 0x228217bc4cb0ed2 0xdc43fd84e708c2 0x250c36a837711de 0xe5408080a90986) (w 0x133420486670d2a 0xdc08982bb0a1a 0x60c3af42f9887e 0x1234261846f0daa))))) (q (q (q (q (w 0xe6c37680d1104e 0x1f943c782f91266 0x102433383fd0be6 0x151c15d850d099a) (w 0x1ae417b83230bfa 0xae4202843f006e 0x17ec3da8113031e 0x82c44142f98996)) (q (w 0x1bb41c1845b060f 0x1b5437083111142 0x2a426187f500a2 0xe5417a8101020a) (w 0xb942a3859b05e2 0x1c7c08982bb0a1a 0xdc26e87690d72 0x1e8c4b34329887e))) (q (q (w 0x11bc0688183029e 0xad4413848d1256 0x2041948a2b0dda 0x17f417c83df11de) (w 0xff408f85f30fca 0x143426684090cce 0x18a41ab83230576 0xbdc1e9844906be)) (q (w 0x1ed40c784050d72 0x44c15c84cb0bf6 0xae63b0843f006e 0x4141ce80391159) (w 0x8f40ed84770202 0x7dc3ff87cd0c72 0x1c3c2d2816b03de 0x151c2cd84d70d6a)))) (q (q (q (w 0x63c2fc85eb0bfa 0x17cc3c7887f025a 0x111c1ac84430786 0xe626585fb0f6a) (w 0x21fc01c82b704dd 0x17ac2f9878f09ae 0x17ec3da818f0bf2 0x39435240398996)) (q (w 0x12340f788270ffe 0x135c22481b503ea 0x17e42f585fd0b36 0x1aa435a85a5099a) (w 0x132c2fd87b5025a 0x1f34035863882d7 0x15440f781f70ffe 0x159c29885a50bfa))) (q (q (w 0x132c2fd87b5025a 0x1f8c10482be80d7 0x16940b5844100d6 0x135c35486b50ca2) (w 0x262409685fd0b36 0x17ac2fd87b5099a 0x1ae1fe84cb0bf2 0x209c24684690e31)) (q (w 0x292416a82d10cb2 0x74415f82530492 0x102403582b703f6 0x133401c83fd080a) (w 0x63c15c812d0a1a 0xaec21f803709ae 0x1f942fe859b0226 0x17ac2fd87b50be6)))))) (q (q (q (q (q (w 0xb0201cc4cb0bf2 0x2544038824510aa 0x23bc43484850676 0x38c376821106e2) (w 0xedc20983990cce 0x1da426689c30b86 0x1ae428686450d2a 0x10fc01b806909ae)) (q (w 0xe42fe859b0576 0x17cc3c7887f132e 0xd5c08984430786 0x132c2fd87b5088e) (w 0x44c027861680d7 0xd8401c85f30f1e 0x17ec3da844700d6 0x84011404f8996))) (q (q (w 0xb4c0dd81b700b2 0x16242cf85290a2a 0x104c06b80e30536 0x11f401e84a903b2) (w 0x8e42738399072e 0x74415f85c3048a 0x133402781fb08aa 0x1ac1ac850d09d6)) (q (w 0x111c4cb887f0786 0xdc03484d70886 0x166c08982bb087e 0x17cc3c785fd0aca) (w 0x17e42f585fb0f6a 0x1a92011c0390996 0x344071814d056a 0xb8c4e6808100de)))) (q (q (q (w 0x20541fa86710996 0x262430b815107fa 0x18c432884cd0d72 0x1ed408983931066) (w 0x132c2fc85eb0bf6 0xf601184090072 0xa840fc80211155 0x70c2da844906ca)) (q (w 0x13e3b4871f0ace 0x203c314815100dd 0x1ae34a85fd0a8e 0x38c37683710421) (w 0x13c19188ef00d6 0x199c26683f5102a 0x135c28686450d2a 0x151c15d843f00d2))) (q (q (w 0x17ec3da85fd0aca 0xffc20283fd0996 0x6240ea404f8812 0x179414d81990952) (w 0x6840db81bd0b1a 0x8e4524870f0b4a 0x121c28c406b86ba 0x20241cd895101a2)) (q (w 0x19fc31b86590c3e 0x262403582d505a2 0xafc12284cd0e42 0x7ec22a81d10a1a) (w 0xffc204803d009e 0x8c1fe8407080a 0x10fc01b84d70072 0x15942cd81130576))))) (q (q (q (q (w 0x1ed42f9878f0bfa 0x132c2fc85eb0bf6 0x110c1e4870e8047 0x123c4c84039888e) (w 0x1ffc14489fe807b 0x392027c5a501ca 0x4b4027406b8ffe 0x1be0718936809f)) (q (w 0x39605b80ad0a3d 0x18e2089c00905b5 0x35c080416b851a 0xa1c46887f50a3a) (w 0x151c2cd86390582 0x1ffa0c7c4cb0bfa 0x28c451641bb8a3a 0x75408d87b683ab))) (q (q (w 0x10744f586508237 0x52c35f826d12a6 0x142417281d5136e 0x1ac41d983e70d4e) (w 0x132c2f9878f0046 0x140c4f8897c83b7 0x139c29186a283eb 0x12dc259822108ca)) (q (w 0x5640e541f98152 0x121442989cd134e 0x7d435f81f908fa 0x26dc0548a150ca2) (w 0x76c172882f124a 0x17e42a3852b0bd6 0xf9c1d984cb0bfa 0x8c35886710d72)))) (q (q (q (w 0x16dc1b1819e8397 0xd042ef85690372 0x159442984ad064e 0x17e42f5878f0bfa) (w 0x17cc3ce848f1322 0x38c2ec41b98996 0x130c36682310dce 0x76e01186fd0336)) (q (w 0x27120fac377102d 0x5ec0c5c3fd0316 0x15ac3738557035a 0x123424981950ffe) (w 0x139c23e84870952 0xb04122824904a6 0x1a2c3a98715047e 0x17f42b285470b36))) (q (q (w 0x7ec26585f90bd6 0x11842734195899a 0x65431f827711a6 0x143426684c30d9a) (w 0x1d5c01b81db0576 0x19ec42c41958046 0x2640d28305093e 0x55c0408369004a)) (q (w 0x19840f481fd0c4a 0x66c0e289530372 0x1d4c38a84d70dfa 0x17cc3ce878f0eae) (w 0x1542f040258996 0x25dc25483270906 0xb0412985f90bd6 0x1562fe859b03f6))))))) (q (q (q (q (q (q (w 0x155c0bd818b0a01 0x123424987ff0ad6 0x924129828100aa 0x1b7c11f82c1057e) (w 0x9415d81fb0a1a 0x287c26d863f067a 0x15940ca83f507e2 0x132c2fe859b0a8e)) (q (w 0x1c543a980370eae 0x960e5802309ae 0x17ac23889630959 0xde265848f0bf2) (w 0x129c1ab867b089d 0x17cc2fc879d0bd6 0x1c1202ac48f0996 0x28d4440411b8236))) (q (q (w 0xb944db81d50276 0x12cc27084850766 0x1c2a09dc3e7105e 0x46c09d8055125a) (w 0x12cc1d984e108fa 0x100202ac3e7105e 0x564228811b87fa 0x195c0fe861d06e6)) (q (w 0x1c0438289530372 0x154284819b0dea 0x135c26585f30f1e 0x1561f383b30046) (w 0x1f0447789eb0ccd 0x17f42cd8547142a 0x138412284850996 0xecc17289b70296)))) (q (q (q (w 0x2494054882f0966 0x72c012805507ce 0x644077822e8277 0x20b410885b30562) (w 0x6ec0c740ef8d2a 0x40411f81eb01ae 0x1fc437680ef0c8a 0x166c38f877d0cce)) (q (w 0x17f42a38a150206 0x132c2fc85eb056e 0x40e44581b881df 0x123417e842712e5) (w 0x16c4254800f0297 0x884065847d090a 0x26d433684c30db6 0xadc07781fb0206))) (q (q (w 0x151c3f285eb142a 0x132c2fe85f30bf2 0x2a402a813b0a06 0x26dc25984bb06f2) (w 0xecc172882f124a 0x135c0e5802507ce 0x105c33140258046 0x190424289bd13d6)) (q (w 0x280427087670d9e 0x26dc28481d5127a 0x20bc25983b305ca 0x8c012875107ce) (w 0x3be10b823680ab 0x25fc0a5410380aa 0x121416d84a9137a 0x1b3c11080cb08fa))))) (q (q (q (q (w 0x17ac50a86630206 0x132c2fe85f90a8e 0x2a402a86ff03f6 0x20bc49289b706f2) (w 0x1d841f383b305ca 0x943a886b30d1e 0xbd41ce40238046 0x1fd4035402581c2)) (q (w 0x57c4e340558202 0x40e0fe874680d7 0x4ee0bf82ef08c9 0x132c0fd828d10b9) (w 0x289c48983aa8297 0x57e27e84ff0966 0x62e21083b10745 0x132c2fc85eb056d))) (q (q (w 0x1b4411886b50e02 0x63e374876d0986 0x6561ba83ad0745 0x66e1ba88690711) (w 0x23e205dc0bb0201 0x4cc08c41b98a06 0x13940a180a50482 0x4661ed882e814b)) (q (w 0x133c3f380a51251 0x462052c3db08a6 0x6ee39d811986ee 0x6ec03480a50e95) (w 0x7fc0b784e4814b 0x8c37c86210e72 0x5be1ed84cf00d2 0x1cbc3f381431251)))) (q (q (q (w 0x56c0ac80a502de 0x2920a1c3db08a6 0x4640a180a58982 0x1be401186fa8287) (w 0xdcc164816482b3 0x4cc26783db09ca 0x113c0a184530782 0x4ce26783db09ca)) (q (w 0x1b2436384170e7d 0x18ec0b287d10586 0x1f54306416f8cba 0xdec39781bb02de) (w 0x114c26784e50266 0x113c1b981190286 0x1b2a052c0a507b6 0x5cc25e41198986))) (q (q (w 0x134117413382e2 0x10641d880a48287 0x1a4365416f8a12 0x130c3a541738d92) (w 0x5ca0ddc7d10d96 0x25a20e2c0230986 0x1a42d441cb8836 0xb2427241d58046)) (q (w 0x76e28484cf07b6 0x142426783db0375 0xecc39d41bb82de 0x19a20fcc1bb00d2) (w 0x2d41fe86d71346 0x76c3e881f908a6 0x133c1ed85090376 0xf6c3e881bb038a)))))) (q (q (q (q (w 0x253428484cf02de 0x2d628484cf07b6 0x5be36480230dad 0x5be0b784c30e75) (w 0xd9c0ddc34b05cd 0xf9c284837f1022 0x1424118841d062a 0x5bc1d98023016a)) (q (w 0xbec1d1416f8462 0x24d406685f6838b 0xc820edc375075a 0x9c40b0833108b2) (w 0xeb44c581db07ce 0x142400886890d0a 0x7e616484e883b7 0x1cea104c41f1465))) (q (q (w 0x107211ec2310c1a 0xeb449a883d083e 0x2502120c74b06ea 0x107420f81951336) (w 0x6561ba83ad126a 0x2d40ca81190481 0x8c40ed823d0a12 0x1c9205ac16f016a)) (q (w 0xec40e241198982 0x8c4510416f883e 0x7340334195816a 0x242a033c24510b6) (w 0x6520e2c3b1083e 0x25aa05ac0b50982 0x1bba0cac8d500d2 0x130436b41db8982)))) (q (q (q (w 0x90626185f0847b 0x3da137c4190149 0x2d41d183a70846 0x14241d8826f1196) (w 0x256c2be854c8537 0x2794323862b00ce 0x1cec377876d0cd2 0x1304306406785a2)) (q (w 0x2d403383e70543 0x9b41f783e70786 0x19e271826d1426 0x9bc14d816f001d) (w 0x3da14dc5090762 0xc840e284a102b6 0x117c03342b1801a 0x107c0b180470622))) (q (q (w 0x3c19e8209038a 0x12cc16d867312fe 0x2d415888cb0536 0x19e28483b104de) (w 0xec41b6804312d9 0x1c5c270429b85fe 0xfac17f829b090a 0x17c214dc3b10a12)) (q (w 0x16a40b688b10992 0x584067829b062e 0x19c1f5887d0bd2 0x24033c3b10a12) (w 0x29b8026 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,207993875794555023565875363844),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(16,1333091880732368901),(17,139102516093015),(18,1540287703718486023),(21,12080947341),(22,8117540287062857785477),(26,12618906059738542538759),(27,5192853998051395693922328783937584),(28,1010265461698437987236542169117),(29,1062973770028187789),(30,14093884491596093415511),(31,1148557008100139191),(35,999917878961578119),(36,113260906021007),(39,479170744036687511012086748975743252226077),(42,435607954930828453739312737378324975894534),(46,19948751844240868136501252),(51,76776124611458376238514308),(52,16979255381),(53,8302034753247350333585),(55,1261055728110968861),(68,9445881521097586303110),(74,4422080338314117699579800034803847),(79,207993875794555024665588318212),(82,9445872500154973249752),(83,968373436358566035),(90,139103321989303),(93,153937332576278),(94,153937332477957),(114,1842008535035191302),(115,1540287703248461831),(116,9297983259302731743356),(119,1572917),(124,117659959279767),(125,116558702747783),(126,4169401060404111065105),(129,1333127614860394513),(133,9408852906269715513494),(134,572019281995743270),(137,65894242622850079749456006),(139,75564874335441879278280851),(140,80273342496853),(141,1860109250174263399),(142,36558191927280464109599749622318907532),(149,1017921279804940452),(150,1585329197751574557),(151,539803518839196218551904116856),(153,16778936483),(157,1062973771169046661),(161,7342659925882862485639),(163,129756533653668),(165,4686017992403907436585),(172,9335016377178527531072),(175,77380661294731186580938902),(180,1787965339640979460),(181,572023677492101175),(183,123709488251087),(185,1139528367697461300),(187,11363433064927097757716),(189,1315079681447600132),(192,9445872497405791477948),(197,1148541614467727558),(199,876598),(201,11678310534),(202,9335034403677772824780),(205,8117549295912655429838),(209,311992928758686608703401328670),(211,1135012671898681500),(213,5192928284426505664100691862601884),(214,77078245444448234050519202),(215,102266259734690),(218,7464233777429770583498205906436162),(220,1148557008301703374),(221,67405731983802640153305221),(223,1396172515172605993),(225,2515281262251981731506388558430236),(226,1153045214095073440),(227,515044718533180521813973803150),(228,77380587633858430155210914),(229,77380661420837475651690679),(232,544997681681367081),(234,9334710100518767632471),(235,9961593115210722435078),(237,12214509622),(238,62871226944392128122421384),(240,3579082725450198777904),(245,1441221704109383721),(248,1441187617906696221),(250,9408830389920711565469),(252,9445872506202152771745),(258,869296994543485073),(260,9445746396616225120463),(264,626473225859519980254772060317),(265,15089828501748629823497),(272,76473265944736015861588117),(278,270245117116448776),(286,12080291892),(287,153934379589637),(288,810728206269186169),(289,7969952820925654245509),(291,14905446628856040955950),(293,1441220604597854239),(298,20771337592410081520240230993746149422),(301,307041168638452088749129302044),(303,869298644079460514),(305,851279847053607069),(306,1860180168674123855),(307,30239120080916),(308,4685981960860659859504),(311,9445872500154771898583),(316,194072325898302),(317,7084410015749225414812),(318,13577871053488552017967),(319,51682885140499),(322,14610298723676822274079),(330,1720444882952609847),(333,628950012817080541043446350017),(335,1148524020670759074),(336,14228553849),(338,869299742987010207),(339,9445881507353221144751),(341,860288145685758111),(342,1148522920622260386),(343,1148522919883980959),(360,1491011),(363,887298196832829572),(364,896305396087570564),(365,950348591616016516),(366,124804368744580),(367,1468220762757849094),(369,139101979517073),(371,8117540287063663362181),(377,262474421489161483201370275844),(384,16040706222),(387,9408979012556504359093),(393,15053020595190753755202),(395,923326993851793540),(397,932334193106534532),(399,986377388634980484),(400,119860593524899),(405,9445872495206566863053),(407,1950128462002315286),(409,633901773380077451712545652892),(412,16913375373),(417,196819494248527),(429,1585320401457242129),(437,68010120926460533521105029),(440,1148555357825917087),(453,972894631594926228),(463,767600205018302563057305698326),(474,1139532216055480360),(476,269899643983874462136911577092),(479,2892057),(483,1010265462141191375150966882370),(512,1860056472676524126),(518,1585320400517718047),(520,1540300897656692758),(521,188022595969055),(522,4169459609949992255536),(526,633901772974222062693268439220),(534,1004420928095117432),(537,972895730904850567),(541,1144037465621446814),(542,5192923314532387405344066262769809),(546,1661881595122647120),(563,4685936918815998222391),(566,463918595073040422),(568,1697926886091186270),(570,279808000370424893023302664236),(571,1842020080779714564),(576,172884213875445638383925584918761343156265),(577,1639378441399271468),(580,1017926228882333860),(581,138554371571884),(584,9445881522746383933623),(588,436896997979709460),(589,1148541614467235975),(591,17047609518),(592,123709488226454),(648,1319590975911280644),(649,3481897),(650,1769950938648330244),(651,1787965337157812228),(652,4503148070054836992469201363058833),(653,1751958533056086060),(654,1823994134176776196),(655,1842008532686258180),(656,3514711),(658,3383607),(659,423386197419933718),(662,227052842434582),(663,1008926177124515936),(667,3481873),(668,3547409),(669,1585336894333083677),(672,3449113),(674,3514649),(675,3547417),(676,3350811),(677,3416349),(679,18135842811236782081998860),(681,3468267139272943026198),(682,3547423),(683,3252517),(686,4685909891720205729800),(687,3449129),(688,19931512840),(690,3547433),(692,14499618272979467206722),(693,1783483730447679532),(695,14905446626656480772125),(696,1842030525603495980),(699,1148557008301629628),(700,402911936794586905668454704529741002719236),(701,1400645875143065608),(703,495452587550883862),(705,3547447),(707,3350845),(709,1139532216055480440),(711,80273342496808),(713,3121473),(717,3547457),(721,9445872497404448899181),(722,14942340130748496445506),(724,954843394345042004),(725,864771401797632064),(726,14610298737421724516418),(727,1134987379439861884),(728,1143994578694602878),(729,80273342496880),(732,227055460081686),(734,34088551628820),(735,8227639708528639524886),(737,20605184100368234344513846969725632540),(738,963850593599782998),(740,2891897),(742,972895731307806868),(743,819735405523927094),(745,8744265658176272465958),(746,3449191),(747,233653603721254),(748,4685981958108659130390),(750,3285357),(751,37480722203628425615786028),(753,80273342496870),(756,9445872500154570481824),(757,3481969),(760,810728206269186100),(762,3449209),(767,119860593524856),(768,3579091739246523285552),(769,2398355979150169522184),(770,1153061709319733421),(771,1441220604597764125),(772,77379554463065167451390111),(801,1148557007965921437),(806,170982581846078),(810,1585320401255964703),(813,711649014467035166),(823,8120352788),(827,77077802650529023699435670),(828,98964570234932),(832,4169450602747180384273),(833,1585329197751640141),(835,1130524467044843668),(838,1441221704109490207),(840,14430150804),(841,1441214007528112145),(843,1148557006153965730),(845,193529013477473),(847,14765711573),(859,66498779238544706290983045),(866,8120336392),(867,1153061709319749822),(880,122113314174702019078856733),(885,1148557008301703358),(891,1720444883154198590),(897,9335065932723455115348),(903,123314603042287727034376258),(905,64079746868077093224218708),(912,7464798320405253933127126395519024),(914,80273342496888),(916,14647975849154721423391),(918,77075699505508196780597405),(938,1148557008100139167),(949,623976489818163862212545265694),(951,57430876234641815261855886),(953,1135013217291386932),(955,1720444882952626235),(962,626473226449950868908974514229),(963,1720444882952577055),(964,77077323026176458423279776),(965,1540284404713701407),(966,9408812373322977894598),(967,3383639),(968,1400689309610598431),(969,153937466810388),(970,1720444884228038718),(971,1153061708313116883),(972,423386197420056605),(973,1153061709319864540),(974,3383679),(975,972895730300788883),(976,118211795656837),(979,9408979012004332454045),(980,1148557007965921461),(981,4169428084752130891798),(982,572017632325910620),(983,4685968444013859700798),(984,9445881521098123124895),(986,3514721),(989,1013428677710069965),(990,1153061709319864508),(992,1441214007528095785),(993,1010193228122421061514877747227),(994,1148557008301686972),(995,2629943),(997,9445872513899069612189),(998,262470492037476332793191841836),(999,968383332164452484),(1001,1013430876867567764),(1003,1139531116677685405),(1004,175934678769712),(1006,3416373),(1007,972895731106177159),(1008,210560839303216),(1009,66524816048176),(1010,3383655),(1013,4685981958109330391088),(1014,436900847076171798),(1015,118761551708308),(1017,1153061709319880926),(1018,1823994134915096582),(1020,1148555359906676799),(1021,1139514621721690274),(1022,3023129),(1023,14905446628856040898589),(1024,80274080735352),(1026,11806488226453558583337),(1027,1148555905367113890),(1029,1585329197751713809),(1031,153934379532305),(1033,4169450602750603173905),(1034,9335052420825128099997),(1036,8228220748206714683528),(1037,1585320401323089951),(1038,153935319212039),(1040,1153061709319880894),(1042,12987016795678822875185),(1043,9408965508355497320607),(1044,153935184723973),(1045,7859020122464376094840),(1046,990910679572783237),(1047,123709823819986),(1048,84632998583164670072438792),(1050,1860056471602651158),(1051,1720444884228038750),(1052,1153060607123431581),(1053,972895730301067411),(1055,9408965501208202059959),(1056,869298644079460476),(1057,9445881521098324369567),(1058,1148557009174143198),(1059,75564874335441879278280861),(1060,16913170553),(1064,1153061709118161007),(1065,13577375657532561612848),(1067,66497856797758229383905413),(1069,1139516821281816738),(1071,138004548583588),(1074,572010485097603134),(1075,188029843726358),(1076,119861063303365),(1079,9408843898520101027960),(1080,307041168527758110209454997532),(1082,1148557007630377119),(1083,824256599484973119),(1084,7969930302377627287687),(1085,1148536666665402575),(1086,139102651064525),(1088,981897982156210240),(1091,7674638256169058181253),(1092,1148557008100139198),(1094,7637744768020833730696),(1096,188022797295635),(1097,122408425186410819356295234),(1099,170428463505439),(1100,572008834085142576),(1101,62870636590033325060661368),(1102,968361341193584760),(1103,1148557009039663292),(1104,864794494696194196),(1107,1720444884026400827),(1109,153934379515921),(1110,20605184100368234123130393486312914948),(1111,13023761630398553096200),(1118,76170185763930494244798588),(1119,1265537886321950728),(1120,216195324518236168),(1121,8117535783463230546077),(1122,7932955736241568268447),(1123,1441187618108071967),(1124,631424986090556572836222460054),(1125,8043748802220791185540),(1126,76471568700152851159310493),(1127,23689609224),(1130,981902380337037398),(1131,972895731106373767),(1132,519972560299795235629690440237428496515116),(1133,1589840494832894014),(1134,1139532215585316984),(1135,999917878961037335),(1136,119688342092277903713206338),(1137,8228216247351033626654),(1138,170975534678024),(1139,1585335794821480477),(1140,436900846270332936),(1141,436900846270316552),(1142,959366236432547868),(1144,1010265461698437987236408148034),(1145,7859209291242790887558),(1146,7969952822025031950483),(1147,1153061709118423246),(1149,153937466695687),(1150,4685981958111478136924),(1151,4685968444011913281567),(1152,1004372543274754140),(1154,170428664832031),(1156,1148538315999994054),(1158,9335065929974743072916),(1159,1153060609606516909),(1160,16040386694),(1162,139103322153108),(1164,115457101755155197662339103),(1165,4169459609949858037808),(1166,990912328840544404),(1168,1585320400987488287),(1169,972895731307823254),(1170,123709823819924),(1171,1148557007496159389),(1172,999919528296767638),(1175,563003285842878486),(1176,1148538315932745878),(1180,1441187618577842207),(1181,9335065929974743187652),(1183,1148557009039925461),(1185,120960574963860),(1187,972891882009985157),(1188,1153061706366836926),(1192,9335178530960543547549),(1194,972895731106570390),(1195,188022998622239),(1196,1441187619047546897),(1197,170432825581599),(1198,14093884491596093202487),(1199,8302007727800557535380),(1200,999917878962176135),(1202,14093884491596093464663),(1203,9408663734191356371094),(1208,118761551200403),(1210,138554371571901),(1211,13577312605486631624745),(1212,1720444884026400823),(1215,123709689569415),(1217,1958031),(1218,9335047913926496256052),(1219,1540300898059345942),(1220,7464798320405253631385951361572881),(1222,139103322169557),(1224,1720444884026613847),(1226,1022438075987951764),(1227,193520556818509),(1228,544996034964021289),(1229,999917878961954963),(1230,8154433770812364849288),(1231,7969952822025636069509),(1232,116558701961237),(1234,119687567288493311217205314),(1236,13577312604387119996969),(1238,10920936388789107236900),(1241,1396172513494884393),(1243,1139531116745236676),(1245,227054990057510),(1248,9445881522746383933602),(1252,14430150749),(1253,15680304481935450497072),(1254,119860593524776),(1255,53332488675359),(1257,1261055728110870545),(1258,59243416400319521383055493),(1259,1261055727976570909),(1261,65894242622850078675615876),(1263,1720444884227702831),(1265,824246153117728888),(1266,85769960726549),(1267,711634718332543063),(1268,8818543570814785282202),(1270,626469296850763880140341936284),(1271,77380661434348271983411359),(1273,1148540514217484408),(1274,13577312605485356417069),(1275,62870636594528677679530000),(1276,9445872497402972487837),(1277,1013431426018943123),(1280,9445872513898264404125),(1281,1148541615004549240),(1282,8265145769249046364316),(1283,77078245372373046282936470),(1285,1585329197751697425),(1286,2150098845719631791801134055735300),(1287,6752310067929776644246),(1288,15090697708023262117892),(1290,153937466613780),(1292,1153061709319626942),(1293,4169401061502011736081),(1298,1945624865596563550),(1299,1130507972356915350),(1300,1153061709319610556),(1301,463918595073040425),(1303,500916249433740749381948322464486266339369),(1306,9445746397716005167311),(1307,15237506057472647290921),(1308,810733704968315012),(1309,9445746397716005167309)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2611507,get4 s2611507 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2611507 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13d2158c00301ed 0x7d215bc40b092a 0x6c08041f587c2 0xbd4236401b820a) (w 0x131c3bf418d831a 0xb0e21086ea8573 0x13a427384cd0a19 0x1344130811685a7)) (q (w 0x98606487d2822f 0xe8a0e7c1cf044d 0x52113c2d905b6 0xf341ea85a91186) (w 0x13042d440158786 0x1b9403486e285ab 0x15c42f0848285df 0x1a4011873085eb))) (q (q (w 0x1b2c011817285ef 0xbe61ee832082e7 0xbe2099c3750265 0x12fc34e42f987da) (w 0xcc634481d50653 0x2112099c4cd0265 0x1304342433f8842 0xd3c1a986768683)) (q (w 0x12fc392434f829a 0xff44e487ac86bf 0x1c00885e3091e 0xebc17d83a3001a) (w 0x171409986a106ea 0x34008800703aa 0xc841ef869e86c7 0x7542e2887d06c6)))) (q (q (q (w 0x3400880070e4a 0x4400387250682 0x1c3928329001a 0x2302190c00d0022) (w 0x56c304432983f6 0xd0626988f682b7 0xf9c09980370d41 0x91411180cf075a)) (q (w 0x1a2c0b681710fc6 0x1c940ea85c50642 0xde0068011000e 0xdc1b1c1fb0ce1) (w 0x4cc03340378d1e 0x19f44208223019e 0x6a40b68171006e 0x171426b83210d16))) (q (q (w 0x44003872503aa 0x1a7c2e24037801a 0x44003872503aa 0xc8434583e7001a) (w 0x5b40b88223019e 0x1f8a099c0070022 0x16ac099824506c6 0xc8434580370a12)) (q (w 0x1c008800d0e4a 0x44006835e806f 0xde01b869d000e 0x4400681190d09) (w 0x3cc4b34119800e 0x5b60ff82c08267 0x1a2c08c83e904c1 0x1c9419880370642))))) (q (q (q (q (w 0x9040068011000e 0x44003800d0e4a 0xb6c16c818a800f 0x1a6c188400d800e) (w 0x7ec2c740118746 0xe9a08cc2bf006f 0x1c16d82d9075e 0x17d426585fe82e3)) (q (w 0xc6c18f81190b2a 0x16a208cc007062e 0x62e39284c1075e 0xa2c32d8435044e) (w 0x23c208cc119000e 0x172422141a98caa 0x62c1d183fd0e4a 0x173c18385af002a))) (q (q (w 0xb6416b82dd0232 0xc6c006852f05b6 0x904003831f062e 0xc7c18b831b0bfe) (w 0x132c392400d800e 0x13d4412852e802b 0x196c1d583fd0846 0xafc11480d101b6)) (q (w 0x166c2c1879d0f6a 0x542fe85f30bf6 0xc6c16c831f051a 0x16c400382db062e) (w 0xdc44c4015801a 0x14bc1d682d4806f 0x89c079865b081e 0xb6418f83fd0756)))) (q (q (q (w 0x1c16d83170636 0x173c392800d0b62 0x5c416a4119802a 0xdc149865b01e6) (w 0x1c9400685b10232 0x1472006c0150b9e 0x17c200ac0af0172 0x8c42e740378462)) (q (w 0x17cc08d83aa8233 0x1c942ec84cb01a2 0x163c00382db05b2 0x3444081190bc6) (w 0x1c18b831f0636 0x160c51241198482 0xc6c08c85fe8237 0x4660038317063e))) (q (q (w 0x1ed408280510021 0x17f42fd80d10a8e 0xb5c2658171075e 0x14bc39282db05b2) (w 0xc7c08c85b10842 0xb5400383170636 0x2ec01b40118e4a 0x441d783a2806f)) (q (w 0x2ee00382db05b2 0x3dc3aa84c50b5d 0x220405d85a9006e 0xc5c18f831b001a) (w 0xb6400883ab01a2 0x4642d8800705b6 0x1c9426585fd0a8e 0xde25f85fe8023)))))) (q (q (q (q (q (w 0x12f202ec0d700b9 0xc7c01b40bb8416 0xde00383170636 0xdc2d781d50bfd) (w 0xc6c18f801111aa 0x4aa008c007062e 0x13143bf40378382 0x292095c0690233)) (q (w 0x36c40740a58a06 0x13642c987c082e3 0x67a0e0c2570317 0xf4422441d58ac2) (w 0xb6017802c844f 0xea2017c15d1119 0xd441d442419032 0xde447a4261869a))) (q (q (w 0xb5e1d9845085ab 0xb5a16ec4191251 0x175c2cb42d787d2 0xc5418e83fa862f) (w 0x232c17d8008863f 0xcc605086908643 0xd02175c2eb12bd 0x79c045431d863a)) (q (w 0x5160a284568117 0x8aa0f3c79d0f29 0x33208dc1890236 0xa4c3f543418006) (w 0xd7e25f86d886a3 0x16b20d4c5710351 0x25e436043638e52 0x22e1a9808a86cb)))) (q (q (q (w 0xf0c1a9c5c90891 0xdce1ab83670d9a 0xdce1b989850541 0x1e321bdc9e90a01) (w 0xdcc1af437f8f2e 0xd241a2837e86e7 0xdce1b986d6868b 0x5cc1b9869f0541)) (q (w 0x1fc0e343738dae 0x194a0e3c20302ae 0xff420783a901e6 0xff451c83a886ff) (w 0x1b0441d80cc871f 0x182c2ea846b0312 0xc44013838f09de 0x1a7c34882e507ea))) (q (q (w 0x1a8c33c823d0d92 0x1b5c0b982fb0d9e 0x14144e0423d86e6 0x19d411e86db06e7) (w 0x261434f423d8d86 0xe3e15086d702e6 0x111a11ec6d7047a 0xebc1504395881e)) (q (w 0x1b5c0b9823d072f 0x1b5c1cb8172847b 0x1a7c43d8984872f 0xe5c36b817306ea) (w 0x19e436d839b8542 0xe6c36b439d8dae 0x5cc17d838e8737 0xdfc1b2438f8dae))))) (q (q (q (q (w 0x1e7427786d702e6 0x1b341c784cb0be6 0x1b6c1ce8397047a 0xa8211ec6d70736) (w 0x1b5c0b9823d131a 0x6e621081b882e7 0x8f61bc80c11285 0x110a0b9c17306bd)) (q (w 0x2c1a042a1881e 0x5ce0b986d68017 0xcbe265832f0bf9 0xafc160828f04a9) (w 0x7943f9424b8496 0x72626684fd0392 0xafa086c28d0219 0xdf407b4255851a))) (q (q (w 0x3de21083a30216 0x544102829d0edd 0xee01d833a8583 0x34e06980d91419) (w 0x1a5206cc4c50e75 0x442d94007800e 0x5fc17684648023 0xcee25f873c85db)) (q (w 0x7721a0c4bf0d79 0x9d411141dd80ea 0x5f4244427582fa 0x7ec3f084f086bf) (w 0xdfe260873886cb 0x1ab21c7c2450f81 0x31400843978982 0x1a43a5439b817e)))) (q (q (q (w 0xf84005439d8e76 0xe861bb838d0712 0x8de117820b046d 0xe9e11f88fb0a2d) (w 0xf061ec83e50bfd 0x1242095c4c10255 0xf9c38143cd8a0a 0xa9e28382a687a3)) (q (w 0x28ea052c41b0149 0xecc3dd43d787ca 0x72e26981ca87df 0x45a104c3b10411) (w 0x10c41a24117853a 0xd3e21b834e868b 0x146217ac47305e9 0xc942e1441782a2))) (q (q (w 0x73e14b81ce8833 0x420d3c1ab034d 0x8c39941ab8012 0x8c356429780d2) (w 0x62408644398d7a 0x114e1f4882c821b 0x11561bb83d9105d 0x14f42a385d104c9)) (q (w 0x38c203811a88b3 0x134c08a837a8237 0xcde19b8096822b 0xe21bdc3590b59) (w 0x145c28f845d934a 0x35433740018002 0x166c370851d0fea 0x132c2fe8547047e))))))) (q (q (q (q (q (q (w 0x80415b804e88c7 0x1fd42b986c500ae 0x73c3ff851b0a3a 0x1e743da82550dee) (w 0x37c06a859b0b06 0x17cc2fd824904a6 0x132c0b5832f0bfa 0xcbc06f8463051a)) (q (w 0x41a02bc22505a2 0x89a0b5c1010426 0x10141ff83130e1e 0x61c23541cf878e) (w 0x6440d741878926 0x95c1ea81e08403 0x72e28381ca83c3 0xbca109c51102f5))) (q (q (w 0x1e2c06e88910036 0x55416b401b8812 0x130439741558852 0x95634b8888844f) (w 0x5ca12fc25f02e5 0x109446a426d84da 0x30c45e42b78836 0xcbe247841485e7)) (q (w 0x13f21e3c1891375 0x10c4437441589a6 0x1d34095873c8837 0xc76215831c8853) (w 0x256a231c16911c1 0x16c362446b8f22 0x11be118817288db 0x8c4239c4c302e5)))) (q (q (q (w 0x13402283108463 0x3d40768010809b 0x11ee1d982ea88f3 0x1cc2244c4c10e65) (w 0x9c18d44918982 0x12564cb81c28637 0x1d0214bc2970e85 0x22441d342f785ee)) (q (w 0x73e0b581ce892f 0x221eac3d50381 0x1c4a1eec3ed07ba 0x88a1f6c63b018a) (w 0x25e2107c20f0186 0x340ca44a38f3a 0xf9c004800f0026 0x47409e400d87d6))) (q (q (w 0xf744fd82d8823b 0xd9c4bf8112832b 0x244ed411386da 0x4c00781aa8013) (w 0x2600780088357 0x6aa007c8db0885 0xfdc0d542d9877a 0xfc40d543dd87c6)) (q (w 0x9e41ca43df87be 0x6aa13cc40f0532 0xefc505436d86da 0x51413043959156) (w 0x10840dc833f068a 0x1ebc3e1800e828b 0x1a340a0823b0ae2 0x7bc0fb859b0aaa))))) (q (q (q (q (w 0x103c48c88ff0c22 0x5ca007c48f0526 0x22417341ef84d6 0x83414e88468113) (w 0xd343f941f784d6 0x21a2106c4310f1a 0xed40e483890856 0x8c3578375041a)) (q (w 0xd0435d86710a0a 0x1aea0e4c6bb0d7e 0x130435d420d897e 0x7260e486ad0477) (w 0x98635784bf0871 0x8ec35686bb075e 0x1ea423941c98392 0x9ae26084388477))) (q (q (w 0xe32149c4371191 0x3ac2c7429d8966 0xed41a040eb8752 0x82413789cc85cf) (w 0x21f41d783e70a12 0xe0435d84390d5e 0x1942104c20d0d7a 0x1aba1a0c46b0866)) (q (w 0x1aec10684390d3e 0xff407543458702 0xa8422182430ca2 0xd5c1b087b50c2e) (w 0x1ae426583530bf6 0x82435883af0392 0x1abc1da82fb0786 0xd141c086bb0872)))) (q (q (q (w 0x1a92075c20d0d7a 0xed407588d70682 0xdd435e81c9068a 0x83421c86af075e) (w 0x82435883810d76 0x267c3cf858e81d7 0x26720e4c3750716 0xb840e483890086)) (q (w 0xebc43d89cd1246 0x25fc358420986ea 0x1944352831108d6 0x8363ef88d70086) (w 0x72401388191399 0x17343cf820d0b1e 0xebc49183750746 0x7241c386908393))) (q (q (w 0xebc1ba83a3077a 0x8220e4c6bf0d3e 0x7261d781c91212 0x722104c4a30be5) (w 0x98434f82e705f6 0x3240b941c98702 0x53c098814c8193 0x1dc401187348263)) (q (w 0x1ce42ec826a841b 0x1a439980e309ae 0x9ae139817284c3 0x332111c22302e5) (w 0x3140b940cd842e 0x2fe05f8172818b 0x5ca061c0c302e5 0x32c0b9421d843a)))))) (q (q (q (q (q (w 0x87e10f81728197 0x5ca105c20b02e5 0x5fc0b9417d82fa 0x8ce10b823282ff) (w 0x5ca10dc21b02e5 0x98c0b9427384ee 0x9de3fd817284c7 0x5ca053c0a702e5)) (q (w 0x22840b942a1887a 0xd063d4817285cf 0x5ca1a2c8ed02e5 0x8840b943b58f96) (w 0xefe3d081728443 0x5ca1f1c83902e5 0x1dac0b943f191e6 0x10e6396817287ef))) (q (q (w 0x69a21ec9ef02e5 0x85c13d41a7842e 0x11ce10b89ec84f7 0x5ca20ec2170839) (w 0x85c51c413b8276 0x2ee05d81728947 0xaa16ac2d502e5 0xc1c0b9402b842e)) (q (w 0xbb61768172860f 0xea1afc35f02e5 0x9d40b9403b842e 0xe8610b83a084eb) (w 0x2a1cdc39b02e5 0x83c0b9400b842e 0x85e1798172841f 0x5ca179c3ed02e5)))) (q (q (q (w 0xfcc0d5417383ee 0x265423241f787c2 0x1ef40d3827687c3 0x11c188845f1382) (w 0xd9c0a2842101ee 0xec43d381b9069a 0xcfc0f280070a06 0x1844a340f78586)) (q (w 0x3dc23c803f02ca 0x7141a684a10f4e 0x7940dc814506ce 0xb0c21083b1067e) (w 0x24542818007073a 0x90c39241458efe 0x62437741a780be 0x59430188430373))) (q (q (w 0x1de431581fd0e0e 0xc4402881a7058a 0x13e427e834d0502 0x44c25981ab08ae) (w 0x280c22a800712e2 0x1aec3b1892507d2 0x11ec17283b30fde 0x1440ee862a8487)) (q (w 0x67c081817d0276 0x11942af8175098e 0x7ec3e0847d0b2a 0x141c38381c104ae) (w 0x191c35d8243089a 0xfa425b81130ef2 0x24943f789710786 0x514003845505ca))))) (q (q (q (q (w 0x1aea09dc47b0766 0xd9c1b641458f82 0x7764f184168383 0x1cec1e083ad0335) (w 0x66e18c8315098a 0x90e263820b045d 0x38c0c4857b0455 0x19a406e80fe858b)) (q (w 0x4ec15a85410152 0x1fac15f87810b2a 0x90c140846f0e0e 0x1d8c3a582c50dde) (w 0x131439d86bb03fa 0x12842ff413b898e 0x10c315813b0336 0xb541888051034e))) (q (q (w 0x704172804d098e 0x131439d83b308aa 0xe3419c81468337 0x1c940bf80cb0062) (w 0x71c12f403185aa 0xd5c1b089f6828f 0x71c160862a838f 0x71e0a9869906c2)) (q (w 0x84a121c2a90f01 0x88c054810101ae 0x151c391819902ea 0x23ec11f81fb0aca) (w 0x9440d1820b03a6 0x7c415f82450492 0x1db43bc81fb0f82 0x1c1c377813f09d6)))) (q (q (q (w 0x1d2a109c5470b36 0x10c49142c58d22 0x1c9417f83198622 0x1dfc26380c3077e) (w 0x1d2c1d7887d065a 0x23944ad436d870e 0xd1c18880db00a2 0x17fc19087810cd2)) (q (w 0xe1c1b6841b085a 0x1d2c1d786990152 0x17fa162c2c5077a 0x20aa1b6c3bd065a) (w 0xebc43d4387905a 0x9ec4a4438d86ea 0x113c30284850bfe 0x140c2bb893f014a))) (q (q (w 0x1e3c2a0849684f7 0x23621d6c5910b2a 0x1e742e8853b132e 0x7c429e854708b2) (w 0x2ac13f43bd83d6 0x139c13e857084ff 0xe415f82450492 0xf0c3bc81fb0f82)) (q (w 0x1dfc26681f10886 0x17ac2e8878111ce 0xe9c2a18547077a 0x9fc391876d075a) (w 0x265c1e4837a84fb 0x84c2e88443088e 0xa142b586690512 0x7ec3e082bf0492)))))))) (q (q (q (q (q (q (q (w 0x7c415d87230eda 0x191a109c27d0ef2 0x128213fc72508a6 0xf941ec80130662) (w 0x11c18d40138d3e 0xdd417287ef0622 0x6ac0e08321083e 0xf941ec83b1000e)) (q (w 0x1cfa009c0130d3e 0x161c2f0431b84c2 0x1dfc0fe84808643 0x1d2c3b186ef0c56) (w 0xcb41fd43318eda 0x101c22284ac86f7 0xda443c43ad891e 0xbde1f382f6877b))) (q (q (w 0x261bc83770011 0x13ea025c04b0285 0x273c3344143855a 0xf66064864686ef) (w 0xef21f2c0c112e1 0x11bc37743ed80be 0x4418783e487f7 0x206a20dc06100be)) (q (w 0x1a443a580dd119e 0x107e1f487590786 0x107c05483950d75 0x1de41e183e90eb2) (w 0x126220fc62b00a2 0x20dc3b1442d86c2 0xb5c3c483fd0f02 0x1e7421687590766)))) (q (q (q (w 0x1de405480ff0a7a 0x1d2c06e862b00a2 0x111620d841f0d3e 0x1114226c30f0721) (w 0x19a420d82e5083e 0x1116216874a883f 0x127a20fc30d083d 0xd5409881e50552)) (q (w 0x1d641b088ea88a7 0x1de422983fd084e 0x1c9417e80850152 0x10c18680c1018e) (w 0x14406080c70e4a 0x30620f841b0c56 0xd843c084070f5d 0x1d6424682810552))) (q (q (w 0x1de416b8355029a 0xcbe197876288a7 0x27cc3ac878106c2 0x7f422983fd084e) (w 0x21417e80430d76 0xcba042c3150ef2 0x1de41b086bb03fa 0x27cc3ac8781065f)) (q (w 0xc5431583fd084e 0x1e04203832e884f 0xcbe348874b0c56 0x14e404680771061) (w 0x11f41f040778a8e 0x17bc50584af0786 0x1aec0fe80770ba2 0xcbc15480630052))))) (q (q (q (q (w 0x109c16b875906c2 0x1443bc82e5010a 0x1d2c20f841b0c56 0x1de18680c10d22) (w 0x1dc0fb82e50899 0x12bc3fe88aa810b 0x1e02060c1fd06c2 0xb5c3c483fd04d2)) (q (w 0xec23e80c10eb2 0xb94186830f0ec6 0x18ac3bc81fd0152 0x1dc0fb86bb0836) (w 0xe82060c0850192 0xb9406081ab061e 0x21406387250192 0x30603b81f7047a))) (q (q (w 0x1e040ce89670371 0x150c2ae86690a26 0x1d644558361085a 0x12e425b882f0ec6) (w 0x10c02281fd0182 0x2a406387250d76 0x1a7c11e874b010a 0x106c315807703ee)) (q (w 0x1e0203bc0510ef2 0xeb448d828110a2 0x7ec315836101fa 0xc1435d8763034e) (w 0xfd43ac850f061a 0xe4414e83c307d2 0x1a443a5830f07ca 0xb9438380ef0192)))) (q (q (q (w 0x102447440858ef2 0x144348874b01ba 0x18ac3bc83610cd2 0x54c0b0875902ba) (w 0x1112060c08500ee 0x30405481370d3e 0x5743ac86690c56 0x21403b816102a6)) (q (w 0x90c0a440778ef2 0x15ba042c3fd080e 0x5e4460821903da 0xd641e4851f0b4a) (w 0x23ac2218039004a 0x1c8c0318157010a 0x14f43c787dd0eda 0x1d8c2a385d1025a))) (q (q (w 0x2cc02881070a7e 0x28c4ab86690d76 0x2c06684a3013a 0x41c29e878f004e) (w 0x1dc32380b300a2 0x9543c040858ef2 0xf0c22183fd080e 0x30600383791286)) (q (w 0xf2420285df095d 0xd84505880b03fa 0x31c400862a818f 0x21407581770182) (w 0x150c2f587dd0e46 0x1dfc2a385d1025a 0x144083853f098e 0x1de403b86470166)))))) (q (q (q (q (q (w 0x1c1c1288144810b 0x41c2a28599010a 0x1dc32380510166 0x48c50540858ef2) (w 0x1ed445580c1811e 0x165c2cc85410a6e 0x31e1b081fb0b2a 0x49409088af1415)) (q (w 0x14dc04740fd86c2 0x41c1ca8543024e 0xd84063816d01fa 0x4b400040c783f6) (w 0x158c07087b501fb 0xca40cf81d50162 0x1c8c1c0820f02ea 0x27438381fb0eda))) (q (q (w 0x41c47d80fc8243 0x16642a087b5047e 0x48412287c10b2a 0x18402f8725013a) (w 0x1c1c35d80c70c56 0x1443b687230702 0x2143bc80770c8e 0x80c03f8336813b)) (q (w 0x31e0ab825f028e 0x31c10781750069 0xc2c1e1881b0cd2 0xde416a80631286) (w 0x1dc1728007000a 0x1e3c019809d010a 0x23ec2a185130a7a 0xd840fe80c0806b)))) (q (q (q (w 0xd400880610c56 0xcc47d85430a6e 0x1c8c1c0812d0002 0x2143bc80510eda) (w 0x191c05880ab0152 0x25943c0403580ee 0x41407183fa80c7 0x14401a85d10a8e)) (q (w 0x1d8a01ac09d010a 0x14f429286ef037e 0x11bc0288035020e 0x274075809d010a) (w 0x25542c582b8806b 0x1a7c17282d50142 0x1d2c34883af06ea 0xb143774085806a))) (q (q (w 0x21400888d7008e 0x1a7c1ba83af004e 0xd601a874b0d22 0x38c0c488bf01fd) (w 0xf9c09d877e808f 0x1d6400980510ef2 0xad43344085806a 0x3fc42980dd0f02)) (q (w 0x16542cb85410bd6 0xa04232895908fa 0x20bc25b822f043e 0x82c2378707010a) (w 0x18ac0fe80470dde 0x17c02180450ec6 0x9c06686bb0022 0x1443bc82e50152))))) (q (q (q (q (w 0x1d64009874b00ee 0x131c1114027806a 0x42023c46512ea 0xc1402380290336) (w 0x1fbc3bf84bb096e 0xb9401382eb121a 0xd43ac83b30ef2 0xde449d82b8804f)) (q (w 0xecc172802705aa 0x2013c0350eb2 0x8fc09680298156 0x14b429e85c70f26) (w 0x11e16283a2806b 0x1a441df80c30021 0xf0417e803080ef 0x11540e0831107ce))) (q (q (w 0xc61d9802705ca 0x141c0b183310f01 0xecc39183d708a2 0x174402740858026) (w 0x4b422e404f8b32 0x11bc0d6850c813b 0xd2c1a68a2b0dde 0x260c04840a185e2)) (q (w 0xa7c16682cb0a02 0x18a048c50b0a1e 0xdb403a809111ee 0x40c315836903ee) (w 0x17442e385650f3a 0xf0c1ab832d0892 0x1d63bc87590ec6 0xab42c881e70f01)))) (q (q (q (w 0x101c47e40918502 0x3061de87248163 0x1bba063c3790706 0x31c05d80eb837e) (w 0x160c2b281030c56 0x2ee1e184430ba2 0x21c27f80a106a9 0x19a41578439093a)) (q (w 0x1de405d83fd0812 0x21c33440a18eb2 0x21e1fe840906aa 0x20c1aa843706ed) (w 0x17442b281030c56 0xc0c24e80870886 0x1e04050829d100e 0x1de41e187590162))) (q (q (w 0xc2414e80748107 0x1d2c01382e5000e 0x20c18f40758d22 0x63407180348107) (w 0x1db439186ef0312 0x2ac0b540358d76 0x26941898541074e 0x18041ac859507fe)) (q (w 0x95c0f0860708fe 0x11bc38381fb07aa 0x20c0fb8647006a 0x1c1c0877f00ea) (w 0x9c3b6872305ca 0x5d43b186bb0786 0x1d6422d817d02fe 0x1a443a587790062))))))) (q (q (q (q (q (q (w 0x31c0b34075843e 0x278c26683070526 0x101c3348781055e 0xfd42c587590812) (w 0x15944d6856a8107 0x18042e8824904a6 0x7ec041844304fa 0x191c01a846f0e0e)) (q (w 0x1a443a5807507ea 0x5fc0be845b043e 0xb94003838102ea 0xf0c013876d0ef2) (w 0x1d8c35d80310eb2 0x32c1c280c080eb 0x137c2c58223041e 0xf541ec82228107))) (q (q (w 0x18ac041877f12ea 0x1de423e83351026 0xff430040838786 0x191c18f825711ee) (w 0x2863bf87590786 0x98c135849d0285 0x28406481f705ce 0xf0c28780b10f02)) (q (w 0x1c1c0fd87590ec6 0x1e02050c7790d76 0x18040438407093a 0x91413b83030612) (w 0x7ec1e182e70fde 0x2842c584b70ef2 0x1c1c041885f08ca 0x9c3ac86bb0416)))) (q (q (q (w 0xc403a846f05ca 0xef43154087800e 0x30c1c283950e4a 0x162c04380a90196) (w 0x1c1c041885f0142 0xb94003820b08de 0x1d435d83c3004e 0x20e3bc80310eb2)) (q (w 0xdc01789d30c55 0x160424583390a8a 0x88c25c822b08ca 0x7bc49381f707e6) (w 0x46c32387810192 0x8d401a818901c6 0xb941c080830dde 0xc43ac80270ef2))) (q (q (w 0xbe03a87630d76 0xbfc46b80470ddd 0x1d2c1ba83af00ee 0x104c0d1402f805e) (w 0x12a4429849308ea 0x1dfc12482d308fa 0xafc0f887c1025a 0x17ac2cc85d10c0e)) (q (w 0x150c2a285470f1e 0x10fc3b687230a7a 0xc63bc870703f6 0x1f040bd82490af1) (w 0x7ec2cc856303e2 0xdc3da809c806f 0x35c1d3851d0ab2 0xc411f810102d6))))) (q (q (q (q (w 0x89423786bb0e0e 0x1c940198763006a 0x32c061821d0c8e 0x1c8c1c080a90192) (w 0xbc34f874b0eda 0xe9c22e40378ef2 0x4b411f80d708ee 0x11c0148100808f)) (q (w 0xa611f88fb025a 0xb4c023c4610445 0x181c3e0877f048a 0x12ec21f85d10b36) (w 0x7ec01780371286 0x1d63bc846f0e0e 0x15140188599071d 0x11bc38380750052))) (q (q (w 0x1c8c1c08035044a 0xbc34f874b0eda 0xc635d87790ec6 0x3444f189e70731) (w 0x5fc0cc8183046e 0xa04122822302ea 0x8d40fd82bf0f82 0x14f43c786bb0e0e)) (q (w 0x15142cc85430a26 0xd423780ea806b 0x1aec3b1853d0a4a 0x19a424e8438806b) (w 0xff420480090a02 0x57409e852700e2 0x5f43c0862b053e 0x38c08d818913a6)))) (q (q (q (w 0x11bc0f786ef0446 0x1d632384bb0966 0xff420481dd0cd1 0x1dfc497824a8107) (w 0x278c230866909ce 0x265c1408183046e 0x15942e382bf0332 0xe642e0878f0b36)) (q (w 0x1eac407862b0106 0x8d4259876d0e46 0xd403a870703f6 0x1d2c3b180310c8e) (w 0x1de435d80070d3e 0x88c0bf817d02ea 0xbc01b89430976 0x8bc42382008107))) (q (q (w 0x34406e86690556 0x5fc0be87250106 0x8d41bc84b30446 0x12ec323803500ea) (w 0x250c35d87630062 0xbc34f874b006e 0x2041c0070ef2 0x73c22080211122)) (q (w 0x1ed44d4818b0646 0x25d43c7855f0bd6 0x16542cb859908fa 0x1f04232877f0b22) (w 0x20c122821b04e6 0x23ec03a870703f6 0x1d8c0188647006a 0x1db439180070702)))))) (q (q (q (q (q (w 0x26543bc869f0e96 0xdc4a184bb05ca 0x16fa000c6bb005e 0x1bbc04280e30312) (w 0x12a018c76308de 0x8d40fd86070122 0x12143bf80310e0e 0x119435d800906be)) (q (w 0xfc417e87630c8e 0x12dc064821f05e2 0x20bc49283110976 0x1d641d984550382) (w 0xbc34f874b0002 0x9c3bc82e5000e 0xec24282b88003 0x165c4e58780805f))) (q (q (w 0x7ec15c814504f6 0x11f4166870704a2 0x1144227802d08ca 0xd2c1c3801104fe) (w 0xde4017800905fa 0x1de44178925096e 0x1aec3b183110002 0x1d6422a81c10766)) (q (w 0xae2004c2e5004e 0x43ac800907ce 0x5ac47d80e48013 0x6e209801a805b) (w 0x1e02017c2b90001 0x1e7412d86430eee 0x14f40f681f30e0e 0x8b441488c10652)))) (q (q (q (w 0xfd435d805902f2 0x2dc26b876d023e 0xc601780010ef2 0x7b42e885710071) (w 0x23042a38259049a 0x1640bc823f045a 0x2dc3b687230d76 0x400480310c8e)) (q (w 0x14143d840318ef2 0xd63c084cd0cd2 0x1e4c2a28547009d 0x4a400f8218806f) (w 0x153a00fc54b0fba 0x14fc083801d0032 0x260c0a78109003e 0x1bbc4f18827056a))) (q (q (w 0x1c8c3838251006e 0x1de405b80170eda 0x10141fe8001006a 0x1334204866907fe) (w 0x2401884070f02 0x249c1194019805e 0x101c3c080190c8e 0x4004802f0062)) (q (w 0x259c25d8942803b 0x8444c181910262 0x1c4f18827056a 0xfd411e8725099a) (w 0x64323801d005e 0x102420386690f02 0x5c004803107fa 0xbec25182408033))))) (q (q (q (q (w 0x1a7c1d7858b07ea 0x5c00c874b0d22 0xbc000802705ca 0x12b43fe80fe8033) (w 0x123c02d81fd01a2 0x1d8c35d862b0752 0xc441ab8369068e 0x162c1c682fb0f02)) (q (w 0x1a4434f83af0152 0xbc013877905ca 0x3e409f8034803b 0x1e0400e802f007e) (w 0xc60778000803f 0x14f43c78987003e 0x743a580090202 0x26440e1401f81a2))) (q (q (w 0x171c29089970c1e 0x123c2dc83990fda 0x120a01bc7ab080e 0x7ec2f084a9049e) (w 0x265c35d802d0f82 0x1de400484d70e46 0xbc000801d0e96 0x179c2e3853d0b22)) (q (w 0x1e0449380308077 0x1d2c3b180d1006e 0x1db400484d7003a 0x191c1c087790e46) (w 0xbc000801f0166 0x13e1b481aa803f 0x7a43158485025d 0xaf415f86930f0a)))) (q (q (q (w 0x8f400087070ef2 0x12aa03ac02f07ea 0x7fc0298a0b0772 0x54401d862b06c2) (w 0x2b42808a07091a 0x1c8c3d58101020a 0x1d8c3bc80090032 0x14f400f801d0e96)) (q (w 0x438385e70b8e 0x205426680750502 0x18aa029c591005e 0x7340a8824702da) (w 0x14743778211140e 0x14c07080d701c6 0x1c26680750502 0x1de400c876d0e46))) (q (q (w 0x164400f801d0e96 0x20541fa80010e0e 0x105c3154053805e 0x27e440586ef034a) (w 0x1e04286840708ce 0x2421f800700a6 0x743a587630ef2 0xfd438385c7003e)) (q (w 0x1fe40a04053805e 0x170401d8555091a 0x1e0400d83bb099a 0x3c3d589970832) (w 0x374204881b1242 0xe0408f80530cd2 0x2426b876d0e46 0x1d2c01787630ef2))))))))) (q (q (q (q (q (q (q (q (w 0x1c1c2e3853d003a 0x5b4070805c801f 0x94408081070f82 0x1c1c00786470166) (w 0x1d2c00c80010e46 0x14f42c88779003a 0xee5088038801f 0x1bbc01f8781080e)) (q (w 0x1db439180b300de 0x1d2c00c802f0002 0x14f43bc8009003a 0x19a2029c00f0b8e) (w 0x4406e807d038e 0xedc0d586b7006e 0xd6420c82e302ba 0x110c40584470c56))) (q (q (w 0x249c1388781080e 0x14c32383f5047a 0x1c8c1c085c7001e 0x2426b80270eda) (w 0x1d2c01787630ef2 0x18a007c01f003a 0x7e3ce8779124e 0x38c377803f00c5)) (q (w 0x1e64204803480a7 0x20d43c0803f0dde 0x2400f864700a6 0xbc00087630ef2) (w 0x3c3ce801d0e96 0x11cc3cd400f8062 0x14141e6842f07be 0x20dc3c0401f924e)))) (q (q (q (w 0xd63ce83fd0ef2 0x1bbc00f89d70cd1 0xe42e8854700de 0xc401a89270c8e) (w 0x1e3c01288910a3e 0x2400c876d0e46 0xbc00087630ef2 0x3c1fe801d0e96)) (q (w 0x191c059803a803f 0x43b68723124e 0x171c29e8019005e 0x743a58779003e) (w 0x96004800f07fa 0x285414280ad0a2d 0x93c17189f30cd2 0x84c3e082bf0c8e))) (q (q (w 0x1db439188fb03f6 0x1c1c1fe880b0c56 0x70c1db81aa8063 0x135c1c0811f05c6) (w 0x9401886ba806b 0x164401780010032 0x1d2c00f85c70a7a 0x243bc800f003a)) (q (w 0x214c28685a28033 0x7a406881c70056 0x226c01b80810126 0x191c11e803502a2) (w 0x10ec35d802d0072 0xd5c1ac80190f02 0x202c22383c30c56 0x171c2f38443132e))))) (q (q (q (q (w 0x3c1fe801f0a7a 0x135c00e874b0ec6 0x4004843f005e 0x1de4391876d004e) (w 0x1aea004c2e50702 0x3e35d83970392 0x6603680c50279 0x88a00ec35d1125)) (q (w 0x3b41d5401f82fe 0x13440b9402586fa 0x361ed800c804f 0x121c0be885f09c5) (w 0xae1368007054a 0x4c39f84c10f01 0x1e02016c22501ee 0x1d3c034873f0046))) (q (q (w 0x22416d402f805a 0x11ec1f7800b06f2 0x29415385ff0656 0xecc493834110b6) (w 0xe7434c83e70aee 0x89a005c4cd0a12 0x8ea018c38100d2 0xe7a01ac22707ce)) (q (w 0x15fc2fe848d0b06 0x109400781890996 0x1ccc071850907a2 0x2c01a80310046) (w 0x2c11d802d005e 0xe8a005c02d005e 0x138c27484b30896 0xec4137829a805b)))) (q (q (q (w 0x14158402f8a12 0x19c1be816e800b 0xd9c250815b000a 0x14241128485005e) (w 0x161d8800b09d6 0xbec0e282c90059 0xb600283b10a12 0xbc1f581f90bd1)) (q (w 0x14241d88005005a 0x89a002c00b09d6 0xe74002800b04c2 0x9b40c04005800a) (w 0x141d983e70a12 0xecc22a841c8017 0x28040dd80cc805b 0x12cc1bc8113146a))) (q (q (w 0x20bc22a8925005a 0xf9c1d9800b000e 0x283a002c509000a 0x1b8a005c0f50322) (w 0xcec39d402d8982 0x1405a86e4805f 0xd6113874a8063 0x9b41a08335113d)) (q (w 0x1cc4204865c806f 0xee19382f48073 0x14e08880bf0271 0x14043e6848d13e9) (w 0x17ac22183fd0806 0x17e41ac835d0f6a 0x17626583530bf6 0x18e372802305dd)))))) (q (q (q (q (q (w 0x19e21584310355 0x45a034c12b0419 0xd14179406d842a 0x1d621082b680df) (w 0x982040c2f90329 0x140c21e40838046 0x21e2178114810b 0x7ec4d987c71271)) (q (w 0x108c32e40898516 0x1ec0c940918e5e 0x26c02080968127 0xf740ef89f88083) (w 0x9c44108a19059e 0x36c3268228812f 0x2d4371409b8532 0x24a04ec6f9000a))) (q (q (w 0xad4503409380fe 0x3cc0af40a1886a 0x88a056c435056a 0x1f40d540b18976) (w 0x106020809900e2 0x2752038c3590819 0xc9400d407d85d2 0x17f42a389211036)) (q (w 0x17ec3da85f30f1e 0x2ce26683b48133 0x3c407d80b10755 0xa2411440b185fe) (w 0x15607180e700aa 0xdcc18e8a290355 0x6a05ac0070a0a 0x1cd432e8039132e)))) (q (q (q (w 0x24c024401b8e62 0x2841a7814d144e 0x8ba01cc2b501e6 0x12602585011222) (w 0x12e0b1820506d5 0x972049c2e30355 0x2860de84830642 0x28205bc5dd0905)) (q (w 0x123425684a9064e 0xafc14082390a02 0xd8a050c1fb0f82 0x1c634180710caa) (w 0xa0411c828f00b9 0x132c2fe859b057e 0x31442b822280bb 0x2ce28180b28177))) (q (q (w 0x1860bf806100f9 0x17a40e0807508ad 0x28203ac503014a 0x133408f82e300ce) (w 0x174092866e80cf 0x17f42cd82bf01a6 0x5d4058405d8996 0x7340e981930332)) (q (w 0x197447181a30266 0x18ec11f81f100ba 0x91411c862100ce 0x82c0e882bf1312) (w 0x15943da85eb0986 0x17ec2fc859b0a8e 0x1cd427584cb0bfa 0x7ec39886e30e1a))))) (q (q (q (q (w 0x1cf4266800f0e72 0x1bc00f40678982 0x7e10580f508f2 0x25a033c4bf00cd) (w 0x141400389a102ba 0x19c11886f880df 0x1f62033c4c10dc6 0x1f604e82c303f6)) (q (w 0x1aa04bc2bb01dd 0x1284310810b0102 0x67402d83b10936 0x7c210822f0306) (w 0x1f0415f82450502 0x181c31d80970416 0x1f439e856503f6 0x19c26585fd0b36))) (q (q (w 0x130400787390dc6 0x203c0258620803f 0x34407a84790116 0x2b40af84ff09aa) (w 0x141c41f81cb0546 0x17f42a3801f0df2 0x130437180070996 0x7e0338421001e)) (q (w 0x25dc0de835d05e9 0xa24280848d0952 0xafc47182810506 0x17e42cd85eb1272) (w 0x13343f184cb0bfa 0x1cc400f84eb0e7a 0x3c260873903f6 0xa04037404b897e)))) (q (q (q (w 0x9b405a4067912e 0x151c0b8862100ce 0x132c33785fd0b06 0x7c43a865d01b6) (w 0x130402586f9001e 0x174c3de404b9092 0x79439982770312 0xcfc16181fb091a)) (q (w 0x1c39e8503013a 0x3c00f84c10e72 0x7e25f84c30096 0x7642c280b70951) (w 0x12e11c887104ba 0x6c421c83710125 0x6c0a880870096 0xa042f9878f000e))) (q (q (w 0x2624310859b057e 0x1cd438680290c76 0xd742fe85470e5e 0x130c3f182450e42) (w 0x17ec3da873d099a 0x7c26585f90bd6 0x1cc439c800f03f6 0x6e26087330982)) (q (w 0xf3401b82d90681 0x130c00d86f9007e 0xfe2014c4c10e7a 0xaa41508a05082a) (w 0xd041e1881b0cba 0x6c37c8505006e 0xa437189d30c42 0x1cc439780070e7a))))))) (q (q (q (q (q (q (w 0x1ed42fe85470986 0x130400f84cb0bf6 0x3200dc4bf001e 0x91414087c51432) (w 0x17f42cd87c1057e 0x2740fd85030996 0x130439c801b0e7a 0x1da006c4bf001e)) (q (w 0xdd41d789610986 0xc64008401b801a 0xb54064837b0f9e 0x21f4170838b0712) (w 0xdd426183af077e 0x10ac0d58421001a 0x6e003801b0862 0x1324004c0090e75))) (q (q (w 0xa621a8038803f 0x151c01bc7b500e1 0x4201cc6110c1e 0x36c2de403f80da) (w 0x128416e81aa8097 0x1c0d740678762 0x1b600382a480d7 0x9da037c0070559)) (q (w 0x1c1024071800e 0x206003808480fb 0x1a5a042c0070421 0x1c1604087800e) (w 0x1e00387ce8117 0x1ca049c1c102a9 0x1172039c485090e 0x38406b84770a2e)))) (q (q (q (w 0x28bc4294097825a 0xf60fd848f007a 0x2864db83ed0355 0x7a052c4950885) (w 0x6cc4fa401f8986 0x2c614b8764815b 0x2de32480230c79 0x1cf205fc0310df5)) (q (w 0x2fc3a6409d813a 0x1e0c00d874c817f 0x1d0400d875c8183 0x18e03186f08037) (w 0x1cc205fc0bf0e81 0x7d4049409d813a 0x13e1b7804e8127 0x16c0fe8361011d))) (q (q (w 0x1a603487448187 0x221c008805f0081 0x17e006873e8083 0x19a020c04f0081) (w 0x123c4cc404f81e6 0x7c139895080cf 0x192402b86f0818f 0x1dc1d780c911ae)) (q (w 0xdd406087710d22 0x1dea02bc01f0e9a 0x101c05884cb08e2 0x8d2066c0570726) (w 0x35e15d80d3844a 0x664074818307ed 0x7c335817502fe 0x2dc02c809681c3))))) (q (q (q (q (w 0x2a4064866f0d8a 0x7ec12280e10446 0x15943da800f03a2 0x132c2fe85fb0132) (w 0x35c031820b0162 0x15c1c980cd0ef6 0x15e00f87710e4e 0x15c3ad80130e99)) (q (w 0x123c10484ca812f 0x25c1c9877b0162 0x19ac04980b68133 0x151c3c7890500aa) (w 0x17f42f9859b0b06 0x1d6c3b887270996 0x1dec05887830726 0x25c1c980570132))) (q (q (w 0x12b41a1803c80ab 0x7ec429848f037a 0x13410b8222807b 0x34406e83f701c2) (w 0x24e00f82e50416 0x41402888670621 0x1f04122803d0126 0xecc3bd81c103f6)) (q (w 0x17ac00782e508aa 0x15943c787e50f3a 0x17cc2fc859b0a8e 0x18c05884cb0bfa) (w 0x1d6c04b839300aa 0x1dea01ec72700ae 0x3c060876500ce 0x7c01e87090ee6)))) (q (q (q (w 0x11bc1e386f080a3 0x1c2400784cb0be6 0xf41c980b1003e 0x237c234403d80a2) (w 0x182c2c185d50452 0xaec11a40518c22 0x10cc455861480ab 0xebc05483df0142)) (q (w 0x21f434f82e500ee 0x40202bc01f0d22 0x1a4402b80a901b6 0x1764231840080af) (w 0x15a033c22505a2 0x15e26585fd0a8e 0x2a4050846d0c49 0x21f41728077075e))) (q (q (w 0x4e00f80130d22 0x15e00780570079 0x4c37683950c35 0x2a41e188d70142) (w 0x1a7c1728077075e 0x7c1ba869110fa 0xd7405682f48027 0x25dc0f581d110a6)) (q (w 0x17f42cd81fb114e 0x17e42f585f30f3a 0x4a03bc48f0996 0x4e007803d00ae) (w 0x56202bc46f02b1 0x8c3a48381100a 0x12ec05d80728127 0x250c09e80c70082)))))) (q (q (q (q (q (w 0x54c48e86870596 0xfd406483e3047a 0x1ce00f826d05ca 0x4b411f80670161) (w 0x197c04980730c7a 0x151c2cd806908d6 0x17ec3da85f30bfa 0x4c00787490996)) (q (w 0x15a033c03d0046 0x1d241c080b100ee 0xf40118013001e 0x19c0314073803e) (w 0xf7a033c01300e6 0x14141a080871432 0x8c033874f01a6 0x1ce00f8013007a))) (q (q (w 0x82c0648047018d 0x61c0d14047803e 0x18f40f8823f00ba 0xafc1228239008e) (w 0x166c38881fb03a2 0x17cc3f285fd0a8e 0x8c3a784cd0996 0x1cc03180b100ae)) (q (w 0x3c1c0874900ce 0x4c034803d0046 0xc40694047803e 0xf401180470e82) (w 0x32449240578026 0x10c43b405d803e 0x188c2cd831112b2 0x235405085ef05fa)))) (q (q (q (w 0x11f4242804d10a6 0xb5406582210022 0xecc492882f0382 0x1d240fd82e508aa) (w 0x592021c01f0416 0x121404080750142 0x32c110874f0022 0x2494417804305aa)) (q (w 0x2c402e82e50766 0xbdc018805700c6 0x4c0238741017e 0x7c01e8023001e) (w 0x11ba009c01f0002 0x12fc0094023803e 0x2124000c01f0002 0xc600080d88027))) (q (q (w 0x100420584410369 0x52c007403d891e 0x4006873f0e72 0x10e000802d0982) (w 0x5a445688e106b5 0x11e40e880f1156 0x22ac4078021013d 0x102010c01f03fa)) (q (w 0x54c3eb80f10116 0x1044052404d80f6 0x1cbc071840704ca 0x188400c8011009a) (w 0x151c39a881d0042 0x17cc3c785fd0aca 0x1ce426585fb0f6a 0x54c029811f09ae))))) (q (q (q (q (w 0x3439f846b0cba 0x4c007801f04da 0x661e180010df2 0xf241e9803d0e65) (w 0x17cc39f80190c76 0x1ce426585f90bd6 0x34021801309ae 0x9a00cc2d10002)) (q (w 0x29c0204021803e 0xc6a013c01f0fae 0x1f4013403d801a 0x19ba013c1570042) (w 0x23840b485170156 0x4b411f881d0886 0xf439780270c76 0x4c00c8a0b0c42))) (q (q (w 0x17f42fd85470f6a 0x11ac32e800f0996 0x1cfc39a87390df2 0x10c000800d05a2) (w 0xf1405e80468027 0x130400940198796 0x1de4009c001005a 0x103c01c8786805b)) (q (w 0x1e40eb89de807b 0x19408e839b0066 0x14dc299808f011a 0x150c20585690f3a) (w 0xf0c1e283cb0a7a 0xd841ca88ab1436 0x9c315805b03fa 0x19a43eb80a70042)))) (q (q (q (w 0x1db4000873b007a 0x154a019c01f04e6 0x1c3c14a8549021e 0x9e4207803910ca) (w 0x6201cc0db0532 0x14d429b85410b96 0xf0c08e80650186 0x6140bd81968033)) (q (w 0x237419e80790342 0x1942ac8533023a 0x23c04680150a2a 0x151c2b28539103a) (w 0xd8400c8a0b0ba2 0x9c315805b03fa 0x19a43eb80a70042 0x2a405c80af0072))) (q (q (w 0x9cc02a87070066 0xb44095877f0e96 0x1bbc3b680010e76 0x47c009800f005a) (w 0x560098031003e 0x8d200cc0890ec5 0x1dfc3a58273016a 0x1e04000873b0256)) (q (w 0x5600f8013002a 0x52010c545006d 0x4c000873b098a 0x9b405a874a802b) (w 0x1e04383812b0efe 0x1cec01e8019098a 0x6600f876d0002 0x24041d283030755)))))))) (q (q (q (q (q (q (w 0x123c0c4826701a2 0x171a013c4bb0ec6 0x168409682df146e 0x37c0b4851511c2) (w 0x1eb4133840b01aa 0x5c3b1848f0312 0x439d83cf0eda 0x121c199802a802f)) (q (w 0x9b4000806d058e 0xff447e402b803e 0x28c01581490ec6 0x3ec00b889d0022) (w 0x9b421f80270446 0x1e041ca862b02ae 0x64334874b10ea 0x1cec4f28647079e))) (q (q (w 0x1aa00bc01f0002 0x53403f807b007e 0x1d8c24787ad07fa 0x5f40bf806d113a) (w 0x21d40ab8781002e 0x4ac3bf874b046a 0x6433483950c56 0x544f28647079e)) (q (w 0xb400780010e76 0x7c00982d10dde 0x4c000873b098a 0x5600f80608027) (w 0x82a00bc01f0445 0x7c0bd4019803e 0xae00f817e804f 0x29a016c01f00e1)))) (q (q (q (w 0x7c4384031803e 0xde00f80808067 0x9d201cc01f05d9 0x7c062403d803e) (w 0x7e00f80b2807f 0x1d6400980010921 0x130404e40418026 0x1de4000837e8087)) (q (w 0x25740488050808f 0xe4c247809b0982 0x10c1d88489051a 0x4c00080470082) (w 0x11c08687628087 0x1c1a023c043001e 0x10c023877f000a 0x36425f80058082))) (q (q (w 0xcea002c0050002 0x1304000872f0106 0xe742144041800a 0x240008005098a) (w 0x401a40058082 0xd602f873a8013 0xd200dc01b0eb1 0x130401a4041898a)) (q (w 0x102021c0050002 0x1e0400f877f0002 0x4c02180050036 0xa040258668803f) (w 0x46428186c7006e 0x1401a89e50f02 0x1e04210801f0002 0x4c00d80430e96))))) (q (q (q (q (w 0x401a812b000a 0x343ac4005800a 0x76c371400d8eba 0xd42002c0050002) (w 0x439c401383f6 0x214c056803a8037 0x1f040f588a7095a 0x17e42cd879d0bd6)) (q (w 0x3c0fd85fd0be6 0x1cec01a84cb091e 0x6e00087330036 0x6c26b8001005d) (w 0x1aa00fc4c10037 0xc4008800b119a 0x7c3bc400b8032 0x12dc01c80068023))) (q (q (w 0xe941d4899b090a 0x1407983b1009e 0x123c1b240078846 0x18aa017c00f0ec6) (w 0x2c340803f002a 0xcc0d881bd036e 0x143bf8225031e 0x1eb2005c11f001e)) (q (w 0xf3c3ff891b003a 0x8940c7800b0c8e 0x23fc33487230036 0x123c00781fb0eb2) (w 0xa4414080050ec6 0x4400f802f050e 0x5624783168017 0x543e082450015)))) (q (q (q (w 0xbc14088c50306 0x1d6447f86690032 0x1d8c247800f03f6 0x2e008801f000a) (w 0x2c00980070cd1 0x4400f87630efe 0x17440d44007801e 0x191c2a383cf03e2)) (q (w 0x5c054803f0202 0x6406884790056 0x7ec15f8239118e 0x842cc87c1048a) (w 0x6c112818f0e46 0x3c00f8011000a 0x9c2ab82848017 0x6740cc8059036e))) (q (q (w 0xa04005822f0306 0x16642b182bf0f82 0x8940c780190042 0x1439181fb0036) (w 0x2e00f8011001e 0x3e00281350109 0x59c01e82070129 0xc541a4800f019e)) (q (w 0x64c1808003008a 0x78c4988025029e 0xa441380491306 0x3cc15a8133086a) (w 0x4006800b0cd2 0x133400282bb0032 0x7c3bf80070f02 0x1bc016890e8007)))))) (q (w 0xc28182c30566 0x7c3bf8781099a 0x6c2628005000e 0x4ac00d40038012) (w 0x8c37c40038006 0x600180050002 0x1426080230e0d 0x10006)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H4 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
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
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h12 h16 h28 h44 h58 h59 h64 h92 h100 h114 h116 h123
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u52 := (R u116 Z2647 116)
  have u115 := (R u116 (R u114 (R u100 Z2676 100) 114) 116)
  have u120 := (R u116 (R u114 (R u100 Z2685 100) 114) 116)
  have u124 := (R u116 (R u114 (R u100 Z2687 100) 114) 116)
  have u84 := (R u116 (R u114 (R u100 Z2689 100) 114) 116)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2611507 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1205,Z2385,Z3868⟩,⟨Z335,Z1553,Z2768,Z3992⟩,⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R Z1817 u115 115),(R Z3263 u123 123),Z4073⟩,⟨(R Z930 u84 84),Z2117,Z3578,(R Z4166 u124 124)⟩⟩,⟨⟨(R u1 Z43 1),Z1331,Z2414,Z3907⟩,⟨(R u65 Z434 65),Z1585,(R (R Z2855 u115 115) u120 120),Z4016⟩,⟨Z688,(R u101 (R Z1904 u69 69) 101),Z3328,(R Z4096 u120 120)⟩,⟨(R u21 Z1044 21),Z2209,Z3644,(R u21 Z1044 21)⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1481 85),Z2437,(R Z3954 u115 115)⟩,⟨Z492,(R (R (R Z1632 u16 16) u28 28) u64 64),(R u58 (R u57 Z2949 57) 58),Z4034⟩,⟨(R Z747 u16 16),(R u37 Z1960 37),Z3434,Z4124⟩,⟨(R u85 Z1103 85),Z2325,Z3724,(R u85 Z1103 85)⟩⟩,⟨⟨(R u100 Z180 100),Z1530,(R u116 (R u114 Z2580 114) 116),Z3972⟩,⟨(R u12 Z521 12),(R u100 Z1749 100),(R Z3205 u122 122),Z4052⟩,⟨Z819,Z2031,Z3512,(R (R Z4150 u115 115) u120 120)⟩,⟨(R u85 Z1167 85),Z2362,Z3817,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z1231 u84 84) u120 120),Z2389,Z3881⟩,⟨(R Z349 u69 69),Z1558,(R u114 Z2798 114),Z3998⟩,⟨Z618,(R u116 (R u100 Z1861 100) 116),Z3306,Z4077⟩,⟨Z945,(R Z2164 u122 122),Z3608,Z945⟩⟩,⟨⟨(R u65 Z64 65),(R (R (R Z1364 u25 25) u28 28) u59 59),Z2418,(R Z3914 u120 120)⟩,⟨Z459,Z1589,(R (R Z2881 u52 52) u64 64),(R Z4020 u84 84)⟩,⟨(R Z692 u16 16),(R u37 Z1913 37),Z3338,Z4100⟩,⟨(R u85 Z1065 85),(R Z2221 u123 123),Z3661,(R u85 Z1065 85)⟩⟩,⟨⟨(R u65 Z126 65),Z1503,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3959⟩,⟨Z504,(R u92 Z1644 92),(R u58 (R u57 Z2956 57) 58),Z4039⟩,⟨Z773,(R u101 Z1987 101),Z3449,(R Z4129 u120 120)⟩,⟨(R u85 Z1111 85),Z2333,Z3760,(R u85 Z1111 85)⟩⟩,⟨⟨Z262,Z1537,(R (R (R Z2615 u49 49) u52 52) u59 59),(R Z3978 u124 124)⟩,⟨Z550,(R u114 (R u100 Z1754 100) 114),(R Z3210 u122 122),Z4059⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z2044 100),Z3519,(R Z4154 u120 120)⟩,⟨Z1182,Z2368,Z3828,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u121 Z1274 121),Z2394,Z3886⟩,⟨Z400,Z1562,Z2812,Z4008⟩,⟨Z645,(R u100 Z1866 100),Z3317,Z4083⟩,⟨Z979,(R Z2169 u122 122),Z3614,Z979⟩⟩,⟨⟨Z87,(R u92 Z1421 92),Z2425,(R Z3943 u84 84)⟩,⟨(R u12 Z470 12),Z1596,(R u121 Z2939 121),(R Z4025 u84 84)⟩,⟨Z698,(R u101 Z1936 101),Z3372,Z4115⟩,⟨Z1076,(R u100 Z2254 100),Z3668,Z1076⟩⟩,⟨⟨Z141,Z1512,Z2483,(R Z3963 u84 84)⟩,⟨Z512,Z1659,(R u121 Z3138 121),Z4044⟩,⟨Z805,(R u101 Z1998 101),Z3458,(R Z4134 u115 115)⟩,⟨(R u21 Z1131 21),Z2343,Z3764,(R u21 Z1131 21)⟩⟩,⟨⟨Z288,Z1542,Z2700,(R Z3982 u84 84)⟩,⟨Z556,Z1765,(R (R (R Z3233 u59 59) u61 61) u64 64),Z4063⟩,⟨(R u85 (R u65 Z873 65) 85),Z2052,Z3525,Z4158⟩,⟨Z1193,Z2372,Z3854,Z1193⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z1309 u25 25) u28 28),Z2409,Z3901⟩,⟨Z404,Z1572,Z2823,(R Z4012 u124 124)⟩,⟨(R Z665 u69 69),(R u101 Z1891 101),Z3322,(R Z4089 u115 115)⟩,⟨(R (R Z1011 u28 28) u52 52),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3618,(R (R Z1011 u28 28) u52 52)⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1449 21),Z2430,Z3948⟩,⟨(R u12 Z474 12),Z1600,(R u121 Z2943 121),(R (R Z4030 u84 84) u120 120)⟩,⟨Z720,(R u101 Z1941 101),Z3399,(R Z4120 u120 120)⟩,⟨(R u21 Z1083 21),(R u37 Z2278 37),Z3716,(R u21 Z1083 21)⟩⟩,⟨⟨(R u12 Z155 12),Z1517,Z2487,Z3967⟩,⟨(R u12 Z517 12),(R u101 (R u65 Z1698 65) 101),(R (R Z3182 u61 61) u64 64),Z4048⟩,⟨Z812,Z2019,Z3495,(R Z4138 u124 124)⟩,⟨(R u21 Z1144 21),Z2356,Z3792,(R u21 Z1144 21)⟩⟩,⟨⟨(R Z326 u5 5),Z1546,(R u101 (R u85 Z2742 85) 101),Z3986⟩,⟨(R Z561 u76 76),(R Z1788 u36 36),(R Z3258 u123 123),Z4068⟩,⟨Z897,(R u121 Z2100 121),Z3570,(R (R Z4162 u120 120) u124 124)⟩,⟨Z1199,Z2377,Z3862,Z1199⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1216,Z2386,Z3874⟩,⟨Z336,Z1554,(R Z2778 u50 50),Z3995⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R u116 (R u100 Z1852 100) 116),Z3293,Z4074⟩,⟨Z936,Z2144,Z3579,Z4167⟩⟩,⟨⟨Z61,(R Z1339 u122 122),Z2415,Z3908⟩,⟨(R u65 Z437 65),Z1586,Z2862,(R Z4017 u84 84)⟩,⟨Z689,Z1905,Z3333,(R Z4097 u124 124)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z2217 u123 123),Z3645,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u65 Z116 65),Z1496,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3956⟩,⟨Z495,Z1635,(R u58 (R u57 Z2950 57) 58),Z4035⟩,⟨Z751,(R u37 Z1961 37),Z3436,(R Z4126 u115 115)⟩,⟨(R u85 Z1106 85),Z2329,Z3746,(R u85 Z1106 85)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z1532,(R u114 Z2586 114),(R Z3974 u115 115)⟩,⟨(R u12 Z522 12),(R u114 (R u100 Z1750 100) 114),(R Z3206 u122 122),Z4054⟩,⟨Z823,(R Z2033 u36 36),Z3514,(R (R Z4151 u115 115) u124 124)⟩,⟨(R u85 Z1168 85),Z2365,Z3823,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u121 Z1265 121),Z2390,Z3883⟩,⟨(R Z352 u69 69),Z1559,(R Z2803 u120 120),Z4000⟩,⟨Z621,(R u100 Z1862 100),(R (R Z3311 u120 120) u124 124),Z4078⟩,⟨Z946,(R Z2166 u122 122),Z3610,Z946⟩⟩,⟨⟨(R u65 Z67 65),(R (R (R Z1365 u25 25) u28 28) u59 59),Z2420,(R Z3915 u124 124)⟩,⟨(R u12 Z460 12),Z1591,(R Z2883 u64 64),(R Z4021 u84 84)⟩,⟨(R Z694 u16 16),(R u101 Z1932 101),Z3339,Z4101⟩,⟨(R u85 Z1066 85),(R Z2222 u123 123),Z3663,(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1504,Z2465,Z3960⟩,⟨Z505,(R u92 Z1650 92),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z4040⟩,⟨Z774,(R u101 Z1995 101),Z3452,(R Z4130 u124 124)⟩,⟨(R u85 Z1112 85),Z2340,Z3761,(R u85 Z1112 85)⟩⟩,⟨⟨(R Z270 u5 5),Z1538,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3979⟩,⟨Z551,(R u114 Z1755 114),Z3211,Z4060⟩,⟨(R u21 (R u1 Z842 1) 21),Z2046,Z3521,(R Z4155 u120 120)⟩,⟨Z1187,Z2369,Z3829,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 Z1277 121),Z2395,Z3896⟩,⟨Z401,Z1563,Z2813,(R Z4009 u120 120)⟩,⟨Z647,(R u37 (R Z1888 u5 5) 37),Z3318,Z4084⟩,⟨(R (R Z985 u84 84) u115 115),Z2170,Z3615,(R (R Z985 u84 84) u115 115)⟩⟩,⟨⟨Z88,(R (R u92 (R Z1443 u76 76) 92) u124 124),Z2426,Z3944⟩,⟨(R u12 Z471 12),Z1597,(R u121 Z2940 121),(R (R Z4027 u84 84) u115 115)⟩,⟨Z700,(R u101 Z1937 101),Z3384,(R Z4117 u115 115)⟩,⟨(R u21 Z1078 21),(R u100 Z2260 100),Z3670,(R u21 Z1078 21)⟩⟩,⟨⟨(R u12 Z146 12),Z1514,Z2484,Z3964⟩,⟨(R u12 Z513 12),(R u37 (R u1 Z1666 1) 37),(R u121 Z3143 121),Z4045⟩,⟨Z806,(R u101 Z2000 101),Z3465,Z4135⟩,⟨(R u21 Z1140 21),Z2344,Z3784,(R u21 Z1140 21)⟩⟩,⟨⟨(R Z296 u69 69),Z1543,(R u37 (R u21 Z2710 21) 37),Z3983⟩,⟨Z557,Z1782,(R (R (R Z3234 u59 59) u61 61) u64 64),Z4064⟩,⟨(R u85 (R u65 Z875 65) 85),(R u100 Z2055 100),Z3545,Z4159⟩,⟨Z1195,Z2373,Z3858,Z1195⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u92 Z1325 92),Z2411,Z3902⟩,⟨Z405,Z1579,Z2832,Z4013⟩,⟨(R Z669 u69 69),(R u101 Z1894 101),Z3323,(R Z4090 u115 115)⟩,⟨(R (R Z1013 u28 28) u52 52),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3619,(R (R Z1013 u28 28) u52 52)⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1455 21),Z2431,Z3950⟩,⟨(R u12 Z475 12),Z1606,(R u121 Z2944 121),(R (R Z4031 u84 84) u124 124)⟩,⟨Z722,Z1957,Z3417,(R Z4121 u124 124)⟩,⟨(R u21 Z1084 21),(R u37 Z2285 37),Z3719,(R u21 Z1084 21)⟩⟩,⟨⟨(R u12 Z158 12),Z1524,(R u116 (R u114 Z2571 114) 116),Z3968⟩,⟨(R u12 Z518 12),(R u101 (R u65 Z1703 65) 101),Z3187,Z4049⟩,⟨Z813,Z2020,Z3505,Z4139⟩,⟨(R u85 Z1157 85),Z2358,Z3810,(R u85 Z1157 85)⟩⟩,⟨⟨Z331,Z1547,(R u101 (R u85 Z2746 85) 101),Z3987⟩,⟨(R Z563 u76 76),(R u100 Z1796 100),(R Z3259 u123 123),Z4069⟩,⟨(R Z908 u50 50),(R u121 Z2102 121),Z3572,(R Z4163 u120 120)⟩,⟨Z1200,Z2379,Z3863,Z1200⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1222,Z2387,Z3875⟩,⟨Z344,Z1556,(R u114 Z2796 114),Z3996⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R u116 (R u100 Z1854 100) 116),Z3294,(R Z4075 u120 120)⟩,⟨Z941,Z2156,Z3602,Z941⟩⟩,⟨⟨(R u65 Z62 65),Z1341,Z2416,Z3909⟩,⟨(R u65 Z443 65),Z1587,Z2869,(R Z4018 u84 84)⟩,⟨Z690,(R u37 Z1907 37),Z3335,(R Z4098 u124 124)⟩,⟨(R u85 Z1060 85),(R Z2219 u123 123),Z3649,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1500,(R (R Z2459 u16 16) u64 64),(R Z3957 u120 120)⟩,⟨Z502,(R u92 Z1638 92),(R u58 (R u57 Z2952 57) 58),Z4036⟩,⟨Z756,(R u101 Z1985 101),Z3437,Z4127⟩,⟨(R u85 Z1108 85),Z2330,Z3756,(R u85 Z1108 85)⟩⟩,⟨⟨Z247,Z1533,(R (R u114 Z2592 114) u122 122),Z3976⟩,⟨Z528,(R u114 (R u100 Z1752 100) 114),(R Z3207 u122 122),Z4055⟩,⟨(R Z824 u76 76),(R Z2034 u36 36),Z3515,(R Z4152 u115 115)⟩,⟨(R u85 Z1170 85),Z2366,Z3824,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u121 Z1268 121),Z2391,Z3884⟩,⟨(R Z378 u16 16),Z1560,Z2806,(R Z4003 u115 115)⟩,⟨Z622,(R u116 (R u100 Z1863 100) 116),(R (R Z3315 u120 120) u124 124),Z4081⟩,⟨Z956,(R Z2167 u122 122),Z3612,Z956⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1366 u28 28) u59 59),Z2421,Z3917⟩,⟨(R u12 Z462 12),Z1592,(R (R Z2884 u52 52) u64 64),(R Z4023 u84 84)⟩,⟨(R Z695 u16 16),(R u101 Z1933 101),Z3341,Z4102⟩,⟨(R u85 Z1068 85),Z2250,Z3665,(R u85 Z1068 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1506,Z2477,Z3961⟩,⟨(R Z506 u76 76),(R u92 Z1651 92),(R u121 Z3132 121),Z4041⟩,⟨Z775,(R u101 Z1996 101),Z3454,Z4131⟩,⟨Z1129,Z2341,Z3762,Z1129⟩⟩,⟨⟨Z284,Z1539,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3980⟩,⟨Z554,(R u114 Z1757 114),Z3231,(R Z4061 u120 120)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z2048 100),Z3522,(R Z4156 u124 124)⟩,⟨Z1189,Z2370,Z3830,Z1189⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z1280 121),Z2399,Z3897⟩,⟨Z402,Z1566,Z2814,(R Z4010 u120 120)⟩,⟨Z648,(R u101 Z1889 101),Z3319,Z4085⟩,⟨Z995,Z2188,Z3616,Z995⟩⟩,⟨⟨(R u1 Z90 1),(R (R u92 (R (R Z1445 u76 76) u84 84) 92) u124 124),Z2427,Z3946⟩,⟨(R u12 Z472 12),Z1598,(R u121 Z2941 121),(R Z4028 u84 84)⟩,⟨Z701,(R u101 Z1939 101),Z3394,Z4118⟩,⟨(R u21 Z1080 21),(R (R Z2272 u76 76) u124 124),Z3689,(R u21 Z1080 21)⟩⟩,⟨⟨(R u12 Z149 12),Z1515,Z2485,Z3965⟩,⟨(R u12 Z515 12),(R u37 (R u1 Z1672 1) 37),(R u121 Z3144 121),(R Z4046 u120 120)⟩,⟨Z807,Z2009,Z3467,Z4136⟩,⟨(R u21 Z1142 21),Z2345,Z3787,(R u21 Z1142 21)⟩⟩,⟨⟨(R Z298 u69 69),Z1544,(R u37 (R u21 Z2716 21) 37),Z3984⟩,⟨Z558,Z1785,(R (R Z3236 u59 59) u64 64),Z4065⟩,⟨Z883,(R u121 Z2093 121),Z3564,Z4160⟩,⟨Z1196,Z2374,Z3860,Z1196⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u92 Z1326 92),Z2412,Z3903⟩,⟨Z406,Z1582,Z2852,Z4014⟩,⟨(R Z670 u69 69),(R u101 Z1895 101),Z3325,Z4092⟩,⟨(R (R Z1014 u28 28) u52 52),(R (R Z2195 u44 44) u59 59),Z3620,(R (R Z1014 u28 28) u52 52)⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1461 21),Z2433,Z3951⟩,⟨Z484,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z4032 u84 84)⟩,⟨Z723,Z1958,Z3432,Z4122⟩,⟨(R u21 Z1085 21),(R u101 Z2304 101),Z3721,(R u21 Z1085 21)⟩⟩,⟨⟨(R Z164 u36 36),Z1525,(R u114 Z2573 114),Z3970⟩,⟨(R u12 Z519 12),(R u101 (R u65 Z1704 65) 101),Z3200,Z4050⟩,⟨Z817,Z2025,Z3508,Z4140⟩,⟨(R u85 Z1158 85),Z2359,Z3814,(R u85 Z1158 85)⟩⟩,⟨⟨Z333,Z1549,Z2753,Z3988⟩,⟨(R u12 Z567 12),(R u100 Z1798 100),(R Z3260 u123 123),Z4070⟩,⟨(R u114 Z927 114),(R u121 Z2106 121),Z3575,(R Z4164 u120 120)⟩,⟨Z1201,Z2382,Z3864,Z1201⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z1230 u84 84) u120 120),Z2388,Z3880⟩,⟨Z346,Z1557,(R u114 Z2797 114),Z3997⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R u116 (R u100 Z1858 100) 116),Z3300,(R Z4076 u124 124)⟩,⟨Z943,Z2161,Z3604,Z943⟩⟩,⟨⟨(R u65 Z63 65),(R (R (R Z1363 u25 25) u28 28) u59 59),Z2417,(R Z3911 u115 115)⟩,⟨Z455,Z1588,(R (R Z2880 u52 52) u64 64),(R Z4019 u84 84)⟩,⟨Z691,(R u37 Z1908 37),Z3337,Z4099⟩,⟨(R u85 Z1062 85),(R Z2220 u123 123),Z3651,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z118 65),Z1501,(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z3958 u124 124)⟩,⟨Z503,(R u92 Z1639 92),(R u58 (R u57 Z2953 57) 58),Z4037⟩,⟨Z771,(R u101 Z1986 101),Z3439,Z4128⟩,⟨(R u85 Z1110 85),Z2332,Z3758,(R u85 Z1110 85)⟩⟩,⟨⟨Z261,Z1536,Z2613,(R Z3977 u120 120)⟩,⟨Z532,(R u100 Z1753 100),(R Z3209 u122 122),Z4056⟩,⟨(R Z829 u76 76),(R u100 Z2042 100),Z3517,(R Z4153 u115 115)⟩,⟨(R u85 Z1171 85),Z2367,Z3826,(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u121 Z1271 121),Z2392,Z3885⟩,⟨(R Z379 u16 16),Z1561,Z2811,(R Z4004 u115 115)⟩,⟨(R Z643 u5 5),(R u116 (R u100 Z1864 100) 116),(R (R Z3316 u120 120) u124 124),Z4082⟩,⟨Z962,(R Z2168 u122 122),Z3613,Z962⟩⟩,⟨⟨(R u65 Z71 65),(R Z1393 u123 123),Z2424,Z3942⟩,⟨(R u12 Z463 12),Z1595,(R (R Z2885 u52 52) u64 64),(R Z4024 u84 84)⟩,⟨(R Z697 u16 16),(R u101 Z1934 101),Z3351,Z4114⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u100 Z2251 100),Z3666,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z139,Z1511,Z2482,Z3962⟩,⟨(R Z507 u76 76),Z1656,(R u121 Z3137 121),(R Z4043 u115 115)⟩,⟨Z776,(R u101 Z1997 101),Z3456,Z4132⟩,⟨(R u21 Z1130 21),Z2342,Z3763,(R u21 Z1130 21)⟩⟩,⟨⟨Z287,Z1541,(R (R Z2619 u52 52) u59 59),(R Z3981 u84 84)⟩,⟨Z555,(R u114 Z1758 114),(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z4062 u124 124)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z2050 100),Z3524,(R Z4157 u124 124)⟩,⟨Z1191,Z2371,Z3832,Z1191⟩⟩⟩,⟨⟨⟨Z35,Z1288,Z2401,(R Z3900 u84 84)⟩,⟨Z403,Z1571,Z2815,(R Z4011 u124 124)⟩,⟨Z656,(R u101 Z1890 101),Z3321,Z4086⟩,⟨(R Z1010 u28 28),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3617,(R Z1010 u28 28)⟩⟩,⟨⟨(R u1 Z91 1),(R (R u92 (R (R Z1446 u76 76) u84 84) 92) u124 124),Z2428,Z3947⟩,⟨(R u12 Z473 12),Z1599,(R u121 Z2942 121),(R Z4029 u84 84)⟩,⟨Z710,(R u101 Z1940 101),Z3395,Z4119⟩,⟨(R u21 Z1081 21),Z2276,Z3690,(R u21 Z1081 21)⟩⟩,⟨⟨(R u12 Z152 12),Z1516,Z2486,Z3966⟩,⟨(R u12 Z516 12),(R u101 (R u65 Z1692 65) 101),Z3158,(R Z4047 u124 124)⟩,⟨Z811,Z2011,Z3491,(R Z4137 u120 120)⟩,⟨(R u21 Z1143 21),Z2354,Z3789,(R u21 Z1143 21)⟩⟩,⟨⟨Z300,Z1545,(R u101 (R u85 Z2736 85) 101),Z3985⟩,⟨(R Z559 u76 76),(R Z1787 u36 36),Z3246,Z4066⟩,⟨Z894,(R u121 Z2096 121),Z3569,Z4161⟩,⟨Z1197,Z2375,Z3861,Z1197⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u92 Z1328 92),Z2413,Z3904⟩,⟨(R u1 Z408 1),Z1583,(R (R Z2854 u115 115) u120 120),Z4015⟩,⟨Z671,(R u101 Z1898 101),Z3327,(R Z4095 u120 120)⟩,⟨(R (R Z1015 u28 28) u52 52),(R (R Z2196 u41 41) u59 59),Z3633,(R (R Z1015 u28 28) u52 52)⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1475 85),Z2435,Z3952⟩,⟨Z491,(R (R (R Z1631 u16 16) u28 28) u64 64),(R u58 (R u57 Z2947 57) 58),(R Z4033 u84 84)⟩,⟨Z724,(R u37 Z1959 37),Z3433,Z4123⟩,⟨(R u21 Z1086 21),(R u101 Z2313 101),Z3722,(R u21 Z1086 21)⟩⟩,⟨⟨(R u100 Z174 100),Z1527,(R u116 (R u114 Z2579 114) 116),Z3971⟩,⟨(R u12 Z520 12),(R (R Z1733 u36 36) u50 50),Z3204,Z4051⟩,⟨Z818,Z2026,Z3510,(R Z4149 u115 115)⟩,⟨(R u85 Z1159 85),Z2361,Z3816,(R u85 Z1159 85)⟩⟩,⟨⟨Z334,Z1552,Z2767,Z3991⟩,⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R u100 Z1800 100),(R Z3262 u123 123),(R Z4072 u115 115)⟩,⟨(R u114 Z929 114),Z2112,Z3577,(R Z4165 u124 124)⟩,⟨Z1202,Z2383,Z3866,Z1202⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
