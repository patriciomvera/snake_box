import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2591808 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 12684992653) (lf 53332690034775) (lf 92368640737296)) (node (lf 87420906365063) (lf 101717107875993) (lf 1941613) (lf 11274616867)) (node (lf 7896026205551422750854) (lf 175926223028272) (lf 141304358772929) (lf 15772074038)) (node (lf 123705863905425) (lf 7449862223) (lf 3547567) (lf 983147))) (node (node (lf 2483200005) (lf 1450033) (lf 1843297) (lf 100065759117336)) (node (lf 10403111059) (lf 35738222026781) (lf 13503521126143666798638) (lf 15033172003)) (node (lf 7969822190145161560200) (lf 5704818693) (lf 3482023) (lf 17047224384)) (node (lf 99517145063557) (lf 7584096337) (lf 3391829) (lf 99517145063557))) (node (node (lf 7305658333200028598407) (lf 106114751783057) (lf 15570862244) (lf 10940022812)) (node (lf 117110136283283) (lf 139101174472877) (lf 141303419314353) (lf 105564391079976)) (node (lf 10478164998020038606860) (lf 7047094281) (lf 3391773) (lf 2080963)) (node (lf 127004935774343) (lf 1744981) (lf 3359079) (lf 127004935774343))) (node (node (lf 92919001325703) (lf 103366442524820) (lf 66527500754985) (lf 10603487262)) (node (lf 30238247673863) (lf 106115691405471) (lf 1892535) (lf 117659824472116)) (node (lf 8191075032088930599054) (lf 1053962173398220994) (lf 3211569) (lf 138552827412566)) (node (lf 10994736881380318609442) (lf 123709622509721) (lf 3375481) (lf 10994736881380318609442)))) (node (node (node (lf 1204359) (lf 1433647) (lf 123710025195735) (lf 117657408552976)) (node (lf 96217938911367) (lf 106115288604825) (lf 13429788191944845393964) (lf 12214255651)) (node (lf 1261021641035644936) (lf 141300197728417) (lf 141303419248833) (lf 17047142454)) (node (lf 303139) (lf 14027448463) (lf 3342661) (lf 2080875))) (node (node (lf 11074183301) (lf 62126769446959) (lf 193520556818512) (lf 116558433779736)) (node (lf 46730922074131) (lf 35738221912093) (lf 140203907735727) (lf 1925155)) (node (lf 87421711769747) (lf 14295801989) (lf 3211529) (lf 14362894422)) (node (lf 12148056197) (lf 132506252353743) (lf 3539287) (lf 12148056197))) (node (node (lf 22541666164743) (lf 97318390276241) (lf 61029808136231) (lf 105563585773596)) (node (lf 99516071190661) (lf 139100905971869) (lf 9445818464106941382832) (lf 123156577386536)) (node (lf 103914386186381) (lf 1477237857751449608) (lf 3227941) (lf 14227955796)) (node (lf 1384489) (lf 118761551593620) (lf 3309933) (lf 1384489))) (node (node (lf 92919001391241) (lf 1499191) (lf 7584161833) (lf 100066161770526)) (node (lf 47832447049751) (lf 106115691307167) (lf 1711436585126035516) (lf 15772057652)) (node (lf 88521357631641) (lf 6241755205) (lf 3359031) (lf 131956428636256)) (node (lf 1925295) (lf 123159866687640) (lf 3506553) (lf 1925295)))) (node (node (node (lf 1597587) (lf 7449600047) (lf 140202833862863) (lf 138548129792016)) (node (lf 10035389090457605734408) (lf 4228358203) (lf 139104396091597) (lf 548899)) (node (lf 119309428007063) (lf 9445602264933327044768) (lf 3187075) (lf 117660629778496)) (node (lf 1351717) (lf 8781650092566125265038) (lf 3490121) (lf 17047617648))) (node (node (lf 2617319431) (lf 62126769446957) (lf 1153045214564909216) (lf 10201423896)) (node (lf 46731190542357) (lf 106115557187765) (lf 8855513644349823500462) (lf 983075)) (node (lf 120409073901723) (lf 5839052807) (lf 3277077) (lf 1925315)) (node (lf 56627600613383) (lf 123709085556881) (lf 3318163) (lf 56627600613383))) (node (node (lf 1677795333) (lf 106114751733905) (lf 13208364209916567142438) (lf 117658213859356)) (node (lf 117110136348821) (lf 1564735) (lf 991285) (lf 131952670539816)) (node (lf 846764701413228684) (lf 876621) (lf 3424553) (lf 138552693194836)) (node (lf 10920940892388331929608) (lf 52232641372183) (lf 3342703) (lf 10920940892388331929608))) (node (node (lf 95117487743109) (lf 170427993604118) (lf 132506789404841) (lf 116558836432926)) (node (lf 87421443301511) (lf 140200551866527) (lf 16980476092) (lf 17047126068)) (node (lf 106113677910169) (lf 15906513101) (lf 3326271) (lf 15435915366)) (node (lf 7315267629) (lf 68725987057755) (lf 3375485) (lf 7315267629)))) (node (node (node (lf 1409359877) (lf 16040452263) (lf 140202699579551) (lf 10200834072)) (node (lf 7674638256168252850312) (lf 12819325083) (lf 9298240007368015970476) (lf 14227767331)) (node (lf 6789122479188201341064) (lf 1614019) (lf 3260675) (lf 15772155968)) (node (lf 10773096719422698307588) (lf 6510223437) (lf 3244363) (lf 10773096719422698307588))) (node (node (lf 10134560903) (lf 62126769446929) (lf 15637979301) (lf 138548666662936)) (node (lf 86321931657363) (lf 139100906021021) (lf 13577312605488510992432) (lf 2080803)) (node (lf 1286173) (lf 1035941177349128326) (lf 3473689) (lf 1597560)) (node (lf 100617059377319) (lf 1008921229322190992) (lf 3473761) (lf 100617059377319))) (node (node (lf 2751668233) (lf 1387141674136010772) (lf 66528037642343) (lf 131951865233436)) (node (lf 30238247673875) (lf 35738356211743) (lf 2089191) (lf 100067638165556)) (node (lf 10551960982613777367054) (lf 1794253) (lf 3244331) (lf 14362173526)) (node (lf 8560081976655523119240) (lf 1540282755446259734) (lf 3482023) (lf 8560081976655523119240))) (node (node (lf 918828892453732493) (lf 101717107974313) (lf 893035) (lf 131951999451166)) (node (lf 100615985488019) (lf 9371810785588751548590) (lf 141304359002337) (lf 117659958689846)) (node (lf 88521223381137) (lf 5436465223) (lf 3440961) (lf 138553901154406)) (node (lf 11879686309) (lf 53332555702301) (lf 83572547584016) (lf 11879686309))))) (node (node (node (node (lf 1106053) (lf 15906349229) (lf 53332690001999) (lf 98965710602256)) (node (lf 96216999387271) (lf 106115288703145) (lf 68727060930637) (lf 11275624488)) (node (lf 1253401) (lf 175926223011888) (lf 141304224686305) (lf 131953610063926)) (node (lf 123708011454617) (lf 14027448519) (lf 3178821) (lf 1925240))) (node (node (lf 4630814725) (lf 35737416622121) (lf 53332690051153) (lf 105563317338136)) (node (lf 84672462880915) (lf 68723839311931) (lf 13503516619794991923246) (lf 15435874339)) (node (lf 32437673631771) (lf 11953868503918561476612) (lf 3514795) (lf 14227767363)) (node (lf 12148088997) (lf 6510223377) (lf 3359063) (lf 12148088997))) (node (node (lf 1122313) (lf 132504104607919) (lf 15839297700) (lf 92369446043676)) (node (lf 86321931657349) (lf 139101174472861) (lf 9445818464107210014896) (lf 11274838056)) (node (lf 10478164998020038557708) (lf 1477237857751449668) (lf 3522845) (lf 117661971955796)) (node (lf 127005338427527) (lf 1531274456545656852) (lf 3457383) (lf 127005338427527))) (node (node (lf 84122371432581) (lf 101167217803412) (lf 7047274537) (lf 10940039198)) (node (lf 47830433718279) (lf 140200686117051) (lf 1761463) (lf 123157382692916)) (node (lf 8191210140627843104918) (lf 1679437) (lf 3375413) (lf 17047404630)) (node (lf 1433773) (lf 123709622493337) (lf 3424633) (lf 1433773)))) (node (node (node (lf 1335431) (lf 4228259887) (lf 140202833862875) (lf 15771762704)) (node (lf 113810124955783) (lf 864792845495992488) (lf 16980517101) (lf 12215148598)) (node (lf 153933305790472) (lf 7121298999747529801888) (lf 1157564758318907584) (lf 12885450816)) (node (lf 319523) (lf 14966972615) (lf 3375433) (lf 2081003))) (node (node (lf 13221666949) (lf 35737416605737) (lf 193520556802128) (lf 117657945423896)) (node (lf 29139004465171) (lf 68723839311917) (lf 132507191861423) (lf 1925283)) (node (lf 102815008792731) (lf 1630279) (lf 3178765) (lf 15033172035)) (node (lf 1368103) (lf 123709085573265) (lf 3277149) (lf 1368103))) (node (node (lf 1677795335) (lf 106114751766673) (lf 1612349146718330950) (lf 10469531676)) (node (lf 117108257235077) (lf 139100905906333) (lf 9445818463007429755056) (lf 126455112319016)) (node (lf 6936696433977169445004) (lf 1477237857751433224) (lf 3309861) (lf 15772319828)) (node (lf 26940786663433) (lf 14295793812) (lf 3211631) (lf 26940786663433))) (node (node (lf 756683911430455428) (lf 34638307581975) (lf 8121032745) (lf 105563719991326)) (node (lf 47832446984199) (lf 140200686117039) (lf 17181941996) (lf 131953475846196)) (node (lf 88521357631633) (lf 7315497029) (lf 3473719) (lf 15033368672)) (node (lf 1925307) (lf 6376104027) (lf 3539321) (lf 1925307)))) (node (node (node (lf 873787397950718084) (lf 11879702695) (lf 123710025097375) (lf 17046831120)) (node (lf 6493974569610265067656) (lf 4228341787) (lf 139104396091565) (lf 1597475)) (node (lf 119307817394313) (lf 9445602263833815416992) (lf 3195139) (lf 123158187999296)) (node (lf 29140078370853) (lf 1712209) (lf 3539273) (lf 16912449656))) (node (node (lf 4764803079) (lf 35737416572945) (lf 1153045214564843680) (lf 15771828248)) (node (lf 46732801155093) (lf 139101174472891) (lf 1974385) (lf 1335416)) (node (lf 837756402579759250) (lf 56630687948871) (lf 3375385) (lf 16107044931)) (node (lf 56628540203047) (lf 132505178579089) (lf 3375457) (lf 56628540203047))) (node (node (lf 2751537157) (lf 132504104607913) (lf 1612349146650951718) (lf 126454307012636)) (node (lf 117110136283269) (lf 35738356244535) (lf 1024085) (lf 11275272232)) (node (lf 846764701413179532) (lf 12175328519692063703106) (lf 3506473) (lf 17047388244)) (node (lf 10920940892388331913224) (lf 188022797295686) (lf 3375473) (lf 10920940892388331913224))) (node (node (lf 95118293082253) (lf 1396149973036613654) (lf 16175145129) (lf 117658348077086)) (node (lf 100615985504407) (lf 105015642808479) (lf 140754468831420) (lf 105565330604086)) (node (lf 123705863954585) (lf 14027432077) (lf 3350935) (lf 15772467302)) (node (lf 4094009381) (lf 53332555816989) (lf 3391869) (lf 4094009381)))) (node (node (node (lf 2483101701) (lf 12819226767) (lf 140202699514015) (lf 10939990040)) (node (lf 7674638256168252833928) (lf 104466222637210) (lf 1957999) (lf 14228414548)) (node (lf 7969822190145161576596) (lf 1630403) (lf 3293443) (lf 131954281152576)) (node (lf 10773132748219717271556) (lf 7583965261) (lf 3260747) (lf 10773132748219717271556))) (node (node (lf 11208302727) (lf 91882494582086001678942224) (lf 15906414757) (lf 17046896664)) (node (lf 99516071190675) (lf 106115557138605) (lf 13577312605488510795824) (lf 2080931)) (node (lf 51129237020685) (lf 1035945575395639430) (lf 3490073) (lf 16912449603)) (node (lf 96218610196615) (lf 1080978823360118928) (lf 3490145) (lf 96218610196615))) (node (node (lf 79790579942186610048679940) (lf 103916265447589) (lf 7584161895) (lf 10469965852)) (node (lf 47830433718291) (lf 34638576148511) (lf 2089175) (lf 105565196386356)) (node (lf 88521357615255) (lf 1695939) (lf 3309867) (lf 15772336214)) (node (lf 8560118005452542083208) (lf 999917878962077846) (lf 3506545) (lf 8560118005452542083208))) (node (node (lf 918828892453707908) (lf 101717107974297) (lf 909419) (lf 10604183582)) (node (lf 118208171532435) (lf 1581121) (lf 141304359002305) (lf 123157516910646)) (node (lf 123705863938201) (lf 6376005711) (lf 3473729) (lf 17047535718)) (node (lf 12685025453) (lf 68725987057693) (lf 85771570872336) (lf 12685025453))))) (node (node (node (node (lf 1335429) (lf 15906218125) (lf 53332690001951) (lf 9664225296)) (node (lf 96217938927759) (lf 106115288703129) (lf 68727060930605) (lf 12080021539)) (node (lf 13745439023113) (lf 106115691421857) (lf 141304224686273) (lf 12214796342)) (node (lf 123708011454609) (lf 14966989007) (lf 3227973) (lf 16912449643))) (node (node (lf 9463472261) (lf 62125695688745) (lf 193520556818524) (lf 10201096216)) (node (lf 1220629) (lf 35738221977645) (lf 132507192058031) (lf 15436374118)) (node (lf 50029859676187) (lf 14295867589) (lf 3547567) (lf 14228676692)) (node (lf 11342749829) (lf 7583965201) (lf 3473751) (lf 11342749829))) (node (node (lf 13745036271623) (lf 132503030849681) (lf 129757942939812) (lf 98966515908636)) (node (lf 99516339658901) (lf 103915996946589) (lf 8892402629997261095088) (lf 116559507521576)) (node (lf 88521223397525) (lf 1477224662940811272) (lf 3522847) (lf 123159530176596)) (node (lf 8486322024707362447522) (lf 14497259716) (lf 3506535) (lf 8486322024707362447522))) (node (node (lf 92918464454789) (lf 103366241058964) (lf 8121098345) (lf 92369580261406)) (node (lf 47832447000599) (lf 106115691372703) (lf 25233924200) (lf 126455917625396)) (node (lf 8191210140627843104910) (lf 5436448837) (lf 3391797) (lf 126458870415456)) (node (lf 1925293) (lf 123159866687700) (lf 3449251) (lf 1925293)))) (node (node (node (lf 1597575) (lf 4228243495) (lf 123710025195679) (lf 131951059927056)) (node (lf 113811198828687) (lf 864792845495894168) (lf 16175177933) (lf 12885426211)) (node (lf 153933305774088) (lf 9445602264933595545776) (lf 1157563658807279808) (lf 13087801408)) (node (lf 1351843) (lf 13893165199) (lf 3424585) (lf 16107110512))) (node (node (lf 7231862348606289805445) (lf 62125695672361) (lf 1153045214564909264) (lf 123155503644696)) (node (lf 15944596496389) (lf 68723839311901) (lf 140203773452463) (lf 16107044899)) (node (lf 120407194837147) (lf 5839118407) (lf 3457297) (lf 15435874371)) (node (lf 30239321546759) (lf 132505178595473) (lf 3211615) (lf 30239321546759))) (node (node (lf 2751537159) (lf 132504104607917) (lf 1612349146718330918) (lf 13087506460)) (node (lf 117110136316053) (lf 7084401006900703232156) (lf 1024121) (lf 11275165736)) (node (lf 720662262378037388) (lf 647245) (lf 3211559) (lf 131955623329876)) (node (lf 10920940892388331929636) (lf 118761551593620) (lf 3285391) (lf 10920940892388331929636))) (node (node (lf 9887797121270329483268) (lf 170428463505446) (lf 16175145191) (lf 10603749406)) (node (lf 87421443301523) (lf 140200686117023) (lf 140754468831420) (lf 12080578612)) (node (lf 123705863954589) (lf 7315628109) (lf 3506487) (lf 138553498501216)) (node (lf 1053944579064430754) (lf 14967070875) (lf 3187075) (lf 1053944579064430754)))) (node (node (node (lf 1089541) (lf 12819243183) (lf 140202833862815) (lf 85772107743256)) (node (lf 7674566190327676371080) (lf 12819341499) (lf 16980484301) (lf 1335363)) (node (lf 119309428072601) (lf 565315) (lf 3227907) (lf 126456722931776)) (node (lf 29139809902597) (lf 6510223439) (lf 3162443) (lf 2080888))) (node (node (lf 4765048839) (lf 62126769446953) (lf 1153045214162190496) (lf 131951596797976)) (node (lf 29139004465157) (lf 103916399665309) (lf 62129856716849) (lf 16912449571)) (node (lf 981886983952629915) (lf 56630687883271) (lf 3408153) (lf 16107724912)) (node (lf 56628540137479) (lf 132506252353681) (lf 3408225) (lf 56628540137479))) (node (node (lf 1677860873) (lf 132503030800529) (lf 1071984270166769830) (lf 10469859356)) (node (lf 6641530511650192507012) (lf 35738356244511) (lf 1024053) (lf 138549740404776)) (node (lf 1302559) (lf 1695949) (lf 3522857) (lf 123159664394326)) (node (lf 6789194545579406164104) (lf 188022797295638) (lf 3441009) (lf 6789194545579406164104))) (node (node (lf 112710479126669) (lf 855785096552431766) (lf 131957033582760) (lf 10604077086)) (node (lf 118208171548823) (lf 140200551833759) (lf 1153061708313116862) (lf 12214362166)) (node (lf 106113677910161) (lf 15906480325) (lf 3375425) (lf 131956831289446)) (node (lf 7315365933) (lf 53332555767837) (lf 3416479) (lf 7315365933)))) (node (node (node (lf 4630585349) (lf 16040452239) (lf 9371954918371161194702) (lf 92369177608216)) (node (lf 1204243) (lf 1548349) (lf 62129856897103) (lf 14362001443)) (node (lf 7969822186296669536392) (lf 1613893) (lf 3326211) (lf 12885884992)) (node (lf 10773132750418740527108) (lf 62128917192781) (lf 3293515) (lf 10773132750418740527108))) (node (node (lf 13355786375) (lf 106114751783081) (lf 15839592644) (lf 86871887822876)) (node (lf 117108257235091) (lf 106115557138589) (lf 13577312605488242360368) (lf 98967321215016)) (node (lf 51131384569869) (lf 5436399685) (lf 3522841) (lf 16913031292)) (node (lf 127005338443943) (lf 1080987069898670224) (lf 3514795) (lf 127005338443943))) (node (node (lf 84122371432583) (lf 103915996881045) (lf 62129454243881) (lf 138548935098396)) (node (lf 30238650343447) (lf 11732412989545260630046) (lf 2089143) (lf 12080144436)) (node (lf 122608365592731) (lf 1794255) (lf 3326251) (lf 131955757547606)) (node (lf 8560118009301034107016) (lf 123709622509781) (lf 3539313) (lf 8560118009301034107016))) (node (node (lf 25840603766799) (lf 106115288719529) (lf 1941739) (lf 138549069316126)) (node (lf 100615985488007) (lf 1441187619047702576) (lf 141304358904033) (lf 126456051843126)) (node (lf 123705863938193) (lf 7449747535) (lf 3506497) (lf 16107044971)) (node (lf 15906250925) (lf 105181121517887267174711324) (lf 9663963152) (lf 15906250925))))) (node (node (node (node (lf 1597573) (lf 8707709976289488437388) (lf 12913148743045081579550) (lf 13087408144)) (node (lf 113810124972175) (lf 101716973658265) (lf 13429734148749316948012) (lf 12080930868)) (node (lf 153933305790484) (lf 106115557105825) (lf 141304224555201) (lf 138550679928886)) (node (lf 1335331) (lf 16040730831) (lf 3293509) (lf 16913358972))) (node (node (lf 13221568645) (lf 35737416622097) (lf 1585320401457348688) (lf 13087473688)) (node (lf 15944596496403) (lf 35738221977629) (lf 140203907735759) (lf 876579)) (node (lf 10404369013426501148690) (lf 117111747289221) (lf 3383707) (lf 14362001475)) (node (lf 12148121765) (lf 62128917192721) (lf 3490135) (lf 12148121765))) (node (node (lf 1140924423) (lf 106114751766697) (lf 1892455) (lf 100066027552796)) (node (lf 117108525703317) (lf 139100905971885) (lf 9445818464107209818288) (lf 117659019165736)) (node (lf 103914654638235) (lf 1477237857080344584) (lf 3178789) (lf 126458065109076)) (node (lf 8486322024707295297670) (lf 14497259668) (lf 3178861) (lf 8486322024707295297670))) (node (node (lf 92919001325701) (lf 846777897163456660) (lf 66528037642281) (lf 98966650126366)) (node (lf 47832446984211) (lf 140200686117047) (lf 2072701) (lf 12080472116)) (node (lf 8191210140627843072142) (lf 6241787981) (lf 3522869) (lf 15772418144)) (node (lf 1532079) (lf 119311374647448) (lf 3473785) (lf 1532079)))) (node (node (node (lf 1335443) (lf 7449468967) (lf 123710025162911) (lf 9664659472)) (node (lf 1187857) (lf 1531963) (lf 16175177901) (lf 12886237248)) (node (lf 119307817394327) (lf 9445602264933595545760) (lf 3162371) (lf 116561118134336)) (node (lf 1368227) (lf 16040714383) (lf 3457353) (lf 138554572243056))) (node (node (lf 1105927) (lf 35737416605713) (lf 1013431976446263456) (lf 126454038577176)) (node (lf 29139004497941) (lf 68723570745373) (lf 140203773255855) (lf 16107462768)) (node (lf 120407194820755) (lf 6912925767) (lf 3522833) (lf 1925187)) (node (lf 56628540153895) (lf 132506252353741) (lf 3293535) (lf 56628540153895))) (node (node (lf 22541666164741) (lf 132503030833297) (lf 1612345848116068390) (lf 116558702215196)) (node (lf 117108525670533) (lf 9298023808194401632412) (lf 991317) (lf 15771959336)) (node (lf 846764701413228692) (lf 630851) (lf 3309863) (lf 14228062292)) (node (lf 10920940888539839889416) (lf 1761367) (lf 3309935) (lf 10920940888539839889416))) (node (node (lf 86321394720901) (lf 170428463505430) (lf 15638257833) (lf 13087522846)) (node (lf 118207768879251) (lf 105015911309471) (lf 17181941948) (lf 138550545711156)) (node (lf 88521357598865) (lf 14027432133) (lf 3522871) (lf 17047486560)) (node (lf 3288703013) (lf 14899962010) (lf 3219847) (lf 3288703013)))) (node (node (node (lf 872488965) (lf 16040468655) (lf 140202699612319) (lf 86871619387416)) (node (lf 7674638256168252850316) (lf 12685107355) (lf 16980484269) (lf 1597603)) (node (lf 119309428007049) (lf 581699) (lf 3252619) (lf 12885778496)) (node (lf 29140078338053) (lf 62128917192783) (lf 3195211) (lf 17047715964))) (node (node (lf 9597689991) (lf 62125695639569) (lf 15906709669) (lf 10201530392)) (node (lf 83418980840616371454885892) (lf 139100906021045) (lf 13577312605488510992464) (lf 16912769148)) (node (lf 981886983818403986) (lf 1035945575865442498) (lf 3424537) (lf 983107)) (node (lf 88858040197222780681601030) (lf 1080987069898670284) (lf 3440993) (lf 88858040197222780681601030))) (node (node (lf 2751602697) (lf 1482805) (lf 1908841) (lf 15771861020)) (node (lf 1237015) (lf 35738356211759) (lf 696373) (lf 17047027752)) (node (lf 10551960982613777399830) (lf 1679555) (lf 3195179) (lf 126458199326806)) (node (lf 8560118009301034123428) (lf 188022327394326) (lf 3457393) (lf 8560118009301034123428))) (node (node (lf 918828891648401540) (lf 106115288719541) (lf 1925227) (lf 15771877406)) (node (lf 118207768879239) (lf 140200551768223) (lf 141304359002353) (lf 116560447045686)) (node (lf 123705863954577) (lf 15906480269) (lf 3408193) (lf 15436021862)) (node (lf 90673421238059478307602444) (lf 68725987057741) (lf 3383707) (lf 90673421238059478307602444)))) (node (node (node (lf 2483134469) (lf 8781505959783715618958) (lf 8265145767599913156766) (lf 98966247473176)) (node (lf 10403094675) (lf 35738222026805) (lf 62129856897071) (lf 14362632278)) (node (lf 7969822190145161576584) (lf 5704884293) (lf 3350935) (lf 138551351017536)) (node (lf 95119098552453) (lf 53331750395921) (lf 3342667) (lf 95119098552453))) (node (node (lf 13355835527) (lf 97318524493969) (lf 15839592612) (lf 10469269532)) (node (lf 99516339626131) (lf 139101174472885) (lf 13577312604388730732592) (lf 100066832859176)) (node (lf 10478020865789331144716) (lf 5436399625) (lf 3293467) (lf 2080835)) (node (lf 100616656707719) (lf 1080987069898653840) (lf 3539297) (lf 100616656707719))) (node (node (lf 92918464454791) (lf 103366442524836) (lf 8121032807) (lf 17046929436)) (node (lf 47830836387863) (lf 106115691405495) (lf 1892567) (lf 116560312827956)) (node (lf 7010483411371519295630) (lf 1794243) (lf 3391789) (lf 14362280022)) (node (lf 385069) (lf 119311441764505) (lf 3252619) (lf 385069))) (node (node (lf 43432789811215) (lf 106115288719513) (lf 1958123) (lf 17046945822)) (node (lf 118208171532423) (lf 175926223028284) (lf 141304358904001) (lf 12214689846)) (node (lf 106113677861009) (lf 6375989319) (lf 3522881) (lf 16108052592)) (node (lf 12684992677) (lf 1826911) (lf 10939924496) (lf 12684992677))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf4a3ccc2d905fd 0xa74278479b865e 0x14dc2f285b68f3b 0xb8c17581ec8a6f) (w 0x1e7e20283d885c7 0xaf43d0c28504c1 0x1e962fb85a28f47 0x169429085c3089d)) (q (w 0x118c0d783d90a43 0x17dc2b447a7865e 0x1eae13785330f53 0x41a2f9c5f50be5) (w 0x68c13247ad81ca 0x1ec624584ea8f5f 0x27e0a2809f0265 0xf540a2c7a50a65))) (q (q (w 0x1ed6074826e8f67 0x1ede07680f10025 0x1b023cfc0df0f3d 0x7b23dcc287050a) (w 0x1502170c2e105d2 0x13ec27742e98bea 0x1eee06683c68a83 0x1ef638f87b10e35)) (q (w 0x1b4a3dfc5ef0b2d 0x15023e0c71d0512 0x18e431d87c3857e 0x1f1e2fb85b28f8b) (w 0x1bc23e4c2870da5 0x13ec38e47cb89b6 0x16823e6c7930f2a 0x1f1c2d145a18bea)))) (q (q (q (w 0x16ea3e7c3d30f8f 0x10a42be87d18b7a 0x1f5626e86f28fa7 0x1f2437647d78e42) (w 0x1f6e27c84ee8fb3 0x57a3eec7a90ae9 0x33432747df82d2 0x91c0f6464f8c8a)) (q (w 0x1d2c17187528fc3 0x5a40b047e38d36 0x1f9e24084f08fcb 0x1fa62e085f70ba5) (w 0x1fae36c80cd0ded 0x1fb637680cd0e9d 0x1af2279c48b09e5 0x1ee63dc86db0512))) (q (q (w 0x1fbe37880cd0ea5 0x1d323f8c1a304bd 0x16723f9c6eb019a 0x7841a9855b0b62) (w 0x1fde06082608feb 0xc423fcc2bf09dd 0x15723fdc17105da 0x9d22aec1e10a3e)) (q (w 0x13ba3fec2e5037e 0x31c36f47ff8592 0x1b62327c64f018a 0x1afa140c6bd0502) (w 0xa06140828704f6 0x15920fcc1f903d9 0x1ce400945658bea 0xb2413047398d66))))) (q (q (q (q (w 0x6e413a480181a2 0x6340c781da9007 0x15e42f285e2900b 0x17062fb85c08bc7) (w 0xf522adc55b03c1 0x17de2d985270b46 0x3bc331866f0025 0x19ca077c0f501ee)) (q (w 0x3bc34f87290f6e 0x3de3ee82fe81df 0xf22337c481087d 0x3dc13647b78652) (w 0x20261f6841c900f 0xe2e0b3815f0716 0x168e29385a307a5 0x16dc405c5e50b19))) (q (q (w 0x203621485b78692 0x7b221ec31d0879 0x17942a8480f858e 0x203e15b880e8aa3) (w 0x149e293856904e1 0x7b22b4c12d07dd 0x10fa15cc2b90596 0xa6417c48118346)) (q (w 0x147217cc16702c2 0x16f42d3451d8a3e 0x982409c56d0a3f 0x1f3c2124815817e) (w 0x205e1d0842a8f9f 0x15b429185a707ad 0x15b4138427384e6 0x192a291c5a70a46)))) (q (q (q (w 0x16422b6c60502d6 0xd242a985918b7a 0x149429e455383a2 0x145c28a80008a7b) (w 0x145e09581628a2b 0x165428885c7090d 0x14942aa448786a6 0x15be292856e8aab)) (q (w 0x169e1d084690691 0xd0a2b3c5250acd 0x15640f045c78742 0x206602c83468ab3) (w 0x7b22ccc59906a5 0xad40f6481b8562 0x17642eb42b5858a 0x12fc2ebc5b9058b))) (q (q (w 0x105c2b4481d8856 0x12fc29285dc903f 0x7fc13045258afe 0x163e2ec858e8bbb) (w 0x1bc0a948218a72 0x209624b84f09047 0x2413c5a10a69 0xf5a287c5110a1e)) (q (w 0x5141eb45118a46 0x42a291c0e50f5a 0x37c334482981c2 0x20ae028810c81bf) (w 0x1102416c0a5078d 0x1f1c214482f8652 0x208408547c787b2 0x20c619483ca9043)))))) (q (q (q (q (q (w 0x1f1a419c1290145 0x18c04a48358742 0xd4c3df85ac906f 0x1bc41b45ad880e) (w 0x16f42be83028f7f 0xc0a2ddc42b0b76 0xaec40d48378466 0x20e60d482629037)) (q (w 0x12e241dc31d0799 0x2c4291483d8902 0x9ce0748272907f 0x130e26483710985) (w 0x2106234805903a1 0xc4418782411035 0xc4c12582e29087 0xe941a44845861e))) (q (q (w 0x21260428098908f 0x48e09181250fe9 0x206a092c07302a5 0x1752425c2bf0f0e) (w 0x90c18845d58bca 0x213624d84508bcb 0xc3c189824d05c1 0x170e2ec85c2909f)) (q (w 0x99a03ec07d0245 0x17542c64123818a 0x15c1d2834b097e 0x17563d285e08b1b) (w 0x7b2428c50709dd 0x4ac14d42df85be 0x214e095814e8537 0x133442ac4cf0ea1)))) (q (q (q (w 0x7e610a81f890af 0xd2a28ec51d0001 0x8dc309485980ae 0x2140b3485b8f22) (w 0x79e0f382ce90bb 0x18322eec5dd04c5 0x20e242fc2350466 0x16042bf48618192)) (q (w 0x17e61d285f88aff 0x218e16082b303d9 0x1512013c0270791 0xf8c3dd43c98b02) (w 0x19f407487068a8b 0xaec126831290cb 0x21a615f826090cf 0x12c20e2c18f0389))) (q (q (w 0xc6c19b44b188fe 0xce618d8338866f 0xcea0e3c18f038d 0x11f424c431b8636) (w 0x7e60c681f88677 0x122224cc0c50f45 0x62c0db448988f2 0xc8e18a8322836f)) (q (w 0x128a250c47b0941 0x6240cc44a388f6 0x6760c4819c8333 0x1ff20cdc1890335) (w 0x5e43df47a381fa 0x163611b858c8f7f 0x228dc51b0001 0x146400045138a26))))) (q (q (q (q (w 0x7862ab81e08003 0xd4a0fbc55f03ed 0x165c1a945198b2a 0x157e2cd83528aaf) (w 0xd4a2cac59d06a5 0x17d40fb43538b3e 0x14b62ec852c83ef 0x150a29dc5bd0a75)) (q (w 0x160429745438b02 0x14662f685188a5f 0x782289c5ef0a25 0x17bc2ab41e18bde) (w 0x15262ef85488aaf 0x22c0c5df0b09 0x17342af40018b9a 0x14fe2d8853e8abf))) (q (q (w 0x16ba2c2c5b10b0d 0x16c428d45878b62 0x16562d885948a37 0x4a2b8c5730ae1) (w 0xd6c00945738e62 0xc6618c801286b7 0x4a2cbc6930025 0xd7c009435786ae)) (q (w 0x166e392801286bf 0x4a2cec70d0025 0x1d04009459f8e7a 0x16c639a80128b5f) (w 0x4a2dec7290025 0x181c00945cd8c4e 0x4e32680128bb3 0xd82008c01106c1)))) (q (q (q (w 0x1c1b045df8d2e 0x360068360800f 0x15ca1b0c6ab0bbd 0x61c2cb45738d56) (w 0x177e13e87a28b2f 0x16722cdc69b0b35 0x1adc2cf459d8d1e 0x16be35d85ae8b3f)) (q (w 0x16f22d8c6af0b61 0x186c2e645bd8d3e 0x17662ff85d88b9b 0x1632009c6410025) (w 0x4439c458d88d2 0x17b63c18007001a 0x98a2f7c2d90f69 0x104400645f58346))) (q (q (w 0x178c17f45ff8816 0x189e19786e48c0f 0x562326c1a104c5 0x56403f815700fa) (w 0x90412582de80fb 0x24a03fc313061e 0xd2a0abc2150436 0x209c1e141598742)) (q (w 0x92c12081ec85bf 0x92e06c85148483 0x1a4e1cb839d06a5 0x12fa34bc0ad0219) (w 0x8d418146ab8fce 0x11e423d84b88e1b 0x62c0c481cc8e4b 0x16542e484888313))))))) (q (q (q (q (q (q (w 0x1c2417686688913 0xb94173867e8b93 0x2040b342e78b92 0x600085308b93) (w 0xf1a298c1af089d 0x29c28d472981a2 0x34008859c8e63 0x6b41384735800e)) (q (w 0x1c00685ae835b 0x11ec25b473d8f16 0x384125474188f2 0x1e8e02c810a8497) (w 0x1e523dac1cb0215 0x9dc13047e789b6 0x600080b68ffb 0x2de1bf83810895))) (q (q (w 0x17aa3fec2bf0ff9 0x106433e48278a7a 0xafc27644198f2e 0x9dc15f825e90d7) (w 0x2a405383fc84ef 0x16642af85150b56 0x13dc27d871a8153 0x1c84282879090db)) (q (w 0x13fc3cb486d90da 0x21b6436878f0e3e 0x42c413c82709c9 0x21c602c834890df) (w 0xb5615182d505fd 0x73a024c0491051 0x1adc42540218042 0x178c2724829857e)))) (q (q (q (w 0x1c6439a45e38606 0x124e24984ec8e6b 0x212e04383ad012d 0x156a439c4f709dd) (w 0x99243ac2230456 0x342de48778592 0x21e63ad8011000e 0x10aa43dc2ad0cb5)) (q (w 0x1ea413745b78b6e 0x7b4407849290fb 0x21fe18e83468927 0x1cf232bc2c90cad) (w 0xeda39ec78b0022 0xe7c21543838706 0x93412181ec873f 0x4400685b0849b))) (q (q (w 0x21f42ba48818efe 0x22162df842a9107 0x221e0c881af0399 0x13aa444c07502a5) (w 0x20404944918922 0x2236025810a9117 0x37606e82d904dd 0x112a05bc0b70851)) (q (w 0x2de05b837d06f2 0xde618b83150685 0xdf604c8025012d 0x17a2447c49b0899) (w 0xe8c21448918fa2 0x264012807a9127 0x35c13a4025812e 0x225e28184ea912b))))) (q (q (q (q (w 0xcbc40648998916 0x17de2fb8424901b 0x48244dc49709d9 0x1e943cd489d80c6) (w 0x22861d384be913f 0x1740b780f1023d 0x12f42eb842a823f 0x219c171830e8baf)) (q (w 0x46c01c81209147 0x2296039809a8073 0x1af23f4c7e908a1 0x69c21f48a789a2) (w 0x119436841a7891e 0x22a62028428891f 0x22ae06180630231 0xf62456c0d31071))) (q (q (w 0xb0c2a048af865e 0x22ce07283d49163 0xf5406d80e30a39 0x90418548b586a6) (w 0xf741e3430b82ea 0x22e63d283d6916f 0x17da45dc21709e9 0x9b245ec3f10802)) (q (w 0x3941eb48bf8316 0x230e02a86049183 0xc5c1c983b5068a 0x230c08548c5862a) (w 0xf1401583c69187 0xb7e16f81068057 0x13d2463c0af020d 0x8740b348c98952)))) (q (q (q (w 0x10142fb48cb89ea 0x133c39145f781d2 0x1cea467c3e3119b 0x134436e48d1899a) (w 0xc5c23285c691a7 0x171e2f48591062a 0x171c46ac46509c9 0x13ac27b873e8b8f)) (q (w 0x171e2e387330916 0x175646085d509c9 0x140c46bc3b50865 0x236e143826091b3) (w 0x13d246ec2870be9 0x238625388df8822 0x238e14481710235 0x99a472c2c309dd))) (q (q (w 0x13d2473c1a30506 0x106c27a48e9882a 0x1e9446044a7894e 0xb0427648eb8bc2) (w 0xf7446648ed892e 0x23c6245843e91df 0x46a479c49509e1 0x1a408c48f58306)) (q (w 0x129426248f782de 0x220e44182fe91f3 0x230247dc2330601 0xc0247ec5c50a3e) (w 0x15408548ff85b2 0x230e0bb88c29203 0x21a2481c0c7078d 0xafc4734869850a)))))) (q (q (q (q (q (w 0x2346468873691cf 0x1cfa482c3e31205 0x51c277490789f2 0x141c0c184309213) (w 0xde423287329217 0x10c21bcc393118a 0x23bc1f348c587da 0x1cfc20a843291df)) (q (w 0x1cec33689071186 0x15bc07284cd01ba 0xc5c46085a90a7a 0x23042d2858f06f2) (w 0x23bc18b83dd0e4e 0x1fe21bcc6f50206 0x1cec36e85a98a0e 0xde438584cd09a2))) (q (q (w 0xde4467862486f3 0x133444c873a86f3 0x1c2e20483ee8dbb 0xde426783c70e45) (w 0x1c9c26d873e86f3 0x13942f087a51182 0x119418b80cd0c4a 0x1b743998379119a)) (q (w 0x102c1f743798dea 0xe141c384f48c4b 0xde61bc88d2870f 0x12f236ec36f0789) (w 0xcea37ac239074a 0x202c2bc48c38406 0xde61bc8736919b 0x26a467c2c50975)))) (q (q (q (w 0x13ca1d9c3b300ea 0x115c27248d38592 0x241e15385e291df 0x2096407882503d9) (w 0x1cdc1bc85c70e55 0xf7c1e3437991a2 0x1cfa395c0cd0b8f 0x13ca468c37909ba)) (q (w 0x13dc275490d8a06 0x13aa488c48b121f 0x334131491389f2 0x68c05d8262922b) (w 0x246613c8260922f 0x166a48dc2790be9 0x1d2c00680070022 0xa6e178829a923b))) (q (q (w 0x93c12281ed056a 0x1f8611e87e0849f 0x13c2324c2c90c91 0x442e6491f8572) (w 0x17363198007001a 0x209617982ef1049 0x1dd209bc299026d 0x9ba14cc45f08ca)) (q (w 0xa540f6492181ca 0x13bc27582031247 0x1dfc0038880924b 0x4de09b81609103) (w 0x152407581ad0331 0x5862ad85590a36 0x6b610e838f0961 0x8d42fe80690d01))))) (q (q (q (q (w 0xcbc227438f8472 0x133435844b18316 0x24a6069864c924f 0xf2a34cc4cf0d31) (w 0x137435c492b8872 0x2ec0648596925b 0x17842e084b08177 0x24be41381068b2f)) (q (w 0x1a02498c0cd0d31 0x1134351493388d6 0x24de26d86b8926b 0x24e623382350311) (w 0x23c622b81a311e1 0x15ae2b585c30899 0x170e35885450d31 0x1a6623288f10d59))) (q (q (w 0x24dc13880e50d39 0x1a64499493b8316 0x1784499c4e50d33 0x186449d893d8f52) (w 0x24b434485c31277 0x24fe14187f08b87 0x1fc22e1c5c30d61 0xafc2794941857e)) (q (w 0x24de49b869c89e7 0x24dc072893d04e1 0x24b434486b10c32 0x118425849378316) (w 0x170426c86a30963 0x136c34e89330bc2 0x24dc14386810d72 0x170425849378d62)))) (q (q (q (w 0x23c42cb44b18bc2 0x136c34e84b10d02 0x1ac449986b10d72 0x12c426c86a28963) (w 0x24cc35844b18d72 0x1a6634c86b08b2f 0x88434682bf0619 0x1ab449b81891272)) (q (w 0x22fc16885550962 0x1ac42cb85eb0ade 0x62634c892d0d12 0x17f40dd80bb11ed) (w 0x8841c7823903aa 0x61c14e880f0bc6 0x12c435689370d52 0x1a640c5827101ae))) (q (q (w 0x19840c486810346 0x17ac2b788bf05b2 0x24b434486b10b2e 0x2ec49888da8177) (w 0x2ee35881890d02 0x1a0405d89410d19 0x1a7205dc9370312 0x24ea0c4c0e509b6)) (q (w 0x1ac449686890176 0x178c240879c8177 0xc3611c83a7097e 0x1ea42f084e50d61) (w 0x12c63f88680871f 0x165e05d84fb0d71 0x17ac2aa89390961 0x1ac42cb868d09ca)))))))) (q (q (q (q (q (q (q (w 0x126c25689348963 0xfe42d646998316 0x10a421583d107d6 0x113422780b7096a) (w 0x1a6410f81bd0d46 0x9c433082d1010a 0x1a042fe879905fe 0x15fc2b785c10fa2)) (q (w 0x17a411082350472 0x13942f185eb0bc2 0x1a9c348818b0d62 0x203c164863f0d72) (w 0x165c34684b1053a 0x24b434486a9030e 0x186205bc5c30d42 0x24e434082870312))) (q (q (w 0x1ac427285eb0aaa 0x9c435c84fb0d1a 0x1a240c580b7071e 0x1ae205bc0bb125a) (w 0x2ec05b86ad09ee 0x1ab423286b0816f 0x2ec05b86b909ee 0x2ee14388f6816f)) (q (w 0x2de05b89270d69 0x219c40d82e30bc9 0x8fc42441879146 0x62e1f183c68313) (w 0x1ac21c7c3850869 0x19c090444d89a2 0x113434244b18512 0x13ec47640b7816e)))) (q (q (q (w 0x12d613c864c889b 0x245a2cbc4f711a5 0x21b43de45ad850e 0x122623c84888b87) (w 0xef20c3c4ff030d 0x1cc21dec3bf06aa 0x235a1dfc0b7015a 0x3042fa45e589fa)) (q (w 0x4240a288c08bfb 0x5160728059065e 0x186619780db07ad 0x178231fc7b3020d) (w 0x39408445a38b46 0x1c1c26e87968c9b 0x1a0619783d68cc3 0x9c2342c8b90b65))) (q (q (w 0x83c251468981ce 0x6760f7819c841f 0x482346c0c91139 0x1d8a090c3e30306) (w 0x1e0a348c67f080a 0x3342fa4699899a 0x102350c2850d3b 0x87610e84ab066e)) (q (w 0x10ca19bc38f0861 0xf741e2438f875e 0x12f40f88488875f 0x80449146a3896e) (w 0x1f940a6814f0436 0xeac003414d82c6 0x125c275421b8762 0x10a41b384248d4f))))) (q (q (q (q (w 0x143e05b850e8d53 0x1472289c0b70a25 0x2dc28a451d816e 0x146e05b851a8a2b) (w 0x1f22adc0b70ab5 0x2dc2ae407d816e 0x156605b85588abb 0x1fd20f0c0b703c1)) (q (w 0x2dc43a46ad816e 0x2a605b80a88d63 0x92a000c0b70001 0x2dc45a424b816e) (w 0x2de05b81608d6b 0x18420b0c55f0b55 0xe8425e455f8746 0x1ae628e83528b57))) (q (q (w 0xbfc18182d30d61 0x17e62fc86348e63 0x1ece0c183e10869 0x80e102820302a5) (w 0x16623dec27904bd 0x1e23fac4030802 0x1f743cc4079840a 0x1ae2102c2d904de)) (q (w 0x9e4494426f863e 0x34e06983ca863f 0x13b23eec4d10f05 0x13343c3486788fa) (w 0x2276066826090eb 0x3343a5c4cf0e95 0x22d634c87869147 0x9b245fc4d10dd1)))) (q (q (q (w 0x1f7437448d3835e 0x1e1c43586e88fbb 0x21ae23e84cd09a2 0x74246bc4dd0f15) (w 0x13ec43348ed835e 0x219e0f487871052 0x1a643c384fb10d5 0xd0a435c78b0f06)) (q (w 0x13643c548f1865e 0x245e23e84ea91ef 0x2042491c0e707a9 0x1344374881188fa) (w 0x24a60d08572924f 0x1e0a496c4db0f15 0x3141674931924e 0x7ac0f2825f04c6))) (q (q (w 0x884168830083cb 0x10fa0f5c86b0e32 0x15540e6819108fa 0x139438085eb035e) (w 0x1b3c230822111ae 0xb3e49888f70ee6 0x24c619a80eb07ad 0x1e0a499c79b0eb5)) (q (w 0x15fc0f542cf859e 0x24ca0f5c4e50bd6 0x11fc27a84db07fe 0x13942f087a503d6) (w 0x115c47b87730f06 0x1e742f141eb859e 0x88423e87830a1a 0x130421084570e32)))))) (q (q (q (q (q (w 0x7ae43582cf03d6 0x7ac3b384f91169 0x7ac48b887483d7 0x1640e941eb8f06) (w 0x130614e8302859f 0x2252435c3ff0f35 0x7ac3c5489585a2 0x22d62ae85d083d7)) (q (w 0x248247bc49f0d59 0x1e9434040f781ee 0x204640886ce9267 0xc8a49ac03f0671) (w 0x10aa49bc51d0b12 0x24e61cc834b06d2 0x1e1c3bf84f70f15 0x13ac3c3493b8d32))) (q (q (w 0x1a6623e893b0d32 0xc0c14e847d09e1 0x24ee27285eb0afe 0x244a49ec0590695) (w 0x22cc380494188fa 0x22ce26d84dd0eb6 0x9c40d784d90ee5 0x136c3ad870101ca)) (q (w 0x17ac2b7878b09ba 0x1b3c233863309ca 0x14724a1c6990f06 0x249a06dc0db01c6) (w 0x22cc3c5451d91de 0x250c28e85e10f4a 0x1d6a28ec7830c66 0xe8421448b3925a)))) (q (q (q (w 0x1e2a477c5e90fa2 0x1d9c3c3891709f2 0x3940188270922f 0x11dc05488168063) (w 0x100c34c86330e5e 0x147600c851d0802 0x10ac1fc865709e1 0x1472493c47d073a)) (q (w 0x394083810b0062 0x14f42b788d70e02 0x17a43e889270bd6 0x245c319878309ca) (w 0x22fc45986990f0e 0x1a643c184650f06 0x1e0a28ec783099a 0x21d2319c51d1146))) (q (q (w 0x1e0c3c587671282 0x1e0c23588108d33 0x227c2f0476788ae 0x221c3b9481189ca) (w 0x1e0a443c4d904ca 0x1dfa451c2351276 0x1e2c23e88a3121e 0x13d443587729147)) (q (w 0x1e943c5847f09b2 0x11fe3c184e50bc2 0x17ac2aa88870f15 0x1e0c46b870109ca) (w 0x11fc16882fd053a 0x10843bf850d046a 0x18cc27285eb0afe 0xbf634c87830e32))))) (q (q (q (q (w 0x1e0c36788a310e9 0x13c41f9865688ff 0x10a421283970d5a 0x249c397847d08ee) (w 0x100435646578d32 0x8c416986570806 0x11dc2f182ff0416 0x249c2f5857f0e5e)) (q (w 0x1c0427285e90fa2 0x1e7434c878311ae 0x79232bc6e908fa 0x2ec07680f11252) (w 0x19dc2f182390c16 0x13942f5856f0bde 0x1c6431988d70e02 0x79628e82870f06))) (q (q (w 0x1b3c0f2829d11b5 0x1dfc32b82fd0c66 0x79638c86e90a3a 0x71a17ec47d121d) (w 0x6840ee81d508e2 0x2ec07680f10ae6 0xa1c0f581e900d2 0x224c34c40bb8a3a)) (q (w 0x71e1fb839e8343 0x82c11782d30d59 0x1cbc23b85e305fe 0x1c0427285eb0afe) (w 0xc020f4c78311ae 0xaac2ae822705ae 0x71c1a981e90546 0x182c0d084030802)))) (q (q (q (w 0xbf43c386330176 0x17bc33b81e508fe 0x17a42bf856f0fa2 0x11dc38c84e50bd6) (w 0x1e2c3c186990e5e 0x2ee37488d70e02 0x1ba405d84cd10cd 0x145205dc78b0f06)) (q (w 0x134405d41a181d6 0x181c27240bb8f06 0x1d2c395851c838f 0x22fc05d875b0f06) (w 0x1d9c3ee40bb8f06 0xdec25e40bb8176 0x1ffc3bc41e58702 0xafc32441e98ca6))) (q (q (w 0x89e16487da83d7 0x6760e7819d03a1 0x1bc20e8c239097d 0x1bea117c6d909ba) (w 0x8d439242fd89ba 0xe7e26e870286f7 0x82238c7c50c3d 0x9ec38340218032)) (q (w 0x89c32344778c72 0x20402042278df6 0x11f63d8839e8083 0x1a4c1a9836b097d) (w 0x12f6283876e88ff 0x147627d84f90e25 0x12f628e84bd0e41 0xf5a28ec4fb0fa9))))))) (q (q (q (q (q (q (w 0x1341a3457381ce 0x6bc228404d8662 0x182e14e86aa8c0f 0x18ce37884d90dc9) (w 0x192631d88690e41 0x1bc232bc235097d 0x2ec17146498c92 0x7b605d81ec85c7)) (q (w 0xae2170c0bb05c1 0x2ec15a42b98176 0x19de05d881a856b 0x7e234cc0bb109d) (w 0x2ec43141f98176 0x1ba605d880e8d9f 0x1a380c0bb1085 0x2ec03f40078176))) (q (q (w 0x1c6605d884480ff 0x32120c0bb0481 0x2ec008400d8176 0x17fe05d85fe8023) (w 0x932249c0bb0925 0x2ec0c3424d8176 0xc2e05d830a830f 0x2492397c0bb1049)) (q (w 0x2ec3f0474b8176 0x93e05d824e8eb7 0x86a3b3c0bb123d 0x2ec0a6421b8176) (w 0x128c11284be8177 0x3b42cf414d896e 0xbf617e876e8ee7 0x197a3bfc0fd04e9)))) (q (q (q (w 0x156a323c64709ba 0x442cf478385ae 0x1e2e15d82e28f0f 0xc3c189824705c5) (w 0x91c159875a848f 0x1a1c33381710ff6 0x2322123c28909f6 0x1d6e374831385ee)) (q (w 0x59a3e2c2f703d9 0x22e078808b026e 0x110209bc06f0059 0x343c347dd88de) (w 0xa942ad4787800e 0xb2446d429f853e 0x13d40d681668fc3 0x203e0f684d905e2))) (q (q (w 0x203a40dc2f71195 0x5cc40d86e91136 0x206c407482589f2 0x210e15c84ee901f) (w 0x1d6e27b875b10e5 0x1f723dec1a30f79 0x21404947dd8346 0x116022810a908b)) (q (w 0x53c039812b03d9 0x1afa427c2b902a6 0xbbc0f6486389ba 0x13843bd42ef85e6) (w 0x21a6238862290cf 0x1c008800d0025 0x12443ad84170836 0x2ea009c64109ee))))) (q (q (q (q (w 0x1ba427740bb8252 0x19c2d685d88c83 0x9b22ecc06100d2 0x9b6251820f05ae) (w 0x214e15c885303d9 0x9d407e80f90b39 0x246437481b905e6 0x1dfa179c68f096a)) (q (w 0x3c408c41bf837e 0x3b405d44b580c2 0x19c2d6859e8177 0xc84137477f80c2) (w 0x2ee00780ba84df 0xc86374821503a9 0x21ae0e0846f03b5 0x10ca43ac8030dd1))) (q (q (w 0x145c0f643a98752 0xd9c1a1451785de 0x196c058863686cf 0x97612e83208163) (w 0x133c190c4dd0f29 0x3b40788738910f 0xeac1d885ec9137 0xa6e14d81ec9147)) (q (w 0x19ea290c5211181 0x105c2f648b38bee 0x230601d8738917f 0x232e2458473087d) (w 0x17fc0ea825d1175 0x13ac37484950376 0x6ee27c81a30fb6 0x6ea091c2c90245)))) (q (q (q (w 0x17d4064873900c2 0x6ee35985ad0f2a 0x77410986e90fe1 0x39c13741db83b6) (w 0x16843d283c307ae 0x100420185b50b66 0xcbc1d187cf0856 0x4743bb860f014a)) (q (w 0xbc030886b023e 0x16b443087391136 0x68c091865b07ea 0x1dac1f283f51166) (w 0xf04091865b0376 0x68c1e7870506f2 0x48e1978522805f 0x1dda0ddc4d90eee))) (q (q (w 0x20fc197825d89b2 0x97c16487f18cb6 0x133c31b81a30f2a 0x134c3c98705005e) (w 0x76a017c887099e 0x42a0edc1a3100a 0xccc3e348058062 0x1b6a199c403072e)) (q (w 0x1bb241fc6450586 0x2c2017c02f099e 0x218626780a510ee 0x1e5427c87ff0fe1) (w 0x133c3b587930c6e 0x21ae11483008fe3 0xb2413280a50375 0x6ee0d183f50cb6)))))) (q (q (q (q (q (w 0xb7c29e833d1109 0x6ec43081070a46 0x18dc07287950346 0x134c3c987f1099e) (w 0xbc3ec88870e0a 0x133c37681c9099e 0x6ee4998532805f 0x17b216fc1a31195)) (q (w 0x22fa19ec40b0822 0x12c08445238836 0x1dce07887728213 0x16ca3ecc4d7005d) (w 0x3c42d847f1913e 0x21861d3842a8b63 0x17b243bc2390601 0x1f4c43b4885892a))) (q (q (w 0xb4c3c14887874e 0x22ce24a84ea8f07 0xb8a45dc01b04b1 0x15c2d348bf889a) (w 0xc4415982409197 0x1fe172817500fe 0xfba0bac31504dd 0x7b2137c40d118a)) (q (w 0x135c37640898112 0xfd61fa865a85cb 0x1dd2462c4d90f29 0x1e5246bc6cb08ce) (w 0xafc17245418a82 0x9c22a0c4cf0a82 0x138435f42718ad6 0x236e26782e48ad7)))) (q (q (q (w 0x15062a084cf0e39 0x1f12487c2451091 0xa5416647c585e2 0x24662408656922f) (w 0xc0a47bc49d11ed 0x30c41147d38fa6 0x1e61bb80788187 0xdea015c3dd0055)) (q (w 0x1184476437788ce 0xa6e15a829a86f7 0x22a179c7fd05e5 0x11ec47b408b8012) (w 0x876252821c8ffb 0x11fa411c4151049 0x9e41794315862a 0x22e1ae808a85e7))) (q (q (w 0x87205cc0b90175 0x1c9418a40bb8432 0x87602c864c8433 0x124a18ac4170b99) (w 0xb6413942f185e2 0x63e0c786e884e7 0x11fe1cd80530d71 0x17b2249c0550219)) (q (w 0xc4c42145cd895e 0xbbc42e85168c9b 0xd0c23f834685df 0x24443ca434788d2) (w 0x1c1228bc78d08ff 0x1c963ca86b989ba 0x128a412c45d0399 0xb4c16b832d116a))))) (q (q (q (q (w 0xf4c2d5865703ea 0xb1418183010f36 0x16cc2dc857f0f4a 0x8d423484290b7e) (w 0x182c181485d8742 0x164c2c8857f0bb6 0x100c2008175068e 0x1e041d0885d07a2)) (q (w 0x150411a84690e6e 0x1daa0bac0eb01ce 0x19ec31b81751046 0xc8438280e901ca) (w 0x1e5417286b301ae 0x21721a3c5170966 0x15722edc5410f02 0x8640fa82d305ae))) (q (q (w 0xb1418183010786 0x16d42dc857f0b42 0x866215881d0b7e 0x13642e989330eed) (w 0xb242788481097e 0x100410c83a107ea 0x1e041d085db0806 0x8d4234879505ca)) (q (w 0x1b4c1a385170a82 0x1e9c12e42198e4a 0x1e5439286d3068e 0x1b4c0a2825c868f) (w 0x10c20a2c7950e4a 0x226c06488390222 0x13e435981731046 0xcbc0d782728787)))) (q (q (q (w 0x19ec139c4d90eee 0xffc0a286370786 0x1c9410c876b068e 0x1e5417285410da6) (w 0x1e043ec85170966 0xcbc0ba8510828b 0x1c144628777035e 0x1b4c488878d09ba)) (q (w 0x14820bac76b0f2a 0x10ca10cc1af065e 0x1ffc37643478756 0x51431b80b10166) (w 0xeae44c81748167 0x1e540ba84150785 0x2ce05983ab05ca 0x19ec26e82730e09))) (q (q (w 0x1e542a086d30166 0x2cc27c87948167 0xb243d740b382ea 0x2943e480b102eb) (w 0x2c605981c9028a 0x17d2139c6e904c1 0x51405282e50162 0x118436840b18166)) (q (w 0x119c3b440b388b2 0x11ac24741458d92 0x2c626780b085cb 0x1aea07ec0fd0b5d) (w 0x14dc08343ab89b2 0xfd626e87908787 0x16423588270219 0x123e26c86f088c3))))))))) (q (q (q (q (q (q (q (q (w 0x1bc228bc4d10dbd 0x11ac272453789a2 0x1686268861e8a83 0x174e28184f70edd) (w 0x2622edc08702cd 0x21e0438167070a 0x7b2305c4d10dc5 0xaa42ad4215842a)) (q (w 0x136438447c98542 0x208e27086208fb3 0x209e2f5853d020d 0xc0a41cc4d90ea5) (w 0x7be152825903de 0x236207bc2d901ed 0x4418c485d82ee 0xca41928361001a))) (q (q (w 0x2316268874e916b 0x1b621e9c31707a5 0x23bc46a48d989c2 0x2de0c980b691db) (w 0x2da477c4d90cbd 0x1e5205bc26906f2 0x20f247bc4d909a2 0xbdc10f483d8422)) (q (w 0x12b40de823f010a 0x37a0dec16b109e 0xd6420f40df81ca 0x224440b435586aa) (w 0x23dc247441f91aa 0xb3614b82cc891f 0x1ab2256c16b109d 0x8d43e9484f87f2)))) (q (q (q (w 0xe4c32b491f8742 0x249627584350902 0x180611a82390c01 0x241c300885f0da1) (w 0x32c3db49078302 0x249e04080948f6f 0x12d2041c0830125 0xc641e242898512)) (q (w 0x1c00884b586c2 0x231646286de9253 0x662459c8b30a45 0x2bc31f4199803e) (w 0x20240b3463f81ca 0x21e042808702be 0x17ba279c4f30de1 0x15430748098f52))) (q (q (w 0x1c06a83ca80ab 0x35624a88b50022 0xd22496c2f70e95 0x3343d048219042) (w 0x24ee20d83128f43 0x1672175c2eb11bd 0xc6c1c841bf837e 0xe4615f893e8637)) (q (w 0x24a22cec4d10dd5 0xf8c485840b0bfe 0x14822ffc913092a 0x13643728627035e) (w 0x134443486bd045e 0x17fc17282fb09ce 0x240c16648df8f86 0xf8c3ed86250a8a))))) (q (q (q (q (w 0xd7c02e8082859b 0xbae25782ea8107 0xbac36784d10d0d 0x245a481c7db0f86) (w 0x10b40bd83870a8a 0x242e20883e3066e 0x11c2494c2bf0a6d 0x112a238c4e709a2)) (q (w 0x189c27a849b11fa 0x1a1c26c82e30dca 0x112e3e186a709a2 0x112c47ec4d1045d) (w 0x136414c444b8f86 0x35420584710896 0x244c45887c30bfe 0xb34485888081ab))) (q (q (w 0xf12225c6a70fb6 0x137437b43c5916a 0x17fe231821888e3 0x1ac2121c2430d9d) (w 0x1f2439846b18b2a 0x24fe1fc842a9103 0x88c18049418732 0xbc2440c88105ae)) (q (w 0x229a178c4a71276 0x2444378493b857e 0x25c10080249287 0x13d417b866a804b) (w 0x1afa04bc3ff080a 0xe7426e86ad05a6 0x1b3436886d70462 0x12e2335c20b0d86)))) (q (q (q (w 0x122435682118422 0x24ee49d86c0928b 0x1ec438d82bf0b39 0x24a649487208e37) (w 0x181e30383d104e1 0x22fc0d784f50936 0x1b6c3438633045e 0x13942f085c109a2)) (q (w 0x181a319c3ff08ce 0x25c38a849b035e 0x1a3c3ea81ed09b2 0x1a9c31982bf056e) (w 0x119c27285e10b82 0x136432940979252 0x7ae0f5883e8c0f 0x24ec38d809711d9))) (q (q (w 0x961db8024812f 0x184a04bc09709dd 0x18ce3c8885b1142 0xe542ca8731073d) (w 0x109421486a907e6 0x17ac2f4857f0fa2 0x1ffc32c82e509ca 0xa7404b84d10dd6)) (q (w 0x1ec4368877d0e66 0x35c0b7880e8d1f 0x6bc2f1827110be 0x136424d87750166) (w 0x1abc353892d09ea 0xfd433c87030da2 0x25c34783ff080a 0x9c63d88791053a)))))) (q (q (q (q (q (w 0x14f429387b50605 0x3942f585e10afe 0x2cc26c88d68d1f 0xe7c34784e50e37) (w 0x1e4413886350da2 0x9c63d88097053a 0x13ac0b784950049 0x85c25785e30c02)) (q (w 0x1b2c27a80b3035a 0x101433284d905ee 0x1ffc37488ed07fe 0x25c3d884d10d7a) (w 0x1b5c3418271053a 0xf6401a83be804b 0x14f43d285270f5a 0x8c43c185eb0bc2))) (q (q (w 0x3942f181c709ca 0x1ffc321871b10c6 0x1b34361829d114e 0x1f4449f40358c3a) (w 0x19ac16985e90d5a 0x178c0e384e50462 0x1ba432182090e36 0x137435f88a70ffe)) (q (w 0x9401a84030802 0x1b0c34186cd0dae 0x9c414e80970f62 0x8d423385e2804b) (w 0xa7404b8025006b 0xf2a012c4ef04e2 0xafc3054097819a 0x5142f140b3804a)))) (q (q (q (w 0x2cc3898235053a 0x9436487b10ed2 0x8c43c1402589de 0x1aaa059c30305fe) (w 0x2cc14e87c90452 0x100c20081458b2a 0x1b0c1d088ed1282 0x13dc36b41ad8d9a)) (q (w 0x1f2441e84f084e3 0x149e2f18301053a 0x2b40868017027d 0x1aaa00bc5430a7a) (w 0x149c14e8595073a 0x5c036410d8bc6 0x24fa036c2930282 0x5841fe4141873a))) (q (q (w 0xff646c86e482c3 0x1a5a300c05d0231 0xddc3be404f809e 0x190e12288f88c17) (w 0x1996154822b0605 0x17ac2bf83f30219 0x43627285e7058a 0x9436084fb0dad)) (q (w 0x14c191466b8842 0x169e1d085a70686 0x53425181df0911 0x160c2e585a7065e) (w 0x1a8c23d85190aae 0x17a42c888d10742 0x160e27285e7058a 0x169e201840110da))))) (q (q (q (q (w 0x9427388ed10d9 0x2c427385a70842 0x169e3358421004a 0xb9c161827f0615) (w 0x1a4435d86330e12 0x1474390863b0cbe 0x784289828f0d12 0x72c197814d0b96)) (q (w 0xd0c026893d00a6 0xd441a683cf1272 0x5042598405069e 0x12fc116822506d2) (w 0x21b41ce842b06da 0xb142d384e70d52 0x179c2b785910fa2 0x9427285eb0bd2))) (q (q (w 0x19ac235866b0842 0x12040c88442809b 0x216425f81d3063a 0x1b920a6c23700ae) (w 0x22041cf41cb89a2 0x1b443be82258b2a 0x23442f5857f1222 0x10941f988ed1282)) (q (w 0x1f442148395009a 0x1c22116c4e50bd2 0x220444f828f90ce 0x8b43c485950dae) (w 0x109421483f3072a 0x17842f5857f009a 0x17a43e8894111a2 0x6b435f422d89ca)))) (q (q (q (w 0x15fc02686d109ba 0xb142f487d10bd6 0x6b648884e50bce 0x6b42c1860b0449) (w 0x13405884e71222 0x179c16285eb0afe 0x17a43e8894111a2 0x8b4200840309ca)) (q (w 0x6ac2508450835b 0x1cbc37482750412 0x1fbc378827b04c2 0x1aec058832f09a2) (w 0x1c2443380f30b9e 0x1e2425985951102 0x6b428586d70d22 0xf3c11684030802))) (q (q (w 0x13417d8421004a 0x17842e085eb0afe 0x17a43e8894111a2 0xfcc21240f389ca) (w 0x122410841ad8802 0xaa4150855d0423 0xd434983970602 0xb142f5857f046a)) (q (w 0x1f4435484290bce 0x1f22112c4e50bd2 0x1dd2108c2a90422 0x1e943cd822d89b2) (w 0x59a173c4f70bc2 0xbdc04287bf0b62 0xe4c1d1860d095a 0xc2e0b480b90d5e))))))) (q (q (q (q (q (q (w 0xda41a1832f0459 0x19e4185842b02c2 0xffc2018401080a 0x1df432c80c705ce) (w 0x9405884e709ee 0x17a43e885910842 0x8b607988d109ca 0x190a173c809051d)) (q (w 0x1dec06384ad08da 0x197c35d867f0c26 0x1e6c173830b8916 0x142c07987a50746) (w 0x1784210802505f6 0x1f442148393009a 0xb9e11684e50bd2 0xdf404c805d0b5d))) (q (q (w 0x184c2568245010a 0x5a435d83930746 0xcbc1d6830a848b 0x1cf402b83430c26) (w 0x5841b1893906d2 0x31c05c82450856 0x197c3c481690ad2 0x100420286d70d22)) (q (w 0x142c17383ff0806 0x2c41e784e7045a 0x13417d8421004a 0x13942f487d10b22) (w 0x23b4116c0f311a2 0xcbc26c86ca848b 0xda432b82e78686 0x11ec351430b86da)))) (q (q (q (w 0xe84215830b02c2 0x100446880b109ce 0x12cc28582450806 0xbec2108025045a) (w 0x17a43e88591009a 0x3cc27285e7058a 0xe5402786b481e7 0x1b443be8635045b)) (q (w 0x1e941e985eb0a7a 0x8b431d42458bc2 0x91427b878904e2 0x10a40d685eb0a7a) (w 0xf4c2f487d10d52 0x9427285e10f4a 0x42a116c0f30842 0x164027835301b6))) (q (q (w 0x18ec3c482459282 0x14f427b82710e7e 0x17a43e881ad0bd6 0x91431a430b8806) (w 0xc2c39986d10efa 0x1f440d685eb0a7a 0x9411684030bd2 0x8b627280f30842)) (q (w 0x42c1ec80330151 0xa4c00b80db020e 0x8c43e486ad038e 0x1a4c2ca85270452) (w 0x15fc27386cd0c3a 0x179c16285eb0a7a 0x1e941e98141035a 0x10a41cb84250bc2))))) (q (q (q (q (w 0x5e27285e90fa2 0xf4c00b860b0449 0xb142f087a509ce 0x17a43e881ad0bce) (w 0x1afa00bc4b309ca 0x8a426e87c90166 0x17ac2bf842b021a 0x50436186cd0b2a)) (q (w 0xce27285e90fa2 0x1f24356806d038d 0x17ac2a182290462 0x50428c852b0b2a) (w 0x1b627285e90fa2 0x1b42f182110601 0x18742ca80330846 0x15fc27386c30d9a))) (q (q (w 0x1f4418681410bd6 0x13942f382c50bd2 0x251426e83788067 0xd418082a90542) (w 0x100c019860b046a 0x12cc0a0850b002e 0x9427381ad045a 0x15fc02682fb0842)) (q (w 0xb142f487d10bd6 0x5e07984e50bce 0xf54072879b051d 0x18ec27285e10f4a) (w 0x3941cf403389ee 0xcc285863507aa 0x3cc17d8421004a 0x139402685e10f4a)))) (q (q (q (w 0xda4173403391da 0x1b4420f83a102c2 0x1b0c36686d709ee 0x108401280b109ce) (w 0x5c27285e90b22 0x1b601984010806 0x2941e8887f0799 0xfa402c84610216)) (q (w 0x17ac29e8421079e 0x2a627285e90b22 0x18d2086c4f70c76 0x83a054c10d0152) (w 0xb740e684b9035e 0x7cc0fa85710b9e 0x2514349859503be 0xbba086c39d0522))) (q (q (w 0xf5c27880d7092e 0x192c33686050ada 0x43418b83790d2a 0xc0414e86ab061a) (w 0x2a411a8377006a 0x100c200840500da 0x3cc00b803307fe 0x134210802509ce)) (q (w 0x1e942f585550afe 0x13942f382c50bc2 0x10841388024802f 0x5c172801708d6) (w 0x141448884f2802f 0x23b42ce403389a2 0x622026c0170d42 0xa1c139406d82de)))))) (q (q (q (q (q (w 0x1abc37587f30153 0x1f2416b886a81e7 0x132086c5950166 0x139c40485c30066) (w 0x244429b403391da 0x1344079404d85be 0x19e4034816f0312 0xe8c019804d0c1a)) (q (w 0x2c421488ed0726 0x17a43e885e1002e 0x11bc0ed403389ca 0x19143298069050e) (w 0x13441fe404d8bf6 0x13942f087a50f36 0x626019801705be 0x1c0c3cd84e10ee9))) (q (q (w 0x13942f087a511da 0x682019c0330312 0x91c37840e781ce 0x33405441898d42) (w 0x2ca054c6670cc6 0x25042ca81a18f92 0xa1c40082090c7a 0x199c33a86790152)) (q (w 0x25040a240a991a2 0x24b427a41458742 0xd0c00e832283bf 0x224427241f38692) (w 0x84616f8942841f 0x7243dc869d0db5 0x8b61438262844b 0x2c437587f311b9)))) (q (q (q (w 0x180c0de8626848b 0xcbc02687e10d0e 0x193c0b083690686 0x234405884e7028a) (w 0x91418687410856 0x2a42f382c50b22 0x15fc10885e90fa2 0x62411284e50bd6)) (q (w 0x100c200840509a2 0x1b2026c0170066 0x1bac079860d0bb2 0x1b61c983a10746) (w 0x13437887ef11b9 0x15fc3e880a900da 0x89427285eb0bd2 0x2c426881890422))) (q (q (w 0x10142008403002e 0x137433440338066 0x7cc2c087f4809b 0x2a61a1836900db) (w 0xa0436c87eb0be9 0x2c426884dd0392 0x246a079c033002e 0x1c2426886f10fde)) (q (w 0x5c058803301e6 0x14a42b985128067 0xd0c1a4801d00b6 0x76468832f1262) (w 0x16e2ca829f0165 0x1a02079c1410219 0x394463414581ca 0x12dc1b681608313))))) (q (q (q (q (w 0x10a419f83d8837b 0x1c5c47386e6844b 0x25043fa8224848b 0x91e00c80a70a2a) (w 0x9c647388b10c89 0x7ac13887af0db5 0x2940188245048e 0x9a41bc81070216)) (q (w 0x14f43d287d101ca 0x17ac2f085e90ade 0x139c268886909ca 0x19320f5c033002e) (w 0xbc418a424589ee 0x186c27b84910eb6 0xde40d680f284e3 0x3440ba40f384d2))) (q (q (w 0xe5c079c0f30c2a 0x5c21482710c6a 0x17a43e885eb0afe 0x178440486170c62) (w 0xcc30f81eb09ca 0x186c3ad427189a2 0x9cc079863484e7 0x187c13883ff0806)) (q (w 0x15fc00b86310c2e 0x1f442f088090bd6 0xcc0f584e50bd2 0x1e9411240f389a2) (w 0x13942f487d10bc2 0x91c488877c844b 0x17a43e885e10f4a 0x13942f5853d0216)))) (q (q (q (w 0x19e42cb863c84e3 0x210c32242738cce 0x1ffc00942818d0e 0x4e27b83130502) (w 0x4c37581750cb1 0x20241bc827104e6 0xc411283ff014a 0x41c08585e10ade)) (q (w 0x39427285eb0a7a 0x7ac13484d101e6 0xe843a04013802e 0x1f442f087a5048e) (w 0x7ae2f382c50bd2 0x1e941eb848f0c4d 0x112430342718bc2 0x1f440de842a84e7))) (q (q (w 0xe842f382c50bd2 0x9c40ba865504e6 0x7ac000868907ae 0x89420184010026) (w 0x42c05280310032 0x139c07980e5020e 0x15bc1bc80170162 0x17843d285eb0a7a)) (q (w 0x6268826909ca 0x1bc2009c0330c76 0x91c32f84d102ea 0x42c05287890062) (w 0x1f4400980e5020e 0x17a42b7853d0f4a 0x427285eb0bc2 0x600b826906f2)))))))) (q (q (q (q (q (q (q (w 0x23f2009c2791001 0x63c13a40318002 0xa740e382d11006 0x6fa019c7bd04f2) (w 0xc7c17982f50182 0x1341c886f304f2 0x177c06085ae809b 0x1c24390831f05e6)) (q (w 0x107a026c04d0d22 0x16441d0832f0152 0x244438184e50bd2 0x440880b10dfe) (w 0x3e407e40a989ba 0x1a44384831f0066 0x2044202804d0152 0xc40008017079e))) (q (q (w 0x136437e403191a2 0x438480310002 0xc426e88668003 0x24442ce40018002) (w 0x72a018c00108b2 0xc629b803109b2 0x5e01882df002d 0x2018c8090bc1)) (q (w 0x13643c840338532 0x5c000803308ca 0x42e980248003 0x961978818802f) (w 0x5e2458897002d 0xb5c1698053016d 0x234c1bd8689039a 0xcbc2984033835e)))) (q (q (q (w 0x17842e0800105fa 0x43b286c909ca 0x237a026c01705ca 0x1cd2054c5371206) (w 0x1a9c24a890b059a 0x1c8405bc9130fb6 0x188c10c87d681e7 0xb9405480f381e6)) (q (w 0x229c02680170396 0x132054c001097a 0x10ca054c0a90b52 0x3cc38a40f982ee) (w 0x5c17280a90d82 0x2a600084bd009a 0x1e4448984950895 0x13043ed40f385f6))) (q (q (w 0x197a0bac23501fb 0x1bc4492817b120e 0x15fc079817507c6 0x13942f382c50bd6) (w 0x3ce17288a70b42 0xcbc36b88eb10c5 0x6f61fa8702831f 0x8bc0d88195126d)) (q (w 0x6f411a884103a6 0x164012887106ca 0x18640c788d10432 0x17ac2aa80b1065e) (w 0x17a42c885e10f4a 0x13405480f309ca 0x1872079c01705ca 0x151431a41958a8a))))) (q (q (q (q (w 0x151407e863a837b 0x6f411a85eb0afe 0x162207ec4e5032a 0x13c085832301b6) (w 0x9443883650c8e 0x63c468821900b2 0x17a429e859101fa 0x2c419784e50bd6)) (q (w 0x5c17280f30ffe 0x10f206dc0a9009a 0x3ce32b83430902 0xe6c0d88023126d) (w 0x94438884103a6 0x96197861900b2 0x184c1ff8181085d 0x3cc1c983a50f36))) (q (q (w 0x8d4012863b07c6 0x155419780b10f22 0x16442f087a50bd6 0x13942f382c50bd2) (w 0x13e417286d711a2 0x13400b847501b6 0x5d43bd40258152 0x1dd427285eb0afe)) (q (w 0x13405480250d96 0x188a00bc01705ca 0x1fbc31d4025816e 0x1a2c26e86ba809b) (w 0x41c1df81a08153 0x35648180d4816f 0x22d41e64025804a 0x13e41f1890b059a)))) (q (q (q (w 0x36e48984970fb6 0x2f4065800d0969 0xf8c06d890b059a 0x125c24a87db09f2) (w 0x9ac22840db9226 0x8b2079c5c11172 0x18b437181a3019a 0x3f6000801709a2)) (q (w 0x12f4012804d0c91 0x134444c80010162 0x1341e3402581fa 0x9417d80db07c6) (w 0x9607e84d10162 0x12dc1c980f90bf1 0xbdc20a84f50936 0x15fc16287990c2e))) (q (q (w 0x18d446a85eb0bce 0x1f6c2408641053a 0x186c31d891309f2 0x137431d40db8c3e) (w 0x16a431180db0c42 0x3f444c80250c3e 0x1752012c45f09a2 0x137437d80f9865e)) (q (w 0x117c000876f0002 0x3542d486f081fb 0x3e437940d59132 0x12f406a872109ba) (w 0x9426880fd0002 0x9407e88990532 0x1e4427c847c81ab 0x5163d2814482eb)))))) (q (q (q (q (q (w 0x153c28983bf1055 0x83418041818a9a 0x15fc0c081b70452 0x89c38441818a7a) (w 0x21d2009c6470026 0xa7417f82d10152 0x77a054c7bd04f2 0x60427c8415109a)) (q (w 0xde4345870901be 0x35c07180130152 0x5140ba822f1266 0x724000832f0c32) (w 0x17ac2bf80fd1132 0x13942f085c10f4a 0x9406a801709a2 0x9407e88990532))) (q (q (w 0x13442a286e48027 0x400987650c5e 0x1d942d481ca802f 0x2da012c0010026) (w 0x82407280a9900a 0x7a426e86e90dfa 0x13e43ed84d10dca 0x1dc439684e70ef6)) (q (w 0x1d9444c87750d4a 0x14f42b7857f0002 0x9438a84e50bd6 0xa6200bc0170026) (w 0x4c3b280171132 0x136436b40138002 0x12428d8730802f 0x23bc08380a7015a)))) (q (q (q (w 0xb3a012c0170c16 0x1e4436b8191046a 0x9414e87db04ce 0x17ac2aa853d0afe) (w 0x200427285e7058a 0xefc415851a804b 0x1e24054865e81ab 0x2a6134837901ca)) (q (w 0x37e278843b04c9 0x4c00084d90edd 0x3f624780128003 0x51602c80e510dd) (w 0xafc360862308d6 0x407e854509de 0x188c172814482eb 0x5d428385030d82))) (q (q (w 0x51600080fd0a8a 0xafc0bac4e10de5 0x3f40a2801309de 0x63e19484428303) (w 0x40c0850702e9 0x920a2c1450026 0x95c17280db01ca 0x1514134828d06f2)) (q (w 0x51417d80fd0026 0x9600088990002 0x4c27087d90025 0x6a40c74025804a) (w 0x6062b5801282eb 0x14f410e889901b5 0x5c23584e50bd6 0x294009854504ae))))) (q (q (q (q (w 0x40a280fd004a 0x6042308822802f 0x9400b80a50026 0x5e00080fd0a8a) (w 0x3f42d484d90e41 0x2a2012c0130002 0x17ac2bf856f0a7a 0xb2431d879111aa)) (q (w 0x2a637487090412 0x942a2891b01be 0x1f74000889909b2 0x36e009801701fa) (w 0x132054c4e10151 0x2352026c2570162 0x1340728791104e 0x2a43de8709014a))) (q (q (w 0x151444c84d901b6 0x4c000801701fa 0x600983ab004a 0x432009c5050e39) (w 0x11a42d540178afa 0xa5c0a38132804b 0xeea026c15b0142 0x2861ac835d0f62)) (q (w 0x10b2054c8990775 0x28621881770142 0x2a61ac835d0151 0x4cc1ed80090671) (w 0x262778297009a 0x13621889090e15 0x10c41ae84df0011 0x26026870b0142)))) (q (q (q (w 0x13626780b10ebe 0x36e38780010e21 0x1b841f782b7013d 0x11c206fc001078e) (w 0x11940e3875305b2 0xa7406f86710e9a 0x61406d83b509de 0x10c421680a10152)) (q (w 0x26268804d0012 0xf1c1f78297013d 0x10c400484ef0e9e 0x145a004c04d0142) (w 0x1ffc28b404d8ff2 0x28644c874c813f 0x37e23287b10e99 0xf7407ec4d10dc1))) (q (q (w 0x243ff809f0002 0x119444c875c813f 0x3f400085168267 0x2400083e681fb) (w 0x6e405b86f8828b 0x1b1c085821f0096 0x195c06b82210936 0xb140b38303096e)) (q (w 0x179c168857f0a7a 0x1d7446a81c70bd6 0xe4c054885d010a 0x1204277829d0866) (w 0x8243ac872709d6 0xc4c3b140a98266 0x15fc18182390eba 0x5dc30484e50bd6))))))) (q (q (q (q (q (q (w 0x1a7c374829d0152 0x1d8a054c13309de 0x71c16c86f909ba 0x4cc0548673028f) (w 0xa740a286510c56 0x3f42d480db09de 0x136c3a9409f813e 0x136026870e8153)) (q (w 0x2404f83dd0151 0x27c1f1804c813f 0x13643a3404d8012 0x1d2411a80330153) (w 0xce2aa856f0142 0xeec047801d0151 0xd641ae80331132 0x17843d285eb0206))) (q (q (w 0x13427285e90b22 0xf8c06f83e10e86 0x5cc21983930012 0x12dc3a64033813e) (w 0x77c3ad84810936 0x1a6c01986df09d6 0x37c27285e7058a 0x10cc1c9800907c6)) (q (w 0x1d4a019c09f02e6 0x2404f803307c6 0x1d4c34080a88067 0x1e94019867101d2) (w 0x1d0c06f84e50bc2 0x2404f83e107c6 0x1bdc26e87528067 0x2404f83e30066)))) (q (q (q (w 0x1b7c05886e08067 0x1b84268875e809b 0x1344026408f8ff2 0x138c047409f8002) (w 0x27c3ca408f8a0e 0x137427187f9011e 0x2c42cd408f8a0e 0x4359409f8002)) (q (w 0x37e26787388143 0xeba07ec13d0121 0x3400883610632 0x4ce1d8821b123a) (w 0x231444c86dd0775 0x10c419b84090266 0x60c28388db0f66 0x4ce28387f907c2))) (q (q (w 0x145a09ec4090011 0x116c4784145899e 0x42c00c810682b7 0x6d419a85208033) (w 0x61626a87928303 0x20ba0c7c2c105c1 0x34445b41958352 0x6d626d85ae8363)) (q (w 0x1bda0dbc4cd0b3d 0x5320dec6f90162 0x1034019414d874a 0x11743f480248067) (w 0x72e1978834837f 0x6ee05781bb020d 0x73605880010e89 0x13637080010099))))) (q (q (q (q (w 0x1ada0efc36906cd 0x2c04f81e9899a 0x7ae3598005001e 0x166c268872b0d0d) (w 0x2c002800f0b7a 0x186c35981eb099e 0x7a60f486b283d7 0x1aec26d80a10d3d)) (q (w 0x3c06f40a183d2 0x28434d800b000a 0x63414289148017 0x37e11c83028143) (w 0x6da0c6c0730295 0x6d443c8739013e 0x2c1af835b06ae 0x2c42698792813f))) (q (q (w 0x1e320dbc74f036b 0x13e400441e988d2 0x18403385bc8013 0x836201859480cf) (w 0x8661cc83f70855 0x86e04d83890125 0x144210ec2351049 0x72a112c1af065e)) (q (w 0xe543e34227880a 0x3fc2d7422d8806 0x68c29b40fb81f6 0x8be23580ff8dae) (w 0x1e52123c79509ca 0x2940d186d708c2 0x9c63ca863b0a6e 0x1e5413884d10fdd)))) (q (q (q (w 0x9ce3a985c704e3 0xf1a140c4cd0f2d 0x1e52147c75304e2 0x223c26242938502) (w 0x42c2e0822104d6 0xa742f081c70bc6 0x13c4384886d048e 0x1e441c984e309d6)) (q (w 0x10ec18e81590696 0xf743b784df0ef6 0x1d4c139863b051e 0xa4c273853b0f2a) (w 0x56402c80fe82b3 0x3fe3ca82730c76 0x8bc07f85e9048d 0x1e5412385e90b22))) (q (q (w 0x24ac3a982710796 0x13a207fc2710ea6 0x8ea0acc2af090a 0x146c2b080e3008a) (w 0xbfc105855b03c2 0x414040458606 0x1e543a980ff0ec6 0x2e60b480b881c7)) (q (w 0x10207fc329026d 0x2041c580870426 0x4de28487b0810f 0x13602684cd0ddd) (w 0x10aa105c12b0295 0x12c28a422f8786 0x83c215404b80a2 0x83e1d3842680a3)))))) (q (q (q (q (q (w 0x1f940b3812b03f1 0x80403d41f982d2 0x9e065802680f7 0x852100c4f70921) (w 0x19820fdc29503f6 0x133c3ca421585b2 0x91e266875e8477 0x9c6220882f0631)) (q (w 0x9c613881a9013d 0x18aa139c4cf0e1d 0x1b4a140c6290162 0x1d7a0f4c2e503d2) (w 0x1d3a147c74f0162 0x3c4300429389ae 0x5f60be85e4852b 0xbaa0dac4cf0369))) (q (q (w 0x102c004429f8a02 0x30e0bc80c28013 0x3fa144c1710511 0x2c40740cf819e) (w 0x8b6196822c81ff 0x1b52003c007013d 0x78c0f342af88d6 0x32606484b083cf)) (q (w 0xade05880010e8d 0xb0636a80010d89 0xb36200840302c1 0x1bba167c3e310a9) (w 0x68c37742dd89a2 0x13643bc42df89a2 0xb96000883885c3 0xb843cb42e7856e)))) (q (q (q (w 0x394266868105ce 0xb9e0d486ee85c3 0xb9c26789150ea1 0x3b405142e784ae) (w 0x2040f6859f0256 0x1cc06286b7010a 0x1f7c17b879685d7 0x168a0a4c0850292)) (q (w 0x167c3b080410656 0x59c09483ff0832 0x24c0ab821302be 0x1adc15a80850292) (w 0x52633e816f0ee6 0x54c0a4825b0059 0x55e33e816f06de 0x59c0fc81fb04c9))) (q (q (w 0x5bc35b8787070a 0x52c0fd87de82bf 0xa2c0ab815f025a 0x9a417d86b70232) (w 0x19f40b780950126 0x3140638144812b 0x31404a84e4818b 0x1adc15a8152812b)) (q (w 0x19f4042816f05ba 0xa5c0f381ec818b 0x4b605187f70bba 0x1e3a0a2c2cf11e9) (w 0x1e9c4768779094a 0x9d410f870710ca 0x19f4202803b006e 0x20a4183830500d6))))) (q (q (q (w 0x6d43a88261115a 0x4740a2876d0daa 0xde08d817102fe 0x70c22a803f043d) (w 0x23b43c780bb08da 0xc1c182880d0ef2 0xf3c2cf82611052 0x15c2af8113055e)) (q (w 0xdc36a817f0c22 0x1db40b8867d080a 0x1e4221403b828a 0x44c19481a9005a) (w 0x1d4446e803702fe 0x132c3c74037836a 0xf2c21c843b11da 0xc1c1ae83590772))) (q (q (w 0x98c14b81350612 0xdc01d80a30fee 0x5fc0b8867d080a 0x6d43a881450eda) (w 0xc7404b403791ba 0x1e3c0c387968077 0x1db435b83a1007f 0x164401d834a80f3)) (w 0x10c03c84e50bd2 0x51415780370232 0x1e4c46e81b50ea2 0x6f))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,139102516093015),(3,981897982155833478),(4,1148557008301678808),(5,163),(6,119860593524871),(8,119860593524883),(9,1157564208629350464),(11,71115989949248703876587916558055432221),(12,153933305790469),(14,56831149707677812535844767440579002384),(16,10920940888539839766533),(18,13577312605487772336169),(19,972894627769163909),(21,123709488275589),(23,761166616981053492),(24,1697904892637011999),(25,77380587521267887567216724),(26,544997681681367081),(27,41874596827894998875292531565035225175),(28,7969822190145161560199),(31,623980117259845124135687520368),(32,59847953106111429574983815),(34,239478005787934450217542915456459301486161680180330500),(36,1261038134985170951),(37,1787965337627672585),(38,117659824758836),(39,1261030437598470149),(40,544992736026787920),(42,79172890468361),(45,435580207154399965940830382033066233602094),(51,7895967656007152246870),(54,446468079780826202061856875920495798173762),(61,918838238302544004),(62,389300641935232441916208542080267184160785),(63,633901771793477301443161743505),(65,36391186522030295863961056291794813060),(67,345764107516461581816024105375965100703879),(68,6862963503626974257287),(69,67103020661321796974485639),(71,139103321989303),(74,1544881232060343651681313779501575200175749549799466524702),(79,9798992004),(80,959372835650035865),(84,140201960456276),(88,16979255381),(89,122113314206249757130063927),(91,3568500366793346693032449944603238202729480198),(92,999886538988003475),(97,846763051877277829),(98,41873866584387010935578460612499283998),(100,65289115517646879346335877),(103,7859051652060552429701),(105,117111143178373),(106,122414069709916001290829830),(109,9335016377178527531072),(110,1396151622303997977),(111,1441214007528095761),(113,17047003220),(115,14647106643980540108804),(119,689133764974657566),(121,1022571721747150195295640870967),(123,3210026235790281138201),(124,4464580496829645774873),(125,1144032513523638404),(126,673467491848306707434458718216),(127,633902377990552182424838856854),(132,1261021641035644935),(134,53171412006152339592386521244270780445),(143,7969822189595405721735),(144,68009936535594184767340680),(145,463918594066161684),(146,6936754982421794029713),(150,41875002495895020154009545261121175699),(153,1139534415212847257),(155,139104395993281),(158,9445872500154771898583),(160,1585329197751574557),(163,64681995929870143167365151),(164,513187683832466024593136172372521118564382),(166,111233277801785856627122193),(172,14020088508101261893661),(173,12101573075742046683204),(176,2515281262251981731506388558430236),(186,129756667748485),(190,9408924968812025192593),(192,3837386685925652897799),(194,16912416821),(195,77077913200372033191690400),(196,10330568524685056909337),(197,123709353566356),(198,56825896815999337094086801),(199,9334921801041160978591),(202,127557644492933),(204,1315075283132653581),(205,1315079681179164676),(206,732948758678933967724783665156),(208,1000352269977598010409148071965),(211,132506721886381),(214,1585320401255981085),(216,1013428127954018461),(218,712789),(219,14228062295),(221,3800421121490753363990),(222,1139528367697477686),(223,279807698139001511263657599014),(226,1035927981531660455),(227,544992733879058492),(229,4169428084752600719382),(230,1139533859148005463),(232,111225344855152482161532945),(237,9335097437577800917128),(239,1477237858623922246),(240,1769972931565568044),(242,13577312602189103489072),(244,16107503721),(245,1335320),(246,102266259734690),(247,11807303351597028188180),(249,99143871166979902219583558),(251,126034501461787381667758092),(256,140204713058509),(257,1067448230181314708),(258,292766964819157014),(261,56826413324834500674486412),(262,1002763471934474052089535889474),(263,12987016787982040137745),(264,139104395534388),(266,1134975280180879391),(268,193522435891277),(269,7637744768020833730696),(270,89464680079549715785760804),(274,463918594066292758),(275,4169428084752130498582),(278,53332153065494),(279,3579082725447514112020),(285,2080853),(288,869296994543485073),(289,9335137974922786513058),(290,77078356138423473780547741),(291,14362320982),(293,14647012062339038109700),(294,1085473625552068770),(295,631422264494694302494345109649),(302,17113743462),(310,110628149976019908373782583),(311,9445746396066468855967),(312,8560248616438537011334),(313,116561118437440),(315,1139516820879220900),(320,1139528367697231896),(324,7121204408210355814535),(327,139102583947384),(329,14228062261),(330,55616491376532992417734791),(332,131956831363177),(333,77075699505508196780597405),(335,1148541613930717359),(343,1134999473396588649),(346,851279847053607069),(347,1139537157682937943),(348,1139514621251829917),(352,6198664521646495924264),(354,3481969),(358,20605184110273266148139825678458044444),(359,9298172442373052661881),(362,1441220604597854239),(367,1135000025903890553),(368,12618117929806638538777),(369,1148524020670759074),(370,1139537707438628948),(371,76169115852776417241563257),(372,3416349),(373,41874353377075499425344245589978677372),(380,5152281742740121736583994464714894),(393,9445881516150320652447),(397,589328980125787105439928926342),(400,1499256),(401,1459212463857246212),(409,4169428084752130891798),(411,1153045214162182304),(413,1135039063399170220),(414,1148541615004549240),(419,9445746397715132317841),(426,1008928926440464542),(444,1491011),(445,89464975227449398050234376),(449,1080987069898653895),(451,1153061706366836926),(455,9445818456959444689056),(468,9445818456959444705440),(473,72845344589573134576918664),(478,131956429430928),(479,14942159953224739758086),(482,119861264687310),(484,3547423),(527,66528037576796),(550,140204712665261),(560,66523205148692),(568,140201960308790),(571,9297992278594801811480),(575,16980516984),(579,277331515939624790701357154348),(580,37480722203628425615786028),(585,153933305774097),(588,106115020071065),(592,1648379043718479918),(593,1648378493358686254),(595,9445881516149314142367),(598,76470978287233507569860753),(609,9445818464106941358256),(647,1751936540138848260),(649,1769950938648330244),(650,1787965337157812228),(653,1823994134176776196),(655,3514711),(656,31435871731111196889497625),(657,1148540514217484408),(658,11843318661460032880688),(662,3481873),(663,3547409),(664,13208337187766832390185),(669,3514649),(670,3547417),(671,3318043),(672,25233924137),(673,3547421),(674,123709353795737),(676,3252517),(680,3449129),(681,31435023104310517017395208),(682,3547433),(683,14499618272979467206722),(684,1783483730447679532),(685,1819512527466643500),(686,1842030525603495980),(687,1134986279256858705),(690,3416373),(691,3547445),(692,122060488827037),(695,3547447),(703,3547457),(704,3252549),(706,3318085),(707,3318111),(710,508966136084504593),(711,3481929),(712,3514697),(714,14942340130748496445506),(716,14610298737421724516418),(719,1134987379439861884),(726,99517144965267),(731,3837359667078345834504),(733,3579082725450198777904),(734,963850593599782998),(736,3383655),(740,67102393472023290447011975),(742,9408915957763271942264),(746,4464580488032411901977),(747,34156213156237184021954608),(749,67103020796430335752716433),(753,544992733879042096),(758,119860593524856),(759,1396163717603188767),(761,3416445),(762,101167217844372),(763,436899747228737567),(766,959367887847760019),(767,463918594066292761),(780,1540287703248216083),(786,140202833830042),(799,3468379729265103708185),(811,111225344855152482161532969),(816,16912449590),(818,1441187617906696221),(823,15570600045),(827,869298644079460514),(832,188023401275414),(834,194069641347094),(836,1396163716931960851),(838,65288783476248604302254213),(844,633898145016036472503902929055),(848,959372835650085017),(851,17181941933),(852,193520556818509),(854,262470492037476332793191841836),(856,2150158270771006118245676664365097),(860,17113743414),(871,1139516821281816738),(878,118761551700173),(884,1139514621721690274),(890,13577312605488242237457),(896,633883637795502616463772221585),(902,1441214007528095785),(908,633902376256405123706014400657),(914,983094),(916,118761551470749),(917,118211795656857),(924,80273342496888),(933,1153060605646979234),(947,1139540459775082653),(953,9297875169613139968124),(959,9297974257601169399932),(961,14905446628856175190060),(963,1135026966690889852),(965,9408708777335999340706),(973,188023401332823),(974,16980475965),(975,12618009843414641926169),(976,959372836119945369),(977,153934379556886),(978,3383639),(980,3383607),(981,154485544902678),(982,1261055728110739476),(984,17181942001),(987,118761551241349),(989,118761551470745),(990,103366375415977),(992,833250051756654632),(993,140204712665269),(994,1148522919883980959),(997,14429880372),(998,141295566651456),(999,436900847076171846),(1000,3514721),(1001,3579091732649453518896),(1005,140204712927420),(1007,57429843203460139597349006),(1009,954869236693827668),(1011,1761400),(1014,689132664657707060),(1016,194070715285591),(1018,119687567288493311217205314),(1021,77380661164109754017243289),(1022,279808000370424893023302664236),(1023,140754468380829),(1024,1139527816062607517),(1027,292768064666525734),(1028,1860034479222349855),(1029,3449161),(1033,2810167),(1034,846777897163399315),(1035,193521630584924),(1037,77380661294709194334920854),(1038,34156139369260889183748144),(1039,140202430685341),(1040,3837283093786361249800),(1046,14497259541),(1047,127557644353669),(1048,14295400581),(1049,716158662482231443),(1051,1441187618913329169),(1053,118761551200325),(1057,1153060604506030237),(1058,53199193144132843315757192),(1059,12101573076290661130248),(1060,62870636662092569238446216),(1061,72845418376549429549342860),(1063,17614238568165740544017971682778382365),(1064,139103321989308),(1065,626450254497965287935378170004),(1066,138552693194873),(1067,16913170553),(1068,12101532530699741241361),(1072,1585329197751697425),(1081,140204713058492),(1083,1441214007528112145),(1085,702630269400129597),(1086,227053312335894),(1088,122113314174702019078856733),(1089,292768064666525718),(1090,1139541012484046968),(1091,4169401061503622692881),(1092,7564011834922329342097),(1093,53198639737299335484866695),(1094,153933305790471),(1097,193520556818449),(1098,828762947890700311),(1100,16980517089),(1101,716156463525953656),(1102,959370087072440473),(1103,227056064118871),(1105,1013429776952729720),(1106,62870636653085369849487496),(1108,1585320400987488287),(1109,55616491367525793297211525),(1110,117110337872005),(1111,1540287703718486038),(1112,140204712665245),(1113,9445881522747457396856),(1114,119861063303365),(1115,123709488275604),(1116,227054990180374),(1117,11363464594521126412293),(1118,563003285842878486),(1120,752181411314696312),(1121,1135039063399170237),(1124,9445881516150320775343),(1125,12101573072442370629649),(1126,2695489),(1127,15680241429891399680048),(1128,67),(1130,25233924209),(1134,99517144965268),(1136,9445881516150522241214),(1137,65289115463598185789964436),(1138,140754468479133),(1140,9445881514501254660255),(1141,1697904892972556313),(1142,66528037576798),(1145,16980222140),(1147,1892405),(1149,1441187619047546897),(1151,1441187618577842207),(1152,153933305790481),(1154,123709353599129),(1158,139104395993276),(1159,72845455265533977341075592),(1160,17114833137),(1161,140204713017569),(1162,959367887847719065),(1163,7084410015749225414812),(1164,111229919670200760267186217),(1167,4169401061503622676521),(1168,1396163717401862169),(1169,1540282755446136851),(1171,62870046294216368882516103),(1175,544992731194376212),(1176,1540287703248461831),(1178,126457663250575),(1180,12987985065750416695304),(1184,193520556679197)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2591808,get4 s2591808 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2591808 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x16942c7883b10b1 0x1e4c157855f07aa 0x1db4308867d080a 0x60c087817f02e2) (w 0x237436a81b50ea2 0x1d4201dc03701ae 0x1d4203cc1b50f76 0xfa04bc1b5115a)) (q (w 0x1dcc33e840511da 0x1e4167876d012e 0x1e4c01d80370d6e 0x20dc07e8050806f) (w 0x157c2bf852f0466 0x139402e85eb0c22 0x4b436a82af0b3e 0x10c35b865d11ba))) (q (q (w 0x24e4166403b8e3e 0x1e142af842900a2 0x17a43e885910e76 0x71a01fc2af09ca) (w 0xa74094867d042a 0x1742cf88150146 0x10c1e082af007e 0x1dfc01d81390e3e)) (q (w 0xabc01884e48077 0x1e62a2876c8063 0x71a04bc4db0ec1 0x126401b40bb85b2) (w 0xfe410640378e3e 0x1f44028842907d6 0x1ab207ec4e50bd2 0x3f41118395035a)))) (q (q (q (w 0x22044a083010542 0x17ac2bf82ff0cca 0x43e2a085e90fa2 0x25615780c50129) (w 0xbac0b387c50f2d 0x197404a806f00e6 0x1e1447d8611021e 0x44406686b70e76)) (q (w 0x19f41578115022e 0x40c23b871f0062 0x17ac2bf83df0ec2 0x1b5403c82850a82) (w 0x3163dd8793050e 0x784029822b06f5 0x12cc25085cb0a26 0x126c1c084f50a1a))) (q (q (w 0x24c4079889f0d12 0x13643bc832f035e 0xb4416b82d30f2e 0x108439d8785018a) (w 0x40c23b83df0ec2 0x15542b782af0e3e 0x15042f087a50bd6 0xa1c36a8079050a)) (q (w 0x53a029c7bb0f26 0x106c04340c582ba 0x4ac3c3859f03da 0x3143ef83ed0252) (w 0x1bc03982eb0292 0x184432e809500ea 0x1cec3c288fb021e 0x44421080cd0d6e))))) (q (q (q (q (w 0x19f41578115022e 0x40c23b871f0062 0x17ac2bf83df0ec2 0x1b5403c82850a82) (w 0x14c3dd8793050e 0x25603a8094810f 0x10941ca83f30d59 0x31644080fd0cca)) (q (w 0x2543088057007d 0x1e1c1b180c50cba 0xb4c3cb841b082e 0x14c1ff808705ae) (w 0x17a433e857f0fa2 0xabc2a080310bd6 0x44408b871f0daa 0x1e1423b8285050e))) (q (q (w 0x3341e081030e76 0xf7c3b0879300f2 0xec08c403f8f76 0x19f417381690ee6) (w 0xf7c3b080cd0062 0x1e4c03c82fb007e 0x5bc2af40538f76 0xec440811901fa)) (q (w 0x17ac17387730afe 0xabc01885410cfa 0x1e1432e88dd0daa 0xf7c3b080cd0e76) (w 0x1e4c03c82fb007e 0xb7c13140318f76 0x1e4c066803100a6 0x1d840668037007e)))) (q (q (q (w 0x198401f87bb07be 0x5bc14a403190aa 0xc60188792806f 0xee1df80d9125d) (w 0x16ea01fc2a31105 0x1f3a029c2ad07f6 0xfec21540798802 0x2561ca8428810f)) (q (w 0x13637687cb0099 0x24d2062c0e10211 0x133c3a140fd871a 0xedc1c2808a8213) (w 0x17404c809306e6 0xa140c3408b8102 0x10441d44093809a 0x43e33b804c8133))) (q (q (w 0xd1a088c2bf0099 0x9ec48a41138826 0x3b6076809e822b 0x45e00080b10e99) (w 0x1d4a096c4db0f21 0x133c3a24135899e 0x526266876c828b 0x1d520a5c2b70ead)) (q (w 0x304132414f839a 0x13a40f8830282af 0x14d429d85f30afa 0xb4c01f415d8556) (w 0x20242d988a8807f 0x61e076811a82bf 0xf620d6c2390fa5 0x8120e1c0eb0662)))))) (q (q (q (q (q (w 0x16b403341cd81d2 0x98402641db83b6 0x1c643c5870083c3 0x47c346818683cf) (w 0xe840af411f82de 0x21417b816482bf 0xa6c15a818c82cb 0x2fe05f812902ca)) (q (w 0x1e008800d000d 0x15dc29a888d016d 0x872006c26906f2 0xaf40264011835e) (w 0x61e44e804c82cb 0xb020c6c4db0d8d 0x176a0fcc4cd099e 0x90c18741fb8836))) (q (q (w 0x6c402642058622 0x346068804c8363 0x252106c3f100f1 0x43a440958806) (w 0x133c17242138f0a 0xcbc22f85d4842b 0x88e142804c843b 0x132115c25f0099)) (q (w 0xac4026424384c6 0x98615d804c84bf 0x132066c0cd0099 0x99c026426384ca) (w 0x306060804c84cb 0x132133c2830099 0x9e40264283850e 0x9ee13d804c84f3)))) (q (q (q (w 0x1320d1c1a30099 0x95c14541a98352 0x96e12d804c850b 0x132143c2c90099) (w 0x1ffc026428b858e 0xabe15a804c8547 0x132158c6e90099 0x1ca402642b58e02)) (q (w 0xaee2fa804c856f 0x13213bc2770099 0x151402642bd8f86 0xb06395804c857f) (w 0x132163c9150099 0x93c02642c98b5a 0xb36350804c849f 0x132167c5fd0099))) (q (q (w 0xa6c02640d381a6 0xb763de804c8537 0x13216fc8010099 0x95c48b42e58f42) (w 0x5d60ba804c84af 0x1320cac1950099 0x9c402640a18142 0x69e0d3804c84e3)) (q (w 0x132064c0c90099 0x45402640318062 0x55e0ab804c822b 0x1320edc1db0099) (w 0x47c02641e783ce 0x13605f804c823f 0x2fe33880b10ce5 0x49615781250535))))) (q (q (q (q (w 0x19ea173c5c10a61 0x101406b811902de 0x1e6c34080430c1e 0x164428f83491196) (w 0x116c1d085310b8a 0xbae12e8725065e 0x12542f68257070d 0x244c004842d0d4e)) (q (w 0xe3a12bc4f90fb6 0x44442842ef82da 0xbce266874e85e3 0x79a049c17f0125) (w 0xa9c44141e78446 0x444123876085eb 0x91c1728710848f 0x63c34c42478e22))) (q (q (w 0x34a0c7c505040a 0x2ec08c80ef0652 0x76c164845700ce 0x3343af80350d8e) (w 0x19c488875c80cf 0x13343b08187053a 0x1d7a033c7430ebe 0x91c3af846b028e)) (q (w 0x154423581d28177 0x182441b82330af2 0x46c08e816f0086 0xa743af8247019a) (w 0x12ac20e40d3830e 0x1be410f816700ce 0x7b43ae8275010a 0x88411a81ab05a2)))) (q (q (q (w 0x73c17f8297025e 0x16f402180a303a6 0x18240b782950232 0x17ac2bf8555106e) (w 0x34c1f1846b0a82 0x6440ff81a901de 0x91c06683c10d3e 0x19cc0c3829d0ebe)) (q (w 0x1b1a033c0cd0486 0x19e06680670576 0x19a051c0cd0575 0xa7405186c70176) (w 0x1d7c08480cd03c2 0x213a051c22300cf 0x53c0a440bb87e6 0x4fc00f825881a7))) (q (q (w 0x41a077c2e90aca 0x13f44704109905a 0x93c037884a823b 0x1b5c0fc818c827f) (w 0xb6407482f4828f 0x51e0a386d28293 0x1e5414f86cf0fb5 0x1d7a0a7c4d10d66)) (q (w 0x4f41e24187915e 0x1254489413d87ba 0x1ddc07281ba831b 0x1d7c47b86370cb6) (w 0x4f428388e509a2 0x1344149814f0a0e 0x4cc268828e827b 0x2f40414133827a))))))) (q (q (q (q (q (q (w 0x1ec0038241078e 0x10d43db86dd0776 0xb0c367813307c6 0x4f40c188510566) (w 0x141c0a781370016 0x82417c407b85e2 0x13b424b80fe8107 0x4ce09a84f9082a)) (q (w 0x4d424d84f911d1 0x45a079c2d101e6 0x3ca08bc4651132 0x3ce27285e10002) (w 0xa0448681730265 0x1a04475829d01ae 0x17bc05f80f305fe 0x1e9410a814b065e))) (q (q (w 0x17ac2f0857f0ade 0x406d811709ca 0x221205fc0b100f6 0x13e44898009066e) (w 0xcf412b82be8013 0x244c004849502f6 0xd12004c28f07c6 0x7c00d81430846)) (q (w 0x25043fa80e70046 0x202c3e8879b04b2 0x15f43d282e90aca 0xbfc2ba85770af2) (w 0x7e19782a71106 0x1fd4356819701cd 0x2541eb879b0802 0x15943e882591282)))) (q (q (q (w 0x15d42bb857d0f4a 0xb4c16b832f054e 0x13dc27a40e7803e 0x114c22d849b0f1a) (w 0xcbc1eb826b089e 0xffc2e087a505a2 0x1e6c39b8781003e 0xfcc03c40f38f4a)) (q (w 0x7bc4a080950d5a 0x39c07985630b66 0xcbc00f82d705a6 0x22a00fc7810e6e) (w 0x7c12e407982de 0x196c05887ed014a 0x243b5828f018e 0x1c941e782fb0f2a))) (q (q (w 0xf3c418828e8013 0x3d43af889b0012 0x7e26686368013 0x143a045c2dd028d) (w 0x1bda06cc0d901c2 0x68c0a340e1899e 0x3ce1d281d081cf 0x51a07ac16f0bb5)) (q (w 0x134c018411783ba 0x133401841338222 0x4f615d8146826f 0x4da0a7c16504c9) (w 0x88c0f041378222 0x133c160875282f7 0x65e05184db0146 0x1e52030c061013d))))) (q (q (q (q (w 0x28e05184db032e 0x243c12788a50535 0x1ce444d85c8832f 0x6de26681b68347) (w 0x88c07182c70fc5 0x79c15a823b04c2 0x28c1e78101001e 0x88c08d803902f6)) (q (w 0x406111811f0306 0x133c35981e70f29 0x79c09a411b8306 0xf8c08d869b0e9e) (w 0x1aa080c1830202 0x4841f180270072 0x4040db81830446 0x28c0bd81110062))) (q (q (w 0x8ec15f87528073 0x18201cc0390a02 0x4841f182cf004e 0x1e0401740278446) (w 0x28c01382f3099e 0xe40bd81110062 0xbe099817a804f 0x132401cc3870771)) (q (w 0xb8c04984a90986 0x9c0bd8261021e 0x97c08181eb049a 0xd5401c406182f6) (w 0x131c21b82428073 0x24c25488c90072 0x28c1e7810f05c6 0x184013817b04c2)))) (q (q (q (w 0x1a6a01cc2230ff6 0x93401c40618142 0xbc030817b04be 0x44417980308073) (w 0x24e09b817a80d7 0x175c0c3822d0945 0xb6c2ae81e90ba2 0x13a40ac848300fa)) (q (w 0x16cc1e485f30f4a 0x8dc10785bf0b6a 0xfec20280e9074e 0x196c33d860f0f1a) (w 0x24c3b587810e0a 0x5fc03582cd028e 0x88c46887fb0622 0x59414e80a3079e))) (q (q (w 0xb8c01381110062 0x43c104803904c2 0x1ae0bd802f00c2 0x196c33d83fb0bed) (w 0xc40b2876b0e0a 0xc426680a30222 0x1f60bd80270222 0x83c2d9889f04b9)) (q (w 0x196c307878d07f6 0x59405180930ed6 0xe401381110062 0x13d41ff825f0482) (w 0xb8c087806b042e 0x5ec130802f00c2 0xc426687948073 0xe601c817b0222)))))) (q (q (q (q (q (w 0xc2447180c901d9 0x1f4144817b0072 0x28c1e782cd07ca 0xbc1794061804e) (w 0xbe0bd81110062 0x88c05182eb028d 0x1e5427f878d00c2 0x1daa01cc0930072)) (q (w 0x9e01380390126 0x4541e084dd01c5 0xc2013c027005e 0x9c3f684cd057a) (w 0x6d401380cd0ea6 0x6bc2a940278146 0xe600987b0805f 0x18622d84650eed))) (q (q (w 0x19fa035c28709e1 0x40de407d89b6 0x8440a340938df2 0x28e0da82128143) (w 0x262064c1791155 0x5dc089409989fa 0x406005827081c7 0x132087c479090d)) (q (w 0x2d4077400f801e 0x3be1d381ac809b 0x492002c005027d 0x9240a3411382d6) (w 0x46e0cf8146822b 0x51a08fc23d028d 0x94c0a3412184a2 0x4ce2398146824b)))) (q (q (q (w 0x51a09ac46f028d 0x99c0a3413784fa 0x59612a8146827f 0x51a0bdc23f028d) (w 0x1940a3406980d2 0x17e02f814680cb 0x51a0bfc279028d 0x7040a341838372)) (q (w 0x67e0d28146830f 0x51a0d2c283028d 0x7540a341ad83ae 0x51e0ec8146836f) (w 0xa320dcc1c90389 0x72423a41bd8392 0x7160e482848383 0x26a0e4c0e70881))) (q (q (w 0x73e038811500ca 0x1e3427883a11231 0xc9422241d18ed6 0x15442341d3891a) (w 0x233406f41d58c1e 0x53a0ebc60f03aa 0x3c4076414f81a2 0x4d40cf882e81db)) (q (w 0x67e0d2813c81e3 0x4a40958089013d 0x34a044c16302ce 0x222a069c76b079e) (w 0x1864025412b80be 0x38626e80e083b3 0x1ff2069c0d30ea9 0x178c20081f505a6))))) (q (q (q (q (w 0x3cc37a887706d6 0x740ad82391126 0x1d341d084db0e86 0x1f4416284cf0e8e) (w 0x179c2bf87a50b22 0x13942f585e10bd2 0x38413483790532 0x760a282730206)) (q (w 0x1e9426d82e10e85 0x133c31484e50bc2 0x7600e80e10532 0x215a070c3b3000d) (w 0x19a00ec01d1222 0x2fc23840f3834a 0x136c42b80bf8e86 0x1bda00ec01d099e))) (q (q (w 0x18a422f84dd01f2 0x136c26787470e86 0x7600e84d1004e 0x3e62cc848309d1) (w 0x86c1038371076d 0x7204dc0730136 0x92c05b401d89b2 0xdd446141458ab2)) (q (w 0x76e0bc8888834b 0x6720eec4f90545 0x8406c81050a8e 0x195c1b587f48043) (w 0x14541d0889f02b6 0x441bd86890036 0x15bc11a81af1262 0x17843d285eb0aaa)))) (q (q (q (w 0x179c16285e90b22 0x1bdc054846709ca 0x1344013870f09ba 0x1d3426d87430e8a) (w 0x133c00e87490e46 0xa7405281e08037 0x8d42f18107037a 0x13442f5853d05f6)) (q (w 0x139426e86f701ca 0x1d34233801b0c52 0x133c26d8743003a 0x6c15e870e8037) (w 0x133426784d10ea2 0x6c26d80be8037 0x13342678751099e 0x1403180e08037))) (q (q (w 0x215c488801a800b 0x17c032809e8037 0x39c0998146803b 0xee01d80d480bf) (w 0x27a031c0c703b5 0x5e41d940658196 0x2fe1d680068153 0x1bc03987c50111)) (q (w 0x4d421f406f8016 0x16e416281d08113 0x108448f8429053a 0x32e3c683a108d2) (w 0x7404f80290135 0x12b40a8812b0252 0x45416581e302d6 0x1a014c00b00e6)))))))) (q (q (q (q (q (q (q (w 0x5b404c84fd05de 0x2660bd884480e7 0x1c12011c0230645 0x61403dc07b011e) (w 0x864087408f8e3a 0x35600581ec8137 0xaba06cc00b0571 0x2c36740e18016)) (q (w 0x43e00582b0820b 0x93a094c00b0e95 0x2c3b3412b8016 0x1fe005807e82a3) (w 0x214a0b5c00b1085 0x2c3e2416d8016 0x63e005818e82f3 0x912089c00b0225))) (q (q (w 0x2c0cb419d8016 0x48609081b68017 0xde01b80c90e71 0x26406c820b01a9) (w 0x326162814c8133 0x76206cc8f70eed 0x20843fa85330f4a 0xcbc072863f0f5a)) (q (w 0x1cdc1fc86b9015e 0x22c432d875f0f02 0x1ec3b583a10fce 0x19ec09b807e815f) (w 0x1e940c4879f0e0a 0x16cc02a80590a7a 0x2bc40b85b70b7e 0x196c3b5832f0742)))) (q (q (q (w 0x22c403d877700c2 0x1d7c3c987cd11ee 0x1f9c38e87950f1a 0x42202cc4d50c6e) (w 0x5840ef85930a7a 0x205a03dc1b501ca 0x6ec200807b0d0a 0x1cdc1f481cb065e)) (q (w 0x1ddc19984210f02 0x1d7c31b870501ca 0x1f9c3c9828f00c2 0x1ee26a88f70f1a) (w 0x1ea03fc7f10851 0x173203dc79509ba 0x196c0b5818d103e 0x1f9c3af80e50376))) (q (q (w 0x13e4353817911d2 0x1f6c14e80f70cf6 0x3640c287e70ebe 0x1e5402c87050c6e) (w 0x1e5426e807b0ed6 0x1ee292830280b3 0x672047c08f0ed5 0x11fc02c40af8a46)) (q (w 0x1ca02cc4d50f26 0x4141874073903e 0x1fec0b882ed023e 0x89c12e40d989f6) (w 0x1f043ca80d90cf6 0x1d7c3c9871d00b2 0x89412e40d98fce 0x1f9c3af84dd0e0a))))) (q (q (q (q (w 0xe43c680d90f2a 0x1da01cc4d50f26 0x3fa03bc495092e 0x1e5427d844d1166) (w 0x19ec0b880d701b3 0xe413f870501d2 0x1d7c3c980590e3a 0x1ec43c940f78fce)) (q (w 0x4e3c980f70026 0x4a07bc12f1169 0x5c406c401389aa 0x1643af80e90cf6) (w 0x1e4c01c80d70e3a 0x35e26a87250fce 0x1640b8818f0309 0x1f9c3af80e90cf6))) (q (q (w 0xe438e80d70e4a 0x30c0d140138026 0x2f403240398172 0x2f607b83ca80cb) (w 0x9b409a866f0975 0x172c011815b0eee 0x6443fa85570b02 0xb143e882591282)) (q (w 0x15f43d485651016 0x15d42bb85790af6 0x1e0439b82390606 0x10040098705054e) (w 0xe8c3f3875f0806 0x17b414b83ee8047 0x4a435384a701aa 0x13dc189820110e6)))) (q (q (q (w 0x24402385148187 0x21844a0813b0fea 0x15ec2be852d0fa2 0x8c18180ab016a) (w 0x1cdc061878d0472 0x1f9c3af87950f02 0xffc1e08013054e 0x5e2011c1850746)) (q (w 0x20403c8167022a 0x73c06a404782de 0xc9c2f683b70262 0x59c0b180850796) (w 0xeda03cc16f01ea 0x46c10d802d064e 0xb608a81cf00e2 0x5bc016817900f1))) (q (q (w 0x24023806500d2 0x4e41ff80230c1e 0x6d43a784210f2a 0x1643f3875f0026) (w 0x3d405e8162805b 0x22ec1a2407182de 0xf2c28a831d016a 0x202c3e889410fea)) (q (w 0x15dc2bc857d0aca 0x220c17f80eb07a2 0x1ce404e807105a2 0xe840238065005a) (w 0x1e543c087370f1a 0xffc15381390842 0x8c30780590012 0x4c38281b50e9e)))))) (q (q (q (q (q (w 0x1e5406187e70ebe 0x50a011c18507fe 0x9640cc812707e6 0x156405a804d0a92) (w 0xb5c16982310a36 0xc0c49181c30a7e 0x150c3d280b305fe 0x16d42d9857f0ace)) (q (w 0xa9c1d084290b7e 0x80429180c2805b 0xb4023c78d030a 0x1e543c087370046) (w 0x1d7c009870502aa 0x4413640238fce 0x155c24485cb0326 0xb143e880251282))) (q (q (w 0x14c03d87a90aa2 0x15d42bc857b0afa 0xe84386823508d2 0x30c0c24011854e) (w 0x100420180110f1a 0x1e543c0873707fe 0x8c3f3875f0e0a 0x247c02340118026)) (q (w 0xa9c3ca80230022 0x463ca84dd0026 0x1ae2011c3fb0f9d 0x1e54008867b0292) (w 0x463f3875f0026 0x183c2f6800903f5 0xc0c2ca823906c6 0x5a43c087370166)))) (q (q (q (w 0xda40ad825c804b 0x202c3e8842b02c2 0x1e0439b85790afa 0x100c200878d0742) (w 0x234257831a805b 0xef40b6800301e2 0xe410180770bda 0xa743ce815311e6)) (q (w 0x5a4210802d004a 0x2c427384030802 0x57c33d83ff0ad2 0x1e543af878d0026) (w 0x196c3f3828f018e 0x542001c0590022 0xc0bc82f70406 0x5a43ca828f018e))) (q (q (w 0x1e34009815f0cf6 0x4432d87e70ebe 0xe382818500b2 0xa4063806f0131) (w 0x1a40b4828f0012 0x146c00a8076804b 0xa943ce878302a6 0x183c0778887053a)) (q (w 0x19ec0b487810e6e 0x248c3c6801302be 0xa3c063875f0386 0x164008865b0fce) (w 0x148c03a8098802b 0x5403480250052 0x1e54210828f018e 0x1c140af867b02d2))))) (q (q (q (q (w 0x1f9c3af878d0026 0xc02c80110cb6 0x10a42d987a5030a 0x1374001878d0742) (w 0xda42c640038f2a 0xb5c240805b103a 0x1cdc41b88fb0f3a 0x11a411a83a10f02)) (q (w 0x32c20184010f1a 0x1f9c3af80130006 0x202c2a880c8802b 0x11a400a85790af6) (w 0xda00ac78d0006 0x2e400a860f0012 0xa3c06380cb07fe 0x71402c80110cb6))) (q (q (w 0x1c140af867b05f6 0x1d7c3c680130006 0x6143ca84dd0fce 0x2bc0e6867a8007) (w 0x1d7c1008873053a 0x4432d8003030a 0x4c38287e70f2a 0x4604780038642)) (q (w 0xcdc36e88a30775 0x19ec0b9826f086a 0x6d43a783e30292 0xc3b587e70ebe) (w 0x13e40c2401380b2 0x1c14008865b0026 0x2414001876b0f2a 0xa4c02c80030ed6)))) (q (q (q (w 0x4444c81848023 0xba001c0030ed6 0xa008c463065e 0xe8403f40038642) (w 0xfdc1cc85b68027 0xe2688002802b 0x1c22012c14b0ef1 0x1e5a014c6f909b6)) (q (w 0x1f4339402d812e 0x1c8426d8710805f 0x1d6426d8788806f 0x11e04987068073) (w 0xfdc1a1836b09d1 0x4b43ae404d8732 0x16e051875880b3 0x1942032c17b1091))) (q (q (w 0x1d4a034c65f09b6 0x1054039401b8036 0x1ce00180a080e3 0x67a03ac0030581) (w 0x1d8a03bc003019a 0xc400080799222 0x1aa03ec00300ea 0x794203406b8006)) (q (w 0x23b4028858707d6 0x120403586511102 0x15fc16288ff0cae 0xe8427285eb0bce) (w 0x43ae823508d6 0x34a028c3c101b6 0x11c03e8051057e 0x16c079806704f6))))))) (q (q (q (q (q (q (w 0x1d401880270002 0x148c03740518006 0xa1c44481530012 0x26001816f019a) (w 0x207415482a10175 0x5d444d406780f6 0x43c0bc808502ce 0x32c1ff84f10516)) (q (w 0x19c240800302de 0x127c30780090cb6 0x440df8057093a 0x1e04468832f035e) (w 0x19ec1d0823508d2 0x11fc3c6807702be 0x9743ca84dd0e0a 0x34a004c75f0f2a))) (q (q (w 0xc06680090316 0xc403a80510e3a 0x92004c003004e 0x2431c821d09b2) (w 0xc63cb802d079e 0xc4028c4dd008d 0xb63cb802d079e 0x18ea018c0d104c5)) (q (w 0x4315806789b6 0x44409f822a80d7 0x24035802c80eb 0xc050802c80d7) (w 0x1f626f829880f7 0x8a40f985850341 0x50408681e506fe 0xfac151806900ff)))) (q (q (q (w 0x107c1d088ed0a16 0x9a41bc83c10842 0x1f442c885eb0afe 0x13942f382c50bd2) (w 0x402c803905f6 0x5dc04140818006 0xec30980fd0342 0x1a4062849307b6)) (q (w 0x137c20780a501f6 0x22dc01581b107ba 0x37401780810ede 0x417d803900b2) (w 0x15fc134837909b6 0x13942f5853d0ade 0x1ac016807300fa 0x1d401b402b8006))) (q (q (w 0x39c01680010056 0x4014402b8006 0xa6016802b09c6 0x1942015c003056d) (w 0x10a41f5802b00fe 0x10841d0841f07d2 0x119400087270782 0x1f442c885eb0afe)) (q (w 0x23542f382c50bd2 0x1c0718608805f 0x63414e803301be 0x1d543b187db09f2) (w 0xf0406e8673005e 0x23542f5856f0afe 0x1d8a003c0010eba 0x1ec00380db057a))))) (q (q (q (q (w 0xb400080090782 0xc014805b00d6 0x71c44a892e800f 0x43c052818308be) (w 0x4f401280db053a 0x138413b817f0116 0x1ac0148007008e 0xc01683c101ce)) (q (w 0x960018030800f 0x1e8a014c00900cd 0x14f446884610042 0x11ac27285eb0aaa) (w 0x863bd81af0006 0x137c01084e30e11 0x86003802909b6 0xa6016800100f2))) (q (q (w 0xaa416b804f0289 0x12418086510522 0x6f411a82df006a 0x15fc39383c101b6) (w 0x119c27285eb0a7a 0xc13480010c56 0xa43ae805b057a 0x43b18009000e)) (q (w 0x1440018021005a 0x8401680010ec6 0x5a003c7e70003 0x1eb4117853b07f2) (w 0xf1c05286b901ca 0x1e0400984030802 0xe84015865b0e6e 0xfa412e89110f1a)))) (q (q (q (w 0x1d7c00486370842 0x1c743ca8793000e 0x14cc05b40138002 0xcbc0c088b90aea) (w 0x1364072877700c2 0x196c3c682090e0a 0x774488810f09ba 0x1e54009876b0fb6)) (q (w 0x2431b87370f02 0x1c743c980070ebe 0x972003c0030002 0xaf43ca40098bfe) (w 0x43c980070006 0x33a003c4cd0003 0xafa009c0030352 0x69422040178006))) (q (q (w 0x427381350112 0x2fa010c00301ce 0x27c02e800b0152 0x4ac00280ed1066) (w 0xc40f8169019a 0x2e26d875e800b 0xb5404a86b10601 0x22f42ba85b30d52)) (q (w 0xde40698809080a 0xb6407483cf04d2 0x1e04013871d002e 0x42014c0030002) (w 0xae1d180570466 0xb9a016c1af100d 0x1ab2017c32f08c6 0x17c42c58665009a)))))) (q (q (q (q (q (w 0xb5c169802f0aea 0x8c1068403005a 0x183c002865b055a 0xde4231832f0056) (w 0x1c743ca878104d2 0x412e8003004e 0x34c014867b0f2a 0xe0c0204005879e)) (q (w 0x3840dc89271112 0x8e001881b00de 0x18c192825b0881 0x46404f80230a46) (w 0x10c009889b1066 0xac00881c10c1e 0x14340668269088e 0x14c32d816909ce))) (q (q (w 0x41e780d30742 0x9c38e878d046a 0x1e54002825d0006 0x2c00b80290cf6) (w 0x1603b80070f2a 0x3c089801d00c9 0xc0bb841501a2 0x4002801e8017)) (q (w 0x3e0608242800b 0x46001813f029d 0x10c02a816500bd 0x1f9c3af40138006) (w 0x196a00fc007002f 0x40c1e783e9056e 0x57435640238006 0x6cc009810b002a)))) (q (q (q (w 0x9a41bc85210356 0x8b445e803f0f02 0x13a2009c32f01ca 0x15fc2f9804503e2) (w 0x21c02985bf0b6a 0x640838341014e 0xfc13483790216 0x5615683fb01ca)) (q (w 0x17cc2df809b09d1 0x5429a853d02ba 0x8c1fd82ad0026 0xde43c684d90eee) (w 0x22f43ca878104d2 0x7c0728001045a 0x4e003876b000a 0x162c2d9821900d9))) (q (q (w 0x1ddc19781cb1172 0x1e04134837900c2 0x1e5400984d90742 0x7c07280010782) (w 0x4e003876b000a 0x6b2007c003001d 0x4940ca81171182 0x39c09f800f0266)) (q (w 0x12c07c400f8006 0x17cc132810b053a 0x16d405280a70a7a 0x22f4116822f0b7e) (w 0x3c3c683a1102e 0x4fc008865b07f6 0x43b580130e3a 0x1e04073826906f2))))) (q (q (q (q (w 0x14003801f01ca 0x1eac48040118006 0x5f433d860f05b2 0x3943ca833d00e2) (w 0x4c40d380d48027 0x47418985ed0c4a 0x1e5433d84fd067a 0x5600182d105b2)) (q (w 0x394009887b1105 0x54002801f0002 0x4409980e703a6 0x762009c003000e) (w 0x42c2ac89211026 0x21f444185330556 0x39401f826906f2 0x75c451800a802b))) (q (q (w 0x19ec40f8025053a 0x432d801505b2 0x1e54008878101ce 0x1419785210366) (w 0x4c3c68061003e 0x2e00180070eee 0x564242813b03ed 0x152c2ad819b0462)) (q (w 0x17cc09180ad077e 0x6cc00582ad001a 0x1ddc0c0832f0a42 0x1e04134837900c2) (w 0x1c009803f0f1a 0x1400f80e50002 0x126c467400b8006 0x115429c83a50472)))) (q (q (q (w 0x7401e810b0c1e 0x4040c381470086 0xdd419d815703fa 0x22401081c90902) (w 0x4273800b026a 0x7c00280e501ce 0xc00380130f1a 0x75402181208003)) (q (w 0x4fc299858b0216 0x14840d588b90006 0x3940308777065e 0x4fc010822a8017) (w 0x1e34005800301ce 0x7c000871d001e 0xc00280e7000e 0x1e54002801f0012))) (q (w 0x60038725000e 0x133c001c01b0e9d 0xc0da80170002 0x2) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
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
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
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
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h16 h28 h36 h44 h58 h59 h63 h64 h110 h114 h123 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2591808 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1110 85),Z2383,Z3900⟩,⟨Z331,Z1428,Z2753,Z3981⟩,⟨Z564,(R (R (R Z1631 u16 16) u28 28) u64 64),Z3300,Z4060⟩,⟨Z821,(R u37 Z1972 37),Z3620,(R Z4156 u124 124)⟩⟩,⟨⟨(R u1 Z43 1),Z1182,Z2435,Z3924⟩,⟨(R u65 Z443 65),Z1503,(R Z2830 u63 63),Z3999⟩,⟨Z617,(R u36 Z1727 36),Z3335,(R Z4078 u63 63)⟩,⟨Z923,(R u36 Z2028 36),Z3708,Z923⟩⟩,⟨⟨Z139,Z1216,(R (R u114 (R Z2591 u113 113) 114) u122 122),Z3942⟩,⟨Z495,Z1541,Z2903,Z4019⟩,⟨(R Z695 u16 16),(R u36 Z1837 36),Z3452,(R Z4102 u63 63)⟩,⟨Z972,Z2117,Z3784,Z972⟩⟩,⟨⟨Z175,(R (R Z1337 u89 89) u122 122),Z2656,Z3961⟩,⟨Z520,Z1582,(R u123 (R u121 Z3040 121) 123),Z4040⟩,⟨Z772,(R u101 (R Z1904 u69 69) 101),Z3546,Z4131⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2256,Z3858,(R u21 (R Z1059 u5 5) 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1129,Z2409,Z3908⟩,⟨Z343,Z1437,(R Z2778 u50 50),Z3985⟩,⟨(R (R Z589 u28 28) u44 44),Z1648,Z3310,(R Z4064 u63 63)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1988 101),Z3641,(R Z4160 u63 63)⟩⟩,⟨⟨(R u65 Z69 65),Z1191,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3929⟩,⟨Z463,Z1514,Z2841,Z4006⟩,⟨Z645,(R u114 Z1758 114),Z3352,Z4084⟩,⟨(R u114 Z929 114),Z2045,Z3724,(R u114 Z929 114)⟩⟩,⟨⟨Z149,Z1220,Z2613,Z3946⟩,⟨Z499,Z1545,Z2910,Z4025⟩,⟨Z705,(R (R u36 Z1843 36) u44 44),Z3491,Z4118⟩,⟨Z989,(R (R Z2167 u105 105) u122 122),Z3816,Z989⟩⟩,⟨⟨Z184,Z1341,(R u36 Z2666 36),Z3965⟩,⟨Z531,Z1587,(R (R Z3182 u61 61) u64 64),Z4045⟩,⟨Z804,(R u37 Z1910 37),Z3572,Z4137⟩,⟨(R u85 Z1068 85),(R (R Z2274 u100 100) u124 124),Z3863,(R u85 Z1068 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1144 21),Z2416,Z3916⟩,⟨(R Z379 u16 16),(R u21 Z1449 21),Z2793,Z3989⟩,⟨Z601,Z1657,Z3318,Z4069⟩,⟨Z883,Z2009,Z3658,(R Z4164 u63 63)⟩⟩,⟨⟨(R u1 Z91 1),Z1197,(R Z2484 u110 110),Z3934⟩,⟨Z472,Z1527,Z2855,(R Z4011 u124 124)⟩,⟨Z660,(R u36 Z1774 36),Z3417,Z4094⟩,⟨Z946,Z2052,Z3756,Z946⟩⟩,⟨⟨(R u36 Z156 36),Z1225,(R Z2619 u59 59),Z3951⟩,⟨Z504,Z1553,(R u58 (R u57 Z2950 57) 58),Z4030⟩,⟨(R Z721 u110 110),(R u37 Z1876 37),Z3510,Z4122⟩,⟨(R Z1014 u28 28),Z2188,Z3825,(R Z1014 u28 28)⟩⟩,⟨⟨Z285,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2680,Z3970⟩,⟨Z543,Z1595,(R (R (R Z3209 u110 110) u122 122) u125 125),(R Z4049 u63 63)⟩,⟨Z809,(R u101 Z1934 101),Z3612,Z4148⟩,⟨(R u21 Z1080 21),Z2332,Z3873,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1168 85),Z2427,Z3920⟩,⟨Z404,(R u85 Z1487 85),Z2803,Z3995⟩,⟨Z612,(R u101 (R u65 Z1692 65) 101),Z3323,Z4074⟩,⟨(R Z906 u50 50),(R u36 Z2022 36),Z3665,(R Z906 u50 50)⟩⟩,⟨⟨(R u65 Z116 65),Z1202,(R u114 Z2583 114),Z3938⟩,⟨Z486,Z1536,(R Z2881 u64 64),(R Z4015 u63 63)⟩,⟨Z671,(R Z1814 u100 100),Z3436,(R Z4098 u124 124)⟩,⟨Z967,(R Z2059 u100 100),Z3761,Z967⟩⟩,⟨⟨(R u36 Z161 36),(R (R Z1309 u25 25) u28 28),Z2652,Z3957⟩,⟨Z515,Z1559,(R u123 (R u121 Z3036 121) 123),Z4034⟩,⟨(R Z749 u16 16),(R u101 Z1891 101),Z3521,Z4127⟩,⟨Z1038,(R (R Z2195 u44 44) u59 59),Z3830,Z1038⟩⟩,⟨⟨(R Z297 u69 69),Z1422,(R u37 (R u21 Z2710 21) 37),Z3977⟩,⟨Z550,Z1601,Z3293,Z4055⟩,⟨Z814,(R u37 Z1959 37),Z3616,Z4152⟩,⟨(R u85 Z1103 85),Z2344,Z3895,(R u85 Z1103 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1111 85),Z2387,Z3901⟩,⟨Z332,Z1431,Z2767,Z3982⟩,⟨Z565,(R (R (R Z1632 u16 16) u28 28) u64 64),Z3304,Z4061⟩,⟨Z822,(R u101 Z1985 101),Z3632,(R Z4157 u124 124)⟩⟩,⟨⟨(R u1 Z45 1),Z1187,Z2437,Z3925⟩,⟨(R (R Z455 u89 89) u105 105),Z1504,(R Z2832 u63 63),Z4003⟩,⟨Z621,(R Z1737 u50 50),Z3337,Z4081⟩,⟨(R u114 Z924 114),(R u36 Z2029 36),Z3716,(R u114 Z924 114)⟩⟩,⟨⟨Z141,Z1217,(R (R u114 (R Z2592 u113 113) 114) u122 122),Z3943⟩,⟨Z496,Z1542,Z2907,Z4020⟩,⟨(R Z697 u16 16),(R (R u36 Z1839 36) u44 44),Z3458,Z4114⟩,⟨Z981,(R (R Z2139 u41 41) u44 44),Z3789,Z981⟩⟩,⟨⟨Z178,(R (R Z1338 u89 89) u122 122),(R u36 Z2657 36),Z3962⟩,⟨Z521,Z1583,(R u123 (R u121 Z3041 121) 123),Z4041⟩,⟨Z773,Z1905,Z3563,(R Z4132 u63 63)⟩,⟨(R u85 Z1060 85),Z2262,Z3860,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1131 21),Z2411,Z3913⟩,⟨Z344,(R Z1442 u124 124),(R u114 Z2790 114),Z3986⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1653,(R Z3315 u124 124),Z4065⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1995 101),Z3652,(R Z4161 u63 63)⟩⟩,⟨⟨(R u65 Z70 65),Z1193,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3930⟩,⟨Z465,Z1515,Z2842,Z4008⟩,⟨Z647,Z1765,Z3372,Z4085⟩,⟨Z936,Z2046,Z3746,Z936⟩⟩,⟨⟨(R u36 Z150 36),Z1222,(R (R Z2615 u49 49) u59 59),Z3947⟩,⟨Z500,Z1546,Z2911,Z4027⟩,⟨Z718,(R (R u36 Z1844 36) u44 44),Z3495,Z4119⟩,⟨Z995,(R (R (R Z2168 u105 105) u110 110) u122 122),Z3820,Z995⟩⟩,⟨⟨(R Z190 u100 100),Z1358,(R u36 Z2667 36),Z3966⟩,⟨Z532,Z1588,(R (R (R Z3205 u110 110) u122 122) u125 125),Z4046⟩,⟨Z805,(R u37 Z1911 37),Z3577,(R Z4138 u124 124)⟩,⟨(R u85 Z1073 85),(R u37 Z2278 37),Z3864,(R u85 Z1073 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1156 85),Z2417,(R Z3917 u63 63)⟩,⟨Z400,(R u21 Z1461 21),Z2794,Z3990⟩,⟨Z609,Z1658,Z3319,Z4070⟩,⟨Z894,Z2011,Z3660,(R Z4165 u124 124)⟩⟩,⟨⟨(R u1 Z92 1),Z1199,(R Z2485 u110 110),Z3935⟩,⟨Z475,Z1530,Z2859,(R Z4012 u124 124)⟩,⟨(R Z665 u69 69),Z1782,Z3432,Z4095⟩,⟨Z954,Z2053,Z3758,Z954⟩⟩,⟨⟨(R u36 Z157 36),Z1226,(R (R Z2620 u49 49) u59 59),Z3954⟩,⟨Z505,Z1554,(R u58 (R u57 Z2952 57) 58),(R Z4031 u124 124)⟩,⟨(R Z723 u110 110),(R u37 (R Z1888 u5 5) 37),Z3514,(R Z4123 u63 63)⟩,⟨(R Z1015 u28 28),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3826,(R Z1015 u28 28)⟩⟩,⟨⟨Z287,(R (R Z1366 u28 28) u59 59),(R u114 Z2686 114),Z3971⟩,⟨Z544,Z1596,(R (R Z3210 u110 110) u122 122),Z4050⟩,⟨Z810,(R u101 Z1935 101),Z3613,Z4149⟩,⟨(R u21 Z1081 21),Z2333,Z3874,(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1169 85),Z2428,Z3921⟩,⟨Z405,(R (R Z1496 u89 89) u125 125),Z2806,Z3996⟩,⟨Z614,(R u101 (R u65 Z1698 65) 101),Z3325,Z4075⟩,⟨(R Z907 u50 50),(R u36 Z2023 36),Z3666,(R Z907 u50 50)⟩⟩,⟨⟨(R u65 Z117 65),Z1205,(R u114 Z2586 114),(R Z3939 u63 63)⟩,⟨Z488,Z1537,(R Z2883 u64 64),(R Z4016 u63 63)⟩,⟨Z689,(R Z1815 u100 100),Z3437,Z4099⟩,⟨Z968,(R Z2060 u100 100),Z3762,Z968⟩⟩,⟨⟨Z162,Z1325,(R u36 Z2653 36),(R Z3958 u124 124)⟩,⟨Z516,Z1565,(R u123 (R u121 Z3037 121) 123),Z4035⟩,⟨Z751,(R u101 Z1894 101),Z3524,Z4128⟩,⟨Z1039,(R Z2218 u105 105),Z3831,Z1039⟩⟩,⟨⟨(R Z298 u69 69),Z1423,(R u37 (R u21 Z2716 21) 37),(R Z3978 u124 124)⟩,⟨Z551,Z1606,Z3294,Z4056⟩,⟨Z816,(R u37 Z1960 37),Z3617,(R Z4153 u63 63)⟩,⟨(R u85 Z1104 85),Z2345,Z3896,(R u85 Z1104 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u85 Z1112 85),Z2389,Z3904⟩,⟨Z334,Z1432,Z2768,Z3983⟩,⟨Z567,Z1635,Z3305,(R Z4062 u124 124)⟩,⟨Z823,(R u101 Z1986 101),Z3635,Z4158⟩⟩,⟨⟨(R u65 Z62 65),Z1189,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3926⟩,⟨Z459,Z1511,Z2839,Z4004⟩,⟨Z622,(R u114 Z1755 114),Z3339,Z4082⟩,⟨(R u114 Z925 114),(R u36 Z2030 36),Z3721,(R u114 Z925 114)⟩⟩,⟨⟨Z146,Z1218,(R (R u114 Z2593 114) u122 122),Z3944⟩,⟨Z497,Z1543,Z2908,Z4023⟩,⟨Z698,(R (R u36 Z1840 36) u44 44),Z3467,Z4115⟩,⟨Z984,(R (R (R Z2164 u105 105) u110 110) u122 122),Z3791,Z984⟩⟩,⟨⟨Z179,(R (R Z1339 u89 89) u122 122),(R u36 Z2664 36),Z3963⟩,⟨Z522,Z1585,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),Z4043⟩,⟨Z774,(R u37 Z1906 37),Z3564,Z4134⟩,⟨(R u85 Z1064 85),(R (R Z2270 u100 100) u124 124),Z3861,(R u85 Z1064 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1140 21),Z2412,Z3914⟩,⟨Z346,(R Z1445 u124 124),(R u114 Z2791 114),Z3987⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1654,(R Z3316 u124 124),Z4066⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1997 101),Z3654,(R Z4162 u124 124)⟩⟩,⟨⟨Z87,Z1195,(R Z2482 u110 110),Z3931⟩,⟨Z470,Z1516,Z2850,Z4009⟩,⟨Z648,(R u36 Z1770 36),Z3395,Z4089⟩,⟨Z944,Z2047,Z3752,Z944⟩⟩,⟨⟨(R u36 Z151 36),Z1223,(R (R Z2616 u49 49) u59 59),Z3948⟩,⟨Z501,Z1547,(R u58 (R u57 Z2947 57) 58),Z4028⟩,⟨(R Z719 u110 110),(R u37 Z1873 37),Z3500,Z4120⟩,⟨(R Z1011 u28 28),(R (R Z2169 u110 110) u122 122),Z3823,(R Z1011 u28 28)⟩⟩,⟨⟨(R Z270 u5 5),(R (R (R Z1363 u25 25) u28 28) u59 59),(R u114 Z2674 114),Z3967⟩,⟨Z539,Z1589,(R (R Z3206 u122 122) u125 125),(R Z4047 u124 124)⟩,⟨Z807,(R u37 Z1913 37),Z3578,Z4139⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z2317 101),Z3866,(R u85 (R Z1075 u69 69) 85)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1157 85),Z2418,Z3918⟩,⟨Z401,(R u85 Z1475 85),(R u114 Z2796 114),Z3991⟩,⟨Z610,(R u37 (R u1 Z1666 1) 37),Z3321,Z4072⟩,⟨Z897,(R u36 Z2016 36),Z3661,(R (R Z4166 u63 63) u124 124)⟩⟩,⟨⟨(R u1 Z104 1),Z1200,(R Z2487 u110 110),Z3936⟩,⟨Z476,Z1532,Z2869,Z4013⟩,⟨(R Z668 u69 69),Z1785,Z3433,Z4096⟩,⟨Z956,Z2057,Z3759,Z956⟩⟩,⟨⟨(R u36 Z159 36),Z1227,(R Z2643 u113 113),Z3955⟩,⟨Z506,Z1556,(R u58 (R u57 Z2953 57) 58),Z4032⟩,⟨Z724,(R u101 Z1889 101),Z3515,Z4124⟩,⟨Z1036,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3828,Z1036⟩⟩,⟨⟨Z288,(R Z1388 u89 89),(R (R Z2698 u100 100) u124 124),Z3975⟩,⟨Z545,Z1598,(R Z3261 u125 125),Z4051⟩,⟨Z811,(R u101 Z1937 101),Z3614,Z4150⟩,⟨(R u21 Z1085 21),Z2342,Z3875,(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1171 85),Z2429,Z3922⟩,⟨Z406,Z1500,Z2812,Z3997⟩,⟨Z615,Z1712,Z3327,(R Z4076 u124 124)⟩,⟨(R Z908 u50 50),Z2025,Z3668,(R Z908 u50 50)⟩⟩,⟨⟨(R u65 Z118 65),Z1213,(R (R u114 (R Z2588 u113 113) 114) u122 122),Z3940⟩,⟨Z489,Z1538,(R Z2884 u64 64),Z4017⟩,⟨Z691,(R u36 Z1819 36),Z3439,Z4100⟩,⟨Z969,(R Z2062 u100 100),Z3763,Z969⟩⟩,⟨⟨Z172,Z1331,Z2654,Z3959⟩,⟨Z518,(R Z1579 u63 63),(R u123 (R u121 Z3038 121) 123),Z4036⟩,⟨Z766,(R u101 Z1895 101),Z3525,Z4129⟩,⟨Z1041,Z2250,Z3832,Z1041⟩⟩,⟨⟨Z308,Z1425,(R u101 (R u85 Z2736 85) 101),Z3979⟩,⟨Z555,(R (R Z1628 u28 28) u64 64),Z3298,Z4058⟩,⟨Z818,(R u37 Z1961 37),Z3618,Z4154⟩,⟨(R u85 Z1106 85),Z2354,Z3898,(R u85 Z1106 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1128,(R Z2408 u63 63),Z3905⟩,⟨Z335,Z1434,(R Z2776 u50 50),Z3984⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1646,Z3306,Z4063⟩,⟨Z830,(R u101 Z1987 101),Z3639,Z4159⟩⟩,⟨⟨(R u65 Z65 65),Z1190,(R (R Z2459 u16 16) u64 64),Z3927⟩,⟨Z460,Z1512,Z2840,Z4005⟩,⟨(R Z644 u5 5),Z1756,Z3341,Z4083⟩,⟨(R u114 Z927 114),Z2031,Z3722,(R u114 Z927 114)⟩⟩,⟨⟨(R u36 Z148 36),Z1219,Z2594,Z3945⟩,⟨Z498,Z1544,Z2909,Z4024⟩,⟨Z700,(R (R u36 Z1842 36) u44 44),Z3488,Z4117⟩,⟨Z988,(R (R (R Z2166 u105 105) u110 110) u122 122),Z3810,Z988⟩⟩,⟨⟨Z181,(R Z1340 u122 122),Z2665,Z3964⟩,⟨Z528,Z1586,Z3158,Z4044⟩,⟨Z775,(R u37 Z1907 37),Z3570,Z4136⟩,⟨(R u85 Z1066 85),(R (R Z2273 u100 100) u124 124),Z3862,(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1142 21),Z2415,(R Z3915 u124 124)⟩,⟨Z353,Z1447,(R u114 Z2792 114),Z3988⟩,⟨Z598,Z1655,Z3317,Z4068⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z2000 101),Z3656,Z4163⟩⟩,⟨⟨Z88,Z1196,(R Z2483 u110 110),Z3933⟩,⟨Z471,Z1520,Z2852,Z4010⟩,⟨Z657,(R u36 Z1773 36),Z3399,Z4092⟩,⟨Z945,Z2051,Z3755,Z945⟩⟩,⟨⟨Z155,Z1224,(R (R Z2618 u49 49) u59 59),Z3950⟩,⟨Z503,Z1550,(R u58 (R u57 Z2949 57) 58),Z4029⟩,⟨(R Z720 u110 110),(R u37 Z1874 37),Z3505,(R Z4121 u124 124)⟩,⟨(R Z1013 u28 28),Z2170,Z3824,(R Z1013 u28 28)⟩⟩,⟨⟨Z284,(R (R (R Z1364 u25 25) u28 28) u59 59),(R u114 Z2677 114),Z3968⟩,⟨Z542,Z1591,(R (R (R Z3207 u110 110) u122 122) u125 125),Z4048⟩,⟨Z808,(R u101 Z1932 101),Z3579,(R Z4140 u63 63)⟩,⟨(R u21 Z1077 21),(R (R (R Z2325 u105 105) u110 110) u125 125),Z3868,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u85 Z1159 85),Z2424,Z3919⟩,⟨Z403,(R u85 Z1481 85),(R u114 Z2797 114),Z3992⟩,⟨Z611,(R u37 (R u1 Z1672 1) 37),Z3322,Z4073⟩,⟨Z900,Z2019,Z3663,(R Z4167 u63 63)⟩⟩,⟨⟨(R u65 Z115 65),Z1201,(R u114 Z2580 114),(R Z3937 u124 124)⟩,⟨Z484,Z1533,(R Z2880 u64 64),Z4014⟩,⟨(R Z669 u69 69),(R Z1812 u100 100),Z3434,(R Z4097 u124 124)⟩,⟨Z957,(R Z2058 u100 100),Z3760,Z957⟩⟩,⟨⟨(R u36 Z160 36),Z1288,Z2647,Z3956⟩,⟨Z512,Z1558,(R u58 (R u57 Z2956 57) 58),(R Z4033 u63 63)⟩,⟨(R Z747 u16 16),(R u101 Z1890 101),Z3519,Z4126⟩,⟨Z1037,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3829,Z1037⟩⟩,⟨⟨(R Z296 u69 69),Z1421,Z2700,Z3976⟩,⟨Z547,Z1599,Z3292,Z4054⟩,⟨Z812,(R u101 Z1941 101),Z3615,(R Z4151 u124 124)⟩,⟨Z1102,Z2343,Z3881,Z1102⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1180,Z2430,Z3923⟩,⟨(R u65 Z437 65),Z1501,Z2813,Z3998⟩,⟨Z616,(R u36 Z1723 36),Z3328,Z4077⟩,⟨Z921,Z2026,Z3670,Z921⟩⟩,⟨⟨(R u65 Z127 65),Z1214,(R (R u114 (R Z2589 u113 113) 114) u122 122),Z3941⟩,⟨Z491,Z1539,(R Z2885 u64 64),Z4018⟩,⟨(R Z692 u16 16),(R u36 Z1825 36),Z3447,(R Z4101 u63 63)⟩,⟨Z970,(R Z2063 u100 100),Z3764,Z970⟩⟩,⟨⟨Z173,(R (R Z1336 u89 89) u122 122),(R u36 Z2655 36),(R Z3960 u63 63)⟩,⟨Z519,Z1580,(R u123 (R u121 Z3039 121) 123),Z4039⟩,⟨Z771,(R u101 Z1898 101),Z3528,(R Z4130 u124 124)⟩,⟨(R u21 Z1044 21),Z2253,Z3854,(R u21 Z1044 21)⟩⟩,⟨⟨Z309,Z1426,(R u101 (R u85 Z2742 85) 101),(R Z3980 u63 63)⟩,⟨Z556,(R (R (R Z1629 u16 16) u28 28) u64 64),Z3299,Z4059⟩,⟨Z820,(R u37 Z1969 37),Z3619,Z4155⟩,⟨(R u85 Z1107 85),Z2382,Z3899,(R u85 Z1107 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
