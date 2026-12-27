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
private def s2612788 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10939924496) (lf 57349) (lf 57349)) (lf 123705863954577) (lf 105015642808479) (lf 131957033582760)) (node (node (lf 92918464454789) (lf 138549069316126) (lf 92918464454789) (lf 92918464454789)) (lf 128104984289447) (lf 1477237857751433224) (lf 25233924200)) (node (node (lf 29139004465157) (lf 12214689846) (lf 29139004465157) (lf 29139004465157)) (lf 35737416605737) (lf 132505178579089) (lf 3178789)) (node (node (lf 101715094462613) (lf 16912449643) (lf 101715094462613) (lf 101715094462613)) (lf 864792845495992488) (lf 6510338079) (lf 3178833))) (node (node (node (lf 1409392645) (lf 86871619387416) (lf 1409392645) (lf 1409392645)) (lf 1368227) (lf 106115557105825) (lf 16980484301)) (node (node (lf 918828891648401540) (lf 14362632278) (lf 918828891648401540) (lf 918828891648401540)) (lf 1925293) (lf 7315529805) (lf 141304224686305)) (node (node (lf 117110136316053) (lf 14227767363) (lf 117110136316053) (lf 117110136316053)) (lf 132503030849681) (lf 188022797295686) (lf 3309867)) (node (lf 10404369013426501148690) (lf 33539064504349) (lf 1585320401457348688) (lf 3440993))) (node (node (node (lf 2617319431) (lf 10201530392) (lf 2617319431) (lf 2617319431)) (lf 30239724216359) (lf 1613893) (lf 132507191861423)) (node (node (lf 927837190414786694) (lf 105564391079976) (lf 927837190414786694) (lf 927837190414786694)) (lf 12684992677) (lf 6375989319) (lf 3326211)) (node (node (lf 47832447000599) (lf 16912449603) (lf 47832447000599) (lf 47832447000599)) (lf 33538661720085) (lf 123159866687700) (lf 3506487)) (node (lf 10478164998020038606868) (lf 139100906021021) (lf 15637979301) (lf 3285391))) (node (node (node (lf 1122313) (lf 138548935098396) (lf 1122313) (lf 1122313)) (lf 127005338427527) (lf 98531217821735768159698950) (lf 9445818464107210014896)) (node (node (lf 10134659219) (lf 116560312827956) (lf 10134659219) (lf 10134659219)) (lf 91277957943850287122137102) (lf 6510223439) (lf 3277079)) (node (node (lf 100615985488019) (lf 138552827412566) (lf 100615985488019) (lf 100615985488019)) (lf 1396149973036613654) (lf 68725987057741) (lf 3342661)) (node (lf 105014032031887) (lf 35738356211759) (lf 1908841) (lf 3539321)))) (node (node (node (node (lf 1335429) (lf 105562780467216) (lf 1335429) (lf 1335429)) (lf 123705863938201) (lf 1441187619047702576) (lf 1941739)) (node (node (lf 756683911430455428) (lf 12080930868) (lf 756683911430455428) (lf 756683911430455428)) (lf 128105521225897) (lf 1679555) (lf 1711436585126035516)) (node (node (lf 83418980840616371454885892) (lf 138550679928886) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 35737416572945) (lf 1080978823360118928) (lf 3227943)) (node (node (lf 101715094446217) (lf 16912449656) (lf 101715094446217) (lf 101715094446217)) (lf 1531963) (lf 105784551419033653416149022) (lf 3424599))) (node (node (node (lf 4630814725) (lf 98966247473176) (lf 4630814725) (lf 4630814725)) (lf 10773096719422698307588) (lf 141300197695649) (lf 1957999)) (node (node (lf 17043571204103) (lf 15436374118) (lf 17043571204103) (lf 17043571204103)) (lf 1925307) (lf 100344827939109294114897932) (lf 141304157569248)) (node (node (lf 117110136283269) (lf 15033172035) (lf 117110136283269) (lf 117110136283269)) (lf 106114751766673) (lf 1540282755446259734) (lf 3211569)) (node (lf 102815008776339) (lf 35738221912093) (lf 193520556802128) (lf 3539297))) (node (node (node (lf 4765048839) (lf 92369446043676) (lf 4765048839) (lf 4765048839)) (lf 56627600613383) (lf 11953868503918561476612) (lf 1974385)) (node (node (lf 10035389090457605734408) (lf 117659019165736) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 15906349229) (lf 100949364644900102929432590) (lf 3482023)) (node (node (lf 84022336846697872777953286) (lf 126458065109076) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 101716973625493) (lf 1794139) (lf 3277117)) (node (lf 103914386186381) (lf 106115557073053) (lf 15570862244) (lf 3457393))) (node (node (node (lf 13745036271621) (lf 98966650126366) (lf 13745036271621) (lf 13745036271621)) (lf 8486285992611741450374) (lf 963883583311200390) (lf 9445818463007429755056)) (node (node (lf 1220629) (lf 12080472116) (lf 1220629) (lf 1220629)) (lf 12819226791) (lf 7583965261) (lf 3424537)) (node (node (lf 118209782210711) (lf 131956428636256) (lf 118209782210711) (lf 118209782210711)) (lf 12282290327) (lf 105181121531399715726983244) (lf 3424585)) (node (lf 8191210140627843104918) (lf 4362592287) (lf 8121032807) (lf 3416479)))) (node (node (node (node (lf 1597575) (lf 117657408552976) (lf 1597575) (lf 1597575)) (lf 106113677861009) (lf 175926223011888) (lf 68727060930605)) (node (node (lf 86321394720901) (lf 12886237248) (lf 86321394720901) (lf 86321394720901)) (lf 8560118009301034123428) (lf 1794255) (lf 17181941948)) (node (node (lf 99516339626131) (lf 117660629778496) (lf 99516339626131) (lf 99516339626131)) (lf 91880723694654925561987088) (lf 119311307415701) (lf 3424553)) (node (lf 7969714099905612644488) (lf 12819341499) (lf 123710025162911) (lf 3178845))) (node (node (node (lf 11074117765) (lf 13087473688) (lf 11074117765) (lf 11074117765)) (lf 11611218085) (lf 9445602264933595480224) (lf 7584211023)) (node (node (lf 87420906365063) (lf 16107044899) (lf 87420906365063) (lf 87420906365063)) (lf 4094042157) (lf 15906480325) (lf 3162371)) (node (node (lf 17044108140563) (lf 876611) (lf 17044108140563) (lf 17044108140563)) (lf 132504104607913) (lf 119311441649815) (lf 3391797)) (node (lf 981871590655615122) (lf 68723570745373) (lf 123709622460577) (lf 3506535))) (node (node (node (lf 11208302727) (lf 13087506460) (lf 11208302727) (lf 11208302727)) (lf 88859811120685952352403462) (lf 954875284410613892) (lf 13577312605488510795824)) (node (node (lf 7674566190327676371080) (lf 15771959336) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3288719399) (lf 14027448463) (lf 3490055)) (node (node (lf 100615582834835) (lf 14228062292) (lf 100615582834835) (lf 100615582834835)) (lf 101167217803412) (lf 14899962010) (lf 3440961)) (node (lf 846764701413228692) (lf 139100905971885) (lf 61029942616135) (lf 3309941))) (node (node (node (lf 22541666230281) (lf 13087522846) (lf 22541666230281) (lf 22541666230281)) (lf 57727649128457) (lf 5436399625) (lf 1024085)) (node (node (lf 29139004465171) (lf 138550545711156) (lf 29139004465171) (lf 29139004465171)) (lf 16040583343) (lf 7583965201) (lf 3293467)) (node (node (lf 13745439023113) (lf 15772467302) (lf 13745439023113) (lf 13745439023113)) (lf 101717107974297) (lf 1826911) (lf 3162443)) (node (lf 88521357631641) (lf 4228309023) (lf 66528037642281) (lf 3441023)))) (node (node (node (node (lf 1089541) (lf 131951059927056) (lf 1089541) (lf 1089541)) (lf 1335331) (lf 141300197744829) (lf 16175177933)) (node (node (lf 112711552868493) (lf 1597603) (lf 112711552868493) (lf 112711552868493)) (lf 8560118009301034107016) (lf 1053962173398220994) (lf 25636487262)) (node (node (lf 99516339658901) (lf 15772155968) (lf 99516339658901) (lf 99516339658901)) (lf 97318524493969) (lf 14295793812) (lf 3162411)) (node (lf 7969822190145161560200) (lf 1548349) (lf 1008928926708973774) (lf 3211615))) (node (node (node (lf 13221798021) (lf 126454038577176) (lf 13221798021) (lf 13221798021)) (lf 12148121765) (lf 565315) (lf 7449731119)) (node (node (lf 113810124972175) (lf 16912449571) (lf 113810124972175) (lf 113810124972175)) (lf 11879686309) (lf 1695823) (lf 3252619)) (node (node (lf 30238650343447) (lf 16107044931) (lf 30238650343447) (lf 30238650343447)) (lf 8855301943827497320616) (lf 123709622509781) (lf 3522869)) (node (lf 33537050976269) (lf 106115557187741) (lf 1153045214564843680) (lf 3309933))) (node (node (node (lf 11208417415) (lf 126454307012636) (lf 11208417415) (lf 11208417415)) (lf 100616656707719) (lf 6912925767) (lf 141303419314385)) (node (node (lf 1204243) (lf 100067638165556) (lf 1204243) (lf 1204243)) (lf 3154436111) (lf 14966972559) (lf 3178773)) (node (node (lf 118208171548823) (lf 14362173526) (lf 118208171548823) (lf 118208171548823)) (lf 34638307581975) (lf 68725718605853) (lf 3547567)) (node (lf 10551960965571011592206) (lf 9298023808194401632412) (lf 1612349146718330918) (lf 3424633))) (node (node (node (lf 84122371432583) (lf 126454441230366) (lf 84122371432583) (lf 84122371432583)) (lf 10920940892388331929608) (lf 1477237857751449668) (lf 1892567)) (node (node (lf 46731190542357) (lf 116560447045686) (lf 46731190542357) (lf 46731190542357)) (lf 35737416622121) (lf 123709085573265) (lf 3490077)) (node (node (lf 1261021641035644936) (lf 16107044971) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 106115288703145) (lf 53332690001999) (lf 3293515)) (node (lf 88521357598865) (lf 106115691372719) (lf 16175145191) (lf 83572547584016))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 92368640737296) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 123708011454623) (lf 864796144299327662) (lf 1925227)) (node (node (lf 92919001325701) (lf 11274616867) (lf 92919001325701) (lf 92919001325701)) (lf 128104984289445) (lf 745549) (lf 2072701)) (node (node (lf 46731190509573) (lf 15772074038) (lf 46731190509573) (lf 46731190509573)) (lf 62125695672361) (lf 132506252353681) (lf 3227941)) (node (node (lf 119307280507017) (lf 16913358972) (lf 119307280507017) (lf 119307280507017)) (lf 833265998702641304) (lf 6376087639) (lf 3211601))) (node (node (node (lf 2483134469) (lf 10200834072) (lf 2483134469) (lf 2483134469)) (lf 1351717) (lf 141300197728433) (lf 16980484269)) (node (node (lf 918828892453732493) (lf 15033172003) (lf 918828892453732493) (lf 918828892453732493)) (lf 1433763) (lf 6241755205) (lf 141304224686273)) (node (node (lf 99516339626117) (lf 14228676692) (lf 99516339626117) (lf 99516339626117)) (lf 106114751766697) (lf 188022797295638) (lf 3326251)) (node (lf 87421711769747) (lf 35738221977645) (lf 193520556818524) (lf 3473761))) (node (node (node (lf 4764803079) (lf 138548666662936) (lf 4764803079) (lf 4764803079)) (lf 56628003282983) (lf 5704884293) (lf 131407143362735)) (node (node (lf 1187857) (lf 11274838056) (lf 1187857) (lf 1187857)) (lf 11611185293) (lf 7449731143) (lf 3350935)) (node (node (lf 47832446984211) (lf 16913031292) (lf 47832446984211) (lf 47832446984211)) (lf 1387141674136010772) (lf 119311374647448) (lf 3522871)) (node (lf 10478164998020038557708) (lf 106115557138605) (lf 15906414757) (lf 3342703))) (node (node (node (lf 22541666164743) (lf 10603487262) (lf 22541666164743) (lf 22541666164743)) (lf 127005875298439) (lf 118211393151111) (lf 8892402629997261095088)) (node (node (lf 10403094675) (lf 117659824472116) (lf 10403094675) (lf 10403094675)) (lf 11879702695) (lf 7583965263) (lf 3293463)) (node (node (lf 118208171532435) (lf 126458870415456) (lf 118208171532435) (lf 118208171532435)) (lf 1396149973036613654) (lf 53332555702301) (lf 3227975)) (node (lf 122608365592727) (lf 35738356211743) (lf 66528037642343) (lf 3187075)))) (node (node (node (node (lf 1597573) (lf 9664225296) (lf 1597573) (lf 1597573)) (lf 106113677893777) (lf 175926223028284) (lf 1958123)) (node (node (lf 756688309476966532) (lf 12214255651) (lf 756688309476966532) (lf 756688309476966532)) (lf 128104984289417) (lf 1794253) (lf 141304224653501)) (node (node (lf 86321931657363) (lf 12885450816) (lf 86321931657363) (lf 86321931657363)) (lf 62126769446953) (lf 1744981) (lf 3309863)) (node (lf 119307817394313) (lf 4228358203) (lf 123710025195735) (lf 3473751))) (node (node (node (lf 9463472261) (lf 100065759117336) (lf 9463472261) (lf 9463472261)) (lf 10773132750418740527108) (lf 7121298999747529801888) (lf 7584211047)) (node (node (lf 25840603766799) (lf 1925155) (lf 25840603766799) (lf 25840603766799)) (lf 1053944579064430754) (lf 14027432133) (lf 141304157569216)) (node (node (lf 6641530511650192507012) (lf 15033983072) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 132504104607917) (lf 14967054551) (lf 3244337)) (node (lf 120407194820755) (lf 68723839311917) (lf 123710025179345) (lf 3359079))) (node (node (node (lf 79187223900077411688054791) (lf 98966515908636) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 56628540203047) (lf 14295867589) (lf 62129722499121)) (node (node (lf 97316511015053) (lf 123156577386536) (lf 97316511015053) (lf 97316511015053)) (lf 15906218125) (lf 14027448519) (lf 3514795)) (node (node (lf 84023517438318590189256710) (lf 14227955796) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 103915996881045) (lf 6376104027) (lf 3350935)) (node (lf 103914654638229) (lf 139101174472877) (lf 15839297700) (lf 3482023))) (node (node (node (lf 22541666164741) (lf 100066161770526) (lf 22541666164741) (lf 22541666164741)) (lf 8486322024707295297670) (lf 1035941177349128326) (lf 1024121)) (node (node (lf 15944596496403) (lf 15772057652) (lf 15944596496403) (lf 15944596496403)) (lf 11745419407) (lf 62128917192781) (lf 3473689)) (node (node (lf 6715326495144419672198) (lf 15033368672) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 855785096552431766) (lf 105181121531399715726983196) (lf 3457353)) (node (lf 8191210140627843104910) (lf 4228341815) (lf 66527500754985) (lf 3539325)))) (node (node (node (node (lf 1335443) (lf 123154966773776) (lf 1335443) (lf 1335443)) (lf 123705863905425) (lf 106115691421881) (lf 13429788193594314407980)) (node (node (lf 112709673787525) (lf 548899) (lf 112709673787525) (lf 112709673787525)) (lf 8560081976655523119240) (lf 1925327) (lf 16980476092)) (node (node (lf 117108525670547) (lf 123158187999296) (lf 117108525670547) (lf 117108525670547)) (lf 91882494582086001678942224) (lf 14497259716) (lf 3457321)) (node (lf 7969822190145161576596) (lf 12685107355) (lf 123710025097375) (lf 3277149))) (node (node (node (lf 13221601413) (lf 116558433779736) (lf 13221601413) (lf 13221601413)) (lf 99517145063557) (lf 9445602264933327044768) (lf 7584210991)) (node (node (lf 96216999387271) (lf 16107462768) (lf 96216999387271) (lf 96216999387271)) (lf 7315267629) (lf 13758931085) (lf 3187075)) (node (node (lf 30238247673875) (lf 1925187) (lf 30238247673875) (lf 30238247673875)) (lf 132503030800529) (lf 14564384919) (lf 3424565)) (node (lf 981886983952629915) (lf 95509714830349899919622172) (lf 1153045214564909264) (lf 3539303))) (node (node (node (lf 13355786375) (lf 116558702215196) (lf 13355786375) (lf 13355786375)) (lf 100617059377319) (lf 1630279) (lf 13577312605488242360368)) (node (node (lf 7674638256168252850316) (lf 131952670539816) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4228259887) (lf 14966972615) (lf 3211535)) (node (node (lf 118207768879251) (lf 138552693194836) (lf 118207768879251) (lf 118207768879251)) (lf 103366241058964) (lf 53332555817045) (lf 3473729)) (node (lf 846764701413228684) (lf 139100905971869) (lf 57731273252903) (lf 3252619))) (node (node (node (lf 1677860873) (lf 116558836432926) (lf 1677860873) (lf 1677860873)) (lf 10920688686960707141640) (lf 7047012361) (lf 1024053)) (node (node (lf 46731190509587) (lf 105565330604086) (lf 46731190509587) (lf 46731190509587)) (lf 16040452239) (lf 62128917192721) (lf 3375389)) (node (node (lf 1261021641035644936) (lf 131956831289446) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 106115288719529) (lf 53332690034775) (lf 3195211)) (node (lf 88521357631633) (lf 4228243487) (lf 7584161833) (lf 3473791)))) (node (node (node (node (lf 1409359877) (lf 9664659472) (lf 1409359877) (lf 1409359877)) (lf 303139) (lf 141300197744825) (lf 16175177901)) (node (node (lf 95118293049477) (lf 14227767331) (lf 95118293049477) (lf 95118293049477)) (lf 385069) (lf 1679437) (lf 25636487230)) (node (node (lf 117108525703317) (lf 131954281152576) (lf 117108525703317) (lf 117108525703317)) (lf 132503030849705) (lf 118761551593620) (lf 3195179)) (node (lf 1269787) (lf 35738222026805) (lf 1004422578034032798) (lf 3318163))) (node (node (node (lf 7231862348606289805445) (lf 10201423896) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12148056197) (lf 581699) (lf 110620845065368920025317422)) (node (node (lf 96217938911367) (lf 16912769148) (lf 96217938911367) (lf 96217938911367)) (lf 12685025453) (lf 5436465223) (lf 3260675)) (node (node (lf 47830836387863) (lf 16107724912) (lf 47830836387863) (lf 47830836387863)) (lf 8855234388183685070992) (lf 119311441764505) (lf 3359031)) (node (lf 51131384569869) (lf 139101174472891) (lf 9445746397715736690848) (lf 3342701))) (node (node (node (lf 13355901063) (lf 15771861020) (lf 13355901063) (lf 13355901063)) (lf 127004935774343) (lf 5839052807) (lf 141303419314353)) (node (node (lf 1543675923) (lf 105565196386356) (lf 1543675923) (lf 1543675923)) (lf 7449468967) (lf 16040714383) (lf 3227925)) (node (node (lf 100615582834823) (lf 15772336214) (lf 100615582834823) (lf 100615582834823)) (lf 170428463505446) (lf 53332555767885) (lf 3178821)) (node (lf 10551960982613777399830) (lf 1564735) (lf 1612345848116068390) (lf 3449251))) (node (node (node (lf 92918464454791) (lf 15771877406) (lf 92918464454791) (lf 92918464454791)) (lf 10920940892388331913224) (lf 1477224662940811272) (lf 1892535)) (node (node (lf 29138736029701) (lf 117659958689846) (lf 29138736029701) (lf 29138736029701)) (lf 62125695688745) (lf 132505178595473) (lf 3522845)) (node (node (lf 153933305790472) (lf 16108052592) (lf 153933305790472) (lf 153933305790472)) (lf 106115288703129) (lf 6510338135) (lf 3342667)) (node (lf 106113677910169) (lf 106115691372703) (lf 15638257833) (lf 85771570872336))))) (node (node (node (node (node (lf 1106053) (lf 98965710602256) (lf 1106053) (lf 1106053)) (lf 88521223381137) (lf 1581121) (lf 893035)) (node (node (lf 92919001391241) (lf 11275624488) (lf 92919001391241) (lf 92919001391241)) (lf 101716168319113) (lf 12175328519692063703106) (lf 8389369917)) (node (node (lf 83417800140907063963435012) (lf 131953610063926) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 35737416605713) (lf 1080987069898670284) (lf 3309861)) (node (node (lf 119309428007063) (lf 16107110512) (lf 119309428007063) (lf 119309428007063)) (lf 864792845495894168) (lf 6376054863) (lf 3391829))) (node (node (node (lf 2483200005) (lf 10939990040) (lf 2483200005) (lf 2483200005)) (lf 29140078370853) (lf 141300197728417) (lf 15906480301)) (node (node (lf 918828892453707908) (lf 15033720928) (lf 918828892453707908) (lf 918828892453707908)) (lf 1532079) (lf 7315497029) (lf 141304224555201)) (node (node (lf 117108525670533) (lf 14362001475) (lf 117108525670533) (lf 117108525670533)) (lf 97318390276241) (lf 188022327394326) (lf 3457327)) (node (lf 102815008792731) (lf 35738221977629) (lf 1585320401457348688) (lf 3490145))) (node (node (node (lf 2617434119) (lf 86871887822876) (lf 2617434119) (lf 2617434119)) (lf 30239321546759) (lf 5167947781) (lf 1080995317913600174)) (node (node (lf 10035389073414974177288) (lf 13087604776) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 15906218149) (lf 5302181903) (lf 3416479)) (node (node (lf 47832447049751) (lf 117661971955796) (lf 47832447049751) (lf 47832447049751)) (lf 103916265447589) (lf 123159866687640) (lf 3440955)) (node (lf 88521223397525) (lf 106115557138589) (lf 15839592644) (lf 3375473))) (node (node (node (lf 1677795335) (lf 10940039198) (lf 1677795335) (lf 1677795335)) (lf 6715398561535624495238) (lf 127007486173319) (lf 9445818464107209818288)) (node (node (lf 10403111059) (lf 123157382692916) (lf 10403111059) (lf 10403111059)) (lf 12819243183) (lf 62128917192783) (lf 3375385)) (node (node (lf 100615985488007) (lf 15033262176) (lf 100615985488007) (lf 100615985488007)) (lf 12819308727) (lf 68725987057693) (lf 3342663)) (node (lf 7010483411371519295630) (lf 4362592311) (lf 7584161895) (lf 3219847)))) (node (node (node (node (lf 1204359) (lf 13087408144) (lf 1204359) (lf 1204359)) (lf 123705863938193) (lf 1441187619047702576) (lf 1941613)) (node (node (lf 1155085) (lf 12215148598) (lf 1155085) (lf 1155085)) (lf 128105521160329) (lf 1925325) (lf 17181941996)) (node (node (lf 99516071190675) (lf 13087801408) (lf 99516071190675) (lf 99516071190675)) (lf 62125695639569) (lf 51132995510293) (lf 3326247)) (node (lf 119309428007049) (lf 4228341787) (lf 123710025195679) (lf 3490135))) (node (node (node (lf 10000343173) (lf 105563317338136) (lf 10000343173) (lf 10000343173)) (lf 99517413531813) (lf 9445602264933595545776) (lf 62129856897103)) (node (node (lf 9961593105863934074886) (lf 1335403) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1417261) (lf 15906513101) (lf 141304157438144)) (node (node (lf 7822122132367603810436) (lf 15435874371) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 132503030833297) (lf 122610110881943) (lf 3309873)) (node (lf 120409073901723) (lf 68723839311901) (lf 141302345490649) (lf 3424615))) (node (node (node (lf 9597689991) (lf 100066027552796) (lf 9597689991) (lf 9597689991)) (lf 56628540137479) (lf 117111747289221) (lf 13577312605488510992464)) (node (node (lf 114908697043081) (lf 126455112319016) (lf 114908697043081) (lf 114908697043081)) (lf 8707709976289488437388) (lf 14966989007) (lf 3547567)) (node (node (lf 84023517546408279781031942) (lf 15772319828) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 103366442524836) (lf 6241869851) (lf 3375425)) (node (lf 6936696433977169445004) (lf 139101174472861) (lf 129757942939812) (lf 3506545))) (node (node (node (lf 1677795333) (lf 105563719991326) (lf 1677795333) (lf 1677795333)) (lf 1384489) (lf 4765294601) (lf 991317)) (node (node (lf 29138736029715) (lf 131953475846196) (lf 29138736029715) (lf 29138736029715)) (lf 16040452263) (lf 7584096337) (lf 3490073)) (node (node (lf 7896026205551422750854) (lf 138553498501216) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 106115288719541) (lf 105181121517887267174711324) (lf 3490121)) (node (lf 8191210140627843072142) (lf 4228341791) (lf 7047274537) (lf 3359103)))) (node (node (node (node (lf 1597587) (lf 126453501706256) (lf 1597587) (lf 1597587)) (lf 123708011454617) (lf 106115691421873) (lf 13429788191944845393964)) (node (node (lf 95118293082253) (lf 1597475) (lf 95118293082253) (lf 95118293082253)) (lf 8560118005452542083208) (lf 1794243) (lf 140754468831420)) (node (node (lf 117110136283283) (lf 126456722931776) (lf 117110136283283) (lf 117110136283283)) (lf 91882494649641645491191824) (lf 14497259668) (lf 3506473)) (node (lf 7969822186296669536392) (lf 12819325083) (lf 122610245099679) (lf 3293533))) (node (node (node (lf 11074183301) (lf 117657945423896) (lf 11074183301) (lf 11074183301)) (lf 12148088997) (lf 9445602263833815416992) (lf 7449927759)) (node (node (lf 113809185431687) (lf 983075) (lf 113809185431687) (lf 113809185431687)) (lf 4094009381) (lf 15906480269) (lf 3195139)) (node (node (lf 47830433718291) (lf 1597547) (lf 47830433718291) (lf 47830433718291)) (lf 132504104607889) (lf 14967038151) (lf 3473717)) (node (lf 981886983818403986) (lf 95509714816837451367415836) (lf 1013431976446263456) (lf 3342697))) (node (node (node (lf 11208351879) (lf 117658213859356) (lf 11208351879) (lf 11208351879)) (lf 96218610196615) (lf 5839118407) (lf 13577312604388730732592)) (node (node (lf 7674638256168252850312) (lf 11275272232) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7449485359) (lf 13893165199) (lf 3326223)) (node (node (lf 87421443301511) (lf 123159664394326) (lf 87421443301511) (lf 87421443301511)) (lf 846777897163456660) (lf 68725987057755) (lf 3506497)) (node (lf 846764701413179532) (lf 139100905906333) (lf 61029808136231) (lf 3375481))) (node (node (node (lf 2751602697) (lf 117658348077086) (lf 2751602697) (lf 2751602697)) (lf 10920940892388331929636) (lf 7046995977) (lf 696373)) (node (node (lf 15944596496389) (lf 12214362166) (lf 15944596496389) (lf 15944596496389)) (lf 8781505959783715618958) (lf 101553901350691461298487312) (lf 3391773)) (node (node (lf 1261021641035644936) (lf 15436021862) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 106115288719513) (lf 6510338139) (lf 3244363)) (node (lf 106113677910173) (lf 106115691405495) (lf 8121032745) (lf 3506559)))) (node (node (node (node (lf 2483101701) (lf 138548129792016) (lf 2483101701) (lf 2483101701)) (lf 319523) (lf 141300197744817) (lf 139104396091597)) (node (node (lf 112711552966797) (lf 14228414548) (lf 112711552966797) (lf 112711552966797)) (lf 10994736881380318609442) (lf 5436448837) (lf 25636356158)) (node (node (lf 99516071190661) (lf 12885884992) (lf 99516071190661) (lf 99516071190661)) (lf 106114751783057) (lf 1761367) (lf 3244331)) (node (lf 17044376608787) (lf 35738222026781) (lf 1843297) (lf 3375457))) (node (node (node (lf 1105927) (lf 15771828248) (lf 1105927) (lf 1105927)) (lf 6641602578041397330052) (lf 1614019) (lf 132507192058063)) (node (node (lf 113810124955783) (lf 98967321215016) (lf 113810124955783) (lf 113810124955783)) (lf 11879686285) (lf 6376005711) (lf 3293443)) (node (node (lf 30238247673863) (lf 983107) (lf 30238247673863) (lf 30238247673863)) (lf 8855301943827497320592) (lf 123709622509721) (lf 3424567)) (node (lf 10478020865789331144716) (lf 103916399665309) (lf 1153045214162190496) (lf 3211631))) (node (node (node (lf 13356032135) (lf 131951865233436) (lf 13356032135) (lf 13356032135)) (lf 100617059360903) (lf 6912794631) (lf 132506789224625)) (node (node (lf 1812111379) (lf 12080144436) (lf 1812111379) (lf 1812111379)) (lf 4228243471) (lf 8781650092566125265038) (lf 3277077)) (node (node (lf 118207768879239) (lf 131955757547606) (lf 118207768879239) (lf 118207768879239)) (lf 170428463505430) (lf 68725987057749) (lf 3227973)) (node (lf 10551960982613777367054) (lf 35738356244535) (lf 13208364209916567142438) (lf 3473785))) (node (node (node (lf 92919001325703) (lf 131951999451166) (lf 92919001325703) (lf 92919001325703)) (lf 97318121824421) (lf 1477237857080344584) (lf 1761463)) (node (node (lf 46730922074117) (lf 123157516910646) (lf 46730922074117) (lf 46730922074117)) (lf 35737416622097) (lf 132506252353741) (lf 3490079)) (node (node (lf 153933305774088) (lf 983147) (lf 153933305774088) (lf 153933305774088)) (lf 101716973658265) (lf 53332690001951) (lf 3391821)) (node (lf 123705863954585) (lf 106115691307167) (lf 132506789404841) (lf 86871082516496))))) (node (node (node (node (node (lf 1204357) (lf 100065222246416) (lf 1204357) (lf 1204357)) (lf 106113677893785) (lf 1441187619047702576) (lf 909419)) (node (node (lf 684626317392527492) (lf 12080021539) (lf 684626317392527492) (lf 684626317392527492)) (lf 128105521160357) (lf 1695949) (lf 68726792364093)) (node (node (lf 83418980732527781374738436) (lf 12214796342) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 62126769446957) (lf 1008921229322190992) (lf 3211559)) (node (node (lf 101715631349909) (lf 138554572243056) (lf 101715631349909) (lf 101715631349909)) (lf 864792845361676440) (lf 6376054815) (lf 3359063))) (node (node (node (lf 4630683653) (lf 92369177608216) (lf 4630683653) (lf 4630683653)) (lf 29139809902597) (lf 141300197695665) (lf 9298240007368015970476)) (node (node (lf 1171471) (lf 15435874339) (lf 1171471) (lf 1171471)) (lf 1925295) (lf 7315628109) (lf 141303419248833)) (node (node (lf 117110136348821) (lf 14362894422) (lf 117110136348821) (lf 117110136348821)) (lf 132503030833321) (lf 1540282755446259734) (lf 3178801)) (node (lf 120407194837147) (lf 68723839311925) (lf 193520556818512) (lf 3514795))) (node (node (node (lf 4764917767) (lf 10940022812) (lf 4764917767) (lf 4764917767)) (lf 56628540153895) (lf 5704818693) (lf 1076488969238724782)) (node (node (lf 10035389090457605750792) (lf 116559507521576) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 12684992653) (lf 7449862223) (lf 3449251)) (node (node (lf 47832446984199) (lf 123159530176596) (lf 47832446984199) (lf 47832446984199)) (lf 103916265447573) (lf 123159866671256) (lf 3244349)) (node (lf 103914654638235) (lf 139101174472885) (lf 15839592612) (lf 3441009))) (node (node (node (lf 2751537159) (lf 92369580261406) (lf 2751537159) (lf 2751537159)) (lf 8486322024707362447522) (lf 1035945575865442498) (lf 9445818464106941382832)) (node (node (lf 84672462880915) (lf 126455917625396) (lf 84672462880915) (lf 84672462880915)) (lf 16040468655) (lf 6510223437) (lf 3408153)) (node (node (lf 118208171532423) (lf 15772418144) (lf 118208171532423) (lf 118208171532423)) (lf 12416639127) (lf 68725718491165) (lf 3375433)) (node (lf 8191075032088930599054) (lf 4362592303) (lf 62129454243881) (lf 3391869)))) (node (node (node (node (lf 1335431) (lf 116557896908816) (lf 1335431) (lf 1335431)) (lf 123708011454621) (lf 175926223028272) (lf 68727060930637)) (node (node (lf 24740957921293) (lf 12885426211) (lf 24740957921293) (lf 24740957921293)) (lf 6789194545579406164104) (lf 1695939) (lf 140754468831420)) (node (node (lf 117108257235091) (lf 116561118134336) (lf 117108257235091) (lf 117108257235091)) (lf 62126769446929) (lf 1531274456545656852) (lf 3375401)) (node (lf 6789122479188201341064) (lf 1414164371881811994) (lf 123710025162959) (lf 3539287))) (node (node (node (lf 13221568645) (lf 10201096216) (lf 13221568645) (lf 13221568645)) (lf 95119098552453) (lf 9445602264933595545760) (lf 62129856897071)) (node (node (lf 9961593105864873598982) (lf 1925283) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 3288703013) (lf 14027432077) (lf 141303352131776)) (node (node (lf 1237015) (lf 15436636262) (lf 1237015) (lf 1237015)) (lf 106114751733905) (lf 14564384967) (lf 3375413)) (node (lf 837756402579759250) (lf 33538661785629) (lf 141302345441489) (lf 3457383))) (node (node (node (lf 10134560903) (lf 105563585773596) (lf 10134560903) (lf 10134560903)) (lf 88859811084653856798556166) (lf 14295801989) (lf 13577312605488510992432)) (node (node (lf 6493974569610265067656) (lf 11275165736) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1433647) (lf 16040730831) (lf 3383707)) (node (node (lf 87421443301523) (lf 131955623329876) (lf 87421443301523) (lf 87421443301523)) (lf 103366442524820) (lf 14967070875) (lf 3408193)) (node (lf 720662262378037388) (lf 103915996946589) (lf 1892455) (lf 3539313))) (node (node (node (lf 2751537157) (lf 10603749406) (lf 2751537157) (lf 2751537157)) (lf 26940786663461) (lf 7047094343) (lf 991285)) (node (node (lf 46730922074131) (lf 12080578612) (lf 46730922074131) (lf 46730922074131)) (lf 12819226767) (lf 6510223377) (lf 3522841)) (node (node (lf 1253401) (lf 15435915366) (lf 1253401) (lf 1253401)) (lf 101717107974313) (lf 105181121531399715324264476) (lf 3539273)) (node (lf 8191210140077751713934) (lf 4228309039) (lf 8121098345) (lf 3383707)))) (node (node (node (node (lf 873787397950718084) (lf 15771762704) (lf 873787397950718084) (lf 873787397950718084)) (lf 123708011454609) (lf 106115691421857) (lf 16980517101)) (node (node (lf 112710479126669) (lf 1335363) (lf 112710479126669) (lf 112710479126669)) (lf 8560118009301034123400) (lf 1925339) (lf 7449862207)) (node (node (lf 86321931657349) (lf 12885778496) (lf 86321931657349) (lf 86321931657349)) (lf 106114751783081) (lf 118761551593620) (lf 3522857)) (node (lf 7969822190145161576584) (lf 104466222637210) (lf 122609976598687) (lf 3342685))) (node (node (node (lf 13221666949) (lf 123155503644696) (lf 13221666949) (lf 13221666949)) (lf 11342749829) (lf 1597507) (lf 7449927727)) (node (node (lf 96217938927759) (lf 1335416) (lf 96217938927759) (lf 96217938927759)) (lf 7315365933) (lf 1062963875027648652) (lf 3227907)) (node (node (lf 17044108140551) (lf 1925315) (lf 17044108140551) (lf 17044108140551)) (lf 7084346957107568115856) (lf 999917878962077846) (lf 3506485)) (node (lf 1286173) (lf 106115557187765) (lf 1153045214564909216) (lf 3178861))) (node (node (node (lf 13355835527) (lf 123155772080156) (lf 13355835527) (lf 13355835527)) (lf 127005338443943) (lf 6912860231) (lf 141303419363565)) (node (node (lf 7674638256168252833928) (lf 138549740404776) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4228243495) (lf 16040845519) (lf 3522833)) (node (node (lf 100615985504407) (lf 126458199326806) (lf 100615985504407) (lf 100615985504407)) (lf 1499191) (lf 53332555816989) (lf 3522881)) (node (lf 1302559) (lf 9298023808194401697964) (lf 1612349146718330950) (lf 3408249))) (node (node (node (lf 2751668233) (lf 123155906297886) (lf 2751668233) (lf 2751668233)) (lf 10920940888539839889416) (lf 7047094281) (lf 1675407239156498484)) (node (node (lf 29139004497941) (lf 13087719478) (lf 29139004497941) (lf 29139004497941)) (lf 1450033) (lf 132506252353743) (lf 3440925)) (node (node (lf 153933305790484) (lf 138553901154406) (lf 153933305790484) (lf 153933305790484)) (lf 101717107875993) (lf 53332690034719) (lf 3260747)) (node (lf 123705863954589) (lf 106115691405471) (lf 13282196226605860044840) (lf 3539327)))) (node (node (node (node (lf 4630585349) (lf 85772107743256) (lf 4630585349) (lf 4630585349)) (lf 1351843) (lf 106115557171377) (lf 139104396091565)) (node (node (lf 774704907479523460) (lf 14362001443) (lf 774704907479523460) (lf 774704907479523460)) (lf 1433773) (lf 6241787981) (lf 210014103650366)) (node (node (lf 117108257235077) (lf 138551351017536) (lf 117108257235077) (lf 117108257235077)) (lf 132504104607919) (lf 52232641372183) (lf 3260715)) (node (lf 32437673631771) (lf 68723839311931) (lf 53332690051153) (lf 3408225))) (node (node (node (lf 1543577607) (lf 131951596797976) (lf 1543577607) (lf 1543577607)) (lf 1368103) (lf 1630403) (lf 132507192058031)) (node (node (lf 113811198828687) (lf 100066832859176) (lf 113811198828687) (lf 113811198828687)) (lf 15906250925) (lf 7449747535) (lf 3318163)) (node (node (lf 47830433718279) (lf 1597560) (lf 47830433718279) (lf 47830433718279)) (lf 1482805) (lf 123709622493337) (lf 3473719)) (node (lf 10478164980977407000588) (lf 139100906021045) (lf 15906709701) (lf 3244399))) (node (node (node (lf 7305658333200028598407) (lf 10469965852) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 127005875364007) (lf 56630687883271) (lf 9445818464107210014928)) (node (node (lf 1812127763) (lf 13087703092) (lf 1812127763) (lf 1812127763)) (lf 7449600047) (lf 1712209) (lf 3211543)) (node (node (lf 118209782161559) (lf 14362280022) (lf 118209782161559) (lf 118209782161559)) (lf 170427993604118) (lf 53332555767837) (lf 3293509)) (node (lf 88521357615255) (lf 4362592315) (lf 1071984270166769830) (lf 3506553))) (node (node (node (lf 84122371432581) (lf 10604183582) (lf 84122371432581) (lf 84122371432581)) (lf 92919941079177) (lf 1477237857751449608) (lf 15436791990)) (node (node (lf 46732801155093) (lf 126456051843126) (lf 46732801155093) (lf 46732801155093)) (lf 62126769446959) (lf 123709085556881) (lf 3522847)) (node (node (lf 84122774184073) (lf 1925240) (lf 84122774184073) (lf 84122774184073)) (lf 106115288604825) (lf 6510338127) (lf 3359055)) (node (lf 106113677910161) (lf 105015911309471) (lf 16175145129) (lf 9663963152))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x14824c5c3e30815 0xe64349498d88b2 0x26463ed87a0931f 0x26562d189938dd2) (w 0x149a4cbc3f10d39 0x5ec37286cf0f0e 0x149a4cdc57d1333 0xdec1a7499d8afa)) (q (w 0x1e1a4d0c3c5133f 0x26963b389a38fde 0x1e2c36487af0bb5 0x17b412385270d93) (w 0x1fbc39d49a788b2 0xd744d5c6e51353 0x265a4d7c177135b 0x1fa43f349b18b02))) (q (q (w 0xfbc120835a8fcf 0x26d60a081769367 0xd4a4dbc62b0d35 0x185c34649b9846a) (w 0x71407181ae9377 0x26fe4d186e4937b 0x270e0bd89c18a46 0x1fc434e49c580e6)) (q (w 0xd724e3c7890d8e 0x1fbc3f649c9828a 0x53c0aa80169397 0x273e4e38522939b) (w 0x26724e8c1450b0e 0x185c478499d8276 0x185c4a949d391da 0x80c44049d5929e)))) (q (q (q (w 0x65a4ebc96d123e 0xdec46049d983fa 0xff415549db86fa 0x7ec0cb49dd87ee) (w 0x278611a829493bf 0x145237ac7e90de9 0x80c48e49e38242 0x1d3a4f2c96b10fe)) (q (w 0x1f943b949e78fd2 0x24741bf88d493d3 0x27b63f7879c93d7 0x27c62d389ef8fda) (w 0x1cca4f9c37d11a9 0x178c32947338fb6 0x1ebc3e5878a93eb 0x27e63f4878493ef))) (q (q (w 0x23ca4fdc6170b89 0x22fa4fec8c106ee 0x27f64fe837506fe 0x14844f6c9ed0f0d) (w 0x1e963d387a493ff 0x280e2d38a018eaa 0x20b24f3c9e70e61 0x276e4ed882706f2)) (q (w 0x1a72502c9f311dd 0x1fbc3a64a0787ca 0x52636f81489413 0xd6c36fc9a90e99) (w 0x7c40f24a0b881e 0x212c0908852941b 0x284619182aa941f 0xb6616e82d906b5))))) (q (q (q (q (w 0x1f12509c1f103cd 0x285e3d58a158fde 0x286646c812111f1 0x286e477812112a1) (w 0x1b8a50ec6170d29 0x1b2c37c46bf8d7e 0x1be611a834c8dc7 0x287e4768121129d)) (q (w 0x1de2510c79d0b4d 0xa7424287210f36 0x289608a834e9447 0xd52262c4c50a41) (w 0xf1c3484a27845a 0xa7436187229453 0x28ae12c836a8e47 0x2382516c3d30d21))) (q (q (w 0x283e50781190236 0x28be2d38a01081d 0x1cc2518c2b90555 0x24fc00b4a338fd2) (w 0xddc483493f916e 0x28de30e8694946b 0xd3a51cc1a3002d 0x28f60938a3b87a6)) (q (w 0x1fb251fc25306d5 0x85446d4a419412 0x88414a4a4391ca 0x1f6c3ec4a45843e) (w 0x642523c7510fb3 0x1fbc3d54a498412 0x292e30b86608f57 0x1fb2390c7210539)))) (q (q (q (w 0x29044db47ed942a 0x1b3c3c38522942b 0x169c527c79d149b 0x2194438801694a3) (w 0x5640ae815310cb 0x249c4e6887490e3 0x21ca438c8711142 0x2736491889d139a)) (q (w 0x2942529c67d1119 0xf3421a4a518af6 0x1b7c2054a55840e 0x2966227851694af) (w 0x144a505c3e51415 0xf941ad4a5b8896 0xf9452b835a94bb 0x1c443ed875094af))) (q (q (w 0x29862a7859894bf 0x298e0f681e509a6 0x1d04365878d0a41 0x29961f2857b06b6) (w 0x1e22533c2230b8d 0x29ae3f88a698fb6 0xfa42074a6d8a42 0x1b3c3c3852094df)) (q (w 0x29ce3ed876894e3 0x29de23f8a758f42 0x1f6c39e4a798b4e 0xd6c53dc7f10e7b) (w 0x1f4c35b4a7d8d3a 0x112253fc0030e3a 0x12143b886b30eb6 0x172416286269503)))))) (q (q (q (q (q (w 0xf4415542c58b8a 0x2a163ed87109507 0xefc5414a878f8e 0x11e453887669507) (w 0x1b1c3c485209513 0x1b3c39d835e8d8f 0x2a2e2bd85208f13 0x171a546c1a70aa1)) (q (w 0x8e41a64a8f8c42 0xf041ea82aa9523 0x2a4e11a85c68783 0x100a54ac9ef0d39) (w 0x2a5e0f681e7072a 0x1e32360c6c30d81 0x4441a746c38f4e 0x2a6e1f28a7c9533))) (q (q (w 0x29f254ec12303a9 0x102a54fc58107e2 0x2a8e2d18aa19402 0x16a24ffc9ff0b45) (w 0x1e342924aa589da 0x2a9e1b087410d96 0x1e34365874106bd 0x1e3609d899a8d97)) (q (w 0x1c544cdc7a70ed9 0x1bbe36686ee9553 0x13cc2d34aab82fa 0x1ae435b8002955b) (w 0x1ae64ca817c8d6f 0x5ea4cac1a503d1 0x1c8c3e14aaf80e2 0x1c464c887109563)))) (q (q (q (w 0x1d0a38bc6cd0e2d 0x26461ad87438d9a 0x11fa559c2570555 0x1dc55ac4ed0be6) (w 0x1b363668738956f 0x16a239cca7f0539 0x13b423c4a7f94ea 0x1c7638e829c9573)) (q (w 0x121255dc07708f9 0xedc15547758eea 0xf3c1de82aa957b 0x1f263e587c8957f) (w 0x1fa43734ac18f46 0x1cf452e47318e62 0xb041a74ac38ea2 0x1dae3e5876a958b))) (q (q (w 0x2b260be8ac78dd6 0x752565c39914ad 0x1e142874acd8122 0x188c34946c58d8a) (w 0x2b3e3a8840e8f0b 0x2b4603b80731005 0x2ad603b8ac91569 0x5f4569c9930b51)) (q (w 0x2b5e31185c695ab 0x5ea56cc13906c1 0x1b9a4d5c3611356 0x1ac40014adb93f2) (w 0xfc456c46b18d66 0x1c4e3e587128d67 0x157c2d14ad98dd6 0x2b7e09e817a95bb))))) (q (q (q (q (w 0xd7a570c1ff0855 0x1f6c3744ae38282 0x5dc572c7510dd3 0x15ec4ff4ae7881e) (w 0x2bae0a0890495d3 0x2ac2576c13b10d5 0x1a7416f863b07be 0x1b40be4ab18d32)) (q (w 0x2826504878695df 0x1e7436787871515 0x3a428a46cf8b4e 0x2bc63ce85a28f0f) (w 0x5ea579c44f0b91 0x2bde2088af595ca 0x74257cc0fb02f9 0x2540694afb8346))) (q (q (w 0x9f613e85c695fb 0x7540e880911471 0x27b42d34a398a22 0x2b1c0bd4aff8a4e) (w 0x2c0e19680d29603 0x7b2582c44f0a31 0x15ec4644b07825e 0x2c2e0d180e69613)) (q (w 0x2aac3d44b0d8226 0x2c3e185885c9557 0x35406784af0a09 0x1cec3f7870e9623) (w 0x2c4e04280d48e77 0x7424e8c3f113a1 0x27a43cc4b15834e 0xe4c1eb4799890a)))) (q (q (q (w 0x27a617580c087af 0x2af258bc3090821 0x8ec1a84abd8786 0x2c4e1998b129633) (w 0x16d258dcaa908f9 0x2a1c13c4b1d8996 0x2c7e1d68410950f 0x2c862c383e90d39)) (q (w 0x9e4591cad902f9 0x9e2592c0770be6 0x2ca62f98b2780ee 0x10cc217831d1579) (w 0x2cb615f868e9657 0x352597c4f108fd 0x18ac34c4b31816e 0x2cd63f686529667))) (q (q (w 0x24fa59bc7db0fe1 0x260c55e4b398476 0x1e9c3d84b3b878e 0xee41e482aa967b) (w 0x17744fb85248773 0x1db659e876c8793 0x5d623f8ac702e9 0x288a4fbc2c303a9)) (q (w 0x11f2563c6350c6e 0x1f6c3e349a5934a 0x2cfe3e28652967b 0x1eb24cbc587132d) (w 0xcac4ee4b37966e 0x1eba5a0c42f086a 0x16442dd47af8f96 0x13dc2c785ba9687))))))) (q (q (q (q (q (q (w 0x2a40558738968b 0x76c0ee819f033a 0x67608c83548157 0x19540cfcb3d0ed1) (w 0x77603a84f10902 0x27743b4c2e30865 0x277259ec3c3157a 0x2d1e21784350652)) (q (w 0xc745a4c0b705e9 0xf0c55e8b3d13ba 0xcac1554b3d968e 0x10bc21a83f507f2) (w 0x2d364d187d49697 0x1a943484b4f8a46 0x2d4e1fa82aa96a3 0x148a5aac1a5072d))) (q (q (w 0x6940e84b5794d6 0x2d6e336895296b3 0x18342e54b5d8cd6 0x1824347898296bf) (w 0x253c315894896c3 0x28c61728a3096c7 0x145a5b2cb57132d 0x108c5984b678242)) (q (w 0x2dae220848096d3 0x16f25b6c4f10901 0x1b040014b6f895a 0x2dc603a84808d83) (w 0x2af25b9c31f1579 0x2dd621a843307f2 0x17725bbc459154d 0x2dc0f64b7988b2)))) (q (q (q (w 0x2df615283d896f7 0x1034520ca410d3d 0x67c23f4b7f8c56 0x2e06278862b0ca6) (w 0x5b2562cac506a1 0x2dfa003c007000a 0x193a5bfc58707d2 0x47458c4b838c56)) (q (w 0x1d5e3ac8756970b 0x10325c3c7f7081a 0xbac0f64b8987d2 0xdaa5c5c40106d6) (w 0xc40ea4b8d85c6 0x161c5ab8b20971f 0x18ac22c83c896af 0x203c186894e8793))) (q (q (w 0x80c4ee84329723 0x1eb63ed87ac9727 0xaaa3edc35714a5 0x21a2529c3cb0776) (w 0x2e342194b958b0e 0xbc28b4b8d87f2 0x2e5e03a8b2e805f 0x1b1a5ccc3fb06d5)) (q (w 0x2c82363c7f10b0e 0x1bfa5c3c3e9170e 0x16fc34646ff8eb2 0x2e76523840e9737) (w 0x24225cfc53f13c5 0x2d2a5d0c881028a 0x10d25b9cb7516e6 0xd3a5bac3c30656))))) (q (q (q (q (w 0x1544f44ba3878e 0x99e110826693d3 0x119a323c60b0c8d 0x10fc2354467887e) (w 0x11a621f846888d7 0x992228c43d08a1 0x88413542658442 0x9a6110826884d7)) (q (w 0x189a322c60b0c89 0x87c11e46278c12 0x2d9e29d8b66847b 0x2682518c21f1461) (w 0x181430a49a18232 0x184e30286128c2b 0x93a128c21d04a1 0x10e4224424f843a))) (q (q (w 0x118621d84608893 0x8a231dc6070c75 0x86c11542298436 0x2cb61e88b2c8457) (w 0x13125a3c1ff168d 0xc340ee44c58b0a 0xf262f283c883bb 0x2cf2563c607158d)) (q (w 0x10f451c4b3d83fe 0x2e062f28b809473 0xa35ec6bd0005 0x1aec00146b58d6a) (w 0x12e368804a8007 0xa7235dc7190539 0x1c7c14e46d18e36 0xb8639282e0853b)))) (q (q (q (w 0x12121c7c745071d 0x1dcc24247198ee2 0x1c7e3bb84848e37 0x1212392c7790909) (w 0x1df425444858ef6 0x13263bf84c88953 0x132233bc7d10ced 0x1fa425444c98fde)) (q (w 0xb863e582e08953 0x1bf2376c7a70dd9 0x1e9c02546fd8f4e 0x1bee3ac86fa8097) (w 0x1aea36bc7590dad 0x1f8c38c46bb8fc6 0x1ad63f286b48e33 0x1c6a368c7e50da1))) (q (q (w 0x1f4c36d471b8fca 0x1c0e3e987028db7 0x1d72384c7d30e11 0x1f4c3b147458fa6) (w 0xe3e080028eb3 0x1c7a14ec7c10539 0x1e6c378471f8f82 0x1d763cd875e8de3)) (q (w 0x1af23afc79b0f29 0x1e6c39246bd8f36 0x1b563a586d48e4b 0x5a386c74b0e19) (w 0x123c00b474b926e 0x10f621e8016891f 0x5a3b1c895002d 0x10dc00b4771926a)))))) (q (q (q (q (q (w 0x10fe21f8016886f 0x5a244c489002d 0x231400b4495892a 0x1dde49180168ee7) (w 0x5a3bcc90d002d 0x24ec00b477b9286 0x1dfe49380168efb 0x5a3cac8f7002d)) (q (w 0x20c400b479b925e 0x1f0649580168f4f 0x5a3e5c8df002d 0x214400b47d1901a) (w 0x5600a8498802f 0x12623e9c8990931 0x4424c400b8016 0x126645787d28023))) (q (q (w 0x1d8a3a5c8af0e95 0x22b43b847638432 0x10de44b84368ee3 0x1dda3b9c8850ee5) (w 0x22443bc4777913a 0x1dee45d877a8ef3 0x1dfa3bec8b30ef9 0x22343ca477f9142)) (q (w 0x1e6e454879a8f2b 0x1f023d3c8250f4d 0x22243e547c1914a 0x1f4640087d08f97) (w 0x77200bc847002d 0x7cc51c41dd8be6 0x272436f84068fa7 0x5449f440787c6)))) (q (q (q (w 0x1f8e4bf800b0022 0x1f960ad8151127d 0xd723f4c3e31391 0x20063fb87ef8e86) (w 0x102a406c23506a1 0x18ac4734831948e 0x8cc1a8485191da 0x226627b85b2912b)) (q (w 0x2d4a203c3a5080d 0x10d4217831d0652 0x23161fc8432915f 0x22be4578a53063a) (w 0x2ba46fc4410a31 0xbbc06746d58daa 0xd41a648f785ca 0x248e2768480921b))) (q (q (w 0x3e40be8adb0a1d 0x29fc24049278abe 0x90c12487389257 0xca418e82aa8e73) (w 0x24d609986b6925f 0x5f249bc5750d39 0x15dc2d1493b81ea 0x250e1ac82788aef)) (q (w 0xc2c2084a3982f6 0x1814303864e94ff 0x87410d827495b7 0x2e962ca8a8c96a7) (w 0x4440d1816301cd 0x25fc497881a974f 0x1bbc51c4ba9916e 0xc3704a398e2e))))) (q (q (q (q (w 0x1ee430a4bab829a 0x27bc2d147b98e4a 0x154c2ba893713df 0x2ebe099835c975b) (w 0x1f725d8c67d120d 0x15d42d14bb38e26 0xd322a9c553176b 0xa743a44bb786da)) (q (w 0x2c40f64bb9876a 0x1b7600186dc9777 0x2925dac5571769 0x160434f4bbd8966) (w 0x49c28a4bbf87e2 0x165c2ca87e29783 0x2f1607586bc9787 0x2c00880150ef1))) (q (q (w 0x2f26122835e978f 0x2eea5e5c60d0c99 0x2540674bbb82ce 0x13ac2d44bcd8162) (w 0xfb61f6869c979f 0x24d25e8c4c70c99 0x1dc0bd4935827a 0x82c0fa87fc97a7)) (q (w 0x2f5e09c835c97ab 0x10c25ecc9cb0d39 0x59c49f4bdb87b6 0xb5434d4bdd82c6) (w 0xb5434f4bdf85a6 0x3a40be4be185a6 0x2f9635d872697c7 0x1c643c04be7862a)))) (q (q (q (w 0x2fa61f5835a8f03 0x2d225f5c36d069d 0x1b740844b498802 0x1ac07e817c8dbb) (w 0x130426385d697db 0xf1c1e2886097df 0x2fce1e38bea97e3 0x1caa5fac6ef0fc1)) (q (w 0x1dc13b472b8d6e 0x2fe6270877497ef 0xd325fdc3c70d1d 0x24125fec36d078e) (w 0x2ffe48488f30d46 0x1e4c07780eb0ad9 0x30063ba871f0d6e 0x250449c86a31215))) (q (q (w 0x3016230847e9807 0x1a62603c3c706a5 0xf7c34e4c098c0e 0x2fd65fa86809817) (w 0x18343464c0d82f6 0x304603b847e981f 0x15fc2d384bf0d31 0x30561ef840a9827)) (q (w 0x10f260bc0db0db9 0x1dc0be4c198072 0x307627784809837 0x9da56fc06315bd) (w 0x4a43bd4c1f804a 0x1c4c3ee86809843 0x5f456c827a9847 0x309e4cd87de984b)))))))) (q (q (q (q (q (q (q (w 0x2cee1e388bb1675 0x1462614c0e911bd 0x87c60c4c2b824e 0x291e52386809833) (w 0x24645e34c2d8822 0x30be2bf869c978f 0x30c605c84fb01a5 0x3052619c99302f5)) (q (w 0xc043904c15873e 0xf4c1a94c3585f2 0x1dfa61cc127186f 0x256c00a800b0022) (w 0x30f61fc842c9877 0x29d62d38a750901 0x30fe2078a5f04f1 0x102a620c3ad10bd))) (q (q (w 0x29dc2d44c438eae 0x311611f827694ef 0x11043778be30a31 0x169c53a8be38f52) (w 0x31266058a22988f 0x312e37487510815 0x103a626cae502f9 0x2f0c29b4a419482)) (q (w 0x26a41ae4c4f97ba 0x1bac3b5848098a3 0xf140938bea98a7 0x315e123827698ab) (w 0xcd462cc1ff0861 0x3176229853698b7 0x1acc4d8ca7b1361 0x27be4f7869c98bf)))) (q (q (q (w 0x1c92630c7430f65 0x1dd2631c57f0aea 0x1a7a632c57f0aea 0x2b640bd4c678fee) (w 0x1d5c51c840e95b3 0x28e618585a70f52 0x2cf459582f11579 0x168a59ec1ff168e)) (q (w 0xc7c1554b478aca 0x87c1a64c698656 0x31b64c985a698d7 0x2cf44074c6f82fa) (w 0x31c644e894d10e6 0x211e42383c518d5 0x10fa639cc510e99 0xf946284c75822a))) (q (q (w 0x2b3e3748ace98ef 0x31e663b874d081d 0x1c4413c4c7b87ca 0x30fe1238c3e8e23) (w 0x103a486c90d069d 0x1bbc3d94a15942a 0x31fe04b81d498fb 0x34a640c61d0d19)) (q (w 0xd3a641c321016e 0x33a642c127157e 0x4e443a4c878162 0x30760398c1c9913) (w 0x138423c84c10b4d 0x3236032817a9917 0xd72647c709049d 0x11ea648c13907c6))))) (q (q (q (q (w 0x2fbc2d34c9388a6 0x2f965f2831297df 0xd6a64ac0610525 0xd7a64bc3e10496) (w 0x1c7435e8935049a 0x12ec2eb4c998e42 0x2fbe5f784bf897e 0x34a64dc45308f1)) (q (w 0x1f8a64ec0d50056 0xc142084c9f8956 0x328e27685a09943 0x169a652c7a50fbd) (w 0x51c1274ca789de 0x35401580a49953 0x4bc1b54cab81a6 0x32be08c834e995b))) (q (q (w 0x185c658c6a10d19 0x32d62b885209967 0x10d434a82bf0675 0x294c63488c48677) (w 0x2e025a5cb4b0776 0x18342e64b8188b2 0x440058088996f 0x29e265cc50309fa)) (q (w 0x19ec4664cbb88b2 0x293e52785a2997b 0x1a3a65fcca50b4d 0x1a8c5a54cc18c46) (w 0x330e03f81989697 0x1952662c9a31319 0x5540cb4cc789e6 0x1a7a664c07903f2)))) (q (q (q (w 0x2b042d44ccb8c56 0x17a44664ccd8ca6 0x64c0278198999f 0xbac33d826899a3) (w 0x335633788bc99a7 0x171a66bc23906a9 0x234a66cc61b0472 0x15f42d34cdb8bde)) (q (w 0x45c03f818e99bb 0x33860948b1899bf 0x149a671cb370bb1 0x8fc1b54ce588b2) (w 0x4d409f86c099cf 0x1322674c4850a46 0x268c3188455098a 0x13263f6864c898b))) (q (q (w 0x1cc5c047ed9666 0x33b629c851499d7 0x14925b6c07316d9 0xfd45184cef9346) (w 0x1d9c23f4cf1869a 0xdac02a81ec99e7 0x2cde59b869a99eb 0x22ba67bc5710a45)) (q (w 0x15cc52748af842e 0x8741ad4cf98aaa 0x33f60a0852499f7 0x10d421783951461) (w 0x144c01b851499ff 0x340e07b81769a03 0x34162bd83e5138d 0x1e3a56ec57b15b9)))))) (q (q (q (q (q (w 0x15f452747ef8fde 0x24f2684c1451a0f 0x19b44904d0b8cde 0x2502687c53f1a1b) (w 0x19bc46e4d118cd6 0x10ec2f78ab89a27 0x2ae63ef899b0872 0x2ae468ac5ef0d01)) (q (w 0x33f45a686809573 0x16e268bc5ef169b 0x24e268cc6a10a06 0xdf44064d1b9572) (w 0x347e3fa869c9a3b 0x10ec545857b138d 0x2c762c78b1c9a43 0x6c610481fd0361))) (q (q (w 0x2372691cc2708f9 0x14fc692c66f13c6 0x10ec2fa847c9a4f 0xf343484d298872) (w 0x33fe67f83549a57 0x34b611a837906a9 0x17d46948c270d01 0x268c67e4c2780ee)) (q (w 0x10ec68b4d298faa 0x34be29c8d0c9a2f 0x178c3158b370bad 0x345c4928679125a) (w 0x185c2e34b378876 0x34c631086929a2f 0x64a4dfc9bf02ed 0xf8c4f74d33842a)))) (q (q (q (w 0x14a64df85289a6b 0x26fe0fc8085031d 0x102a69bc63f0cc5 0xc242074d3998e6) (w 0x2f5e1f88bd69a77 0x14da69ec3e5136d 0x1d0269fc16708c6 0x32441f181db0dfa)) (q (w 0x15c42d94d418272 0x5540f64d4389be 0x5ea0d8c00d0362 0x91c5324d4580e6) (w 0x35261f28d209a8f 0x7b26a5c57b140d 0x300a6a6c3db014e 0x1bf468f4ab99572))) (q (q (w 0x46c28a46fd83b6 0x248429d8d249a3f 0x14ec68f4d258cda 0x35464ee842a9a9f) (w 0x1a02692cd251279 0x344449e4d538faa 0x355629f8d1e9a23 0x1a426abc6a51a55)) (q (w 0x2dbc34a4d59838e 0x1a9410a85b696df 0x35762a785b69ab7 0x742697cd2f0a85) (w 0xd726afc20f078a 0x358e0a08d6187ca 0x10ec67e878f0e86 0x5bc6978539124a))))) (q (q (q (q (w 0xcc43344d2f91ea 0x359e3528a289acb 0x19ac337894111ba 0x20ba697cd2f1216) (w 0x2502687cd2f1a1e 0x10ca697c66b1966 0x189a6b4c29105d2 0x162c2a84d6b8596)) (q (w 0x19b428a89209adb 0xf9459b4d0f9a1e 0x85c1978434966f 0x242c1e386a506f2) (w 0x11f4039880b166e 0x1a0446187df1336 0x20bc3358941184e 0x17bc21c843b0242))) (q (q (w 0x34bc49c8d0f1a1a 0xf94204480b91ea 0x202e4058d12966f 0x194a687c4ab0a25) (w 0x189a697c30f09e2 0x29cc3a84d6f8592 0x202e405893c9ae3 0x19426b9c30b0ca5)) (q (w 0x1eac2ed46518f92 0x319e3a18c669aeb 0x1a7a6bbc3e50d35 0x4bc1ae4d7993e2) (w 0x140404b80d69af7 0x17fc61388c29afb 0x36062f086809aff 0x224e498889317c9)))) (q (q (q (w 0x230a498cc271279 0x185c6bf89311526 0x344c49e866b1282 0x202c4948d1b127a) (w 0x4640e84931927a 0x2ae42174be5840e 0xdec1e3886f03f6 0x348448583db07e2)) (q (w 0x23d468588dd1a92 0x34443418931105e 0x202e49e880b1252 0x21be090853b0a29) (w 0x24944988d25105d 0x19ec496480b9016 0x242e3508a1c91eb 0x23d2498c12106a1))) (q (q (w 0x249255cc80b0bd2 0x349c4948a8b0cfa 0x10ec34087d51346 0x24f2685c93d1016) (w 0x24f46868d0b1572 0x8d408683509573 0x343638482509a17 0xd3a688c1a9072d)) (q (w 0xdbc4064d1386de 0x2ae4613882e9a37 0x2c00a8776984f 0x1dda690c94d0022) (w 0x1912692c10d023a 0xc5c50842e785ce 0x18fc18d86608c8b 0x11a2508c6950782))))))) (q (q (q (q (q (q (w 0x1212693c5df0cf2 0x288a6a4c4a70a96 0x8f26bfc3eb07de 0x17141608d838072) (w 0x361e1e9884e9b0b 0x1e9a6c4c3c10d25 0x20f40058011002a 0xe561ca81b49b17)) (q (w 0x36362f485ef12e5 0x26a46c7c14106b9 0x364e1c882aa9b23 0xae018802b051d) (w 0x365601a802d051d 0x172a1cac39503cd 0x2f241144d978c4a 0x1c7435e8703028e))) (q (q (w 0x15ec29142298e42 0x2f264e58b208e07 0x1e32625cc4b02ed 0x29da6ccc07708b2) (w 0x160434e4d9b89da 0x87422c85da9b3b 0x368631585d89b3f 0x36964588da3914e)) (q (w 0x2fda6d3c66b1169 0x36925fbc21b043a 0x2fdc44185fb0bfe 0x1f8438b85e1043a) (w 0x22525fbc7d50f56 0x8d45fe4da58252 0x36ae33688b49b53 0x48449885c10a31)))) (q (q (q (w 0x208c1b88dab1136 0x226c5fb86809137 0x2d4a44dc5e1116a 0xb414a4bf7861a) (w 0x13c4f04dab8466 0x3841b48dab0ec6 0x22e21b4c36f1136 0x22ac10c8a830cd6)) (q (w 0x8661b7834d116a 0x94c1b582e50521 0xda41b7889b0432 0xda609d8b568433) (w 0x86668d82350431 0x17a3b1cbf502ed 0x17d4441489b88a6 0x86645a82191157))) (q (q (w 0x19ec44f8d9f114d 0x1a043ea87ab0cfa 0x1a6210cc219116a 0x1c40be49e18af6) (w 0x36b639d8a5c9b3f 0x36be2f8830b16a5 0x220c2f58679114d 0x178411a8d16914f)) (q (w 0x36ce10e8a5c9b63 0x1ebe39f87af0bb1 0x36c62f78db11161 0x36d652e89a91aa5) (w 0x22c444785ef043a 0x222c35086a5116a 0x36c44554db78432 0x1f546d8c6811157))))) (q (q (q (q (w 0x36ce6d98db99352 0x28a26ddc2191116 0x22d46dd888f1b6e 0x1b2e36585229b6f) (w 0x10ba6ddc23915ad 0x31643ff4dbd83f6 0x9dc5a9807105ee 0x87434087e10e2e)) (q (w 0xde444188a70436 0xf6c1f2888f078e 0x227c41182191116 0x36e467d421b916a) (w 0x22d410c888b0436 0x86c54f88628437 0x228c10c888b043a 0xf1c50e421b9b6e))) (q (q (w 0x229e07485189147 0x86c0a08db906bd 0x86444588b51046 0x36e452e421b843a) (w 0x87410d837b111e 0x86e10c888b116a 0x228c54fcdb3111d 0x228e45a82191116)) (q (w 0x1be2455c8ab1169 0x10b262cc3c70436 0x33ec5a983db05ee 0x17c43f087430e2e) (w 0xf1c62c88831b62 0x22c410d82191116 0x222c54f88b51146 0x22d210dc8b50432)))) (q (q (q (w 0x228e4d487d50d02 0x2d4c3ff82f715c1 0x1be444147ff97ee 0xfc443187ff1107) (w 0x1d0c38b8cfb07b6 0xf1c45a86810fc2 0x220a3ffc2191116 0x1a043f087171b5e)) (q (w 0x218e45a87ff111e 0x220e4db862b19c5 0x1ffc4478acb10c5 0x1ffe10c888b043a) (w 0x1f543d586791b45 0x22d40a08681113e 0xf94447837b1046 0xd7c10c888b043a))) (q (q (w 0x8743ff88a319f6 0x223a3ffc2191116 0x22c435188b51b6a 0x864445821d0ffe) (w 0x1a6a10cc8ab0436 0x12c4228421b94f6 0x1ffe1be89be843b 0x86610c8da71171)) (q (w 0x3542411c4ef0b51 0xedc37c486383f6 0x1f40c7488b86f2 0x227e2ad8bce911f) (w 0x504451cd050e05 0x22c61bf8dbc9157 0x145245cc3191661 0x13342de49bf8a7e)))))) (q (q (q (q (q (w 0x2b861f4840a953f 0x22d25a9c49f0ad9 0x4bc29148b58cde 0xdfc0418198979f) (w 0x3166030827697ef 0x33ee30e84fd0cd1 0x12022ddc5030b75 0x22d44434d5180c2)) (q (w 0x2ae441742198432 0x221e25a8d6a905f 0x225245ac1211a49 0xf145f2489586de) (w 0x2f963028d489573 0x2dca685c37d1a15 0x18143dc4b7386da 0x32e627b8cb88f73))) (q (q (w 0x22ba692c3171ad1 0x161426248af8d4a 0x28462fe8a10898b 0x2f12262c4e30989) (w 0x333a5e2c21901ea 0x18c13b4ccf8bea 0x12c434a4d498492 0x35a608a880c8d2b)) (q (w 0x35ae22c81350a49 0x1caa4e0c9c102ed 0x1cae10c83131126 0x1762449c38b06b5) (w 0x11642eb4da385aa 0x36be0a081789b4f 0x14926d8c1350a45 0x4a463a4db388b2)))) (q (q (q (w 0x7bc0f881b498eb 0x50c1af4db583da 0x1ac436c81049b6f 0xabc11541058432) (w 0x330e08e8cc28457 0x36e60a9810d0325 0x36f629f82150331 0x36fe2c0857b10e9)) (q (w 0x2cec6e0c66b12fd 0xdec090880c9b87 0x1904233805e9b8b 0x27b42934dc785e6) (w 0x37262c3852293db 0x543e84dcb828a 0x373640b80110016 0x41254fca9f0b6d))) (q (q (w 0x4160a08143028e 0x144a6e7c4fd0b71 0xacc3dc4dd18a72 0x2cca6e9c64d0ca6) (w 0x31cc20449f193e2 0xb1c6c94c7387ca 0x284c0e781d105de 0x1140a54d9383d2)) (q (w 0x14da0a5c35d06b6 0x14da02ec05900ba 0x1a7a6eac04f00a6 0x160c34c4b35966a) (w 0x372609d8dc89baf 0x8642c185851445 0x13fc27c800a9bb3 0x3776311868c9bb7))))) (q (q (q (q (w 0x168a6efc13b02f5 0x2ac26f0c5a7093e 0x8640554ab18432 0x2b1e10c8ac68157) (w 0x1ac239cc2190e71 0x86400146b18432 0x1ad610c86b48007 0x1ada360c2190d81)) (q (w 0x86435e46b78432 0x1c8610c87208d7b 0x1c72391c2190e45 0x86435d471d8432) (w 0x1b4610c86d08d77 0x2eaa14ec2190539 0x8646244bab8432 0x288e10c8a229893))) (q (q (w 0x2f9a61ac2191869 0x8645dc4be78432 0x300610c8c009773 0x305a36ec2190db9) (w 0x86449a4c178432 0x326610c8c98926b 0x35fa674c21919d1 0x8641144d7f8432)) (q (w 0x8a62708a228433 0x378e420853b12bd 0x93a6cec3e91b39 0x1e4a6f2c6bd0e16) (w 0x1e4e5a9871f8e3e 0x2d4e06d80dd03b5 0x116c31d86b70f7d 0x1efe4c68a8b0986)))) (q (q (q (w 0x20726f3c3051445 0x310c3fb4de989de 0x36761f48d9d1bd7 0x1f026f6c4ed0ca5) (w 0x259c00a800b0022 0x37c636084849bdf 0x102c20883dd1869 0x37d633688329be7)) (q (w 0x1f663e387d90d01 0x91c3ea87ab0bb1 0x17fc33045d98d02 0x85429e85bc9bef) (w 0xb2c16481d49bf3 0x2ace1108ab28593 0x37ee2c284550a41 0x27020a4c6b50291))) (q (q (w 0xdbc1a64dfd8276 0xb5616a863a9bff 0x2c6608e83711631 0x262a051c2cb0145) (w 0xb2e1f1835d0dbe 0x369236fc4431be1 0x4a428c498b86de 0x25ec19888d09b4b)) (q (w 0x380e337897e9c03 0x25fa702c6090d1d 0x19ac5b04e078cda 0x10564bf8415083a) (w 0x38262fa85ef1c01 0xd3a705c66b1305 0x381c4a64e0d8242 0x38464c887e09c1f))))))))) (q (q (q (q (q (q (q (q (w 0x484709c66d1299 0x385e6e089829c2b 0x66270cc66f11d5 0x1d2a70dc19701c2) (w 0xd6a70ec15102b6 0x17ac7004e1f848e 0x380c4754e018bc6 0x260c5fd88ea9c43)) (q (w 0x2fee304866b0cde 0x1a8c7054e2392fe 0x389e4bf8e231c4b 0x88c2e385cf0c01) (w 0x25ec2f3860904ea 0x1dc6c54e2991a2 0x18042e380391c3a 0x182424b8493091a))) (q (q (w 0x91c481836b0b9e 0x372201cc23f11a2 0x21ec34087d51346 0x1d2c33e816512b6) (w 0x38745f58d8b01c2 0x124c24682a1047a 0x240c1b585e7092e 0x387611f88d1048e)) (q (w 0x25fc70e823b1c31 0x25ec30480390b96 0x387637781788073 0x9ec1118bb71c41) (w 0x38a412389030072 0x25ec2f3841505ee 0x109c21188d11c4e 0x1f74340897e8073)))) (q (q (q (w 0x25ec2f380390e26 0xe671188d11c4e 0x9e220ac6111445 0x2cec7024e27848e) (w 0x36f2714c2a71306 0x1bb46814e2b823e 0x38b608f81989a07 0x37bc27987d913e9)) (q (w 0xbdc7008bfb0d4a 0x125c249832f1b9a 0xcc44bd862b091a 0xe64bf89830072) (w 0xe23ecc45908f1 0x114c2ef40399b82 0x1cc19788169c03 0x3824608847f11a2))) (q (q (w 0xfac10c4e2f92fe 0x17e44b84e3181da 0x38d633d89709c67 0x89c7184e378072) (w 0x23ac6c78daf044a 0x88c33c834d12b6 0x2ca403b824104f6 0x24cc30182f711a2)) (q (w 0x196c4bd84270846 0x1f8438b86ef0e86 0x388c01c89710d02 0x25fc71b89030bc2) (w 0x123424984971b16 0x108e01c89710bf6 0x19e44818ae312b5 0x114c2ef867b047e))))) (q (q (q (q (w 0x37344bd84f11c5e 0x108c305832f0662 0x1f7c4cd87e10e86 0xe44b88e090d02) (w 0x124c24b8d8b12fe 0x299c13d4039891a 0x1c5c01c88d100ee 0xbdc70486810fc2)) (q (w 0x125c6c5897f0c12 0xe6211848d0926 0x1712211c6090d19 0x148a246c5c71b06) (w 0x4743a54ae38286 0x1546da4d83821a 0x6d26dac00d00b2 0xd3a6e6c119021a))) (q (q (w 0x23ac1bd81211b86 0x383c01c82a71c06 0x16c02b8a968073 0x197c3508e0a9b87) (w 0x18243058e098a06 0xa8419b833912fe 0x31ea707c039054e 0x7cc0da4e23828a)) (q (w 0x21ec0f681b583de 0x3402c80551c46 0x100c132895b0b32 0x177c33d86791206) (w 0x125c24982a90c16 0xa8419b8e0f05ee 0x16601c8919054e 0x16c02b81b51b85)))) (q (q (q (w 0xaa42018497001a 0x38c21f41b5854e 0x50463d4265806e 0x15ec682852698f7) (w 0x21ec0da8d269a0b 0x29947118599047e 0x125c249860b0a3a 0xcdc707896705ee)) (q (w 0x16422989190542 0x16601c82a71206 0x16602c867912b5 0x103c0dacbd90e99) (w 0x16633d805894cb 0x10441cc83ad16c1 0x2d8601c891905ee 0xa8419c85f900b1))) (q (q (w 0x17ec02cc039054e 0x2a4e3048a929c1f 0x164711c66f11d6 0x25ea02cce0f12fe) (w 0x383e40b8333136e 0x103a717c9b712e1 0x246417b8e3187ca 0x38de3f087570072)) (q (w 0x272c02c8e0f12e1 0xe6c1d187229c1f 0x38ee662874c9c73 0x25fa4f3c9e70811) (w 0x1adc6324e3d9c46 0x39061f4887a9c7f 0x1d0c721c24714b9 0xeac5114e458fc2)))))) (q (q (q (q (q (w 0x38244b34e47873e 0xce419b86090c16 0x25fc71e82a70542 0x390c4814e098072) (w 0x1a043f087430cfa 0x1644b888d10bd6 0xe448c897f1c7a 0x3926113827a9c87)) (q (w 0x256c725c57b1319 0x1a043ea89a31c86 0x25c44bf85eb1c12 0x382671e88d100b2) (w 0x1a0271ec53f1c25 0x4ec4cc4e438fc2 0x178471b86809c9b 0x9ea71bc97f1c12))) (q (q (w 0x19f44814e4f80ee 0xd3a71bce371ca3 0xbdc20483991c2a 0x291c01c891912fe) (w 0x291e4bf8e090bc2 0x1a0270ac757081d 0xbdc1b583db173a 0x24644bf8e090bc2)) (q (w 0xe642084e538072 0x5843ab874b121a 0x1a0443d87e102ca 0x178417b883d06d2) (w 0xe448c897f1c12 0x39567298e3712b6 0x395452381571c81 0x291e72980391232)))) (q (q (q (w 0x2632720c09101a1 0x1d5c5b04e538ae2 0x38242f086810fc2 0x394c2dc4b6192fe) (w 0x268c32e805912e2 0x196c2f086810faa 0x21ec1008e090672 0x38dc4ad883d06d2)) (q (w 0xe419b891912fe 0x1d2a32ec2a70542 0x2c40658399153a 0x7a40f68c2d0346) (w 0x216c32e81f30b32 0x21ec1b2836716c2 0xce441e865b06d2 0x291c1448371066e))) (q (q (w 0x125c24982a70542 0x25fc70485e105ee 0x38dc4ad80391232 0xa261ed8cac8197) (w 0x32e4bf80cb1c31 0xce43408e0f0fa9 0xa84153833d0186 0x25fc01c8e090bc2)) (q (w 0x2464065890307ca 0x17fc70442a18072 0x391434042a18542 0x240c15088d1066f) (w 0x25c470485e10196 0xe448c897f00b2 0x32e33e82668073 0x1f52133c28104f9))))) (q (q (q (q (w 0xe411f86811aea 0x99a13ec4590bd2 0x25c2133c0390c12 0x32a13ec05904fa) (w 0xa9c13e895b04ce 0x1f0a01cc03900b2 0x18bc51140598e46 0x99e1a084108197)) (q (w 0x369a01cc03912fd 0x200434f427d8f56 0xa062bd814107ca 0x29f2150c9a31b65) (w 0xa042bd8d050baa 0x2342140c14107ca 0x13b451043399526 0x1fc4534898c867b))) (q (q (w 0x16821b2c57b13c2 0x196e27683678af6 0x377a32eca171b4d 0x10423a5c40f15ca) (w 0x29b459949e1989a 0x28863d68da6942f 0x65a50bc459142d 0xf9461f4a4780f2)) (q (w 0x2a765558aa49527 0x24d2572c05708d5 0x24d438e4b6180da 0x25fc5fd8918995b) (w 0x25ec71289189a0b 0xf6c49b4ddf92fe 0x15fc31a86989c13 0x34166ef8d049c1f)))) (q (q (q (w 0x16d26efc027182d 0x13d2712c5910a72 0x58458647818f02 0x394e4c7840a9c6f) (w 0x16a272ac60907be 0x395e27384810946 0xf9422e86bf0299 0x1044205847d186a)) (q (w 0x14641cc844115c2 0x381c4a68e550d26 0x1d5c30486031c96 0x36c07487d51346) (w 0x1f84377817b02fa 0x17d434087df1336 0x34144bf88d100ee 0x260c3508967107a))) (q (q (w 0x25ec719897b1b82 0x11c0138e3e829b 0x137c60884810b4e 0x36c72b814d0cc6) (w 0x266c3d2817b02fa 0x1a043f087df0dde 0x1a844b380770bea 0x24cc30486030c16)) (q (w 0x25fc41e897b0072 0xe64688dc11306 0xe46e0868d1305 0x17fc71140398c12) (w 0x1ad4394414d92fe 0x182e189806d00ca 0x388a0a6c14d12f5 0x53401c46bf8bc2))))))) (q (q (q (q (q (q (w 0x5361ef869a8073 0x1a4a4a6c4bb0a41 0x1a4a682c60907a6 0x1d5c20883990c12) (w 0x25fc2f886810fc2 0x382c01c88d10616 0x1a945fd4e0792fe 0x1202719c97f17f7)) (q (w 0x38cc7054e3f80ee 0x259c4bf8e071232 0x1abc59d8e209c0f 0x182415384230d26) (w 0x260c01c859d0c92 0x381e4bf866b1c0e 0x1b02705c30b0811 0x38d2719c135027e))) (q (q (w 0x246272ac0391666 0xf947284bfb97f6 0x36066c08e229ca3 0x1f54711c9cb1ca9) (w 0x240c4bf8e071b02 0x388c4814e5587ca 0x381c6c087d51b22 0x2fec72a897f107a)) (q (w 0x1f52711c98312fe 0x381c6c08e5597b2 0x256c5fd8e5112fe 0x260c4b3897f1c46) (w 0x14525fdc97f0cd6 0xacc3264d81824a 0x2d3c3404e238ca6 0x25fc35f8e06969f)))) (q (q (q (w 0x39464e58b328d7f 0x396e3408e598faa 0x1f7c3d284ed0b4d 0xe435f86811cbb) (w 0x1a0235fc97f17f6 0xdcc2194bfb9caa 0x127c253864c9cab 0xf7c20883071bb2)) (q (w 0x24cc301869707ce 0x1f243f087570072 0x1afc4bf86810fba 0x1a043f087570816) (w 0x1824349839912fe 0x260c21186a51232 0x37c0d04e5f92ce 0x346c07481c102ee))) (q (q (w 0x380c4758d0510b6 0x104418387210de2 0xe430183e707be 0x1bec37787571c0e) (w 0x25fc41e86810fc2 0xe6435f85870b06 0x1a9448c86090d26 0x246472f840b0846)) (q (w 0x108c34986a50732 0x1d5c4b389830c12 0x216e4bf86810fc2 0x108c3528d631231) (w 0x1f843a1885b1206 0x260c41e897f0d02 0xbfc390483d92ce 0x19e469e897090b7))))) (q (q (q (q (w 0xf94205874d1396 0xe6448c867d1206 0x256c21186930d4a 0x260c01c8609107a) (w 0x15ec35f483d92ce 0x1abc70246bf907a 0x10141f2840b0732 0x23ae01c859d0c92)) (q (w 0x23ac48c8b3b0d25 0x1afc4ad867d1206 0x1f843ab8609054e 0x20f44c1897f0d02) (w 0x25fc2f7897f1c32 0x1b4438340398072 0x25fc33580388d7f 0x12f426084788073))) (q (q (w 0x1afe35f824e907b 0x23ae1f383df0e41 0x354a682c3fb1ca9 0x18ac2ee8e038f56) (w 0x32c44bd4e0792fe 0x25c44ad84591c0e 0xdac33d867d047e 0xf6c1f4887b02ae)) (q (w 0x25c601c83710c12 0x1f544e5867b1c5d 0x381e4b8897f0d02 0x1a8470283990815) (w 0x1f843ab8e0712f6 0x24644b8897f0d02 0x260c3528e2892e3 0x18244c784089c0b)))) (q (q (q (w 0x25fc71e89d89c0f 0x35ec01c808506fa 0xc2c18788d1102e 0x260c3ab87431c0e) (w 0x25fa703ce051232 0x272443d4e2f9c86 0xf9471787431c0e 0x24644c189711206)) (q (w 0x1a8421149719c0a 0x108e4c1897112f6 0x108c4ad886f1c25 0x9a2211c97f0072) (w 0x36d44f48d830ffe 0xa9c1b581ed0cf6 0xdc424b84930552 0x1ada4b8c03902ae))) (q (q (w 0x9d413c8147003a 0xb5416d83611b6e 0x1dd438d87bd0c76 0x1c5c3a189330c06) (w 0x63c03e80c0803b 0xdf424982a70ffe 0x2a5c0f48dcd0072 0xaa42018039092e)) (q (w 0x19ac21140c1854e 0x25fc4b38e1912fe 0xaa601981d4854f 0x17844bf85f50671) (w 0x25fc70c82a70673 0x108e4e58a06854f 0x7e44b847ff8faa 0x2ab4532881707b6)))))) (q (q (q (q (q (w 0x1ffc48182a70072 0x1d5c1858a6f10f6 0x1a043ef87a50fc2 0xf1c34947ff92fe) (w 0x18243ff89191c2e 0x125c249859d0b32 0x1826153857b0a3a 0xa9c2bd898d1c69)) (q (w 0x25fc34087d51346 0x130c6f0801c8fff 0xf9434f89371516 0x15ec3ff89031c8a) (w 0x1f544e589a30fc2 0xa9c34087df0f4a 0x76468860912fe 0x37044c186a31c51))) (q (q (w 0x18244bd801d1232 0x33143ea401d91a2 0x379c40b46098d02 0x7e42618de114ca) (w 0x24dc06082db1516 0x4bc43d8e110d3e 0x240c63b8dcb07ca 0x180c2028c0b0ffe)) (q (w 0x16742cc80391266 0x15ec28e84970926 0x1e943ea89cb1346 0x25fc15386810fbe) (w 0x371470940c1803a 0xe400e80c11232 0x764bf8e1912fe 0x1a02060c1470d6d)))) (q (q (q (w 0xc37042a79062 0x21bc01c40038296 0x744ad897f1c26 0x195200ec97f1c32) (w 0xce47104039856e 0x12f4329401d803a 0x130c34c414b898e 0xf1c6c343398a42)) (q (w 0x125e038827a8927 0x2424440836d1731 0x130e3268978897b 0x8ae13b822b04f1) (w 0xd82301c2b504f5 0x1952370c69b0baa 0xa743a447ff861e 0xdc451d429d8766))) (q (q (w 0x1a9421a43b38232 0xc2c56d4749878e 0x20c6686871c902f 0x9ea43dc01b183d) (w 0x2422468c01b004a 0x8aa481c84306e2 0x8543a449198e0a 0xfac34e493386f6)) (q (w 0x259e058805e92b7 0x102a4b8c3750325 0xdec1aa497b873a 0x1a84351891292ff) (w 0x272603082789307 0x27a611283af0685 0x28ee22d806708f9 0x239256dc2470bb9))))) (q (q (q (q (w 0x25b447e891317fa 0x307e02a8cd29733 0x1712669c15b0ef5 0x50c1ae4d0d8bf2) (w 0x361e311823c9b07 0xaaa6dac30b0ca9 0x744ee42ab803a 0xf0600e83c093bb)) (q (w 0xb1255fc01d157d 0x7455e42c5803a 0xee600e83b8957b 0x2dca5a0c01d1681) (w 0x745184b73803a 0x2e4e00e8b929463 0x2a0a529c01d14a5 0x745954a83803a))) (q (q (w 0x2e00e800a9657 0x42497c01d125d 0x7400a4011803a 0x321600e8c84802b) (w 0x2cf265cc01d1971 0x746344b3d803a 0x2d2e00e8b4a98d3 0x22ba67fc01d19fd)) (q (w 0x7467848af803a 0x191600e864499e3 0x3622508c01d1421 0x746ed4d89803a) (w 0x364e00e8d929b6f 0x2aca431c01d10c5 0x53c3bd401d803a 0x28449788629567)))) (q (q (q (w 0xd540d280310586 0x2fc44238ab903aa 0x1a9c5b9484786f6 0x339e673827696e7) (w 0x7b26e0c00b0f95 0x55c1fd836b183e 0x37360b2836a983f 0x376e47e8371069d)) (q (w 0x2d226f3c3e10e41 0x97e12f83210c7e 0x1e6a5a4c0150ef5 0x381600580150022) (w 0x37022ddc2170b75 0x64a6e0c0150022 0x19142154e07825e 0xeec3224e1393ba))) (q (q (w 0x2c00a87729c2f 0x388632284329c33 0x1912714c4a50c99 0x38d63a48e2f9116) (w 0x10d421783f50c89 0x294c32288c49c7b 0x7b2462ce3d0776 0xe560aa80bd072a)) (q (w 0x1722721c0910075 0x445a44e558bf6 0xe8c3904b498016 0x185c2e64e5f8736) (w 0x116c2924e618bfe 0x7e43fd4e63828e 0x8143fe47fb83e2 0x6623fdc7fb108a)))))))) (q (q (q (q (q (q (q (w 0xf0434847fd810a 0x399611a8dfe908b 0xa9a733c399054d 0x8d472a4e69873e) (w 0x39ae05b80ce9cab 0xaaa515c15b1455 0x74404a8e6d834a 0xaaa737c3c103aa)) (q (w 0x3412738c40107fe 0x10045414d059c2e 0x21241d988bc9c2f 0x2ec02f4e73917e) (w 0x4400b4e7584aa 0x364a73bc00b002a 0x137c2404e798346 0x20c68587d09cf7))) (q (q (w 0x242273ec07d010a 0x4470c4cd399a6 0xfd61fa82aa9c33 0xaaa317c62f0ca5) (w 0x12125acc3c116b2 0x154c6f08e330976 0x10ec2bd80fd0b4e 0x7440d28e129cff)) (q (w 0x23f45f9896c9c27 0x5940b087789d03 0x2a0c129840106d6 0x225644888951a26) (w 0x7a26e6c2591b99 0x37343bc80e101c6 0x37fc486822d1ce2 0x341471e4e839122)))) (q (q (q (w 0x2a0c7388a3e9a0b 0x1841474e3d87a2 0x1a941018d049d0b 0x1f40aa818e9a0b) (w 0x39e60a78e789d0f 0x22447418e171455 0x28ae086811d0ef2 0x22c421a832313b9)) (q (w 0x22c63228b928647 0xc8c70bc3cb0776 0xfe41fa4e838d4a 0x20c685877a87eb) (w 0x17fc14b4e8980fa 0x23b44e98df69d17 0x1b7e22386de9bef 0x3a360b081650f81))) (q (q (w 0x3a3e07780fd0d81 0x39e2748c6330d35 0x8b47384e798026 0x100451f4e939bfe) (w 0x2a0c172828e9d2b 0x3a662fd82949d2f 0x2a0c7494e9b84b6 0x16342c98dc09d27)) (q (w 0x27f474188f29d3b 0x3a0e0fe8e8293fb 0x3a7e35084f70b71 0x265673889950555) (w 0x3a8635386a1123d 0x27f60fe888d13f9 0x1482751c6330c9d 0xcea4d2c459134a))))) (q (q (q (q (w 0x31a4218433b94a6 0x3a9e0fe81929d4b 0x58449f4ea982ae 0x3e44204eab82ca) (w 0x2b043294ead90be 0x55c5ab887e9583 0x39fc2904eaf825e 0x39fe36187a50a46)) (q (w 0x2c8274bc34b1d2d 0x33ac40d46c78d8e 0xbdc18c8975130a 0x36ac6ca867b0bfe) (w 0x3abc0708841025a 0x1b1a6cac2531a36 0x38f44ba887f08b2 0x2a0c1e98d950cf6))) (q (q (w 0x2ff448e88b71cca 0x19b42858989046a 0x8c456b46c78ce2 0x19b436388ee9b2b) (w 0x1b1c1b788ee8d8f 0x55449f46c78cda 0x289c7094dab829e 0x13fc3f14a27878a)) (q (w 0x1b2467e4e1389f2 0x38f6684887e8d93 0x33c01584ff0149 0x2dc18c825701aa) (w 0x1f8a015ca8307a2 0x164c74f4eaf8b26 0x3ac603e893e9d3f 0x3ace2af8a2d10bd)))) (q (q (q (w 0xa3a75ac051127d 0x8d440d8e7d0632 0x63c041893e9cfb 0x1ec5e64e879d0e) (w 0x131422a8cf2979b 0x8fc1e489749d6f 0x2a0c40d8e7d0056 0x171a015c1fd116e)) (q (w 0x24ca1e4c6170bfe 0x67273ec88b0c8a 0x134c0f6419d87a6 0x2ec73a8e9708ce) (w 0x7b2233ca8304aa 0x119c1a644d385ca 0x47449f807d1d36 0x342c45b81fd1d0e))) (q (q (w 0x85471a4467846a 0x8fc74c89749c6b 0x26a44d183631b66 0xac187840d0e9a) (w 0xd541cc83c9130a 0x4bc6d5811d0106 0x8d40ce851d08ce 0x22dc71a891d07ca)) (q (w 0xd8e0a28b568057 0x38d448e802b10fe 0x1be2015c907116e 0xa5414c82e31506) (w 0x14940a186de88cf 0x1e744fc89a30a1e 0x16a42b985790f3e 0x3a422c84ef13fe)))))) (q (q (q (q (q (w 0x33240ca89751036 0x36ac01e807d1d36 0x157c6858b85127e 0x38f411a819d10be) (w 0xac4b585410abe 0x202c285819d10be 0xae11a851d120e 0x247475683e51895)) (q (w 0x21041cc83c707a6 0x21040a08235069a 0x2624483802b0cda 0xae363866d0ce2) (w 0x1f3a37cc21d0b8d 0x29142334b578eae 0x38743c74467846a 0x171c01b821c948b))) (q (q (w 0x8761a880378b92 0x2a9e22f824d154d 0x33f25c2c3251799 0x183c20a4bcd88a6) (w 0x1e54088884c882b 0x38765ab840e9897 0x3a1e42583cd11b5 0xac74bc66d11dd)) (q (w 0x3a662ef89748057 0xc3c567cacf02f5 0x30dc7564e9b80e6 0x30de11a866d01d2) (w 0xd743a086ed1369 0x30dc42081411d73 0x30de1f2866d1312 0x30da75dc2ff081d)))) (q (q (q (w 0xde448e89070ce2 0x19b40158a050d8e 0x314c0bd402b84da 0x28164d18bcc8d8f) (w 0x23ba5e6c76b08fd 0x1b92015c66d0056 0x137c64d42a18542 0x314e11a83c8986f)) (q (w 0x11644ba85fb006d 0x1fbe3f78db29937 0x1a3c217862313b9 0x1df270bc2031c2e) (w 0xbfc7514ebd80fa 0x3afe03281789d47 0x177a559c1551565 0x110465b4ec18c52))) (q (q (w 0x288651087f0996f 0x168a761c6750055 0xb8c1354ec58afa 0x3b26662879c9d8f) (w 0x5860b081650ef5 0x59622c8cef19e5 0x16a2679c57b142d 0x13dc3f14ecb89e6)) (q (w 0x241c4e8887e9d9b 0x3b4627e85bc9d9f 0x73a626cc4d0815 0x8841484ed3834e) (w 0x114c7604ed5843e 0x3b5e187840e9d83 0x3b6619283190555 0x3b6e2798a031dad))))) (q (q (q (q (w 0x2474352857b12d5 0x3b7e33d89069dbb 0x379a770c4df08f1 0x27747104de787ba) (w 0x7ec19183cb0776 0x3b8e1cc81d49c43 0x3582772c6210d19 0xc3c5c04ee78e86)) (q (w 0x87c1e488b29dd3 0x3bb64ee842e9dd7 0x11a2777c50d0b41 0x136c54b446980ae) (w 0x2dc2778c64309ae 0x2cb44ee4ef389de 0x37b23a4c749085e 0x29142914ef58f92))) (q (q (w 0x10e621c86de948b 0x1b7e09d85871381 0x154c03184e51801 0x5ec52785a7113e) (w 0x1e743c786ef01fa 0x13962bd85231346 0x154e2c68d5d0aa1 0x27726aec2031dd9)) (q (w 0x187e347842d0c3e 0x23ba347c0bb0555 0x21041bd8eed8cea 0x157c42f4ef78cda) (w 0x3bee08c8ba29df3 0x10d459689dd1c79 0x38f61e388b7085e 0x38f468481fb10fd)))) (q (q (q (w 0x3bec42f855f1dbe 0x210433a88ef1c7b 0x3bee33689751dee 0x2cb46788d5d1d9d) (w 0x23bc1e38933085e 0x3bec4b582150cea 0x3bdc33688b71082 0x3bee3198a229abb)) (q (w 0x250a77ecd091dbd 0x10ac483806105ee 0x4bc1ed867b032e 0x268c4e585230d3a) (w 0x196c3d4879d0e2e 0x334459c49438cda 0x217c08c819d1532 0xf1c33689430abe))) (q (q (w 0x21fc2af8efc9287 0x250c10381fb10be 0x25ac2a0867511de 0x1a8c3528edd130a) (w 0x25d446a8ef71aba 0x142c3368ec31082 0x361c2e449438a3a 0xdec71e4b398b8a)) (q (w 0x361e00f850e9abb 0x171411d869508a1 0x17cc4c286170b8e 0x35744b54e3d8bc2) (w 0x142c71e88d51c6a 0x35761bd83c7116e 0x38d66968235006d 0x3bde2f085f311aa))))))) (q (q (q (q (q (q (w 0x3bdc4c286a31ab9 0x25d433a88ef078e 0x250e4a1850b1082 0x250a6aeca530861) (w 0x18fc52549438cda 0x87c68b4a4b94a6 0x17c445e4ef78bc2 0xdfc76a4efd91da)) (q (w 0x741484eff904a 0x222c11a8d950c8a 0xcc477f8a4a9e03 0x23342f889729497) (w 0x250c336897c9dff 0x7ec0ab8b8c9287 0x3c161e38eec9e07 0x241c43f81450fdd))) (q (q (w 0x2cb467883db13ba 0x25ac10a8933085e 0x22dc50e898519e6 0x250c33a88ef06f6) (w 0x25aa499cf051082 0x1a944c28b2d99e6 0x19b44a189330d46 0x250e5168eac9267)) (q (w 0xd7a678c0e91745 0xdcc68247af8f5e 0x17c477b88b29a0b 0x3c1633d88be9def) (w 0x3bb2398c7310685 0x250c5224f078cda 0x250e0a0807702de 0x15ec4b589e50b6d)))) (q (q (q (w 0x150c4a185710b0e 0x3c1c0b7851d0a16 0xbdc61245439266 0xf1c11c83f5085a) (w 0x88c1b68077116e 0x241c1b68cf117fa 0x24cc2858e3d0a86 0x23522a1cf07078e)) (q (w 0x25f42a189439d86 0x1e747778e3e8a87 0x29143c589a30ed6 0x3b7c03b81410a46) (w 0x13b42f98a1712ea 0x3b744c2896b1286 0x25f42a186a30d4a 0x24722a1c66d1266))) (q (q (w 0x150e2a189338cda 0x3622522c3211661 0x63a32bc6570c7e 0xae42e34b3198b2) (w 0x8fc76042b9891a 0x33c622c8d46891b 0x2974314823f0bbd 0x272c545869f08a6)) (q (w 0x17e42e34d479346 0x90435e8e5e9c7b 0x3b761678a229d83 0x29ee70f8a7b1995) (w 0x942665c06302f5 0xad4139827b0bce 0x1af41f3870b11d6 0x4fc0b8840f0822))))) (q (q (q (q (w 0x3f427287550e2a 0x1a0c73f8c7b01de 0x3be2bd85430616 0x2782128c07718dd) (w 0x1a5c32944e580ee 0x13143188b3e93c3 0xbfc72f4b3f89c6 0x387e6c886e498f7)) (q (w 0x6c4688aa91245 0x32e31680ca9553 0xd0a08bc1171599 0x11442e549e793ce) (w 0x26e04e82c30136 0x24fa033c06704f1 0xcc5de4acd80f2 0x28e25a80a2977b))) (q (q (w 0x33ea73fc5391a01 0x17c440b4cfb8d42 0x3bbe0fb8e24902f 0x389a784c5e31705) (w 0x20bc0a44e278bd6 0x38861bf8e208293 0x22fa462c3731189 0x2fcc44a49fd93fa)) (q (w 0xe560068394912b 0xc8a60fc375183d 0xde4513432383f6 0x10563028414944f) (w 0x3c02553c147154d 0x181c0654f018bf6 0x364e0f88d928197 0x368a6e3c63f1b8d)))) (q (q (q (w 0x138c75b4da38496 0x2ac66048ab09d6f 0x2252423c1f1108d 0x7cc5c248959456) (w 0xe5624883949457 0x3a0a5c2c1fb183d 0x42c73c4c1f86fe 0xc8e1bf83229cf3)) (q (w 0x385a513c1f5144d 0xde47804e178d4a 0x371e1768dc69d07 0x211a683c13b1a0d) (w 0xddc44a48478232 0x3c061ed835c912b 0x1b92785c0771b5d 0xf4c6574f0d8f12))) (q (q (w 0x13a40378df0995f 0x17cc2f689729e1f 0x3c4e33d89049e23 0x3aba78ac07302f9) (w 0x19ec4ba4eaf8b1a 0x3c664d1898d1e2f 0x241c03b817d0dca 0x3c6e4b588410af6)) (q (w 0x2b7478ccf190f39 0x15ec77683b310be 0xf4c77c8ae89e3b 0x8d468d8e651936) (w 0x3c6c46a8eed0a16 0x326e483896b1e3a 0x326a60dcc1b11a9 0xadc3274ef99966)))))) (q (q (q (q (q (w 0x39c45bd89949e37 0x2dee50b8f16932b 0xad46b984e91bb1 0x10441ef83e70d2e) (w 0x30943e48755081e 0x1dc2f986eb0dda 0x25f446a8c1b0616 0x25f45bd8ec3127a)) (q (w 0x3be44c289070a86 0x2dec4c24c1b9082 0x3c5a5bdc9071df2 0x39c467a4ec38c56) (w 0x2434086893f0472 0x2e2c541834d069e 0x161c43f815703fa 0x306c1b88b7b0ae2))) (q (q (w 0x3bb445b89071936 0x18ac2f387ae96f7 0x161c43f4c1b848e 0x177c32b86909937) (w 0x25d442f85f907a6 0x14844c68add08a6 0x1fd411f8a690f4a 0x22dc5038a7d0fe2)) (q (w 0x150c5bd83e51dda 0x196a32bc96b0af6 0x281c3fa87a51d66 0x1014357857b1dda) (w 0x2dec4b58657130a 0x18fc54146578a86 0x114427e86950cbe 0x17e471e85c50476)))) (q (q (q (w 0x176a32fc6170d42 0x17b4123835b18c2 0x197c46a897508b2 0x22dc285898518a6) (w 0x150c5bd83e51dda 0x38543fb45db8cae 0xc2c5bd83e5140e 0x11f232bc5db0a86)) (q (w 0x197e2f984791e1e 0x10e432f8e150edd 0xc2c0a181470a3e 0x2cfc32b858318f2) (w 0x24f44be85f30616 0x2dec2a185db07ca 0xe5a2edc97d1286 0xdd45a54657835a))) (q (q (w 0x250e1238a568d2b 0x1a4a567c071159d 0x3bc4c28b7b8c2e 0xf4c4be893d0bb6) (w 0x210475680ff11de 0x1032077c8d50bb6 0x1af41f483ed186a 0x1d5c4e580470292)) (q (w 0x1ea43ce8ae9149e 0x3cc56e855f0732 0xecc42f834f0206 0x176c074835706e2) (w 0x150c2bd893d12fa 0xf4c5bd414982de 0xe7461a840e95d3 0x1af43d48aa30eae))))) (q (q (q (q (w 0x15ec0818add0abe 0x40c574885e8207 0x51c4be893d01b6 0x241c1f289cf0bb6) (w 0x2b762a181490af6 0x217c56e86af1459 0x273c06d81470206 0x3bb40a4890707ca)) (q (w 0x15ec2a1840501de 0x25f449e88d512d6 0x35d438740ef8bb6 0x52621c865e8207) (w 0x197e12384590d91 0x2dda56ec4f90b71 0x134c54b4b77848e 0x7dc75785b889a7))) (q (q (w 0x3fc51688ee98c3 0x31e62ed88411d5a 0x285a67accb301dd 0x25d45c58d758ae2) (w 0x55c1a7867b1506 0x52270ac8b706e2 0xd7434e85830a3e 0x268c4e58a731cc6)) (q (w 0x103c3a687511352 0x52670a890707ca 0x2cfc516885f01e6 0x261418585f31dda) (w 0x3a40fe854319ea 0x24f44be80ef0bb6 0x3c5a70acc7911aa 0xdc41a7839916fe)))) (q (q (q (w 0x261418589d1120e 0x176c074854319ea 0x385443f8c7911aa 0x282429145439dda) (w 0x4ec2c383e9081e 0x7b46ba89749413 0x22dc7558e710cf6 0x31e46b1890698f3)) (q (w 0x9ec05d870f1352 0x1dc2f9893f0556 0x7dc0e881a3034a 0x8e411d8a0910fe) (w 0x3ab41e983530446 0x22dc2ed80e91082 0x2354352891d0616 0x3bc2a186a1130a))) (q (q (w 0x2f643874a099dda 0x17cc4e7810511a2 0x26e311809a98f3 0x36d467ac7c90e7d) (w 0x172c278860d06ba 0x24401981051036 0xcfc49e80190476 0x23426bac5f3036e)) (q (w 0x147c21c801b1636 0x32ba082c0db020a 0x2e5a02fc05f031a 0x3543c5881b0ed6) (w 0x17c22980530a4a 0x26142f982090b5e 0x12bc050405f8d42 0x17c0c885b5019a)))))))))) (q (q (q (q (q (q (w 0x9840d882e5020a 0x36ac49f803d0176 0x142c04d82ab1aea 0x68c0d381d5116e) (w 0xf4c10481d1034a 0x15c42f98b3f01d2 0x274443f8c790b06 0x28241d9890707ca)) (q (w 0xc2c776833f036e 0x1a844c286a5123a 0x176c4be893d11aa 0x2dda02fc0ef0a86) (w 0x17c4ba8aa7020a 0x17cc59f8c790b06 0x6dc1d9890707ca 0xc2c49e897d0bb6))) (q (q (w 0x261446a86a5123a 0xcfc07785430d42 0x25d202fca091dda 0x2cfc0a4409b936e) (w 0x25f407481fd0be6 0x1a9448e830b127a 0x150c350898511aa 0x3cc5048eed01de)) (q (w 0x17e2ed805f10be 0x27445208ec3120d 0x17c43f858707d2 0x2354352891d0616) (w 0x3bc2a186a1130a 0x18dc6338c9680bf 0xbfc39140cd87ca 0xf4c4dc40ef860e)))) (q (q (q (w 0x176c07489f31d5a 0xd3a079c05f04da 0x3cc40641059506 0x17c2ed80e91dda) (w 0x232c2f5896280bf 0x178c2f588d281e7 0x232c2f889688293 0x6c62fa8cda8323)) (q (w 0x1a7a21ccef71109 0x15ec5458e11091a 0x12363ea89cb1346 0x123202fc66d00bd) (w 0x361471e451f87ca 0x3bac30b8a108a87 0x239a2edc6a10c92 0x26e633788ed0bc6))) (q (q (w 0x15ec23984770d9d 0x27ce09a89c08d9f 0x17e430b85431215 0x113c09285189413) (w 0x2a9e56085a69423 0x5da560c1130a29 0x13b463749939326 0x303c32a4b1b80ee)) (q (w 0x2cfe2f9830d09e2 0x5f2555c0771555 0x1dc2fa8b7797ea 0x19ec33788d8972f) (w 0x19bc46d4c679dbe 0x325e05b8a5298f3 0x10c266dc4711515 0x35d61e68845063e))))) (q (q (q (q (w 0x1a026c2c66f11c1 0x128c2244e158bea 0x102c63d840e9cc7 0x3352759c8eb18f7) (w 0x4940ea4cd59c2a 0x33dc2da4ec38122 0x3bde05c81ec9ddb 0x133406a4ef98b26)) (q (w 0x3c7605c81ed1e1f 0x3c7e310844b0b95 0xaaa790c66f11c9 0x2f343754f2385ca) (w 0x3c5403984f1179b 0x5f417b8c949e4b 0xc1c4754c958822 0x3ca611b8af29e4f))) (q (q (w 0xe741d4885b081d 0xe741d4872090b7 0x102c79384109e57 0xe841d787209e4f) (w 0x3c9c14d8e5e9e5b 0x3ace35e829b9d66 0x259a797c58d0aa1 0x19ec4154f3180f6)) (q (w 0x3ae61f28eb89e67 0x319c0a0866f11b6 0x1f8437781769e6b 0x3ce66338f378282) (w 0x18fc79dca530d21 0x23b435183311bee 0x37de44486831a2a 0x3cd679a866f1e72)))) (q (q (q (w 0x22f279cc1130f95 0x1f84377866f1e16 0x3cd66338f3519aa 0x319a57dc11315f5) (w 0x358448e4f3d936a 0x50479e86e51352 0x293279ecf3518ce 0xabc2084f3f8282)) (q (w 0x3cfa7a0c3a30686 0x17ec1494f438af6 0xd0c00e8f458446 0x3d1e1cc83cb0776) (w 0x2a3c00a81ab03d5 0x24fc29186430ae2 0xa1403d808105ea 0x294c7a380b7051a))) (q (q (w 0x22dc70b832f0d22 0x133c28441eb8d4a 0x32cc54785b90bbe 0x2714292857108a6) (w 0x107c7a3828d050a 0x385c0f5881b0d22 0xf6c11f887f13ca 0x268c6c7835f1b96)) (q (w 0x1b9c3728a331352 0x16742028141136a 0x1b920f5c6a5116e 0x25ac4da828d9e86) (w 0x319c79a8f3d03d6 0x3c2a0f5cf3511de 0x149646a87410dda 0x5e437587c9167d)))))) (q (q (q (q (w 0x2ea46348071130a 0x279434884330776 0x14946c783db07e2 0x167446a84050282) (w 0x1c0a292c8b70d4a 0xa3478549c59346 0x23541c1852512d6 0x319c0f58f3506ae)) (q (w 0x17f428f41eb9e7a 0x124293428d8d5e 0x2102024c14706be 0x7ac292c8290cde) (w 0x35846548a5c83d7 0x2a3e2f7864c8bfb 0x346259fc66f12d5 0x5421e4ca98402))) (q (q (w 0x113c22584990022 0x385e2a285149a33 0x3b407d80631d65 0x3cf633d88fc9e6b) (w 0x14827a3c66f12a1 0x116c4cc443b8876 0x167470b445b80ca 0x24dc1f387be9e93)) (q (w 0x15ec2708ce91bae 0x32436b87a88f7f 0x3d3633d88d89e97 0x332a72ece5d1a29) (w 0x4fc22d4ccb827e 0x3d3e695884a88b7 0x1f8c3218e0119f9 0xc6405b80d3012e)))) (q (q (q (w 0x22dc2fd8d9516b2 0x15c45468e1303ee 0x1d043618b2110fe 0x217c6b087430fee) (w 0x26140a08e9b1036 0x39bc12b896b07ca 0x3a6c40d896b03ee 0x2c8443f83e5130a)) (q (w 0x5046b087430fee 0x1b0c29188b710be 0x1c0c0a08d610e82 0x24746b087410d86) (w 0x3b025acc1410cde 0xd0479a8273048a 0x26a463987130e9a 0x23546b0830b0e7e))) (q (q (w 0x19bc4be891d130a 0x202c0a080e916b2 0x3b407d80f706ae 0xd060a0870284e7) (w 0x28225accecd18c1 0x1b0c1a0896b0bb6 0x217c48e8d610e82 0x50407b82730cde)) (q (w 0x176e6c887d484e7 0x23b4504c3e51a2a 0x3b0665988e49c03 0xd743a086c30682) (w 0x236c70083e50282 0x319c0f5827311de 0x4e7 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,51509329287318229683830175380585627652),(3,963870386419851397),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(14,1040433780048076967),(21,761166616981053492),(23,972894627433619589),(27,127557577244821),(28,111225344837124888237309997),(36,12618969113984703586311),(37,129659876868988179732037639),(44,1652879341253935148),(46,999917878961823879),(47,16979255381),(51,10920940892388331929607),(77,1720501509546713150),(81,130302598054029),(85,389300641935207681905832873525591345864708),(96,119989097627488584571437060),(101,279808000370424893023302664236),(102,463922443028193327),(119,15089945617330784911409),(121,8486511172590022500448),(129,1337626270846468134),(130,9334881263145949872276),(139,6936696433977102311557),(164,1080956277666685031),(165,13577312602189103489072),(166,210014103412795),(176,9297983259302731743356),(178,3837386685927330594824),(186,31435023104297871358459912),(200,8855446054064213532768),(206,9334881263145278742681),(207,3023177),(216,131952670613609),(218,21542715454),(238,508966136084504593),(245,9335092931777203462164),(268,421967749017640905964235219188644524998660),(269,20871757886),(270,1044951674132013220),(276,2150175605558518084890695901233196),(277,732948758678933967724783665156),(286,810742502202318980),(295,10847144907794660253702),(296,3579091732647842619412),(303,8892371075658985758865),(306,7342691439533838475398),(307,11806208970290171781141),(308,1035923583082487942),(309,1035927981531652230),(313,76473081351177443815907353),(318,1860047126223708247),(320,3800466176181140906009),(324,828762947890700311),(326,62645082452628304069945854370117066807),(333,14906410425567597305909),(334,307041168638452088749129302044),(336,154488296628246),(339,544992733879058492),(340,7268863929742976516229),(341,102266259734690),(348,1062977067489304744),(354,1135039063063625924),(356,1067448230181314708),(357,292766964819157014),(362,13503521126143398363185),(364,170427993677839),(368,128452426897000134244352014),(371,131957436039345),(401,77378373745318368619258009),(411,4464580496828169379881),(412,1720563080452825167),(413,42540427909016588122503560222932730000),(414,226506979418206),(416,1540284404713578521),(433,47833118335007),(434,60480052535383),(435,1585320401323090000),(436,47833118138393),(455,1891545932383084570),(458,67103020661321796974485639),(473,1139511323186667673),(476,869298643609600157),(480,1139514621251829917),(484,139104395534500),(491,9298023808193998979227),(502,210013029621791),(506,869299743725289634),(515,26296534901074886576562205),(522,309519165997544756919495245870),(529,227055459901495),(539,80273342496835),(540,1139503075641204841),(541,188022797295683),(542,887298196832829572),(543,896305396087570564),(548,1459212463857246212),(552,116561924366468),(557,51682885181447),(560,12027736550504854511622),(563,9335097437577800917128),(564,117661570228367),(565,126457663250566),(578,15053020595190753755202),(580,923326993851793540),(582,113949818828313847023517751),(583,932334193106534532),(585,1139514621720789020),(586,986377388634980484),(587,89464347790445215033270289),(588,119860593524899),(596,126034501605920164077404172),(606,623980117149097099099533393950),(607,1612345848116158543),(609,111230030337156604477898832),(610,227056735150159),(612,14130714927699797540944),(617,549703412597462412191520178318),(626,2398346971950914674708),(655,113949818828313847023542327),(658,12080840728),(660,3468379737509561810964),(673,72846488539946318512423080),(681,9445746396066468855967),(699,1585320401323122719),(733,77380144799411771631214737),(748,4464607518978239553577),(749,1697904892435685401),(766,767611684168205085623946952744),(769,89464347848995859083894792),(772,544992736429457495),(773,18610530701354691351287750754771795977),(777,1639378441600868396),(778,1639378441399271468),(783,5192923329039607952721351776944287),(787,1135039063399170220),(791,111225344837137533896097839),(797,13503521126143398363182),(802,869296994543542434),(803,131407076245678),(808,15680241429891399680048),(811,986392784616775839),(813,1585329197751697495),(814,1661888742619406423),(815,3837386685925653028889),(827,1819522427232354356),(839,6862963503626974257287),(842,76473450290564167573438617),(856,1751936540138848260),(857,1396146123605008409),(858,1769950938648330244),(859,1787965337157812228),(860,3579091739243838603272),(861,1751958533056086060),(862,1823994134176776196),(863,262474118076930293647676858374),(864,1842008532686258180),(865,3514711),(866,1878051627853185044),(867,3837283092686849622024),(868,31435871731111196889497625),(869,423386197419933718),(870,3547445),(871,57730870730761),(872,1769972931565568044),(874,15089787958356128948230),(875,3547409),(877,3252501),(878,207993875794555023565875363844),(879,47830836387860),(880,115463853218432584549589014),(881,3514653),(884,3449113),(886,3514649),(887,3547417),(888,3318043),(890,3416349),(892,1044951675004289156),(893,3547421),(894,423372451913875478),(895,3547423),(897,188022998622230),(900,3252519),(902,3350823),(904,13023869716791220813832),(905,3481897),(907,3547433),(908,14352044320389790793794),(909,14499618272979467206722),(910,1783483730447679532),(911,12876304794493026664514),(912,1819512527466643500),(913,1842030525603495980),(914,14942340130748496445506),(917,18610368442077862137924355328336510980),(920,1265544484197007380),(921,3449141),(924,2150190453584585897409895756611588),(925,2548009),(926,3449143),(929,3547447),(930,3252549),(932,42540427871878387091561147708734701727),(933,26296534932597334048186376),(939,3547457),(940,3252551),(942,3318085),(943,3318109),(945,544992731194376212),(948,77378373754333815083688096),(949,3481929),(950,2941257),(952,80273342496875),(953,756685010740740136),(954,14610298737421724516418),(955,954843394345042004),(956,864771401797632064),(957,1134987379439861884),(958,1080944183911415920),(959,963850593599782998),(960,2271892347914856037619194541916176),(962,16980082861),(963,14497259541),(964,227052842434582),(966,3579060201952221798408),(969,20605184100368234344513846969725632540),(970,819735405523927094),(972,12950091770787864870978),(973,1035908187637710950),(978,3514721),(979,684627416702812184),(981,3383655),(982,3449191),(983,4058752127205888016406),(988,37480722203628425615786028),(991,34897165171168370527803917360433416396555459641348),(992,1008886589873487968),(996,3481969),(997,810728206269186100),(1000,657604719426961424),(1001,4401810305995681375456423547379846),(1004,12101532543345400348740),(1005,14429905059),(1009,119860593524856),(1010,824242854582845560),(1011,3416445),(1012,1396163717603188767),(1014,34156213174255431560446032),(1015,463918594536169494),(1021,725163654659670032),(1022,65288783422205408773832849),(1023,111225344855152482161532945),(1024,210560637919254),(1029,1491011),(1030,101167217844372),(1035,13577348635934729969705),(1041,193520556802065),(1047,548888),(1048,262474118076966323544475885574),(1054,1477237858758156356),(1058,1153060604506030237),(1059,505137873377669071362063302684),(1064,1080990366486618164),(1069,1000352269977598010409617956893),(1073,477901681466873220910678270105),(1074,711649014467035166),(1079,118211795656857),(1080,689133764974657566),(1085,10920940888539839766533),(1089,508963939410231334),(1091,138554573168781),(1093,106115422920873),(1095,55616823422429918951276679),(1097,1396149423549374502),(1098,42041338537054265271732960408642986048),(1100,9445818456959444779215),(1101,6124994650490130194503),(1103,1585329197751640141),(1105,436896996973273110),(1107,14295793685),(1109,436896996973273113),(1111,76472859994754360032903313),(1112,5192853989890039863612379346780319),(1114,815235655193903188),(1116,62870599741582824055120008),(1122,77380587377132908953485472),(1128,10920940892388331790341),(1135,14295400517),(1141,1819512527936544812),(1146,12281757763),(1147,7047444454062500708488),(1153,9297992278594801811480),(1157,139104395993276),(1158,103366442524805),(1164,1000345016090395721732169203716),(1169,12101573076292473487368),(1171,3579051193653321211912),(1173,3837359667078345818120),(1175,869296994543485073),(1176,959367887847719065),(1177,12885598272),(1178,14647012062339038109700),(1179,210013231210558),(1181,1261023840260128773),(1183,80273342496888),(1185,463906499774046249),(1190,1540282755446349903),(1197,210013029621815),(1203,59847953106111429574983815),(1208,65289115526649130328965268),(1213,1441187619047694365),(1215,7121289988698641997972),(1217,1157564208629153856),(1221,959367338091946117),(1222,188023401332823),(1223,16980475965),(1224,238048428613670),(1225,194065480204308),(1226,4503148070054836992469201363058833),(1227,210012559826975),(1228,3468379737509561810952),(1229,3514697),(1230,12618009843414641926169),(1231,869298094323474580),(1232,106115020071065),(1233,3383639),(1234,3837386689776091430920),(1235,3800452665381587591190),(1236,3383607),(1237,2287643984011888607240),(1238,154485544902678),(1239,279253415144636436),(1240,170980568129567),(1241,170427993677865),(1242,1261055728110739476),(1243,210014305050686),(1244,1080990366486700137),(1245,17181942001),(1246,837758051981418645),(1247,123709353566356),(1248,423386195406536724),(1249,423386195406536712),(1250,227055661408278),(1251,23019110462),(1252,10921089541962830520358),(1253,3383679),(1254,7822108621017824526366),(1255,51682885484566),(1256,5838921759),(1257,1067452076055724084),(1258,1067469668241768532),(1259,9297884160865784561694),(1260,68010047175512486482985096),(1261,833265441161150488),(1262,869299742987010207),(1263,65289115531152180200521864),(1264,111225344837133135849709616),(1265,118761551470745),(1266,725145517147291678),(1267,19647332235247981995261972),(1268,11363433064927097757716),(1269,833250051756654632),(1270,1589822351347335190),(1271,53332622934078),(1272,508963389252026448),(1273,423386195406520339),(1274,111225640025578959729721392),(1275,6936754985170774499476),(1276,3416405),(1277,139104396050628),(1278,626465668671086741277997711400),(1279,436900847076171846),(1280,2892097),(1281,176478126587984),(1282,1860096053349900313),(1283,210013029670967),(1284,4464621020428722692121),(1285,35737819283494),(1286,57429843203460139597349006),(1287,689132662241525788),(1288,14295474309),(1289,67101249760377172994998414),(1290,508963387104280624),(1291,62129319952471),(1292,6715303975492518330420),(1293,689132664657707060),(1294,140754468872380),(1295,8855126288044705611828),(1296,1724939137402593367),(1297,262470492037476332793191841836),(1298,959370087072440467),(1299,58337349278957948676317332),(1300,140754468479157),(1301,6383334645262242160775),(1302,140754468380829),(1303,3579091732649453535280),(1304,105015844151461),(1305,3416373),(1306,833258850064728118),(1307,1153060609002676412),(1308,18777455051249496808386898365258080264),(1309,12101532534548031938567),(1310,1139527816062607517),(1311,7010591510958125162646),(1312,495447640419844144),(1313,6641553030194527731764),(1314,72845455265533977341075592),(1315,65288783381669163635449991),(1316,68010047053911997807755400),(1317,5192923329041046992418833773699096),(1318,227055460081686),(1319,436900847076171798),(1320,53332153073686),(1321,1139516821281816738),(1322,77380587377133459179020441),(1323,35738154885158),(1324,118761551200389),(1325,14497259725),(1326,170428664832038),(1327,2629929),(1328,1008928926440472731),(1329,554661822473859659052858130574),(1330,51681409089584),(1331,15839592485),(1332,3449175),(1333,3137879),(1334,210562785665094),(1335,175926222913567),(1336,227055460081734),(1337,3449161),(1338,3837359668177857445896),(1339,3837359667078345834504),(1340,3837359668177857462280),(1341,4169428083101185531945),(1342,51681207705638),(1343,1441214007528095785),(1344,262470492258846274375257702404),(1345,1139514621721690274),(1346,3449129),(1347,13614165527149926465544),(1348,3837346153530684653636),(1349,188022998622278),(1350,122060488827037),(1351,13577348635934931648592),(1352,103366442524845),(1353,31435871632023758280400904),(1354,23690199102),(1355,549703412597448901392638066830),(1356,846777897163399315),(1357,51681409032230),(1358,4169401060401426366472),(1359,1153045214162182304),(1360,194068164886588),(1361,3579091739246523301948),(1362,193521630584924),(1363,34156213156237184156172336),(1364,279805884528780543951089344517),(1365,194066553970708),(1366,1585329197751713809),(1367,1261030437330010129),(1368,115456548303288441397321772),(1369,9297875169613139968124),(1370,4169401048307872243732),(1371,12101573072442370629657),(1372,869294244422172825),(1373,12101532525202183102489),(1374,869298644079460514),(1375,851279847053607069),(1376,118761551274131),(1377,176475978784806),(1378,101167217877140),(1379,33551491928950896100589612),(1380,180871340654600),(1381,103908211351590),(1382,5645361291824506896504),(1383,19647332181198187853430801),(1384,92368640614409),(1385,154487894016080),(1386,3579082725447514095624),(1387,139103791587492),(1388,163279154626568),(1389,108202919607636518030991401),(1390,9445746397715132317841),(1391,1261038134985170951),(1392,175926223011871),(1393,1540282755446136851),(1394,126457663250575),(1395,2398355979149095649300),(1396,139104395632797),(1397,8855256872091256037399),(1398,6715326459403781218327),(1399,153933305774085),(1400,226505905651804),(1401,127557644353669),(1402,176473294159880),(1403,2398346971949840908296),(1404,1261037034399662085),(1405,7859159740101816459411),(1406,62870636653085369849487502),(1407,3579091736498750930966),(1408,180871340670984),(1409,72845455256526777146785932),(1410,14295400581),(1411,8191210140627843006487),(1412,963862685744357416),(1413,716158662482231443),(1414,959354142341644435),(1415,8855139752659871146012),(1416,594278926303732231058777817224),(1417,72845455238512379174199438),(1418,8080520668986331078804),(1419,1441187618913329169),(1420,100617461899397),(1421,4169401061502011777044),(1422,8302007728900203405472),(1423,1441220604597764125),(1424,210012559908895),(1425,163279154610184),(1426,4169180355983011160084),(1427,10920940892388331929625),(1428,10920981424784978264089),(1429,633883637795502616463772221585),(1430,1008872294812803159),(1431,12101573076290661130248),(1432,49185168203596018723410627093334376484),(1433,210014305050718),(1434,34156213156235533949059120),(1435,1441187618913443888),(1436,9335097444174803566724),(1437,869298644079460476),(1438,77378373727310567179542673),(1439,15033172021),(1440,633898145016036472503902929055),(1441,77379554463065167451390111),(1442,77380144799408473029337248),(1443,1585335794821480477),(1444,1135026966690889852),(1445,76473450290564718738555040),(1446,4464580488032411901977),(1447,544992735825420310),(1448,139103321989308),(1449,10551960982613777358867),(1450,855787295844065437),(1451,3023169),(1452,633898146196763212205050273912),(1453,138552693194873),(1454,16913170553),(1455,13154680941),(1456,14647012062339038109705),(1457,1080990368634101844),(1458,423386197419876374),(1459,968391031027835033),(1460,5213094309532466471032427897823368),(1461,1477288986652835848),(1462,12101573076290526978065),(1463,77380587521266241387331744),(1464,12101532530699741241361),(1465,72846082535909922618753184),(1466,77380144655275690485457056),(1467,544992731194359816),(1468,13208364209916567281702),(1469,16980517052),(1470,9298023808193663434908),(1471,34155954825241364089143327),(1472,4169428079251954999304),(1473,13577312604388730921008),(1474,8191223664071712956569),(1475,391848905736060959),(1476,1441187618913386527),(1477,67102172214685994126139542),(1478,77378373727311667563593878),(1479,6936718953624775065733),(1480,8855391997672062066729),(1481,633893309312739995191319216287),(1482,810734800721338420),(1483,66523205148692),(1484,67705896988974545163960372),(1485,140754468806853),(1486,207262304419888),(1487,123709353795737),(1488,9297978755151536250903),(1489,1139516820946329748),(1490,120410952949917),(1491,968373436358566035),(1492,869296994543140880),(1493,212945636025492529259076435972),(1494,53332421550142),(1495,1396149973036507155),(1496,14429388854),(1497,3088681),(1498,193520556793885),(1499,869298094457921700),(1500,307041168527758110209454997532),(1501,67103315944335515105501319),(1502,108313439338637),(1503,1720435537305067551),(1504,118761551470749),(1505,1004420928095117432),(1506,14942159953224739758086),(1507,981897982156210240),(1508,227054990139423),(1509,13577871053491706593360),(1510,1265568675265036296),(1511,188026622558295),(1512,111225344855152483168288847),(1513,153934379556886),(1514,869283249304879120),(1515,170427993546777),(1516,27716730942),(1517,9445602263833278414911),(1518,968361341193584760),(1519,25635987503),(1520,210013029539887),(1521,1589887771080859656),(1522,15053034108739421585474),(1523,277330607695589446404865884176),(1524,170428262178854),(1525,869298094457921684),(1526,1261054627659587589),(1527,13209454081026391023695),(1528,869298644079050780),(1529,1139516820879220884),(1530,18858582120),(1531,65289115463598735545761925),(1532,119687567288490562035482690),(1533,66527433572414),(1534,1139516820879220900),(1535,9482446177196128600118),(1536,168797668150216573936684183442075429158916),(1537,1157493281471881280),(1538,6653437518339196800118881595228166),(1539,1139516820744863892),(1540,25636462686),(1541,210013029670971),(1542,544992731194376200),(1543,17181941869),(1544,12101532530699875459097),(1545,210030344020047),(1546,175930249584699),(1547,207993875794555024665588318212),(1548,108312969494662),(1549,508963386433019926),(1550,12101532540045589946385),(1551,76472859994746112286384281),(1552,76170185763930494244798588),(1553,19932323944),(1554,31433842382078812268691464),(1555,8120721449),(1556,14294753301),(1557,117111143178397),(1558,544992733879042096),(1559,210013231112254),(1560,72845418376549429549342860),(1561,194065480204296),(1562,14905446628855839596585),(1563,1477295590098141252),(1564,1139527815861141661),(1565,981902380337037398),(1566,77378373745326616365891759),(1567,257522660409570156879196528648),(1568,702630269400129597),(1569,238048629997628),(1570,10921224649951181832200),(1571,64379137254147181410197512),(1572,63472786966907651102848931733105393708),(1573,55012803184930330922893340),(1574,2398355985746165399560),(1575,65289927277984856847450232),(1576,227053312335894),(1577,139104395632809),(1578,959372835784401053),(1579,89464348038150891455676424),(1580,10921089541962360733732),(1581,77380144655278989489987729),(1582,999917878961684551),(1583,436879402975092761),(1584,77379554427030319830114424),(1585,14942340134597927993410),(1586,14610298741271156064322),(1587,15503622198),(1588,1085473625552068770),(1589,103366442524835),(1590,154487894032464),(1591,3579091732646768836616),(1592,633889380303826250389373829136),(1593,292766964819296278),(1594,7859209291242790887558),(1595,227053513662486),(1596,105565196853312),(1597,122113314206249757130080309),(1598,2941209),(1599,7564011834922329342097),(1600,140754468872397),(1601,72845455265533977341075596),(1602,7859141737249185743005),(1603,53198639737299335484866695),(1604,7895918079571503816727),(1605,12987985065750416711748),(1606,153933305790471),(1607,14647174186978827886598),(1608,1396151622303997977),(1609,1477290084553752584),(1610,53174799480540918853223811826013380628),(1611,76471679385107147873460367),(1612,421967749342159459622661945971799740268548),(1613,86869472436311),(1614,7674638256168252850309),(1615,981899631557910648),(1616,1441187618913361937),(1617,1585329197751713884),(1618,3088737),(1619,193520556818449),(1620,9335137992517187002513),(1621,515044718053547161499015979150),(1622,2150098843603716468584700197396484),(1623,1139511872942481561),(1624,139104396083425),(1625,16980517089),(1626,188031454339142),(1627,127554355568709),(1628,8892344073304956797065),(1629,31435871776160389450563592),(1630,100616589066280),(1631,207264452165712),(1632,140754468438189),(1633,65288783476248604302254213),(1634,227056064118871),(1635,111225344855152483302244369),(1636,7969822189595405721735),(1637,1261055727171215367),(1638,34156213156237184021954608),(1639,126455112474729),(1640,7969822190145161560199),(1641,76167972019532010070442038),(1642,206720266993785),(1643,846777897163530388),(1644,132506721886381),(1645,1540284404713791497),(1646,1585320400987488287),(1647,55616491367525793297211525),(1648,117110337872005),(1649,1724939137402593318),(1650,1540287703718486038),(1651,6004063715513162776193889242218504),(1652,56826646987983072070380302455355416580),(1653,4169428079251955064849),(1654,123709488275604),(1655,227054990180374),(1656,3800466176181140906025),(1657,62129319977047),(1658,3023159),(1659,188031454339094),(1660,563003285842878486),(1661,9335137996365679403184),(1662,1540278906014588953),(1663,633883637721715640168799756436),(1664,14497259653),(1665,1932073379146440726),(1666,76472859994753809337565343),(1667,436899747228540953),(1668,436899747228737567),(1669,99517144965267),(1670,132506990731460),(1671,118761551700173),(1672,855787295844065427),(1673,846777347407683732),(1674,25233924209),(1675,139104396050596),(1676,119861063303365),(1677,100617462030484),(1678,99517144965268),(1679,118761551274137),(1680,981901280825409620),(1681,1697914238821498888),(1682,633895424932924320242417828000),(1683,8781695141206715318406),(1684,1697904892972556313),(1685,140754468479133),(1686,869298094323605652),(1687,13577312605488242237457),(1688,16980222140),(1689,68010047216058627024666772),(1690,3579091739246523244575),(1691,72846488539946319787458735),(1692,292768064666525718),(1693,1441187619047546897),(1694,1720437186975244343),(1695,8191327264457945768071),(1696,3468280650071825137689),(1697,1153045214161264721),(1698,153933305790481),(1699,68627683403847411230081392020648607799),(1700,89464348038143194538647559),(1701,1720428389808480311),(1702,8191075032088661450767),(1703,118211795460249),(1704,1477256001304002628),(1705,27649843304),(1706,123709353599129),(1707,139103321989277),(1708,1153060603633574043),(1709,9335065933273479258265),(1710,633901771793504319193440600224),(1711,8301904127413720400020),(1712,170428664832022),(1713,1396163717603188761),(1714,77380144848956864553558185),(1715,139103321989301),(1716,959367887847760019),(1717,1540287703248216083),(1718,123709756727450),(1719,1135039063399170237),(1720,2695489),(1721,111225344864159681416273961),(1722,633901773564405268764215738525),(1723,210014103412791),(1724,495449291633590334),(1725,170434436251703),(1726,72845344589573134576918664),(1727,262470492037476332793527459884),(1728,118761551274117),(1729,1396163717401862163),(1730,116560313131092),(1731,12544200348018799616005),(1732,1139540459775082653),(1733,981897982155882520),(1734,131956831363177),(1735,1396163717401862169),(1736,1860034479021023257),(1737,549694344805174999790585561236),(1738,139103791587497),(1739,112713096601764),(1740,3800466176179530096665),(1741,4169432588352093732872),(1742,53330676514847),(1743,1261030437329993745),(1744,1612350795985772582),(1745,13208337187765825708079),(1746,117111143178373),(1747,1612349146718330967),(1748,1139516820879220905),(1749,716156463525953656),(1750,163281839251494),(1751,10330568524683177787400),(1752,1540282755445891091),(1753,188023401275414),(1754,111225344855152482161532969),(1755,1013429776952729733),(1756,65289927187903518518485139),(1757,139103791653037),(1758,68009936535594184767340680),(1759,117658348167263),(1760,981897982156111924),(1761,549705528586604144961552375943),(1762,959372835650085017),(1763,72846599139315178533879943),(1764,188022327074841),(1765,188022327271455),(1766,7010591510957722427527),(1767,9445818456959444689056),(1768,123709488275652),(1769,61147003104704681136571173945312116802),(1770,999917878961578119),(1771,210014103625815),(1772,262472003526792244406432153644),(1773,67706782689426603701436470),(1774,17181941933),(1775,207994783005536658841307095046),(1776,193520556818509),(1777,977398225181523992),(1778,252559716987521837668862312452),(1779,14905446628856175190060),(1780,1134986279256858705),(1781,210560839303228),(1782,13577312605488242499632),(1783,1008926177124515936),(1784,262470492037476332790507159556),(1785,122113314174702019414515753),(1786,116558434082840),(1787,931007382623961647768725823540),(1788,9445746393866908999833),(1789,22951944271),(1790,423386195809214484),(1791,846777347407683748),(1793,24093073512),(1794,1035947774888738918),(1795,7969822190145161560087),(1796,210019539492955),(1797,11806425149670295044137),(1798,959370087072440473),(1799,210013633912911),(1800,207262103035942),(1801,1013429776952729720),(1802,25233924137),(1803,1008923978570596500),(1804,981897982156013608),(1805,7969822190145161552008),(1806,202864257908784),(1807,1265559328208117785),(1808,77380587377125211902304409),(1809,13577312605488242360365),(1810,8302003224201131196575),(1811,89464975227449398050234376),(1812,111225344864159681416372293),(1813,68009936535594184767242373),(1814,65289853400915678338285701),(1815,869294245764472994),(1816,175926222970928),(1817,15089828501747556081668),(1818,8560244119437724524713),(1819,959367336615452819),(1820,15089914069593136472110),(1821,176478529241175),(1822,132506990731428),(1823,12101532530699741241369),(1824,62870046285209169761992837),(1825,59243416400319521383055493),(1826,1697913688730034217),(1827,2535563670948496279326200072478766),(1828,89464347812967061796225029),(1829,188023401357399),(1830,3468379737509964488712),(1831,10920940892388331913241),(1832,227056735281246),(1833,1441290984817696830),(1834,127006747828393),(1835,12987985065750416695304),(1836,207265525981278),(1837,544997684298965086),(1838,66528037576798),(1839,14905446628856040955950),(1840,1139543210030604452),(1841,1459217412196442116),(1842,103366375415977),(1843,851246857006358590),(1844,4612231011161266962491),(1845,53199193144132843315757192),(1846,6420241645857945133211),(1847,626450254129021398712042291345),(1848,860288145685758111),(1849,76470756885714495001133084),(1850,59848285192545700758487175),(1851,981897982155915292),(1852,8191075032089131950227),(1853,1477295583722504200),(1854,76472859994752709825937561),(1855,123709488275589),(1856,67706967156864590407270454),(1857,9335092938925975871650),(1858,6789194545579406163977),(1859,9334903780586948034588),(1860,9297974257601169399932),(1861,8892159402627806052488),(1862,8264965591174996852832),(1863,15089819494548301324294),(1864,210014304714799),(1865,626455392838612595821153370271),(1866,6789226074075533926550),(1867,12080291892),(1868,8781695123062088728678),(1869,4169256928720676110353),(1870,8302039248048468779060),(1871,9335137992516180377759),(1872,1157557610485874752),(1873,13577312604388730609711),(1874,633898145016045481903791554720),(1875,68010047175512486482985108),(1876,68010047175525681025196180),(1877,824246153117728888),(1878,702645112807268373),(1879,1013432525396369528),(1880,6235688627930359955576),(1881,6490650879656382514373764449353732),(1882,752181411314696312),(1883,508963938336628744),(1884,3210026233039488729108),(1885,1441214007528112175),(1886,72541784865505680842326128),(1887,1261021641035644935),(1888,1139543208956264500),(1889,7859159740101682143365),(1890,1585320401323089951),(1891,1035927981732978822),(1892,194070715285591),(1893,1585329197751697425),(1895,100066162311255),(1896,9445818456959042035872),(1897,8080394567646874599564),(1898,1044936280432255139),(1899,1441214007528112145),(1900,837766848812695697),(1901,4169401061503622692881),(1902,433311053604868139712348897324),(1903,15503130678),(1904,1477295583722520644),(1905,720662261975318589),(1906,17181941965),(1907,238048629940246),(1908,4169428079253095849992),(1909,139099563647088),(1910,103371459584775843195052054),(1911,8302003224201131188381),(1912,591805161882311353947127013526),(1913,12101532540045590077457),(1914,15680241429891131383856),(1915,67103020796430335752716433),(1916,68009715161141307633746065),(1917,2292187139941215097370564656316460),(1918,8855247895680609230900),(1919,8855473075661977755750),(1920,170437120548886),(1921,77378373727311667563585689),(1922,127004867739688),(1923,1474645),(1924,13577348635934797389872),(1925,10330568524684251570196),(1926,154485075001366),(1927,67405252188283597323616392),(1928,131956831232041),(1929,131956898398262),(1930,153933305774097),(1931,12281905254),(1932,1589871281829560407),(1933,111225344864159680141066285),(1934,512564606734553706001419346056),(1935,139102516781220),(1936,123157382897760),(1937,860289795288826018),(1938,4169432573504190054417),(1939,14906410425567597305916),(1940,127557644394629),(1941,14905446628856040898589),(1942,14905446626656480772125),(1943,123709756268698),(1944,59848063818106017361830023),(1945,127003793997848),(1947,1697904891965677588),(1948,64381941429492603098791988),(1949,1153060605781196962),(1950,127008626180150),(1951,1860038328989442073),(1952,11807303351597028188180),(1953,1860039978256883737),(1954,8523188488508103786533),(1955,14227767349),(1956,963887428447404129),(1957,13023761630398553096200),(1958,127005673046068),(1959,9445872482559967264796)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2612788,get4 s2612788 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2612788 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c0a10cc2250431 0x38062bd8141138e 0x1b2c6f2804102f5 0x3d0c3728e0107de) (w 0x15ec1ab880b0282 0x173c1368d5712d6 0x10ac18e8e6e8083 0x21fc55781f51036)) (q (w 0x50470083db07e2 0x22dc6ab896b079a 0x25ac2bd8a4d0dca 0x1041c188d51aae) (w 0xd5c074866f10be 0x3dc63382730282 0x1060f580ed01f6 0x16e426f8c0f151d))) (q (q (w 0x80c2ed85710d2e 0x1f246e588691e7e 0x34543ea87dd1346 0x1f520f5c8ed0d4a) (w 0x7ac4728d151e86 0x3d0c76041eb91da 0x7ae0f58df70faa 0x1f843778bd31179)) (q (w 0x10447781eb19aa 0x106633814104e6 0x9ea0f5c57b15e1 0x27143ce426784ce) (w 0x1b2e1ef8c3484e7 0x862578c4110816 0x11f210cc3571016 0x5045764c0f91be)))) (q (q (q (w 0x1d5c38b826695db 0x319e636817a84cf 0x31b668a8ca51549 0x17f26abc5830a45) (w 0x41a2fec71d0e12 0x6c41786b10db2 0x1b660f98e6e820f 0x37842d38bb517f1)) (q (w 0x149602085248e13 0x2aa62f980271551 0xf942bd89a91a8d 0x351e2b18a2297f3) (w 0x37de185830f1005 0x38060ab8b2110ed 0x15c46ad858710d9 0x3b3608f8a589cdf))) (q (q (w 0x11e428484531e61 0xe542da84df0956 0x2c40684f358882 0xd0c17b8f449ea3) (w 0x3d163ab86cd0812 0xa4c28483191b85 0x3c7c1ca85b50bbe 0x1a6c2b886290bf6)) (q (w 0x14fc1a18223140e 0xf947a287f7080a 0x3cba6e1c90704b6 0x3541c78e130336) (w 0x1c1c40d86d10162 0x93c17b830f060e 0x1d3c52e840905a2 0x1cbc51987331352))))) (q (q (q (q (w 0x25f413685cf1b86 0x241c1f2803d130a 0x3d143c78dcb10fe 0x217c12d83e5074a) (w 0x61c337893f120e 0x43c08f811b0312 0x10141c0852501d2 0xe3e0418eb0830f)) (q (w 0x14fc33d81870a29 0x1e3c6e541878a4a 0x1f44ec8f4510fe 0x16d24ecc3e504b6) (w 0x15c478f83950a12 0x7f466489cb140e 0x279c43f874d0446 0x235418584070812))) (q (q (w 0x217c1f283a513b2 0x19bc4c28907127e 0x3a4087811f0236 0x19ec0c385150a7e) (w 0x33a0c3c5250a7e 0x5144e744078166 0x3abc43f89cf87e2 0x356c2de8d0f0ae2)) (q (w 0x247448382150d4a 0x149429f867b0cde 0x2a7c68c4187830e 0x14fc79a851293b3) (w 0x279e7988453196a 0x266c4f38ed71009 0x1f543ef87571346 0x23b468a85ef0fc2)))) (q (q (q (w 0x1f2c08d838104b6 0xf94202810f023e 0x23bc46c836310d2 0x37dc5ce8cd493cf) (w 0x279c0cb8cc900fa 0x47c3e588ed0a7e 0x21a41f28525021e 0x7f447788d906c6)) (q (w 0x2364292836310d2 0x98403c889a93cf 0x14244e385270166 0x1a441f8814514a6) (w 0x343c2b88e9d10d2 0x1a946ad85bd153e 0x1f2c4f388db1486 0x149429f810f023e))) (q (q (w 0x19ec0c388d91112 0x61e292853f0a2a 0xb2a44dc66f127d 0x241c42f887f074a) (w 0x46c44d81550cde 0x1454097810f023e 0x61c33d85250a7e 0x241c5b2887e8597)) (q (w 0x226c0aa8e6f0cde 0x4bc29f810f023e 0x149433d82cb137e 0x3b343e542cb830e) (w 0xd8c434814f02aa 0xc7421949e78a7e 0x5fc0c0850911ee 0x145468f8a53014a)))))) (q (q (q (q (q (w 0x3a7400386911bba 0x356c2de8a9f1a1e 0x279c46d8a430d4a 0x61c165888911b2) (w 0x19ec292851d0a7e 0x1c59f88e4800f 0x3b0459f8cb3000f 0x3d1c4704007800e)) (q (w 0x60602f800702ff 0x10cc21a82e914a5 0xb2e1238788830f 0x1d023c4c0f71bf9) (w 0x279e0a28d8f1a06 0x3c740f28a6103d9 0xde42164a43816e 0xde430f4a618662))) (q (q (w 0x1fa230fc3c70662 0x1cc40d47e99352 0xdec0908ba2967f 0x2e7606e8d4096cb) (w 0x54005812b0a31 0x279a65ac6211a32 0x2f340be49e787e2 0x1cc6398817c979b)) (q (w 0x267a580cb0108fd 0xde41a6499f8242 0x1de266ac21f078e 0x23b2681ce711b9a) (w 0x1e42034d1f8cde 0x347a6c7c495080f 0x85454f4dc39ace 0x3840954df78a7e)))) (q (q (q (w 0xc74203843c9d3b 0x34045298bbd021e 0x1a446ee8d2b0a2a 0x16f468785090a26) (w 0x22dc29f82151bee 0x272617b89c8880f 0x23326eecd190a25 0x3ac678888d30bca)) (q (w 0x177a760c2150d29 0x5ec11f86e5140a 0x3932502c1411356 0x17b432f4ed78b0e) (w 0x3c4618f8a528cbf 0x32aa34ac2110d29 0x323a797c29f0642 0x3844384898d05b6))) (q (q (w 0x31dc1f281470d3e 0x14744678b091092 0x1e943ea89cb1346 0x3cac6f942db8fbe) (w 0x323e2b185a898ef 0xbe42074df389ce 0x31de63b83e11e6b 0x3cd24bdc3df12f5)) (q (w 0xb1c6554f3587ce 0xbdc06a4cab81a6 0x3d4e19082aa9e8b 0x3d564828dcb10f9) (w 0x1fe641f8aad0ff1 0x3a1a781c3751e05 0x13b45b544938926 0x7fc7728caa96d7))))) (q (q (q (q (w 0xdd42194e87816e 0x37244144f578422 0x273c46c83f91eae 0x3a1c4344dc9863a) (w 0x137c402831d1b92 0x268c3d285a7155a 0x294c34087d50fbe 0x19bc47688891dfa)) (q (w 0x26ec1e383cd0af6 0x246c2bd8e5c9b93 0x234a6e4c9bb1b92 0x5ea743c57b1cba) (w 0x3a43778bf315d6 0x1a0403b8b970fc2 0x37243484aeb8362 0x19bc5b288ec9b93))) (q (q (w 0x31ae63588889dfb 0xa9a3d7c2470f5d 0x1c927abc3e50bea 0x1e946f08bb51826) (w 0x23ac3ea87df1396 0x30b415386810602 0x19ec77f4f598af6 0x28b442e8f590292)) (q (w 0x3d5c482866f11da 0x234c4bc89390732 0x30b20a4cdc91376 0x3a1c49cc30b0be2) (w 0x5241cc8dc91376 0x2fe478241498d22 0x48428c4dc98f3a 0x5241e38f209dff)))) (q (q (q (w 0xe640c88c2c9eaf 0x25a47ab89130616 0x1a440a488cb1376 0x64631587ae8293) (w 0x379a3d7c1211bb5 0x376e208840b060e 0x336e66d893b19d1 0x2ed46f085a71826)) (q (w 0x230c28e8b0919d3 0x268c3f086ef119e 0x1f7c3d287d51396 0x323e2758c8e9eaf) (w 0x33a238fc71f0ad9 0x3d344734ce98af6 0x3d6e03c818e9e9b 0x33a64bc8ce9107d))) (q (q (w 0x1f843a180490d81 0x1f544d18ae30876 0x24ee035893a8093 0x304a035c06b15f1) (w 0x1e943ea8ae39396 0x205c4bc4af98fbe 0x3cbe05b8f2e902f 0x31227aec3211a6d)) (q (w 0x272c3d28f35176a 0x1f7c57c83a90eae 0x1a047ac87e10faa 0x29a45454f598af6) (w 0x169c60984bb0fe2 0x272c19c44bb8af6 0x15ec25d879d1346 0x23441808ab08673))))))) (q (q (q (q (q (q (w 0xce45cb87bf131a 0x169c4e587e10e2e 0x148c09a87df0f4a 0x1a043ea89a30af6) (w 0xea418084108f7f 0x23043518e869827 0x198a743c59d0292 0x17e415c86990c52)) (q (w 0x15ec66242b98c2e 0x9dc1ac85229ebf 0x1c5c246804900de 0x1a043ea89a30fc2) (w 0x19ec5ff40498af6 0x38f4111804917ff 0x12147af89150bf2 0x185c3ea8e87176a))) (q (q (w 0x2be435189171806 0x16740a486830c92 0x12634087df0f4a 0x17e433183211b11) (w 0x13bc4c68809122a 0x213c3c98dd70c52 0x272c4d1805f0092 0x224460186170faa)) (q (w 0x168c57c86a3122e 0x19242bd85a709be 0x1e942ce81490d06 0x18ea024c6810fbe) (w 0x246a16fc69905be 0x18ee2bd8e5d1dfa 0x10ec2d384ed19d1 0x272c4d187e10dde)))) (q (q (q (w 0x1a043ef87a50faa 0x23b231dc57b0c76 0xd5c3378f55108e 0x217434087d51346) (w 0x46c0ea809717fe 0x21742ce86af0416 0x20fc5758524908f 0x20644b983cd108e)) (q (w 0x13b4277898d10ba 0x1f7c3d285a70d5e 0x52474380490c76 0x1f544d186830b3a) (w 0x3782024c57b0d02 0x1f7c3d280490af6 0x12674385f50d02 0x110430682230b95))) (q (q (w 0x1d45b8865504f6 0x1ac43ad463b861a 0x230435188d2908f 0x2be633788e695d7) (w 0xb6c45f898d1979 0x5bc41787d51346 0x272c0248c091eb2 0x6dc0b7882f0faa)) (q (w 0x1a043ef87a51be6 0x155c2d142db8af6 0xcfc7394b718ae6 0xae64668a070572) (w 0x2ac418086031859 0x14844c684710572 0x268c3f0871709c2 0x52420286af05b6))))) (q (q (q (q (w 0x1243ea89cb0b3a 0x1f7c3d285a709be 0x1aba16dc57b0d02 0x16740a482db0c92) (w 0x209a16dc049080a 0x272c6048f591eae 0x10ec3ef87a51bc2 0xb6c34087d51346)) (q (w 0x177a238c57b0092 0x2334301c5f904c6 0x15146c0898d0ee6 0x114c586859d0a3a) (w 0x148c2908629025e 0x1e4c43388bf1bae 0x212419c83690682 0x1a0c467882711a6))) (q (q (w 0x10ec4e5804900be 0x253438f4ab19346 0x37842d3805f0d06 0x268c21d87df0f4a) (w 0x1a043ea89cb1812 0x20ac30187a6929b 0x2b046c088390c52 0x207c4c68dd7140e)) (q (w 0x1efa301c9cb1346 0x1f7c3d2843b1bc2 0x1f544d189cb1812 0x14742a286030d02) (w 0x253429084530b3a 0x268c3ef87a50b46 0x2ac435786810faa 0xb6c202859d0292)))) (q (q (q (w 0x168c3ea8de108e2 0x1f7c3d285a70092 0xb6e2bd8e5d0d02 0x3c1221dc3211485) (w 0x349a1b1c86706c6 0x33c52b8079047e 0xc8431f84fb117e 0x2a0c641867b016e)) (q (w 0xe641608543177a 0x7e430b85c51c7a 0x13bc40186170d26 0x333c1b18dc90b4e) (w 0x12416d84390bc2 0xae21b1c2db0bea 0x137c237852114d6 0x6dc0248dc90b4e))) (q (q (w 0x17841b18ccf0b9e 0x6c416d85f505b6 0x504782404985b6 0x209c3678ccf1386) (w 0xb6c2fa804905b6 0x1242fa8b088093 0x347a024c51d05b6 0xae60248dc51cba)) (q (w 0x41216dc3f30d3d 0x2f84795436386fa 0x23b450f83628873 0xf8475d43639166) (w 0x1c941f0cddb1e56 0x31e43518d6488e3 0x137c2ff861718a6 0x150e3ef87a50b4e)))))) (q (q (q (q (q (w 0x39742a182b91235 0x191a15cc6810092 0x21458988b90172 0xccc146866303f2) (w 0x26ec3378869100a 0x16742ff861718a6 0xd8a146c4050d02 0x2140fc88b90cde)) (q (w 0xae4146881910fa 0x397426f84ef139e 0x1e94024805f0b4e 0x3d32146c6810fbe) (w 0x1f544d1898d0cde 0xa340248c530d02 0x263433d89728573 0x1f544d18e5d120a))) (q (q (w 0xa3614682b90d02 0xae621583db17b1 0x346a1b1c6a31375 0x150e48288ed143e) (w 0x130a060c1430181 0x376a261c6050c0e 0x7c22446039e56 0x1a0200fc47f08f2)) (q (w 0xdf41a846cf994a 0xa362bd828c8f7f 0x1c7a40ccc8f08e1 0x1b0245cc64d094e) (w 0x16a24a6c0fb01da 0x1f243ef87a51172 0x1a8c30f48b98fba 0x7fc19782b88c3f)))) (q (q (q (w 0xf1c4ed861f0ff2 0x20843d2866f1052 0x1a044e787d50fbe 0x2094416804904da) (w 0x1f5215cc28d0af6 0xae40a08681138a 0x20e42fd851e8573 0x384434f85210baa)) (q (w 0x268c024857b07ca 0xae434087d51396 0x1f544d18341051a 0x1844d242b98d02) (w 0x17fc73084670882 0x19bc414836f046a 0x20fc15c882b0092 0x19ec41c451f851a))) (q (q (w 0xae4415851f0a43 0x285c290451f851a 0xae4146882b0a3e 0x144436c451f8af6) (w 0x14861b78a3c8a23 0xa34292860915f1 0x39c46e6461f8af6 0x18262bd86088ff3)) (q (w 0x1bbc19c8b7119b5 0x169c3ea89a30fc2 0x1a043ef87a51bc2 0x21340938f488673) (w 0x187c146851d0672 0x15ec28f82b91202 0x19ec19c8858851b 0x1a043ea89cb1812))))) (q (q (q (q (w 0xa3429086090a3e 0xa362bd80490c3e 0x182414688f51015 0x20e215cc5e9051b) (w 0x273c43c43398a4a 0x292c50e451f91fe 0x36fc28f86a30bc2 0xcc43518ed51c42)) (q (w 0xdfc14685e10a3a 0xae468f80490672 0xce663c828d0bde 0x10414683631371) (w 0xce663c833902de 0x2a2a28fc5ef1209 0x1fc42d38a6908de 0x15ec5fc8a070f3a))) (q (q (w 0x178433788d911ce 0xce615c8339051a 0x12215cc2b915f1 0x1a8c50e446f98a6) (w 0xce2410c3c70c3f 0x1fa43ea446f88de 0x246c4598e8291eb 0x1244d2cd8d0bde)) (q (w 0x26e62378339051a 0x119a4e1cd8d0519 0x20fc1be8d0b1d7a 0x273e2f085ef138b) (w 0x17840248f291156 0x11bc4dc851f051a 0xae2146c28d0672 0x1712024c04918a6)))) (q (q (q (w 0x17a447342b99a32 0xa3433d80488673 0x126146867b1386 0x260a146c3e5054d) (w 0x232c07988fd066e 0x11be02489630292 0x11ba4dcc4591575 0x3922237c6171962)) (q (w 0x1d1427a84490612 0x127438d87750f06 0x16142c1847d08fe 0x1e0e0248f2089eb) (w 0x11042e08ee10cc5 0xdac28c82e305da 0xd3c30b8e711506 0x4844988e01158a))) (q (q (w 0x1f544e588a506e2 0x260c34087df1336 0x2e5a171c0490292 0x110428d82ed81d2) (w 0x20dc2a2807708fa 0x2f244cd887705c6 0x1a0422c87d50fbe 0x5244c188cb0a3a)) (q (w 0x1b2a171c7830092 0x5f41538411178a 0x1a043f086ef0eae 0x270e35e8f2a8d97) (w 0x1244b180f305c5 0x2632079ccb308de 0x380c56d42e389ea 0x3a45cb883688df)))))))) (q (q (q (q (q (q (q (w 0xf1c2378e810f5e 0x1a0c489862b0f06 0x11be02484591196 0x25a423784050d5d) (w 0x6c402489630292 0x18ac6d3446f81e6 0x9f6315827c89eb 0x370c3d7c6810faa)) (q (w 0x1ebc48d49db8362 0x2be40d889db140f 0x24524edc46f01e6 0x359c2374a07940e) (w 0x8042dc49db93b6 0x6c44ed8a069497 0x4ec67749db81e6 0x1eac27a88d2940f))) (q (q (w 0x17c17188ec9563 0xadc20842e388b2 0x35cc6eb84a10f72 0xc2c31584c51e12) (w 0x1d8671987609577 0x2c3649d817b0892 0x347c09083711d51 0x241443e883f0a7e)) (q (w 0x2c34615885c9627 0x3044220849d05c6 0x17c58980771372 0x1c5c37784590092) (w 0x1f7c4cd89a30fc2 0x39145e48c27102e 0x1f543ee87c91562 0x309c55d81b10d02)))) (q (q (q (w 0x1d5c4e587c91562 0x1a043f087d50fba 0x11bc07981b10d06 0x2e7c57c82e393b6) (w 0x11be23782e31072 0x2ac66da8cb71c7d 0xf9c1b58dd9179d 0x23fc20783db07be)) (q (w 0xe1c47382251ac6 0xc2c4b7892d080a 0x3caa1c3c8cd02de 0x3cd451d8abb978a) (w 0x21645868b970822 0x2ac427483871872 0x2ca413d823f0446 0x266c3e4846f00ee))) (q (q (w 0x1d0c37787171346 0x1f543ef87dd0eae 0x25cc18586810fc2 0xb8c466892d12de) (w 0x17c0d8860113b6 0x350c32940f381e6 0x18ac3ee87c91cb2 0x335444442e38d02)) (q (w 0xf943708d28870f 0x272c3f087430282 0x454082446f8faa 0x373474687c1147e) (w 0x1b86452836f1316 0x229437084011d25 0x5dc5e286028dc3 0x8b43fc877c93b7))))) (q (q (q (q (w 0xe646898dff022a 0x21f41b7898b054e 0x2ac6459890511da 0x2c3667783590bb9) (w 0x3d52589c9831375 0x2f3e459891b183e 0x2f3c31587ab1619 0x1240798b1308b2)) (q (w 0x1efa586c9a306ae 0x239411a87bf8242 0x124079866f106e 0x2c4c5868d529627) (w 0x39f448d4b0d8bd2 0x1a6a5e7c8b311da 0x2f3c3158b0d1442 0x17a43378b131966))) (q (q (w 0x225446d4a2181e6 0x39bc6ad81fd13fa 0x2f3c50b8a210ae2 0x14fc659866f04da) (w 0x3a9a44ac0f31626 0x23b450f8f5506fa 0xd5c6d9812f136e 0x1f544d189cb07ca)) (q (w 0x1ebc2a149fd8d02 0x17c29f889513fa 0x2c4c65985e90cde 0x1ebc41f454381e6) (w 0x17a45898cb30a86 0x36bc11f8e848a87 0x1f8422c86ef0d92 0x191469680e90d02)))) (q (q (q (w 0x222c1e383791732 0x244c33788e5046a 0x1ebe02488a50d06 0x1b8643b86e111f9) (w 0x19bc472836908de 0x17a402487af0d02 0x285c6828b948f5f 0xe1c6b388ed11b2)) (q (w 0xf44681886c912b 0x39941b78587022a 0x23cc50b8d1b1316 0x2254448891b11b6) (w 0x1ebc6598459169a 0x363407985430cde 0x3cc2a187af1966 0x4546e6877c87a3))) (q (q (w 0xf6c4c5836f1a36 0x2ac4482887d11da 0x19bc1b4846f04fa 0x1ebc65986810faa) (w 0x36342a183d101e6 0x3cc2a187af1966 0x19bc5cf88e687a3 0x1241e889631072)) (q (w 0x8b43fc879a88df 0x2a0c0828dff022a 0x23fc4c5836f1d2a 0x416454812f0282) (w 0xf444b18d6715f1 0x3a444ed45438092 0x19468d88ff07ca 0x24b40bb817b01d2)))))) (q (q (q (q (q (w 0x358447f47af92de 0x4143d788590a42 0xda443c866f11ce 0x1d5c3a186ef1396) (w 0x245434087e10faa 0x11bc65989730a86 0x1241e8896301e6 0x3cc6598d8c81e7)) (q (w 0x3ce02483d112c6 0xa9a082c30d092d 0x2a0a1e8c3df073a 0x3642237c68b1a6e) (w 0x4fc0bd449787ca 0x2bbc35e45218d96 0x1bbc2904543978a 0x3c12290c6810fc2))) (q (q (w 0x1b2e07486ef136a 0x22323d7ccd51121 0xd1414b47f98cf6 0x4d42a1487d8526) (w 0x1c82446c1771e56 0x202c48088958a86 0x4d41d482ff0cf6 0xf44153840f027e)) (q (w 0x1f84377875702ee 0x170c1a943d18d02 0x2d9470b492d8d26 0x1243c189130a3a) (w 0x1bbc7858f3c92df 0x48441b8d150fc2 0x260c4b4896f01d2 0x1e0c465814901e6)))) (q (q (q (w 0x3544067496f8092 0x2a0c23780b709be 0xc2440981f90d26 0x11be46588a505ee) (w 0x204e120806f1385 0x11bc13a827b0812 0x88c2208bbd1476 0x171c2e288771b06)) (q (w 0x185c6e583e51b76 0x259449480f30bf2 0x1d0c3ab87830292 0x1f544d187e10e2e) (w 0x17d434087df1336 0x1abc0db80491196 0x11be4b784050292 0x1abc0248ae910ad))) (q (q (w 0x3cf44b7840508de 0x12407981490f06 0x9d4409827a8293 0x5ea237c5f5166e) (w 0x12441b88138282 0x52441b80771e7a 0x1a043f086ef01e6 0x52602488cb0bea)) (q (w 0x3cc4898e831e41 0x1f0243bc049114a 0xdf4685846700fa 0xda424b86e088cf) (w 0x119c41b86810faa 0x1e0c62989690bde 0x5242fd8f2910ee 0x1a0a4c0f30092))))) (q (q (q (q (w 0x3032003c0f30092 0x17d4024c0770282 0x1a441e388c1105a 0x119e0a48007173e) (w 0x230441681b10091 0x2e7c23386a50d42 0x23ca233c149000e 0x1a441e386e18cf6)) (q (w 0x1e0e003846701e6 0x1b8241bc44f0b95 0x3cc0a487830d4a 0x6c4146446788ce) (w 0x5241cc8cb308ce 0xd5c1c2834f0dc3 0x119c2028007173e 0x2e7c79947838292))) (q (q (w 0x21de0798149000e 0xf4c1cc85211099 0x21dc03b867b000e 0x1f247828c27102e) (w 0x32cc0d886810fba 0x524233878301e6 0x20de11d88368a43 0x3ca43bcf3301e5)) (q (w 0xc2c78949299e0a 0x24a443b807704f6 0x88c34087e10e2e 0x148448583530362) (w 0x119c0038b9f0f06 0x209a290c0f30292 0x6c434087e10d96 0x11bc111834c8d97)))) (q (q (q (w 0x207c41f803d0616 0x1b2c78588170f4e 0x1bbc38b87c91b06 0x1f843ee87570e86) (w 0x242c0d8868107ca 0xd5c40583850dc2 0x45407480f3173e 0x1c29081270252)) (q (w 0x119e0a48467080a 0x3cc4948b971e65 0x2e7c290846701d2 0x39ea233c149000e) (w 0x2dc43e80d300c2 0x351440483190402 0xf4c541801d177a 0x372c4368441077e))) (q (q (w 0x1f7c37789a31336 0x50468a87e10faa 0x365468d892d11e6 0x1ebc6b38e550bf6) (w 0x23cc79b8d1488df 0x20b423780e90cf6 0x359c659891b134a 0x5242338007173e)) (q (w 0x273c146446f81e6 0x1d3420545218732 0xe6429083e5092e 0x2f1409f8c8c8a43) (w 0x1d5c3778c951e4e 0x24044828d150fc2 0x74290882b109a 0x36541cc83bf07a6))))))) (q (q (q (q (q (q (w 0x7640582350bf6 0x11bc5cf8d1b125a 0x1c72a81491966 0x3cc23385fb1e52) (w 0x7633d801c8a43 0xa9c1d4839d0bf9 0x1f743a187c91d46 0x207c34083e50fc2)) (q (w 0x9b441d89cf138a 0x17f40a08eb88bfb 0x17f607485fb0b9e 0x1d5c377888d1929) (w 0x34541e887e107ce 0x213448089050bde 0x399440585fd1056 0x10f401e825b003a))) (q (q (w 0x14840748115024e 0x183472a8f291966 0x2e7c2fd82350b8e 0x3cc0a48467000e) (w 0x28243fc401d88de 0x11bc00e8eeb104a 0x5242338007173e 0x1a8c48e400781e6)) (q (w 0x3ce35d8726803b 0x117c4cc41498626 0x288a031c13f00c6 0x97c36c43d187be) (w 0x117e1f28ede84bf 0x130a233c20d0b71 0x2562237c97909da 0x316a261c9010cfa)))) (q (q (q (w 0x14861fd81ed192e 0x37b22fecd191ba1 0xcb415546cb8be6 0x1d2e1f1874a8dc3) (w 0x2d045c983b718d1 0xba43b4478396ea 0xe4c0e381ae8ed3 0x1422072c1df01ca)) (q (w 0x71e24584911376 0x16ca0efccb30a11 0x71e2db8201038e 0x1fe6245849103bd) (w 0x6bc29b800d08d5 0x396348839301ca 0x122c248821303bd 0x35b20d7c5b70b66))) (q (q (w 0x3920efc5b71ab2 0x71c2db84910cf2 0x257c072c1df1ada 0x24420efc66d00be) (w 0x26f240bc90f000e 0x14544718551077e 0xda44a2481f800e 0x1a4440f88731066)) (q (w 0x6bc3fc8217102e 0x3942db85b3038e 0x26f2072c66f03be 0x254428a85510726) (w 0x71c2db80e50d22 0x4dc36040e583be 0x28fa0d7c4850262 0x32cc4ae41c786e6))))) (q (q (q (q (w 0xda60038d8483bf 0x23e23fcc3e9054d 0xbc4201481f8cfa 0x2dc4978d5c85e3) (w 0x238402f88e28807 0x238c337895e9077 0x19bc41d48779452 0x19f443b487d800e)) (q (w 0x1e2447748778d4a 0x217c43f85871082 0x85410186a51452 0x28a443b887d10ee) (w 0x1dda446c6a50cfa 0x2542480c00700be 0xbdc5c0492980be 0x2d2c219881b130a))) (q (q (w 0x25d403b83f5115e 0x592496c6a5116e 0x1424201896f960e 0x161c2dc887f09be) (w 0x17b44c28a170ae2 0x22dc4ba89bb00ee 0x122c248892d0826 0x1a441e583bb111a)) (q (w 0x1a94514816f0a4a 0x231446a440390ee 0x100c496c6a5116e 0x32cc2034403911a) (w 0x101e352884112a2 0x21f443b805f0806 0x1a9433e8a2910ee 0x23ba201c6a51a56)))) (q (q (q (w 0x24a243ec8e1000e 0x10ba43ec87d0cde 0xdb41e3823907ea 0x13444b7488d97fa) (w 0x161c2dc887f09be 0x261450b80770ae2 0xfd42038eb112ea 0x1a4434683cb196a)) (q (w 0x1c695892d1376 0x100c446852510fa 0x22da446c6a5118a 0x2662494c89d000e) (w 0x14944ba807308b2 0x161c00388411ace 0x2794420881b0276 0x85c202859d000e))) (q (q (w 0xda2496c929111a 0xda649689511b52 0x41243ec92d10f9 0x1bac4a485e70e26) (w 0x28740b9867b129e 0x2ff41e380e90446 0x231c038887d17e6 0x21cc407813b06d2)) (q (w 0x80c10b892d1066 0x1c63528929111a 0x21da1b4c67d12bd 0x19b449f407180e2) (w 0x21f6336884090ef 0x223602f866d12bd 0x322038c67d00e2 0x1f6c45041bb8376)))))) (q (q (q (q (q (w 0x228402f889c9253 0x2e340af859a925b 0x14245b78a531e06 0x1a942db8a9f0b7a) (w 0x22bc76082150806 0x20ea201c07106ea 0xf1c41d86751e8e 0x14f419d83f9085e)) (q (w 0x3b0446288af0806 0x1c410a83750d4a 0xcec3ed892c8677 0x100c00389288677) (w 0xcec285853f080e 0x241a038c07102de 0x10f46e8433b8cda 0x348400880150932))) (q (q (w 0x1422201c4ff1b6e 0x100c0bf8cb31a1e 0x37e42db8a9f0b16 0x14f410a86a51e0e) (w 0x1f2a0bfc6a51452 0x162c07244078cde 0x1f6e3368d8481cb 0x22be2bf86310d3d)) (q (w 0x1bbc07e8d8702f9 0x3f63cf89f90f52 0x5da3ecc5e50fb1 0x34e2462c17b0036) (w 0x19cc4c4492987ca 0xf2e1e589dc925b 0x2bca4b7c3bb1a21 0x49c67649798476)))) (q (q (q (w 0x26f6168835a934b 0x1df43bd8c530ee5 0x345433587cb0bea 0x1dfa4e1c66f0d02) (w 0x1dea4e2c00719da 0x19b43bb49cf8cd6 0x23ec02f88f893b7 0x2826278863a93fb)) (q (w 0x185639187bb0c29 0x36723ddc1b50815 0x2240c74a21874a 0x28ee2778a789453) (w 0x5da51fc5831319 0x251a558c0f70542 0xd3a574c05f000e 0xa3a577c379157a))) (q (q (w 0x20ea57cc3791c5e 0x303241dc8e3000e 0xcc476a48e380ee 0x2c36315879a960f) (w 0x22ea589c6171c79 0x2d964808b4b8cd6 0x1e642c44b6f9142 0x4c0078b648b13)) (q (w 0x87c2e347998012 0x1e663cc88b696cb 0x22223dfc21f0f7d 0x1dfc3bb866f10de) (w 0x2dd600780090026 0x2e0610f86170b95 0x22dc3cc866d16e9 0x11742ee4799904a))))) (q (q (q (q (w 0xa246774825849a 0x31aa5bac9cb136e 0x37b25cac889078e 0x87c5af4b999c3a) (w 0x2f3e63188ea96bf 0xc1c25388ad112e 0x13b434b8ded0c9a 0x1f743e48c6d1cba)) (q (w 0x2449f85ef0d02 0x288a5ecc00f0026 0x39a42b0868717a2 0x152c15388ad112e) (w 0xbfc18387dd0f92 0x1a043f08757081e 0x5dc5b0817c97a3 0xd4c6ff80e91896))) (q (q (w 0x1dd472f8f2b1112 0x87c00780090e4a 0xe643cc88ad112e 0x19342208b5e97f3) (w 0x131e27684c7107a 0x156c45c86791619 0x1dfc2638bf90ac6 0x22145e888bb1202)) (q (w 0x1f24207830b05fe 0x152c3ab86ef1336 0x31b43f087df0fba 0x17bc15386811cba) (w 0x225c00780090026 0x1dfa263c4ed115a 0x131c45b455b8cf2 0x19ac49f44c797b2)))) (q (q (q (w 0x3ce07983109173 0x22da586ce5d116d 0x15ec2ad4b4b9696 0x3c0098009161a) (w 0x18043378386961b 0x1f24547860d16ca 0x13b432486810fba 0x17945a584c71122)) (q (w 0x4c586879b0c56 0xe1e45b800f0012 0x21da263c3eb0d35 0x2c3600780090026) (w 0xdec5ca4b5f913a 0x3b9424c4b659112 0x2d0a5cac0e50b1e 0xfc453d4b438406))) (q (q (w 0x4b429c82e294f7 0x87c616839906a6 0x24043bf8387114a 0x24fc2f1879902de) (w 0xb8e00780130012 0x34645ca84f90b65 0x4b429c8dd101ca 0x87c004801306a6)) (q (w 0xd1c5cd8290972b 0x88410f8dd1138a 0x2449f89010efe 0x1e524e2c00f0026) (w 0xd44153836f07ca 0x2e541cc89c5025a 0xc3c18587d1110a 0x87c2f182e305ee))))))))) (q (q (q (q (q (q (q (q (w 0x24043bf8387114a 0x3c3cc893f02de 0x156a096c0090026 0x4c004893f1202) (w 0x19e445442e3801e 0x24fc480877f025a 0x4b600780130012 0x1dcc1a982ed0f4d)) (q (w 0x22443d78b3b16ca 0xcfc151821f025a 0x4c004893f0d06 0x216c205412d801e) (w 0x1b41f281330d7a 0xdbc0be8795007e 0x1f8444287570dde 0x17bc4e18b970ec6))) (q (q (w 0x2449f88ad112e 0xd4c074800f0026 0x1e6419f821f18d6 0x229409686a50ef2) (w 0x4c0078017070e 0xa343ca421f8012 0x24480877f0cfa 0x178c1cc800f0026)) (q (w 0x1de410f82e30f36 0xe1c452812d0d4a 0x24009800f127e 0x162c2db412d9696) (w 0xa8e1878410843f 0xe1c45289a516bd 0x2449f8b6f025a 0x24fc203800f0026)))) (q (q (q (w 0x4b60098009001e 0x1e6a1c3c1691329 0x156e4db84078cf2 0x1dda3d7c8b90ef5) (w 0x216e29d87d190ee 0xd7243bce510f35 0x178c340473d8e7a 0x225e49f86790f36)) (q (w 0x225c3ea89cb0ab5 0x14e44ed489787ca 0x19f43ca48a59bde 0x1dda44bc8971153) (w 0xfc43ca48ad9ba2 0x57e28e815f10e2 0x24fc3cd85e31cb5 0x14da4e1c5710cf2))) (q (q (w 0x10fc0af89c310b6 0x3b2c188415f825a 0x18043948be504da 0xacc2e286d10e46) (w 0x13b46f6864d0c1a 0x10f421b87710c92 0x1f7c3d2862b025a 0x178c34087dd0f92)) (q (w 0x216e2bf893f0f36 0x19f43ca83eb07de 0xc424e1c8970cf2 0x1ca4608847f00e6) (w 0xacc6bf86d10982 0xfac32689f5094e 0x1f7c4cd862b07de 0x178c34087dd0f92))))) (q (q (q (q (w 0x138c2c443118a96 0xfc42a5831109d2 0x123c4e188a48623 0x24fc0968489092a) (w 0x5e423685d6894f 0x289c73b446d8a1e 0x3a407f80f90f96 0x1224247849508da)) (q (w 0x1bbc4fc87ab115a 0x1f546f783110ee6 0x216c0c887e10fae 0x10f421b87711a2a) (w 0x123c44b8bc70a3a 0xfbc1f58489092a 0x24fc2f1815f0f4e 0x219433c879b0c56))) (q (q (w 0x4bc33e879507e2 0x4b421f84a70a6e 0x19e443b40f98ae2 0x178c34087d501f2) (w 0x3e649f86790f36 0x1a720afc5390a2d 0x3e42ad41919002 0x24fc2f1840681f3)) (q (w 0x1f544e580f88623 0x3e6188893f0d02 0xb242e582c113ed 0xc4629f851a8593) (w 0x24fc203c901139d 0x123c24480f91876 0x5f207cc12d092a 0x262221fc17b1bbe)))) (q (q (q (w 0x129e02f846d8ce2 0x17cc4c2451792a2 0xdbc12c828e8ab7 0x1dce33588428e53) (w 0x37f235ac0ed0d69 0x15e439240ff81fe 0x216e56c827a8faf 0x21de27385610b51)) (q (w 0x33a44bc07718cd 0x1462452c0d709a2 0x138457f48ad8896 0x3c340bd49018af2) (w 0x315a4e1c065049a 0x1140bd49c580ee 0x1844344404580ca 0x17d472743b18762))) (q (q (w 0x27de0f88e788c23 0x73e0e783d703a9 0x34621ebc49d0891 0x113c7214a278b2a) (w 0xc4608d831095b3 0x154257fc1150a29 0x4ac28a858b01c6 0x38e29c85151a02)) (q (w 0x2945de84b50b99 0x159450785149697 0x112c28d4a0f8a16 0x5740a987ca96bf) (w 0x2e5654a85a496df 0x26da5abcb570c9d 0x16a43ce8b9b9396 0x2f1e6188646977b)))))) (q (q (q (q (q (w 0x2b4e2778ad31e29 0x35ca095c0050255 0x17b4476885109da 0x11421f4bd191ce) (w 0x38fc0be8b270a1a 0x17cc46e882900ee 0x1bbc45e830b09da 0x1f1c53987cf0e2e)) (q (w 0xc2c3158bd1199a 0x239c2f6864909da 0x19f446c450d917a 0x143628688da8f9f) (w 0x26ea5e8c30f19d5 0x19ac4784bd98d4e 0x2adc3b685dc97f3 0x1574683476d8bda))) (q (q (w 0x2aae5558aa497ff 0x300e13b83590d39 0x1a6a513c597144d 0x69c6e04c0999c6) (w 0x20ee41d8bf8983f 0x30b618f8a531439 0xce261cc1a50399 0x186468643398cf2)) (q (w 0x264c2d44c3b9a32 0x312e2c08e5c9327 0x288a62bc66b13a5 0x2b8446d4c6797c2) (w 0x1a4c4dd86a30732 0x1e942d18a0f11e2 0x1a043f087df0eae 0xce47338692941f)))) (q (q (q (w 0x19f446c83e517f2 0x236c1b18bf898d7 0x315e3248c5718d6 0x31ae03680650d6d) (w 0x5f263cc6cf0b51 0x8603480c50042 0x1692062c745003d 0x165c6e045a589e6)) (q (w 0x1a8c6164c958b2a 0x7fc05b8caa985b 0x16042d34c97863a 0x32c63518f3a994b) (w 0x284c0f681a51461 0xb7c34e4a3183e2 0x1204021846085bf 0x7cc1c34cb588f2))) (q (q (w 0x15fc27085a0870f 0x32f616380a4996f 0x35e266ac3f111b1 0x1adc3844cdb87e2) (w 0xfb449b8c6699c7 0xa9c3ea82b11396 0x16041f48a650d02 0x1a8c4e9866487db)) (q (w 0x19ac34f88f10c52 0x1f544e588ed09be 0x19ac3c94c678d02 0x3a3c06d86c101ea) (w 0x33a6242817d02f6 0x22f412c83731d15 0x2364674806100ee 0x23a446e8c6707e2))))) (q (q (q (q (w 0x1f84377803d11da 0x1a8c6ba4ceb8d02 0x212c47883db0416 0x33ac2ab8555126e) (w 0x222434087d51396 0xfb446d83350b02 0x23b446e88e909c2 0x37842d1833909da)) (q (w 0x32942c08ca7100a 0x159465888f099d7 0x47c0174cb19112 0x47c29d8a58805f) (w 0x274c5074a5996de 0x21a43358e5d11da 0x15c42c58c9511ca 0x144c68c844b0672))) (q (q (w 0x315c42849d38a76 0x19e447383390bae 0x214629b84531c06 0xce452c853b13a6) (w 0x296419c885093a7 0xfc45fd48518a76 0x21442b8859710d2 0xce44e9867d11b2)) (q (w 0x274e08d8a4890a3 0x3ce2428c85111dd 0x16044f74a0f824a 0x29662c085a29493) (w 0x37025b7c6a71da1 0x14dc2318bfb951a 0x33ac4348c9502ce 0x1e9452d8515141e)))) (q (q (q (w 0x214441486810fbe 0x4aa62bc8ef0672 0x24d43ba400d801a 0x12e46f9806d0257) (w 0x12e647488dd1b82 0x12e428982650aa1 0x222429b867d11b2 0x1f7c3d28bb514b6)) (q (w 0x1a043f086ef02fa 0x20a44258763025e 0x3447780e90672 0x996428851518ae) (w 0x21a4098806d19c5 0xfc1328571192a 0x315c425876302fa 0x1f843ef86ef0f4a))) (q (q (w 0x20a447488dd0d02 0x3a4477833910a2 0x3702132ca5b0a2a 0x1f3a25cc58b0b1e) (w 0x21444148c578272 0xce44148ce38ec6 0x340e42880e911de 0x3a442887631051)) (q (w 0x80458e4d058672 0x14dc0be8073100a 0x1f843778d05025e 0x20a468188690d02) (w 0x3a4477833910a2 0x239425c85151b82 0x6dc0718a5b04ca 0x38e13288e510a2))))))) (q (q (q (q (q (q (w 0x20a47778ce310d1 0x26da58ec33910a2 0x59c476886907e2 0x114c40285370a06) (w 0x266c240847900e6 0x1a043ea87df1396 0x23642208b1d09be 0x19e433e851311ce)) (q (w 0x12e4071884b141e 0x3a452d826511ca 0x20a447783390a2a 0x39b40f340e390a2) (w 0x59c0588a2b1cea 0xff40f6426583e6 0xa3446d83b9016e 0x222428c87d30732))) (q (q (w 0x236407188ef0672 0x12e650781f30cfa 0x20a425c812f02ed 0x1a043f086ef10a2) (w 0x222413288ef0672 0x1e94652886904cb 0x12040308c1d100a 0x38fc45e847908a6)) (q (w 0x239434087df1336 0x20a447783390a72 0x4aa515c0e310a2 0x2ed43b18df31916) (w 0x19f446c8a2b1096 0x23a446e848100da 0x1a043ef87a51336 0x23bc42888290672)))) (q (q (q (w 0x4ae071853911ca 0x319403687450891 0x23746f9817d0b4e 0x1f84377850b11d2) (w 0xce434087df0f4a 0x239447788511052 0x28ae09580e30a72 0x79a095c8df0255)) (q (w 0x59c0588463183e 0x7cc0958a0f04ca 0x21a40308073100a 0x1a043ef87a5194a) (w 0x23bc42888290672 0x212c071853911ca 0x1f84377817d1456 0x214441483390d02))) (q (q (w 0x2e5c45e412b91de 0x23bc42888290256 0x277404a8c308257 0x13740d282f118d2) (w 0x14cc29781e703da 0x14be05c81f30cfa 0x14ba370cc830dc1 0x137c5fd80e31112)) (q (w 0x13bc40284ed11da 0x38c29c88e50256 0x1b449a87ce941f 0x2ed43b1817d0eea) (w 0x23a446e8a0f1096 0x1f8437788511052 0xce434087df0f4a 0x4ac27084e711de))))) (q (q (q (q (w 0x4ae071853911ca 0x283e4348c570ec5 0xce442888290256 0x14cc071412b91de) (w 0x1a0477387e08a67 0x7a405c8c1e9457 0x3b8c1534a5b83da 0xfec1c388db012a)) (q (w 0x296c1ed8baf11b2 0x1b7442587431112 0x5ec032850b11ba 0x14cc6a28805118a) (w 0x1a043f086ef01d2 0x214441488ef0672 0x29c72043fb8256 0x32940ec87cb09be))) (q (q (w 0xfec434858119d6 0x1843ef87a50dfe 0x1b7406e80d91096 0x5ec032850b11ba) (w 0x1bbc6a28805118a 0x14e447286810fc2 0x20a407188ef0672 0x2d4a053c12b10a2)) (q (w 0x21a446d858107d2 0x1b7405381f30416 0x1bfc28588dd1096 0x20140bd8065118a) (w 0x1a043f086ef1a8a 0xce429c88e50256 0x214441480e311de 0x3766328708814f)))) (q (q (q (w 0x29c0758df30d6e 0x2374462817b00ca 0x1bbc428882911d2 0x1a043ef87a50fc2) (w 0xce429c88e50256 0x11f2053c0e311de 0x11c105c47f07ae 0x237463287450d6e)) (q (w 0x395c06d850b11d2 0x214441480a702e2 0x1a043ef899b0f4a 0xce429c88e50256) (w 0x303a1ebc0e311de 0x237438486b7008e 0x14e4472833911d2 0x3d41eb80e311de))) (q (q (w 0x29c0b880db01d2 0x266c3d288511052 0xce409586810fbe 0x11c21f43d791de) (w 0xfee2778c1d08fe 0x13841ed89370ee9 0x11fc36d81f314b6 0x4dc023810910d2)) (q (w 0x5c447488dd0002 0x2fea000c84b01b6 0x236409c88690a5e 0x248c26f88ed0cfa) (w 0x2014000843f0902 0x395c1eb884b07f6 0x1e9429980a702e2 0x1f7c37789cb1336)))))) (q (q (q (q (q (w 0x4ac34087e10faa 0x20a4285888911ba 0x14e4472833910a2 0x22b2000c0e311de) (w 0x20a2053c00101d2 0x23bc19c885116ee 0x23746328c6b0213 0x2394428882911d2)) (q (w 0x424d80e30a72 0x23bc19c86ce8257 0x4ac635870907af 0x239408488e911ba) (w 0x214441480e30a72 0x4cc3e7412b814e 0x2144414812b0ec6 0x4ae05388ef0672))) (q (q (w 0x20a443486cf19d5 0x14e4472833910a2 0x14321fdc0e311de 0x694476892f1db2) (w 0x3d4406781e70a02 0x15c02983fb03e6 0x2224298867908d6 0x38c29c88e510a2)) (q (w 0x4ac4258097090e 0x26dc47643fb8002 0x1b84069443f91ce 0x6941ed843f0a02) (w 0x59c05881e703da 0x79e0f980971112 0x18403b82651179 0x79c25c812f181a)))) (q (q (q (w 0x20a434087d51396 0x29c477833910a2 0xfec000812b1096 0x214450788288003) (w 0x29e05388ef0672 0x605386790001 0x1f7c4cd88df1839 0x1cc08480e90d02)) (q (w 0x21444148001100a 0x23bc29c88e50672 0x32c43c9400181c6 0xf6c1fc89370cd6) (w 0x319a053c8e911ba 0x13841f688db1cba 0x3d3a084c8dd11d2 0x2f4c09b8ce9176a))) (q (q (w 0x3cec0e388bd00ee 0x1f8437788890d46 0x23a41f688db014e 0x138472e88ed11ba) (w 0x272c6528a591bc2 0x2fe428586810faa 0x236c19a810919aa 0x397427088ed07da)) (q (w 0x23a446e8ca51bc2 0xf5c4148ca7100a 0xce400085710a5a 0x38c29c88e511de) (w 0x1c9421c40a790a2 0x299433582a70f26 0x1a043ea89cb126e 0xeac79587928213))))) (q (q (q (q (w 0x17fc15c412b8e4a 0x22f433588f10c3a 0x31240958411186a 0x16543f087570e4a) (w 0x302c27688ed0b2e 0xf9c34087d51396 0x325424d84e10212 0x42b880a710d2)) (q (w 0x23bc29c88e50672 0x2374474850b01c6 0x144425b410991b6 0x7cc04b861d1906) (w 0x2ed42aa884b11e2 0x1a8c640412b9112 0x2014095810917f2 0x23bc2b883d7194e))) (q (q (w 0x40538869192a 0x239427688ed09be 0x23942d180e30a72 0xf5c2b880e30a72) (w 0x15c41eb85a70002 0x38c29c88e50002 0x29e10685b48003 0x1452071c3e51a75)) (q (w 0xf9444141099bc6 0xcc25984508257 0x79e07d86b48067 0x384016804f0eed) (w 0x3860ac89de805b 0x8360ad81510eed 0x9961c882bb1e45 0xaee41a80f710a9)))) (q (q (q (w 0xce635d87b70c25 0x24e2268093096d 0xe462b784830ad5 0x19ac1ebc67112a1) (w 0xfee335895e87db 0x10f221cc2e31175 0x1df221fc5c915e6 0x10fc11d845181f2)) (q (w 0x17d46918e14887f 0x4b4459448380ee 0x12ce3358986825b 0x29fa25cc30b09c9) (w 0x254a286c07715ea 0x1c25945118cd6 0x14b611c8d968967 0xfd455e8239176d))) (q (q (w 0x14c6336894e8a5f 0x243a299c66d118d 0x48c228456b8cda 0xcc2e5456f8222) (w 0x20cc02f88348067 0x6c42ad88d48c27 0x2544253895e8ab7 0x254402f895e8d6b)) (q (w 0x11b623689508d9f 0x2c7a36dc67512a1 0x1a943a446dd8612 0x5f2370c203078e) (w 0x122c2cc474981ee 0x332c35b4777890e 0x5547ad46b79276 0x119e281846682ab)))))))) (q (q (q (q (q (q (w 0x168c2d385550451 0x26f402c42299bc2 0x4b202cc3e505aa 0x19b4253477d9702) (w 0x1ede583812c894f 0x3a0a0e3c3f9038d 0x81408b42e385c6 0x1f2e1008ef8822f)) (q (w 0x274a1fbc3f712dd 0xfe429747cf8a7e 0x61e11081868a5f 0x100a110c6a31a55) (w 0x181430a440389f2 0x20160928ad88c2b 0x13d2414c5ed1371 0x181419c44f58bca))) (q (q (w 0x18160f989948673 0x1e0a13ec5e504f9 0x115448047838d4e 0x21462f689c49097) (w 0x2b3a0b2c5e502c9 0x127c3c948698612 0x1e4e1f789bc893f 0x18ea444c13d1385)) (q (w 0x17a44bb463b8be6 0x22ce1d58ca0915b 0x1be245ec00b08a1 0x235a37cce55046a) (w 0xa7c5be48c58bea 0x236e2c08cda91b3 0x2fda46ec56b1239 0x2540e948e5823a)))) (q (q (q (w 0xee61fe89dd0772 0x23a61f28deb1aed 0x2522476c5910b6d 0x23fa480c05f000e) (w 0x185432648ff8cfa 0x2656635871c92df 0x26e64ab890112e9 0x6d61f481b515c1)) (q (w 0x19bc4a489a511cd 0x26e64ba89b90cda 0x231e46b8007118d 0x26f62b985790e3d) (w 0x1fba4e1c53f16b5 0x84c3fe47ef87ca 0x27161878e308ffb 0x4ae2f382470255))) (q (q (w 0xd86594873b06c1 0x82a39dc67912c1 0x179c5c14847908e 0x57e227815e93a7) (w 0xa42507c66f11e1 0xde411a888b0c8a 0x19bc11a88f094b7 0x23c611d88f0959f)) (q (w 0x23c4336893112a5 0x37ec02c48f1867e 0x2d242ca89611c8a 0x1d0c4c0864909f6) (w 0x256c18089a30fc2 0x29142b887d51396 0x102434f830b130e 0x28346c983db0ae2))))) (q (q (q (q (w 0x1d5c45d81c9012e 0x7e43ea89cb0fc2 0x2cda02cc0b70732 0x2dc02c80cf05ee) (w 0x1d5c45d8399157e 0x7e408c8ab30fc2 0xd1401d40599102 0x7e425581d500b2)) (q (w 0x9941a941c99102 0x2d2426681ed1462 0x2832255c1f91176 0x12ac0d381cd04ca) (w 0x22ec0c783810392 0x33c1ab840511ae 0x72644081f901a2 0x73608c811b0fb5))) (q (q (w 0x7260e681c90d01 0x283c45d8abf03a9 0x73644080b703f2 0x1b9437787a915c5) (w 0x24c60a88cd28957 0x2b141c988d90555 0x34ca46cc0e7144a 0x18fc4c349c39386)) (q (w 0x2e844d38e5d12ee 0x1341b582f51212 0x224440857d00a2 0x338459d8421082e) (w 0x235c2538953069e 0x8440ca89c312da 0xbd24d3c19303f6 0x17e413085df00ae)))) (q (q (q (w 0x39744c38dc700af 0x108420b8cbb12ee 0x14743bd834f1676 0x1d46f4818b118a) (w 0x269c46b8211103a 0x25b40fd88810afa 0x28c2e54a0f9386 0x62c227823b0076)) (q (w 0x254c68e89a70422 0x19a44c3403b894e 0x14642e085c31cba 0x1084248848b0a0e) (w 0xd441c981b3084a 0xec50780e7144a 0x8440fd88810afa 0x129c4a989c312da))) (q (q (w 0x32fc340403b9a3a 0x28e4628de90af6 0x11f40c5c4411dfd 0x25dc22c8cc50ece) (w 0x2314484867b0af6 0x254c01d818f00c2 0x34744e1896d094e 0x2dc3bb81ec8367)) (q (w 0x27444408c9713ba 0x2cec28e88bb09be 0x266c0c584808a0f 0x6cc28386810fbe) (w 0x1e43bd8a25158a 0x63c03080a300fe 0x270c4b688c50076 0x262468e84a712a6)))))) (q (q (q (q (w 0x129c67089528077 0x274449889088147 0xec0518ab31102 0x2c5c0dd8c788077) (w 0x37a43ab86d70612 0x1a0403c87e1103a 0x236446b88c50ef6 0x18445d88611a3a)) (q (w 0x395c4de40a3923e 0x26046f485a718f2 0x1f7c3d2899b1282 0x22020c5c8c50d02) (w 0x39c1cc81a30ff2 0x62c03c877b1532 0x247c030850b118a 0x28e74480a3036e))) (q (q (w 0x1a020c5cb3b176d 0x25b20d9c8c511ea 0x268401d41bb973e 0x158c3eb403b923e) (w 0x1e9463c85a70a96 0x288a283c6810fbe 0x141c17c84e116e2 0x31dc6f9840f073a)) (q (w 0x1f843ab840b1826 0x1f5e70a87df0f4a 0x72646281cd0391 0x146433f85c10919) (w 0x724048805906a6 0x34ec40e87d710c2 0xdc409089411302 0x6cc462818d030a)))) (q (q (w 0x25840b78903123e 0x38543f087570a76 0xdf446b81bb06f6 0x240c1f289e31312) (w 0x1661bd891f02de 0x7c455980a3031d 0x4840d9888111e2 0x101402c853b12c2)) (q (w 0x6164f189890376 0x63c28381f91bd1 0x2acc3ab80a318ee 0x385444087e111e2) (w 0x347446b88c50366 0x4844a0898110c2 0x101402c853b12c2 0x28e4f189890376)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,118211795648564),(1,51509329287318229683830175380585627652),(3,139102516093015),(5,119860593524869),(6,810733705035423879),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(14,1157564208629350464),(15,99143871166979902219583558),(16,84634842762101855451463685),(21,761166616981053492),(22,954846144130785364),(23,972894627769163909),(25,129756600500365),(27,127557577244821),(28,111225344837124888237309997),(29,623977397065944418289223131200),(32,9335092931777203462169),(34,153934245339143),(36,4464580488031405154329),(37,129659876868988179732037639),(43,72846562322396472862433415),(44,9298118381587217457276),(46,999917878961823879),(47,16979255381),(49,3800452665380647936007),(51,10920940892388331929607),(53,1261037035473543173),(56,139103321989303),(73,8707822583874506072197),(77,1720501509546713150),(81,623986161778150137898400751671),(83,8302034751047790207121),(85,389300641935207681905832873525591345864708),(96,14647106643980540108804),(98,119997989129284845159678022),(101,279808000370424893023302664236),(102,463922443028193327),(110,119696643127111071736283165),(112,65289927228437564365152392),(113,1441187618577784849),(114,9445872500154771898583),(119,15089945617330784911409),(121,262462633281657466569179332624),(124,80273342496881),(126,1589821251701121029),(127,3468379745757778141209),(129,1337626270846468134),(130,89464680084040120937947153),(131,25388475337673277540737030),(132,959348092544139288),(139,846763051877277829),(149,508963387104223273),(150,1966243),(164,277330607474187983474303238160),(165,13577312602189103489072),(166,210014103412795),(170,55616491376532992417734791),(175,1013428127953748101),(176,9297983259302731743356),(178,4169428079254102523912),(186,31435023104297871358459912),(191,1139534415212847257),(192,1139537711398125655),(194,5111694637287048669551813374517303),(195,77380587377133459179102368),(197,7121267470701176324220),(200,51681207705622),(206,9334881263145278742681),(207,3023177),(215,2150158270771006118226982751887364),(216,131952670613609),(218,51681409073183),(221,9298118379386314915936),(227,869295345141883030),(231,623979814880775734392358338700),(238,508966136084504593),(239,1139534415145074774),(243,14499438108649850052614),(245,226505905635415),(261,99143871166979901547937796),(262,7822243730107432730708),(268,421967749017621098016838501415330152333316),(269,20871757886),(270,1044951674132013220),(271,9445746396066469306528),(272,139104395731101),(276,7139717697535322645810782765695020),(277,732948758678933967724783665156),(286,810742502202318980),(295,10847144907794660253702),(296,3579091732647842619412),(303,5132046386645026491297529834143889),(306,105016045478050),(307,1072087508490764745174706987016),(308,1035923583082487942),(309,1035927981531652230),(313,194070312574998),(318,227056735281239),(320,3800466176181140906009),(324,828762947890700311),(326,544992733879042103),(333,14906410425567597305909),(334,307041168638452088749129302044),(336,154488296628246),(337,1441214007528095761),(339,544992733879058492),(340,7268863929742976516229),(341,102266259734690),(348,1062977070039736526),(349,7895909108658213396501),(354,1135039063063625924),(356,882800645459124372),(357,1860043274644168726),(362,13503521126143398363185),(364,170427993677839),(365,1720435537103675423),(367,14094960851357212065870),(368,128452426897000134244352014),(369,1139537712271237289),(371,131957436039345),(374,81921736777753),(376,1076465876877131958),(392,1013427027301343385),(401,77378373745318368619258009),(411,4464580496828169379881),(412,4575296993365510701100),(413,12214509622),(414,226506979418206),(416,1540284404713578521),(432,279793189258058012312113192982),(433,16980517057),(434,60480052535383),(435,1585320401323090000),(436,12281905238),(451,549710363957796167558068674705),(455,761192459464155256),(456,12839492374438441811996),(458,67103020661321796974485639),(472,14020088508101261893661),(473,1139511323186667673),(476,477902587349509127898139934865),(480,1139514621251829917),(484,139104395534500),(485,9334921801041160978591),(488,2150158270771006118245676999884844),(491,14228103288),(496,122113314206249757130022941),(502,1736829),(506,869299743725289634),(507,1139516821147476115),(509,14362320982),(513,8302016736099591921748),(515,657599221734514775),(522,309519165997544756919495245870),(529,227055459901495),(539,80273342496835),(540,15503483004),(541,40047537162667575893057693577821429896),(542,887298196832829572),(543,72544109425494189019381894),(548,1459212463857246212),(552,131951194325124),(557,51682885181447),(559,127001646604351),(560,12027736550504854511622),(563,9445818456959444295825),(564,117661570228367),(565,126457663250566),(566,16913170552),(567,1657456611449176161),(568,53171412006152339592386521244270780445),(577,544974042382540825),(578,15053020595190753755202),(580,923326993851793540),(582,113949818828313847023517751),(583,932334193106534532),(585,1139514613868953628),(586,986377388634980484),(587,1860034479222349849),(588,119860593524899),(591,2515281262251981731508037960089628),(595,712789),(596,126034501605920164077404172),(597,18858385487),(601,1080981016678367319),(604,4169256927622238248980),(605,193520556761167),(606,623980117149097099099533393950),(607,1612345848116158543),(609,7181353014),(610,227056735150159),(611,210014103363639),(612,14130714927699797540944),(617,549703412597462412191520178318),(626,2398346971950914674708),(634,196820165517399),(646,4169256927622238248982),(648,138552693170260),(651,14228062295),(655,1080963974248079414),(656,348491185451018102745894496329701396758673),(658,1139537711398584407),(660,3468379737509561810964),(662,112713096667309),(663,869299743725363362),(664,131955623403632),(665,116559507824680),(673,122414069709916001290829830),(681,9445746396066468855967),(685,16107503721),(693,116561118437440),(695,1080963426908545158),(699,1585320401323122719),(708,2150173131189928875084353894891550),(722,12987016787982040137745),(733,77380144799411771631214737),(748,4464607518978239553577),(749,1697904892435685401),(766,1013429777355940046),(769,1000352269977598010409148071965),(770,549700692145365843257385468049),(772,544992736429482071),(773,18610530701354691351287750754771795977),(776,10921017453581997211673),(777,1139528367697231896),(778,4575283464424686731308),(783,139104395731132),(787,1135039063399170220),(791,111225344837137533896097839),(797,111233277801785855016509457),(802,869296994543542434),(803,131407076245678),(808,15680241429891399680048),(811,986392784616775839),(813,1585329197751697495),(814,1661888742619406423),(815,463918594066292761),(827,1819522427232354356),(839,6862963503626974257287),(842,76473450290564167573381265),(856,1751936540138848260),(857,1396146123605008409),(858,14363033720),(859,983009019209995691254937231378),(860,3579091739243838603272),(861,1751958533056086060),(862,1823994134176776196),(863,262474118076930293647676858374),(864,1842008532686258180),(865,3514711),(866,1878051627853185044),(867,3837283092686849622024),(868,31435871731111196889497625),(869,13577312605487772336169),(870,3547445),(871,139102583947384),(872,1769972931565568044),(874,15089787958356128948230),(875,3547409),(876,76470978287233507569860753),(877,14228062261),(878,11806479192864413949969),(879,47830836387860),(880,76472859994754359898685599),(881,3514653),(884,3449113),(886,3514649),(887,3547417),(888,3318043),(890,3416349),(892,8560329698275535167620),(893,3547421),(894,423372451913875478),(895,3547423),(897,188022998622230),(900,119696643127111072944242717),(902,3350823),(904,13023869716791220813832),(905,3481897),(907,3547433),(908,14352044320389790793794),(909,14499618272979467206722),(910,1783483730447679532),(911,2515281262251981731506388558430236),(912,1819512527466643500),(913,1842030525603495980),(914,14942340130748496445506),(916,55315034761450421757214855),(917,18610368442077862137924355328336510980),(920,2213847999418284015624),(921,3449141),(924,2150190453584585897409895756611588),(925,138553968263254),(926,231451358846998),(929,3547447),(930,3252549),(932,1261037034668236808),(933,26296534901072136656592904),(939,3547457),(940,3252551),(942,3318085),(943,3318109),(944,11990775497364351410180),(945,544992731194376212),(948,9445602261634188107936),(949,3481929),(950,279807698139001511263187812377),(952,80273342496875),(953,138548666638360),(954,14610298737421724516418),(955,123160269340877),(956,864771401797632064),(957,1134987379439861884),(958,16980148387),(959,963850593599782998),(960,2271892347914856037619194541916176),(961,596755108134178589692453453983),(962,16980082861),(963,14497259541),(964,3468379728164115685401),(966,3579060201952221798408),(969,170427993694255),(970,819735405523927094),(972,1335320),(973,1035908187637710950),(978,3514721),(979,684627416702812184),(981,3383655),(982,3449191),(983,138548264091780),(987,1044941228771451043),(988,37480722203628425615786028),(989,51681409089596),(991,959366237774962841),(992,1008886589873487968),(996,3481969),(997,8301967182756440096913),(999,8301994186211859808392),(1000,116558031536260),(1001,4401810305995681375456423547379846),(1004,12101573075742046683204),(1005,14228553849),(1009,119860593524856),(1010,824242854582845560),(1011,3416445),(1012,1860034479222349855),(1014,34156213174255431560446032),(1015,463918594737496086),(1020,544992733879042079),(1021,725163654659670032),(1022,68010047175517984041107601),(1023,111225344855152482161532945),(1024,210560637919254),(1026,7859051652060552429701),(1029,1491011),(1030,101167217844372),(1033,1261055728110739464),(1035,9335016377178527531072),(1036,479170744036687511012086748975743252226077),(1039,118211727753270),(1040,139104395731125),(1041,193520556802065),(1042,13208364209916567019527),(1044,12101528030948404568089),(1047,548888),(1048,262474118076966323544475885574),(1051,129756667748485),(1053,117659824758836),(1054,1477237858758156356),(1058,1153060604506030237),(1059,6652887866915944311476880993730564),(1061,53332153065494),(1064,10920936392636995239961),(1069,31433842382078812268707848),(1073,477901681466873220910678270105),(1074,711649014467035166),(1076,2398355975300804952081),(1079,118211795656857),(1080,689133764974657566),(1083,193522435891277),(1085,10920940888539839766533),(1086,10201243672),(1089,508963939410231334),(1091,138554573168781),(1092,56628540022791),(1093,106115422920873),(1094,16980295765),(1095,55616823422429918951276679),(1097,1396149423549374502),(1098,46525129951315658936051423037645537286),(1099,3579091732647842619414),(1100,9445818456959444779215),(1101,80273342496821),(1103,1585329197751640141),(1105,436896996973273110),(1106,7637744768020833730696),(1107,14295793685),(1108,968354193227153462),(1109,436896996973273113),(1110,1135033558257049705),(1111,1720437186572705854),(1112,5192853989890039863612379346780319),(1113,1441220604597739537),(1114,815235655193903188),(1116,80273342496893),(1118,8855419053362740609158),(1122,1134999473396588649),(1123,6198664521646495924264),(1128,10920940892388331790341),(1133,495449290693861407),(1134,14228652096),(1135,14295400517),(1137,544992732268142614),(1138,65289115517646879346335877),(1140,60477502095415),(1141,1819512527936544812),(1142,9445746394417134305439),(1147,7047444454062500708488),(1151,126458266435638),(1152,1139537157682937943),(1157,139104395993276),(1158,103366442524805),(1164,1000345016090395721732169203716),(1169,12101573076292473487368),(1171,3579051193653321211912),(1172,35738154885142),(1173,3837359667078345818120),(1174,16912416821),(1175,869296994543485073),(1177,12885598272),(1178,14647012062339038109700),(1179,210013231210558),(1180,544997681681367081),(1181,1261030437598470149),(1183,80273342496888),(1185,463906499774046249),(1190,15089733919008555704326),(1197,210013029621815),(1203,59847953106111429574983815),(1207,61147003104704681136526135748672733228),(1208,65289115526649130328965268),(1212,127557644492933),(1213,175926223003677),(1215,7121289988698641997972),(1217,1157564208629153856),(1221,959367338091946117),(1222,188023401332823),(1223,16980475965),(1224,238048428613670),(1225,3579082725447514112020),(1226,262463237744553761984097697801),(1227,210012559826975),(1228,3468379737509561810952),(1229,3514697),(1230,12618009843414641926169),(1231,959372836119945369),(1233,3383639),(1234,1013428127954018461),(1236,3383607),(1237,2287643984011888607240),(1238,154485544902678),(1239,279253415144636436),(1240,170980568129567),(1241,170427993677865),(1242,1261055728110739476),(1243,210014305050686),(1244,1139537164662710374),(1245,17181942001),(1247,123709353566356),(1248,423386195406536724),(1250,1441214007528054801),(1251,23019110462),(1252,10921269704093625294886),(1253,3383679),(1254,7822108621017824526366),(1255,1134987379439861881),(1256,5838921759),(1257,13577312604388663361577),(1258,1067469668241768532),(1259,9297884160865784561694),(1260,77379554472072916797792416),(1261,954843394345042041),(1262,869299742987010207),(1263,65289115531152180200521864),(1264,111225344837133135849709616),(1265,118761551470745),(1266,725145517147291678),(1267,3209981195944106106905),(1268,11363433064927097757716),(1269,833250051756654632),(1270,1589822351347335190),(1271,53332622934078),(1272,508963389252026448),(1273,423386195406520339),(1274,111225640025578959729721392),(1275,999886538988003475),(1276,3416405),(1277,139104396050628),(1278,1139528367697477686),(1279,436900847076171846),(1280,2892097),(1281,176478126587984),(1282,589329584920166268654061821960),(1283,1860034479557697561),(1284,111233277801785856627122193),(1285,35737819283494),(1286,57429843203460139597349006),(1288,14295474309),(1289,67101249760377172994998414),(1290,508963387104280624),(1291,62129319952471),(1292,6715303975492518330420),(1293,689132664657707060),(1294,140754468872380),(1295,8855126288044705611828),(1296,436884901539864605),(1297,262470492037476332793191841836),(1298,959370087072440467),(1299,1004420928699408543),(1300,3732379363287785409671700084211844),(1301,544992733879001110),(1302,140754468380829),(1303,3579091732649453535280),(1305,3416373),(1306,833258850064728118),(1307,1153060609002676412),(1308,18777455051249496808386898365258080264),(1309,3837359668177185939464),(1310,1139527816062607517),(1311,188023401308247),(1312,495447640419844144),(1313,37222724788103240020365959704943403144),(1314,72845455265533977341075592),(1315,65288783381669163635449991),(1316,53332488470559),(1317,9445746397715199418513),(1318,227055460081686),(1319,436900847076171798),(1320,53332153073686),(1321,1139516821281816738),(1322,77380587377133459179020441),(1323,35738154885158),(1324,193520556802079),(1325,8560158544446459527330),(1326,170428664832038),(1327,2629929),(1328,77380144655278989490167977),(1329,554661822473859659052858130574),(1330,51681409089584),(1331,15839592485),(1332,3449175),(1333,3137879),(1334,210562785665094),(1335,175926222913567),(1336,227055460081734),(1337,3449161),(1338,3837359668177857445896),(1339,3837359667078345834504),(1340,3837359668177857462280),(1341,4169428083100715655199),(1342,51681207705638),(1343,1441214007528095785),(1344,262470492258846274375257702404),(1345,1139514621721690274),(1346,3449129),(1347,13614165527149926465544),(1348,3837346153530684653636),(1349,188022998622278),(1350,122060488827037),(1351,13577348635934931648592),(1352,103366442524845),(1353,31435871632023758280400904),(1354,23690199102),(1355,549703412597448901392638066830),(1357,51681409032230),(1358,4169401060401426366472),(1359,1153045214162182304),(1360,194068164886588),(1361,3579091739246523301948),(1362,193521630584924),(1363,34156213156237184156172336),(1364,4169401036213244305413),(1365,4169401060402500149268),(1366,1585329197751713809),(1367,1261030437330010129),(1368,3800421121490753363990),(1370,4169401048307872243732),(1371,12101573072442370629657),(1372,869294244422172825),(1373,2150098845719558013830939430526982),(1374,869298644079460514),(1375,851279847053607069),(1376,118761551274131),(1377,176475978784806),(1378,101167217877140),(1379,33551491928950896100589612),(1380,180871340654600),(1381,103908211351590),(1382,5645361291824506896504),(1383,1135000025903890553),(1384,92368640614409),(1385,436899743067701265),(1386,3579082725447514095624),(1387,139103791587492),(1389,108202919607636518030991401),(1390,9445746397715132317841),(1391,1261038134985170951),(1392,175926223011871),(1393,227072774250575),(1394,126457663250575),(1395,2398355979149095649300),(1396,1139533859148005463),(1397,9482765956958927716392),(1398,819741999438700567),(1399,7121258459653295325332),(1400,14906410421716555104297),(1401,127557644353669),(1403,2398346971949840908296),(1404,58337349278960148035158152),(1405,7859159740101816459411),(1406,62870636653085369849487502),(1407,118761551470739),(1408,3837283093786361249800),(1409,72845455256526777146785932),(1410,14295400581),(1412,963862685744357416),(1413,716158662482231443),(1414,1335381),(1415,8855139752659871146012),(1416,594278926303732231058777817224),(1417,139104396042404),(1418,8080520668986331078804),(1419,1441187618913329169),(1420,100617461899397),(1421,4169401061502011777044),(1423,1441220604597764125),(1424,210012559908895),(1425,163279154610184),(1426,4169180355983011160084),(1427,10920940892388331929625),(1429,633883637795502616463772221585),(1430,1008872294812803159),(1431,12101573076290661130248),(1432,49185168203596018723410627093334376484),(1433,210014305050718),(1434,34156213156235533949059120),(1436,9335097444174803566724),(1437,869298644079460476),(1438,77378373727310567179542673),(1439,79172890468361),(1440,633898145016036472503902929055),(1441,77379554463065167451660447),(1442,77380144799408473029337248),(1443,1585335794821480477),(1445,8560063959507563290756),(1446,4464580488032411901977),(1447,544992735825420310),(1448,139103321989308),(1450,855787295844065437),(1451,11843318662559813140528),(1452,633898146196763212205050273912),(1453,138552693194873),(1454,16913170553),(1455,118761551667348),(1456,14647012062339038109705),(1457,1080990368634101844),(1458,1139516819536814132),(1459,968391031027835033),(1460,5213094309532466471032427897823368),(1461,12101951383609444933640),(1462,12101573076290526978065),(1463,8892344072205176938656),(1464,1585320401255981085),(1465,72846082535909922618753184),(1466,1022594089789682370653872382022),(1467,544992731194359816),(1468,13208364209916567281702),(1469,16980517052),(1471,34155954825241364089143327),(1474,8191223664071712956569),(1475,391848905736060959),(1476,1441187618913386527),(1477,67102172214685994126139542),(1478,77378373727311667563593878),(1479,6936718953624775065733),(1480,8855391997672062066729),(1481,633893309312739995191319216287),(1482,436900847076114494),(1483,66523205148692),(1484,34156213156237182209867824),(1485,227056735281214),(1486,28412155085388391460806675),(1487,123709353795737),(1489,1139516820946329748),(1490,120410952949917),(1491,968373436358566035),(1492,869296994543140880),(1493,212945636025492529259076435972),(1494,53332421550142),(1495,1396149973036507155),(1496,14429388854),(1497,3088681),(1498,193520556793885),(1499,869298094457921700),(1500,307041168527758110209454997532),(1501,67103315944335515105501319),(1502,4169428084752466444350),(1503,1720435537305067551),(1504,118761551470749),(1505,1004420928095117432),(1506,14942159953224739758086),(1507,4888652519338559649412119413268620),(1508,227054990139423),(1509,13577871053491706593360),(1510,3837283093786361233416),(1511,262472608284849956900842233900),(1512,4169428079253095915537),(1513,153934379556886),(1514,869283249304879120),(1515,170427993546777),(1516,139104395993281),(1517,9445602263833278414911),(1518,968361341193584760),(1519,25635987503),(1520,210013029539887),(1521,1589887771080859656),(1522,15053034108739421585474),(1523,277330607695589446404865884176),(1524,170428262178854),(1525,869298094457921684),(1526,1261054627659587589),(1527,13209454081026391023695),(1528,869298644079050780),(1529,1139516820879220884),(1530,18858582120),(1534,1139516820879220900),(1535,4612122915425703157785),(1536,168797668150216573936684183442075429158916),(1537,7748613360533734592657328120717320),(1538,6653437518339196800118881595228166),(1539,1139516820744863892),(1540,495453140528119846),(1542,544992731194376200),(1544,12101532530699875459097),(1545,1441187617906696221),(1546,175930249584699),(1547,207993875794555024665588318212),(1548,108312969494662),(1549,508963386433019926),(1550,12101532540045589946385),(1552,76170185763930494244798588),(1553,19932323944),(1554,31433842382078812268691464),(1555,8120721449),(1556,14294753301),(1557,117111143178397),(1558,1139543209829343394),(1559,210013231112254),(1560,72845418376549429549342860),(1561,194065480204296),(1562,14905446628855839596585),(1563,1477295590098141252),(1564,56826413324834500674486412),(1565,8892371094902989766861),(1566,77378373745326616365891759),(1567,257522660409570156879196528648),(1568,702630269400129597),(1569,238048629997628),(1570,10921224649951181832200),(1571,64379137254147181410197512),(1572,63472786966907651102848931733105393708),(1573,66528037576735),(1574,2398355985746165399560),(1575,65289927277984856847450232),(1576,227053312335894),(1577,139104395632809),(1578,959372835784401053),(1580,10921089541962360733732),(1581,77380144655278989489987729),(1582,999917878961684551),(1583,436879402975092761),(1584,77379554427030319830114424),(1585,14942340134597927993410),(1586,14610298741271156064322),(1588,1085473625552068770),(1589,1787965337627672585),(1590,66528037576796),(1591,3579091732646768836616),(1592,633889380303826250389373829136),(1593,292766964819296278),(1594,7859209291242790887558),(1595,122113314174702019078856733),(1596,544992736026787920),(1597,122113314206249757130080309),(1598,2941209),(1599,7564011834922329342097),(1602,7859141737249185743005),(1603,53198639737299335484866695),(1604,7895918079571503816727),(1606,153933305790471),(1607,1585329197751574557),(1608,1396151622303997977),(1609,1477290084553752584),(1611,515044718680813029445344657553),(1612,421967749342159459622661945971799740268548),(1613,86869472436311),(1614,7674638256168252850309),(1615,981899631557910648),(1617,1585329197751713884),(1618,193520556703775),(1619,193520556818449),(1620,9335137992517187002513),(1621,515044718533180521813973803150),(1622,2150098843603716468584700197396484),(1623,1139511872942481561),(1625,16980517089),(1626,812187197062890234389511913540),(1627,193520556802127),(1628,8892344073304956797065),(1630,918838238302544004),(1632,140754468438189),(1633,65288783476248604302254213),(1634,227056064118871),(1635,111225344855152483302244369),(1636,7969822189595405721735),(1638,34156213156237184021954608),(1639,126455112474729),(1640,7969822190145161560199),(1643,846777897163530388),(1644,132506721886381),(1646,1585320400987488287),(1647,55616491367525793297211525),(1648,117110337872005),(1650,1540287703718486038),(1651,6004063715513162776193889242218504),(1654,123709488275604),(1655,227054990180374),(1656,3800466176181140906025),(1657,62129319977047),(1658,3023159),(1659,188031454339094),(1660,563003285842878486),(1661,9335137996365679403184),(1662,1540278906014588953),(1663,633883637721715640168799756436),(1664,14497259653),(1668,436899747228737567),(1669,99517144965267),(1670,132506990731460),(1671,118761551700173),(1674,25233924209),(1675,139104396050596),(1676,119861063303365),(1677,100617462030484),(1682,633895424932924320242417828000),(1685,140754468479133),(1686,869298094323605652),(1687,13577312605488242237457),(1688,16980222140),(1690,3579091739246523244575),(1692,292768064666525718),(1693,1441187619047546897),(1694,1720437186975244343),(1695,8191327264457945768071),(1696,3468280650071825137689),(1698,153933305790481),(1699,17614238568165740544017971682778382365),(1700,89464348038143194538647559),(1701,1720428389808480311),(1702,8191075032088661450767),(1703,118211795460249),(1706,123709353599129),(1707,188022595969046),(1711,8301904127413720400020),(1712,170428664832022),(1716,959367887847760019),(1717,1540287703248216083),(1719,1135039063399170237),(1720,2695489),(1721,111225344864159681416273961),(1723,210014103412791),(1724,495449291633590334),(1725,170434436251703),(1726,72845344589573134576918664),(1727,262470492037476332793527459884),(1728,118761551274117),(1732,1139540459775082653),(1733,981897982155882520),(1734,131956831363177),(1735,36391186522030295863961056291794813060),(1740,3800466176179530096665),(1741,4169432588352093732872),(1742,53330676514847),(1743,1261030437329993745),(1744,1612350795985772582),(1745,13208337187765825708079),(1746,117111143178373),(1749,716156463525953656),(1750,163281839251494),(1752,1540282755445891091),(1754,111225344855152482161532969),(1756,65289927187903518518485139),(1757,139103791653037),(1758,68009936535594184767340680),(1759,117658348167263),(1762,959372835650085017),(1763,72846599139315178533879943),(1765,188022327271455),(1767,9445818456959444689056),(1768,123709488275652),(1769,61147003104704681136571173945312116802),(1770,999917878961578119),(1772,262472003526792244406432153644),(1773,122113314206249757130063927),(1774,119861264687310),(1776,193520556818509),(1777,977398225181523992),(1778,252559716987521837668862312452),(1779,14905446628856175190060),(1781,210560839303228),(1784,262470492037476332790507159556),(1785,193520556679197),(1786,116558434082840),(1787,9445746392767330263193),(1794,1035947774888738918),(1795,7969822190145161560087),(1796,210019539492955),(1797,11806425149670295044137),(1798,959370087072440473),(1799,210013633912911),(1801,1013429776952729720),(1802,25233924137),(1804,981897982156013608),(1805,7969822190145161552008),(1807,1265559328208117785),(1809,13577312605488242360365),(1810,8302003224201131196575),(1811,89464975227449398050234376),(1812,111225344864159681416372293),(1813,68009936535594184767242373),(1814,65289853400915678338285701),(1816,175926222970928),(1817,15089828501747556081668),(1818,8560244119437724524713),(1819,959367336615452819),(1820,15089914069593136472110),(1821,176478529241175),(1822,132506990731428),(1823,12101532530699741241369),(1825,59243416400319521383055493),(1826,1697913688730034217),(1827,2535563670948496279326200072478766),(1829,188023401357399),(1830,3468379737509964488712),(1832,227056735281246),(1833,1441290984817696830),(1835,12987985065750416695304),(1838,66528037576798),(1839,14905446628856040955950),(1841,1459217412196442116),(1842,103366375415977),(1845,53199193144132843315757192),(1848,860288145685758111),(1855,123709488275589),(1864,210014304714799),(1867,12080291892),(1868,8781695123062088728678),(1869,4169256928720676110353),(1870,6641530511650326749316),(1871,9335137992516180377759),(1872,1157557610485874752),(1874,633898145016045481903791554720),(1876,68010047175525681025196180),(1877,824246153117728888),(1878,702645112807268373),(1879,1013432525396369528),(1881,6490650879656382514373764449353732),(1882,752181411314696312),(1883,508963938336628744),(1887,1261021641035644935),(1889,7859159740101682143365),(1890,1585320401323089951),(1891,1035927981732978822),(1892,194070715285591),(1893,1585329197751697425),(1894,118761551241349),(1895,100066162311255),(1896,9445818456959042035872),(1897,8080394567646874599564),(1899,391851652568784904),(1901,4169401061503622692881),(1902,433311053604868139712348897324),(1903,15503130678),(1908,4169428079253095849992),(1910,103371459584775843195052054),(1912,591805161882311353947127013526),(1913,12101532540045590077457),(1914,15680241429891131383856),(1915,67103020796430335752716433),(1917,2292187139941215097370564656316460),(1920,170437120548886),(1925,10330568524684251570196),(1926,154485075001366),(1927,67405252188283597323616392),(1928,9335137974922786513058),(1930,153933305774097),(1931,12281905254),(1932,1589871281829560407),(1933,111225344864159680141066285),(1934,512564606734553706001419346056),(1935,139102516781220),(1938,4169432573504190054417),(1939,14906410425567597305916),(1941,14905446628856040898589),(1942,14905446626656480772125),(1943,596749970605233053198351302801),(1944,59848063818106017361830023),(1946,175926222905385),(1951,1860038328989442073),(1952,11807303351597028188180),(1953,1860039978256883737),(1954,7674566190327676338225),(1956,963887428447404129),(1957,13023761630398553096200),(1961,8892168410377017901201),(1966,72846488539946319787450513),(1967,227056064143447)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2612788 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28c0c28acf06a1 0xec02c89890242 0x278c29d89610242 0x22b4304403b80b2) (w 0x14ec4b0867b12ee 0x26240dd803b1212 0x1d5c69d403b93c6 0xee01d8b5a80b3)) (q (w 0x2622051c1f902a9 0x13c394403b8076 0x1d8a0c2c1c70ef6 0x1af40d9cbc50266) (w 0x1bbc49d875718ee 0x20620ddc6810fc2 0x2ddc0348313115e 0x1aec35e8bc50e4e))) (q (q (w 0x38c449b87931e56 0x1d5c3a189cb0f4a 0xe741d4813d0266 0x28ac3f087d50fbe) (w 0x1a61f28681051a 0x1a20e3c67912ed 0x71c4b040698376 0x1a043ea89a30682)) (q (w 0x28ac09e80688377 0x1a42034c3571016 0x1f0c16a86490d5e 0x534617824f0e1a) (w 0x16740dd8bb91126 0x1f544e58399080a 0x28ac09e866f0562 0x1d0c3ab8e310f26)))) (q (q (q (w 0xa3434087e107ca 0x6ee33585cf00d2 0xc3c2318f311029 0x1f0c24d82d51c0a) (w 0x1c1c386879b0e36 0x8fc6f2824f0032 0x2e94449814d185e 0x23345d3866b1772)) (q (w 0x255c43c88e710b2 0x272c49b89a30682 0x4e409782b10faa 0x202c515813d0cde) (w 0x1d5c718879306ae 0x1f841f28743175e 0x6ec034828d0d02 0x7266df85a28377))) (q (q (w 0x30220e6c0770d71 0xe7c69c428d848e 0xc4e1968f5285ab 0x38a1a0c3e91491) (w 0x1ea2071c7f70eae 0x1d5c60a405980b2 0x38e0718d4a873f 0x141e2be89ed1d89)) (q (w 0x29e229dc3e50815 0x27fa304c4e108aa 0x2aa460b45738ae6 0x1ae604a8b028cff) (w 0x169a35dc5650b51 0x441d470789c2 0x674b88e111de 0x9aa293c13b0a4d))))) (q (q (q (q (w 0x4f475f426b80a2 0x194c15980f28e4f 0x135457240f38c9a 0x1ca65b48abc8567) (w 0xe523ebc66d1289 0x33c2578505099a 0xe56058807901aa 0x23dc06a84af0149)) (q (w 0xf0c13282ef102b 0xc7440a4819957a 0x2af4000431d853e 0x20ee4458000902b) (w 0xa3243cc3c70001 0x4540c2489387ca 0x191468d898b0316 0x30820c2c8bb1116))) (q (q (w 0x22ec55e8aef144a 0x2d34484488b86f2 0xec4218acf030a 0x1c4bb8459115a) (w 0x6142fd8a5a830b 0x222a466c0071176 0x1c466825b04ae 0x40c13b4185830a)) (q (w 0x235c462807708b2 0x62c111803b1086 0x1dec1318977047e 0x22ec55e8a25121a) (w 0x58425e410386da 0x1b7c0b0c9091102 0x2fac48680e90206 0x24241b688bb157a)))) (q (q (q (w 0x2d3a081c03b1086 0x4bc67081610b0e 0x586484836d06d6 0x235a0c5cc2304ed) (w 0xec421826380ee 0x12f411f818a897b 0x62e46288d70446 0xd4225ec1151841)) (q (w 0xdb412e84bd0316 0x231408183f902c2 0x18ac55341039212 0x40e081898882c3) (w 0x2424081867d12c1 0x62e03b81788207 0xff44ee8abd1521 0x4e44d743f99176))) (q (q (w 0x210c1ed83f91102 0x20621fcc0e90076 0x207403088f70062 0x22ec4d68aaf02f6) (w 0x105c59d83c507b6 0x220401d88430272 0xd3c1a88ac513ba 0xfe408188d71176)) (q (w 0x2af466b43f98206 0x214236fc3fd13ba 0x50439d48199846 0x210c40c8977181a) (w 0x23141a882230076 0x1dc25e88d70206 0x1cee46b803b1086 0x7b20c5cbf50315)))))) (q (q (q (q (q (w 0x22044eb80bb0b22 0x3a40c5812f0272 0x88c1a683511676 0x101433c89771032) (w 0x40c01d884311ae 0x1cec2ce83f9118a 0xec17688428317 0xec5cb884285db)) (q (w 0x1e9472b80dc87f3 0x1cee34087df1336 0x26041fc80f5126a 0x210c4b680771282) (w 0x2fc41a7488b8076 0x62c47182ed1116 0x231401d884311ae 0x12446b418b8206))) (q (q (w 0xec4218049918a 0x62e081818b12c2 0x71a176cbf5155d 0xfe460b80251032) (w 0x142c0a0813d12c2 0xec4218941067e 0x207401d884305da 0x248c2208c2a804b)) (q (w 0x266c4c3886104c6 0x25b446286810fbe 0x2f9a131c03b1086 0x206471382af17c2) (w 0x71c03b895b1302 0x19240618f3f12c2 0x1f544e587e10e2e 0x210c46b88c50d02)))) (q (q (q (w 0x2fa45f342ed8076 0x206471382af1b46 0x1dc33c8977048e 0x1eac176857b12c2) (w 0x1f843ea87430e2e 0x30c13186490d02 0x25b44c08405004a 0xec4218103118a)) (q (w 0x17e466c402591ae 0x210c2ed896084c7 0x269434083db0076 0x98432182f485db) (w 0x1dec04b80b30022 0x235c5048837103a 0x1f7c4cd87e10e2e 0x231434087dd0f92))) (q (q (w 0x261c0e881a715f6 0xaac09381d5110e 0x282440e8095125e 0x22ec4c38c1b12ee) (w 0x1c5c176814103aa 0x1f243ef899b0fc2 0x69446286810fba 0x25844e8888103a2)) (q (w 0x210c46b8103134a 0x9410781270076 0x3a921fccbf110c2 0x22040d283f91d42) (w 0x74445d840513a2 0x26944b0820f024e 0x2fc4430802505da 0x87a012c103118a))))) (q (q (q (q (w 0x4e4471421f8a72 0x2314440803b1086 0x2582176c8d70206 0xec42181030092) (w 0xfe62c98adc8093 0x3d4377893517a5 0x1cec70a8b970fc2 0x26044b685db80ee)) (q (w 0x206601d88431282 0xacc0f6841b0b6d 0x164429c85370cf2 0x1dec25e815e9117) (w 0x2064445816302ce 0x231446b82ed0092 0x126012818b0206 0x231401d88e31085))) (q (q (w 0x176c4eb415f91ae 0x2604202815f0272 0x12401d88431282 0x235c08188c5004a) (w 0x157c4a940259312 0x40e35085b28093 0x12da0afcaa11549 0x1de20b1c5010c3a)) (q (w 0x1142176caff1a02 0x129c4a9414f829e 0x30b421a481992c2 0x44c228488b878e) (w 0x24d463248c5824a 0x23664d88bd6919b 0x2062470c9d110e5 0x368c17048e78ce2)))) (q (q (q (w 0xfbc16c86370496 0x1c02f894e85b3 0x16de10785b685c3 0x792477c66f0001) (w 0x2478c1e909b2 0x19b4429436d86da 0x144027836a91eb 0x240e336894891ef)) (q (w 0xbd2486cc550001 0x62a12ec25d0166 0x6164b08819030a 0x214a0c5c03b1085) (w 0x251a498c55d0aca 0x19ac4b6498b8cda 0x269e6f0871e9343 0x25524abc90112ad))) (q (q (w 0x16c0f649b195d2 0x26f6536869880b7 0x270e79a8e5f15e1 0x3e24f6c05f12a9) (w 0x1ada07ccec315f6 0x99c3b74a0f9b62 0x29ba133c0751de6 0xd4a512c5811406)) (q (w 0xeb42864a2b822a 0xb561ee82d48a1b 0x1fa63f4879d19b9 0x35da0a7c14f0325) (w 0x7fc0f64a319396 0x27b64f689469493 0x27ba1a7c34f0001 0x53a4f7c58107e2))))))) (q (q (q (q (q (q (w 0x53e0fc8cc91986 0x32223f4c4ed0fd1 0x3d0c0f54a5b8282 0x29b61858c7283d7) (w 0x35406882bd0149 0x5400888bc81a3 0x22f65ab8e30857b 0x35e2057c6d3015d)) (q (w 0x31943ba8a6f8c62 0x227e44f8df09523 0x2a66487805f1221 0x150a559c13d049d) (w 0x1d3255ecf2b027a 0x2a546524acf9462 0x2b662c083f1152b 0x100e10b84030b79))) (q (q (w 0x2b763fb874317ad 0x35fa572c30f1711 0xc4c64e4aef8c1e 0xf161e2800095e3) (w 0x2efa57ace0d0001 0x18ac46d4add95ba 0x231e33688c695ff 0x2c1e4648b038cd6)) (q (w 0x2c762198f11085d 0x3d460089351919 0x2ddc5b087629653 0x19f445f4b299652) (w 0x31942b28b29166f 0x233c4618c8f18f2 0x1bbc27686490362 0x34543ef87a50fc2)))) (q (q (q (w 0x2c242ba857f11aa 0x2c2633c8cce9187 0x2ca61c28a3d11dd 0x1c6e38d87bd05bd) (w 0x23deca310fa9 0x49c00049a5934a 0x40e27e8102824f 0x22b9c5550ae5)) (q (w 0x7140f641198232 0x165c70c41c583de 0x18cc5ef865283df 0x1d5c4f0840e9677) (w 0x27863ee87c90fc2 0x2d264c080071295 0x26c40c0837b0dc1 0x27242154b4d8a3a))) (q (q (w 0x4bc1ac83db13be 0x15ec38185410d3a 0x7ec1bd8b4d0dc2 0x1f6c1e3889d0a3a) (w 0x19b40038dcb10e6 0x184c03b8812878f 0x1c5c377851d078e 0x1f544e589a30fc2)) (q (w 0x23ba1e3c0070d02 0x1a0c1e388c705c6 0x15064108000878f 0x3d021bdc37b0001) (w 0x7841dc470381ee 0x7864ee832915fa 0x2194c3cf0001 0xd34000422d845a))))) (q (q (q (q (w 0xd461a88000869b 0x21dbc3b70001 0x48400043b98786 0xd4e1a980008243) (w 0x21aac3550001 0x44400041238246 0x43608680008223 0x208ac1150001)) (q (w 0xd1c000411d823a 0x4a60948000868f 0x21a4c3490001 0xdf4000437986f2) (w 0x8ce119800086fb 0x21b7c36f0001 0xef4000437186e2 0xefe1df8000877b))) (q (q (w 0x211ac2350001 0x8ec00042398472 0xe0e19f83828477 0x8f21c0c33f0701) (w 0xd14000423d867e 0xd2e1a58000868b 0x21e1c3d30001 0x28b400043cf93c6)) (q (w 0x1f6e55f800087a7 0x2409cb670001 0x2a0c0004821958a 0x23be5958000918f) (w 0x24e4cbc10001 0x2e8c00049df974e 0x2036406800093c7 0x2516cbf30001)))) (q (q (q (w 0x30ac0004a8397fa 0x2b165db8000957f 0x257ecbf10001 0x32140004b2b980e) (w 0x2d3e6388000969b 0x259ecb3d0001 0x357c0004b539a5a 0x2d6e67f800096af)) (q (w 0x25b0cb9f0001 0x22d4000486f90de 0x2ae655c8000916b 0x25b3cd1b0001) (w 0x37140004b699a16 0x2e066dc800096fb 0x25c1ccc30001 0x31d40004b899ad2))) (q (q (w 0x2e866d28000973f 0x258ccb190001 0x399400043b38766 0x2dce5b980009747) (w 0x210ec21d0001 0x314c000419d833a 0x28f651e8000974f 0x2ce2171c2e30001)) (q (w 0x36ec0004b39867e 0x2ee671a8000976f 0x25dfccaf0001 0xcfc020499f933e) (w 0x298653080008083 0x20c0c33f0301 0x25e40004837906e 0x2be657c800092f3)))))) (q (q (q (q (q (w 0x23c1c7830001 0xcfc29247bf8f7e 0x2f0619f8e9c8a4b 0x73a4bfc97f0001) (w 0x14bc00041cf867e 0x1b8637080008a5f 0x221fc43f0001 0x1be4000452d8a5a)) (q (w 0x15be2b780008df3 0x2006c33f0019 0x2394000433f99c2 0xee01d800091cb) (w 0x20c5c18b0001 0xbb4000488b9116 0x6160c2800085db 0x2394c7290001))) (q (q (w 0x28ac00046df8dbe 0x12f625e80009457 0x2012c0250001 0x53c000426384c6) (w 0x53e47089448003 0x19125f0cecf12bd 0x1cc3a44be79076 0x2b2656489228e93)) (q (w 0xfac1af89b31959 0x896113822506b6 0x92e12582ff1415 0x3ec03684451591) (w 0x2ebc2638c991446 0x15fc2f289a91396 0x18ac2768d790aea 0x193471c8be49417)))) (q (q (q (w 0x1e743e2840b154a 0xc1c2bf8a0b0e9a 0x17941258b991af2 0x92e27683e50c56) (w 0x20521dec3bd06a5 0x30c45144a0b992e 0xf643f1831f03f6 0x68c0d582ab014a)) (q (w 0x22dc6d580e70726 0x8ec22580a5927e 0x18a471e8d0d00ae 0x263434c860d12ea) (w 0x1f9c4d189cb0d12 0x15ec1b3879f0f3a 0x1b7c1dc8815063e 0x1a0c45b837b16fa))) (q (q (w 0x21043398a1b1bc6 0xc7e1cc867112a2 0xd9e33d8d4b120d 0x272c1b38e4b12e9) (w 0x24742d4879d1346 0x378c42f8565063e 0x19da18fc67112a2 0x12ec6f985570e4a)) (q (w 0x24f44be8b4713fe 0x268c3ce84590a16 0x19de58c87e486cf 0x103a1b3c36712d5) (w 0x283a34cc0c71a9a 0x1d343a889a30dd2 0x26366f08c488dbf 0x12ac4e587a9176a))))) (q (q (q (q (w 0x3cd460986e50dde 0x27ce07589f28957 0x25f436f84ab0d6d 0x1622255c9f3127a) (w 0x2d0a35bc5670a96 0x7dc6e746df8d4e 0xf941e3890e93ff 0x28a643c8b50941f)) (q (w 0xd52564c9510cde 0x25425a1c11d06fa 0x2fa64a98be58cd6 0x205a5f5c5e90d01) (w 0x2ba400389fd00e2 0x19f44844ae98a3a 0x205a5f9c96117e3 0x27625fac0710cfa))) (q (q (w 0x374410186a501ca 0x23ec43588f30a72 0x23f2435cbf511f2 0x21ac4aa89d98cfa) (w 0x19bc012486b97e6 0x21ac574891f12a6 0xdcc3378184804b 0x242448f851d004a)) (q (w 0xfbc336886b15d2 0x2e0a012c3e707e6 0x3a41a843f38426 0x14dc097866f02f2) (w 0x241c253836882f3 0x2ba63518b1c90d7 0x25825c1c3a51a71 0x24425fac87907f6)))) (q (q (q (w 0x2fd64888bf5133e 0x1a8c58e83cb1681 0x2c7611a819c8797 0xf425a0c2230699) (w 0xf462058f351826 0x257a5fbc44f1741 0x2fd44af85f50ff2 0x2fe61cc834e8ff3)) (q (w 0x1d4454285f504f5 0x1844088b170612 0x4840c9819503f2 0x2bd41cc895f17ea) (w 0x7b4320859897f7 0xaac4ae80b705ea 0xbdc185823f07b6 0x9dc20583930356))) (q (q (w 0x1dfc03080e704f6 0x20440fc8155031e 0x1f843ab8717162e 0x2fec29f85f51c2a) (w 0x88c160823b10e2 0x257c5fa81211142 0xd4443a8af50732 0x203446440e78242)) (q (w 0x2032073c12101ce 0x1fe407342778242 0xd3c1cc82771192 0x39e4af87d70242) (w 0x80c3c1427786f6 0xe4e2fa85da8583 0x351a2edc2fb0c5d 0x296c47d462f8aae)))))))) (q (q (q (q (q (q (q (w 0x15ec637478395da 0x21c64d889a08ff3 0x228611f82471d31 0x26860bb823f1e19) (w 0xdaa52dc2fb1e59 0x24b2576c52f06da 0x8c1a14bf58c42 0x8e37a8a33037a)) (q (w 0xf3a165c2cb0dc9 0x5da1e7c5390cde 0x1f84377812f0f0e 0xf3c4138b090d02) (w 0x8042da47878a72 0x4e456884df10ce 0x11040bb847d08f2 0x22fc28a851301d2))) (q (q (w 0x14e429b84530cfa 0x1f7c4cd87e10dde 0xf3c4138b090d02 0x162c6ee43cf8f0e) (w 0x2c1c29c83cf0b1e 0x10e02186c0879f 0x1afa23ec23906a5 0x16540f747879932)) (q (w 0x2c0c58488c883df 0x2c0c33e88c88b2b 0x235c6a78b28917f 0x22fc58188c90cd6) (w 0x2bac1e948bf880a 0x19ac46b8d150cde 0x1f4c0f78bba95a3 0x2db443388030896)))) (q (q (q (w 0x10a420d81b11896 0x28f43518aeb0882 0x22144e483d3157e 0x353c41383cf1196) (w 0x23041e68b031192 0x1f7c4cd866b11ae 0x6c633788bf15a2 0x10144698aeb1439)) (q (w 0x7be33588d710f2 0x6c442488c31cb9 0x7ba3e9c3cf1196 0x2cda0f7c7d30cde) (w 0x6c442488cf00d2 0x23042ca8b031192 0x6c61e788cb03de 0x23240d8886f104d))) (q (q (w 0x35e20d8c66f1606 0x37ac4db41ef89da 0xf8c0a28b82879f 0x2c841f48dea87c7) (w 0x14cc0d888d48b2b 0x140c52541b191aa 0x24409181d48a67 0x200e2768a8e8fa7)) (q (w 0x2cea413c4e30c99 0x1f743e487d51396 0x19e2fa80669093 0x21e43be8cc113b9) (w 0x221643e883290cf 0x1e0c33789c112bd 0x15c42c7820306ae 0xbd245fc6a5153e))))) (q (q (q (q (w 0x105c2108a531342 0x80c1ab878316a2 0x2f0429b4417825a 0x132c20b8e7f0843) (w 0x16cc27b84d1099e 0x2a7c1078df7117e 0x217a20bc0e90d4a 0xaee07b82bb000e)) (q (w 0x279220bc4170a29 0xaec4d7866f07e2 0x167410782030f06 0xd5c3528df7080a) (w 0x5d2267c4170a72 0x137c70985e5167e 0x3abc74f85b9130a 0x25d422c89e710fe))) (q (q (w 0x257c42f81410082 0x1a946fb8491090e 0x19bc26784170a72 0x384c59f816482eb) (w 0x884630898509be 0x1044e8897510fe 0x5d4337895f0282 0x1a946fb8491090e)) (q (w 0x257a0bac4170a72 0x34ac15d449199ca 0x37dc20b853902ea 0x132c21041758d4a) (w 0x14e42db85b30a2a 0x1c41a858f1cfe 0x1a946fb81751082 0xaee1bf81b082eb)))) (q (q (q (w 0x5d633781750db5 0xdfe29c80e51bb9 0x2ac220bc67912e9 0x210442f89750282) (w 0x34ac337895f0a4a 0x5d4352837f0d4a 0x1b3a1bfc66f0db6 0x10861bf817f0cde)) (q (w 0x24bc28a810f1b1d 0x343c2848cbd057a 0x108429f85bd1d9a 0x2d441dd83cd14a6) (w 0x2f64096837f042a 0x53a0bac6a502ea 0xdec37089e30242 0x5d40bf888d16ca))) (q (q (w 0x6c42f08bb8829f 0x5d4514437f8bea 0xeee43c8a1c82eb 0x10861bc823306a9) (w 0x2b6a267c61d0cc9 0x18a42fc895708b2 0x1a8428186650cd2 0xc2417089d5101e)) (q (w 0x1c34182f70616 0x38543ea87ab0bea 0x13460ba805f102e 0x5d402f83e5102d) (w 0x1d5c268840f0b67 0x17c40b8e150fc2 0x2d0c30944d182ea 0x60424b82350df2)))))) (q (q (q (q (q (w 0x32cc17045b78732 0x16dc205461d8bde 0x1c2ce85fb141e 0x1a043f087570faa) (w 0x16de0ba805f102e 0xe64485827d129d 0x16dc4ab85b30816 0x1a043f087d50eae)) (q (w 0x205c26881b10c3a 0x134602f8175000e 0x25d22d9c1410fdd 0x28d43fe45b784fa) (w 0xc2c18781b11036 0x108e211874c8c3b 0x1b8609c83f1135d 0x1be603586bd1385))) (q (q (w 0x6c4040807b127d 0x33e17b830b019e 0x3163ba87810189 0x14743b980070c25) (w 0x1dce33588408c27 0xe643c1cba30361 0x11e400d80428fdf 0x4f4358401b8902)) (q (w 0x12443040438266 0x15c472e40499262 0x223633688f88ffb 0x22fe4af8a1712e9) (w 0x1be2226c44d1741 0x1d5c37787171a92 0x1dc59188509183 0x1b449a80dc9187)))) (q (q (q (w 0x1e940be81771be6 0x8d40d840dd8dda 0x5d403888fa9193 0x175477a86ea9197) (w 0x1dc55a8b2502fa 0x1a6a2eac30b0bce 0x18ac56744c98992 0x1ffe27887fe919f)) (q (w 0x9da469c7d712bd 0xa640d848d590de 0x21e4338803a91af 0x2686336896a9263) (w 0x25fe08e823b12fd 0xea4d7c66b0075 0xdec08e89e307da 0x22e401d49c391aa))) (q (q (w 0x8540bf853d1702 0x20340d848b986f6 0x279e1e28354901b 0x9dc46a88b91315) (w 0x270c45c896b1386 0x26844a348b984ee 0x21e44d748d591aa 0x1a9c65c85bc9343)) (q (w 0x283e31584169387 0x156c18684f1166a 0xfc44e181b1130a 0x1e440d890710fe) (w 0x37542b885910b16 0x5740cb867d00fa 0x19ac1bd82150a7a 0x22e446a817f0076))))) (q (q (q (q (w 0x4341a848b984ee 0xe5420e81ec91ab 0x1a8c44543958162 0xe561088394883b) (w 0x4361bd810d13c5 0x1e40cb852b0729 0x21e44bf845102ba 0x2d94108841d021a)) (q (w 0xdec1a7407986f6 0x222e43c81190a57 0x1c5c4cd8e271809 0x1f843ef87590afe) (w 0x13b470a873b1cba 0x203c5c88075103e 0x1cee4a7894b007a 0x312c4398079169d))) (q (q (w 0x21bc4a7859d06f6 0x21bc429873b0186 0x222c0d8816f105e 0x22e4335803b0cda) (w 0x8ec1aa473b84ee 0xdec39d88b508a2 0x19ac01d810d10f2 0x267c1bf861f0cda)) (q (w 0xdfe335803b10f2 0x2ae230fc541135d 0x4641e2820716b6 0x16741bd86a90092) (w 0x11440ae888e8093 0x43443c837b0842 0x236c1718b62840f 0x28644a7887309da)))) (q (q (q (w 0x2d4c210cb7d0cda 0x1cee43c81fb0cfa 0x8b431180330599 0x21e4096837b10c6) (w 0x19f42108be70067 0x4b45be873b040e 0x9dc1bf861f135e 0x1f422842079172)) (q (w 0xc8c3b4881486ff 0x2be44f7887f03f6 0x1aa433e838f120e 0xdec3418b69046a) (w 0x22e4103812d0b3a 0x2bfc43f432384ee 0x20ec4ba86450066 0x13b45be812d05c6))) (q (q (w 0xec33e8907130a 0x9dc45c82070646 0x157c58e885e8067 0x1245be837b12a2) (w 0x22e45be82070066 0x157c4f7886a8067 0x17fc1c782988093 0xcc414ccb69046a)) (q (w 0xce103837b0066 0x7ec42f804910fd 0x74616841d14aa 0xb8e45b837b080a) (w 0xdec0248bbf10bd 0x12643f899f12a2 0x324319808f0c29 0xc3403a8cc7154e))))))) (q (q (q (q (q (q (w 0x1e459e408f89da 0x1f244ad808f1036 0x1e743d186d71396 0x2f0c2d0849b0f52) (w 0x22dc2ce837b0ae2 0x217c2768bb10d06 0xdec1ca8b3c80f3 0x31c36a8764811f)) (q (w 0x18ac31986d708c2 0x333453b87a90c62 0x206c18680750b52 0x217c2af8079011e) (w 0x57401e88b70b3a 0x9dc4c284ed03ae 0x278a03cc8b9040e 0x1242ad80790232))) (q (q (w 0xdec086893f05c6 0x25fc01981b11172 0xce103899f12a2 0xcc01d899f07ad) (w 0x21bc1eb4033840e 0x9dc01988790076 0x57449f4033840e 0x844523404982a6)) (q (w 0x23e27d87e280f3 0x2bc43bb8dab03d9 0xf14019851d1416 0x1aa440a80b7076e) (w 0x7ec45b837b11de 0x25e405240c790f2 0x55406385010cb2 0xa6433889511436)))) (q (q (q (w 0x206c5d488ef0d52 0x27741bd81fb0b3a 0x21e44c488b7076e 0xc7c7038a4e814b) (w 0x15942bd816f09de 0xcc0fd8a1b10be 0x21e44c483c506f6 0x29cc3e4863a818f)) (q (w 0x1ea43d087a30e2e 0x26140d885a509e6 0x19c44a880c716fa 0x217c2b280330af6) (w 0x29443c8989078a 0x1bfc05540a58772 0x31e68c85188157 0x27ba064c8e111f1))) (q (q (w 0x241c43f885f0aca 0x54e3368be0821b 0xca0aac66b0a2d 0x147428a81530192) (w 0x78c21942078066 0x81c00085bb066a 0x78e10a837b0326 0x75c59e8b0d169d)) (q (w 0x14740a942078186 0x81c064803302a7 0xcc1bd81e30a7e 0xbc668808883c7) (w 0x8541bd8dbd0a7e 0xec0f1808982aa 0x556019852b10f2 0x21e401d80890065))))) (q (q (q (q (w 0x60c39440898a56 0x2dc2d785ad03da 0x106410a837b0002 0x14ac353812d102a) (w 0x54c5b080c88003 0xcc0aa80890002 0x2e24017837e8003 0x2261bd8dbd0a7e)) (q (w 0xaa064c15317c9 0x2245f2866d12fa 0x21e401d80330d4e 0x22c2015c0010a56) (w 0xee41bd8153116e 0x226019866d076e 0x54e3db8d251029 0xdec0b68b890191))) (q (q (w 0x21e401d80330a3a 0x27743df89cc82ab 0xa2c219815503ae 0x64c472823502a6) (w 0xee41bd8cd10332 0x40158089042a 0x2e4c06441538a56 0x54c29f889d0c8a)) (q (w 0xee41bd80330112 0x14ac43c803b076e 0x14aa000c0010056 0x2684295402b9262) (w 0x21fc2b28d088113 0xf144b5890710be 0x19ac01988790076 0x14ac00088790076)))) (q (q (q (w 0x296052896a8193 0x2920a9c4a70065 0x14ac43c803b0cd6 0x2f92000c0c90002) (w 0x14ac43c803b0056 0x36fc1b38a8a8057 0xf1442f851d014a 0xac33d897508b2)) (q (w 0xcc04480010a56 0x2e32015c08912d6 0xdec29588150cee 0x40158215116e) (w 0x285c5c28c9a8113 0x2d9c3f281930b5a 0x26144ba80331632 0x22dc1bd867b16e6))) (q (q (w 0x224000802b042a 0x14ac43c803b0cd6 0xae03889ae8003 0xac47c814f135d) (w 0xae00081210cda 0x1b3c01d86711435 0x147400081210056 0x3b24653402b8066)) (q (w 0xec20e8211101e 0x33cc2bd8a1f0cd6 0x5bc3cc837b1436 0xac0008121128e) (w 0xae01984a70066 0x26ba03ec07d0361 0x19ec47c85ef078e 0x54c01589511292)))))) (q (q (q (q (q (w 0xae01980010242 0x2544015861f143d 0x6000812102a6 0x1a4a015c01d1375) (w 0x1fb2019c68d084a 0x185c4c2862b0bca 0x6c2019c0330c1a 0xcc4c44089852a)) (q (w 0x25ac27785810ce6 0x44ba887f1036 0x85403c867901c2 0x4337815d032e) (w 0xf7c18087228067 0x3cd471c840b0822 0x2960f7898480f3 0x1852064c0251d21))) (q (q (w 0x17bc4ba40e18942 0x39c4673414f8bca 0x54e1a888210446 0x55642a800711e9) (w 0x4460d1811103a1 0x1a4a0aec0b103c9 0x1a8451b416d8786 0x23ec00389fc8307)) (q (w 0x78e2ff89fa8333 0x7be2c5858f0931 0x5e40b586df0709 0x14e422581ef0a6e) (w 0x5ae0b783571832 0x30642288d170f5d 0x137c0b5879482f3 0x1bbc4cd8e3f0cfa)))) (q (q (q (w 0x120c3f087df08a6 0x1e6c2f0844117d6 0x1e642ff81b100ee 0x24fc21e81790bf2) (w 0x5d43ca416b88a2 0x5ac4ed417980e2 0x101c45b416b927e 0x5ae21e816b0efe)) (q (w 0x114460c8d17139d 0x7be21e88b70bc2 0x5c4488bb507a1 0x395c1cc83c310f2) (w 0x1d5c4cd87a506a6 0x1f843ef845701d2 0x1dc70a8483172e 0xf243cc879b0362))) (q (q (w 0x19ac33788bb0872 0x5ac3e081ef127e 0x11442208c19087a 0x1df40b5c4370ee2) (w 0xdb43ca41ef8ef6 0x6c4616842d0726 0x7bc21b877114c2 0x5e43e084510d46)) (q (w 0x219a103c77b10f2 0x236445442358d46 0x19bc103823510ca 0x1f040b58451002e) (w 0x1dec003877f02f2 0x5c33783d2802f 0x1f8c3bd84510d46 0x7bc244848f092a))))) (q (q (q (q (w 0x362c44d8000802f 0x122424a848f002e 0x1c49f401783de 0x5ac44d88130efe) (w 0x2e9c0d841798ef6 0x1e9c49f8b9703df 0x229c3bd845102f2 0x23043f0420782d6)) (q (w 0x2e5c70a879b01da 0x6c468682230bc2 0x78c30b85cb1672 0x5ac21b877108a2) (w 0x81c00b8779127e 0x5e3bd81790f4e 0x1020b5c4a71691 0x165c69f404182de))) (q (q (w 0x78e1028cde82f3 0xfe2103c4871875 0x18fc02b42358402 0x9de2f385da80af) (w 0x3e2096c12d087d 0x15e430440f983e6 0xa56177831c8517 0x8a14cc0e50805)) (q (w 0xf1450540238202 0xbbe2f5889285c7 0x99a10cc2270431 0xc940d842678612) (w 0xc7619381b08603 0x6c2117c22f0361 0xc5c0d8422d845a 0xc7e19781b0862f)))) (q (q (q (w 0x6c2191c3310361 0x17ec0d843258bfe 0xcbe1b981b0864f 0x6c2198c3790361) (w 0xc6c0d843338666 0xc6618c81b08637 0x6c2141c2830361 0x20c0d84085810a)) (q (w 0x20604081b08107 0x6c203dc07b0361 0xddc0d842338466 0xdbe1b781b086cf) (w 0x6c2143c2870361 0x9540d8425384a6 0x95e12b81b084ab 0x6c212dc25b0361))) (q (q (w 0x8dc0d842318462 0x9fe13f81b0846f 0x6c2142c2850361 0xdf40d8425984b2) (w 0xa4614881b086e7 0x6c2147c28f0361 0xa4c0d84297852e 0x9a613682688363)) (q (w 0xe1211ec26d0479 0x9b4300429384da 0x22e136808a86ef 0xe021bcc26d0705) (w 0x5c3e8426d84da 0x15542bb40178cd6 0xdf646485c886f7 0x2bd200bc017127d))))))))) (q (q (q (q (q (q (q (q (w 0xcbc1b5437f86e2 0x5265ef81488703 0xe0e28e84d11361 0x198a1c2c3310309) (w 0x160469a438f864a 0xc7418d82aa872b 0x94c172836a863b 0xee600e8a1c85cb)) (q (w 0xf1e4af84590a4d 0xf2630c844b0b99 0x17841e4866f1191 0x12cc4ae43f98bea) (w 0x112c6e885ef07f2 0x188449688c887f3 0x26142e285c90be6 0x112c2f0848b040e))) (q (q (w 0x186415c440387f2 0xfe4201814f130a 0xfe624584870bc2 0xc8c35383250cd1) (w 0x101e352892c8807 0x106640d8b3f165d 0x12d424584870571 0x2cfc2788b00883b)) (q (w 0x166c2dc44219036 0x21fc09d8421042e 0xa1c14182311726 0xfe424584870b96) (w 0x116429f8841116e 0x112c6e8895f12ea 0x12d42578403130a 0x12da141c407083a)))) (q (q (q (w 0xa1e22584ff17ea 0x241a203c459140d 0x4bc0a0823f0702 0x116431581650bba) (w 0x101c43f89dd12ea 0x13c44ba88b702cb 0x8c42e543818f56 0x10643b383810c4a)) (q (w 0x2cfc40d897508b2 0x13f430c84028703 0xa0c46485ca8807 0xe02141c44b096e) (w 0xfe424582831c26 0x37444af853f1082 0xa0e20189850896 0x13c43b387ab02c9))) (q (q (w 0x22dc40d8b3f0832 0x14620b2c97508b2 0x20403d8017022a 0x85c18f828701ae) (w 0x1884443862502ca 0x100c4c28283095a 0x112c6e8895f07f2 0x9a20b2c53f1082)) (q (w 0x2e2c0f68aed0162 0x285c2c3887f1d56 0xdb4477833f0b5a 0x210432f8907116e) (w 0x9a610b89750a7e 0xfd403889890ce6 0x210432f8907116e 0x37444af89750a7e))))) (q (q (q (q (w 0x41411185c88507 0x206c20c876f0e2e 0x18944c283770506 0x59422c83f90c32) (w 0x257c4ba853f1082 0x412141c44b1ba2 0x1dbc2e687170446 0x206c324841906ee)) (q (w 0x8f4486809e850f 0x175a018c5cb0062 0x2b14314874918fa 0xb0c163866510be) (w 0x12dc018832b013a 0xa1c4c284fd0d4e 0x241c22c83f91036 0x14fc42081650cbe))) (q (q (w 0x112c6e8895f12ea 0x9a44c240318506 0xfd42e5823d16e6 0x13fc04984b70132) (w 0x241c1418031042e 0x257c45b81650cbe 0x14fc420844b1ba2 0xddc15c403192ea)) (q (w 0x31204ec48b090e 0x70c23f8559097e 0x1bd43d5876b075a 0x1b9c37286eb1312) (w 0x3a41a5817d0306 0x24f44be859d0936 0x1464324807708b2 0xfe4285823d013a)))) (q (q (q (w 0x14fc4208031123a 0x112c6e8895f12ea 0x25c04c885f0b96 0x112c04984b7011a) (w 0x211a049c4ff0186 0x2c9c13d82490052 0x11645348a851ad6 0x25d204ec82900ee)) (q (w 0x27204fc98513a6 0x1f1c04f409d94e6 0x18644c2830b013a 0xfe428580930c1a) (w 0x2104018891d127a 0x37444af89750a7e 0x18343ff40938896 0x257c4ba8459050e))) (q (q (w 0x217a04fc81b123a 0x262436e83a7157e 0x261458b83990306 0x2743a887c7013e) (w 0x142c049881b0612 0x14fc420893d07f2 0x112c6e8895f12ea 0xae2049c031123a)) (q (w 0x122c2438619064a 0xe3444a409f8126 0x102c09f830705fe 0x35ac0bb81bd0822) (w 0x1bb4371874f10be 0x1cdc51980971346 0x3c941a1881b0e5e 0x1164420893d12fa)))))) (q (q (q (q (q (w 0x35c415140c3811a 0x25c0b2c81b0832 0xe9c06180f710be 0x116442082231192) (w 0x25d429f83f90b96 0x2614049891d12be 0xc42258dd1013e 0x1a6443f40c39312)) (q (w 0x4bc09d87570dae 0x10641878b010ede 0x16ac709881b167e 0x6fa0c1c4df0b62) (w 0x66c0be86e70dea 0x217c73880f503d2 0x206c04b80990402 0x4d47198c6b1dd2))) (q (q (w 0x15c404688b7025e 0x16142c184850eea 0x21fc24d893d12fa 0x2664208a170b0e) (w 0x1d34793829b0fdd 0x1e442b4809919de 0x160c48387250e32 0x1a0c2d98a170b0a)) (q (w 0x167424d84b70186 0x24c49e897d0a16 0x247404f89850306 0x21044ba84590062) (w 0x112c6e8895f0a7e 0x376204cc48b07f2 0xc1c17f8a17182a 0x25f43f58757163e)))) (q (q (q (w 0x262448e885f127a 0xf643c189068187 0x24741c483dd0ce6 0x67c00f41839312) (w 0x32c271875d0c9a 0xbfc0c18a230e42 0x25f458f840b060e 0x247442f83ad127a)) (q (w 0x18b441341839312 0x5f407a820a8337 0x66c3ba874518d6 0x29cc37487c91ad6) (w 0x1d343a887531346 0x116449e897d0306 0x30c344855910be 0x262448e885f075a))) (q (q (w 0x30c3398abe8187 0x257c29f88410a16 0x188431289891ba2 0xfe424d80990c1a) (w 0x27c4c2809312ea 0x21fa018c0310896 0xa3c75582f716fe 0x24e12c88f706d6)) (q (w 0xc9c15c8bf506f9 0xc424584870133 0x104496409f8896 0x143442f40419082) (w 0x3c7c1aa8989024e 0x216c57b82230732 0x19ec48382930282 0x27c03b830b0082))))) (q (q (q (q (w 0x37444af83f9080a 0x261429f88410896 0x27e2458031040e 0x10ac4ee899710fd) (w 0xd34111885b05ee 0x5ec37289cb116e 0x1462061c2170282 0x113404541838696)) (q (w 0x221c06b80d30166 0x205449781830b96 0x14b445b80c3076e 0x27c48e821702ea) (w 0x1f24504881b09fe 0x1c4c2458207130a 0x5ec375876b07f2 0xc433d89070282))) (q (q (w 0x1dc2258dd112be 0x1462059c53f1082 0x13406940c3868e 0x33dc2dc404d81ae) (w 0x4a400b804d084e 0x5ec37289a306a6 0x30c51582170282 0x24740ba85cb110e)) (q (w 0x282440d84ff013e 0x122c10389850f92 0x1bac3b583f90e26 0x19ec483814102f6) (w 0x112c6e8895f0062 0x2cc29f884100ee 0x27c1a48518813f 0x10204fc44b0166)))) (q (q (q (w 0x112c6e8895f0a7e 0x121c04c809f0062 0xc6018848b0896 0x25c204cc12713cd) (w 0x20c715409f821e 0x65c0ad80168167 0x54404f40c39c36 0x30c03e8016813f)) (q (w 0xce03e803281a7 0x5a0adc085032d 0x19e448a4183821e 0x1dc1858c3e8337) (w 0xc9414b419f8bca 0xc9c11b8af2837b 0x4e410d835c837f 0xacc0f641c387e2))) (q (q (w 0xca11bc5370437 0x38b406140338576 0x47411983548187 0x8ce1b9880c823b) (w 0x9a646b8ec70111 0x68c0d2868f002d 0x1ee213dc1e903da 0x17b44e9865309d2)) (q (w 0x147443842838c56 0x1ec643428792d6 0xf9c31b869a852f 0xc8c15d8a548547) (w 0xaac11688d68587 0x5a116c25500a2 0x2e0058011002a 0x243a008c58f1131))))))) (q (q (q (q (q (q (w 0x14fc6ee40159592 0xcae12a8086860f 0x2a1a3c22d0521 0x80c47643499da2) (w 0x2cc06942038a72 0x14fc10a809f06ea 0x2d1410f83488167 0xc0416640d38a72)) (q (w 0x171a10ac231012a 0x226a118c6230462 0xa3a1a4c07d0106 0x31ea1a5c25900f6) (w 0xa1c4aa43778d7a 0x3be07784848703 0xe21dbce390909 0x2ebc1bb40398562))) (q (q (w 0x39a1bbc3571016 0x2d415e43d986e6 0x13602680d5012e 0x13427f84f90579) (w 0x2d611f8b78809b 0x5a15ec0b90015 0x260098009001e 0x1a22007c6230429)) (q (w 0xd4a009c7750c1e 0x12b428242158732 0x25406b88a5059a 0xf762248cb4859b) (w 0x19a1f3c4b11add 0x32c4b740678492 0x9d411183bc8197 0x92611f82e90556)))) (q (q (q (w 0x48e0918b8f06a5 0xd3a13ac32908f9 0x317455b43298ade 0xd3e41989470a8e) (w 0x10c0b887010455 0x1cc305404390f6 0x1ec040845087eb 0x360e2800c87f3)) (q (w 0x2c00b8097052d 0xc940d841c59422 0x284422844039192 0xacc02d846a880f) (w 0x6ce0d9854280b7 0x5a159c13902f5 0x8146be411f823e 0xb5c39c8830883b))) (q (q (w 0x103c468838b056a 0xc2c53f8b270c22 0xb0a15acb970bea 0xaf406a42c38d46) (w 0xf2a15ec1f31afa 0xaee00482bb03f6 0x35f415e84fb0015 0x35dc26142d78666)) (q (w 0x1e4242438b8c0e 0x288a210c57509ce 0x23c216dcac705b6 0xbec3654425834a) (w 0x15fc53744378c66 0x10f66bc8efb0873 0x3d02065ce230195 0xb5a21fc7570d9a))))) (q (q (q (q (w 0x112603082d783e6 0x29043fb82d11321 0xf942bf86390d3e 0x5f4224881a889b) (w 0x18d46bc44499e2a 0x3622230c57f09c2 0x2fba235c0090c2e 0x1caa23ec7a90f66)) (q (w 0xe8c1cd847f81f6 0x102c2078ca70892 0x1d5c37787a510fe 0x1fdc3fa8d410266) (w 0x24dc2a680cd0322 0xf9432485490aea 0x2e741fa40cd9112 0x1b845128a750746))) (q (q (w 0x394a1fac5811b3a 0x206c60e876f0eae 0x1f8c320838f09f6 0xc6c1fa887f174a) (w 0x128c30b846b059e 0x33438f849f0936 0x6dc341897508c2 0x2104324893d12fa)) (q (w 0x19d44a883e51a9e 0x169c71c8aa0819b 0x15fc270844d0f2e 0xe3e1f2871f0ada) (w 0xe8c1cd82d108fd 0x102c2078449194e 0x1d5c37787a510fe 0x1fd46a08133027a)))) (q (q (q (w 0x15340c88a7d0fee 0x19242a48575126e 0x19e406643f587ca 0x2cfc2778c46819b) (w 0x3345d8444d9036 0x1e744e58e0e819b 0x11fe270857f0b4e 0xe3c38f89071e2e)) (q (w 0x2a52241c93d12fa 0x29cc23d44898b02 0x295c20585d30ea2 0x13ec59f898f07ca) (w 0x185c18d86410cc6 0x353c420897508d6 0x19e45d287e30bc2 0x2ec41f2848910fe))) (q (q (w 0x33424d84a309ce 0x2ec2066c67512a2 0x1a0c066848307ea 0x25446a78841036e) (w 0x1d5c14d40cd8cea 0x15b423e875f07eb 0x92c5d844838e3e 0x92e49e897d12ea)) (q (w 0x25446a788410cf2 0x33606689850cea 0x13b4241857513e1 0x14ec06e87548907) (w 0xe9407b8bb10913 0x378c42f897d127a 0x88c68b448b8a3a 0x28cc1a18325092b)))))) (q (q (q (q (q (w 0x19f4483853b0e9e 0x122c28a80e9074a 0x233c29d448b90be 0x25d41d2867d120e) (w 0x2614256c6790933 0x254442f848b095f 0x12ce33c814e8917 0x33442f855f0915)) (q (w 0xe94211853a819b 0x122e08d81088847 0x171a066c0cd1259 0x2c1400b44b5864e) (w 0x3a40768bab007a 0x1ba40358bd302fa 0x1ae03b893d0a3a 0x13843af8c351449))) (q (q (w 0x1e8225bc71f0ada 0x138471b85a700d6 0x25f41c7871f120e 0x19cc42f850b127a) (w 0x29d21c7c87f019a 0x12de25b849f0946 0x13463ab86ef0df1 0x1bf43fb81370262)) (q (w 0x118425b854d126e 0x1dc6ce83e90736 0x289c0b144b78bda 0x126c04b8483130a) (w 0x113425b887f1786 0x142c49e897d0ae2 0x17b442f86731312 0x12da04bc417019a)))) (q (q (q (w 0x13b40b041638b02 0x22a0b0c5ed0616 0x190415e84dd00a6 0x2c1419080bf09f6) (w 0x245d286d9018e 0x344e58e08817f 0x2f7400b86e50162 0x3a4092811302fa)) (q (w 0x139c1c7400d82de 0x2fc074800d04a2 0x5bc2268161130a 0x17b403b885f1312) (w 0x105c04b816310fe 0x19cc4be893d0a16 0x2fc40d400d819a 0x1bbc0be80e904ce))) (q (q (w 0x26142518e3f0ede 0x167c2bf824b0e3e 0x58c43f800d0aea 0x33403b85ed012e) (w 0x19cc4c4893d12fa 0x173c42f850b02de 0x11f41e8400d882e 0x5f437686ef0eaa)) (q (w 0x24f44be80770bda 0xe9407b867912ea 0x33400685630aae 0x250c483400d8db6) (w 0x353c42f83a50cfa 0x3344a8867912ea 0x1b6a006c00d1082 0x258a006c00d0a16))))) (q (q (q (q (w 0xf945cd40979372 0x3e1ea800e817f 0xfe400b80350599 0x1b640e982970346) (w 0xc041ea829f03e6 0x34a066c009012a 0x33b448586a10396 0xf943a68c7a8227)) (q (w 0x25d433e8907017e 0xe444c2875f0cf2 0x6dc4be86830226 0x24b4006896b12a2) (w 0x5bc24541138cea 0x21fa092c6db0a3a 0xe942b88591036a 0x14e436d416190be))) (q (q (w 0x2a0b1c00d12d6 0x1a8408180e50022 0x5840b1892d0023 0x36006896b0226) (w 0x44c072c4ad10bd 0x2542006c00d130a 0x442c5858f060e 0x56a081c6750a7a)) (q (w 0x40c25741138426 0xc64735410390be 0x18ac1ed828c82b7 0x58e31584c882c3) (w 0x19541ad826f0e61 0x318c3dc8d7f1e5a 0x13b455b8b1b0982 0x26cc4dd89850be6)))) (q (q (q (w 0x26a43b587c913d2 0x1b9c37286eb1466 0x24f44be807702fa 0x158c2ab80f70d06) (w 0x19f44838d2b10be 0x2104006891d12d6 0x1dac3d48e568347 0x15fc37586ef0e3e)) (q (w 0x1dc58d817d0aea 0x1e144ee41b58be6 0x24f44be81b48397 0x6dc4c2850b0d06) (w 0x2f40e581ec836b 0x289c5ee80c7002e 0x21fc0fa8ba515f6 0x248c3b7874317ae))) (q (q (w 0x3a428c8b050882 0x261403b85f3036a 0x241c006891d079a 0x21044b580090cfa) (w 0x2f600681a3003a 0x30943988c6314b5 0x31e07b80771636 0x1d64123876b07b9)) (q (w 0x89c11286eb0e8a 0x5f43a0857f18ca 0x13b406e8b1b018e 0x24f44be80770be6) (w 0x19f448380f70a16 0x261405e885f0ac6 0x3428e81a3003a 0x30f205ec84112d6)))))))) (q (q (q (q (q (q (q (w 0x10c2063c317065e 0x21fa0d1c1f507fa 0x241c0d181b595b2 0xc5c4c284ed018e) (w 0x24741e688450772 0x712063c00d0012 0x9ea0d1c9dd1e3a 0x1e1431089dd1786)) (q (w 0x101c00281670d26 0x241e681f515f6 0x247433e8907036a 0x31c00e898509da) (w 0x68a002c96b001a 0x2e9418f83f9019a 0x240fa83cd15f6 0x5c1548518818f))) (q (q (w 0x2acc1ae41a3918a 0x1c2c315869706b6 0x72e2bf8c631ba6 0x15fc0e586331ba5) (w 0xfbc31880f28397 0x5dc49a8a910eea 0x1ea403680730dde 0x72c2d38c6f12b6)) (q (w 0x1f343fa84b309da 0x24f44be80dd0e82 0x25ac4c280f70d06 0x155c2b1867d120e) (w 0xac4b5800510be 0x1b6c42080bd001a 0x2cfc51d4005925a 0x136478740bd9036)))) (q (q (q (w 0x5d403889068397 0x162c2c785fc83a7 0x92e0e9892c844b 0x99e0068251923a) (w 0xcc0c14005800a 0x25446f181091a02 0x19d4019c16f0a3a 0x60e002800d123a)) (q (w 0x289c627816100b5 0x53c4ba81fb02f2 0x378c33e8907130a 0x16e225851d02de) (w 0x16c43f858114f5 0x5c4ba867d120e 0x3404289810f0cf2 0x14744a88de30212))) (q (q (w 0x3448e800502de 0x25ac0c18675130a 0x3600689890056 0x15944a8848b10bd) (w 0x14744b5800d0aba 0x24b2002c00502de 0x99c002400d82fe 0x131c3a480f2800b)) (q (w 0x1fd43d88da30dde 0x37466687a90f9a 0x13b407b862b154a 0x1014002893d12fa) (w 0x2ec44c2814f12ea 0x19e44b5884110be 0x3b2c5f1892a80b7 0x59c063881b167e))))) (q (q (q (q (w 0x7d42768afb0346 0x53c3158add10fe 0xf344c2800512ea 0x1b6c5d8867912d6) (w 0x16e496884100b6 0x249a063c4050055 0x24b2084c44700da 0x2b5202dc05b018e)) (q (w 0x58640d8b3f09de 0x31ea0bfcc310fc5 0x4cc03686bd1bce 0x264c21f817d0e4e) (w 0x1ea4377875709da 0x4f41bb4183954a 0x1d0c07d83e51ac2 0x60c55287a90eae))) (q (q (w 0x24f44b5891d130a 0x16c420800512fa 0xe3406f89948307 0x10444c9817d05a6) (w 0x3dc20587030382 0xc6442241a3874a 0x3341c38597038a 0x24b400481f3174a)) (q (w 0x1af406c813110fe 0x24f44be829b0d5e 0x261455287a90eae 0x1b4002891d12d6) (w 0x5844c9817d007e 0x1b3437d81a310be 0x2a943d487570dde 0x25ac48e898509da)))) (q (q (q (w 0x336002897d127a 0x38dc0a781bf002d 0x4dc023887f1b36 0x3acc01e806502f6) (w 0x241c06680fb01da 0x1b3437d81a310be 0x2a943d487570dde 0x25ac48e898509da)) (q (w 0x1b6c002897d127a 0x11e420805b0306 0xe9449e897d0911 0x210442f80f7123a) (w 0x168c6f98bce819b 0x1d543d487030816 0x1b9c37686ef1466 0xf7c0a440d9874a))) (q (q (w 0x1d3c381840b0822 0x1bdc37a89cb0e66 0x2eac06f81c10de6 0x5dc0be803f00da) (w 0x2b4c1d28a2101b2 0x25f4002851d01ee 0x33448e8649127a 0x25ac420805b10be)) (q (w 0x139c1db403f808e 0x38c42d48cb705a2 0x1ea452e89370816 0x1bbc4d489cb0eaa) (w 0x3361f286e50dda 0x31943d284e70b51 0x102c55189350eaa 0x1b6206fc3e51a72)))))) (q (q (q (q (q (w 0x206c2ba84e71dba 0x208c2d185a9196e 0x4c6004893d12fa 0x29745ef813d0f0d) (w 0x1d0c4e58e311ac2 0x4c43d4879d0eae 0x3b406f83a30736 0x2e9422480e901f6)) (q (w 0x21fc06686731312 0x24f44be8005072a 0xfc5d8896b123a 0xfe420805b008e) (w 0x1dc5558c291255 0x210400285f309da 0x1b6c4c2803f12d6 0xde40b48520808f))) (q (q (w 0x21fc48e81ff0796 0x262452c80d9003a 0x15c437786730f52 0x58403b81cd02fa) (w 0xfc49e897d000a 0x210407b896b008e 0x24b202dc85f0012 0x2474023805b0442)) (q (w 0x16a4270842081b3 0x1bbc3aa87a90293 0x1dc0e6817d0dda 0x36449e897d000a) (w 0x36601f896b1082 0x247449683cd0771 0x5a66198a5882c3 0xe6c3aa87a50261)))) (q (q (q (w 0x37c56f86f90746 0x33649e897d019a 0x1d443d081490b45 0x3344838e3700d6) (w 0x75c49e897d000a 0x4dc268406b925a 0x21fc52c81690f52 0x25f4002807700d6)) (q (w 0x3ec0768161127a 0x210402d80d901d2 0x1b6c023803f12d6 0x16f2023c24b007f) (w 0x85c29c821f1c26 0x11e023891c80b7 0x2772035c0090555 0x241e040cd8012))) (q (q (w 0x3ee00487da81b3 0x294a098c0091029 0x2446341378012 0x586004848e8293) (w 0x31a20b4c0091699 0x245cf41838012 0x7060048e708347 0x18120e2c0091089)) (q (w 0x2436c41ff8012 0x99e0048694843f 0x14ba12fc00904bd 0x24616426f8012) (w 0x9960048264852f 0x2ba214dc0090625 0x240f042a98012 0xaae00482c083c3))))) (q (q (q (q (w 0x2bb215ec0090795 0x2417142c18012 0x54e004815285a3 0xc7213dc00904f5) (w 0x241a342d38012 0x8b6004822c85c7 0x11a004c0090491 0x263a072c98501ca)) (q (w 0x29c20584df1796 0x1d343e289c51036 0x25d40a7862b017e 0x19f4483867907ca) (w 0x11c4a88539044a 0x39433a803f130a 0x8940084047925a 0xfc36d80118a72))) (q (q (w 0x247201fc92d008e 0xce33a803f0066 0x18ac1238a870d95 0x289c28940478be6) (w 0x86a053c1590a6e 0xa341ed80a70a6a 0x7ec33c89750c56 0x378c4c285f302b2)) (q (w 0x147401f816f12a2 0x16041f88b94814f 0x13b400280a710fe 0x165d8898512d6) (w 0x29e4d98cf5086d 0x247401986750009 0xce0878348800b 0x1442f84991309)))) (q (q (q (w 0xc7c14740058cf2 0xfc006891c817f 0x19cc0818988801b 0x14006803f000a) (w 0x36496802b000b 0xa3c09b80350529 0x61c1548435031e 0xd61918211010a)) (q (w 0x1d3c51984950685 0xa072c3a50a76 0x392001c0f10202 0x9344d48003064a) (w 0xf9429d8a570e9a 0x5bc49e851d1442 0x217c1d28005007e 0xe9433989891286))) (q (q (w 0xfa001c00d10be 0x25ac006892d0206 0x19e45d889750006 0x1d418680468007) (w 0xfc0928002800b 0x64c08583488007 0x78c49f400d832e 0x30e4035403f8146)) (q (w 0xb32051c15b01b2 0x28c06c8301045e 0x2822051c09102b6 0x1e8c38b8a730f92) (w 0x1c82072c7a90f42 0x90c54340f1898e 0x9e2081c27705f6 0x582085c24317be))))))) (q (w 0xe9429d412582f2 0xa4413588d682b3 0x61e125896a82c3 0x18ac3d580b516e9) (w 0xb588b2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,12953264180),(1,14429388853),(2,4169428084749983096849),(3,139102516093015),(4,49185310210178036726575789556455833641),(5,14631420108),(6,534845713462651804549718122536),(7,1139505824017817640),(8,1139543211977138389),(9,65804493416521889230372855713733558332),(10,1139534415010627648),(11,9798992004),(13,1012734087889932557149410598930),(14,1157564208629350464),(15,99143871166979902219583558),(16,84634842762101855451463685),(17,15384854802590412783621),(18,558512880690389039),(21,139104395132992),(22,954846144130785364),(23,972894627769163909),(24,1013429227465842808),(25,7859002108066067292200),(26,42540427911492468200993247732295671848),(27,127557577244821),(28,13577312602188096708653),(29,138548733771828),(31,3732357079460383908115780153254008),(32,1040415084860071989),(33,49183545378065376905500901325257498645),(34,153934245339143),(35,34155954870271861999345672),(36,968358042658701432),(37,129659876868988179732037639),(38,4868335443787030466444542472159367),(43,8892371079507343696007),(44,1589806406750773265),(45,77379554458560467305635960),(46,999917878961823879),(47,16979255381),(49,3800452665380647936007),(51,10921017483819036778503),(52,299613529878641466431978577945),(53,12483674284),(56,139103321989303),(60,15090877862453650563113),(61,79723788034088),(62,84121834545192),(64,79723788017704),(65,84121834528808),(66,84122371432488),(68,8560118003803140194344),(69,684622468900487209),(71,8892312543159427145848),(73,17357383860976681469490473640462549336043456790568),(75,1139537160098857056),(76,7859182271294428389428),(77,1720501509546713150),(78,8539151965798574574463154324316185),(79,65289853441460719838240915),(81,344405636707519212592261987518032913670184),(82,8854977647815519092798),(83,508960087898185769),(85,589386673684719498422297142695471054200836),(87,14462598659850004193286),(89,8301994206005082398760),(90,124828380101250448599343191),(94,43525757193132034451095577),(95,58337459945912690623447080),(96,14647106643980540108804),(97,65289853400928323191906440),(98,3657474676673783328104095951376663659330158608),(99,139104395731064),(100,14093870985195928944687),(101,4103505915361204206561449716473930502281576494),(102,106115691282591),(103,3245547058904539065788997959163953),(104,515044717463179285298995593348),(105,9445818456958974992544),(108,139100905914525),(110,1062184593820041681650153889812),(111,2150175606162427542832904564580356),(112,4575283467173465800748),(113,3579060199205053472785),(114,1589832797848412177),(115,963871485595402292),(119,2292174755704676234238833057022001),(120,122115601589004097561149484),(121,500914421684389411279827512961182669799440),(124,64382236586409380491083889),(125,103915527053364),(126,1589821251701121029),(127,3468379745757778141209),(129,34155991790795351010910216),(130,89464680084040120937947153),(131,25388475337673277540737030),(132,436895895045480453),(133,115463336714119711488811016),(134,6715326497341697884257),(136,6936696435076882391092),(137,68010047175509187746734120),(138,117107988783156),(139,846763051877277829),(140,86321931657268),(142,6936804518167793008680),(143,959350843269857414),(144,117108257234996),(145,846764701413056564),(146,7969961827572535935108),(147,117108525670452),(148,117107988668468),(149,508963387104223273),(150,8855482107601922080820),(152,106115557081140),(155,139101174472878),(164,139100905914420),(165,13577312602189103489072),(166,210014103412795),(167,15435964521),(169,49185168260543073919267541683194372104),(170,1139528363938881564),(172,1441187618577883165),(173,52896408282395678191190056),(174,57429880105955486069825671),(175,4169401060404111065148),(176,574473698252265859756737200168),(177,4169450606599632191550),(178,356563003258210531553063698457),(180,959367887377899572),(181,68177841971287),(182,139104059891764),(186,139103321989175),(188,972895730904850567),(191,4888600517998891772894538535895160),(192,1139537705760907317),(193,132504104681649),(194,76170222711481077169332276),(195,106110925930549),(197,138546787024920),(200,51681207705622),(204,1139528365683712054),(205,118210385723456),(206,9334881253798960111668),(207,34155954726160522683949081),(209,959376132037197876),(215,2150158270771006118226982751887364),(216,8560081975006121230376),(217,8215069172474769598030258324578310),(218,711634718332420151),(221,2454434036766015504572192984989721),(222,8892159402627604480040),(223,127007888285736),(224,105015642783903),(225,60476830769177),(226,140754468323485),(227,138552894521446),(228,1585384727182581852),(229,8228180198765087563912),(230,3579091739244912386068),(231,623979814585573784367605579829),(233,139103321989240),(238,508966136084504593),(239,1139534415145074774),(240,62871263923448669401227409),(241,6789108968389319204997),(243,14499438108649850052614),(245,436899747228737561),(247,139104394575912),(255,67102135271649454511538321),(257,9445746393867244544159),(259,1085494518420775117),(261,99143871166979901547937796),(262,7822243730107432730708),(266,90169886089268),(268,51509734987502575441508606129801043986),(270,1044951674131873844),(271,9334836215053907296401),(272,139104395731101),(274,123710025162965),(276,7139717697535322645810782765695020),(277,732948758678933967724783665156),(278,574460400068223072287630721064),(280,139103791587368),(281,84122572062760),(282,1153045213557809297),(283,569519521424225356599547650198),(284,11611185204),(285,11074052148),(286,774709854475821097),(295,10847144907794660253702),(296,123703111712821),(297,100617059360808),(298,96218475716648),(299,127005338427432),(300,100616522227752),(301,127004801294376),(302,71938096854073946101915783),(303,626470506182254208714066264209),(305,132506654711860),(306,12819341489),(307,9335137974922383663249),(308,574473698252265853157117050920),(310,864792845494951977),(311,106115691372596),(313,194070312574998),(314,95118293106740),(317,549702807765541161659186462852),(318,227056735281239),(319,91820295004200),(320,3800466176181140906009),(321,61147003104702564999823963386265567273),(322,101715899654184),(323,15033172055),(324,828762947890700311),(325,468427693399597064),(327,6789194543930004275240),(328,8560118009300832780328),(329,864792845495762985),(331,139104395731121),(332,633901772974213054942915207252),(333,132503634845841),(334,307041168638452088749129302044),(336,154488296628246),(337,210013633650735),(339,544992733879058492),(341,8892344059559383654452),(345,1261038134314082312),(346,3568522146194199704781758778431131044437704710),(348,1062977070039736526),(349,9335137974920773050408),(350,9335137974922450829471),(352,869295344537747508),(353,9335137974920638832680),(354,1135039063063625924),(356,882800645459124372),(357,1265568123831263254),(360,62871669760841433184608308),(361,132503634845736),(362,562985691509088278),(363,72845824128356207287140392),(364,128461577598984191853649967),(365,519969071015459071414569056472053036974111),(367,14094960851357212065870),(368,1139542655241158743),(369,574460400068223070638363279400),(370,6789226075175448133672),(371,131957436039345),(374,7969952812125265592372),(375,4464607518425933602857),(376,1076465876877131958),(392,1013427027301343385),(395,106114751782952),(396,97318524297256),(397,132503030849576),(401,132504104607784),(402,16175145000),(403,15638257704),(404,8855283933276137373748),(405,52896666505286962776145960),(408,106115287646248),(409,132503030603816),(411,4464580496828169379881),(412,4575296993365510701100),(413,12214509622),(414,226506979418206),(415,117110337478708),(416,53332488495135),(418,103916265316404),(420,689131016530862120),(421,55617340003327623834951720),(422,103366442385460),(423,54502891636643133790848298896300081193),(424,101166076821556),(425,103365100077108),(426,846777896022474804),(432,279793189258058012312113192982),(433,16980517057),(434,60480052535383),(435,101717107744808),(436,12281905238),(438,106115288719412),(439,101717106917416),(440,101717107744820),(441,101715093651496),(445,1585335794821455903),(446,127556502585384),(447,959370087005102132),(448,15034138720),(449,1139477232621379639),(450,76170222711448091618607144),(453,210013902258241),(457,299613529620247432313098706969),(463,238052656554043),(472,14020088508101261893661),(473,1139511321576022068),(477,1153060609002577972),(478,842263300809064500),(479,139100906020916),(481,139100905775156),(482,106115556941876),(483,103371053324002928567246873),(484,1085495067840979108),(487,508963387104280636),(489,140754468184116),(491,14228103288),(492,963854438668599336),(496,122113314206249757130022941),(497,3210026233041367851037),(499,1135039063399112893),(502,1736829),(505,68010047175509187411091508),(506,15976699884211450421301),(507,1139516821147476115),(508,1080944184649654312),(509,14362320982),(513,8892123368331013423144),(522,309519165997544756919495245870),(523,14429388902),(524,99137230411186905348096025),(526,72845344589571485041041544),(529,423374102792151069),(530,62568921770066171340759190),(540,508960089576169534),(541,40047537162667575893057693577821429896),(542,153825244086834827106141743308082040487980),(552,131951194325124),(557,51682885181447),(559,127001646604351),(560,56631359037502),(563,9445818456959444295825),(564,117661570228367),(565,139104395575453),(566,16913170552),(567,1657456611449176161),(568,53171412006152339592386521244270780445),(575,6913007695),(578,15053020595190753755202),(580,2150175598304372799328918849134612),(582,113949818828313847023517751),(584,12618536782715201241110),(585,1139514613868953628),(587,1860034479222349849),(591,2515281262251981731508037960089628),(595,712789),(596,126034501605920164077404172),(597,8052413747579061154962553893527577),(602,129757875568680),(604,4169256927622238248980),(605,193520556761167),(606,9298118361792853803060),(607,1612345848116158543),(609,7181353014),(610,227056735150159),(611,210014103363639),(615,77380587593335930254631088),(616,8782545821619176133271723962417158),(617,549703412597462412191520178318),(626,2398346971950914674708),(634,196820165517399),(643,3579082729298824781846),(646,37783101119874337782046742),(648,138552693170260),(651,14228062295),(655,1080963974248079414),(658,1139537709519003701),(660,3468379737509561810964),(664,131955623403632),(665,9445818456959444312209),(669,175926223011895),(672,139104395730996),(673,122414069709916001290829830),(681,9445746396066468855967),(693,116561118437440),(697,563003285842878534),(708,2150173131189928875084353894891550),(714,47833118375967),(729,463918594737496089),(731,1860113097995198551),(746,34155954870277359087591444),(748,4464607518978239553577),(769,1000352269977598010409148071965),(776,10921017453581997211673),(777,83571004596248),(778,4575283464424686731308),(782,4564076997165470506666353974755377),(787,1135039063399170220),(791,2150175606465101724096830399414301),(803,131407076245678),(808,15680241429891399680048),(811,986392784616775839),(813,1585329197751697495),(814,1661888742619406423),(815,463918594066292761),(831,153823748441598908100136994111855739969542),(856,1751936540138848260),(857,1396146123605008409),(858,14363033720),(859,20771337607270500553677534112361201693),(860,72845455256526777952116878),(861,1585335794821365789),(862,1823994134176776196),(863,262474118076930293647676858374),(864,1842008532686258180),(865,3514711),(866,1878051627853185044),(867,3837283092686849622024),(868,31435871731111196889497625),(870,3547445),(871,139102583947384),(872,1769972931565568044),(875,3547409),(877,14228062261),(878,11806479192864413949969),(884,3449113),(886,3514649),(887,3547417),(888,3318043),(895,3547423),(897,96725429056282854917644313),(899,193520556818511),(900,119696643127111072944242717),(902,3350823),(904,13023869716791220813832),(905,3481897),(907,3547433),(909,7748157799204035806095985504518210),(910,1783483730447679532),(911,2515281262251981731506388558430236),(912,1819512527466643500),(914,14942340130748496445506),(915,1261038133911388167),(926,231451358846998),(929,3547447),(932,1261037034668236817),(933,26296534901072136656592904),(939,3547457),(942,3318085),(944,11990775497364351410180),(945,544992731194376212),(949,3481929),(950,279807698139001511263187812377),(953,10201571352),(954,14610298737421724516418),(960,2271892347914856037619194541916176),(961,103366374359080),(962,16980082861),(964,3468379728164115685401),(966,3579060201952221798408),(969,170427993694255),(978,3514721),(981,3383655),(982,3449191),(989,51681409089596),(990,207265324343351),(996,3481969),(997,8301967182756440096913),(999,8301994186211859808392),(1001,6936696433976565342260),(1003,117661972242518),(1004,12101573075742046683204),(1009,119860593524856),(1010,824242854582845560),(1011,3416445),(1012,4169401057655331938335),(1020,3579060207449377243144),(1021,725163654659670032),(1022,122603667595361),(1024,210560637919254),(1025,13577348635934931648609),(1026,7859051652060552429701),(1029,1491011),(1030,101165002293288),(1035,9335016377178527531072),(1036,138552828133500),(1041,193520556802065),(1042,13208364209916567019527),(1044,12101528030948404568089),(1047,548888),(1051,129756667355188),(1054,1477237858758156356),(1060,1697919188905623599),(1061,53332153065494),(1064,10920936392636995239961),(1069,31433842382078812268707848),(1076,2398355975300804952081),(1079,118211795427380),(1083,193522435891277),(1084,139101174472756),(1086,10201243672),(1089,508963939410231334),(1090,14228324376),(1091,138554573168781),(1092,56628540022791),(1094,116560447348790),(1099,3579091732647842619414),(1103,479136350120297424051801881389138249302020),(1104,71939646448099337735315495),(1105,436896996973273110),(1109,436896996973273113),(1110,1135033558257049705),(1111,1720437186572705854),(1113,1441220604597739537),(1118,34156213174255429009989680),(1119,1035945570093375582),(1121,3800276999706077503508),(1124,11073388584),(1125,1139534415145738326),(1126,2150175607069490846926199471661060),(1128,10920940892388331790341),(1129,14363033686),(1130,828752501658509364),(1131,8560118009300698333224),(1132,53330005188633),(1134,14228652096),(1135,14295400517),(1137,544992732268142614),(1139,138552828133461),(1140,60477502095415),(1141,1819512527936544812),(1144,7637807818416556556438),(1147,855785096552194183),(1151,126458266435638),(1152,1139537157682937943),(1153,126458065264742),(1158,959372835784204340),(1164,1000345016090395721732169203716),(1169,12101573076292473487368),(1172,35738154885142),(1173,3837359667078345818120),(1174,16912416821),(1177,12885598272),(1178,14647012062339038109700),(1179,210013231210558),(1180,544997681681367081),(1181,1261030437598470149),(1183,80273342496888),(1185,463906499774046249),(1190,15089733919008555704326),(1195,1139537163924217958),(1197,210013029621815),(1203,59847953106111429574983815),(1212,127557644099636),(1213,175926223003677),(1217,1157564208629153856),(1221,123159530381408),(1222,520009944837184115238220122572245734637612),(1225,3579082725447514112020),(1228,3468379737509561810952),(1229,3514697),(1230,12618009843414641926169),(1233,3383639),(1234,1013428127953821748),(1235,479138177808791629520348145696749822427164),(1236,3383607),(1237,2287643984011888607240),(1238,154485544902678),(1240,1139533865389334624),(1242,1261055728110739476),(1243,210014305050686),(1245,17181942001),(1246,60479448473670),(1247,123709353566356),(1248,423386195406536724),(1250,1441214007528054801),(1251,23019110462),(1252,118761551274036),(1253,3383679),(1256,5838921759),(1257,13577312604388663361577),(1258,1067469668241768532),(1259,9297884160865784561694),(1260,123159731503158),(1263,968361341596360756),(1264,113945427931266051492814896),(1266,725145517147291678),(1269,833250051756654632),(1270,1139533865390080096),(1272,508963389252026448),(1273,423386195674996755),(1274,111225640025578959729721392),(1275,999886538988003475),(1276,3416405),(1279,77380144799411770892738717),(1280,2892097),(1281,176478126587984),(1282,589329584920166268654061821960),(1284,111233277801785856627122193),(1286,57429843203460139597349006),(1287,118205553975407),(1289,67101249760377172994998414),(1290,508963387104280624),(1291,62129319952471),(1296,436884901539864605),(1298,436893148682518559),(1301,959370085729984564),(1302,1139516820878950452),(1303,3579091732649453535280),(1304,227056533643319),(1305,3416373),(1308,18777455051249496808386898365258080264),(1310,1139527816062410804),(1311,188023401308247),(1313,37222724788103240020365959704943403144),(1314,72845455265533977341075592),(1316,67102504287595721525436558),(1318,227055460081686),(1320,53332153073686),(1323,35738154885158),(1326,170428664832038),(1327,2629929),(1329,554661822473859659052858130574),(1330,51681409089584),(1331,15839592485),(1333,3137879),(1334,4169256927623177904150),(1336,227055460081734),(1337,3449161),(1339,3837359667078345834504),(1340,3837359668177857462280),(1343,1441214007528095785),(1344,262470492258846274375257702404),(1345,1139516820879081524),(1346,3449129),(1348,3837346153530684653636),(1349,188022998622278),(1350,122060488827037),(1353,31435871632023758280400904),(1355,549703412597448901392638066830),(1356,1139528367697559616),(1357,51681409032230),(1358,4169401060401426366472),(1359,1153045214162182304),(1360,194068164886588),(1362,193521630584924),(1364,4169401036213244305413),(1366,1585329197751713809),(1367,1261030437330010129),(1368,3800421121490753363990),(1370,4169401048307872243732),(1373,2150098845719558013830939430526982),(1374,381133864561195213698560981336115002925074),(1375,117111142981684),(1376,118761551274131),(1377,176475978784806),(1381,103908211351590),(1382,5645361291824506896504),(1385,436899743067701265),(1386,3579082725447514095624),(1387,139103791587492),(1388,53331683106847),(1391,1261038134985170951),(1392,175926223011871),(1393,227072774250575),(1394,11806425149670160588817),(1395,2398355979149095649300),(1399,20771479616327491572077829284180713516),(1403,2398346971949840908296),(1405,7859159740101816459411),(1406,869298640253255708),(1407,4169428084751660933151),(1408,3837283093786361249800),(1410,14295400581),(1413,716158662482231443),(1415,8855139752659871146012),(1416,594278926303732231058777817224),(1417,139104396042404),(1418,8080520668986331078804),(1419,1441187618913329169),(1420,100615582687284),(1421,4169401061502011777044),(1423,1441220604597764125),(1426,4169180355983011160084),(1429,1139516819603882036),(1430,1008872294812803159),(1432,49185168203596018723410627093334376484),(1433,210014305050718),(1439,79172890468361),(1440,103366441467941),(1443,1585335794821480477),(1445,8560063959507563290756),(1450,855787295844065437),(1451,8301904114219379490868),(1452,633898146196763212205050273912),(1454,16913170553),(1455,118761551667348),(1456,123709353566260),(1457,1080990368634101844),(1461,12101951383609444933640),(1462,12101573076290526978065),(1463,8892344072205176938656),(1464,1585320401255981085),(1467,544992731194359816),(1469,16980517052),(1475,391848905736060959),(1477,67102172214685994126139542),(1483,66523205148692),(1484,34156213156237182209867824),(1485,227056735281214),(1490,120410952949917),(1493,212945636025492529259076435972),(1494,53332421550142),(1495,1396149973036507155),(1496,14429388854),(1497,3088681),(1498,193520556793885),(1499,139103791587380),(1502,4169428084752466444350),(1503,1139511871331835956),(1505,1004420928095117432),(1506,14942159953224739758086),(1507,4888652519338559649412119413268620),(1508,227054990139423),(1510,3837283093786361233416),(1512,4169428079253095915537),(1513,153934379556886),(1514,869283249304879120),(1517,9445602263833278414911),(1518,968361341193584760),(1519,25635987503),(1522,14228103252),(1524,16913170516),(1525,25233924199),(1526,1261054627659587589),(1528,138552894521398),(1529,138546787303478),(1531,14295277620),(1532,101165002367028),(1535,4612122915425703157785),(1536,168797668150216573936684183442075429158916),(1537,7748613360533734592657328120717320),(1540,495453140528119846),(1544,12101532530699875459097),(1545,1441187617906696221),(1546,175930249584699),(1547,207993875794555024665588318212),(1549,508963386433019926),(1550,12101532540045589946385),(1555,8120721449),(1562,14905446628855839596585),(1563,1477295590098141252),(1568,702630269400129597),(1569,238048629997628),(1570,10921224649951181832200),(1573,66528037576735),(1574,2398355985746165399560),(1576,227053312335894),(1580,10921089541962360733732),(1581,77380144655278989489987729),(1583,436879402975092761),(1584,77379554427030319830114424),(1585,14942340134597927993410),(1586,14610298741271156064322),(1589,1787965337627672585),(1590,66528037576796),(1591,3579091732646768836616),(1595,122113314174702019078856733),(1596,544992736026787920),(1599,7564011834922329342097),(1607,1585329197751574557),(1608,1396151622303997977),(1609,1477290084553752584),(1613,86869472436311),(1614,7674638256168252850309),(1615,981899631557910648),(1617,1585329197751713884),(1619,193520556818449),(1620,9335137992517187002513),(1621,515044718533180521813973803150),(1625,16980517089),(1626,812187197062890234389511913540),(1632,140754468438189),(1634,227056064118871),(1640,7969822190145161560199),(1646,1585320400987488287),(1654,123709488275604),(1655,227054990180374),(1656,3800466176181140906025),(1657,62129319977047),(1660,563003285842878486),(1661,9335137996365679403184),(1662,1540278906014588953),(1664,14497259653),(1671,118761551700173),(1674,25233924209),(1675,139104396050596),(1676,119861063303365),(1687,13577312605488242237457),(1688,16980222140),(1692,292768064666525718),(1694,1720437186975244343),(1698,153933305790481),(1701,1720428389808480311),(1706,123709353599129),(1707,188022595969046),(1712,170428664832022),(1721,111225344864159681416273961),(1723,210014103412791),(1724,495449291633590334),(1725,170434436251703),(1726,72845344589573134576918664),(1727,262470492037476332793527459884),(1728,118761551274117),(1734,131956831363177),(1740,3800466176179530096665),(1741,4169432588352093732872),(1742,53330676514847),(1743,1261030437329993745),(1744,1612350795985772582),(1749,716156463525953656),(1750,163281839251494),(1754,111225344855152482161532969),(1758,68009936535594184767340680),(1759,117658348167263),(1763,72846599139315178533879943),(1768,123709488275652),(1769,61147003104704681136571173945312116802),(1770,999917878961578119),(1773,122113314206249757130063927),(1776,193520556818509),(1779,14905446628856175190060),(1785,193520556679197),(1786,116558434082840),(1797,11806425149670295044137),(1799,210013633912911),(1801,1013429776952729720),(1802,25233924137),(1807,1265559328208117785),(1809,13577312605488242360365),(1810,8302003224201131196575),(1811,89464975227449398050234376),(1812,111225344864159681416372293),(1816,175926222970928),(1817,15089828501747556081668),(1819,959367336615452819),(1821,176478529241175),(1823,12101532530699741241369),(1825,59243416400319521383055493),(1826,1697913688730034217),(1827,2535563670948496279326200072478766),(1830,3468379737509964488712),(1832,227056735281246),(1838,66528037576798),(1839,14905446628856040955950),(1841,1459217412196442116),(1855,123709488275589),(1869,4169256928720676110353),(1872,1157557610485874752),(1876,68010047175525681025196180),(1877,824246153117728888),(1878,702645112807268373),(1879,1013432525396369528),(1882,752181411314696312),(1883,508963938336628744),(1892,194070715285591),(1896,9445818456959042035872),(1897,8080394567646874599564),(1899,391851652568784904),(1901,4169401061503622692881),(1903,15503130678),(1908,4169428079253095849992),(1910,103371459584775843195052054),(1912,591805161882311353947127013526),(1913,12101532540045590077457),(1915,67103020796430335752716433),(1920,170437120548886),(1925,10330568524684251570196),(1930,153933305774097),(1931,12281905254),(1932,1589871281829560407),(1933,111225344864159680141066285),(1934,512564606734553706001419346056),(1939,14906410425567597305916),(1941,14905446628856040898589),(1942,14905446626656480772125),(1943,596749970605233053198351302801),(1946,175926222905385),(1953,1860039978256883737),(1954,7674566190327676338225),(1956,963887428447404129),(1957,13023761630398553096200),(1966,72846488539946319787450513),(1967,227056064143447)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2612788 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14940e98b2d12e9 0x1aa0c9c00312be 0x64c48e4197834a 0x1eca0c9c9851312) (w 0x257c4be84f507ea 0x161439281930006 0x14944ba8985142e 0x25f4001895f1312)) (q (w 0x38a43ec4193927a 0x1ec43d5899b0f8a 0x18ac0c985d709d2 0x14944ba814f08b2) (w 0xc4af89851312 0x64c2c18a168327 0x26144c4852512ea 0xd820c9c00312be))) (q (q (w 0xbec0a083ef0482 0x64e33981928423 0x270210dc03116bd 0x116c4258485129a) (w 0x90e0158192845f 0x24fc478825d032d 0x2e435c8c9d1d56 0x90c496419789f6)) (q (w 0x121c27b8c608487 0x92e0188b6e8493 0x1b92126c25112d5 0x3b243844251998a) (w 0x15ec128817d18d6 0x24f4558813501ee 0xc4af884112fa 0x371c1428d1684a3)))) (q (q (q (w 0x94c05d82f506d6 0x11ac75580170802 0x1b3c56083251b02 0xffc5aa425d920e) (w 0x97418d82d301b2 0x26244af8281120e 0x18416b8b3e81b3 0x217c33980d884bb)) (q (w 0x25ac2a2819304a2 0xc4ba88410486 0x76c16e80ac81b3 0x378438f854d03b2) (w 0x25f449e884b0a0e 0x378411740ad8afa 0x1e7436980ad19f2 0x268c03981e70dfe))) (q (q (w 0x116c07f85290f1e 0x15f43c4899d0f1a 0x116406c887f0276 0x257c4be893d12ea) (w 0x104420896b0006 0x732020c00312be 0x139c24f8485129a 0x28fc268878e80e7)) (q (w 0x266453c813500e6 0x1164253857b08b6 0x94403b85ed0516 0x24f44c4852512ea) (w 0xc121895f12fa 0x19cc020896b1082 0x1af40d080228083 0x23ac2c183df0de2))))) (q (q (q (q (w 0x1bb451987550e06 0x313409f81350dce 0xe9407b8ab10e92 0x14944ba897d127a) (w 0x206c59f81d712be 0x10400185711952 0x8e12188410326 0x217c54689ff16b1)) (q (w 0x64c02086a10046 0x257c4c48c9b0ae2 0x29c437240238006 0x191c2678eae80e7) (w 0x8d41998ca9148a 0x206c03082010a06 0x3dc039874902fa 0x104350884110be))) (q (q (w 0x14944ba84590326 0x8c001895f1312 0x3abc54687e2815b 0x3641928cfa81b3) (w 0x2b40e282490636 0x26240c980410d42 0xb3c72f8ae0815b 0x3b40e287570d7a)) (q (w 0x14a442f878f00da 0x1e241e3845b1332 0x24f4056887f0276 0x1a84420824312fa) (w 0x25d422c81930082 0xc4af89890a4a 0x1cc0be40ad8046 0xc4af885f01ee)))) (q (q (q (w 0xc476840739082 0x1a840fb824901b2 0x364726887e81b3 0x8c056807700e6) (w 0x1494367897508b2 0xc0c9895f1312 0x8e33980411082 0x13b40018a5112bd)) (q (w 0x1ac1fb84508083 0x177c56b825704b6 0x63a039c327037e 0x1cc2ef8dab04fe) (w 0x1ce0fd8327037e 0x63a020c0411309 0x2b604281170fca 0x177c087825b002d))) (q (q (w 0x1ce0df832700e6 0x36653184d508d1 0x102076ccf31e2d 0xae33989890056) (w 0x10bc2198317026d 0x7942a782b88083 0x1a2c179864303da 0x135c0f640f7826e)) (q (w 0x3dc21582e709b6 0x33406c80730082 0x7ec36783270462 0x33cc4ba814510fe) (w 0x4bc4c4895f130a 0x10600180230b3a 0x3b7a039c349031d 0x261467989750082)))))) (q (q (q (q (q (w 0x329a020c00312be 0x51440d89071e32 0xaec161887f006a 0x26242bd8041003a) (w 0x27ac015812f123a 0x19cc001895f0046 0x17cc0728aac806b 0x106001895f0af6)) (q (w 0x188403586570fc5 0x3c7409b86930f0a 0x3660fd89891486 0x36420f84270d21) (w 0x330206cc9890b3a 0x36420d80cd0826 0xd409780411036 0xdd4483814510fe))) (q (q (w 0x2624011891d0056 0x1064c2800312be 0x1d6c3068e6303b9 0x36600c86b10d26) (w 0x1a4c31086230141 0x24f440d80d901cb 0xd425381470286 0x21fc0fd811b03aa)) (q (w 0x8c4af802b028a 0xc367891d079a 0x290c10f40f79312 0x6340c4851481ff) (w 0x262436780230082 0x26ec4c440418006 0x19cc4c48041003a 0x272c3898c02803b)))) (q (q (q (w 0x4041a1872f0e6a 0x1dd4060806f044e 0x1062bd85630aae 0x30631884551379) (w 0x46c07b8afb007d 0x1b3c00e812f079a 0x51443f81fb1312 0x2474001895f0056)) (q (w 0x30402040f78046 0x3dc42f857b0be6 0x257c015897d127a 0x3162020c0350006) (w 0x3a434e818f06b2 0x272c4ad82190686 0x1e743a187170d9a 0x29c0208ca30f52))) (q (q (w 0x74097897d0af6 0x7ec0a180350be6 0x257c015814510fe 0x2614011891d0006) (w 0x2614076895e8083 0x3b648380030183 0x24b2020c6730082 0x8c0fd80f7857a)) (q (w 0xc4af814510fe 0x11642f68a788203 0x1d42778f17026f 0x24744c482671036) (w 0x8c0a2c6730af6 0x404483800312be 0xac01a801d0082 0xe414e402b923a))))) (q (q (q (q (w 0x1e2c4e387c907d6 0x13143ce40418a46 0x158c2ab85a70e4a 0x406276857b1e5a) (w 0x24f408b80d91035 0x36601583990046 0x86435e806f1805 0x1f244ad80390e42)) (q (w 0x1e8c3a187171396 0x15ec32d87a90f3a 0x50c05385f309da 0x33413d406f828e) (w 0x155c1f7843c8313 0xe841d781010ac6 0x102080c4ed0af6 0x29c2f984ed0af6))) (q (q (w 0xd449e897d0202 0x106001895f0056 0x51c01f80d901c9 0x754020812f0286) (w 0x40442f811b15f6 0xac1cc897d127a 0x7ec2538951003a 0x8c48e89d110fe)) (q (w 0x2624001895f006a 0x196c03782728083 0xac4be893d0082 0x19cc01a800312be) (w 0x21fc0fd80f7130a 0x257c48e802313a2 0x3b400ec01d0006 0xd400e8907028a)))) (q (q (q (w 0x76001895f0046 0x1142015ca0302b1 0x132c266896713ee 0xc6412b80d51622) (w 0x2dc0fc80850146 0x2c2c01f4035843e 0x217c08d803504da 0x21fc097881b0056)) (q (w 0x1fa44518edb12ea 0x15ec0118cf309da 0x262436783e506ae 0x10144c2800312be) (w 0x108a015c59d003a 0x2a8465340358af6 0xd0c083847a8083 0x1164662872f0ece))) (q (q (w 0x1ed42fb8a8880df 0x114c54d824f0e1a 0x88c03789750bbe 0x146422083250362) (w 0x291417882e909be 0x21407f82a5059e 0x10440d8333043e 0xf941ab857b02de)) (q (w 0x4bc0158649094e 0x46c45181470286 0x217c0f889890d9e 0x16744e8887f006a) (w 0x74202800312be 0xbf435f40418046 0x1d0c662840f14ba 0x329c3d4879d0eae))))))) (q (q (q (q (q (q (w 0x2c541a482d71036 0xe641d1839b15f6 0xac1f2857b0082 0x1b3c08d88a3028e) (w 0xd442f81f11312 0x257c4e8887f12fa 0x106011801d0006 0xa7c037c23d1625)) (q (w 0x28e08d821f03c6 0x28c40d8059194d 0x104678826d12ea 0x4bc43f803510be) (w 0x101401188a313a2 0xf941ab895f0af6 0xc4c486cf003a 0x2992015c6730056))) (q (q (w 0x30448340358616 0x102a020c0030056 0x47a02cc57b1c76 0x63c05880a3821e) (w 0x137c0fc808501aa 0x329c2d382f71036 0x33143a6879d081a 0x28c0c740a78af6)) (q (w 0x329c40d81f9010a 0xdac12c8cc50f3a 0x19ec4ba80a707b6 0x129c43f895102ae) (w 0x15ec00e83a51442 0x241c1b3800312be 0x1ca042c0230056 0xd9c0ab81f11c6e)))) (q (q (q (w 0x81405640738236 0xe643ce8ca71036 0x1cc43f8d9d1792 0x7425389510236) (w 0xd9c001895f0af6 0x217c011802b120e 0x13bc09b4073810a 0x3d7c4af408580ea)) (q (w 0x12ec24240a78006 0x1e7403c8df3176a 0x280458b40ad8e9a 0x12ec38d40c1994e) (w 0x272c2bd8df3176a 0x115454540d9815a 0x1e43e1857b05be 0x1ea43ab89a31396))) (q (q (w 0x192405680a701b2 0x1cc49e897d0082 0x1e6001895f003a 0x5fa03fc07f1599) (w 0x3b4c0e7832d1afa 0x10ea053c0230236 0x101405340ad8802 0x69450640a7803a)) (q (w 0x24fc0e0806b0162 0x87c0538091012a 0x46c71b807f015a 0x1fec0ab84a712a2) (w 0x3674060887f1036 0xac483857b0046 0x1042ce800312be 0x1e442f801d00e6))))) (q (q (q (q (w 0x329c1848f4a814f 0x206c046807509de 0x2360f8825f03aa 0x2b627783091449) (w 0x45c0ea809500dd 0x21fc056881b040a 0xac483857b011a 0x257c1cc80730082)) (q (w 0xe9c4c486cf0236 0x217c001801d014e 0x290a037c02300f2 0x87c03f829b0802) (w 0x7c457d81d1034a 0x236367811b02ae 0x127c51f8a6b126d 0x11843ce81c919ba))) (q (q (w 0x23443f83e91792 0x1bc4ba80851036 0xe641d38989094e 0x1cc03c885f014e) (w 0x8c4be893d0082 0x257c2bd801d0b3a 0x7601589070006 0x384c284402b849a)) (q (w 0x154c2de8a9f1a1e 0x217c1f1887f03fa 0x25ac29f800312be 0x374a020c023003a) (w 0x137c3ec864d094a 0x16143b387c50b6a 0x18ac13e85710b06 0x6044ba88bf029e)))) (q (q (q (w 0x14fc02086ab0d06 0x261449e84a712a2 0x217c1f1887f03fa 0x8c001840512be) (w 0x241c015801d12d6 0x16f454f8c9e8057 0x355401540418aa6 0x1b6c011801d12d6)) (q (w 0x1be659892c8057 0xae00e896b0056 0x7f475480330185 0x16da019c53f06ce) (w 0xc4af801d0302 0x261457289850e9a 0xcc43f885f074a 0x8c4a880b3123a))) (q (q (w 0x24b400e896b0056 0xd9c06182131036 0xac01189510a7e 0x2e1a039c01d12d6) (w 0x1cc1a4810f0c3a 0xc4af885f074a 0x247429f898506ae 0x2544019887f0166)) (q (w 0x8c00e896b0056 0x30c0a8834880e7 0x14fc0398209001a 0xd9c00e896b12a2) (w 0x3633a80230056 0x25ac01180b30db5 0x6f2039c02b003a 0xd9c0ca80a304b2)))))) (q (q (q (q (q (w 0x2ac3c740798a7e 0x4bc3f284910032 0x103417b830500f2 0x161c4ba8cc50e9a) (w 0x25f449e818107d2 0x21fc006800312be 0xe94109881b0066 0xd9c061820910be)) (q (w 0x744b5802b0a7e 0x24b4039891d0046 0xd240878514801b 0x744b5853f001a) (w 0xc4af85170046 0x6600e8186801b 0xce00e806f12d5 0x257c0fe859510fd))) (q (q (w 0x744b580230006 0x137c32e8d7280df 0x22fc31585710b6a 0x17cc4af818112ea) (w 0x744b5853f001a 0xc1d2806f0046 0x26144a88019123a 0x1aac020851280e7)) (q (w 0x744b5853f00e6 0x24741d2806f0046 0xd2037c9510032 0x257c00683e90b0e) (w 0x1bc43f400d8006 0x261400c891d001a 0x3344017893e8033 0x14fc1ba809f1b7a)))) (q (q (q (w 0x25d2017c11b0412 0x1aac40d8ee90302 0x257c71b804100fe 0xc44104853f130a) (w 0x25ac015802f123a 0x1840018023003a 0x3443f81570f9e 0x6442f802f123a)) (q (w 0xac00e896b0046 0xcc33a8951130a 0x364d385a28007 0x662b084e714ed) (w 0x198200ec09d0ea1 0xcb430d8095178e 0x544f64023853e 0x2744484402b80be))) (q (q (w 0x202c06e402f9102 0x19bc001403386ae 0x1061588f1a8007 0x17e03680291245) (w 0x6e65a801b0ec9 0x23fa037c95712ed 0xa6440340738cf2 0x14e428586a500e2)) (q (w 0x1e42208b6c80f3 0x5d448b40799ba2 0x181c26189811aee 0x27e4658910811b) (w 0x28e3ea89cb0191 0x82a00ac01512a5 0x27c4b040a788ba 0x2ae3b0820a813f))))) (q (q (q (q (w 0x193432784df1e89 0x2ae0b880aa815b 0x1c60ba80711209 0xb6a059c2070015) (w 0x383c2c0837b10ee 0x1af463580a68183 0x17a4390871d0eba 0x29e5f587df1336)) (q (w 0x1c92061c1991211 0x37cc5da8c630e0e 0x25dc04b88588193 0x3660d78588812f) (w 0x251a04fc09f12a9 0x165c77b40e5802a 0x3de0b584c281db 0x259207fc16b12b1))) (q (q (w 0x1c00a408d811a 0x4064d8809f0cda 0x9631b80250d35 0x1ae40e0842500d5) (w 0x2a083c0b909f6 0x5a087cb1518fe 0x25404881c102ba 0x45e71b81a71da6)) (q (w 0x166468c82c903fd 0xc9468b4117822e 0x47e00181ee8237 0x8ca09bc00310dd) (w 0x17620a1c0030242 0x17d419b41458c56 0x2c4c1a28692828f 0x185c061814700de)))) (q (q (q (w 0x440b80e706e2 0xec00383d90a16 0x5b20a8c003026e 0x1d5c71841578006) (w 0xc2c2fa86810fc2 0x142c40b800712ba 0x39c1b880c302a2 0xec000800707b2)) (q (w 0x1eea073c003026e 0x1a4c1f2857b0732 0x1840a941518c2e 0x7e4662818f0e1e) (w 0xdc402c83e910fe 0x206c2f68b190fca 0x15ec33d8975010a 0xdfc1cc80598006))) (q (q (w 0x50c0908151120e 0x117c51740858006 0xc2c2768cf312ea 0x2142bd8143130a) (w 0x26fc1c0408592be 0x24740018121010a 0x401d813701ce 0x854153403b8006)) (q (w 0xc46483e50bd2 0x2140938860810b 0x19e4456897700d2 0x25844c0803b1086) (w 0x2fe415340858006 0x2e5c14985f501d2 0x10141ab83e5010a 0x2fc4001803b1086)))))))) (q (q (q (q (q (q (q (w 0x26dc0dd408592c2 0x3d7c3ea40e787ca 0x19ec28e806f17d6 0xec42188ab0186) (w 0x2af2042c0850a3a 0x38c43c9835d175e 0x1f843ab87430dde 0x5461f28681054e)) (q (w 0x2fca0a9c6791159 0x2694430815302a2 0x26044a0884312c2 0xc042896d0076) (w 0x33f4239817a810b 0xd7434087410d86 0xf944d684970faa 0xec42180850282))) (q (q (w 0x18ac3de868082b3 0x1d8c12c828882bb 0xe6407484bd0816 0x1d5c1b78783101a) (w 0x19ec45686810fc2 0x21428e81590186 0x5ae001803b1086 0x11640bd80270155)) (q (w 0x1bbc03b8829172e 0x1a043ef899b0fc2 0x1bc456816b0157 0x14740ac80c30cf6) (w 0xec421850b010a 0x12f41a840859282 0xc8c14888d700a2 0xc19888c9064a)))) (q (q (q (w 0x323c42480ca80a3 0x1f7c3d284ed176a 0x32e31587dd0f92 0x388c0acc4df1c49) (w 0x5ac0d9872082d7 0x32c4b689d70146 0x70c41284c71102 0x26044a088430c56)) (q (w 0x1f84377815310c2 0x1f243ea89cb0f56 0xcc404c8d150fba 0x1444c389611192) (w 0xc01d8085123e 0x258433c897717e2 0x32e093835280a3 0x25041c9886115fa))) (q (q (w 0x2144111891f1302 0xc70a87e10e2e 0x25b4750820282a7 0x91c359888102a6) (w 0x38543f08743123e 0x25840428843038e 0x5120a9c0510076 0x71c4c381458be2)) (q (w 0x2fc4028896102a6 0x14cc40e405192c2 0x25b42b88ea11a8a 0x1bbc0178f43149a) (w 0xe1470a87e10faa 0x6141b689090282 0x144042891f0a3a 0xbe001803b1086))))) (q (q (q (q (w 0x5041c285f111c5 0x14740c2836d1212 0x14401789870006 0x21448f803b1086) (w 0x14631587bc805f 0x20b402886791071 0x20fc68a8007106a 0x388c0648720810b)) (q (w 0x272c3158849098e 0x1f243ef87a50faa 0xd320a9c4ed0fba 0x2140b5c8790662) (w 0xec01788c9023e 0x19f441540858006 0xec41a808502e3 0xba042c02f000e))) (q (q (w 0x21720bfc00303de 0x167435783d301ce 0x1f544e5838b080a 0x39e00180070d02) (w 0xc35783d310ad 0x19e402888588303 0x39c0c089a510ba 0x1f544e5838b02a2)) (q (w 0xd5c40580070d02 0x3632028c003080a 0x1d7430140e78cf2 0x52c26082ff003e) (w 0x14200fcc8f08e2 0x214017811f01ce 0x15fc540801a80a3 0x2ed472e80f501d6)))) (q (q (q (w 0x213c647803302a6 0x246c35784ed07a6 0xd5c40580070a16 0x1a043ef87a51336) (w 0x11bc0b580030b3a 0x1a043ee87c91192 0x244a00dc00301ce 0x52e00188c902d6)) (q (w 0x21b4100815901e5 0x70c26388090146 0x246c220862b16da 0x52c0ba8dd10336) (w 0x272c003801b011a 0x1f243ef899b0faa 0x47c07386810fba 0x6e0288085005e))) (q (q (w 0xc6c12a807b0805 0x3cac79340518006 0x278442682ff0192 0x13b435785a707a6) (w 0x1d5c482880b0b3a 0x10143ef87a50fc2 0x152406c407b8006 0x11e468c883d09d2)) (q (w 0x1b422984631666 0x4bc5bb853700e6 0x8942208177002e 0x14e46e880e9022a) (w 0x1ec47e8ced1cfe 0x1f8437780071016 0x1f7c4cd87d51396 0x1b600189051a2a)))))) (q (q (q (q (q (w 0x147c036816b11e5 0x6c07b811f0cfa 0xc04288c9005e 0x1ce00189c88037) (w 0x152c039801f10a9 0x13b463685450b4e 0x1c492850b0b3a 0x266c3f087570bde)) (q (w 0x1f743e487df0f4a 0x2ec06a401f9a2a 0x1cc1fc85af0632 0x87c0fb8afb01f2) (w 0x204409383c307a6 0x24940a889c502aa 0x34543f087570bde 0x2554001800712ba))) (q (q (w 0x1d0c6488875003e 0x1c4ae8d150fc2 0x21540748032803f 0x21e41988a3d06aa) (w 0x1f7c00f88170202 0x142c0bf895d1a2a 0x232401780070076 0xc00d80ff010a)) (q (w 0xa9c1448762803f 0x3a412985e900e7 0x1bc40b83990292 0x2a0c1b78783101a) (w 0x6c00f80c30cf6 0xbc28588c9010a 0xc065401b8006 0x306c4668e50803f)))) (q (q (q (w 0xd4a03dc3571016 0x10430a40858006 0x3cd449c89d309d6 0x1d5c185814d1ae6) (w 0x1f243ea89cb0fc2 0x28e31586810fba 0x20e40a385411059 0x368205dc0030cf2)) (q (w 0x1f543d58839048e 0x17d405d883f0d02 0x6c01781710cf2 0x91c42c40bb8076) (w 0x2f4c1c98a3d0086 0x10141c58293172e 0x1c5c3778c27000e 0x1a043ea89cb0fc2))) (q (q (w 0x32e00183570bea 0x245c51e8393109d 0x150400183570526 0x32e0018c270196) (w 0x304c79588eb054d 0x1f7c3d28c270192 0x1a043f087571e6a 0x28f442640d58bea)) (q (w 0x35433e80030526 0x19e406580f7080a 0xec017801b0176 0x39e33e88f281b3) (w 0xd8c06c86790196 0xbc00d80bb0076 0x38c41e98b0e8197 0xc2ce84050d5e))))) (q (q (q (q (w 0x200c252807a81b3 0x2174315892300be 0x1dc4288223003e 0x1f7c4cd87170faa) (w 0x1f843ab80d90926 0x1f743e4846f0726 0xc61385f50d02 0x248c2208abe803f)) (q (w 0x19e4001897310b2 0x309c03b8393003e 0x1f2423787df1336 0x7e2fa86810fba) (w 0x11bc02fc67d00d9 0x17d434087dd0f92 0x2dac482406d803e 0x1ee001890d157e))) (q (q (w 0x2eaa06cc67d1099 0x28b402289051896 0x1c1407480db0456 0x24ec0648b9717a6) (w 0x1b4073807b01b2 0x309c03b8007003e 0x266c3f087170dde 0x1f2423787df0f4a)) (q (w 0xc2fa86810fba 0x6c05d802f0196 0xa4c51e8856803f 0x309c2fa840502a2) (w 0xeea022c00306ae 0xc02289131306 0xc30b816c80db 0x304c4bd80a680f7)))) (q (q (q (w 0x36c03d88571276 0x1dc2858b9702f6 0x1f843778757184e 0x19e44b185f50d02) (w 0x9bc21640a78022 0x32e14b887906da 0x23f405389131306 0x19e44b1802500da)) (q (w 0x7c046803b0022 0x2ec34087d51396 0xbc003801b0bea 0x2e6c04b40258006) (w 0x1144d2867910ba 0x23461383e502a2 0x17d434087d51396 0x2b2022c003000e))) (q (q (w 0x8040588e3f0c96 0x11043158e2710da 0x202411282ed1baa 0x14e46e8819b0566) (w 0x1dc48d89131412 0x266c3f087170dde 0x1a043ee87c90fbe 0x258a036c0030bea)) (q (w 0x5d44b481450cf2 0xbc01d804500da 0x9400f801b0176 0x39c2fa805e808b) (w 0x276403c807080bf 0x1f7c4cd804500be 0x1f544e5801f011a 0x6c2fa80bb0d02))))))) (q (q (q (q (q (q (w 0x7e012802f000e 0x215411082931479 0x249441a83570726 0x2152012c003000e) (w 0x11600380d502ae 0x11440b86a30195 0x3fc00d80250186 0x7c017850b0c2e)) (q (w 0x36fa012c0030076 0x2ccc02a85711492 0x20440bb812f0582 0x3a408a8105002e) (w 0x28b413782230476 0x1bc05188171506 0x1c5c377850b0cf6 0x1a043ea89cb0fc2))) (q (q (w 0x6c012895d0be2 0xbc003801f106a 0x146a022c0030076 0xe4c2208855024e) (w 0x30c2a280771246 0x167449280ff008a 0x17c434087df1336 0x20d400d802512ba)) (q (w 0xec0178007003e 0x3fc0a840258006 0x21540ef85f1124a 0x6c1ab8293147a) (w 0x9404f89551196 0xbc003801f106a 0x1842022c0030076 0xd4c11186811766)))) (q (q (q (w 0x77c2f881270786 0xad202ac003000e 0x3ac3ab871700ce 0x24943408b970fc2) (w 0x15442a85f10616 0x114061867b00de 0x255404f81df0616 0x7c41a80ff004a)) (q (w 0xbc003803b0036 0x210200dc989000f 0x261200fc0070076 0x9600188c90236) (w 0x3d42b1813d1801 0xe64244815f1252 0x18ac05285750d22 0x19244be867912ea))) (q (q (w 0x217c27683e50872 0x202c357800307a6 0x19242ce867d120e 0x6c00f8025123a) (w 0x232400d816b000e 0xbdc45e40258006 0x232430685bf0362 0xe641e7402f8006)) (q (w 0x53c315802f0d26 0x24741f2867912ea 0x8946ea805d130a 0x440ba8115127e) (w 0x33b473f85391ba2 0x19f4483802512d6 0x96001801b000e 0x88c4618abb14ad))))) (q (q (q (q (w 0x17b454982f906aa 0xf9412389ab027a 0x230a017c00300ee 0xc01780e91682) (w 0x14ec52f8042805f 0x217c01783990912 0xf9414989ab147a 0x25f401d8357048e)) (q (w 0x7c48e8077127a 0x6c33c89750bda 0x2ec40018025000e 0x904317402f800e) (w 0x2b541ce83a90982 0xc2c25c8ab5164a 0x17cc27680771472 0x19e40cf8974808b))) (q (q (w 0x241c4c2805587ca 0xbc4b5867d0022 0x9400d8007123a 0x3b40874011803e) (w 0x1b1c40d887f025e 0x106c220800515fe 0xf4c55f89070852 0x21e44868a3d024e)) (q (w 0x25ac27685f300ee 0x3c200fc00303a6 0x230c3878bc51396 0x1f346e9402f90a2) (w 0x2a7401985750ac6 0x88c1a980e91636 0x1db422b845d005e 0x21e402382470606)))) (q (q (q (w 0x40c315893d12fa 0x217c03b85f309da 0x31c4c28975003e 0xec42081d312d6) (w 0x1c00d80250022 0x1c33e89070006 0xb8c49f40118cf2 0x5241df81150636)) (q (w 0x1e0c4068325067e 0x33cc483898506de 0x6e00188c90502 0x241c4c28f430679) (w 0x6c4ba867b1626 0x6e00188c90af6 0xcfc0a48eab1715 0x21fc1b787830402))) (q (q (w 0x206c2b88587120e 0x25d45e88a170b66 0x7e0018cb3130a 0x9600188c906a5) (w 0x241c01283991251 0x2c406740258cf6 0x4545738b4b127e 0x232401280e9024e)) (q (w 0x8041938bb7037e 0x241c1f28e9b1036 0xc65989850cf6 0x241c0a089d110fe) (w 0x6c4b5801f0cf6 0x444af803b1082 0x1c48e80071312 0x2aec47587ba8037)))))) (q (q (q (q (q (w 0x304c79a817d0a86 0x1c243d487570dde 0x15ec22d84ab13e6 0x7e03b893d12fa) (w 0x9630b815710be 0x1fe422d867f112d 0x1dc49e857b003e 0x261400184ed0616)) (q (w 0xec420850b004a 0x24744c4801112be 0x25aa012c01b000e 0x1c4c480251966) (w 0xa0c15b8a7e804b 0x160c3a887c70c9e 0x25d450b809d0c56 0x3adc185893d0cf6))) (q (q (w 0x2bda017c5f300ee 0x217c1228ae71576 0xf941088a3d06c2 0xbc48382930282) (w 0x257c49e897d0a16 0x210403b89890022 0x944c2830b0076 0xc003891d0036)) (q (w 0x1ea42bd85a68037 0x3a427689b50dde 0x1e0c1aa8985120e 0x21e44648331018e) (w 0x9600181d312d6 0x225c4ba81411dbd 0xbe276857b19e6 0x25ac01280c7130a)))) (q (q (q (w 0x26244af801b03a6 0x44003803b1082 0x235c10b832a800f 0x34c4bc829102c2) (w 0x19e419283230d4e 0xc19881431192 0x1c0a187728023 0x96335891c8037)) (q (w 0x250a019c0010ee5 0x19ac003403b875a 0x1c09b83fa80bf 0x291420e808e80cf) (w 0x284c54b84d3034e 0x245aa406d83f2 0x119417b829b0bbe 0x98c0878ef10396))) (q (q (w 0x177a004c0030bf2 0x9845228441186e 0xd1407d85c90c7e 0x7e4058806d0012) (w 0x484585807f007e 0x2012004c0030bf2 0x2972036c0030476 0x43c77884651142)) (q (w 0x137c649406f86ae 0x291413884410bbe 0x10242e4863f04c2 0x1bc1cc834501f6) (w 0xf941ab85f90012 0x1b400b803f03f2 0xc0908b0b00fe 0x382c3438db48013))))) (q (q (q (q (w 0x26142f984ed0cb6 0x2d1c4ba885f0012 0x29cc3e487a519e2 0x4bc3ab87430e2e) (w 0x1fcc3fa887f1036 0x38c0c887f70fe2 0x15ec1f28d4b0cd6 0x1c012800713a2)) (q (w 0xa1c0018b608013 0x1dcc00d80670012 0x16340594009800e 0xf14087401b8b26) (w 0xcc00440258006 0x1722004c003000e 0x1a0c19384b507ce 0xce00188c9000e))) (q (q (w 0xd3414783170261 0xfe0018dd500ba 0x390a02ec00312f1 0x14400b844f0102) (w 0xef40f9802300d6 0xc94464812713be 0x3d436040238006 0x4541a84051890a)) (q (w 0xc198809880cf 0x14dc0d1835080db 0x310a037c0030a72 0x3074495876f0d0a) (w 0x13bc78a8c17004e 0x21fc011881b167e 0xd5c405850b0272 0x222442f83e5000e)))) (q (q (q (w 0x2402f867912ea 0x30443f40718006 0xeac01187a50fee 0x34e459f87410e86) (w 0x1c40bd82d51ac2 0x25d44be83571016 0xf9400480070cf2 0x391a038c05f10be)) (q (w 0x1e649b840b10ee 0x272c3aa87a905b2 0x1bb437789a90f56 0x202c03886e50dd6) (w 0x11fc1f2897d06ae 0x17c003867912ea 0xbf436880ae80e3 0x38c460a88b30042))) (q (q (w 0x35da010c7570dae 0x1dbc3fb847b0ba2 0x3c5460b80270042 0x8c40d8b3f09de) (w 0x142c09c813d10fe 0x11fc4be83571016 0x24003867912ea 0xc038805f10be)) (q (w 0x11dc01181b48043 0x19e402f8009167e 0x24010817a8047 0x17c42f80710046) (w 0x1ea415180788043 0x1bb437789cb0eaa 0x37a011c47f0dca 0x15941d6848901ea))))))))) (q (q (q (q (q (q (q (w 0xf9435680230042 0xd5c4058683080a 0x19e44ba800912fa 0x8602f896b000e) (w 0x2f745e18a49010d 0xa941fe822d05d6 0xa444bc88d7021a 0xcc4036832302c2)) (q (w 0xd5c0038021123a 0x17c004896b02de 0x19e446483250792 0x8602f89850006) (w 0x15d43fb839f01dd 0x28544f889b70c1e 0x25f40a7897502c6 0xf9433c84ed0872))) (q (q (w 0x8400383571016 0x2bba038c05f12d6 0x383c4db864d0aea 0xd5c405862b13e2) (w 0x1f9c4e587c90762 0x1aec3cf879d0f46 0x217c0a789750aca 0x1c448e806d0cf2)) (q (w 0x1c4b5802109da 0xc02f897d1192 0x183435b86888043 0x202c00381390b8e) (w 0x1f9c494859d06ae 0x102c3dd86350e9e 0xc944be83e511d2 0x24741d680091192)))) (q (q (q (w 0x217c00383570022 0x19e44ba8021134a 0xc02f895f130a 0xeb450788e88023) (w 0xc4d2885f000e 0x4402f895f0042 0x164401f806e80e3 0x14e4097813910fe)) (q (w 0x8da01fc0030662 0x21fc4f2859117ba 0x1be2ce83db07e2 0xfc0378801136d) (w 0x1c448e867912ea 0x8429c8d010022 0x17c464800912be 0x2445580118006))) (q (q (w 0x19a010c05f12d6 0x3ad4148403f8006 0xc94191897911ae 0xc4648331007e) (w 0xe64635801280cf 0x1bbc3f3835502f6 0x1ea43cf80e901d6 0x2a9467c884b1326)) (q (w 0x1594033898509da 0x2474198806d10be 0x202c003896b0042 0x5044be88c906ae) (w 0xc004805f0022 0xe6458a825c8027 0x1d34372840b02f6 0xf9443f8c5103ee))))) (q (q (q (q (w 0xc093814113a2 0x846208d388043 0x2400880070282 0x4e02f801307ca) (w 0x25d400885b30011 0x18a4328402180be 0x177c37584f1061e 0xfe4029817b1036)) (q (w 0x4b412d81b100c2 0x12c43138a2b057e 0x12d4019837d0c1a 0x1c3418021064e) (w 0x4400481411192 0xc02f8013130a 0x106403080be8027 0xcc4372876702f6))) (q (q (w 0x1b2411f8cef0006 0x5040a7897508b2 0xcc4019834c8043 0x261401080031192) (w 0x44009891d00ce 0xc00488c900be 0x1374321806a8023 0x2e40d28465012a)) (q (w 0x3e40ea859309f2 0x49c1e2802516ae 0x10a009c003042e 0x8c4d5817d1b5a) (w 0xd5c40582470bda 0x105c00183e500ee 0x26944b5897d000e 0xc004801100be)))) (q (q (q (w 0x940f080ec8043 0x3bcc240881b09be 0x305c38a80271336 0xd5c405850b0086) (w 0x91c4d2896b00ee 0x217c0fa81270bda 0x8e001813d025e 0xfac6bf85750451)) (q (w 0x9e443b835b055e 0x272c38987a90216 0x1b9437586ef1352 0x202c23f88c302fa) (w 0x17b4123807706ae 0x317c43f897d0046 0x217c4d2896b048e 0x2f740c440238006))) (q (q (w 0x2e427d86b9193a 0xcd463f80251786 0x8c1658d451036 0x49c62f887f03ea) (w 0x217c1e289a512d6 0x247420b8003048e 0x217c00880070042 0x22010c05f0012)) (q (w 0x844c2801100aa 0x2f6c604402380be 0x18ac35482f717aa 0x1a0c0238ad9000a) (w 0xf1427685f300ee 0x440038003048e 0x261400489a512d6 0x217c011891d0042)))))) (q (q (q (q (q (w 0x17c20b800300be 0x21dc6328b46800b 0x10c49a87150f4a 0xd5c405817d1276) (w 0xc2f6824700ee 0x13bc39683148043 0x9e42d480c9055e 0x1c4c3d4810b10a2)) (q (w 0x1b9437586ef1396 0x91c03b83571016 0x840bd40238bda 0xec2b280770046) (w 0x24002897d000e 0x2462010c01100be 0x11740138bc50e2e 0x366c56a892b0f52))) (q (q (w 0x17b401084ed154a 0x1dc1ab880b048e 0x1c2b280090022 0x257c20b8003000a) (w 0x1174025402180be 0x8ac38086b10152 0x1bb40b980eb01ea 0x1acc39f87410e26)) (q (w 0x16c43f881b0272 0xd5c40586a70406 0xc2f6824700ee 0x8c44189848047) (w 0x14e401d891d00de 0x1c2f682470b9e 0x340400280110012 0x257c010896b0a72)))) (q (q (q (w 0x17c4af841700be 0x1428e8f48800b 0xc093800902de 0x1b943148a308043) (w 0xf940a0817b140a 0x5a42e18f5c8047 0x17e409383510a32 0x21a440d85030006)) (q (w 0xd5c20283e50526 0x844b5814102de 0x24002865f12ea 0x2a012c05f0022) (w 0x119c333854f0c7a 0x75405083350a06 0x1a9c1e2820f16ae 0x17e402e8025123a))) (q (q (w 0x1432f897504c6 0x25ac10d80110012 0xc093805f0042 0x384c1cc8b14804b) (w 0x21a4630881b14da 0x50434183e50d56 0x21fc0fb8405024e 0x261403b830b0e96)) (q (w 0x355c6bf40278006 0x183c3a189a306ba 0x38fc0ee876f0ece 0x13c415682c90882) (w 0x21fc009881b0142 0xd5c40589d11d6e 0x17cc0a0807712fa 0x7544438837130a))))) (q (q (q (q (w 0x9c48e820f078a 0x844b581270436 0x25d40038683004a 0x4400480050cbe) (w 0x7aa009c00300be 0x60c02b40218aca 0x6ac0d6893f00d6 0x17e402e87e30aa2)) (q (w 0xc13180cd0036 0x24fc23288a08037 0x60c1cb81a906be 0x13dc31e8667083e) (w 0x1a9c02e81410036 0x334010896b0556 0x247413189d110fe 0x4c42f85f90046))) (q (q (w 0x1dc002865f12ea 0x17c00380090022 0x6e00186e51352 0x206c28182d118b5) (w 0x1a9c0a0801b1a8a 0x21fc066802112d6 0x8c48e826313a2 0x25d4009885f0bf2)) (q (w 0x4403b80050cbe 0xc02f80070012 0x24744e889e50496 0x844b580770046) (w 0x25d4009885f0bf2 0x2400280110cbe 0xaca00dc05f000e 0xd72010c3f11c3e)))) (q (q (q (w 0x8e1ab880b1afe 0xc0c3138a6710b5 0x268c6ab8023055a 0x1b1c37284e91352) (w 0x1dc75b814102f6 0x1a0c16284410be6 0xbc4b5821b12fa 0x1400d8985000e)) (q (w 0x8e02f80090022 0xb4401185c106a5 0x1dc010887f09be 0x206c0a0850d123a) (w 0x1dac2f987c91412 0x25ac10d86eb0e26 0x6c4c28007005e 0x44002801310be))) (q (q (w 0x1464001805f0012 0x6c4c285f30d8e 0x504008807702f6 0x237c02f8009000a) (w 0xc427f8eec8047 0x193434b8522804b 0x202c1ae83eb082a 0x1dc75b821106ae)) (q (w 0x9e0a08d570be6 0x3440278f0103d9 0x94757802709be 0x1f24504881b0162) (w 0x26a44d187130ed6 0x3c2c49f86e50dd6 0x8c07481150252 0x21fc017896b13ca))))))) (q (q (q (q (q (q (w 0x14342f980770042 0x44003801b130a 0x140a0801310be 0x16001805f0012) (w 0x23da004c30b163d 0xdbc148808904ca 0xa3a008c00304b2 0x9bc09888f7062e)) (q (w 0xc12c87831192 0xdc402c880c8027 0x19f44af837f0732 0x241c000891d0242) (w 0x6e001805f000a 0x6c1c0853f1d51 0xe641b8859510fe 0x257c000891d06fe))) (q (q (w 0x1448381210cfa 0x6e001805f1082 0x59404982650695 0x1784192891d130a) (w 0x24fc22c80110026 0xfc19f895f0732 0x23241b7867d0f06 0x14483867b12ea)) (q (w 0x46001801b00be 0x1402f8369120d 0x41c19081968027 0x9d458581170382) (w 0x217c09781f3024e 0x7c4cc80bd0c52 0x14742f6857b06ca 0x11643c6887f0b3a)))) (q (q (q (w 0x14483867b12ea 0x6c00880770026 0x2c0200fc00300be 0x17542768aa91c66) (w 0x121400f89850616 0x1c2b9828b0032 0x17b403b893d12fa 0x4c22c801b0022)) (q (w 0x17c483867b12ea 0x2fdc13d401f800a 0x5ea010c00303ee 0x3abc010812f0542) (w 0x49c13a821b0382 0x4403b867b12ea 0x14483801b0026 0xc02f801f12d6))) (q (q (w 0x8e0d687e28043 0x17b4184801d0db9 0x7a43e58022803b 0x1a22011ceaf0402) (w 0x1e043f385670942 0x2c0437385850b06 0x1aa012c17b1332 0x22a011c1c10046)) (q (w 0xb1c05880d7160a 0x8e419683531956 0x241c10d8f2f0046 0x6c0b7800500be) (w 0x8e00182010a06 0x12fc06284451051 0x1eac3b586bd147e 0x1bac1ef8c351346))))) (q (q (q (q (w 0x31342728bcd0dca 0x4fc01180e902fa 0x206c012812f026a 0x8442f83ad003a) (w 0x1c2858ed710fe 0x17b403b893d12fa 0x4c22c801b0022 0x14483867b12ea)) (q (w 0x192402f801f12d6 0x88c09d885a803b 0x49c010835310fe 0x29fc004839910be) (w 0x2614185809d0ea2 0x24f4003850b003a 0x25d400885ed00ee 0x4c00289070cf6))) (q (q (w 0x26001801b00be 0x18c4f980510399 0x15ec23f85730032 0x11642f680770aca) (w 0xaac76b887e8033 0xb0200ec00306da 0x12745408029188a 0x21fc4148c111d56)) (q (w 0x160c2c3870f0ece 0x261450b8eb7016a 0x142c00c896b003a 0x1dc49e897d000e) (w 0x116400d80110bda 0x217c33d89750026 0x24741b6833f121a 0x1402f89070012)))) (q (q (q (w 0xdcc44240058006 0x9a2003c003000a 0x872004c0170106 0xc19288c9000a) (w 0x5241a64011800e 0xc03e808904aa 0x22412b81488027 0x5c0048083023a)) (q (w 0x4e00188d50026 0x15d42b1839d01dd 0x10e463c8b99054e 0x2d8c27683e51af2) (w 0x252c4a788f910a6 0x1433680199016 0x13b42af8bbc8037 0x241c4c2885f07ca))) (q (q (w 0xc9c00d897512a2 0x62c0ce80130bc2 0x4400388c9000a 0x141f640078006) (w 0x62a003c0070023 0x4a00dc9510ce2 0x1c442401d864e 0x145ae4007800a)) (q (w 0x860a38948803f 0x140c5801f07ad 0x19e401040238006 0xf0c1a94021800a) (w 0x32463b40258232 0x22343368020804f 0xd145bd4021800a 0x9600180248053)))))) (q (q (q (q (q (w 0x1c943cf84430d89 0x2eb42af8c77004e 0x3a4561802f87ca 0xc456580848063) (w 0x25f4012885f08c2 0x91c002895107ca 0x25d44058029004b 0xa600189070cf2)) (q (w 0x6e422184e70951 0xe7439283390f3e 0x304c0138f35005e 0x2eb42af853b18ee) (w 0x84014402787ca 0x208a011c0070046 0xa603a83090e22 0x6a017c00507ad))) (q (q (w 0xc00280070042 0xce0018bbe8037 0x1d440fc8a851661 0xc443f881b0092) (w 0xa4111823b004e 0x17b401284610682 0x1a0c4be8649048e 0x144a8855f07ca)) (q (w 0x105c001803310be 0x8c01089070036 0x1446980071016 0x2d8a00dc005110a) (w 0x272c336869b0cf2 0x142fa86810faa 0x1f5c003801b07ca 0x86002888d000a)))) (q (q (q (w 0x19e4011c12b12e9 0x257c4838007130a 0x15aa003c01b0042 0xc00dc0050002) (w 0x6a010c0051bea 0x22200dc003000e 0x6c6fa402584aa 0x448e401b800a)) (q (w 0x1c00d80279082 0x47c5ae40078006 0x1234480401b800a 0x17e41f286811c8a) (w 0x206467885f51202 0x223428e80050cd6 0xa6003801b000a 0x6742f083270031))) (q (q (w 0x1440c84a70026 0xc1b988c90a3a 0xd417040138cd6 0x1433583e51032) (w 0x4c446857b0a3a 0x184c00280070052 0x1c0028517000e 0x1c0138021000f)) (q (w 0x22ac44640078006 0x6633c89488027 0x55c42980690bd6 0x19ac4ea89531296) (w 0x6c4a280050c92 0x19b400380050026 0xf4a00dc005111a 0x178c00c40218006))))) (q (q (q (q (w 0x1abc010885300d2 0x253c4a5859d080a 0x2514002866b12a6 0x6c446866d000a) (w 0x4e00280070026 0xc00285410a21 0x4c3368005121e 0xcc4464834c8033)) (q (w 0x1428888790006 0x234460b401b8006 0xc1868d9f155e 0x59c3fe834e804f) (w 0x32014c94f0b3a 0x5042bd8ae31aae 0x1f4c00b8029128a 0x5bc56f8027101e))) (q (q (w 0x1f8438b86ef1296 0x1e944cd87d51346 0x253c2f886810fbe 0x7d408881b70d06) (w 0xc43c88d910e6 0x2e698800a801b 0x243c00f800d0035 0xe4c429400d800a)) (q (w 0x243c00d894b001a 0x1c00280190026 0x14446866d1016 0x4e00283d7001b) (w 0x2614009807b1311 0x142364013801a 0x1c7449a8d608033 0xea41ce8e3117be)))) (q (q (q (w 0x12243aa87410fea 0x25444be810901ba 0xd8c00c401b800a 0x241c00d891d130a) (w 0x4c756885f1016 0x144a8800702de 0x844c44013801a 0x25442ce86af0aba)) (q (w 0x3a41a94019800a 0x22bc5f6889e8037 0x272c37487a5175e 0x1d443aa803d1352) (w 0x38c45d683290e9a 0x101418583e50526 0x25f400289511016 0x1c0b780130c92))) (w 0x86001800d120e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,12953264180),(1,53),(2,213),(3,12214607896),(4,4706088536082561869072449536049192),(5,139102852333756),(6,12214804577),(7,1139505824017817640),(8,125),(9,12214730849),(10,1013426472713093184),(11,9798992004),(12,8855301932828756549725),(13,103365099290645),(14,76473081315149747114418216),(15,2064505),(16,6936795513165145710633),(17,8486042767988447698985),(18,70124486727687721119178792),(21,9335016388171966111808),(22,954846144130785364),(23,1024120),(27,127557577244821),(28,13577312602188096708653),(32,13577312605488242204717),(34,18777495616060241077543077950590754836),(36,968358042658701432),(38,4868335443787030466444542472159367),(53,12483674284),(57,3732416503301171901669955179061268),(62,84121834545192),(77,1720501509546713150),(85,299612925378793145419797176345),(112,4575283467173465800748),(114,954831297166606400),(126,1589821251701121029),(132,436895895045480453),(137,68010047175509187746734120),(141,139104395493416),(145,846764701413056564),(146,7969961827572535935108),(152,106115557081140),(164,139100905914420),(166,210014103412795),(167,15435964521),(173,52896408282395678191190056),(174,4464621029777121746999),(181,1139516819603095592),(186,139103321989175),(188,972895730904850567),(197,138546787024920),(218,711634718332420151),(262,7822243730107432730708),(285,11074052148),(297,100617059360808),(327,6789194543930004275240),(341,8892344059559383654452),(352,869295344537747508),(370,6789226075175448133672),(375,4464607518425933602857),(395,106114751782952),(413,12214509622),(426,846777896022474804),(438,106115288719412),(439,101717106917416),(441,101715093651496),(449,1139477232621379639),(473,1139511321576022068),(481,139100905775156),(496,122113314206249757130022941),(505,68010047175509187411091508),(508,1080944184649654312),(595,712789),(617,549703412597462412191520178318),(651,14228062295),(664,131955623403632),(673,122414069709916001290829830),(858,14363033720),(862,1823994134176776196),(871,139102583947384),(887,3547417),(915,1261038133911388167),(926,231451358846998),(929,3547447),(939,3547457),(961,103366374359080),(978,3514721),(982,3449191),(996,3481969),(1001,6936696433976565342260),(1003,117661972242518),(1029,1491011),(1030,101165002293288),(1036,138552828133500),(1042,13208364209916567019527),(1047,548888),(1084,139101174472756),(1086,10201243672),(1124,11073388584),(1129,14363033686),(1130,828752501658509364),(1134,14228652096),(1139,138552828133461),(1153,126458065264742),(1177,12885598272),(1178,14647012062339038109700),(1221,123159530381408),(1222,520009944837184115238220122572245734637612),(1225,3579082725447514112020),(1250,1441214007528054801),(1253,3383679),(1257,13577312604388663361577),(1263,968361341596360756),(1274,111225640025578959729721392),(1276,3416405),(1343,1441214007528095785),(1345,1139516820879081524),(1356,1139528367697559616),(1358,4169401060401426366472),(1362,193521630584924),(1385,436899743067701265),(1386,3579082725447514095624),(1388,53331683106847),(1393,227072774250575),(1416,594278926303732231058777817224),(1420,100615582687284),(1429,1139516819603882036),(1454,16913170553),(1457,1080990368634101844),(1464,1585320401255981085),(1485,227056735281214),(1490,120410952949917),(1495,1396149973036507155),(1510,3837283093786361233416),(1518,968361341193584760),(1522,14228103252),(1524,16913170516),(1535,4612122915425703157785),(1545,1441187617906696221),(1591,3579091732646768836616),(1625,16980517089),(1687,13577312605488242237457),(1694,1720437186975244343),(1725,170434436251703),(1734,131956831363177),(1740,3800466176179530096665),(1773,122113314206249757130063927),(1779,14905446628856175190060),(1832,227056735281246),(1878,702645112807268373),(1946,175926222905385),(1967,227056064143447)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2612788 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x4c27681b5120d 0x2440924027801a 0x1ac05b815b1622 0xed4207838905ee) (w 0x1d1c6ed80391bce 0x24d435e800f03e6 0x206c03084750266 0x2b540bb87270a1e)) (q (w 0x151c324897d15a6 0x2624276859d02de 0x129c4af89df036e 0x1d5c002895101fa) (w 0x1e7c4fc87a90dde 0xc55287a30f92 0xf0c01380190036 0x4c32489071016))) (q (q (w 0x24744648989000e 0xf82007c003001a 0x4cc3d486bd0eae 0x2b544c98aa500ca) (w 0x217c756855f0212 0x5bc405891d001e 0x25f40028951000e 0x4c00684ed120e)) (q (w 0x2324006898902d6 0xf0c010400f8006 0x3448e800f1312 0x3ab402240198006) (w 0x202c48e801910be 0x241c4be800512a2 0x1c0b7800f0026 0x48c5ee4019801a)))) (q (q (q (w 0x2f342b884530a6e 0x17cc03b800318de 0x21e456c887f03ea 0x2caa00dc00309da) (w 0x5e400540218006 0x3a4010823b002e 0x151c4ef8ba50036 0x21e456c887f02de)) (q (w 0x129c4af859d1312 0xc276800512a2 0x3ab42af8a9c8017 0x1dc00c800b10be) (w 0x2544003816f001e 0x340098907000a 0xd52003c00d005e 0x2e0018005006e))) (q (q (w 0xf0a006c00306d9 0xc098400f8006 0x6600181488027 0x2a0a00dc00313bd) (w 0xc58c40218006 0xa600183b2804f 0xaaa018c0030315 0xc3e940338006)) (q (w 0xde00183f2806b 0x232201cc0030581 0xc000403b8006 0xf600183728003) (w 0x235201fc00306dd 0xc3c140438006 0xe001880c808b 0x2400c807d0049))))) (q (q (q (q (w 0xec01e80430016 0xec01e801c8013 0x1c002898a8017 0x262200ec00712d6) (w 0x7e00e8cb3003e 0x961f281390e79 0x2062008c011003d 0x19b4072401f8d9e)) (q (w 0x12e0038005008f 0x14c2027c00511b9 0x444c280050022 0x1419d88f88023) (w 0x4bc089880e80a3 0x1d0c3e4835d1a5e 0x2d8c69e87f70fe6 0x14f432489491b1a))) (q (q (w 0xf94008803d003a 0x54005800512a2 0xc400e80051066 0x12408940158cda) (w 0x1f14697881b006e 0xf400485e11736 0x25d4008862b0a7a 0x24741f2800b1082)) (q (w 0xc40ba80151082 0xbc3358009803a 0x57400840098012 0x443248d8d0096) (w 0x2e00289030cd6 0x24741f2809b0021 0x2c00e898902ea 0x13405884d2802b)))) (q (q (q (w 0xd46bd83f9002e 0x5d40078ba50036 0xf82007c2010b22 0x21fc007885f0a86) (w 0x2ebc412881b004a 0x1d0c37787ad138a 0x543fb87f10eae 0x26240ba891d07ca)) (q (w 0x244be86491016 0x2c0a789750c56 0x2544338801d0022 0x2633c80050016) (w 0x19b44a48b6305dd 0x240088649000a 0x2e0038005008e 0x2c00480230021))) (q (q (w 0x26240ba891c8013 0x19e400e800b0012 0x22005c66b0013 0x1400589510ce2) (w 0x2e00287d70013 0x14005838316b9 0x2400286b5000e 0x2600288d2800f)) (q (w 0x254a003c00700a1 0xec002894f0236 0x3e33e80068017 0x3c008c66d003d) (w 0x5a005c0050016 0xfc01d80270086 0x145f24015800e 0x2e00586710016)))))) (q (q (q (q (w 0x83403e82e5051d 0xec0028027002a 0x560038253007e 0x178c00a80731065) (w 0xe6400c825312a2 0xfc00180e9008a 0x1c33d89490016 0x2e0028be9000a)) (q (w 0x2c00780050021 0x2a62005c00b0ce2 0xec00380050042 0xe2008c00f0016) (w 0xc5c129828f005a 0xec002890f0026 0x1c01f8003008a 0x4447340038016))) (q (q (w 0xe0018005001e 0x27d44e9804101c1 0x1f2453f8f35029a 0x1f543ee87571396) (w 0xc2f3830b0fc2 0x3c004400b8c56 0x2b8c5b8898c8013 0x251a007c9cb0af6)) (q (w 0x3cd4609800f1966 0x1f543ef87570f4a 0xa442986810fc2 0x17ac4a7894b0012) (w 0x1433d89490006 0x25444198b5d000e 0x24253882f000a 0x17ac49080aa801f)))) (q (q (q (w 0x144a8867b1292 0xc00780070012 0x2a007c009094e 0x179c340800f0cd6) (w 0x19ec002894912a2 0x129c0078003000e 0x4419400b8012 0x3e0058005121e)) (q (w 0x21f400580011265 0x36644a34001801e 0x19ec002894910e6 0x3e3368003000e) (w 0x21fc00f8bff12d5 0x4002800f12a2 0x2d72000c0090a3a 0x2c2ce800f8056))) (q (q (w 0x435a80050a3a 0x600280090a3a 0x251a008c00b009d 0x44a780331ebe) (w 0x1a043ea8011001a 0x19ec00289490bd6 0x60048003000e 0x4728857b001d)) (q (w 0x25242f586810faa 0x1c28e800b0cf6 0x19b400480050006 0x280090a2e) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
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
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h28 h36 h44 h58 h59 h63 h64 h110 h114 h123 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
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
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2612788 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3899,(R u1 Z3 1),(R u1 Z3 1)⟩,Z812,Z1596,(R (R Z2698 u100 100) u124 124)⟩,⟨⟨Z179,Z3979,Z179,Z179⟩,Z1022,(R (R u36 Z1844 36) u44 44),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨Z476,Z4059,Z476,Z476⟩,Z1193,Z2053,Z3488⟩,⟨⟨Z594,Z4158,Z594,Z594⟩,(R Z1442 u124 124),(R u63 Z2392 63),Z3689⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3919,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u85 (R u65 Z868 65) 85),Z1646,(R u114 Z2796 114)⟩,⟨⟨(R Z296 u69 69),Z3998,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1064 85),(R u37 Z1908 37),Z3304⟩,⟨⟨Z501,Z4081,Z501,Z501⟩,Z1218,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3524⟩,⟨(R Z644 u5 5),Z1506,(R (R Z2456 u44 44) u64 64),Z3760⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3937 u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,Z941,Z1712,Z2842⟩,⟨⟨(R Z349 u69 69),Z4019,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1107 85),(R u37 Z1969 37),Z3327⟩,⟨⟨Z522,Z4099,Z522,Z522⟩,Z1305,(R (R Z2270 u100 100) u124 124),Z3578⟩,⟨(R Z694 u16 16),Z1536,(R u114 Z2583 114),Z3823⟩⟩,⟨⟨⟨Z141,Z3959,Z141,Z141⟩,Z981,Z1791,Z2907⟩,⟨⟨(R u65 Z434 65),Z4039,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1154,(R u36 Z2016 36),Z3427⟩,⟨⟨Z550,Z4131,Z550,Z550⟩,(R (R Z1366 u28 28) u59 59),Z2343,Z3641⟩,⟨Z764,Z1558,Z2647,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3903,(R u65 Z22 65),(R u65 Z22 65)⟩,Z816,(R (R Z1628 u28 28) u64 64),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z190 u100 100),Z3984,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1033,(R u101 Z1890 101),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z484,Z4063,Z484,Z484⟩,Z1199,(R Z2060 u100 100),Z3501⟩,⟨⟨Z605,(R Z4165 u124 124),Z605,Z605⟩,Z1447,Z2404,Z3719⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3923,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z906 u50 50),Z1651,Z2806⟩,⟨⟨Z305,Z4004,Z305,Z305⟩,(R u85 Z1073 85),Z1931,(R (R Z3311 u124 124) u127 127)⟩,⟨⟨Z505,Z4085,Z505,Z505⟩,Z1222,(R (R Z2196 u41 41) u59 59),Z3546⟩,⟨Z656,Z1514,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3764⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3943,(R u1 Z104 1),(R u1 Z104 1)⟩,Z946,(R Z1737 u50 50),Z2859⟩,⟨⟨(R Z379 u16 16),Z4024,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u85 Z1111 85),Z1983,Z3335⟩,⟨⟨Z533,Z4117,Z533,Z533⟩,Z1328,Z2276,Z3602⟩,⟨Z705,Z1540,(R (R u114 (R Z2591 u113 113) 114) u122 122),Z3829⟩⟩,⟨⟨⟨Z152,Z3964,Z152,Z152⟩,Z985,(R Z1813 u100 100),Z2911⟩,⟨⟨Z459,Z4044,Z459,Z459⟩,(R u85 Z1166 85),(R u36 Z2023 36),Z3434⟩,⟨⟨Z557,Z4137,Z557,Z557⟩,(R u123 Z1387 123),Z2350,Z3654⟩,⟨Z773,(R u63 Z1563 63),(R u36 Z2655 36),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3908,(R u65 Z27 65),(R u65 Z27 65)⟩,Z820,(R (R (R Z1632 u16 16) u28 28) u64 64),Z2768⟩,⟨⟨Z284,Z3988,Z284,Z284⟩,Z1037,(R u101 Z1895 101),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨⟨Z491,Z4069,Z491,Z491⟩,Z1203,Z2158,Z3510⟩,⟨Z613,(R u85 Z1475 85),Z2415,Z3742⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3927,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u114 Z922 114),Z1656,(R u63 Z2814 63)⟩,⟨⟨Z331,Z4009,Z331,Z331⟩,(R u21 Z1078 21),(R u101 Z1937 101),Z3317⟩,⟨⟨Z513,Z4091,Z513,Z513⟩,Z1226,Z2205,Z3564⟩,⟨(R Z666 u69 69),Z1520,Z2479,Z3791⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3948,(R u65 Z117 65),(R u65 Z117 65)⟩,Z962,(R Z1760 u100 100),(R Z2883 u64 64)⟩,⟨⟨Z401,Z4029,Z401,Z401⟩,(R u21 Z1130 21),(R u101 Z1988 101),Z3347⟩,⟨⟨Z541,(R Z4121 u124 124),Z541,Z541⟩,(R (R Z1338 u89 89) u122 122),(R (R (R Z2325 u105 105) u110 110) u125 125),Z3616⟩,⟨(R Z720 u110 110),Z1544,Z2600,Z3848⟩⟩,⟨⟨⟨Z158,Z3968,Z158,Z158⟩,Z1008,(R u36 Z1825 36),(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨Z465,Z4048,Z465,Z465⟩,(R u85 Z1170 85),(R u36 Z2030 36),Z3447⟩,⟨⟨Z567,Z4149,Z567,Z567⟩,Z1423,Z2382,Z3661⟩,⟨Z804,(R u63 Z1572 63),Z2665,Z3883⟩⟩⟩,⟨⟨⟨⟨Z35,Z3914,Z35,Z35⟩,Z830,Z1636,(R u114 Z2791 114)⟩,⟨⟨Z289,Z3992,Z289,Z289⟩,Z1041,(R u101 (R Z1904 u69 69) 101),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z497,Z4074,Z497,Z497⟩,Z1214,(R (R (R Z2168 u105 105) u110 110) u122 122),Z3517⟩,⟨Z617,Z1500,(R Z2429 u127 127),Z3752⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3933,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u114 Z927 114),(R u37 (R u1 Z1666 1) 37),(R u63 Z2826 63)⟩,⟨⟨Z335,Z4013,Z335,Z335⟩,(R u85 Z1103 85),Z1958,Z3322⟩,⟨⟨Z518,Z4095,Z518,Z518⟩,Z1230,Z2250,Z3570⟩,⟨Z688,Z1529,(R Z2485 u110 110),Z3816⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3954,(R u65 Z128 65),(R u65 Z128 65)⟩,Z970,(R u36 Z1773 36),Z2902⟩,⟨⟨Z406,Z4034,Z406,Z406⟩,(R u21 Z1141 21),(R u101 Z1999 101),Z3412⟩,⟨⟨Z545,Z4127,Z545,Z545⟩,Z1358,Z2339,Z3620⟩,⟨(R Z746 u16 16),Z1550,(R (R Z2616 u49 49) u59 59),Z3860⟩⟩,⟨⟨⟨Z172,Z3974,Z172,Z172⟩,(R Z1014 u28 28),(R (R u36 Z1839 36) u44 44),(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨Z472,Z4054,Z472,Z472⟩,Z1187,Z2046,Z3456⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4154,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1431,Z2387,Z3668⟩,⟨Z808,Z1584,(R u114 Z2674 114),Z3895⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3900,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z813,(R Z1601 u127 127),Z2700⟩,⟨⟨Z181,Z3981,Z181,Z181⟩,Z1028,(R u37 Z1875 37),Z3158⟩,⟨⟨Z477,Z4060,Z477,Z477⟩,Z1195,Z2057,Z3491⟩,⟨⟨Z600,Z4159,Z600,Z600⟩,(R Z1444 u124 124),(R u63 Z2394 63),Z3690⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3920,(R u1 Z41 1),(R u1 Z41 1)⟩,Z883,Z1647,(R u114 Z2797 114)⟩,⟨⟨(R Z297 u69 69),Z3999,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1065 85),(R u37 Z1910 37),Z3305⟩,⟨⟨Z502,Z4082,Z502,Z502⟩,Z1219,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3525⟩,⟨Z645,Z1511,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3761⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3938,(R u1 Z92 1),(R u1 Z92 1)⟩,Z943,(R u36 Z1723 36),Z2851⟩,⟨⟨Z353,Z4020,Z353,Z353⟩,(R u85 Z1108 85),(R u37 Z1970 37),Z3328⟩,⟨⟨Z528,Z4100,Z528,Z528⟩,(R (R Z1309 u25 25) u28 28),(R (R Z2273 u100 100) u124 124),Z3579⟩,⟨(R Z697 u16 16),Z1537,(R u114 Z2586 114),Z3825⟩⟩,⟨⟨⟨Z149,Z3961,Z149,Z149⟩,Z982,Z1809,Z2908⟩,⟨⟨(R u65 Z437 65),Z4040,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1156 85),(R u36 Z2017 36),Z3428⟩,⟨⟨Z551,Z4134,Z551,Z551⟩,(R (R Z1367 u25 25) u59 59),Z2344,Z3645⟩,⟨Z769,Z1559,Z2652,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3904,(R u65 Z23 65),(R u65 Z23 65)⟩,Z817,(R (R (R Z1629 u16 16) u28 28) u64 64),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z191 u100 100),Z3985,(R Z191 u100 100),(R Z191 u100 100)⟩,Z1034,(R u101 Z1891 101),Z3199⟩,⟨⟨Z486,Z4065,Z486,Z486⟩,Z1200,Z2117,Z3505⟩,⟨Z609,(R u21 Z1449 21),Z2409,Z3721⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3924,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z908 u50 50),Z1653,(R u63 Z2811 63)⟩,⟨⟨Z308,Z4006,Z308,Z308⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1932 101),(R (R Z3312 u124 124) u127 127)⟩,⟨⟨Z506,Z4086,Z506,Z506⟩,Z1223,(R u123 Z2202 123),Z3547⟩,⟨Z657,Z1515,Z2466,Z3784⟩⟩,⟨⟨⟨Z113,Z3944,Z113,Z113⟩,Z954,(R u114 Z1755 114),Z2875⟩,⟨⟨Z382,Z4025,Z382,Z382⟩,(R u85 Z1112 85),(R u101 Z1985 101),Z3337⟩,⟨⟨Z534,Z4118,Z534,Z534⟩,Z1331,(R u37 Z2278 37),Z3613⟩,⟨Z709,Z1541,(R (R u114 (R Z2592 u113 113) 114) u122 122),Z3830⟩⟩,⟨⟨⟨Z155,Z3965,Z155,Z155⟩,Z988,(R Z1814 u100 100),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z460,Z4045,Z460,Z460⟩,(R u85 Z1167 85),Z2025,Z3436⟩,⟨⟨Z559,(R Z4138 u124 124),Z559,Z559⟩,(R Z1388 u89 89),Z2352,Z3656⟩,⟨Z774,(R u63 Z1566 63),Z2656,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3909,(R u65 Z31 65),(R u65 Z31 65)⟩,Z821,Z1633,(R Z2775 u50 50)⟩,⟨⟨Z286,Z3989,Z286,Z286⟩,Z1038,(R u101 Z1896 101),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨⟨Z492,Z4070,Z492,Z492⟩,Z1205,(R (R (R Z2164 u105 105) u110 110) u122 122),Z3512⟩,⟨Z614,(R u85 Z1481 85),Z2417,Z3746⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3929,(R u65 Z68 65),(R u65 Z68 65)⟩,Z923,Z1657,(R u63 Z2815 63)⟩,⟨⟨Z332,Z4010,Z332,Z332⟩,(R u21 Z1080 21),(R u101 Z1938 101),Z3318⟩,⟨⟨Z515,Z4092,Z515,Z515⟩,Z1227,(R u123 Z2206 123),Z3566⟩,⟨(R Z668 u69 69),Z1524,(R Z2482 u110 110),Z3792⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3950,(R u65 Z118 65),(R u65 Z118 65)⟩,Z967,Z1765,(R Z2884 u64 64)⟩,⟨⟨Z403,Z4030,Z403,Z403⟩,(R u21 Z1131 21),(R u101 Z1995 101),Z3384⟩,⟨⟨Z542,Z4122,Z542,Z542⟩,(R (R Z1339 u89 89) u122 122),Z2330,Z3617⟩,⟨(R Z721 u110 110),Z1545,Z2604,Z3854⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3970,(R u36 Z159 36),(R u36 Z159 36)⟩,(R Z1010 u28 28),(R u36 Z1828 36),(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z466,Z4050,Z466,Z466⟩,(R u85 Z1171 85),Z2031,Z3451⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4150,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,Z1425,Z2383,Z3663⟩,⟨Z805,(R u63 Z1573 63),(R u36 Z2666 36),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z3915 u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 (R u1 Z836 1) 21),Z1639,(R u114 Z2792 114)⟩,⟨⟨Z290,Z3995,Z290,Z290⟩,(R u21 Z1044 21),Z1905,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z498,Z4075,Z498,Z498⟩,Z1215,(R (R Z2169 u110 110) u122 122),Z3519⟩,⟨Z618,Z1501,(R Z2434 u127 127),Z3756⟩⟩,⟨⟨⟨Z87,Z3934,Z87,Z87⟩,(R u114 Z929 114),(R u37 (R u1 Z1672 1) 37),Z2829⟩,⟨⟨Z343,Z4014,Z343,Z343⟩,(R u85 Z1104 85),(R u37 Z1959 37),Z3323⟩,⟨⟨Z519,Z4096,Z519,Z519⟩,Z1231,Z2253,Z3572⟩,⟨Z691,Z1530,Z2486,Z3817⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3956,(R u65 Z129 65),(R u65 Z129 65)⟩,Z972,(R u36 Z1774 36),Z2903⟩,⟨⟨(R u1 Z408 1),Z4035,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1142 21),(R u101 Z2000 101),Z3415⟩,⟨⟨Z546,Z4128,Z546,Z546⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2340,Z3632⟩,⟨(R Z747 u16 16),Z1553,(R (R Z2618 u49 49) u59 59),Z3861⟩⟩,⟨⟨⟨Z173,Z3976,Z173,Z173⟩,(R Z1015 u28 28),(R (R u36 Z1840 36) u44 44),(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨Z473,Z4055,Z473,Z473⟩,Z1189,Z2047,Z3458⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z4155,(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,Z1432,(R u63 Z2388 63),Z3670⟩,⟨Z809,Z1585,(R u114 Z2677 114),Z3896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3901,(R u65 Z19 65),(R u65 Z19 65)⟩,Z814,Z1606,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z184,Z3982,Z184,Z184⟩,Z1029,(R u37 (R Z1888 u5 5) 37),(R u58 Z3177 58)⟩,⟨⟨Z480,Z4061,Z480,Z480⟩,Z1196,(R Z2058 u100 100),Z3495⟩,⟨⟨Z601,(R Z4162 u124 124),Z601,Z601⟩,(R Z1445 u124 124),(R u63 Z2399 63),Z3708⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3921,(R u1 Z43 1),(R u1 Z43 1)⟩,Z894,Z1648,(R u114 Z2798 114)⟩,⟨⟨(R Z298 u69 69),Z4000,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1066 85),(R u37 Z1911 37),Z3306⟩,⟨⟨Z503,Z4083,Z503,Z503⟩,Z1220,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3540⟩,⟨Z647,Z1512,(R (R Z2459 u16 16) u64 64),Z3762⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3940,(R u1 Z102 1),(R u1 Z102 1)⟩,Z944,(R u36 Z1725 36),(R Z2856 u127 127)⟩,⟨⟨(R Z375 u16 16),Z4021,(R Z375 u16 16),(R Z375 u16 16)⟩,(R u85 Z1109 85),(R u37 Z1971 37),Z3331⟩,⟨⟨Z531,Z4114,Z531,Z531⟩,Z1325,(R (R Z2274 u100 100) u124 124),Z3593⟩,⟨Z698,Z1538,(R (R u114 (R Z2588 u113 113) 114) u122 122),Z3826⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3962,(R u36 Z150 36),(R u36 Z150 36)⟩,Z983,Z1810,Z2909⟩,⟨⟨(R u65 Z443 65),Z4041,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1157 85),Z2019,Z3432⟩,⟨⟨Z555,Z4135,Z555,Z555⟩,(R u123 Z1374 123),Z2345,Z3651⟩,⟨Z771,(R u63 Z1560 63),(R u36 Z2653 36),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3905,(R u65 Z25 65),(R u65 Z25 65)⟩,Z818,(R (R Z1630 u16 16) u64 64),Z2753⟩,⟨⟨Z247,Z3986,Z247,Z247⟩,Z1035,(R u101 Z1892 101),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨⟨Z488,Z4066,Z488,Z488⟩,Z1201,Z2135,Z3506⟩,⟨Z611,(R u21 Z1461 21),Z2412,Z3722⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3925,(R u65 Z63 65),(R u65 Z63 65)⟩,Z920,Z1654,Z2812⟩,⟨⟨(R Z323 u5 5),Z4007,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1076,(R u101 Z1934 101),(R (R Z3313 u124 124) u127 127)⟩,⟨⟨Z507,Z4089,Z507,Z507⟩,Z1224,Z2203,Z3550⟩,⟨Z660,Z1516,Z2467,Z3787⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3945,(R u65 Z115 65),(R u65 Z115 65)⟩,Z956,Z1756,(R Z2880 u64 64)⟩,⟨⟨Z392,Z4027,Z392,Z392⟩,Z1128,(R u101 Z1986 101),Z3339⟩,⟨⟨Z538,Z4119,Z538,Z538⟩,(R (R Z1336 u89 89) u122 122),(R u37 Z2285 37),Z3614⟩,⟨Z718,Z1542,(R (R u114 Z2593 114) u122 122),Z3831⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3966,(R u36 Z156 36),(R u36 Z156 36)⟩,Z989,(R u36 Z1822 36),(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨Z462,Z4046,Z462,Z462⟩,(R u85 Z1168 85),(R u36 Z2028 36),Z3437⟩,⟨⟨Z564,Z4139,Z564,Z564⟩,Z1421,Z2354,Z3658⟩,⟨Z775,(R u63 Z1569 63),(R u36 Z2657 36),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3911,(R u65 Z32 65),(R u65 Z32 65)⟩,Z822,Z1634,(R Z2778 u50 50)⟩,⟨⟨Z287,Z3990,Z287,Z287⟩,Z1039,(R u101 Z1898 101),(R (R Z3210 u110 110) u122 122)⟩,⟨⟨Z495,Z4072,Z495,Z495⟩,Z1206,(R (R (R Z2166 u105 105) u110 110) u122 122),Z3514⟩,⟨Z615,(R u85 Z1487 85),Z2421,Z3747⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3930,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u114 Z924 114),Z1658,(R u63 Z2823 63)⟩,⟨⟨Z333,(R Z4011 u124 124),Z333,Z333⟩,(R u21 Z1081 21),(R u101 Z1941 101),Z3319⟩,⟨⟨Z516,Z4093,Z516,Z516⟩,Z1228,(R u123 Z2213 123),Z3568⟩,⟨(R Z669 u69 69),Z1525,(R Z2483 u110 110),Z3800⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3951,(R u65 Z126 65),(R u65 Z126 65)⟩,Z968,(R u36 Z1770 36),(R Z2885 u64 64)⟩,⟨⟨Z404,(R Z4031 u124 124),Z404,Z404⟩,(R u21 Z1133 21),(R u101 Z1997 101),Z3390⟩,⟨⟨Z543,Z4124,Z543,Z543⟩,(R Z1340 u122 122),Z2332,Z3618⟩,⟨(R Z723 u110 110),Z1546,Z2613,Z3858⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3971,(R u36 Z160 36),(R u36 Z160 36)⟩,(R Z1011 u28 28),(R u36 Z1834 36),(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z470,Z4051,Z470,Z470⟩,Z1180,Z2035,Z3452⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R Z4151 u124 124),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,Z1426,(R u63 Z2385 63),Z3665⟩,⟨Z806,Z1580,(R u36 Z2667 36),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3916,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 (R u1 Z842 1) 21),Z1641,Z2793⟩,⟨⟨Z293,Z3996,Z293,Z293⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1906 37),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z499,(R Z4076 u124 124),Z499,Z499⟩,Z1216,Z2170,Z3521⟩,⟨Z619,Z1503,Z2435,Z3758⟩⟩,⟨⟨⟨Z88,Z3935,Z88,Z88⟩,Z930,(R u101 (R u65 Z1692 65) 101),Z2838⟩,⟨⟨Z344,Z4017,Z344,Z344⟩,(R u85 Z1105 85),(R u37 Z1960 37),Z3325⟩,⟨⟨Z520,(R Z4097 u124 124),Z520,Z520⟩,Z1232,Z2256,Z3575⟩,⟨(R Z692 u16 16),Z1532,(R Z2487 u110 110),Z3820⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3957,(R u65 Z130 65),(R u65 Z130 65)⟩,Z979,(R u36 Z1775 36),Z2904⟩,⟨⟨(R u1 Z411 1),Z4036,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u21 Z1143 21),Z2009,Z3417⟩,⟨⟨Z547,Z4129,Z547,Z547⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2341,Z3635⟩,⟨(R Z749 u16 16),Z1554,(R Z2619 u59 59),Z3862⟩⟩,⟨⟨⟨Z175,Z3977,Z175,Z175⟩,Z1016,(R (R u36 Z1842 36) u44 44),(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨Z474,Z4056,Z474,Z474⟩,Z1190,Z2051,Z3465⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R Z4156 u124 124),(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,Z1434,Z2389,Z3672⟩,⟨Z810,Z1587,Z2680,Z3897⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3902,(R u65 Z21 65),(R u65 Z21 65)⟩,Z815,(R (R Z1627 u16 16) u28 28),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z189 u100 100),Z3983,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1030,(R u101 Z1889 101),Z3178⟩,⟨⟨Z481,(R Z4062 u124 124),Z481,Z481⟩,Z1197,(R Z2059 u100 100),Z3500⟩,⟨⟨Z603,Z4163,Z603,Z603⟩,(R Z1446 u124 124),(R u63 Z2401 63),Z3716⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3922,(R u1 Z44 1),(R u1 Z44 1)⟩,Z897,Z1650,Z2803⟩,⟨⟨Z300,Z4003,Z300,Z300⟩,(R u85 Z1068 85),(R u37 Z1913 37),Z3310⟩,⟨⟨Z504,Z4084,Z504,Z504⟩,Z1221,(R (R Z2195 u44 44) u59 59),Z3545⟩,⟨Z648,Z1513,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3763⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3942,(R u1 Z103 1),(R u1 Z103 1)⟩,Z945,(R u36 Z1727 36),(R Z2858 u127 127)⟩,⟨⟨(R Z378 u16 16),Z4023,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u85 Z1110 85),(R u37 Z1972 37),Z3333⟩,⟨⟨Z532,Z4115,Z532,Z532⟩,Z1326,(R (R Z2275 u100 100) u124 124),Z3601⟩,⟨Z700,Z1539,(R (R u114 (R Z2589 u113 113) 114) u122 122),Z3828⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3963,(R u36 Z151 36),(R u36 Z151 36)⟩,Z984,(R Z1812 u100 100),Z2910⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4043,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,(R u85 Z1159 85),(R u36 Z2022 36),Z3433⟩,⟨⟨Z556,Z4136,Z556,Z556⟩,(R u123 Z1377 123),Z2349,Z3652⟩,⟨Z772,(R u63 Z1562 63),Z2654,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3907,(R u65 Z26 65),(R u65 Z26 65)⟩,Z819,(R (R (R Z1631 u16 16) u28 28) u64 64),Z2767⟩,⟨⟨Z261,Z3987,Z261,Z261⟩,Z1036,(R u101 Z1894 101),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z489,Z4068,Z489,Z489⟩,Z1202,(R (R Z2139 u41 41) u44 44),Z3508⟩,⟨Z612,(R (R Z1470 u25 25) u61 61),Z2413,Z3724⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3926,(R u65 Z65 65),(R u65 Z65 65)⟩,Z921,Z1655,Z2813⟩,⟨⟨(R Z326 u5 5),Z4008,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u21 Z1077 21),(R u101 Z1935 101),(R (R Z3315 u124 124) u127 127)⟩,⟨⟨Z512,Z4090,Z512,Z512⟩,Z1225,(R u123 Z2204 123),Z3563⟩,⟨(R Z665 u69 69),Z1517,Z2478,Z3789⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3946,(R u65 Z116 65),(R u65 Z116 65)⟩,Z959,(R u114 Z1758 114),(R Z2881 u64 64)⟩,⟨⟨Z400,Z4028,Z400,Z400⟩,Z1129,(R u101 Z1987 101),Z3341⟩,⟨⟨Z539,Z4120,Z539,Z539⟩,(R (R Z1337 u89 89) u122 122),(R u101 Z2317 101),Z3615⟩,⟨(R Z719 u110 110),Z1543,Z2594,Z3832⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3967,(R u36 Z157 36),(R u36 Z157 36)⟩,Z990,(R u36 Z1824 36),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z463,(R Z4047 u124 124),Z463,Z463⟩,(R u85 Z1169 85),(R u36 Z2029 36),Z3439⟩,⟨⟨Z565,Z4148,Z565,Z565⟩,Z1422,Z2355,Z3660⟩,⟨Z776,(R u63 Z1571 63),(R u36 Z2664 36),Z3881⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3913,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z823,Z1635,(R u114 Z2790 114)⟩,⟨⟨Z288,Z3991,Z288,Z288⟩,Z1040,(R u101 Z1901 101),(R u63 Z3231 63)⟩,⟨⟨Z496,Z4073,Z496,Z496⟩,Z1213,(R (R Z2167 u105 105) u122 122),Z3515⟩,⟨Z616,(R (R Z1496 u89 89) u125 125),Z2426,Z3749⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3931,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u114 Z925 114),Z1659,(R u63 Z2824 63)⟩,⟨⟨Z334,(R Z4012 u124 124),Z334,Z334⟩,(R u21 Z1085 21),(R Z1957 u110 110),Z3321⟩,⟨⟨Z517,Z4094,Z517,Z517⟩,Z1229,(R Z2218 u105 105),Z3569⟩,⟨Z671,Z1527,(R Z2484 u110 110),Z3810⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3952,(R u65 Z127 65),(R u65 Z127 65)⟩,Z969,(R u36 Z1771 36),Z2887⟩,⟨⟨Z405,Z4032,Z405,Z405⟩,(R u21 Z1140 21),(R u101 Z1998 101),Z3399⟩,⟨⟨Z544,Z4126,Z544,Z544⟩,Z1341,Z2333,Z3619⟩,⟨Z724,Z1548,(R (R Z2615 u49 49) u59 59),Z3859⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3972,(R u36 Z161 36),(R u36 Z161 36)⟩,(R Z1013 u28 28),(R u36 Z1837 36),(R u58 (R Z2972 u50 50) 58)⟩,⟨⟨Z471,Z4052,Z471,Z471⟩,Z1182,Z2045,Z3454⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z4152,(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,Z1428,Z2386,Z3666⟩,⟨Z807,Z1582,(R Z2669 u50 50),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3918,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 (R u65 Z862 65) 85),Z1643,Z2794⟩,⟨⟨(R Z294 u69 69),Z3997,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u85 Z1060 85),(R u37 Z1907 37),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z500,Z4077,Z500,Z500⟩,Z1217,Z2188,Z3522⟩,⟨Z621,Z1504,Z2437,Z3759⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3936,(R u1 Z90 1),(R u1 Z90 1)⟩,Z936,(R u101 (R u65 Z1698 65) 101),Z2839⟩,⟨⟨Z346,Z4018,Z346,Z346⟩,(R u85 Z1106 85),(R u37 Z1961 37),Z3326⟩,⟨⟨Z521,(R Z4098 u124 124),Z521,Z521⟩,Z1288,Z2262,Z3577⟩,⟨(R Z693 u16 16),Z1533,(R u114 Z2579 114),Z3821⟩⟩,⟨⟨⟨Z139,(R Z3958 u124 124),Z139,Z139⟩,Z980,Z1785,Z2906⟩,⟨⟨(R u1 Z417 1),Z4037,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u21 Z1144 21),Z2011,Z3424⟩,⟨⟨Z548,(R Z4130 u124 124),Z548,Z548⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2342,Z3639⟩,⟨Z751,(R u63 Z1557 63),(R Z2643 u113 113),Z3863⟩⟩,⟨⟨⟨Z178,(R Z3978 u124 124),Z178,Z178⟩,Z1018,(R (R u36 Z1843 36) u44 44),(R (R (R u123 Z3050 123) u124 124) u127 127)⟩,⟨⟨Z475,Z4058,Z475,Z475⟩,Z1191,Z2052,Z3467⟩,⟨⟨Z593,(R Z4157 u124 124),Z593,Z593⟩,Z1437,(R u63 Z2390 63),Z3680⟩,⟨Z811,Z1591,(R u114 Z2686 114),Z3898⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
