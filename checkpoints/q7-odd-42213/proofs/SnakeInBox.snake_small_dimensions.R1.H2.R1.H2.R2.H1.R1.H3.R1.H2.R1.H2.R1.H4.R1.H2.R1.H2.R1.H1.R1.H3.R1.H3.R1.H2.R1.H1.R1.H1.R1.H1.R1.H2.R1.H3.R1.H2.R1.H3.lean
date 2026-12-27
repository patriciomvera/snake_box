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
private def s2612788 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10201530392) (lf 57349) (lf 57349)) (lf 10773096719422698307588) (lf 9445602264933595545776) (lf 9372026984762365821102)) (node (node (lf 86321394720901) (lf 16912769148) (lf 86321394720901) (lf 86321394720901)) (lf 1532077) (lf 6376005711) (lf 3162371)) (node (node (lf 99516071190661) (lf 1597547) (lf 99516071190661) (lf 99516071190661)) (lf 132504104607917) (lf 1794139) (lf 3408183)) (node (lf 120407194820755) (lf 68723570810925) (lf 15570862244) (lf 3285391))) (node (node (node (lf 2483101701) (lf 15771861020) (lf 2483101701) (lf 2483101701)) (lf 56627600613383) (lf 14295801989) (lf 9445818464106941382832)) (node (node (lf 113810124972175) (lf 139649252048936) (lf 113810124972175) (lf 113810124972175)) (lf 12685025453) (lf 6510223439) (lf 3490065)) (node (node (lf 47830836371475) (lf 14228062292) (lf 47830836371475) (lf 47830836371475)) (lf 103366442524836) (lf 105181121517887267174711324) (lf 3195205)) (node (lf 103914386186381) (lf 103915996946589) (lf 7047274537) (lf 3187075))) (node (node (node (lf 4765048839) (lf 15771877406) (lf 4765048839) (lf 4765048839)) (lf 8486285992611741450374) (lf 1477224662940811272) (lf 2072701)) (node (node (lf 936845489248256140) (lf 13087719478) (lf 936845489248256140) (lf 936845489248256140)) (lf 12819243183) (lf 132506252353681) (lf 3522845)) (node (node (lf 118208171532435) (lf 138553498501216) (lf 118208171532435) (lf 118208171532435)) (lf 12282290327) (lf 140202833862875) (lf 3359055)) (node (lf 999903581552459918) (lf 69823216705591) (lf 1941613) (lf 92368640737296))) (node (node (node (lf 2751537157) (lf 14227767331) (lf 2751537157) (lf 2751537157)) (lf 128104984289445) (lf 1053962173398220994) (lf 141304358756543)) (node (node (lf 46731190542357) (lf 126456722931776) (lf 46731190542357) (lf 46731190542357)) (lf 62126769446957) (lf 188022797295638) (lf 3522857)) (node (node (lf 119309428007063) (lf 16107110512) (lf 119309428007063) (lf 119309428007063)) (lf 1531963) (lf 6510338141) (lf 3375457)) (node (lf 6510092317) (lf 140200551833759) (lf 69826572574799) (lf 86871619387416)))) (node (node (node (node (lf 1106053) (lf 10469269532) (lf 1106053) (lf 1106053)) (lf 11611218085) (lf 1153027620096901296) (lf 13577312605488510992464)) (node (node (lf 112710479126669) (lf 100066832859176) (lf 112710479126669) (lf 112710479126669)) (lf 1925295) (lf 100949364644900102929432590) (lf 3252619)) (node (node (lf 117108525670533) (lf 983107) (lf 117108525670533) (lf 117108525670533)) (lf 132503030800529) (lf 14967070875) (lf 3522871)) (node (lf 981886983818403986) (lf 106115557187765) (lf 61029808136231) (lf 3441009))) (node (node (node (lf 9463472261) (lf 139648446742556) (lf 9463472261) (lf 9463472261)) (lf 88859811120685952352403462) (lf 6912925767) (lf 991285)) (node (node (lf 113811198828687) (lf 13087703092) (lf 113811198828687) (lf 113811198828687)) (lf 11611185293) (lf 62128917192781) (lf 3277077)) (node (node (lf 47832446984199) (lf 126458199326806) (lf 47832446984199) (lf 47832446984199)) (lf 846777897163456660) (lf 69825498701915) (lf 3408201)) (node (lf 103364630364300) (lf 7084401006900703232156) (lf 8121032745) (lf 3506557))) (node (node (node (lf 13355786375) (lf 139648580960286) (lf 13355786375) (lf 13355786375)) (lf 26940786647049) (lf 745549) (lf 141304224653501)) (node (node (lf 1812127763) (lf 126456051843126) (lf 1812127763) (lf 1812127763)) (lf 11745419407) (lf 6241820741) (lf 3326241)) (node (node (lf 118209782210711) (lf 131956831289446) (lf 118209782210711) (lf 118209782210711)) (lf 101717107974297) (lf 123710025162911) (lf 3408215)) (node (lf 6509813789) (lf 96114251522628260181950494) (lf 13429788191944845393964) (lf 9664225296))) (node (node (node (lf 2751668233) (lf 15033172003) (lf 2751668233) (lf 2751668233)) (lf 128104984289417) (lf 7315529805) (lf 141304359002305)) (node (node (lf 83417800140907063963435012) (lf 12885884992) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 62126769446929) (lf 14564384967) (lf 3260715)) (node (node (lf 972861642219094152) (lf 17046683768) (lf 972861642219094152) (lf 972861642219094152)) (lf 12819341499) (lf 141302345490649) (lf 3514795)) (node (lf 6510092305) (lf 4362592305) (lf 110621361574202983892762670) (lf 98966247473176)))) (node (node (node (node (lf 1204359) (lf 100066027552796) (lf 1204359) (lf 1204359)) (lf 99517413499013) (lf 1614019) (lf 141303419363565)) (node (node (lf 774704907479523460) (lf 116559507521576) (lf 774704907479523460) (lf 774704907479523460)) (lf 3288703013) (lf 14027448463) (lf 3350935)) (node (node (lf 7822122132367603810436) (lf 17046683715) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 8855234388183685070992) (lf 68725987057749) (lf 3326271)) (node (lf 4093878299) (lf 139100906021045) (lf 13208364209916567142438) (lf 3252619))) (node (node (node (lf 11074117765) (lf 100066161770526) (lf 11074117765) (lf 11074117765)) (lf 100616656707719) (lf 127007486173319) (lf 2089191)) (node (node (lf 82209907429028706310520840) (lf 126455917625396) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 15906218125) (lf 62128917192721) (lf 3326231)) (node (node (lf 118207768879251) (lf 14362280022) (lf 118207768879251) (lf 118207768879251)) (lf 170428463505430) (lf 69825498701903) (lf 3539273)) (node (lf 87421577519247) (lf 35738356244535) (lf 132506789404841) (lf 3441023))) (node (node (node (lf 11208417415) (lf 12080930868) (lf 11208417415) (lf 11208417415)) (lf 10920940888539839889416) (lf 1679555) (lf 16980476092)) (node (node (lf 10403111059) (lf 12214796342) (lf 10403111059) (lf 10403111059)) (lf 16040452239) (lf 14497259716) (lf 3211559)) (node (node (lf 7896026205551422750854) (lf 16107044971) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 106115288703145) (lf 122610245099679) (lf 3539287)) (node (lf 4362330129) (lf 106115691372719) (lf 139104396091597) (lf 123154966773776))) (node (node (node (lf 92919001325703) (lf 1925155) (lf 92919001325703) (lf 92919001325703)) (lf 8560081976655523119240) (lf 100344827939109294114897932) (lf 141304224686305)) (node (node (lf 99516071190675) (lf 14228676692) (lf 99516071190675) (lf 99516071190675)) (lf 97318524493969) (lf 123709622509781) (lf 3211569)) (node (lf 1269787) (lf 1548349) (lf 140752589668568) (lf 3457383)) (node (lf 303139) (lf 106115691421873) (lf 140203907735727) (lf 13087473688)))) (node (node (node (node (lf 1597587) (lf 116558702215196) (lf 1597587) (lf 1597587)) (lf 1368103) (lf 5704818693) (lf 9445818464107210014928)) (node (node (lf 87420906365063) (lf 15771959336) (lf 87420906365063) (lf 87420906365063)) (lf 7315234853) (lf 14966972559) (lf 3547567)) (node (node (lf 30238650343447) (lf 126458065109076) (lf 30238650343447) (lf 30238650343447)) (lf 1387141674136010772) (lf 68725987057693) (lf 3440961)) (node (lf 6241361941) (lf 139101174472885) (lf 7584161895) (lf 3449251))) (node (node (node (lf 13221798021) (lf 116558836432926) (lf 13221798021) (lf 13221798021)) (lf 127005338427527) (lf 4765294601) (lf 1892535)) (node (node (lf 114910844559501) (lf 138550545711156) (lf 114910844559501) (lf 114910844559501)) (lf 4228259887) (lf 132505178595473) (lf 3490073)) (node (node (lf 100615582834823) (lf 15033262176) (lf 100615582834823) (lf 100615582834823)) (lf 105015777091751) (lf 69825364418591) (lf 3260747)) (node (lf 122608365592727) (lf 69823350956087) (lf 893035) (lf 83572547584016))) (node (node (node (lf 1122313) (lf 12886237248) (lf 1122313) (lf 1122313)) (lf 92919941079177) (lf 1794255) (lf 210015244632158)) (node (node (lf 29138736029715) (lf 13087801408) (lf 29138736029715) (lf 29138736029715)) (lf 62125695688745) (lf 118761551593620) (lf 3375401)) (node (node (lf 1261021641035644936) (lf 16912449643) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 864792845495992488) (lf 140202699514015) (lf 3277149)) (node (lf 4362313753) (lf 140200686117023) (lf 15906480301) (lf 9664659472))) (node (node (node (lf 92919001391241) (lf 16107462768) (lf 92919001391241) (lf 92919001391241)) (lf 385069) (lf 15906480325) (lf 1157564759124345056)) (node (node (lf 117110136283283) (lf 15033983072) (lf 117110136283283) (lf 117110136283283)) (lf 132503030849681) (lf 123159866687700) (lf 3473717)) (node (lf 102815008792731) (lf 35738221977645) (lf 15637979301) (lf 3178861)) (node (lf 1351717) (lf 106115557171377) (lf 140203773255855) (lf 126454038577176))))) (node (node (node (node (node (lf 155653) (lf 138548666662936) (lf 155653) (lf 155653)) (lf 10773132750418740527108) (lf 1153027620231151800) (lf 1974385)) (node (node (lf 95117487743109) (lf 17046683683) (lf 95117487743109) (lf 95117487743109)) (lf 1925293) (lf 6375989319) (lf 3187075)) (node (node (lf 117108257235077) (lf 1925315) (lf 117108257235077) (lf 117108257235077)) (lf 132503030833297) (lf 6376104027) (lf 3424567)) (node (lf 120409073901723) (lf 68723570810909) (lf 15839297700) (lf 3309935))) (node (node (node (lf 4630585349) (lf 131951865233436) (lf 4630585349) (lf 4630585349)) (lf 56628540203047) (lf 954875284410613892) (lf 9445818463007429755056)) (node (node (lf 113811198713999) (lf 100067638165556) (lf 113811198713999) (lf 113811198713999)) (lf 11879686285) (lf 7583965263) (lf 3391763)) (node (node (lf 47832446984211) (lf 138552693194836) (lf 47832446984211) (lf 47832446984211)) (lf 103366442524820) (lf 105181121531399715324264476) (lf 3227973)) (node (lf 846763051944411276) (lf 139100905971885) (lf 8121098345) (lf 3219847))) (node (node (node (lf 9597689991) (lf 131951999451166) (lf 9597689991) (lf 9597689991)) (lf 8486322024707295297670) (lf 1477237857080344584) (lf 8389500989)) (node (node (lf 936845489248256136) (lf 116560447045686) (lf 936845489248256136) (lf 936845489248256136)) (lf 11879702671) (lf 1080987069898670284) (lf 3178785)) (node (node (lf 118209782145171) (lf 139653010145376) (lf 118209782145171) (lf 118209782145171)) (lf 855785096552431766) (lf 123710025195679) (lf 3211601)) (node (lf 999903581552427150) (lf 69823216705567) (lf 68727060930637) (lf 98965710602256))) (node (node (node (lf 22541666230281) (lf 14228414548) (lf 22541666230281) (lf 22541666230281)) (lf 101716168319113) (lf 1679437) (lf 1153061708313116862)) (node (node (lf 29138736029701) (lf 12885778496) (lf 29138736029701) (lf 29138736029701)) (lf 35737416572945) (lf 188022327394326) (lf 3162411)) (node (node (lf 101715094446217) (lf 138554572243056) (lf 101715094446217) (lf 101715094446217)) (lf 4228358203) (lf 6510338129) (lf 3408225)) (node (lf 4362280977) (lf 140200551768223) (lf 69826572574767) (lf 10200834072)))) (node (node (node (node (lf 1204357) (lf 10940022812) (lf 1204357) (lf 1204357)) (lf 99517145063557) (lf 1597507) (lf 13577312605488510992432)) (node (node (lf 112711552868493) (lf 105564391079976) (lf 112711552868493) (lf 112711552868493)) (lf 1925307) (lf 14027448519) (lf 3260675)) (node (node (lf 117110136348821) (lf 1597560) (lf 117110136348821) (lf 117110136348821)) (lf 132504104607889) (lf 14899962010) (lf 3391803)) (node (lf 981886983952621714) (lf 106115557187741) (lf 1612349146718330950) (lf 3457393))) (node (node (node (lf 10000343173) (lf 10940039198) (lf 10000343173) (lf 10000343173)) (lf 100617059377319) (lf 5839052807) (lf 1024085)) (node (node (lf 927837190414786694) (lf 116560312827956) (lf 927837190414786694) (lf 927837190414786694)) (lf 15906218149) (lf 7584096337) (lf 3162391)) (node (node (lf 84022336846697872777953286) (lf 14362173526) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1499191) (lf 53332690001999) (lf 3424585)) (node (lf 103364630315148) (lf 9298023808194401697964) (lf 13282196226605860044840) (lf 3359103))) (node (node (node (lf 10134610055) (lf 11274616867) (lf 10134610055) (lf 10134610055)) (lf 57727649128457) (lf 745551) (lf 17181941996)) (node (node (lf 1234000593027235859) (lf 12214689846) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 16040452263) (lf 51132995510293) (lf 3178789)) (node (node (lf 118209782145159) (lf 15436021862) (lf 118209782145159) (lf 118209782145159)) (lf 106115288719529) (lf 140202833862863) (lf 3424599)) (node (lf 2080579601) (lf 106115691405495) (lf 16980517101) (lf 13087408144))) (node (node (node (lf 79790579942186610048679940) (lf 15033720928) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 128105521160329) (lf 6241755205) (lf 141304358904033)) (node (node (lf 83418980732527781374738436) (lf 138551351017536) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 91880723694654925561987088) (lf 14564384919) (lf 3309867)) (node (node (lf 972878684850667668) (lf 139654889193596) (lf 972878684850667668) (lf 972878684850667668)) (lf 12685107355) (lf 141302345441489) (lf 3539297)) (node (lf 10625612833327407104016) (lf 4362575921) (lf 132507192058063) (lf 100065759117336)))) (node (node (node (node (lf 1335431) (lf 105563585773596) (lf 1335431) (lf 1335431)) (lf 12148121765) (lf 1630403) (lf 141303419314385)) (node (node (lf 918828891648401540) (lf 117659019165736) (lf 918828891648401540) (lf 918828891648401540)) (lf 4094042157) (lf 14966972615) (lf 3449251)) (node (node (lf 1237015) (lf 17047249022) (lf 1237015) (lf 1237015)) (lf 8855301943827497320592) (lf 53332555767837) (lf 3350935)) (node (lf 6241361947) (lf 139100906021021) (lf 1071984270166769830) (lf 3375481))) (node (node (node (lf 13221601413) (lf 105563719991326) (lf 13221601413) (lf 13221601413)) (lf 127005875314855) (lf 1035945575865442498) (lf 2089175)) (node (node (lf 79724190736521) (lf 15772057652) (lf 79724190736521) (lf 79724190736521)) (lf 8707709976289488437388) (lf 101553901350691461298487312) (lf 3375385)) (node (node (lf 87421443301511) (lf 138552827412566) (lf 87421443301511) (lf 87421443301511)) (lf 170427993604118) (lf 69825498701855) (lf 3162443)) (node (lf 105014032031895) (lf 69823350956091) (lf 16175145129) (lf 3473791))) (node (node (node (lf 13355901063) (lf 12214255651) (lf 13355901063) (lf 13355901063)) (lf 10920940892388331929608) (lf 1794253) (lf 140754468831420)) (node (node (lf 84672462880915) (lf 138550679928886) (lf 84672462880915) (lf 84672462880915)) (lf 8781505959783715618958) (lf 14497259668) (lf 3227943)) (node (node (lf 1253401) (lf 16108052592) (lf 1253401) (lf 1253401)) (lf 106115288703129) (lf 140202699612319) (lf 3391835)) (node (lf 6509813777) (lf 106115691372703) (lf 139104396091565) (lf 126453501706256))) (node (node (node (lf 84122371432581) (lf 1335403) (lf 84122371432581) (lf 84122371432581)) (lf 8560118005452542083208) (lf 14027432133) (lf 141304224686273)) (node (node (lf 117108257235091) (lf 14362001475) (lf 117108257235091) (lf 117108257235091)) (lf 132503030849705) (lf 119311441764505) (lf 3375413)) (node (lf 10404224882845128286226) (lf 35738222026805) (lf 140752589668560) (lf 3506535)) (node (lf 319523) (lf 141300197744829) (lf 140203773452495) (lf 116558433779736)))) (node (node (node (node (lf 873787397950718084) (lf 117658213859356) (lf 873787397950718084) (lf 873787397950718084)) (lf 30239724216359) (lf 11953868503918561476612) (lf 9445818464107210014896)) (node (node (lf 96216999387271) (lf 131952670539816) (lf 96216999387271) (lf 96216999387271)) (lf 7315365933) (lf 16040714383) (lf 3383707)) (node (node (lf 47830836387863) (lf 14227955796) (lf 47830836387863) (lf 47830836387863)) (lf 103916265447589) (lf 105181121531399715726983244) (lf 3522881)) (node (lf 6241624093) (lf 106115557073053) (lf 62129454243881) (lf 3473785))) (node (node (node (lf 7231862348606289805445) (lf 117658348077086) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127005875298439) (lf 5436399625) (lf 1761463)) (node (node (lf 792713258540826760) (lf 139650057355316) (lf 792713258540826760) (lf 792713258540826760)) (lf 7449485359) (lf 132506252353741) (lf 3522841)) (node (node (lf 118207768879239) (lf 15772418144) (lf 118207768879239) (lf 118207768879239)) (lf 105015777091735) (lf 105784551419033653416149022) (lf 3293515)) (node (lf 855771350710796430) (lf 69823350956079) (lf 909419) (lf 85771570872336))) (node (node (node (lf 1677795335) (lf 1597475) (lf 1677795335) (lf 1677795335)) (lf 101716705222823) (lf 1925327) (lf 210015244632126)) (node (node (lf 46731190509587) (lf 116561118134336) (lf 46731190509587) (lf 46731190509587)) (lf 62126769446959) (lf 1761367) (lf 3424553)) (node (node (lf 84122774184073) (lf 16913358972) (lf 84122774184073) (lf 84122774184073)) (lf 833265998702641304) (lf 9371954918371161194702) (lf 3293533)) (node (lf 6509797401) (lf 105015911309471) (lf 9298240007368015970476) (lf 138548129792016))) (node (node (node (lf 756683911430455428) (lf 983075) (lf 756683911430455428) (lf 756683911430455428)) (lf 483373) (lf 13758931085) (lf 1157564759124345024)) (node (node (lf 86321931657349) (lf 15435874371) (lf 86321931657349) (lf 86321931657349)) (lf 106114751766697) (lf 119311374647448) (lf 3506485)) (node (lf 120407194837147) (lf 35738221977629) (lf 15906414757) (lf 3195245)) (node (lf 29140078370853) (lf 141300197728433) (lf 9372026984762366017742) (lf 10201423896))))) (node (node (node (node (node (lf 548869) (lf 139648178307096) (lf 548869) (lf 548869)) (lf 99517413531813) (lf 1153027620231151792) (lf 62129856716849)) (node (node (lf 112709673787525) (lf 17046986878) (lf 112709673787525) (lf 112709673787525)) (lf 1433763) (lf 5302181903) (lf 3195139)) (node (node (lf 117110136316053) (lf 16107044931) (lf 117110136316053) (lf 117110136316053)) (lf 106114751733905) (lf 6241869851) (lf 3473719)) (node (lf 837756402579759250) (lf 95509714830349899919622172) (lf 129757942939812) (lf 3342703))) (node (node (node (lf 2483200005) (lf 10469965852) (lf 2483200005) (lf 2483200005)) (lf 56628540137479) (lf 1630279) (lf 1024121)) (node (node (lf 96217938911367) (lf 105565196386356) (lf 96217938911367) (lf 96217938911367)) (lf 15906250925) (lf 6510223437) (lf 3490067)) (node (node (lf 47830836371463) (lf 139652204838996) (lf 47830836371463) (lf 47830836371463)) (lf 101167217803412) (lf 1826911) (lf 3342661)) (node (lf 86321998758028) (lf 139100905971869) (lf 66528037642281) (lf 3375485))) (node (node (node (lf 10134560903) (lf 10604183582) (lf 10134560903) (lf 10134560903)) (lf 1384489) (lf 1477237857751449608) (lf 68726792364093)) (node (node (lf 936845489248239752) (lf 117659958689846) (lf 936845489248239752) (lf 936845489248239752)) (lf 16040468655) (lf 1080978823360118928) (lf 3211553)) (node (node (lf 100615985488007) (lf 15435915366) (lf 100615985488007) (lf 100615985488007)) (lf 106115288719541) (lf 123710025162959) (lf 3391829)) (node (lf 2080612377) (lf 69823216672815) (lf 68727060930605) (lf 100065222246416))) (node (node (node (lf 1677860873) (lf 14362001443) (lf 1677860873) (lf 1677860873)) (lf 128105521160357) (lf 5436448837) (lf 141304359002353)) (node (node (lf 46732801155093) (lf 15772155968) (lf 46732801155093) (lf 46732801155093)) (lf 62126769446953) (lf 1540282755446259734) (lf 3195179)) (node (node (lf 119309428007049) (lf 139654083887216) (lf 119309428007049) (lf 119309428007049)) (lf 4094124059) (lf 1585320401457348688) (lf 3473761)) (node (lf 6509764625) (lf 9371810785588751548590) (lf 110620845065368920025317422) (lf 10939990040)))) (node (node (node (node (lf 1335429) (lf 92369446043676) (lf 1335429) (lf 1335429)) (lf 12148088997) (lf 565315) (lf 13577312605488242360368)) (node (node (lf 95118293049477) (lf 11274838056) (lf 95118293049477) (lf 95118293049477)) (lf 1053944579064430754) (lf 14966989007) (lf 3293443)) (node (node (lf 117110136283269) (lf 16912449603) (lf 117110136283269) (lf 117110136283269)) (lf 7084346957107568115856) (lf 68725987057755) (lf 3440955)) (node (lf 1286173) (lf 139101174472891) (lf 1612349146718330918) (lf 3482023))) (node (node (node (lf 11074084997) (lf 92369580261406) (lf 11074084997) (lf 11074084997)) (lf 96218610196615) (lf 56630687883271) (lf 1024053)) (node (node (lf 927837191354310790) (lf 117659824472116) (lf 927837191354310790) (lf 927837191354310790)) (lf 12684992653) (lf 6510223377) (lf 3211543)) (node (node (lf 87421443301523) (lf 15772336214) (lf 87421443301523) (lf 87421443301523)) (lf 34638307581975) (lf 69825498701911) (lf 3457353)) (node (lf 1302559) (lf 9298023808194401632412) (lf 16175145191) (lf 3383707))) (node (node (node (lf 11208351879) (lf 11275624488) (lf 11208351879) (lf 11208351879)) (lf 10920688686960707141640) (lf 12175328519692063703106) (lf 140754468831420)) (node (node (lf 10134659219) (lf 15772074038) (lf 10134659219) (lf 10134659219)) (lf 12819226767) (lf 1531274456545656852) (lf 3227941)) (node (node (lf 6715326495144419672198) (lf 138553901154406) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 106115288719513) (lf 123710025097375) (lf 3473751)) (node (lf 4362330137) (lf 106115691405471) (lf 16175177933) (lf 116557896908816))) (node (node (node (lf 84122371432583) (lf 15435874339) (lf 84122371432583) (lf 84122371432583)) (lf 6789194545579406164104) (lf 7315497029) (lf 141304358904001)) (node (node (lf 83418980840616371454885892) (lf 139650862661696) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 91882494649641645491191824) (lf 14967038151) (lf 3326251)) (node (lf 972878684850667656) (lf 12819325083) (lf 1153045214564909264) (lf 3359079)) (node (lf 10625756948515482959888) (lf 1441187619047702576) (lf 132507192058031) (lf 105563317338136)))) (node (node (node (node (lf 1597575) (lf 10469531676) (lf 1597575) (lf 1597575)) (lf 12148056197) (lf 1613893) (lf 141303419314353)) (node (node (lf 918828892453707908) (lf 123156577386536) (lf 918828892453707908) (lf 918828892453707908)) (lf 7315267629) (lf 13893165199) (lf 3482023)) (node (node (lf 30238247673875) (lf 117661971955796) (lf 30238247673875) (lf 30238247673875)) (lf 1482805) (lf 68725987057741) (lf 3375425)) (node (lf 1946329101) (lf 106115557138605) (lf 1908841) (lf 3408249))) (node (node (node (lf 11074183301) (lf 10603749406) (lf 11074183301) (lf 11074183301)) (lf 127004935774343) (lf 963883583311200390) (lf 2089143)) (node (node (lf 97316511015053) (lf 131953475846196) (lf 97316511015053) (lf 97316511015053)) (lf 1433647) (lf 132506252353743) (lf 3408153)) (node (node (lf 100615985504407) (lf 139652339056726) (lf 100615985504407) (lf 100615985504407)) (lf 1396149973036613654) (lf 69825364451415) (lf 3195211)) (node (lf 105014032031887) (lf 35738356211759) (lf 131957033582760) (lf 3506559))) (node (node (node (lf 13356032135) (lf 12215148598) (lf 13356032135) (lf 13356032135)) (lf 10920940892388331913224) (lf 1925325) (lf 2089087)) (node (node (lf 1220629) (lf 139650191573046) (lf 1220629) (lf 1220629)) (lf 1450033) (lf 118761551593620) (lf 3309863)) (node (node (lf 1677910025) (lf 983147) (lf 1677910025) (lf 1677910025)) (lf 101716973658265) (lf 122609976598687) (lf 3440987)) (node (lf 6510092319) (lf 106115691307167) (lf 16980484301) (lf 15771762704))) (node (node (node (lf 92918464454789) (lf 1925283) (lf 92918464454789) (lf 92918464454789)) (lf 8560118009301034123400) (lf 15906513101) (lf 141304224555201)) (node (node (lf 99516339626131) (lf 14362894422) (lf 99516339626131) (lf 99516339626131)) (lf 106114751783057) (lf 123709622509721) (lf 3391797)) (node (lf 10404369013426501156891) (lf 35738222026781) (lf 1153045214564909264) (lf 3539303)) (node (lf 1351843) (lf 141300197744825) (lf 140203773452463) (lf 117657945423896)))) (node (node (node (node (lf 1089541) (lf 123155772080156) (lf 1089541) (lf 1089541)) (lf 30239321546759) (lf 14295867589) (lf 8892402629997261095088)) (node (node (lf 113809185431687) (lf 11275272232) (lf 113809185431687) (lf 113809185431687)) (lf 7315234829) (lf 8781650092566125265038) (lf 3211529)) (node (node (lf 30238247673863) (lf 15772319828) (lf 30238247673863) (lf 30238247673863)) (lf 101716973625493) (lf 105180088500219139439820828) (lf 3547567)) (node (lf 85837127663780156267462668) (lf 139101174472877) (lf 8121032807) (lf 3506553))) (node (node (node (lf 1105927) (lf 123155906297886) (lf 1105927) (lf 1105927)) (lf 6715398561535624495238) (lf 7047012361) (lf 139653413519542)) (node (node (lf 936828446616682632) (lf 105565330604086) (lf 936828446616682632) (lf 936828446616682632)) (lf 7449600047) (lf 123709085556881) (lf 3277083)) (node (node (lf 118209782161559) (lf 131956428636256) (lf 118209782161559) (lf 118209782161559)) (lf 12416639127) (lf 105785658228184424664121374) (lf 3342667)) (node (lf 999886538786652302) (lf 69823350956063) (lf 1941739) (lf 86871082516496))) (node (node (node (lf 2751537159) (lf 1335363) (lf 2751537159) (lf 2751537159)) (lf 97318121824393) (lf 1794243) (lf 210015244501054)) (node (node (lf 15944596496389) (lf 117660629778496) (lf 15944596496389) (lf 15944596496389)) (lf 35737416605737) (lf 52232641372183) (lf 3457321)) (node (node (lf 101715094462613) (lf 17046683755) (lf 101715094462613) (lf 101715094462613)) (lf 864792845495894168) (lf 9371950412022486253726) (lf 3211615)) (node (lf 4362313745) (lf 140200551866527) (lf 1957999) (lf 139647641436176))) (node (node (node (lf 756688309476966532) (lf 1335416) (lf 756688309476966532) (lf 756688309476966532)) (lf 10994736881380318609442) (lf 15906480269) (lf 1157564758318907584)) (node (node (lf 99516339658901) (lf 15436636262) (lf 99516339658901) (lf 99516339658901)) (lf 97318390276241) (lf 123159866687640) (lf 3522869)) (node (lf 102814874558611) (lf 68723839311925) (lf 15839592644) (lf 3309933)) (node (lf 24741763391493) (lf 141300197695665) (lf 9372026984762366017710) (lf 15771828248))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 86871887822876) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 95119098552453) (lf 1153027620231119024) (lf 62129722499121)) (node (node (lf 95118293082253) (lf 98967321215016) (lf 95118293082253) (lf 95118293082253)) (lf 1532079) (lf 7449862223) (lf 3227907)) (node (node (lf 99516339626117) (lf 16107724912) (lf 99516339626117) (lf 99516339626117)) (lf 132504104607913) (lf 1558297154291458074) (lf 3506487)) (node (lf 981871590655615122) (lf 95509714816837451367415836) (lf 1892455) (lf 3375473))) (node (node (node (lf 4630814725) (lf 138548935098396) (lf 4630814725) (lf 4630814725)) (lf 88859811084653856798556166) (lf 5839118407) (lf 991317)) (node (node (lf 113810124955783) (lf 12080144436) (lf 113810124955783) (lf 113810124955783)) (lf 12684992677) (lf 7583965261) (lf 3178773)) (node (node (lf 47832447049751) (lf 123159664394326) (lf 47832447049751) (lf 47832447049751)) (lf 103366241058964) (lf 53332690034775) (lf 3375433)) (node (lf 103364630364308) (lf 139100905906333) (lf 7584161833) (lf 3416479))) (node (node (node (lf 11208302727) (lf 138549069316126) (lf 11208302727) (lf 11208302727)) (lf 26940786663433) (lf 1477237857751433224) (lf 1711436585126035516)) (node (node (lf 1543675923) (lf 123157516910646) (lf 1543675923) (lf 1543675923)) (lf 12819226791) (lf 1744981) (lf 3244321)) (node (node (lf 118208171532423) (lf 15772467302) (lf 118208171532423) (lf 118208171532423)) (lf 101717107974313) (lf 140202833862871) (lf 3359063)) (node (lf 4362330141) (lf 69823216672799) (lf 62129722466349) (lf 105562780467216))) (node (node (node (lf 2751602697) (lf 14362632278) (lf 2751602697) (lf 2751602697)) (lf 128105521225897) (lf 6241787981) (lf 141304359002337)) (node (node (lf 29139004465157) (lf 131954281152576) (lf 29139004465157) (lf 29139004465157)) (lf 62125695639569) (lf 14967054551) (lf 3244331)) (node (node (lf 828746454143238280) (lf 16912449656) (lf 828746454143238280) (lf 828746454143238280)) (lf 1414164371881811994) (lf 123710025179345) (lf 3490145)) (node (lf 6510092313) (lf 1581121) (lf 110621361578709332567638062) (lf 92369177608216)))) (node (node (node (node (lf 1597573) (lf 98966515908636) (lf 1597573) (lf 1597573)) (lf 11342749829) (lf 581699) (lf 13577312604388730732592)) (node (node (lf 112711552966797) (lf 13087604776) (lf 112711552966797) (lf 112711552966797)) (lf 1417261) (lf 16040730831) (lf 3326211)) (node (node (lf 6641530511650192507012) (lf 16913031292) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 8855301943827497320616) (lf 53332555816989) (lf 3277117)) (node (lf 1946378261) (lf 103916399665309) (lf 1612345848116068390) (lf 3506545))) (node (node (node (lf 13221568645) (lf 98966650126366) (lf 13221568645) (lf 13221568645)) (lf 127005338443943) (lf 118211393151111) (lf 696373)) (node (node (lf 1187857) (lf 123157382692916) (lf 1187857) (lf 1187857)) (lf 15906349229) (lf 7583965201) (lf 3277079)) (node (node (lf 100615582834835) (lf 131955757547606) (lf 100615582834835) (lf 100615582834835)) (lf 170428463505446) (lf 53332690001951) (lf 3490121)) (node (lf 4228112407) (lf 1564735) (lf 15638257833) (lf 3408255))) (node (node (node (lf 13355835527) (lf 12080021539) (lf 13355835527) (lf 13355835527)) (lf 10920940892388331929636) (lf 1695949) (lf 17181941948)) (node (node (lf 10403094675) (lf 131953610063926) (lf 10403094675) (lf 10403094675)) (lf 16040583343) (lf 119311307415701) (lf 3309861)) (node (node (lf 7896026202252887867526) (lf 139653412798566) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 101717107875993) (lf 140202833862815) (lf 3490135)) (node (lf 6509813785) (lf 140200686117051) (lf 16175177901) (lf 117657408552976))) (node (node (node (lf 92918464454791) (lf 15436374118) (lf 92918464454791) (lf 92918464454791)) (lf 8560118009301034123428) (lf 7315628109) (lf 141304358772929)) (node (node (lf 86321931657363) (lf 14227767363) (lf 86321931657363) (lf 86321931657363)) (lf 106114751783081) (lf 999917878962077846) (lf 3178801)) (node (lf 972878684850651272) (lf 104466222637210) (lf 123709958062288) (lf 3424615)) (node (lf 1335331) (lf 106115691421881) (lf 140203907735759) (lf 10201096216)))) (node (node (node (node (lf 1335443) (lf 13087506460) (lf 1335443) (lf 1335443)) (lf 6641602578041397330052) (lf 5704884293) (lf 132506789224625)) (node (node (lf 9961593105864873598982) (lf 126455112319016) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 4094009381) (lf 16040845519) (lf 3514795)) (node (node (lf 47830433718291) (lf 123159530176596) (lf 47830433718291) (lf 47830433718291)) (lf 33538661720085) (lf 53332555702301) (lf 3408193)) (node (lf 4093878293) (lf 106115557138589) (lf 66528037642343) (lf 3424633))) (node (node (node (lf 13221666949) (lf 13087522846) (lf 13221666949) (lf 13221666949)) (lf 100617059360903) (lf 1035941177349128326) (lf 1892567)) (node (node (lf 114908697043081) (lf 12080578612) (lf 114908697043081) (lf 114908697043081)) (lf 3288719399) (lf 123709085573265) (lf 3473689)) (node (node (lf 118208171548823) (lf 126458870415456) (lf 118208171548823) (lf 118208171548823)) (lf 1396149973036613654) (lf 69825364418639) (lf 3244363)) (node (lf 122608365592731) (lf 35738356211743) (lf 1925227) (lf 3539327))) (node (node (node (lf 7305658333200028598407) (lf 12885426211) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 97318121824421) (lf 1695939) (lf 69826438225983)) (node (node (lf 15944596496403) (lf 12885450816) (lf 15944596496403) (lf 15944596496403)) (lf 35737416622121) (lf 14295793812) (lf 3326247)) (node (node (lf 1677893641) (lf 1925240) (lf 1677893641) (lf 1677893641)) (lf 106115288604825) (lf 140202699579551) (lf 3178845)) (node (lf 1946361873) (lf 140200686117039) (lf 16980484269) (lf 131951059927056))) (node (node (node (lf 92919001325701) (lf 16107044899) (lf 92919001325701) (lf 92919001325701)) (lf 8560118009301034107016) (lf 14027432077) (lf 141303419248833)) (node (node (lf 117108525670547) (lf 15033172035) (lf 117108525670547) (lf 117108525670547)) (lf 132504104607919) (lf 123709622493337) (lf 3424565)) (node (lf 87421711769747) (lf 68723570860085) (lf 140752589619408) (lf 3342697)) (node (lf 1368227) (lf 141300197744817) (lf 131407143362735) (lf 123155503644696)))) (node (node (node (node (lf 1409359877) (lf 126454307012636) (lf 1409359877) (lf 1409359877)) (lf 56628540153895) (lf 117111747289221) (lf 9445818464107209818288)) (node (node (lf 96217938927759) (lf 138549740404776) (lf 96217938927759) (lf 96217938927759)) (lf 11879686309) (lf 1712209) (lf 3211535)) (node (node (lf 47832447000599) (lf 131955623329876) (lf 47832447000599) (lf 47832447000599)) (lf 103915996881045) (lf 105181121531399715726917660) (lf 3178821)) (node (lf 86322065875085) (lf 139101174472861) (lf 66527500754985) (lf 3539321))) (node (node (node (lf 4764917767) (lf 126454441230366) (lf 4764917767) (lf 4764917767)) (lf 8486322024707362447522) (lf 1477237857751449668) (lf 25233924200)) (node (node (lf 7674638247921714299016) (lf 12214362166) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11879702695) (lf 132505178579089) (lf 3293467)) (node (node (lf 100615985488019) (lf 15033368672) (lf 100615985488019) (lf 100615985488019)) (lf 12819292327) (lf 123710025195735) (lf 3490125)) (node (lf 999903581552459926) (lf 34638576148511) (lf 1958123) (lf 10939924496))) (node (node (node (lf 1677795333) (lf 1597603) (lf 1677795333) (lf 1677795333)) (lf 128104984289447) (lf 1925339) (lf 1720444884026638398)) (node (node (lf 29139004497941) (lf 123158187999296) (lf 29139004497941) (lf 29139004497941)) (lf 62125695672361) (lf 188022797295686) (lf 3506473)) (node (node (lf 119307280507017) (lf 17047576702) (lf 119307280507017) (lf 119307280507017)) (lf 864792845361676440) (lf 1843297) (lf 3318163)) (node (lf 6509797393) (lf 105015642808479) (lf 69826572574823) (lf 85772107743256))) (node (node (node (lf 1155085) (lf 16912449571) (lf 1155085) (lf 1155085)) (lf 1433773) (lf 1062963875027648652) (lf 1157563658807279808)) (node (node (lf 117108525703317) (lf 1925187) (lf 117108525703317) (lf 117108525703317)) (lf 106114751766673) (lf 123159866671256) (lf 3359031)) (node (lf 102815008776339) (lf 35738221912093) (lf 15839592612) (lf 3211631)) (node (lf 29139809902597) (lf 869299194305118384) (lf 8855513644349823500462) (lf 131951596797976))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x19424b6c42909bd 0xe84194496f86e2 0x1972108c1070422 0xf5c1464971878e) (w 0x14c24e43cf879e 0xb140c5854d0386 0x24a4b9c2870582 0xd4c191497588f6)) (q (w 0x1d1a4bcc39712ef 0x25f6393897b8f5a 0x1d3434a87710b1d 0x168410f84e50d2b) (w 0x1eb437f497f8852 0x260e19886b31303 0xcba4c2c53312e1 0x9f44c3c3c50436))) (q (q (w 0x1a2436586e70402 0x1c34086870d06 0x26262ef865a8d97 0x192a4c5c20d064d) (w 0x25ec359498d8b96 0x1a4c3d8865c931f 0x49c19849918e96 0x26563d687aa9327)) (q (w 0x265e0bb80f50345 0x266609681330035 0x14e44cdc99109c1 0x172c45c499d824e) (w 0x172c491499f916a 0xd4c44549a1923e 0xf5414649a386aa 0x83413949a5879a)))) (q (q (q (w 0x26a6334864e934f 0x1c5a4d5c10509a5 0x263447349ad8f4e 0x26c63d18734935f) (w 0x404b844d0d3e 0xd5c44e4001800a 0x13dc44a400591d2 0xe644d440979122)) (q (w 0x26ce40188050d3f 0x1bda4dac3551139 0x18cc45d46f78f32 0x26e62cb860c936f) (w 0x259c4b4866911d1 0x1dc43c6874c9377 0x1d163d38744937b 0x26fe445834f1179))) (q (q (w 0x26fc1a683571111 0x1d9e3b48766937f 0x22f24d6c9ad0de9 0x1fb24e0c8ed0c6a) (w 0x270e4d187e706a2 0x19724e2c9b5116d 0x199c32749c78772 0x1ab6356812a9393)) (q (w 0x272e40781051031 0x20b24e6c2fb0519 0x24924e7c83306ae 0x2746431891d079e) (w 0x1e1a4e9c5c10ca1 0x41449049d58f5a 0x172c32949d7916e 0x22941ab888693b3))))) (q (q (q (q (w 0x41449249a39346 0x83419049db9176 0x22d4082891e93bb 0x1bac3af873a93bf) (w 0xc8a4f0c27d089a 0x121426f49e381f2 0x27961028328890b 0x101a4f3c3990c9d)) (q (w 0x1a4437649e987b2 0x8c41a146ed84fa 0x15a4f6c3d313d7 0xe9432749ef8462) (w 0x3f407f88aa93e3 0xd3c45149cb9396 0xd2444449f3910e 0x20424f9c9f306aa))) (q (q (w 0x1ac24fac80d069e 0xa7c14646b18d22 0x1bd63d386f4853f 0x242e43e890b0035) (w 0x6a4fbc5d10ca5 0xe9419149f982ee 0xd0a4fec10b13f7 0x7dc13949ff8456)) (q (w 0x1e643cb4a0183ea 0x13ba501c7190f2f 0x1eb43b64a058a92 0x281e2e5861a8edb) (w 0x1eaa375c6eb04f9 0x1d1c27047ab93aa 0x20dc00d49d58d36 0x4ec09888379056)))) (q (q (q (w 0x266441d4a09826e 0x2826504886711ea 0x23c443189991071 0x282e31d88549333) (w 0x235409c812f0035 0xe7c2044a0d9226 0x284621084d4941f 0xcba509c41d09a1)) (q (w 0x14242ad4a158772 0x70c0dd8493142f 0x286e0ea87e09433 0x1c1c34b874f09bd) (w 0x28761dc852d065e 0x1d2a50fc1f90afd 0x288e3d88a218f32 0x1d1c26f4a2589be))) (q (q (w 0x1e6439547478d36 0x1c0e3cc8702944f 0x19741978a298f62 0x28b620a857c9457) (w 0x1ccc341871f0835 0xaac2ed4a2f889a 0xa32155c57d0b02 0x1e6436d4a318746)) (q (w 0x28c2519c7890db7 0x1d1c3934a318722 0x1d2c26f4a35887e 0x1bfc19946938d26) (w 0x14b426f469b8d36 0x28de0bd850a8e97 0xc8251cc5d50afd 0xe9c1464a3b8426)))))) (q (q (q (q (q (w 0x8342bf43938726 0x6f41b683e4947b 0x1a443474a3f8386 0x1a463b4874e8d1f) (w 0x3d41914a418e0e 0x29161dc8a2a9487 0x138a523c3af065d 0xcd438386970e9e)) (q (w 0x1a5c38383329493 0x1da439746978e9e 0x11143a7c6df0e5f 0x1a6435d4a4b84a6) (w 0x1a2434380068d77 0x1a260bc81be8d0f 0x1b82526c6ed0f09 0x1a6438446e18d32))) (q (q (w 0xa32527c32f0e13 0x169c2224a51845e 0x29560348a538956 0x1bf252bc1790351) (w 0x12ac21f46998d32 0x1b9e373827c8dfb 0x113252cc0690885 0xe2414647378e6e)) (q (w 0xe841c7828c94b7 0x1e2e3c6878a94bb 0xc8a52fc553146d 0x1e343964a61854e) (w 0x298e04382b28e5b 0x1942532c0810355 0x1943e04a678bae 0x175c2bf4a6980d2)))) (q (q (q (w 0x29b608c833494d7 0x79c537c1db1025 0x1a0c340800694e3 0x1a0e1e38a6c8d03) (w 0x1b72536c69709c5 0x29ce35b86dd8f1a 0x293253ac11f0665 0x197415e85e50766)) (q (w 0x3542694a4d8cb2 0x29e6210858094ef 0x69a53dc11309c5 0x21c0604a7d82ee) (w 0x95e12b857e94ff 0x6ac0d3808113f1 0xc0c06044cf899e 0x2a0621084d693f3))) (q (q (w 0x2282541c1130385 0x34a542c8930a5a 0x2a2607b8a8782ee 0x2f2545c2e51045) (w 0x11dc2614a8d80e6 0x1b62547c0c30176 0x267237fc6ff0f5a 0x5ec0d3499d878e)) (q (w 0x2a4e0bb81ba9523 0x26c622689b10eb9 0xeaa546c0811519 0xe5452d43ab86d6) (w 0x2a5615383ac94b7 0x182a54bc2150649 0x178c16c86590f56 0x1d3e3a784429533))))) (q (q (q (q (w 0x94a54dc41509b1 0xef432e4a339466 0x49c5244a9d8a72 0x2a860348252953f) (w 0xbd452d4aa38b4e 0xf3a552c4070806 0x2a9e201840905fe 0x1112554c2a50c99)) (q (w 0x27c0614aab895e 0x2abe2ef8658955b 0x1ec2558c7ab0c19 0x21c0d54ab38f32) (w 0x2ade10a890a956b 0x2ae61cc895b14b5 0xe2e1c5839b0519 0x138a390c7a30e41))) (q (q (w 0x6aa4dec591137a 0x25f42214abb8552 0x2af63cc878892fb 0x25c255fc7870c19) (w 0xbdc2034ac18a72 0x2ace559876e9587 0x100c20483011349 0x1dc63c68770958b)) (q (w 0x15d23c6c5490ae9 0x2a52563c4b50a8a 0x2a56192832306d2 0x1caa564c0fd0651) (w 0x111c307872b957a 0x101a55ec067095e 0xe5452d89a5057e 0x102417f89a49597)))) (q (q (q (w 0x27c1694acd8806 0x2b2c4d282f5159f 0x2b2e566839514b6 0xf2c1e883010519) (w 0x1e4a568c4030812 0x2b562708ad392f6 0xa3256bc6750c9d 0x5e41b74ad98796)) (q (w 0x288e51184e095b7 0x248a56ec179034d 0x2b863128adf8c4e 0x2b8e2de864d12b5) (w 0x2b9648f85df1231 0xa7a573c429125d 0x288c560429f8582 0x2ba605281c29583))) (q (q (w 0x1352575c5250385 0xfec5564aed820a 0x2bc620a844695df 0x15da579c4af088d) (w 0x11f404a4af588ea 0x1a3e347800695ef 0x296a57cc067088d 0xf4452d4afb85ee)) (q (w 0x292257ec409080e 0x10a42c84aff8852 0x2c0e04f81c29603 0x177c306872b0889) (w 0x2984192472b895e 0x2c004815094c3 0x2c1e2ef860a960b 0x1c6a584c101152d))))))) (q (q (q (q (q (q (w 0xb240e1471b8e3a 0xd0a585c3df0686 0x288c54e4b0d857e 0x10a44de4b0f8a72) (w 0x269420349bd8bbe 0x1dbe3cc876e9623 0xa323ccc32b1415 0x20ba505c39d071a)) (q (w 0x2c342034b138a72 0xbc26a4b0d87a2 0x2c5e0338aaa962b 0x1a4a58cc3d30685) (w 0x26aa349c7b10a72 0x2bec5684b1b89ee 0xc042044afb95fa 0xe641914afd872a))) (q (q (w 0x25d60198974963b 0x17ea11fc1f7047d 0x16fc2ff45fb8b7e 0x17f62df85fc8bff) (w 0x10da219c4130865 0x104c21a44378826 0x108e2088422886b 0x90a11ec1f70479)) (q (w 0x7dc120424383ee 0x18062df86008483 0x85a2edc5bd0bb5 0x13cc576421783ea) (w 0xa7e0fa829e95db 0x17224bcc0fd12f1 0x7cc11445c98b72 0x89e0f982268453)))) (q (q (q (w 0x179a20dc40d0835 0x16ec2f445e78b76 0x17962dd85e48bd3 0x80a100c1f10401) (w 0x5144f6420383e2 0x28364428a0c93db 0x1212554c3a31551 0xb9c55e44858a6e)) (q (w 0x26f62cc89bc957b 0x133a161c2c312e5 0x166439544cf8822 0x1b2e0f886ca8e57) (w 0x1a346c68d000d 0x1a2c00346858d0a 0x1a2e35180ca800f 0x9f2065c6a50195))) (q (q (w 0x1b9413e46a38dc6 0x9f6374827c8d4b 0xd9a371c70b06cd 0x1ccc22643678e1a) (w 0x1ba639a844c8dcb 0x1132385c7390899 0x1cf4226470d8e76 0x11c639f8470889b)) (q (w 0x141a244c7410911 0x1d5428347338ea6 0x12263d684888a0f 0x1b8a345c7a70d15) (w 0x1e9c39946e38f4e 0x1a863b486a08e67 0x32a35cc7690d71 0x1da423840cb8ed2))))) (q (q (q (q (w 0x1b0638e86c088e3 0x1a8a355c7a10d55 0x1e8437246a38f42 0x1c763d1877a8dcb) (w 0x1a92342c7a30d09 0x1e8c37446a58f46 0x1b363c886cc8dd3 0x1c8a369c7910da5)) (q (w 0x1e0400347238f22 0x9f63c0827c800f 0x1afa385c7810e15 0x1d7c3ad46bf8ebe) (w 0x1a363af868c8e6b 0x1c42386c75f0e19 0x1c4c36b47118e26 0x1b2638986c88daf))) (q (q (w 0x6a389c9030035 0x104400d445788ae 0x1ce642d801a8823 0x6a39dc9010035) (w 0x104c00d440b8816 0x1146228801a8827 0x6a22ec45d0035 0x23c400d473d911e)) (q (w 0x1d0646c801a8e7f 0x6a3a9c90f0035 0x241c00d47559226 0x1d7e47a801a8eb7) (w 0x6a3b4c8c10035 0x1fc400d477b91fa 0x1e4647c801a8f03 0x6a3d0c8a90035)))) (q (q (q (w 0x205c00d47a38f96 0x6600c84608037 0x11823d3c85f08c1 0x54230400f801e) (w 0x118643a87a6802b 0x1ce2389c8750e25 0x21cc39d473983de 0x102e42e840a8e77)) (q (w 0x1cf23d3c34b13d9 0x218c39f473d909a 0x1d0642c87408e7f 0x1d523a9c8810ea5) (w 0x21e43ad4755910a 0x1d7e433875e8eb7 0x1dea3b4c8550ed1 0x1f943c0477b90de))) (q (q (w 0x1e4643587908f03 0x1e8a3d0c8510f41 0x202c00d47a38f7e 0x1eb62d38abc8037) (w 0x242a161c0110585 0x255c00780150032 0x4e409784108f7f 0x4e4097890a8f97)) (q (w 0x205e1db89928fe3 0x1edc42dc7090661 0x21ce106832490bf 0x21d62a0854b0029) (w 0x22c2447c4291161 0xc92454c8b50bbe 0xbfc56c48c18416 0x2366204840305ea)))))) (q (q (q (q (q (w 0xbd4478c3d1080d 0x135a46cc8d91416 0xb3405d48f5882a 0xd419048f98582) (w 0x2406255844691fb 0x240e17f82f50519 0x1972483c1150d0d 0x3d439f490f8a52)) (q (w 0x25ce4e9860e9227 0x264e2028adb1205 0x182a4f6c32d04a5 0x93a55ec5b90b76) (w 0x28da56cc1f303e2 0x5040694b1f8aa2 0x1f62590c0f502ee 0x2c8e43e89571206))) (q (q (w 0x1df6386877d0b91 0x234208ac1150661 0xd141904b258c76 0xe1c13e870e964f) (w 0x2ca604c81c2870f 0x252003c0070d51 0x87c2c746a988f6 0x3e4086840a9657)) (q (w 0x2cbe08584d2965b 0x2cc62aa85510f7d 0x3c00a80190e81 0x2cd610e83329667) (w 0x257c00780150ea9 0x2ca60a38b28966f 0x2ce604c80870175 0x241a1e1c3c30cb9)))) (q (q (q (w 0x464198411d823a 0x2cee4ca865c920f 0x25a259ec3af0809 0x51c4854b3f8c66) (w 0xaec32f4b418282 0x1a8c37742b98572 0xf0419742ed85da 0x2d161a283229687)) (q (w 0x3b2567c3df159d 0xe5c4134007800e 0xe645a240ed8732 0x2d2635d879e968f) (w 0x155e4b58557108d 0x19325a5c06904a1 0xe641904b4d8732 0x19cc4674b4f868a))) (q (q (w 0x235a5a8c8d3117a 0x2d4e48689050ce6 0x19625aac399064d 0xecc32e4b578b76) (w 0x199433488e696b3 0x23b4339896496b7 0x19b44b54b5b96b6 0x2d6e5ad896311d6)) (q (w 0x192a5a4cb490c7d 0x1a42224b5d8b82 0x2d8601c841096bf 0x1d4a5b1c4ad088d) (w 0x1e6c31f4b65821a 0x29cc12a4b678dba 0x2da6397879c94e7 0x2ae61cc88811571))))) (q (q (q (q (w 0x135a5b5c0d511e9 0x7d45b04b6d8216 0x280e501863e96c3 0x302599c8e51665) (w 0x193a5b7c0a10972 0xb743754b718cca 0xe9419342d785ae 0x1d7a5bac10b16e7)) (q (w 0x24b400c800f002a 0x2de61e8840096ef 0xcc25bdc21904a1 0x42c5a24b7d9302) (w 0x87c1284b7f872e 0x2e0e18584049703 0x13ba5c2c5dd0cb1 0x28a44c24b87884a))) (q (q (w 0x25aa5c4c683130b 0x20825c5c8470a66 0x1c243ba4b8d874a 0x14c429487368eeb) (w 0x257c00c8b368a53 0x2cde24584c28a63 0x2b2c55282cf14b5 0xbdc1464acb959a)) (q (w 0x7d419043018602 0x42c086801a959b 0x20e456587cc971f 0x3025c8c863123a) (w 0x543ad4b9385f2 0x1c525cac9530032 0x3e42094b9796fa 0x2e3e07c8b8e9733)))) (q (q (q (w 0xc8a5cdc3b916f9 0x2240d548fd91fa 0x17462e8864a973b 0xbe45cfc09f0181) (w 0x42c52e83229743 0x2e9604c80ba9747 0xc9a5b1c06516c5 0xedc1984ba78216)) (q (w 0x10942204ba98232 0x2eb6212843e9757 0x2ebe207840d087d 0x2ec606180290181) (w 0x15920c5c0d10315 0x4a41134bb38956 0x30c0148094976b 0x44c1a14bb78182))) (q (q (w 0x2eee07e83229773 0x6fc0de82cd0155 0x192a055c4590a86 0x2efe2e58bbd8ce2) (w 0xc425e0c52509bd 0xa962048653054a 0xe34505830111e1 0x10a43954ad195a2)) (q (w 0x2f0e2e085848e57 0x12ec00a800f00f5 0x175c3264bc58982 0x2f2611b8342978f) (w 0x5ba568c67315a1 0x25ec4b64bcb80e6 0x1b4099816c979b 0xc461628310979f)))))))) (q (q (q (q (q (q (q (w 0x2f4657e83cf0805 0x225a5e9c12709c1 0x1140b74bd58b3a 0x18e41204bd782d6) (w 0x21c0624bd98592 0x2f76314888697b7 0x173e2e782130afd 0x59a5efc5a31135)) (q (w 0x2a5a5f0c0fb00e6 0x2acc2c64be3821a 0x2f9e21484e497cb 0x26a25f4c2190685) (w 0x47c2704beb873e 0x109c242848897db 0x1822242c97b0bc2 0x41c54b44898f56))) (q (q (w 0x2fbe032872a8f57 0x2bca5f8c4f109a5 0x25ec2714bf380ca 0x2fde162866297eb) (w 0x9025fcc3cb053d 0x2fe41904bfb857e 0x2ff6393844497f3 0x2ffe1a1804d0385)) (q (w 0x1382559cab30cb5 0xe8451d4c018a4a 0x30160f9832e9807 0x1f22603c11f09c5) (w 0x127c260844100ca 0x2442604c40d081e 0xdc2694c0b8772 0x302c46b4c0d89a2)))) (q (q (q (w 0x303e067840a9817 0x304629683b91321 0x1d42609c40f180d 0x17c4331485b90b6) (w 0x198c16881c28be3 0x303e0818c0e982b 0xc8c07881010815 0x18a445383530732)) (q (w 0x242260bc625121a 0x189c4774c198c52 0x243260ec4f71837 0x305c4844c1f8c4a) (w 0x24345a989e6982f 0xf9c31f86250b46 0x103c603897b0f26 0x2cb426984f111e6))) (q (q (w 0x229a610c62711de 0x24246108c238c52 0x305e60b87ef117e 0x103420785a30df9) (w 0x30863ce872f0dfb 0xd4444685a50c7e 0x2d4c60d8b2d0646 0x189448683990c9e)) (q (w 0x23dc1f38c19114e 0x168c31f4c17982e 0x308a610cc21184b 0x2b4c31f4b2d965a) (w 0x309e2d18ad3980e 0x2412614c4c10ae5 0x8541934c2b9842 0xe94532840a985b))))) (q (q (q (q (w 0x7a440a87c902ee 0x2a40e14c2f83c2 0x30c61aa83228153 0x2642619c35510e5) (w 0x30d6207874b0a5a 0x306c6078c2f1845 0x20d2617cc1f11ae 0x23dc46b8c2f03aa)) (q (w 0x30de5b48442985f 0x30e631489ab114d 0x306c6178c3b89ee 0x30f62a58662985f) (w 0xe6460f45ef8bde 0x303e60783530646 0x103420785a90885 0x31061ab816a987f))) (q (q (w 0x229a621c39f0c9d 0x189c31488ef181e 0xd441944c0f985e 0x2da431f4c2f841a) (w 0x2da603485a9187e 0x198a054c54d0151 0x25ec6034c3f8a9e 0xe743264c458f26)) (q (w 0x193a624c5d7188f 0x8341ae4c4b86d6 0x33c1d28323064e 0x309e2078c26989b) (w 0x162a627c4f11835 0x23ec2cb85df1566 0x103c61388f30c6e 0x31462e5857e9567)))) (q (q (q (w 0x1fbc62681d91029 0x307c60b88d7181e 0x2cb45404c0f9846 0x2cb66078c1b0816) (w 0x304a607c5d50ca1 0x59a609c11f10b6 0x17b430e4c1780f2 0x241e1e38906989b)) (q (w 0x301a629c3b91311 0x242262ac7730d22 0x4cc0e14b2d965a 0x316610f8a1c98af) (w 0x271a62dc3b91869 0x199460f4c5d8a5a 0x2d4a62fcc21120a 0x1cb437e8c5b0c4a))) (q (q (w 0x317c488874b0e9a 0x1bf645f8909081e 0x18945a9cc2116a5 0x2694574828c98bf) (w 0x242242ec8ff10ba 0x79c62f4ae98c4e 0x134a62fc9090fde 0x13cc61c4c6181fe)) (q (w 0x23cc631c62711de 0x319e2798c6098cb 0xffa632cc651211 0x319462f4c69934a) (w 0x318c48446fd8dfa 0x318e625818898bf 0x2c72632cc3911dd 0x1e4c31f4c6b86a6)))))) (q (q (q (q (q (w 0x31be60f890898db 0x31bc32585cb1855 0x241237ec9090dfa 0x2c6c3f78bbf184e) (w 0x192c1b582af0752 0x2422613c3e70c9e 0x1bf447b84f71872 0x24441dc8c130fde)) (q (w 0x22fc4848c270cce 0x308a613c6fd11ee 0x309c46b867513ce 0x306c37e88f71212) (w 0x13dc6304c279212 0x309c57488ef1873 0x304a574c6fd11ee 0x302e33a86671816))) (q (q (w 0x302c31489f1114d 0x24246138ae90fde 0x2ba637e88f7117e 0x61a609c6751885) (w 0x318a0c3c5090a92 0x312442e4c278cea 0x217633a81470306 0x309c42e8c4b0309)) (q (w 0x304c00881870cea 0xee45598904830b 0x235c3198911177e 0x2ba447987ef030a) (w 0x2cb448486fd11ee 0x2bd43294185917e 0x217633a8570830f 0x61427a862718c9)))) (q (q (q (w 0x23dc4848ae911e6 0x168c48241858dfa 0x1bf624f8c09175e 0x6164848185183d) (w 0x13ea574c5090ae1 0xe5c0d34af5989e 0x2ebe2a78572965b 0x20d41dc8c0b1222)) (q (w 0x18945d48331121a 0x301c3a88709023e 0x1d3439686fd081e 0x103c27888f3180e) (w 0x1bf645f815315ea 0x229c41ac67513cd 0x235c3128629121a 0x30743f746fd8dfa))) (q (q (w 0x2efc48646fd8dfa 0xb1c2034af58c4a 0xac42ed4c0984de 0x189c26988ee9817) (w 0xee455946fd8dfa 0x1022559c6331222 0x19d41a88c1d860a 0x1f2455988d70732)) (q (w 0x301c22188f300ca 0x1e4c3ce897b0e5e 0x24345b4863f111a 0x103c08287ef0c4a) (w 0x1bf460d85a3081a 0x1bf645f8af5120a 0x142a3e4c3b907d9 0x123c33149058a82))))) (q (q (q (q (w 0x1bf46114ab3891a 0x2bd623984d08dfb 0x47c60fc3b90661 0xba4257860c984f) (w 0x176e15785da9897 0x183237ec6fd1211 0x1db42c74c4f85ca 0x31961dc865a98c7)) (q (w 0x312638c1130661 0x2762639c4bf0112 0x2da44464c75874a 0x2da44844c778b66) (w 0x31e451e888c98f3 0x189448685cb18ee 0x30ac4848c231212 0x223648486fd11ee))) (q (q (w 0xa32611c0fd034d 0x23da615ca3114ce 0x1a7c46b86fd03c2 0x31de60c88a718de) (w 0x1fbc0c283a51845 0x30644538c6f111a 0x61463b8814830b 0xe645a98402830b)) (q (w 0x30d446b83af06a6 0x229c0c2891118b6 0x22343f788bf1832 0x1bf447b8c6f0c82) (w 0x13cc26941859212 0x1fba40ac1050dfb 0x614479888d18be 0x223631c88fa830b)))) (q (q (q (w 0x192a453c67113b1 0x192a45fc5cb0cca 0x4141924b538cce 0x6142ce888c9833) (w 0x1d2c31d88f2911b 0x30ec47b86351222 0x103c31f879312f6 0x2422479c909030a)) (q (w 0x29ea446c8f3111a 0x223460d48f392f6 0x3c4192488d9212 0x5fc1b74911841a) (w 0x306e1a3832294f7 0x1fba611c34710e5 0x1cfa5b4c88d16d2 0x247400a800f0032))) (q (q (w 0x30ee1ee8ada986b 0xc0c17c828d14ba 0x3c4080873e98b7 0xb16162860098bf) (w 0x186a300c2ef1399 0x194c1c985ed05e6 0x164c31b843485e7 0xf041e289e0939b)) (q (w 0x31de01c821698df 0x204a63cc57d054e 0x5542224c7b874a 0x286e0f38a1a82ab) (w 0x31f61cf86730ca5 0x1e0263fc3930ca1 0x1ff400780150032 0xf7c1ed8c2a9903))))))) (q (q (q (q (q (q (w 0x320e1b681889857 0x32162ce85a31291 0x2604643c11f0661 0x322e1b4828c9913) (w 0x3236327864b055e 0x2e564a9800f1729 0xa6018802904d9 0x323e01a802b04d9)) (q (w 0x5aa641cc830379 0x17642c14c9189f2 0x4a459a82009927 0x1bac373868d0d9a) (w 0xb4424d85fe8403 0x1b3629684e08bff 0x163a64ac9951539 0x163264bc1f30852))) (q (q (w 0x326e4368c998bbe 0x189443d4c9d90ee 0x7c40f98b4a993f 0x16bc2d98c9c83e3) (w 0x16540f981f11096 0x1e4c3b6879f0dc2 0x2d2e08688c083e3 0x21ea64ec62710c1)) (q (w 0x15e426b4ca18c4e 0x328443081051832 0x18fa430c7e30692 0x218431a888303e2) (w 0x23020f8c59510f6 0x9ca430c3470202 0x269a650c20b0056 0xd046508739008a)))) (q (q (q (w 0xd061a381f1019a 0x7bc518862510fd 0xd1c190887b10e2 0xd0c160826e83df) (w 0xd1c0f881ef0456 0x46c58741ef8682 0x308c10681ee83e3 0x1e4c3b68c9683df)) (q (w 0x1ce621280568683 0x212a438c1051939 0x21ec0f789a78b52 0x219464b886c83df) (w 0x1e4c3b6863b0c72 0x7be0f7887b0c7e 0x220a651c52d0cb1 0xb9456c4ca58c66))) (q (q (w 0x18dc4364ca78b4a 0x3142654c84b0b3e 0x3292655c595041a 0x1632656c1f3142a) (w 0x3272657c7050ee2 0x21da64ec87b1636 0x31b2658c5a31956 0x7cc659ca151302)) (q (w 0x21dc42b88830b46 0x19c433a866710f6 0x219265ac1ef10a6 0x7cc6568333023e) (w 0x269e65889a6995b 0x26043c98cb18c7e 0x1f8c656ccad196f 0x32760f78853193a))))) (q (q (q (q (w 0x327442b8cb513cd 0x1a5c2704c9d90f6 0x32d61cc89dc8d2f 0x101265cc21314d5) (w 0x1e7c3708ad905aa 0xd444258ca90c7e 0xebc1dc88570732 0x21ec43281ef10a6)) (q (w 0x32a465b8c049953 0x32a643d81ef10a6 0x329265dc39913b1 0xcca652c8651952) (w 0x1f8c652811f196e 0x7cc0f7885310f6 0x325e2cf8c96994b 0x1e4c3b6863110da))) (q (q (w 0x220c31988651962 0x212c42b8cb7142a 0x7cc652835506a6 0x32960f7885310f6) (w 0x325e3c9876d192d 0x325c4258cab0681 0x21ec441863310ca 0x21b21a0c87b1962)) (q (w 0xd0644183410c62 0x215c65b81f31429 0x7bc42983411976 0x32c443d434190f6) (w 0x269e4d3887a90db 0xb5442b83990801 0x21dc6528ad9194e 0x30141d786e10682)))) (q (q (q (w 0x21ec436879f0e12 0x269e4d381ef10a6 0x20261d281e11011 0x30c264bcc9d10d2) (w 0x269c4258c9710e2 0x32d442b487190f6 0x32944d3884b10e2 0xe6465289dc90e3)) (q (w 0xebc16a8400934f 0x1c243708c0515b2 0x212c65885a50f3e 0x7bc4298399134e) (w 0x21ec1a08877194a 0x47c31988648683 0xd046568856934f 0x7bc42988710fc6))) (q (q (w 0x18fc43d434190f6 0xffa438c9810f26 0x2b6656c8c9785aa 0x2b64652c9dd1095) (w 0x1c243708c05075e 0xe6443d863f0f3e 0x329256cc1ef10a6 0x18fc3cf86e1194e)) (q (w 0x329643d8ad910ae 0x32a64c485df17c9 0x2b6442b88091949 0x326a404cc9d10d2) (w 0x21943c9876d0c6e 0x1f8c43d811f0c7e 0x7cc1dc885706a6 0x1f8a432c1ef10a6)))))) (q (q (q (q (q (w 0x329c4258355134e 0x21ec31f879f0dc2 0x2194441866910ae 0x20244388c050666) (w 0xd040f7885303e6 0x215c65988828fc7 0x21dc339866510f6 0x7bc42981f30fc6)) (q (w 0x1e4c43647e38682 0x214c0f98a151302 0x21ea0f7c88303de 0x19cc0f9c8770b46) (w 0x19940f948098682 0x1f8c404885703de 0x28a432d41ef8682 0x108a1a0c3b903e7))) (q (q (w 0xd5460b47e388f2 0x7bc64f887e9013 0xd441c489dc83df 0x296c1e78ac29097) (w 0x1822429cbd115fa 0x304436648578bba 0x21a61ab840290cb 0x134a436c2f11559)) (q (w 0x12342bb487189ee 0x21ee314887a90ef 0x5ba43fc11309c1 0x942441c35700ee) (w 0x13042ba49a780b2 0x2b0e02c84469453 0x7be0f7887b109d 0x302a3f7c88d0fdd)))) (q (q (q (w 0x19a4624484f88fa 0x22360828c5e90f7 0x31d2460c3471181 0xd544884ad98cca) (w 0xb0e22c82c29223 0x1df257dc34515f5 0x12d45e2477d8b72 0x214e3368852978b)) (q (w 0x23625e8c2ef1811 0x14dc24248d98cea 0xbce2d882f2890b 0x264a242c4a30909) (w 0x16a45ea4993873e 0x194e23c865297ab 0x301a602c0f910e5 0x1a42148159131e))) (q (q (w 0x45c271498f823e 0xaec2c64c098852 0x3046214858a9817 0x5623a3c7470f25) (w 0x18d44b54c49823e 0xd545dd4c5f91a6 0x326e08b84e098eb 0x14f6374875d0a79)) (q (w 0x2e623aec42909c5 0x48c1994b99821a 0x1a0435380e8993b 0x4045e540e983de) (w 0x4c4078816a9797 0x329627b816e993f 0x14ce299852f1269 0x14cc41d852d1091))))) (q (q (q (q (w 0x329e31289568a67 0x4144394cab9572 0x1382658c353195b 0x32de0938cb58a72) (w 0x32ee3de81df100d 0x32ec0e481d30f75 0x3c00c87a29977 0x15c265ec7d5002a)) (q (w 0x4a4074487790ee 0x1342074c11f0246 0xa543be4cbf89e2 0xfb2660c6090c1a) (w 0x322a5cbc3b9172e 0x6940d382cd055a 0x13ba645c1bf037a 0x13ba02ac05100aa))) (q (q (w 0x197a661c0450092 0x14d432c4ab19562 0x32d608d8cb4998b 0x7bc29a853713c1) (w 0x12f425b800e998f 0x332e2eb864a9993 0x1a02526c1ef1499 0x7bc342468183de)) (q (w 0x1a3e0f7868e8d0b 0x1a32343c1ef0d0d 0x7bc375468d83de 0x1bb60f786ec8dd7) (w 0x1a8a373c1ef0dcd 0x7bc35246a383de 0x9f60f7827c8d4b 0xb5a4f0c1ef13c1)))) (q (q (q (w 0x7bc17642d783de 0xe1e0f7838685db 0x472003c1ef000d 0x7bc637411d83de) (w 0x7be0f7820098df 0x80640084f31261 0x1b5634686d5044d 0x1382666c70b0eb1)) (q (w 0x12ac3064125824a 0x3c00a8790999f 0x1132668c93b0032 0x189c3f94cd38d1e) (w 0x1e243cb863e99ab 0x1e4c3b6858c99af 0x186a2c6c63f043e 0x13d42bb461b8b66))) (q (q (w 0xac415781aa99b3 0x29460fb8a50855f 0x1d5c28e4cdb8b26 0x10dc277451d8dca) (w 0x20c05d47578c6e 0x137a66ec0731206 0x338629b8cdf884e 0xc82356c6850d59)) (q (w 0x149c39b4ce3868e 0xaec2f24ce58a56 0x4041a48a968577 0x33a620b8cd299cf) (w 0x1ec2675c3471695 0xc1c44c4ced8db6 0x18a44ab4cef92a6 0x33ce2de864c99e3))))))))) (q (q (q (q (q (q (q (q (w 0x2b8a67ac62712ad 0x255c1f883f70c4a 0x16a42d18cee87e3 0x33de312895a95c7) (w 0x1ff267accf51239 0x293c3cf4cf981fa 0x247267dc63f149f 0x33f6082891d8c4e)) (q (w 0x22ca67fcca712b5 0x4e43894d018c52 0x87c1974d03825e 0x165c2cf8cee9a0b) (w 0x341e67888b299df 0x18a44ad8b4d1165 0x255c5a6c5bd0c4a 0x34243398cf69a13))) (q (q (w 0x161c2da4d0b92ae 0x16f412781f90afe 0x343644c89530b36 0xe468180691901) (w 0x116c22a85b50afe 0xd0c2c385bd08be 0x86444c821f119a 0x1e4c4bd8cb48073)) (q (w 0x51449688410c7e 0x18d4389863b12be 0x340c5a28c81019a 0x116c22a8283042e) (w 0x23341a1859b08be 0x2d1610c8899043e 0x255c5a282151a01 0x254c2de80390b06)))) (q (q (q (w 0x2d1635d81588073 0x9540fc8b271a0d 0x343410f88cd0072 0x254c2cd83f105aa) (w 0xff41fd88991a16 0x1e6c31f89568073 0x254c2cd80390dba 0xe668488991a16)) (q (w 0x94a1f8c5c513c1 0x2ae467945c5843e 0x33ca65ac28912b6 0xa244ad8ab90cd2) (w 0x256c3348b4c9a07 0x26e2685c957194e 0x19d466884b119ae 0x32f416a8cef169a))) (q (q (w 0x115422f845b060a 0x254c685895f0bbe 0x255c4ad8039060e 0x12c6214843e8073) (w 0x164a01ccca70071 0xc143ea4b4d884a 0x2d7c222889900ca 0x7ba653c95715c6)) (q (w 0x251a66bc0d90782 0x335a677c0390c72 0x321c62481fb03fe 0x257c190892d1166) (w 0x9540fc86310c6e 0x226455180690436 0xfec47f85b705aa 0x1c2430a895307fa))))) (q (q (q (q (w 0x18fc3cf86e10d76 0x16546848039128e 0x32044ab8cef119a 0x16bc22a845b08be) (w 0x24b21fdc039128e 0x86431b88cd14ea 0x329c21285930c72 0xc1c65e8953095e)) (q (w 0x1c241fd85bf060a 0x18fc3ce872f0f3e 0x255c01c894715c6 0x115422d845f1902) (w 0x1a450f82548073 0x1e7c37080391132 0x16f416a8ae30c7e 0x116c22f8c8112ae))) (q (q (w 0x192a01cc3fb08aa 0x31dc2be43fb8b7a 0x3ec0b345b78afe 0x287e09184e091ff) (w 0xd4c0828cab0645 0xe41448cf11166 0x13c51f403999ea 0x19c467b405380a6)) (q (w 0x16fc53ac4c10c32 0xc3418789570b7a 0x2b8e01c82890506 0x210263bc1d51081) (w 0x14402681d50386 0x18dc1f2823d0ab6 0x16fc2c986310c72 0x24ec22f845b0516)))) (q (q (q (w 0xe4472828915c6 0x2734144805280a3 0x7542ad82191082 0x116c2df84db143a) (w 0x2394571893b08be 0x23344af8051084a 0x18dc49640518072 0x16b4318863900a2)) (q (w 0xe41448283061e 0x28f211ec5af00a3 0x18a4459828b8b7a 0x8f44ab805108bf) (w 0x8f667c882080a3 0x1f54184898912a5 0x28764c48946939b 0x23941dc899500a2))) (q (q (w 0xdf44594a3d8072 0x1ff43288c7512b6 0x1f540ee81e31042 0xdc451e89530612) (w 0x239416a85bd0f92 0xdf63cf871b0072 0x265402889cd128d 0xd3c09a8342939b)) (q (w 0x26b64d683ec947b 0x210222fc45f12ad 0x87c50a4ae3877a 0x329e3cf870918eb) (w 0x16f42df8a751275 0xa24141830f061a 0xc3601c895708be 0x1c2431d8c751199)))))) (q (q (q (q (q (w 0x22642cf863f0f3e 0x255c22f8051128e 0x95253ac03911ca 0x14b44b64c7583fe) (w 0x1e4c4bd8a75125a 0x255c2cf830d0c7e 0x117c44c8051128e 0x23941f08c76861b)) (q (w 0x18d44af4a758072 0x16f42bf430d861a 0x32ae52388cc98ef 0x1b8412781f918ed) (w 0x18fc466879f043e 0x22642cf82d5061a 0xc3622f8051128e 0x117e216812909c5))) (q (q (w 0x255a63bc96d1259 0x87c655430d861a 0x1444a38a75119a 0x29d631f879f0e12) (w 0x198c319852518ed 0x25ec53a8c778b7e 0x251c4ab863f0f26 0x29d6186859500a2)) (q (w 0x251a11ec1e10479 0x1e4c4bd805118ee 0x190c4ad4c778c7e 0x254c2558cf30c1e) (w 0xdc40f487d50612 0x1e2c63b83af07da 0x18fc3cf879b0e36 0x165401c88e505aa)))) (q (q (q (w 0x255c1868a751132 0x3bc0968c168c87 0x6ec33081bc94eb 0x4cc05e8167033e) (w 0x6c40d246618132 0x2a3404080fb182e 0x130c53a86610e26 0x7843fe88411042)) (q (w 0x116c22a81e703aa 0x9a4133855f11ca 0xa0c1448313061e 0xe418686430c2a) (w 0x116e27b891c88ab 0x115449d866719fd 0x11541fd8cf688ab 0x190e3cf863e88ab))) (q (q (w 0x1e4a22ac45512ad 0x18fc22a895f06fa 0xdf64ab830d0b2a 0x257c18685951965) (w 0xe4472895708aa 0x251c1be8899043e 0x87c527437d80a2 0x29d603482548cc3)) (q (w 0xdf61be863b1199 0xfb41b88cfd0645 0xe4472895705aa 0x255c18685951406) (w 0x22640fc8a7498ef 0x78c1b889cd0642 0x1e4c38d86e107da 0x31dc3fe863f0f3e))))) (q (q (q (q (w 0x165416a8343075e 0xe44728957061a 0x2082655c45512be 0x4fc38981d90f56) (w 0x1ff40f88841028a 0x11544af803911ca 0x1c4e655837d125a 0x1c4c63b813515c5)) (q (w 0x11544af803911ca 0x14944b647139956 0x185c02889470ae6 0x165431f879312f6) (w 0x24b4186830f0c2a 0xa0c01c895706fa 0x79c49d437d8512 0x99c1a487fd06fa))) (q (q (w 0xe4472830d0e26 0xdf61d78bb884cf 0x99e4ab82671a01 0xc3c31f89cd0f25) (w 0xa0c1448313015e 0x255c01c830d0b2a 0x23341dc845512be 0x239422a895f04ce)) (q (w 0x16cc18642838072 0x329c31f42838506 0x23341418899061f 0x251c186859504ce) (w 0xe4472895700a2 0x90201cc45512be 0x8fa12ec04704ba 0x97c12b42678c76)))) (q (q (q (w 0x97e631879284af 0x167401c82190c7e 0x16f412b42838852 0xa0c4a342578072) (w 0x95c133428380a2 0x1441448283125a 0x1bb43c240398072 0x8f60f3823c80a3)) (q (w 0x328a01cc03912ad 0x55427242579446 0x55625584290b32 0x2262133c76d1821) (w 0x14b42b242838516 0x271a145c4ab0513 0xc361dc811f10be 0x3042189ca25155d))) (q (q (w 0x10a418944558ede 0x26246768aa28627 0x185617283b9043e 0x106a21bc04f086d) (w 0x15ba30bc68f0e4a 0x2a22389c54909e2 0xe946804725827e 0x1dbe4ab85bd0ca2)) (q (w 0x20824e6c3b30cb5 0x1dbe3fe81d90ede 0x288e2de83a50ca1 0x1a1a544c069088d) (w 0x1942571c6e7043a 0x76c4728821073e 0xfb25dcc5bd03ce 0x16f45a94c7785ca))))))) (q (q (q (q (q (q (w 0x32ce2f186e69957 0x182265ecb3b0f25 0x18fa66bc60d052a 0x26545574ced95aa) (w 0x33c631f879319df 0x101a65eccbd0c7d 0x1dbc4724cf38696 0x24ec4ad83fb0cea)) (q (w 0x33d621586868edf 0x1ff25c6cb8d0ca1 0x1dbe4ad876f1772 0x183a3fec4fb0ae1) (w 0x18943b74bb988ce 0xecc375476f92ae 0xf4c6794cf98776 0x33f63b68c6c99e7))) (q (q (w 0x34264ab85df0b22 0x10a46848bbd12a5 0x18ec10c8947125a 0x210409a83430c72) (w 0xd242de83af077a 0x18e450e48418ede 0x255c31f8793132a 0x7743ea48419082)) (q (w 0x254c338861f0982 0xe42de85bf1082 0xe64728a231042 0x16fe4ad86751969) (w 0x21062de896f07d9 0xd544ab845b02d9 0x1f54638876f00f2 0x210417282e91132)))) (q (q (q (w 0x23944ad871b0e12 0x190c4ab445b8b7e 0xe446683b908b6 0xe62df88e512b6) (w 0xe44a9867107f5 0x34044ab862512b6 0x33da01cc9571276 0xe44af893b1956)) (q (w 0xcc0d5403992ae 0x255c2d4828287f7 0x340401c82838b2a 0x26544e3403992ae) (w 0x27ec67b445b8f26 0xd240f0823d1042 0x18fc3b7845b119a 0x8f64ab803912be))) (q (q (w 0x239467f83990ca1 0x257c29685bd047a 0x2f343c9423d8072 0x8f4680445b8c7e) (w 0x1dc47f423d92ae 0x16f40f08b8c8b7f 0x255c67b88b30072 0x1894681403991ca)) (q (w 0x8f44ab88b30072 0x8f609486868073 0xe64ab86290071 0x255c48e88150edd) (w 0x255c6808039125a 0x16f614d860e8073 0xe601c82831a0d 0xa0e24384810c19))))) (q (q (q (q (w 0x1baa240c19707d9 0x19c44f84297852e 0x207c4f8894c8c87 0x1c2c3ac851e8edf) (w 0x1f561cc8c7a8a3f 0x2c62410c06304a9 0x21064698847068a 0x272244cc60912a1)) (q (w 0x5e40dd48b3874a 0x196c2c48334919b 0x198c188840491cb 0x19a456c887b1326) (w 0xc4601c83d9072e 0x228c47fc6351175 0xe1413e870e923b 0x1f7c4598802870b))) (q (q (w 0x1c3e3f487f7100a 0x24b607e834913f5 0x93a49dc635118d 0x19d420442038406) (w 0xb9455e49478732 0x255e4d987e892a7 0x9524adc63511a5 0x234a012c01f004a)) (q (w 0x15a4afc8030692 0x20424b7c09900da 0x251a459c8c71166 0xde418c499386a6) (w 0xa5412a49b383f6 0x288e1e0865c943b 0x15a365c1fb0d95 0xd8c32e4ad98132)))) (q (q (q (w 0x20441cf88bc86c7 0xb7c16c86e69633 0x31ee23785c8971b 0x10a422686d70451) (w 0x19bc5d74cab884e 0x32d61a98328975f 0x33de1a98ab90651 0x33fe338867311bd)) (q (w 0x140c28f846f1771 0x19d44a142838506 0x19a433388de8a3f 0x2ee428f88ec9773) (w 0x340602c82528a3f 0x138a681c1230195 0x1742214d078246 0x87c2c84d098856))) (q (q (w 0x237c5a788ae9a17 0x2f62686c941118e 0x16b42be404d809a 0x343e091833097b3) (w 0x1a3c013802304a1 0x18c44584d11993a 0x31ac4764d139176 0xb943074c6b900a)) (q (w 0x31ae63588ba9a2b 0xa321e7c039079d 0xe44d2428d8072 0xe4e01c8392934b) (w 0xaaa52ec03914b9 0xe452d42ab8072 0xe2e01c838a94b7 0x2bea562c0391589)))))) (q (q (q (q (q (w 0xe414f4afb8072 0x2c4601c8b10853f 0x28c2505c0391415 0xe45524a318072) (w 0x3e01c800e954b 0x240a553c039154d 0xe400a49038072 0x6601c8018802b)) (q (w 0x2e8a43ac03910e9 0xe45e24ba38072 0x2b2e01c8aca978b 0x214a180c0390601) (w 0xe456848538072 0x236601c88d895a3 0x30aa5fcc03917f1 0xe46464c2b8072))) (q (q (w 0x180601c8600991b 0x316a179c03905e5 0xe463f4c5b8072 0x332601c8cc898ff) (w 0x31a2645c0391915 0xe466d4c698072 0x337601c8cdc99b7 0x1ab201cc03914a1)) (q (w 0x183a356c7ef018e 0x294630485e905b2 0x198c20185f51571 0x1d4a68bc66f07b2) (w 0x19dc57d4d19825a 0x346e089875c95f7 0x250a5f4cbe904a1 0x3c3d0493b9276)))) (q (q (q (w 0xd0c02681c29a3b 0xd0a026c13507a6 0x18d44144d1f828a 0xcb41274d219022) (w 0x27841df853c9a47 0x643a943bf98de 0x34961ca83ce8a7b 0x100a693c4070812)) (q (w 0xbbc17d8a5b079e 0x5468e4d279a4e 0xbec1e74d1d8032 0xc92694c4030812) (w 0x18041ff4d2b83ea 0xe343004d2d934a 0x20bc4f48d291a5f 0x34c61ab866910a2))) (q (q (w 0x34ce00780190e79 0xe341e78601080d 0x34a63348d29073a 0x9da69ac46d0c11) (w 0x31a61ab8c690412 0x34de4a3884b0c01 0x102420183cb0c01 0x282c30088f09a73)) (q (w 0x17c2478cd39071a 0x34ee51885f187c6 0x70a69ec3e30519 0x29e09980a71906) (w 0x1602641c0810075 0x5429e4d3f8b5e 0xde4375453d801e 0x172c2c24d4186e6))))) (q (q (q (q (w 0x10ac2714d438b66 0x351e1d28c309a8b 0xf7433185ff0385 0x30522ffc28d0c62) (w 0x2f1c2ff4c1587c6 0x35263338c151462 0x352e00b800d0ed1 0x5dc146808d0ed1)) (q (w 0x352c0d581a702f2 0x35362ee86629a97 0x35122ffcc150bfd 0xe4c3274d458252) (w 0x199469d8b709a9f 0x34ee1068ce296e3 0x349a69fc20d1a7d 0xbc405d4d278cde))) (q (q (w 0x6940d581b10726 0x27c05d4d518102 0x27ae09c89ea9aa7 0x352e42a83931a95) (w 0x21c6aac1790519 0x355e1c981ab034e 0x22226acc63911c1 0xf6c1464d5b8c6a)) (q (w 0x18e44a743db87be 0x33ce6978cf29abb 0x1fb2697c3df1461 0x15645994d5f92ae) (w 0x24b44434d618aa6 0x15a6b1c889101a 0x6a6b2c22d014a 0x359e0078019002a)))) (q (q (q (w 0x193a6b4c1771915 0x127c2234d6b9462 0x1dc48887a29adb 0x14f23d1c07100f2) (w 0x34ca6b7c4b7097a 0xf2c1464d33802a 0xe4c56e828c8797 0x69c0bc8d2c9ae3)) (q (w 0x35ce1ff82fb1a5b 0x35d64638b471281 0xd0c0a2813f0e81 0x306c518822b07be) (w 0x347a6bbc8591182 0x33c0df4d1f8462 0xf6c68f8741019a 0x216467188fd040a))) (q (q (w 0x33ce6798d389af3 0xe8c51883db13fd 0x35ee02c826c9a73 0x59a679c67519e5) (w 0x35a26bec0710266 0x34bc4f54d69825a 0x4043a088591af2 0x8cc12e49eb81e2)) (q (w 0x28f41ff81670456 0x269212ec3d3026a 0xbee434840905f6 0xe34434c6011621) (w 0xbee17d8d2f873a 0xf441e54d798cea 0x22d44cf861a8797 0x267e20c8ce88c37)))))))) (q (q (q (q (q (q (q (w 0x33a609f81450f21 0x347c4ff813f0f01 0x306c5308a3107b6 0x1f843f288031182) (w 0x36062f1865a9aff 0x28f26b4c0171ad1 0x8141ed4a3d87b6 0xf7c4ff4d8399c6)) (q (w 0x28c4160826c9b0b 0x8d42d782729b0f 0x360e5188d829b13 0x34726c5c20d0b01) (w 0x352a6c6c5430a9a 0x22f26a5c22f046a 0x15ca6c7c9bf1af2 0xa326c8c671096a))) (q (q (w 0x23aa344c3db0d12 0x363a6c9c6770ce2 0x178c3054d8f90aa 0x10a44be84de9b2b) (w 0x365e14c860e92fb 0x1012152ca0b0549 0x4d40b54d998602 0x51409f890a9b37)) (q (w 0x209407088009b3b 0x4d458788449b3f 0x7244224da18226 0x361e18f8d869b47) (w 0x33400481390221 0xc8c5188a949b4b 0x1a4e3498a9c952b 0x252c4b08bef0fb1)))) (q (q (q (w 0x18e42d982d505e2 0x20040888ca1191e 0x8ac6118da1019a 0x1a4e2148692991f) (w 0x18e469c894b108a 0x34ec51883a5191e 0x8345a788e910fa 0x328631a8968991f)) (q (w 0x189c2638967191e 0x8245354c8f8c56 0x189c64788b69a73 0x323c1a388b6991f) (w 0x4cc4854c8f8c4e 0x27946964da1825a 0x12f43df49e5872e 0x30ec1464d2d896e))) (q (q (w 0x369e5fa87869877 0x25234ac695180d 0x30c05d8029097a 0xe8c04f82f1045e) (w 0x15343df40299462 0x36462a68d909b53 0x1efa6d5c0711215 0x27c441245538aa6)) (q (w 0x7943ec4dad8a26 0x36c6023890a9b5f 0x1f643d182f104d9 0x1dc4854db3841a) (w 0x2ce26dacd7d02ce 0x109c5fe4b3980de 0x26f44a54db7890a 0x1f646d980290432))))) (q (q (q (q (w 0x15fa014c87d1462 0x2fda4dec5cb0b66 0x8b443a826d1b0e 0x27243258a310baa) (w 0x264a6d9c667041a 0x2b226dcc84b0c02 0x124c0e14ac9874a 0x2946b28d870866)) (q (w 0x70a249ca31045a 0x124c1904d878582 0x40448580711b12 0x834488887d1b6a) (w 0x25840ee80288927 0x40403b8329137a 0x136c24981131b42 0x23a41068ac9104a))) (q (q (w 0x2c3a014c87d1a6e 0xa44228493824e 0xa643e8d3711d2 0x40448580711b65) (w 0x2344014896910e6 0x2772014c87d1222 0x9cc13b82bf1462 0x2c3e038816c93bb)) (q (w 0x2444584890b1b42 0xa449f84f91b46 0x136c2638ac9104a 0x7644124029841a) (w 0xe946c4c8e91613 0x259c19088010732 0x36ce313820d0c56 0x36ca6dac6311295)))) (q (q (q (w 0x189c31589670052 0x4b43b44029991e 0x36ee3f1857e9b67 0x27761068a0113b9) (w 0x196c02f85e30da9 0x2d165a287509b7b 0x16042bf80370fc5 0x10b41128a48806f)) (q (w 0x10b617e8b38844b 0x22921f8c5c307e1 0x22da3f1c80f073e 0xa60148a498c4e) (w 0x367a59cc5931295 0x83431380d516e6 0xdc1fd842296e7 0x16bc6c584bd074a))) (q (q (w 0x252c3ec856f104a 0x5643ae806503b2 0xcc438386b90d22 0x834400811f0a4a) (w 0x136c27d893f12ce 0xe9441243fb898e 0x362e4b481d91392 0x47c5b983fb1336)) (q (w 0x189c49f89671002 0xfec1dc8d8a87f7 0x189c49f89671002 0x2dce0f3880087f7) (w 0x234431583fb0c4e 0x2714647835111d2 0x22dc12286270052 0x127c5d640298c4e)))))) (q (q (q (q (q (w 0x271610689bc87f7 0x152e2a0854b0f7d 0x1d722a9c5590aa5 0x175c4d2485b90b6) (w 0x323e697864d0806 0x3652697c0710eb5 0x4cc68c4d8b85b6 0x36562ee85929a33)) (q (w 0x36fe24f82d50c1d 0x242a5e1c4151785 0x11543d84dc182ee 0x370e317802888ab) (w 0x90a6d9c1331b65 0x5143a94243857e 0x6cc0d3413f827e 0x18326b9cd730367))) (q (q (w 0x2ff26e2c49f05aa 0x6aa5fec42917ea 0x14b41894dc7909e 0x23444ce88449b93) (w 0x373625d85769b97 0x9ba6e7c17b0349 0x36526e8c1f503ee 0xbf41364d95884a)) (q (w 0x28f603c8a3d0412 0x24fa6e9c5d50f7d 0x23a44dd86750a5a 0x18e44684dd58c82) (w 0x376624f843e9baf 0x32826edc5d50c95 0x3ec6a84ddd8a72 0x354603c88551b66)))) (q (q (q (w 0x36ce09681330e81 0x21e26efc2e90e55 0x100a4dec1f5137a 0x7fc3654de1934a) (w 0x132e26585648d97 0x378e10e842b14d9 0x28fa027c04f0869 0x10d62fb84970936)) (q (w 0x2be2579c06715e5 0x21ec1e74de5895a 0x100c55489a49bcf 0x2d142704947928e) (w 0x2d165a2875c9bd3 0x267a539ca7302b1 0x2ba4285440d881a 0x174c4d2499f8a86))) (q (q (w 0xa32574c64d0802 0x87434b4deb814a 0x18bc45b4ded8252 0x189c40083531bdf) (w 0x37ce07e8b1c9be3 0x102455489a51b45 0x20941cc887d0806 0x18bc45b8df39be6)) (q (w 0x37d63138df11002 0x37de31c899d11a1 0x2aa45fc8de11b95 0x22dc1cc89930806) (w 0x25a46fa893f0c5e 0x252c43e88010c62 0x27b26f0cdf10c4e 0xffc468805905aa))))) (q (q (q (q (w 0x44c1d7863902da 0x25ec4ca84e10cba 0xa2c3b587610dc2 0x2f5c55b49ed8c4e) (w 0x209407e8ac91486 0xe6431389ed0a26 0x24fc27c862f116e 0x19d44dd8dd512c2)) (q (w 0x22746f88de10ce6 0x189c6e188011296 0x144e32084db098e 0x37ca4f6c63112d1) (w 0x194c2114ab786a6 0x172c2bf857d042a 0x37862ca85a712c2 0x227469b8ab7127d))) (q (q (w 0xe6443e84c71bc2 0x83401b4ab786a6 0x16542d3889d185e 0x25843398ab69a6f) (w 0x18bc45b83991a6e 0x144e28984c71002 0x144a55bca0b0809 0x17b450345138c4e)) (q (w 0x7d46284a079416 0x180413a4d378b2a 0x16944434de19402 0xd5c6e84df1916a) (w 0xe41374dd18fca 0x212c1068d390c02 0xc1c6e88a069be7 0x374601c8de0940f)))) (q (q (q (w 0x2c324d4c9a912d1 0xe646f74de1826a 0x2114093885a9beb 0x2fe41d789a511a2) (w 0x24fc4c984031552 0x21f44ec89611b92 0x18bc45b89a906a6 0x26a66fa88010a26)) (q (w 0x25845fccdc9127d 0x26a433986751376 0x144e31385130c82 0x19324d4c9f11b3d) (w 0x304c6cf4df58baa 0x32be65783329bf3 0x24fc29783111089 0x149443e8d9f1bf2))) (q (q (w 0x33ce1a58cf28623 0x34de2d28d3710f1 0x37ba6fcc6391111 0x26a46f44dfb8c4e) (w 0x26a608f806902a6 0x14942968571127d 0x136c26384fb1352 0x26a62898dfb02a6)) (q (w 0xe6410983cb0805 0x2d3c1a2887d1bfb 0x26a66fd89a911a2 0x26a46ffcdc31139) (w 0x1d842658a889353 0x37a43a6897b0e5a 0x375c034811f09c2 0x12ac2d383131296))))))) (q (q (q (q (q (q (w 0x37544b0893f1bfe 0x144c4d486730cea 0xc444bf44cb8c4e 0x47c318894b168a) (w 0x37bc034824502a6 0x25a431a88d11bfe 0xc4631384cb0a26 0xc44265c62711d1)) (q (w 0x144e17c8aac8623 0x26a630885ed18fd 0x20725a2cadb0519 0x8646ca4dd583b2) (w 0xf761ee8d3c9b2b 0x15fa62cc42918b1 0x1a346a04d3d8b5a 0xf6c5a24de98436))) (q (q (w 0x2afa5a2c6510bae 0x2afe25184850bc2 0xc6207dc0fb14c9 0x108c2c149ad935a) (w 0x23604782a9011a 0x1aa2532c06d1215 0x13c460646a98066 0x254e2d289529c03)) (q (w 0x1712701c597160d 0x297461d45c58b3e 0x349e1a88d269877 0xbea579c5a715e5) (w 0xd2c47842fb86ae 0x33760068cdc91e3 0x35da6c7cd8f1111 0x440534b47968e)))) (q (q (q (w 0x1361a6804c814f 0x9726bbc3471afd 0xd444f2425d869a 0x10d62f9843493cb) (w 0xfc22f9c34f1479 0x4a411243f18b72 0x28f62d78df2844b 0x2a52111c2231815)) (q (w 0x128c6db4a959a56 0x32ae2158caa9817 0x3522119c2331a95 0x2d5c5264d2b8a9e) (w 0xa0e55e8282949b 0xc8a4f5c9eb168d 0x11640534b478216 0x35261ab8d78814f))) (q (q (w 0x323a077c0ef1ad1 0xd4451e4c8f8cea 0x345e2a78d16947b 0x3542655c40f1955) (w 0xe4c5a24d4b826a 0x27ae1a789ea968b 0x31226a8c3af0661 0xe945dd4d6980d2)) (q (w 0x2a7e1db8a9e9777 0x35e6253806119a5 0x35fe2d385a11291 0x1efa6dbc639119d) (w 0x150c6d44df38bf2 0x38162f88d4e9b53 0x2092703c6391295 0x37bc4968e0983c2))))) (q (q (q (q (w 0x24fc1888b730622 0x38365df8e0b91a2 0x1a261ed8b030d11 0x38344b083131c0d) (w 0x702581c8d112d2 0x5ec6158b45013e 0x15bc25b84bd0f7e 0x20943ec8b030a4a)) (q (w 0x7340ec81e3108a 0x131c26d880109f6 0x23446f7831110fa 0xf6c5ff4c2b9c16) (w 0x23f4078890b0426 0x2c2c51883210646 0x149429c8845026a 0x234461583491606))) (q (q (w 0x2c0e4b48def10fa 0xc44400830d12d1 0x166c657430d9606 0x2112615c21f0bbe) (w 0x26a43274e0b8a72 0x20942d683a50b26 0x25b40f084251296 0x1ec410c8a2109be)) (q (w 0x37bc43e89c71456 0x14b41888b030772 0xa2a4d4c969127e 0x271c3da87671b5a) (w 0xf9c33e852d1bde 0x2c0c49f89a912c2 0x28c24d4c9690622 0x12ec32986190bda)))) (q (q (q (w 0x34f42be82150846 0x18662e586710b5a 0x87c19787750b1d 0x22744a584290b42) (w 0x131c4b089c50c32 0x2c0c1dc8def10fa 0x194e4d489690622 0x1a3412a8365052d)) (q (w 0x106420684390e66 0x25bc48542978992 0x69c0d581770102 0x66c3ec882501fa) (w 0x109414b84cd15e6 0x289c1f684df06e2 0x1c6c37087451442 0x1ebc3d882190436))) (q (q (w 0x28ac08981230f6e 0xc344cd8ded138e 0xee46f7890912aa 0x2afc581899d108a) (w 0x194c2d3831105ca 0x66c141429792d2 0x1c54141c4cd07da 0x1c144c087450f16)) (q (w 0x35e4221430d8e02 0xa0a20cc5a7087e 0x1cbc38d87450f1e 0x103420c87310e52) (w 0x169c091812909ba 0xd940ba428385ca 0x1c2c06586bd0322 0x1c5420b840d07da)))))) (q (q (q (q (q (w 0x378c3838981061a 0xa5c29a82830662 0x19042d382e5157e 0x157c1dc890912aa) (w 0xc44329899d1352 0x32e6ff89691606 0x2342141c961117e 0xc3606582978c6a)) (q (w 0x30b21b2c18306dd 0x20946d083a501fa 0x105e2cd824e86df 0x6f2264c6350195) (w 0x5dc04480b30aa6 0x1b4039890b132e 0x1f641d280fd02d2 0x2ce0f081e9104a))) (q (q (w 0x131c26d855f09f2 0x49c42281130622 0x24fa329c11f1002 0x49c42286531a56) (w 0x21f408984c911a2 0xa0c30180cb1bde 0x34541d289d28993 0x1d340f0878b104a)) (q (w 0x12ac18885a709c2 0x7841b780b28e03 0x2004380852f108a 0x136c2af84f903ce) (w 0xc440658def098e 0x2ce44e84c90506 0x2274264897f1b69 0x36d21b7c0cb061a)))) (q (q (q (w 0x32c186889d131e 0x2a5c0b085708993 0x21f46958da10202 0x87c54f47018cce) (w 0x1cce318894b0852 0x13244008701108a 0x2cc49f836f0a4a 0x37bc188889d061a)) (q (w 0x370c14186030196 0x32e1a68ad08167 0xe94141c5cb0ca1 0xdbe31889a8861b) (w 0x29b2264cc630db1 0x252c10f84290ca6 0x227431a88d106de 0xdbe49f89a91bde))) (q (q (w 0x1a5220cc40d0831 0x15ca329c21f0852 0x87c57f4775896e 0x25fe6c38a3e8f5f) (w 0x22da4c7cda90ae5 0x20046cf80e513e2 0x2efc1b749978166 0xdbc2a787009353)) (q (w 0x274e29283128e03 0x18e4518894b1616 0x21f41a481350646 0x14d426e8418952f) (w 0x289c6a283310cba 0x1c644c0897b132a 0x23441dc84810e2a 0x209406d8419952e))))) (q (q (q (q (w 0x1c044b48abf13e2 0x258417285a71bde 0x2cc06a83111352 0x265c44e890912aa) (w 0x18d439988d08903 0xc4444e8481108a 0x24b40e388248e03 0x1c044b4899d11a2)) (q (w 0x120442289970622 0x274c4a543119bde 0x36741ed86390386 0x309c468448190fa) (w 0x29436c89810902 0x169c485828d04aa 0x69c0bb817900d2 0x84c10a81cd108a))) (q (q (w 0x367c1d2832703f2 0x21f405980d51002 0x23a4172866712d2 0x19c44b0889d0cea) (w 0x12066f7836f0622 0x3a40128b3b0db1 0x232380c5a71336 0x1e2c382408d8bae)) (q (w 0x17041988d150e33 0x3a43ec8583095e 0x7410a80810066 0x169c0c683151212) (w 0x7c3a780248e67 0x31c07484dd081a 0x15c0b28bba81d3 0x1f643968b16881b)))) (q (q (q (w 0x12427180c30e9a 0x169c2b5840d084a 0x24a206c67112c2 0x5a42b780b708ee) (w 0x315c16080e9081a 0x242c01e80a50472 0x23414687331b42 0x5dc0d5887d098e)) (q (w 0x3541d281a702f2 0x14d429285a7157e 0xee44ce88450e02 0x634240892d11a2) (w 0x23a41728def062a 0x227433889610cea 0x25a405989551212 0x2361b783110cce))) (q (q (w 0x252c11280e90f5d 0x2afc3808535011a 0x24b446883b90b4e 0x24244aa80b3031a) (w 0x23a4172866712d2 0x19c44b0889d0cea 0x37bc18a836f0622 0x26244a5408d8902)) (q (w 0x169c55f8418816f 0x25a4484895501aa 0x19d447482e50cce 0xc443388961113a) (w 0x36c2408def06de 0x36e059808d104a 0x36c074c1c71089 0x19d4474808d104a)))))))))) (q (q (q (q (q (q (w 0x1bb2046c36f0622 0x262a06dc2e105b6 0x26d46cf8169874a 0x23412280b301aa) (w 0xb6e1dc865e844b 0x21ca188ca310645 0x2cc06a8def044a 0x167c49b408d811a)) (q (w 0x169449e40b3912a 0x16a45ef4225912a 0x103669b884c86df 0x1d2c5278d950cbd) (w 0x1e4c4ca897b0a5a 0x236313808c8833 0x34f2240c3b90831 0x172c17946ed98f2))) (q (q (w 0xbce3388603137a 0x1c0619588611419 0x2e52399c6311109 0x267c2bb887715ea) (w 0x172c37688a68e9f 0x42426b47af8b5a 0x12dc2b748618842 0x26a62968d12932f)) (q (w 0x2b3a4dac5ed0c41 0x2d7430749d3970a 0x169c17384af141b 0x2a7e31488a2952f) (w 0x2292567cdd70c72 0x18c445d4af38c52 0x1012581c62915ff 0x18a44554b1785ee)))) (q (q (q (w 0x30b631488ba97bf 0x106a631c5a90c7d 0x26a42704c7988d6 0x344e31487e89353) (w 0x34ae33886651285 0x6aa69bcc6317b9 0x15ba6a2c0810212 0x2840e14c019802)) (q (w 0x30a6c3c54d1af3 0x2840e18d95891a 0x175420e85829b3f 0x370e31488ae9b5b) (w 0xa326f1c6cd12d1 0x1d405d4ded8582 0x37fe1078a789bdf 0x353c18484c11369))) (q (q (w 0xdfc37549b58ce2 0x14d42834e0d86ea 0x148c0b985069c1f 0x1afc39a870d198e) (w 0x362c3078d41094e 0xdcc1f586510b82 0x234320837106f2 0xdce2a1850a82e7)) (q (w 0x25ca1bcc06f15b1 0x1faa1f5c37107d6 0x36f462445078c72 0x265421583351a1e) (w 0x1e4c62287090d76 0xcac0c28c250f3e 0x26d43e14523823e 0x21440ec81e3101e))))) (q (q (q (q (w 0x22d40f388af0b62 0x18a445283b90a46 0x2b3c58182450b0e 0x2c004814e8d7f) (w 0x12f46c680950386 0x282c04f886d0176 0x2144327839f073a 0x22ba0a7c675060a)) (q (w 0x32241d7814f1352 0x164032882f0f86 0x1aec4bd8c49196e 0xcac26d879f0f26) (w 0x2b3c31486bf023e 0x282c327414f8b0e 0xc1c30d85ed0e6b 0x190461288b50ce6))) (q (q (w 0x53c57f461b90a2 0x53e35f86290c36 0x221a35fc0f70f41 0x1e7c35d86291ad2) (w 0x53e567814f1a6e 0x242a436c0f714f9 0x8bc11a8d7101ee 0x109469c8dff0b26)) (q (w 0x21f432d84e30bba 0x1edc2d78825108a 0xee438387090d22 0x53c60f81cd03b2) (w 0x53c4748acf023e 0x25ce25b8c3489c7 0x2340a784e31241 0x26d608f89d489c7)))) (q (q (q (w 0x27b253ec6311249 0x26d2271c14f09c6 0x16bc1384b038a5a 0xc6401c8d4183f2) (w 0x36f61b8839d071a 0x1b540e081711a05 0xccc29289a5013e 0x7144c089b5108a)) (q (w 0x209415a86f30df6 0xe7c1ce8a0b1b7a 0x21f43ec830515ae 0x91419581850b0e) (w 0x19408f815900b2 0x47c0ac805b00be 0x640c081c080b7 0x13842fb85251472))) (q (q (w 0x1bc03a82d31216 0x36f404f826b04c6 0x323c182864f1416 0x2092131c67510fa) (w 0x193c1cf826b83ae 0x86442282630fb2 0x321c1998cb7075e 0x1acc37a898112f6)) (q (w 0x19d408f805b0d6a 0xb4c6aa81c080b7 0x19cc261848f091a 0x2ec061864f0112) (w 0x10b404c89a504c7 0x21b4182890b046a 0x1f64422839f1a8a 0x76c0f281cf104a)))))) (q (q (q (w 0x21f408f815900b2 0x16c49f808d1242 0x123c58186b2891f 0x138c4f6805b127e) (w 0x53c45b8acf029e 0x1c1c35c8d6880b7 0x307c4f6448f913a 0x2b3c474811f091e)) (q (w 0x2a5a271c05b029e 0x25840ac86b70f16 0xe34591830100c6 0x321c1d7864f080e) (w 0x19d444e811f091e 0x1b344f6406390fa 0x35a408f86b312f6 0x22741ad8063127e))) (w 0x2b3c02d814f0656 0x5b89c6 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,262470492037476321796196261893),(2,833250051756654632),(3,207993875794555023565875363844),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(18,10920940892388331790341),(20,92914571714612),(27,127557577244821),(28,1040433780048076967),(38,8191223664071712956569),(39,117661570228367),(40,1652879341253935148),(41,628940642682630724100044349575),(42,999917878961823879),(45,76473081297118850762088468),(70,16979255381),(75,8006643616846426308648),(83,8191286701271551254663),(84,8301967182757513912470),(85,68010157743384189075587206),(89,8486511172590022500448),(91,14094348370055435001918),(101,9335137974922383736985),(109,15089945617330784911409),(116,86869472190493),(118,869298644079050780),(119,999886538988003475),(125,846763051877277829),(138,1396149973036507155),(142,14647012062339038109700),(146,1540282755445940231),(159,9297983259302731743356),(170,846850122957836592375927595033),(180,1139510222869733524),(185,172796459857216143176223220741025316934411137499291378570561290258),(194,1491011),(195,9445872500154570481852),(197,981886983952621719),(217,7047503000308706107540),(247,421967749017640905964235219188644524998660),(248,572004985794191385),(249,170982581846078),(256,977398225181523992),(257,6004316231097827095129925926305796),(264,828761848849604741),(267,810742502202318980),(273,13208337187765825708079),(274,8855446054064213532768),(275,10847144907794660253702),(276,10847144912193109417990),(281,626467481580236849407107170358),(286,119989097627488584571437060),(287,1035927981531660455),(288,1035923583082487942),(289,1035927981732978822),(299,4685968444013859758102),(302,58337607596429223683891348),(303,1697914241036107814),(305,189337539268499030550780447406139063588781943015194760),(307,1860047126223708247),(309,85769960235025),(318,1806001728584532012),(321,16980517052),(324,12987079838376689066064),(325,12987079847173117673559),(326,102266259734690),(331,17113743414),(335,105015844151461),(338,5192923328737376479797797878775952),(341,1135039063063625924),(343,130303739011220),(348,1720444882952527919),(349,13503521126143398363185),(353,68009752131199995640766599),(354,1144046262788145329),(363,14905446628855839596585),(365,14093884489946221781047),(374,277330607695589446404865884176),(377,9335137995815923294365),(381,77380587377125211902304409),(384,1085473625552068770),(390,139104395632797),(391,38387859353261304466300969),(392,9334881263145949872276),(393,572019281996005463),(416,1400689310483095607),(433,1720444882952626235),(434,986392784616775839),(435,1891545932383084570),(439,131952670613609),(441,123709756268698),(444,59848063818106017361830023),(446,828762947890700311),(450,307041168638452088749129302044),(451,307041168527758110209454997532),(453,869298643609600157),(457,1139514621251829917),(469,9298023808193998979227),(479,144295676237479092629783422816950273032236),(481,1720444882952609823),(485,869299743725289634),(487,1148524020670759074),(493,860288145685758111),(494,1148522919883980959),(501,111230509966011118972837949),(504,309519165997544756919495245870),(509,1477295590098141252),(517,80273342496835),(518,1139503075641204841),(520,887298196832829572),(521,896305396087570564),(523,89464680079540369936924708),(524,933476915841682148304714448951),(525,1459212463857246212),(529,116561924366468),(534,6383334645262242160775),(537,126458200178887),(538,72241841050086835198615702),(539,126457663250575),(550,15053020595190753755202),(552,923326993851793540),(554,1724939137402593367),(555,932334193106534532),(557,544992736429457495),(558,986377388634980484),(559,1540287703248461831),(560,119860593524899),(568,129661279064764051601522700),(576,933476915841682148304714473527),(578,1860056472676393039),(580,14130714927699797540944),(585,572004985794387999),(600,12101532543345400348740),(612,1337626270846468134),(613,12885598272),(615,4401810305995681375456423547379846),(643,127003793997848),(649,8892267488468435869832),(654,2150173130585465956269840052797468),(655,1157564200911634496),(657,21103948884452861031378072112126435348),(660,119688342092277903713206338),(664,1144034165945630846),(665,1144031963700273247),(670,1135026966690889852),(677,1148541615004549240),(681,1148540514217484408),(683,9298163434072474353694),(710,4464607518978239553577),(731,1062977067489263784),(734,111225344837124888237309997),(735,6789163013784072274053),(738,89464975227449398050234376),(740,1639378441399271468),(743,132506721886381),(744,140754468872397),(749,1135039063399170237),(754,13503521126143398363182),(755,13503584177088541343790),(756,13503584176538181550126),(759,9445881516150522241214),(760,9445881516150320652447),(761,55314591994552807828168849),(765,1144046262788341966),(766,1144046262788341934),(767,633902377990552182424973074582),(768,869296994543542434),(778,38387564200831634093973529),(779,25390246427791075900964868),(780,76473450461724046513316002),(781,931007382623961647768725823540),(801,1139543211976859805),(809,3837386685925653028889),(816,1697913688528707625),(832,1751936540138848260),(833,11437553313091718209561),(834,1769950938648330244),(835,1787965337157812228),(836,549700692145365843257385468049),(837,1878015339741216787),(838,1823994134176776196),(839,1842008532686258180),(840,3514711),(841,572013783363887135),(842,31435871731111196889497625),(843,423386197419933718),(844,3547445),(845,227052842434582),(847,140204712665269),(848,3514641),(849,1751958533056086060),(850,1769972931565568044),(852,108313439338637),(853,3186967),(854,16321605477540953281576964),(856,3350807),(861,3547417),(863,64381941429492603098791988),(864,3547421),(868,3350817),(869,421971238626495623837783361260723659489286),(870,1540300898059345942),(873,3252519),(874,252559716987521837668862312452),(875,3350823),(877,3449129),(878,3481897),(880,3547433),(881,1878035133500973082),(882,14352044320389790793794),(883,1783483730447679532),(884,14499618272979467206722),(885,1819512527466643500),(886,72846488539946318512423080),(890,3416373),(891,3449141),(894,118211795427476),(895,2548009),(896,76773541869104381845233790),(897,3449143),(900,3547447),(901,14794766178158820032578),(902,14942340130748496445506),(903,45943830283361617287807000),(904,3350847),(905,1013428127954239647),(908,3023159),(909,3547457),(910,3219821),(912,3219781),(913,3252549),(914,959367336615452819),(917,38387564200843728251920392),(918,3481929),(919,3514697),(921,15503483006),(922,1153060605781196962),(923,14610298737421724516418),(924,6124994650490130194503),(925,80273342496875),(926,756685010740740136),(927,954843394345042004),(928,864771401797632064),(930,3416405),(931,207264250781766),(933,1540300898059345990),(935,77380107905920325475623024),(937,1134987379439861884),(938,1143994578694602878),(939,8191327264457878585478),(941,1080944183911415920),(942,188023401275414),(943,963850593599782998),(947,3514721),(948,819735405523927094),(950,3383655),(951,9445768893167710289948),(952,3481959),(954,1153045214564835473),(957,1035908187637710950),(958,37480722203628425615786028),(960,684627416702812184),(965,3481969),(966,9445746394417134698655),(968,1008886589873487968),(971,3449209),(972,14429905059),(976,810728206269186100),(977,815244451555385360),(979,869295344739147911),(981,101167217746053),(982,508966136084504593),(983,9335137995815923384488),(991,119860593524856),(996,11806488200064943972400),(997,7268841412844082880644),(1002,1139514621720789020),(1009,9334903780586948034588),(1015,548888),(1016,824242854582845560),(1022,9445746397715602505880),(1028,6678482547142590365841),(1034,118211795656857),(1035,1396163717603188767),(1040,89464347790445215033270289),(1050,139103321989301),(1051,711649014467035166),(1056,623980117149097099099533393950),(1061,106115422920873),(1063,138554573168781),(1065,9408924951217289207970),(1067,13577880060690827116624),(1069,463918594536169494),(1070,1139534415682797761),(1071,210560637919254),(1072,14295474309),(1074,4685909891719199383574),(1076,633883637647928658926763262111),(1078,959370085394522259),(1080,123709353566356),(1081,101167217844372),(1082,1148541615004549255),(1083,140752589619407),(1085,140204712665261),(1087,188026622558295),(1089,7969862727489610219653),(1094,815235655193903188),(1095,1035926876180766772),(1100,111230030337156604477898832),(1107,139104395993276),(1108,8855473082259450224692),(1113,77078355872688551347273756),(1119,17114833137),(1120,824258248953725061),(1126,7010605008561659625614),(1132,76472859994754360032903313),(1138,945879886450987568304639893526),(1144,9445872482560169549986),(1145,227059285286982),(1146,14295400517),(1148,860283745827127432),(1150,103366442524805),(1151,100617394569268),(1152,12101573076292473487368),(1153,869296994543485073),(1154,140202833830042),(1155,1396185707164459033),(1157,80273342496888),(1159,1720444883154198590),(1160,99517144965267),(1161,64079746868077093224218708),(1166,98964502659124),(1174,1139511323186667673),(1181,123153758814262),(1187,5192923324203904674262835413663903),(1193,13577348635934729969705),(1195,7121127828872801714200),(1197,140204644991030),(1199,9297992278594801811480),(1206,188023401332823),(1207,59847953106113079178043527),(1208,1720444882952577055),(1209,68010121088617062100770900),(1210,108313439240333),(1211,869298094323474580),(1212,106115020071065),(1213,3383639),(1214,3837386689776091430920),(1215,628940642424331268322051145870),(1216,3383607),(1217,154485544902678),(1218,1400689309610598431),(1219,1396185707164590121),(1220,1720444884228038718),(1221,103366241099924),(1222,17181942001),(1223,9445746390018349588600),(1224,188574767759422),(1225,9335065917328211706009),(1226,3383679),(1227,1013431976446255249),(1228,7822108621017824526366),(1229,572008835561537558),(1230,69824827285535),(1231,1153045214363582623),(1232,1067469668241768532),(1233,833250047998459944),(1234,869299742987010207),(1235,10921089541962360733732),(1236,103369798864337824020594710),(1237,118761551470745),(1238,19647332235247981995261972),(1239,1153060605713580096),(1240,12950091770787864870978),(1241,11363487112520941248532),(1242,1860038328989442073),(1243,118209580613684),(1244,111225640025578959729721392),(1245,1157494381789249600),(1246,139099563647088),(1247,833250047998476328),(1248,105561572507702),(1249,833265441161150488),(1250,139104395632809),(1251,1720444882952658999),(1252,140204712927420),(1253,689132662241525788),(1254,1720444884026400827),(1255,6826006960130593456158),(1256,7822288786995836600404),(1257,7748333607848509722282904150597726),(1258,227055460081686),(1259,689132664657707060),(1260,140754468872380),(1261,9371635122109512581172),(1262,9335097437577800917128),(1263,8855126288044705611828),(1264,262470492037476332793191841836),(1265,959370087072440467),(1266,58337349278957948676317332),(1267,140754468479157),(1268,9445881489759491457183),(1269,5131999333136506991178339826475072),(1270,15503179896),(1271,59848580340445931772117127),(1272,140754468380829),(1273,833250047327371304),(1274,6825997952930667626524),(1275,1153060609002676412),(1276,8892267487367984693388),(1277,1139511872942481556),(1278,1139527816062607517),(1279,7010591510958125162646),(1280,1044936279962443912),(1281,21542936680),(1282,8302007728899599098006),(1283,5192923329041046992418833773699096),(1284,689133764974657566),(1285,1139516821281816738),(1286,111230621276984458475077680),(1287,9445872482560236716189),(1288,118761551200389),(1289,14497259725),(1290,1396185707835744294),(1291,9371954918370892693659),(1292,628941247698974383220349649038),(1293,86871619936321),(1294,89464532510089730620424200),(1295,1540282755446136851),(1296,3449175),(1297,1720444882952609847),(1298,210562785665094),(1299,3449161),(1300,9445818456959444779153),(1301,572008833883758630),(1302,15839592517),(1303,262470492258846274375257702404),(1304,1139514621721690274),(1305,13614165527149926465544),(1306,3837346153530684653636),(1307,122060488827037),(1308,139103791849636),(1309,103366442524845),(1310,9335092938925975871650),(1311,628940642424331266672783704206),(1312,2810167),(1313,846777897163399315),(1314,572008834085085222),(1315,170437120548902),(1316,12080291892),(1317,31435023104310517017395208),(1318,945824577541333385854440710188),(1319,207262103035942),(1320,61151911480016112704235382378603331625),(1321,12101573072442370629640),(1322,12101573072442370629657),(1323,846779544954445964),(1324,12101532525202183102489),(1325,869298644079460514),(1326,851279847053607069),(1327,140202430685341),(1328,101167217877140),(1329,71333560125763489279221905),(1330,5645361291824506896504),(1331,16980082861),(1332,92368640614409),(1333,139103791587492),(1334,391851654179504150),(1335,864776896872185881),(1336,105563586043929),(1337,257506036793989630105254789128),(1338,10920940892388331913241),(1339,14497259541),(1340,127557644353669),(1341,855787295844065427),(1342,127007821119572),(1343,7674638263315883761806),(1344,14295400581),(1345,999903581552361495),(1346,9371909852130196578344),(1347,716158662482231443),(1348,12101532530699741241369),(1349,8855139752659871146012),(1350,7674552683927042113669),(1351,72543814246061062355009672),(1352,986391683158745236),(1353,7010478906672111837326),(1354,58035486826500206351319188),(1356,38387564223371075324862505),(1357,118761551200325),(1358,1720444882482896927),(1359,100067638714422),(1360,10920940892388331929625),(1361,10920981424784978264089),(1362,77378373754333815486300305),(1363,77380661164111953577394321),(1364,1153060604975915181),(1365,12101573076290661130248),(1366,7674638264415529607304),(1367,1720444884228038750),(1368,314470926191642825358326612016),(1369,1153061706366836926),(1370,846771848238760081),(1371,77380587377136757714043042),(1372,869298644079460476),(1373,846771848775704724),(1374,1657386792460812336),(1375,4685981958660562739248),(1376,4685896380919645986838),(1377,1477256001304002628),(1378,77380144655277889709949087),(1379,9445818456959042117839),(1380,9334881263145278742681),(1381,77378373727310567179542673),(1382,103366442524835),(1383,15503622198),(1384,9335137974922451017890),(1385,4464580488032411901977),(1386,207264250781718),(1387,139103321989308),(1388,59847953106111429574983815),(1389,855787295844065437),(1390,846779544954445972),(1391,138552693194873),(1392,16913170553),(1393,17613609726801645310645872814238875652),(1394,8855473099851636269140),(1395,1080981565830127687),(1396,5192923329039607952721351776944287),(1397,855771350442295391),(1398,968391031027835033),(1399,636364051456599911014633447560),(1400,1477288986652835848),(1401,105565196853312),(1402,118761551700173),(1403,1067447680156934276),(1404,12101532530699741241361),(1405,8892344059559316725922),(1406,9445818439364708311213),(1407,127005673635892),(1408,13208364209916567281702),(1409,15237582615368918556697),(1410,963870386419851397),(1411,111225861386506744800010288),(1412,85769960562713),(1413,8191183131675536384150),(1414,9445602261634725044374),(1415,7969822195092963901575),(1416,77378373727307819071586463),(1417,6641539505101927538740),(1418,972894627433619589),(1419,9445818439365111021743),(1420,9334903781686459678748),(1421,123709353795737),(1422,1139516820946329748),(1423,120410952949917),(1424,968373436358566035),(1425,869296994543140880),(1426,14429388854),(1427,869298094457921700),(1428,8191322747111201710215),(1429,13208337187766832390185),(1430,869294244422172820),(1431,118761551470749),(1432,1004420928095117432),(1433,981897982156210240),(1434,1396146123806261255),(1435,1080987069898653895),(1436,8781695123062088728678),(1437,227057674731582),(1438,1153027620096835647),(1439,14429438072),(1440,968361341193584760),(1441,1396185707433091110),(1442,9334876755697226473629),(1443,959370087072440477),(1444,18858582120),(1445,959367887847760005),(1446,1071984270166507591),(1447,1139516820879220900),(1448,9482446177196128600118),(1449,140204713017569),(1450,1139516820744863892),(1451,210015244607582),(1452,1720444882952659003),(1453,1157494381789184064),(1454,17181941869),(1455,12101532530699875459097),(1456,108312969494662),(1457,12101532540045589946385),(1458,76170185763930494244798588),(1459,19932323944),(1460,8120721449),(1461,14294753301),(1462,117111143178397),(1463,8892262985418564313228),(1464,77078356138423475055640735),(1465,83570937569345),(1466,1139527815861141661),(1467,981902380337037398),(1468,77378373745326616365891759),(1469,10921224649951181832200),(1470,227053312335894),(1471,959372835784401053),(1472,89464348038150891455676424),(1473,9445818439365111021713),(1474,210022760964190),(1475,999917878961684551),(1476,4685909874125201203225),(1477,9372080983420290474079),(1478,14610330271413866733609),(1479,959366236432547868),(1480,633889380303826250389373829136),(1481,8892267488467496321164),(1482,1080983771162443888),(1483,4685765761687045406742),(1484,7859209291242790887558),(1485,1860056469454905366),(1486,923341288241266833),(1487,7674638264415529607308),(1488,8892267488468435869836),(1489,7859141737249185743005),(1490,6493970066010503446663),(1491,959370086870974621),(1492,1396151622303997977),(1493,1477290084553752584),(1494,1477290086164463684),(1495,1148541613997826207),(1496,936845489248256133),(1497,1585329197751713884),(1498,727939573918184966781059522583),(1499,62871669684270893469147278),(1500,1157565308946088000),(1501,1139511872942481561),(1502,139104396083425),(1503,16980517089),(1504,188031454339142),(1505,127554355568709),(1506,8892344073304956797065),(1507,140754468438189),(1508,7010591510958125006983),(1509,7969822201690033627269),(1510,227056064118871),(1511,7969822189595405721735),(1512,77379812613882363310842020),(1513,1540282755446136863),(1514,126455112474729),(1515,972878684850651271),(1516,132506990731460),(1517,7674638263315883761800),(1518,98967321780264),(1519,116560313131092),(1520,6789108968389319204997),(1521,117110337872005),(1522,1724939137402593318),(1523,1540287703718486038),(1524,6004063715513162776193889242218504),(1525,140204712665245),(1526,1540282755446136857),(1527,38387564200843728251985937),(1528,123709488275604),(1529,12101573076290526978065),(1530,227054990180374),(1531,9445881505702812721327),(1532,8264713368152836989015),(1533,1035925232349929606),(1534,3837386685927330594824),(1535,67102393580122876247457927),(1536,12618586375094706823190),(1537,101167217877149),(1538,959367887847760019),(1539,1540278906014588953),(1540,1540287703248216083),(1541,4685981958660562739208),(1542,14497259653),(1543,16980222140),(1544,1612349146718330967),(1545,139103321989277),(1546,9445881505701805940886),(1547,6789163011584847675537),(1548,959367887847719065),(1549,846777347407683732),(1550,9445602263833815359633),(1551,1396185707835744278),(1552,66528037576771),(1553,100617462030484),(1554,25233924209),(1555,11437553330685716389913),(1556,1153054010859307153),(1557,4685981958108659130390),(1558,139650057355385),(1559,869298094323605652),(1560,846776247090618516),(1561,99517144965268),(1562,981901280825409620),(1563,1697914238821498888),(1564,123709353599129),(1565,77075699505508196780597405),(1566,9445881514501254799550),(1567,9445881514501254660255),(1568,7969862727489610236052),(1569,140754468479133),(1570,1697904892972556313),(1571,1153060608667033773),(1572,10330568524683177787400),(1573,13577312605488242237457),(1574,72846488539946319787458735),(1575,111225344864159681416273961),(1576,139104396050596),(1577,14093884491596093202487),(1578,1616840099679887385),(1579,8191210140077684539527),(1580,38387195238940657437827113),(1581,631422264494694302494345109649),(1582,14093884482798926438455),(1583,138546921832502),(1584,118761551274137),(1585,25233924137),(1586,1720444884026400823),(1587,118211795460249),(1588,4705996929728359232140798472691848),(1589,76776124264632268005736472),(1590,27649843304),(1591,2576128490155799620174094440783916),(1592,170434436251703),(1593,8892253978219175354504),(1594,89464347812967061796225029),(1595,11806425149670295044137),(1596,1459217412196442116),(1597,1639378441399410732),(1598,1139543212715155613),(1599,1139540459775082653),(1600,981897982155882520),(1601,59243416400319521383055493),(1602,131956831363177),(1603,1396163717401862169),(1604,1860034479021023257),(1605,67101360449850463841599636),(1606,1153060605646979234),(1607,76472859994754359093379231),(1608,67707742059747067812823188),(1609,112713096601764),(1610,1860056470931382303),(1611,869299194305118257),(1612,13208440776058102145062),(1613,1540282755445891091),(1614,1396163716931960851),(1615,7969961814929628668051),(1616,12281954424),(1617,1720444884026662999),(1618,8301994201055266766984),(1619,13909417045358889328681),(1620,4685981958661636341798),(1621,262470492369517728868474404903),(1622,959367887847760025),(1623,4058752127205888016406),(1624,959372835650085017),(1625,119688342123810798424244268),(1626,7121289988698641997972),(1627,1540300897387995167),(1628,139103791653037),(1629,86871888756833),(1630,572023680109625406),(1631,123709488275652),(1632,61147003104704681136571173945312116802),(1633,999917878961578119),(1634,1720444884026613847),(1635,2576128491667288936085707345477676),(1636,1013429776952729733),(1637,17181941933),(1638,12876304794493026664514),(1639,13577312605488242499632),(1640,1008926177124515936),(1641,262470492037476332790507159556),(1642,116558434082840),(1643,13577312605488242360365),(1644,1153045214095081625),(1645,71939646596761015184359593),(1646,58337533764408135539343493),(1647,188022797295695),(1648,188025011888207),(1649,846777347407683748),(1650,119687567288493311217205314),(1651,100617461899397),(1652,8264965591174996852832),(1653,959367338091946117),(1654,544992735825420310),(1655,1860056472676524126),(1656,4686017992406525075550),(1657,76472859994753809337565343),(1658,14647106646730057334788),(1659,58337349301477045922070652),(1660,14905541226988472623148),(1661,544992733677674534),(1662,24093073512),(1663,1157564208629153856),(1664,10921089541962830520358),(1666,1396172513494884393),(1667,1540278906014588947),(1668,12101532534548031938567),(1669,108202919607636518030991401),(1670,67705896988974545163960372),(1671,1396163717401862163),(1672,556753465871342752221904209435695251767302),(1673,98966248038424),(1674,111225344855152482161532969),(1675,631419243803530814097991131260),(1676,9297875169613139968124),(1677,188026622632023),(1678,981897982156111924),(1679,7010591510957722427527),(1680,85770363125788),(1681,732891937652792580756763607063),(1682,9408708777335999340706),(1683,9408852893623049855138),(1684,9408978994412817555618),(1685,1157564208629399648),(1686,1013429776952729720),(1687,72541784865505680842326128),(1688,631425891714888518797667762206),(1689,981897982156013608),(1690,111225344864159681416372293),(1691,206720266993785),(1692,139103791587497),(1693,103366375415977),(1694,132506990731428),(1695,127006747828393),(1696,8523188488508103786533),(1697,1139543210030604452),(1698,959370085260206213),(1699,9334867745748857069716),(1700,76472859994746112286384281),(1701,626448742861052901885496926262),(1702,1153061707239112815),(1703,1153060604506030237),(1704,170437120548886),(1705,6494042131301458346120),(1706,6420241645857945133211),(1707,76470978287233507569860753),(1708,105565398024256),(1709,140199007273000),(1710,139650258681958),(1711,5608377720134768689176),(1712,9408843892471847182400),(1713,76470756885714495001133084),(1714,59848285192545700758487175),(1715,981897982155915292),(1716,10330568524684251570196),(1717,1153060604975890594),(1718,1477295583722504200),(1719,9298172442926566744188),(1720,76470978332271153245298836),(1721,3914970574576367126245598779596948),(1722,67706967156864590407270454),(1723,453140764507470868012605882392),(1724,8191286718314182787217),(1725,6789194545579406163977),(1726,6789163014883583885447),(1727,131956831232041),(1728,1720444884227702831),(1729,626455392838612595821153370271),(1730,6789226074075533926550),(1731,8301967182756440096913),(1732,105563586232345),(1733,111225861386506744799698991),(1734,8302039248048468779060),(1735,626465668671086741277997711400),(1736,1139543211977072799),(1737,1157557610485874752),(1738,8228180198764080906376),(1739,111225344837124887364870181),(1740,77380144655278989490208930),(1741,7969822202789947973780),(1742,824246153117728888),(1743,62568921720526025079791752),(1744,716156463525953656),(1745,86869472452637),(1746,7822243731756700311687),(1747,202865734369302),(1748,1013432525396369528),(1749,6235688627930359955576),(1750,139102516781220),(1751,79172891058201),(1752,752181411314696312),(1753,7084265880767993774144),(1754,17113743462),(1755,131956898398262),(1756,76472859994752709825937561),(1757,1044951675004289156),(1759,13577744987886713667688),(1760,5866771765802279403640),(1761,123157382897760),(1762,13577744987886713684072),(1763,9298240007364928577684),(1764,572019281996030039),(1765,819742002123833431),(1766,1153054010859258061),(1767,986375740105851020),(1768,574474000815780175537224622216),(1769,1139541012484046968),(1770,1008892084880941081),(1771,15503130678),(1772,1477295583722520644),(1773,17181941965),(1774,824224708882522143),(1775,38387564200843729392771080),(1776,77378373727311667563585689),(1777,12618716926699893350422),(1778,12101532540045590077457),(1779,1148557006153965730),(1780,144290691023950803611259243151416832868356),(1781,6862963503626974257287),(1782,860289795288826018),(1783,6494015102006911402117),(1784,8855247895680609230900),(1785,9408915957763271942264),(1786,140754468577468),(1787,1040401340964724767),(1788,127004867739688),(1789,1474645),(1790,633901771793477301444436861090),(1791,127557644394629),(1792,123709488275589),(1793,111225861422538290866479152),(1794,633902378470253124222132150429),(1795,12281905254),(1796,85769960824897),(1797,711638568166744151),(1798,14905446628856040898589),(1799,15495837029652341907482)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2612788,get4 s2612788 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2612788 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1392031c97b0d99 0x10609483330082 0x53e3f486291001 0x2ed450a405b80b6) (w 0x18e4408448f983e 0x1ad62d1860889c7 0x104235cc629127d 0x107423080150032)) (q (w 0x13f426946fb8842 0x2ed631c88c6952f 0x111a681c6291241 0x36f624f856b1536) (w 0x2a5a207c40f09bd 0x1c7c20d4e118abe 0x2040bb873e9c27 0x2a6a70ac1a70356))) (q (q (w 0x1a42d3890109fa 0x385e31c88a29537 0x15cc24f88f51511 0x17dc5a68c069c33) (w 0x27c06080890f7e 0x16bc69c8d7105e2 0x149451b8d2d10fa 0x1c1c3488a9d108a)) (q (w 0x209460f87090f6e 0x24fc08f81e30fb2 0x78c3ec8d57045e 0x1c243db8a9d108a) (w 0x21f4412811f183e 0x307c383869109c2 0x1c1c34886cd023e 0x47c31488e9183e)))) (q (q (q (w 0x93410e8de8969b 0x2e5c36e831702ae 0x227460f82e50e0a 0x18a44aa88e912c2) (w 0x61408f80d5169a 0x36407180df0656 0x93608f86cc82af 0x93449f82f30f5d)) (q (w 0x23a460f87070d22 0x37c0ab8629104a 0x32243c94157823e 0x1c161dc8c2505e7) (w 0x22d2003c21d000d 0x2efc4574b4d8e0a 0x1c1c348824d1bd3 0x2d341dc811f0662))) (q (q (w 0x16c0ab88b7114a 0x7ec0f74157959e 0x19544c88de283df 0x36ba126c52d023e) (w 0x1b5401e890b1a8a 0xf1c422886d0d2e 0x61408f824d078a 0x304c49f852d0656)) (q (w 0x24841cf8587048a 0xbd46ab4697811a 0x21140f287d907fe 0xe7c12683af078e) (w 0xd6c43e8c13127e 0x35431488250d2e 0x37c56781570656 0x16e02d80d901c6))))) (q (q (q (q (w 0x15cc24f8b5d0d69 0x26d417985250cae 0x30943c9879b0f16 0x1e4a06cc8b50cea) (w 0x3644578c251606 0x2c0c6f440d9916a 0x36606c861b0f26 0x2c4448181d70f85)) (q (w 0x203c327839d071a 0x38e42886751826 0x9364bd811f1351 0x20bc12680e3115d) (w 0x34dc3c9897b196e 0x16c45b80d906b6 0x161c567832b02ae 0x3662d38a8880b7))) (q (q (w 0x20a2071c0630ec1 0x6140f741578c62 0x18a44b441ef8656 0xb4a126c05b0c62) (w 0x8bc178809f07c6 0x2bfa2facd570bea 0xea202dc24d00b6 0xa643be43a986d6)) (q (w 0x1a5e29a84e08c37 0x123e37386d3091d 0x1fbc34086a701d5 0x18342e38cb281d7) (w 0x1cdc5c684a70c1e 0x49609286868b8f 0x53a00fc01f01d5 0x1ab427040eb80b6)))) (q (q (q (w 0x170424f8d14829f 0x20f2353c64b0aee 0x20ca369c135153a 0x149442e88ed0a72) (w 0xb9c03382528dab 0x2a760818a109353 0x10fc262842506f1 0x29c2b7849f08e6)) (q (w 0x26405e4acf882a 0xc6416a8d4095ff 0x2d3638d869907da 0x9c426282f100a5) (w 0x36b4053856f0b26 0x196c29285dd0b5e 0x13dc18c81f9138e 0xee45a687b707ce))) (q (q (w 0x14e468823512d2 0xd9c696817106e5 0x1f6435280990186 0xb5417482e10da2) (w 0x28541f682b7044e 0x1bd437b89810e2e 0x9142c380530de6 0xee401e896112aa)) (q (w 0x32dc422896911a2 0xee41bd8b4d0ea2 0x242c4688825046a 0x3fc0b1862912d2) (w 0x3ac06a80f30206 0x36aa029c3e706b2 0x14c26942e180ee 0x14e07584f70c72)))))) (q (q (q (q (q (w 0x36b405384c50add 0x2f3c4ca89c70a4a 0x26b4422871503f2 0x227417281c707da) (w 0x20941dc837b161e 0x25a44b088d11216 0x3cc08180ff0c52 0x14c26984f701aa)) (q (w 0x14e07584f70c72 0x266a1b3c09b0175 0x21141b9c3c7024e 0x15dc57a85251b52) (w 0x23a4468867510ba 0x13dc31c862912d2 0x1bea029c05301d6 0x2b3c26846d190ee))) (q (q (w 0xde42128bc109ee 0x1bde0ee87c28deb 0x1e744bd872f0dea 0x22d461285a30f26) (w 0x1e8407f8359046a 0x20bc1f380f30206 0x22ec45b88a30926 0x1bd45e786f68deb)) (q (w 0x1e8404689cb09ee 0x20bc07580f30206 0x1bd645d88a30926 0x26c11c806d0e71) (w 0x282c262899109ca 0x20bc32783c7024e 0x21dc57a85251b1a 0x229433a885d0aee)))) (q (q (q (w 0x3cc08187a10dea 0x22ec42880eb09ee 0x134c31c80531146 0x242a029c0eb09ee) (w 0x3a441246f58c52 0x3fc37a81330c52 0x13dc26980f30206 0x2112074c05301d6)) (q (w 0x18a44b488d11582 0x40c37a81330daa 0x21c408984f701e6 0x14c075863901d2) (w 0x4cc54e87a081d3 0x13dc249882f025a 0x23e417a84068def 0x2540ad815d098a))) (q (q (w 0x332c2698c611416 0x2bd46c68b050c9e 0x19d442e857710ee 0x22ec45186f7114a) (w 0x13dc02980e910a2 0x14e31c80eb09b6 0x35f2074c1291669 0x1ae4457415b86ae)) (q (w 0x1044268405380a6 0x3c00c815d88c2 0x1ae45df80528def 0x22aa029c0531bd2) (w 0x23402986b99a06 0x10241638a0a8e2f 0x376c2a94739880e 0x6ec28481889337))))) (q (q (q (q (w 0x3cc20880a50386 0x6262688c0d09a6 0x1bb62e585ad0dd9 0x86419981130311) (w 0x12b43e9418985a6 0x6ec50b81c2935b 0x238250bc09f1b3e 0xd445744ac18c62)) (q (w 0x205a567c399060e 0x1943ec4ae99302 0xd4c0828b1c960b 0x3c08784d6961f) (w 0x2cd62ea86fb0032 0x25da5a6c3e31919 0xf5c61e4977820a 0xe641a8832087af))) (q (q (w 0x347c3a04b5d83ea 0x41467b4b8d87b6 0x304e31488b49783 0x21742a088750ded) (w 0x1bde5a985d509ee 0x22c4447821f0d29 0x357c443891d0c62 0xf9c32a86410c52)) (q (w 0x30f634f86f706de 0x241458d8c610751 0xd9a1d4c4f71392 0x318622e836780da) (w 0x21da646c8351825 0x17e41eb4cb389ee 0x282c314885087af 0xf5e4e4869f07ae)))) (q (q (q (w 0x255a2fcc3991859 0x255e32a86410c52 0x198c2ee8c550b15 0x18c41e788b1111e) (w 0x1a7c665862910a2 0x33de314891c98ab 0x315634f865518aa 0x255c62a86311909)) (q (w 0x1a7c37b8b350a82 0x2e5237bcb5317d6 0x255e66583a91966 0x3cc17a83670821) (w 0x134c6068a0b0d52 0x13443278ccb1886 0x32cc2bb8af5098a 0x34021b3c87d09ee))) (q (q (w 0x1bec2684b9585aa 0x226c2cc889698ab 0x18d44614d019afe 0x350606a81589a6f) (w 0x282a6bec5a10ca5 0x59450b4d7f85ee 0x86419981130312 0x76c3fc418985a6)) (q (w 0x1a7c4d74d8d903e 0x76c40549af8c06 0x940a74dab8fca 0x36be1cc8bdc829f) (w 0x2eda6edcb0f17b9 0x30a6f1c0c1055a 0xbe41464de985aa 0x233c65b88429c37))))))) (q (q (q (q (q (q (w 0x1f7c0ef87b89c3b 0x36be6d7888a9c3f 0x239c710c3991825 0x17e44764e23931a) (w 0x37861a68de08bf3 0x1f8a712c631103d 0x2acc26147e38faa 0x282c481809f176e)) (q (w 0x21443e1882f1bce 0x1754665838d0732 0x12ac42b4ab38c96 0x20cc6b08b4d0cc6) (w 0x77c0e48ab310b2 0x175431487e3031a 0x1e6c3c5864b0b82 0x26342fc85a50c7e))) (q (q (w 0x17e63278daf1c46 0x101a42bc4ab15e1 0x1f7c1e582f5069a 0x7240e78cbb1632) (w 0x282c1ce839f035a 0x195426d81889567 0x2e143cf8709013e 0x18fc3c989950a5a)) (q (w 0xf546f084071146 0x1fa43e1882f05ea 0x76c0ef81c91416 0x18a43f188511be2) (w 0x17e41cc838d073e 0x23d42234189931a 0x1cdc215868700c2 0x145c28784850e8e)))) (q (q (q (w 0x1cbc47188d70aca 0x287c082879d0ece 0x235e3c9897b0a5a 0x22f43a384291ab1) (w 0x76c3f684ab11ae 0x18fc31487e3114a 0x62447385a50a5a 0x6262fc898d1b5e)) (q (w 0x17e631489771169 0x21420c4c1890c9d 0x27c460948d7959a 0x26340c481e11046) (w 0x2bc610f8cae959b 0x2e1640689f117b9 0x22ec3188bcd1161 0x169431f87930c52))) (q (q (w 0x32bc2b18a0c995f 0x169431f879b0f16 0x12ac6cb4a0d85ca 0x327401086870dce) (w 0x87c2e2845f049e 0xad431883b1103e 0x20a4405828d1a42 0x28344f883a30722)) (q (w 0x1c240f387ef03c2 0xfb43c9897b0dc2 0x2af41b8879f0e36 0xb9431f879b0f16) (w 0x18e445446e78b4a 0x1e2c31488a3199e 0x1c6c37387c90f36 0xb942d2863f0f3e))))) (q (q (q (q (w 0x26341b881e1170a 0x207a506c189159a 0x27c4408863919de 0x1f242968793141a) (w 0x18fc3cf871b0dce 0x7845c282e50b4a 0x193c0c48acd06e2 0x1b9e08284d68313)) (q (w 0x18fc214821f04bd 0x18d44638631126e 0x250c4c68225112a 0x27c46e14a0d8312) (w 0xe646e14abd903a 0x6246e14acd8312 0x14941898936970b 0x27c09a81c30c72))) (q (q (w 0x77441e87f70fa2 0x231c1d783bd03b2 0x28c450187c907da 0xdc4112886b170a) (w 0x2b3446f82e5141a 0x62444a898d127a 0x6263278189157a 0x30a112c5df15e1)) (q (w 0x22403680150972 0x6ac436817b0e7a 0xef607f81a701f6 0x48627081210249) (w 0xc62092cccd0a41 0x22c2290c19b0332 0x2c3c45d4a039c2e 0x2af60368166941b)))) (q (q (q (w 0x1a3a566c1db0ffd 0x103c3cf87090082 0x1063c9897b143e 0x103e25485170ac9) (w 0x2572254c0eb11c1 0x254c4a84af196ae 0x2e1617c8c4c96af 0x32be3d88a210e95)) (q (w 0x2d42666c52d1799 0x18420d4d618c72 0x365e2558a53087e 0x29442f482790ef9) (w 0x1c7c3bf8d970852 0x33042dd86e50dd2 0x1e743978b690956 0x9e631f879b0f16))) (q (q (w 0x222a6d7c35313f9 0x19cc7104ddb9bb6 0x9e22fcc6730bf2 0x25ec207850f19be) (w 0x1d9c25585650f26 0x30b26f3c63f0f3a 0x19046f388291b5e 0xcb459d4daf811a)) (q (w 0x10403089011a22 0x1214270844d0e12 0x1e7c370879d0e5e 0x379e31f879312f6) (w 0x37c60b383531405 0x18a46f881051405 0xc20d890100b2 0x13840898de70256)))))) (q (q (q (q (q (w 0x1c7c3578d970856 0x72428786e50e16 0x1cbc4bd808d081e 0x19a457881530fde) (w 0x1d9c2558565132a 0x18fc3c984850f3a 0xb7c12946af8626 0x385e34286a500c2)) (q (w 0x385c36289a903d5 0x1fbc50f832d0782 0x1646f849a9835e 0x106c31489011396) (w 0x1c84355812b0006 0x2340f586c50d86 0xe0d7811302a6 0x10542e081f90b05))) (q (q (w 0x19c57c860f04aa 0x26a452741af85ce 0x1e4c4bd879f0dc2 0xf0c09085c68d57) (w 0xc644e58df08243 0x1ab436286a506c6 0x184355812103d6 0xb7c124824700b2)) (q (w 0x182430789010bc6 0x1a64092846f08d6 0x10ac18987ef0f3e 0x1214270811309be) (w 0x2bc43b384ab0aca 0x1e6c3c581530cd2 0x2344ca879d0e5e 0x18fc3c9897b0c82)))) (q (q (q (w 0xaf44d480028243 0x484224890f198a 0x137c270842b035e 0x12ac6d783130d5e) (w 0x1e7c3708af10bf2 0x1cbc3c9899512f6 0x18fc3cd878b0f3a 0x6243348ddb02a6)) (q (w 0x18a450640038abe 0x1e142c78a508243 0x482123c7ef1a22 0x62433480030a5a) (w 0xd240b340038abe 0x2294020810516a2 0x148402c8061089a 0x1594223850f0a2e))) (q (q (w 0x1d9c397879f0d32 0x54c3f7863f0f3a 0xcb420c404191c6 0x10ec1288639117a) (w 0x15f40fc84150082 0x238408985ad1a7a 0x338426f896d09c2 0x1e4c4bd879f0dc2)) (q (w 0x1064738b5b0c7e 0x287c0f586870d8d 0x3582090c7ef06e6 0x18412841eb8c82) (w 0x7ac20c832d0242 0x15f40fc84151bca 0x10ac47085ad1a7a 0x10426f896d09c2))))) (q (q (q (q (w 0x19045ad88e70b96 0x1e7c370855f0312 0x1e74397879312f6 0xc6ed81530c7e) (w 0x486340871e8083 0x180c33e896d1581 0x25ec2af81890082 0x106001863f0f26)) (q (w 0x174236821f048d 0x18d4529843f117a 0x7ae47681530852 0x7ac470863111d9) (w 0x376c295852704f2 0x1e4c3b6879d0e5e 0x2343cf87090dc2 0x624320852d16b6))) (q (q (w 0xc02085630abe 0xe31f879b0f16 0x3ac5bf8bed119d 0x14b4411896d1292) (w 0x19045ad8acd0ffe 0xc31f879312f6 0x1062af81890ce6 0x3ac5bf8bed1111)) (q (w 0x76c0aa880d112e 0x25ec26d87e7150a 0x7ae3ce872f0f26 0x365c2158de70a0d) (w 0x143c6c686e50e3e 0xa2c2428313081e 0x76c3fd88050a5a 0x1d9c3978793031a)))) (q (q (q (w 0x91e610863f0f3a 0x2a6c4a7810b01d5 0x136c402882902aa 0x1cbc3c9897b0abe) (w 0x2cbc07541558f3a 0x1342124c7df0ff2 0xc4c1248a89082a 0x12ac3ce872f02aa)) (q (w 0x13f40c4866903d6 0x2a6a0aac55f09b6 0x1a452a84dd1a82 0x91c0aa852d100a) (w 0x234334804103d6 0x1cbc3cf86bb0312 0x136c001863f0f3a 0x2c0c6b040418abe))) (q (q (w 0x2d6c296896d11c2 0x5563f6897b0c82 0x2a6c214810b0951 0x1fb4538815514aa) (w 0x136c00180411116 0x1cbc3c9855f0312 0x226a001c63f0f3a 0x22c2020c88b0ce6)) (q (w 0x36fc57f41558c52 0x624339836e83d7 0x16a444542478abe 0x34f2001c003048e) (w 0x357446a424783f2 0xd8e31889488493 0x3fc6ab85ad1709 0x221442487dd129e)))))))) (q (q (q (q (q (q (q (w 0x225a1e1c5cb1052 0x225a207c4290c62 0xef41d286ed12da 0x18fc3c9897b05f2) (w 0x213407f8d57013e 0x75441681e1101a 0x112600181e90f82 0x112433e840f0e8d)) (q (w 0x18fc1f3855f0312 0x337c092440f8006 0x16b424084e28893 0x12a62148829103e) (w 0x16b424086391061 0x285a26ec849107e 0x2d141ed852185f2 0x1bb41ac886f0fa6))) (q (q (w 0x172c32883a7074a 0x1384089816709ba 0x10a402c84a901fe 0x1124235843f088e) (w 0x23426d86410aca 0x1d9c397897b07ce 0x7a40f081d50f3a 0x2bc400181e70fde)) (q (w 0x26542af81890cca 0x95226ec63f0f26 0x10a421d881f048e 0x20a45ac82d709be) (w 0x2bc44bd879f0dc2 0x91e31f8793132a 0xad42f282db1955 0x21bc4d6883f1aae)))) (q (q (q (w 0x94c12a81f91a7a 0x10ec1e18b5905ae 0x172c3cf86e10852 0x18fc3c9899515e2) (w 0x1e0c25284a1093e 0x1c3412384df01fe 0x25ec26e84a1094a 0x1fbc0f481e103aa)) (q (w 0x172c207800303ce 0x157c0c4866515e2 0x91e31f8793132a 0x25ec26f81e10951) (w 0x14c216bc63f0f26 0xf0c3ee84bf0972 0x2324496888e85b7 0x8a412781f91a7a))) (q (q (w 0x17944d987850dae 0x29341dd83e9029e 0xb5c32e8659138e 0x26543cf86990dc2) (w 0x112c2e581d503ce 0x137c270803f12da 0xb6c31f879312f6 0x25ec123850112da)) (q (w 0x7840ea863f0f26 0x1994207800303d2 0xd8a01fc55f0312 0xfc33e874715ce) (w 0xf9c2af818909b6 0xf2201fc0030c7e 0x31ec13d82991a46 0x1dfc3c2871d0e22))))) (q (q (q (q (w 0xaf4270896d0bd2 0xfac22483ed0896 0x333c2b28d1508de 0x75404686410956) (w 0xb940f387ef03c2 0xf9c301867d0caa 0xfc4a9855f0312 0x1d9c3cd878b081e)) (q (w 0x1b843c9897b0f3a 0xc31f879f0e36 0x134c0858d12807f 0x1f7c2af84db09fa) (w 0xc01f81e703c2 0x30c309857c807f 0x111421f8059082a 0x355c214809f05f2))) (q (q (w 0x1f7451b80ff05b6 0x172c2998829110a 0x14b429284db0cca 0x10fc2148e24829f) (w 0x208c68a827908da 0x1e2c3ce872f101a 0x14ac296863f0f36 0x346c44b42298a4e)) (q (w 0x27c1f186310386 0x213441687c11aae 0x346c4a4424781fe 0x27c1f186310386) (w 0x21e442187d71aae 0xe942da85b684f3 0x17043288631074e 0x3fc12382791a2a)))) (q (q (q (w 0x25ec04686410452 0x14943cd878b0f26 0xfc2b1814f0cfa 0x1cbc0ea81e103d2) (w 0xc1f3863f0f3a 0x344a0a7c55f0312 0x34542e08651074a 0x1f7c40286650ffe)) (q (w 0x14b42b1814f0fce 0x1e2c0f381e1007e 0x157c0c4863f0f36 0x784406403f8006) (w 0x53e01f85a90006 0x63424986291ac5 0x16dc1d283bc8453 0x355c13f809f05f2))) (q (q (w 0x8a441681e90f82 0x199420680031142 0x53c07f855f0312 0x16a401f85950b96) (w 0x53e01f836f007e 0x53c00181e70fcd 0x20ba001c03f0b52 0x282c1ff403f85f6)) (q (w 0xbec4788830829f 0x32ea114c3e71566 0xd5c17d8229183a 0x1e450b814e8453) (w 0x1f5c09a83d3060a 0x2d440e481df1086 0x157c320882310f2 0x305a0a7c35707ce)))))) (q (q (q (q (q (w 0x22943e38db3020a 0x91e12288331346 0x22ec4ed87011011 0x305a13cc8d50fba) (w 0x20443dd8807026a 0xa666a58c1684f7 0x27143398629007d 0x2bcc0018603137a)) (q (w 0x7240f08003138a 0x9d41178a0a807f 0x22c42d782bd98d2 0xc1403c88bb0626) (w 0x20bc42887c31a62 0x32c41ab8629116a 0xfc0ef81c90006 0x22945a58246807f))) (q (q (w 0x77c01f86291346 0xc12281e10392 0x91e4bd8bd2807f 0x35cc43685bf0f41) (w 0x2294407882f02b6 0x272c3f18c3111ae 0x91404686291346 0x18fc3c9803f048e)) (q (w 0x10a44a442d78006 0x351c45a42db8e8e 0x16bc4ee42f99046 0x207c17dc07906aa) (w 0x22ea1b1c7bb101e 0x223c2fa85af0902 0x351c428882f0f86 0x272c3a3842906c6)))) (q (q (q (w 0x91c16b81e90c52 0x1e4c001808d007e 0x18a4501403f8c7e 0x18fc3c9897b12da) (w 0x91e01f8003138a 0x239c1148635029d 0x280a0a7c8cf137a 0x32c469882790626)) (q (w 0x308a114c003011a 0x8a445e88a5020a 0x7240ef814f0c52 0x136c0c6824703c2) (w 0x1f4a0a7c03f0006 0x18e416d42298532 0x91c01f863f119e 0xc4c31c881e848f))) (q (q (w 0x9e640886351052 0x54216bcd591179 0x59c16dc23501a2 0x232403c85af0b26) (w 0x21bc1e543bd8f8a 0x1f4c182808707fe 0x6b40e983bd0c72 0x20c414c87c4877b)) (q (w 0x18e412e883e8533 0x16bc119859284bb 0xef412e88311192 0x69c12486590bba) (w 0xb5c5f5839f0356 0x3fc3a384250852 0x136c4df824704f2 0xfc0a78995048a))))) (q (q (q (q (w 0x91e001863f0f26 0x40c07982310035 0x201c3dd827b0be6 0x914408880b13ea) (w 0xbc41678a168493 0x1e46ab8d4b0b26 0x1f142d782330bea 0x3fc42a88311192)) (q (w 0x18e4114883e8467 0x10942148233069e 0x7a412480ff0e8e 0xfc0a7824703aa) (w 0x18fc001855f09b6 0xffc1d78b3a807f 0x8a64fe8812829f 0x308a119c6731319))) (q (q (w 0x91e46788b513be 0x16bc03c83050579 0x8f6091823c8493 0x9766588d311175) (w 0x9e62dc85bb1131 0x229215ecb4d0cc5 0xb5e12289a3195a 0x34a21a7c3550649)) (q (w 0x20ac1228833139e 0xd544fe8806877b 0xef61de882f03c2 0x1ac34e8d070d09) (w 0x117c21f84450046 0x22c2011c7ef0852 0x351c42887c30bea 0x25ec397802306c6)))) (q (q (q (w 0x272c31f87930f3a 0xb5c1de81e103d2 0x914046862904ba 0x14bc29681530006) (w 0x20a2035c03f0ac6 0xd544fe82d783c2 0x18a412e88bb11da 0x14bc296800300d6)) (q (w 0x23fc14c406b807e 0x7a44e5827b13fa 0x27cc12e89c103c2 0x914046806b0c52) (w 0xfc297852d0006 0x76c5f58806807f 0x1d72035c7e11066 0xc143dd425d823e))) (q (q (w 0xf643348beb080a 0x2294085898a8533 0x1f8c03582991026 0x357c0ed81cf03ca) (w 0xfc00186410c52 0x1994702406b8caa 0x1f7c08581688533 0x18a40f381e10fd2)) (q (w 0x1ae01f800300d6 0x53a0b4c673159d 0x270c4fe8e1f060a 0x1e4c31487e90732) (w 0x1fb400182450c7e 0xfc03588050a5a 0x18fc4da8792829f 0x8641314363829e))))))) (q (q (q (q (q (q (w 0xebc037842d0132 0x351464387550666 0x1f741cf886d060a 0x14cc44288ed1052) (w 0x1e7c38483630a5a 0x47c0ed81e50c7e 0xc2af84db029e 0x16bc240414f80d6)) (q (w 0x197c26f85890ff2 0x201429683b9149e 0x26544bd806b0006 0xfc0a7863f0f26) (w 0x1faa035c14f03ce 0x53e035803f0c6a 0x25f2131c0f90f01 0x350c4ee841500b2))) (q (q (w 0x1fa41a3820d0b66 0x1ac3f580030c52 0x1fe2199c03f0ffe 0x1fac19983638c72) (w 0xd8a199c03f00d6 0x53c40283330626 0x53e035803f0fd6 0x98a199c03f1a25)) (q (w 0xd1c6758d771a3e 0x20143f083e10666 0x19040a7852d0a5e 0x1ac01f87eb0006) (w 0x98e1a389fc829f 0xfc075845b02a9 0x14b40358cf68667 0xf6c68f43338666)))) (q (q (q (w 0x1e4c67788c886c7 0xd445a8863f01d6 0x10b44d283ff0c9e 0xc1446a87690a5a) (w 0x1f145f58d4510da 0x22f44088b191062 0xfc001864110aa 0x73c0ed81e700d6)) (q (w 0x2e3a01fc14f03ca 0x306c53888070f4e 0xfc19987d504c6 0x53c0f381db039e) (w 0x1ae2ce803f8006 0x19944d7414f82aa 0xe6433989d88667 0x14b41b9883e877b))) (q (q (w 0x2384437894f02d2 0xdce574879282d3 0x28f21e1c5a311cd 0x32142d188e710f2) (w 0xf86642803e8793 0xd544888d2f13b9 0x16542d183eb8ffe 0xccc0358168881f)) (q (w 0x2322035c003029e 0x1ae01f806b0b3a 0x19cc1ab8a070811 0x3ac2ca8af3060e) (w 0x1ac001803f138a 0x54c4e2805a82d3 0x16e001806b02d2 0x1ae00189c5029d))))) (q (q (q (q (w 0x336c2128caf138d 0x14b463f82870bda 0x34e431488bb101e 0xc31885cb137a) (w 0x784301803f0b2a 0x2714035805b153e 0x53e1f0805b8006 0x21e43eb82491085)) (q (w 0x7240ef85a306ae 0x9262d1882282d3 0x59c63482db04e9 0x24c03c83051402) (w 0x6ac0d386510baa 0x5a412480ff073e 0x3ac69c83c306ae 0x136c0a783c91bfe))) (q (q (w 0x16c01f85950006 0x18a42d182f8829f 0x53c0f0824901fe 0x5a6001803f00b6) (w 0x5a40758dff081d 0x16c0a781e7190a 0xe01f85950006 0x253a01fc6fb0af9)) (q (w 0x1674458405b8b3a 0xc31c806a829f 0xe001863907c2 0x231c67f830f1a55) (w 0x24dc0c488950166 0x10a452c406b8006 0x172c5de806a82d3 0x106c1718c7480d7)))) (q (q (q (w 0x1cdc3a187230966 0x110c22284650dd2 0x370a16dc5370a6a 0x376430e42f98006) (w 0xafc16584150af2 0xf6c518834309ae 0x1b4c53083230b96 0x21ac1a481051832)) (q (w 0x1cbc3c989951a56 0x62467f863f0f3a 0x42c6ea42cb8006 0x1a4221841509b2) (w 0x20f416587f709fa 0x1e4c3ce8c950e5e 0x225426d863f0852 0xc0c48cff1a56))) (q (q (w 0x1a3470642cb85f2 0x24dc05982ca8667 0x1ae5df806b0006 0x342a165c2db12d9) (w 0x2ffc3c842db99fa 0xd1408680f919d2 0xb6c4638d7507a6 0x149429c883d05f2)) (q (w 0x147c46f83130bbe 0x10a444a81890c82 0x1840f742db8006 0x327412783b50762) (w 0xf0e10f8d050b8a 0xc49d84291655 0x195431f87930eda 0x24f416d83e70cfa)))))) (q (q (q (q (q (w 0xc49b8189112a 0x304216dc06b06de 0x10ee45083e18bbe 0x99a224c3d71879) (w 0x18fc3c982678bbe 0x11246168c8d0897 0xea4599445b86de 0x2d4c66585d51966)) (q (w 0xc4c29285708903 0x128627b848111da 0x1fb4329844b1381 0x116c250c8e70942) (w 0xb6c035815506de 0x112c473445b97ba 0x129633a851f11c2 0x1ac1b7800308b6))) (q (q (w 0x20d416d445b85b6 0x1284470445b88b6 0x1ac1b7845b1116 0xdbc00184a505b6) (w 0x255a22dc2db00d6 0x210a250cb530baa 0x12844b28c950e9e 0x1a9a250c4f707ce)) (q (w 0x1e2c3c984a109ee 0x2f74689863f0f36 0x46c5fa44a186de 0x10ec6228d5a8237) (w 0x10a43c9876d1136 0x18d41658964894b 0x10a404688b5119e 0x8840ff86168597)))) (q (q (q (w 0x112c5518255123a 0x2d7c23282cb05ca 0x2da4329806902d2 0x10a460484a516ae) (w 0x1e7c3708003011a 0x1e74397879312f6 0x128431f879b0f16 0x1ac1b782db08b6)) (q (w 0x12a658d87e68943 0x1f82259cb1b0ffd 0xebc0e386630a9e 0xdc430583ed0bba) (w 0x20145a989c90b82 0x1c6c4f88b1b0fbe 0xb943cd878b0f3e 0x137e24f857289bb))) (q (q (w 0x177c1898c4f0a4a 0x1e2c25484b309ba 0x186a254c63f0f36 0x177c7018255198a) (w 0x208c69082e50946 0x5a45af846503b2 0x12945b4865300d2 0x2654397878b0952)) (q (w 0x1e4c3ce879b0dc2 0x1904214863f0f3e 0x1ac1b784a113e2 0x226a250c45b05b6) (w 0x28b221dc76d0876 0x129668a843f0b82 0x129c11080270c2d 0x5a45af8aa304aa))))) (q (q (q (q (w 0x12a62148c0900d2 0x127c4b685250add 0x12a440284f7094a 0x10a4046896505ca) (w 0x1e4c4bd879f0dc2 0x1e6c3c5879d0e5e 0x366a252cb690c7e 0x13dc60981050692)) (q (w 0x12ce46788430ffe 0xb2c0ec8b6d1045 0x12cc0348169082a 0x25ec3cf86e10006) (w 0x2da45ab879d0e5e 0x10ec2528ca7192a 0x199c3c9879b0f16 0x7b2165c36f0c7e))) (q (q (w 0x146c06380c9033a 0x1d6414d829d0256 0x1c2c3be86b10d92 0x313c2348221089a) (w 0x312c5fa8591198a 0x12142ef8e030952 0x325465382cb05ca 0x10ec5ab8b69094a)) (q (w 0x1db44ca872f0f16 0x1e6c37086c112f6 0x18fc3cf87930f3a 0xc04686410852) (w 0x16d4250866706de 0x31e22d82db00d6 0x7342b9854f107d 0x13dc68a87f9093e)))) (q (q (q (w 0x2d4c33386a70b82 0x2c6c06381548193 0x4ae16d80c70ff2 0x67668a8bc31511) (w 0xeec1a18cc710fd 0x5ca14dc3af0766 0xdec18b8159022e 0x309c464829b07da)) (q (w 0xf9c1af88b103f6 0xb9455f894511f6 0x45e44b806902a6 0x45c5ba81d9103d) (w 0x8640fc819d094e 0x1a40f88aa304aa 0x1e2c064894f0256 0x1aec370897b0e5e))) (q (q (w 0x1e6c3cb871b0e12 0x18fc3cf87930f3a 0x31c44b894905ca 0xdbc2da82db08b6) (w 0x1fb2035c06b0006 0x32622480c78902 0x214208bc9db1009 0x49c5cd412b96ba)) (q (w 0xee44728c4482e7 0x26543cf8709023e 0x3e4188419d8f26 0x347c674879113fe) (w 0xa6e435834719d6 0x21ac14d83df1b05 0xa760ec88228537 0xb2e46788b504c6))))))))) (q (q (q (q (q (q (q (q (w 0x31c16dc3d70ded 0xea437d84d8818f 0x175c33384f71966 0x540ae431796a6) (w 0x32cc1d480f30206 0x175433384f7062e 0x16420aecb530bae 0x263218bcbf5065a)) (q (w 0x352470e435f99fe 0xc5a1d4c87911ce 0xea42ef83178eda 0xc035835f0852) (w 0xd3a1afc97b0656 0x22bc106834f820a 0xc03586290fee 0x31c08b8c6a8753))) (q (q (w 0x2efc001808d0a3e 0x31c1af8c6c818f 0xd7e2ce86290752 0x21e445a8db911cd) (w 0xd7c22a865a8767 0x31c5df83b30bbe 0x1ac2ce86290752 0x363c4f588a486bf)) (q (w 0xd7c29286d510ba 0x31c32a83b30626 0x13dc5df8629048a 0x134a063c06b0752) (w 0x5aa1afc4f7022e 0x262445a89df06aa 0x26541dc875d0226 0xece31f879312f6)))) (q (q (q (w 0xd7c1d9844b048d 0x13dc06383e702ba 0x2efc2ce8629011a 0x1822063c06b0752) (w 0x153c33185dd09be 0x1e2c0e387e107c6 0x35ac3ff8c250f36 0x1c3c5a986670b82)) (q (w 0x1f940018641100a 0x1e4c13382478fd2 0x20d43f687ff0c7e 0xea45df80c70fd2) (w 0x35ea063c59d0c52 0x1aec34a8c490432 0x35431f879f0852 0xd446868601185e))) (q (q (w 0x22bc106884b0732 0x21ac32088df0c52 0x10a4569435f8006 0xc31a88c70753) (w 0x20f414d88c68767 0x250c0f8819d0537 0x18fc31488af0766 0xd7e2ce800306be)) (q (w 0x2efc16d88351175 0x18d41d488bc8767 0xc28f83b311da 0x1ac063862906be) (w 0xc4c6798b128767 0x4ac41a88b51146 0xe8c5c688328257 0x34ec1a3853901f2))))) (q (q (q (q (w 0x22f41898c2319d6 0x4ac42c88e7114a 0xd7c5df842915a6 0x1ac06383b30c52) (w 0x31c1af8bbf190a 0x25ec12e412b80d6 0x98c45988d484bb 0x97448e81d91a42)) (q (w 0x97631f87930006 0x9740ce82670595 0x2efc31f87930c52 0x31c095806b06be) (w 0x31c1af8bbf190a 0x2c6c45840c780d6 0x31c49b87f90c52 0xd8c3bd412b8006))) (q (q (w 0xc4467180f9040a 0x33ac1a38d851462 0x21bc089811f1192 0x24dc41a8154833b) (w 0x1dba0aac003018e 0x199c31488b103b2 0xc49b8641129e 0x4ac063815511c2)) (q (w 0x98c60f88c8840b 0x22c40ce81d9103e 0x8140f8883f0c52 0x238431f879f0e12) (w 0x31c035812b02aa 0x1ac5df8c8480d7 0x1ae00180c7126e 0x28c2095c2e71041)))) (q (q (q (w 0x32220aac649189a 0x18c4450419d8772 0x27f40ec8156840b 0x201433384dc82af) (w 0x348212ec7e70ffe 0x9741028d6903b2 0x18fc3cf86bb00d6 0x9760ec880c840b)) (q (w 0x2d7442c42638216 0xc4631c88548597 0xd7e138831b04e9 0xc9a1b1c1d91051) (w 0x2a5a1d9c6510af6 0xbe446f84db161e 0x35a45da43d78006 0x1fdc612879f0d76))) (q (q (w 0x24f41eb80d5020a 0x22540c4806b19fe 0x2ea1ebc00305f2 0x55404f849f1586) (w 0xb8c3e886511462 0x55644a886b05aa 0xcce10d80610665 0x554127825507da)) (q (w 0x7e420a86a91a12 0x15fc2be883d1a1e 0x172c65b83b91972 0x23dc0358d2b0b5a) (w 0x1c6c17c81891272 0x25ec3cf86e10e12 0x18fc3ce872f0f26 0x63400188950b52)))))) (q (q (q (q (q (w 0x10ee318867c82ab 0xf9c0c4806b02aa 0xc3440e415587ae 0xf9c0aa843b0006) (w 0x62417c8bb507ae 0x9520aac00300d6 0x16a43e4824f0666 0x237c51e8dc28313)) (q (w 0xc36001886b00d6 0x24444ee80710f21 0x67414d433386aa 0x1e4c318894303e2) (w 0x168c19987f70c7e 0xc3417c89c5127a 0xc0aa85af1bfe 0x2ee4064415580d6))) (q (q (w 0x1ebc075805302a6 0x3862064c06b0006 0x25ec39784e10a4a 0x47c31f87930f3a) (w 0xe6444587ed0b52 0x5540648b1b0c9e 0x1a1c231873683e3 0x94416a821d176e)) (q (w 0x27c19281f904aa 0xcac0c283a31462 0x63c3e38e0f0646 0x35c06e88330332) (w 0x35a40e281d71b7a 0x1e5c35d86e10e5e 0x18fc605879f0f3a 0xd741b788e700d2)))) (q (q (q (w 0x147c44588e30fda 0x6340f886750ce2 0x5540648b1b0006 0xd7411441f18656) (w 0x7c43ea864f0cea 0xcac0aa80c91636 0x16a45a48d6883e3 0x35441a888b0fda)) (q (w 0x5540648b1b03e2 0x35435d8d6883e3 0x216431f8b550f3e 0x7d4206884d0fca) (w 0x5540648b1b03e2 0x87631c88bc83e3 0x7c4035864f0732 0x160a064c1550192))) (q (q (w 0x19d410e42298842 0x7c403581550192 0x3ac0ae80528193 0x1f9a0aec06b0006) (w 0xcac1ae89fd04ba 0x3241f3815d1636 0xb943e441f182aa 0x1f2210ec2470ffe)) (q (w 0x8740ab81d91516 0x18fc3cf871b03e2 0xd744fe831506de 0x5740358b1b0656) (w 0x2efc0aa80c907ce 0xc8c0abc15506e2 0x57458d832b06ba 0x7c60aa80c907ce))))) (q (q (q (q (w 0xf9c0ae8b1b0a0d 0x876064806b02aa 0xe94123c1d91021 0x87431c83e702ba) (w 0x55406481f100d6 0x8a610a8228843b 0x1aa12ec50700d5 0xb946db429b9bf2)) (q (w 0xa6c12e806904aa 0x7e431f879f0dc2 0x874453832706de 0xf9c0ae8b1b03e2) (w 0x7c603581550192 0xc8210ec2630fcd 0xf4172818903f2 0x2d5c3c087df0ffe))) (q (q (w 0x1e2c687821d1ad2 0x1c6c38486bb0dc2 0x18fc1dc879f0f36 0x55c453836f040a) (w 0x2c6c195818506ba 0x42c08680f901aa 0x3241f3815d03e2 0x764271415782aa)) (q (w 0x574085806b0a0e 0x2c6c0f8815707ce 0x55406483e702ba 0x57433482da8193) (w 0x2efc035800300a6 0x1e46e8400382aa 0x2b5c57a84c5071a 0x1646b640538aee)))) (q (q (q (w 0x27c1af80c102af 0x1aa40eb87c705e2 0xe943ea8a310072 0x32dc41984150722) (w 0x1e4c3ce897b0e5e 0x308c1d988bd184a 0x20d469f85af1a72 0x7ac138415d8596)) (q (w 0x75c62487c700b2 0x1e6c41986bb0f16 0x148c61283c70f3e 0x1aa411a8639117a) (w 0x3e408587411026 0x18c4476815d01aa 0x161c47383c90fda 0x34e46ff8bbf048a))) (q (q (w 0x15fc2e088351a7e 0xc58d85af041a 0x57603581550192 0x27c1af8157176d) (w 0x7741f687b905aa 0x1e743f0871b0e5e 0x18fc1dc84930f3e 0xdc420788050fbe)) (q (w 0x7641244157874a 0xd8c0ce87930c7e 0xe9469f841502ae 0x16bc69c83910072) (w 0x55e12387ea8073 0xe61d28a310072 0x2c6c6d68c230766 0x5545df863102ba))))))) (q (q (q (q (q (q (w 0x37fc001820d1a7e 0x62603580c90b5e 0x9c201cc6390071 0x77416a87b900de) (w 0x18fc3cf871b07da 0xdfc1ba848e83d7 0x1c243c58d8b03d6 0x18fc1dc879f0f36)) (q (w 0x103c1f581170fbe 0xc54122808d0ff6 0x148c14e4117841a 0x161c08b83630772) (w 0x8d406a85af048a 0x104401c8d3b02ae 0x18c40c480f90216 0x36b469f8dff177e))) (q (q (w 0x16bc106857f0b82 0x55406480031636 0x1cca01cc15d00d6 0x168c31f8793033a) (w 0xe44de87e50622 0x3240018b1b02ba 0x23a2001c06b02aa 0x1a8c37740398ce6)) (q (w 0x2544255827880d7 0x232c31d892a8193 0x55637d8cbe822f 0x265a0abc21b15c5) (w 0x169c667415d8a9a 0x7ae181828c8313 0x2b1458883890601 0xc46e41f195fa)))) (q (q (q (w 0x279c5ef420591b6 0x9264f88bde843b 0x247a12ecbbf123d 0x22b2131c5a3131a) (w 0xc27882798c52 0x9262b889f10492 0x2f7a14dc34b13fd 0x13ea13cc2790006)) (q (w 0x1fd214ec5710006 0x81414e881b03b2 0x9e61248279106a 0x76410ec21d11b5) (w 0x9e427887f31032 0x872124c5710492 0x8762b8824909ee 0xf0c13cc6311231))) (q (q (w 0x1c2412e891b05ca 0x8c13c429d8dc2 0xa745df84c5015e 0x1e7c0a9845308b2) (w 0x1e74397879312f6 0x13d448a821d0c7e 0x127c2b884f704c6 0x247a14ec2490ae6)) (q (w 0x2dc42e085dd0c12 0xa74455864b057a 0x18fc3cd878b10c6 0x127c2b884f704c6) (w 0x25a14ec2490ae6 0x192c2e08d1505f6 0x99c26289190e2e 0x157c22984590c06))))) (q (q (q (q (w 0x1e2c3c984f5122a 0x13dc492849f0f36 0x18fc2b9829d04ba 0x92427b8263043a) (w 0x1d7413c40978ae2 0x20e42498127124a 0x18fc3c9897b012e 0x13d427b891504c6)) (q (w 0x25e10e85710492 0x2f7c4f881c71031 0x193c5858a3084bb 0x20e45ef81350692) (w 0x87404b88c304ba 0x15c412484f710c6 0x87616783e4812f 0x2ada124c5d3188d))) (q (q (w 0x22b212ec09f1206 0x24c2131c8ab011a 0xa764f388ad0c52 0xaf6001862904c5) (w 0xa7633a863b0539 0xb2e001808d0e7d 0x1caa16dc08d1241 0x101c3ec896105aa)) (q (w 0x1a41e588d915a2 0x19d443e894b12d2 0xbee5418bfc85f3 0x211424f84c504ba) (w 0xc4c2928ddd0ae6 0x263403485a112c2 0xfbc43e894b12d2 0x18d4229845905f2)))) (q (q (q (w 0x3ac327839d071a 0xa7433a89e702a6 0x21f4478889c84bb 0x97612e82f98cea) (w 0x20044908bbf06cd 0x23412e830d8cea 0x279c14e82bd053a 0x22da12ec6750c76)) (q (w 0xb6a15ec8ab0006 0x37f215ec2bd0c52 0xbea16dcb4f068a 0x15cc422849f0922) (w 0xc4c03485251bba 0x34044a5896112d2 0x2cd41e58635061a 0x2634327864b073a))) (q (q (w 0xaf40018c4305f2 0x23c412e82db01d6 0xc43e42bd8cea 0x24c215ec2bd10c6) (w 0xaf414e42db8c76 0xaf6313890a853b 0x24c217cc6271001 0xa7417dc08d0c4e)) (q (w 0x15242b9429d8c76 0xcce3cc88668623 0xd7e433808d10c5 0x3784586813d0ab9) (w 0x15dc26281871416 0x97433a857110ee 0xd3446c80cb0c6a 0x23461a4187853a)))))) (q (q (q (q (q (w 0x340c131425d96ee 0x100c1cc82630c5e 0x61c27a82a507a2 0x19d406588f111b2) (w 0xd7a065c29d069a 0xcca065c0cb0f32 0x13dc18681870006 0xa740a980cb098e)) (q (w 0x61e31388d08197 0x642308411197d 0x12f46648c35002a 0x2efc57a84c4853b) (w 0x21dc29f829d0d72 0x19d46fd8cd90ae2 0xa9633a89e709ea 0x15c2186c6290f41))) (q (q (w 0x189c5ef43338a7e 0xd8e2cc84b086bf 0x26921b3c62d12cd 0xe3453d4391873a) (w 0xe8e10a8a78873b 0xcba1d9c10b17e1 0x18cc3aa42b7856e 0xf0e3128752865f)) (q (w 0x230a1e4c6270e7d 0x8121ebc8c5011a 0x12bc0d743eb8c4e 0x25e2a18096835f) (w 0x245a206c07b02cd 0xc8a207c08d0006 0x98a21dc35114b6 0x2142131c8ad0006)))) (q (q (q (w 0x7d431286291782 0x172c69e4449850a 0x115631288808897 0x11a6433845b8596) (w 0x116a240c9b10a75 0x21f400680170026 0xd3e0fa834e88b7 0x1cfc314881510a1)) (q (w 0x4c00680170ebe 0x1f9443e845b0c4e 0x26241be8bf488b7 0xe6446b437d932a) (w 0x79c22d448f90a2 0x128631b875e8927 0x7d40098b8f0649 0x12a6312890a894b))) (q (q (w 0x1cfc249844910b1 0x11260098017001a 0x18a44288397174d 0x7d439f84491b56) (w 0x5c006849310b2 0xbaa224c6270026 0x112443e406b80d6 0x115622a887c8893)) (q (w 0xaf2249c3c10cb5 0x12c6009800d002e 0xd4c24744b390c6 0x76422d448f90a2) (w 0x5c009801b09bb 0xb2c25044df801a 0x4c00b800d1216 0x138e19986d08943))))) (q (q (q (q (w 0xc9c08884f1197e 0x137c42c8ab9091e 0x1124435828503ea 0xb2c3af8641062a) (w 0x4c00b800d1216 0x19d426e87408223 0x6c224886b0222 0x115400680170026)) (q (w 0x7d41a98c188223 0x21ac1d984b283eb 0x242c23481110892 0xc340098017001a) (w 0x5c00680131216 0xa160a486888223 0xc3627a81371409 0x2624224c6370ef5))) (q (q (w 0x12ce254875288d3 0x13cc26ec2bd0e7d 0x1406677877a89bf 0x18fa283c7030661) (w 0x242c31b877b0b2e 0x1e4c4ca84688a37 0x18cc3aa83b90a36 0x334427883c88a37)) (q (w 0x146c31d87688a3f 0x148e65f873e8a37 0x4f450483c70ed1 0x165c678413d89b6) (w 0x149431b890b0ef6 0x149c26f84ee8a4f 0x4f60888413027a 0x1bc412281e505d5)))) (q (q (q (w 0xa542be86a50b6a 0x12ac66786090b82 0x444208873b0c06 0x18fc3cd878b0bbe) (w 0x137e485877b0b2e 0x18ec3b483c1078a 0x146c09e87810c6e 0x111403282ea8a4f)) (q (w 0x1a9424186f116be 0x26e42378295077e 0x177c1e283c10c12 0x1e6c3c5879d0e5e) (w 0x11be28185970c7e 0x11bc25384a30901 0x147a237c3c70a06 0x114422e84570a4e))) (q (q (w 0x162a240c90b0222 0x10e626681590872 0x3843d089e51acd 0x117421c80d501ca) (w 0x1db4291845108ae 0x11bc39e86bb0e8a 0x1e7c3ca879319a2 0x1cec61284df044a)) (q (w 0x2ccc26d84110816 0x114422e84570a36 0x4f43c083c50782 0x1dec2ef890b0b2e) (w 0x1da41e388370c6e 0x120427781130c76 0x38629281110826 0x1e4c07086370a01)))))))) (q (q (q (q (q (w 0x18dc3bd85970c7e 0x13c426a40e19216 0x4f642f865c81cb 0x1122070c0e108d1) (w 0x382112c90b0b2e 0x242c31f8793132a 0x68a070c32f044a 0xa9c55d4225810e)) (q (w 0x1362153c2af0b06 0xb2c1e142af89ee 0x3845bb890b0597 0x44422e845708a2) (w 0xcbe2a680a681c3 0x2341e1c62b12cd 0x2582209c9210817 0x8c413644398b4e))) (q (q (w 0x199c2b84449868e 0x11be312880288d3 0x2ea240c0fd02cd 0x105a241c0c50922) (w 0x10a4536441785ca 0x18dc02d44cd843e 0x22841068c2c80b7 0x18fc26fc5a909ab)) (q (w 0x269464b450192d2 0x1b8442488ed04aa 0x14043cf81c503b2 0x16c03481f9110a) (w 0xc7418f88a11052 0x249410682130216 0x25a44028c2d12d2 0x16c31489da80b7)))) (q (q (q (w 0x249437e805b92d2 0x146e312896a8a07 0x147e492805b09a5 0x25a2291c0691701) (w 0x79c5ad45278a36 0x15ec20a89010c96 0x201428f84f11286 0x149c32089250a06)) (q (w 0x147c03484d48a3f 0x137c4b48503100a 0x25a4280879d0e5e 0x16e492805b09ae) (w 0x146a26ac5a914e9 0x249402d89350006 0xaa4354405b92d2 0x6941d581aa8553))) (q (q (w 0x106e232841a8757 0x320a26fc5510df5 0x3fc15745018842 0x285c15f8ad8855f) (w 0x134a281c0991432 0x33c285451b81f2 0x1d5a28fc4d30a7e 0x147c08745278a92)) (q (w 0x43e27884d3181a 0x347228fc41d09b1 0x1e82295c4bd096e 0x2622298c13b0262) (w 0x19dc4c64533932a 0x158e31288b88a77 0x1596128832d0cb9 0x196a26fc55509bd))))) (q (q (q (q (w 0x5ec68e458997ca 0x98e13185628b2f 0x16de17b8a0b13b1 0x53a2dcc1790345) (w 0x17345ec414f8c6e 0x78445745bf8df6 0x158c6338bbf101e 0x229411985628bcb)) (q (w 0x155468e45e58bca 0x5043d045e98aa2 0x16de33985b68be7 0x17d617a809f1bc5) (w 0xa7a2fcc6730e69 0xa7e0de81c302f2 0x252307c06d15fd 0x40c58a42ad855a))) (q (q (w 0x186e31b88b08c2f 0x14c408184f31421 0x22bc0e4882e8a63 0x319c407853f0bd2) (w 0x13cc26886fb083a 0x162c2f288a88c3b 0x33f431b88b1029e 0x18742f2c4ef084a)) (q (w 0x22ec0a7853109e6 0x179445d461d8c66 0x13cc298814f0c66 0x20bc1e38cbc8a63) (w 0x228c29885250aaa 0x22ec0a7861d0c76 0x1afa298c8b70c66 0x51c2f945e58212)))) (q (q (q (w 0x187633b8dcc8be7 0x10bc329ca371a39 0x20bc2f4814709de 0x284c26985e5039e) (w 0x203a34ec5310fd2 0x1fa434e86a783b6 0x151468e469d8a62 0x7143f446a98a7e)) (q (w 0x14ac38946ab8a62 0x14c43f481d70f86 0x1a7445786ab105e 0x22bc298818d021e) (w 0x2eb4277410f8d3a 0x20bc1e389888a57 0x13bc2608147116a 0x10fc03284250f86))) (q (w 0x1e744ca872f088e 0x15bc24f863f0f26 0x134445888a3082a 0x203c2f286370c76) (w 0x1a7445786a9021e 0x22dc0a784d31426 0x87c5310fd2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,262470492037476321796196261893),(1,139102516093015),(2,833250051756654632),(3,13958232730964579545593444893926244356),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(15,25388475337673277540737030),(17,56831149707677812535844767440579002384),(18,10920940892388331790341),(20,92914571714612),(27,127557577244821),(28,1157564208629350464),(31,1062977070039736526),(32,9482765956958927716392),(38,8191223664071712956569),(39,117661570228367),(40,1652879341253935148),(41,191585055279281646443387337343333506580519781464875161),(42,999917878961823879),(45,139649050722388),(49,1860056471602651158),(53,262462633281657466569179332624),(70,16979255381),(75,77380587521267887567216724),(83,8191286701271551254663),(84,8301967182757513912470),(85,68010157743384189075587206),(89,8486511172590022500448),(91,14094348370055435001918),(99,9335088446317437706327),(100,1657456611449176161),(101,139103321989303),(108,12101573063096387575833),(109,15089945617330784911409),(112,80273342496881),(113,1589840493960421398),(114,1013428127954141332),(116,1396163716931985415),(117,1139537711398584407),(118,869298644079050780),(119,999886538988003475),(125,846763051877277829),(135,7969961830872479948852),(136,163),(138,1396149973036507155),(139,7181353014),(141,1860034479557697561),(142,14647012062339038109700),(144,1463706163987136516),(146,2515281262251981731506388558430236),(149,89464680084040120937947153),(158,572008833883758614),(159,9297983259302731743356),(167,968372884052189236),(170,1013429777355940046),(171,2150098843603716459575852614696964),(173,7121204408210355814535),(174,1013428677306998929),(180,99135754595085518851350553),(185,15237582609869884022815),(194,1491011),(195,12214509622),(196,13577312605487772336169),(197,981886983952621719),(206,15237582609869884022809),(215,111233277801785856627122193),(217,7047503000308706107540),(245,8892168410377152118929),(247,421967749017621098016838501415330152333316),(248,77380144655275690485366943),(249,170982581846078),(250,959372835650035865),(256,977398225181523992),(257,6004316231097827095129925926305796),(258,9335016377178527531072),(264,828761848849604741),(267,810742502202318980),(270,9372022455321329352886),(273,13208337187765825708079),(274,6936754980772325261457),(275,10847144907794660253702),(276,129756667748485),(281,16980517057),(286,14647106643980540108804),(287,1035927981531660455),(288,1035923583082487942),(289,1035927981732978822),(291,819740898450915353),(292,1153060609002578093),(294,76473081297118850762317849),(299,4685968444013859758102),(302,9335034403677772824780),(303,1697914241036107814),(305,117659824758836),(307,15237582624166152822871),(309,85769960235025),(316,140201960456276),(317,3732381837958938151758736755228688),(318,1806001728584532012),(321,16980517052),(322,549710363957796167558068674705),(324,12987079838376689066064),(325,12987079847173117673559),(326,102266259734690),(331,17113743414),(332,77078356138423473780547741),(333,7121298996998146695318),(334,68010121102127861117100116),(335,67101913879195372605325454),(338,1139534415212847257),(339,107763750641812),(340,108312969576589),(341,1135039063063625924),(342,918838238302544004),(343,1013427027301343385),(347,1396149973036703791),(348,1720444882952527919),(349,13503521126143398363185),(350,80273342496853),(353,68009752131199995640766599),(354,1144046262788145329),(357,657599221734514775),(363,1144000075715584065),(365,12281905238),(368,761192459464155256),(374,277330607695589446404865884176),(377,1697904892435685401),(380,10201243672),(381,16980295765),(384,1085473625552068770),(390,1013428126947205273),(391,38387859353261304466300969),(392,1153045214095081631),(393,572019281996005463),(395,1022571721747150195295640870967),(407,8301967165713808564359),(409,1153045214363582679),(416,1400689310483095607),(423,959366237774962841),(431,14228553849),(433,12101573075742046683204),(434,986392784616775839),(435,16912416821),(439,131952670613609),(441,1697904892637011999),(444,59848063818106017361830023),(446,8377090783557078043452415968731206),(450,307041168638452088749129302044),(451,307041168527758110209454997532),(453,869298643609600157),(456,9334921801041160978591),(457,1139514621251829917),(462,9334921800491270922387),(465,127557644492933),(468,4464580496829645774873),(469,76169410996188443938291852),(473,1013428127954018461),(478,139104395731125),(479,144295676237479092629783422816950273032236),(481,16912416853),(484,954843394345042041),(485,869299743725289634),(487,1148524020670759074),(491,1139528367697477686),(493,860288145685758111),(494,1148522919883980959),(496,13208440776058102145111),(501,1139528366354800704),(504,309519165997544756919495245870),(509,1477295590098141252),(517,8053776469),(518,455612714986823063460968972420),(519,1139533859148005463),(520,887298196832829572),(521,14228062295),(523,89464680079549715785760804),(524,933476915841682148304714448951),(525,1459212464192790532),(529,116561924366468),(534,6383334645262242160775),(537,126458200178887),(538,72241841050086835198615702),(539,126457663250575),(540,131949449257001),(541,7121258459653295325332),(548,55315034761450421757214855),(549,139104396042404),(550,15053020595190753755202),(552,923326993851793540),(554,2064547),(555,932334193106534532),(557,1335320),(558,986377388634980484),(559,1540287703248461831),(560,119860593524899),(564,1148557008301703384),(567,138548666638360),(568,129661279064764051601522700),(576,6789217056979600720008),(577,932341889620869256),(578,1860056472676393039),(580,14130714927699797540944),(583,1139516819536814132),(585,1720444884026351671),(592,16980435107),(594,959367887847710748),(596,80273342496893),(600,1335381),(601,138548264091780),(612,1337626270846468134),(613,12885598272),(614,463918594066292758),(615,4401810305995681375456423547379846),(618,10921017453581997211673),(622,116558031536260),(623,1004420928699408543),(625,9445746394417134739653),(640,64381351133681695375556741),(641,42207532655818064186521871503011676295),(643,231451358846998),(649,8892267488468435869832),(653,118761551470739),(654,2150173130585465956269840052797468),(655,118761551667348),(656,42207877481547381159018756632776679560),(657,89464348038150891455676441),(659,68010047315149913857376390),(660,119688342092277903713206338),(661,812155769124159868485784698948),(664,968391029953863732),(665,1860056472676524094),(669,139104395993281),(670,1135026966690889852),(677,1148541615004549240),(681,1148540514217484408),(683,9298163434072474353694),(689,138550545686580),(690,63476640706440619343634452076992585736),(708,4685968447862754230310),(710,4464607518978239553577),(715,62267206792470830632886324),(731,1139543209829343394),(732,6936818032266821402764),(734,111225344837124888237309997),(735,8892371094902989766861),(738,89464975227449398050234376),(739,539068416266718458409151141001978421133353),(740,1639378441399271468),(743,132506721886381),(744,140754468872397),(749,1135039063399170237),(754,7859123709654858776628),(755,13503584177088541343790),(756,8228216242956611608628),(759,9445881516150522241214),(760,9445881516150320652447),(761,7932910687049342812212),(762,515044718680813029445344657553),(764,1139543209829318818),(765,1144046262788341966),(766,1144046262788341934),(767,633902377990552182424973074582),(768,869296994543542434),(775,7674561691126296838279),(778,38387564200831634093973529),(779,972894627769163909),(780,76473450461724046513316002),(781,118209580417076),(782,1085491219751608513),(801,1139543211976859805),(809,67102983966003578233135156),(816,1697913688528707625),(832,1751936540138848260),(833,11437553313091718209561),(834,1769950938648330244),(835,1787965337157812228),(836,549700692145365843257385468049),(837,1878015339741216787),(838,1823994134176776196),(839,1842008532686258180),(840,3514711),(841,572013783363887135),(842,31435871731111196889497625),(843,1540300897656692758),(844,3547445),(845,227052842434582),(847,140204712665269),(848,3514641),(849,1751958533056086060),(850,1769972931565568044),(851,810733701343641625),(858,13577348635934931648592),(861,3547417),(869,421971238626495623837783361260723659489286),(870,1540300898059345942),(875,3350823),(877,3449129),(878,3481897),(880,3547433),(881,1878035133500973082),(882,14352044320389790793794),(883,117111143178393),(885,1819512527466643500),(890,80273342496821),(893,119861063303365),(895,2548009),(898,38387859393784905019613209),(900,3547447),(902,14942340130748496445506),(905,1013428127954239647),(907,9372085527155850346583),(908,3023159),(909,3547457),(914,959367336615452819),(918,3481929),(919,3514697),(923,14610298737421724516418),(924,77380587377133459179102370),(926,756685010740740136),(927,954843394345042004),(928,864771401797632064),(931,207264250781766),(933,1540300898059345990),(937,1134987379439861884),(941,1080944183911415920),(942,188023401275414),(943,963850593599782998),(947,3514721),(948,819735405523927094),(950,3383655),(952,3481959),(954,1153045214564835473),(957,1035908187637710950),(958,37480722203628425615786028),(960,684627416702812184),(965,3481969),(966,9445746394417134698655),(968,1008886589873487968),(971,3449209),(976,810728206269186100),(977,815244451555385360),(981,101167217746053),(982,508966136084504593),(991,119860593524856),(996,11806488200064943972400),(997,7268841412844082880644),(1009,1139514613868953628),(1016,824242854582845560),(1022,9445746397715602505880),(1034,118211795656857),(1035,1396163717603188767),(1051,711649014467035166),(1056,623980117149097099099533393950),(1061,106115422920873),(1063,138554573168781),(1065,9408924951217289207970),(1067,12101951383609444933640),(1069,463918594536169494),(1071,210560637919254),(1072,14295474309),(1074,4685909891719199383574),(1076,633883637647928658926763262111),(1078,959370085394522259),(1080,123709353566356),(1081,101167217844372),(1082,1148541615004549255),(1083,140752589619407),(1085,140204712665261),(1089,7969862727489610219653),(1094,815235655193903188),(1107,139104395993276),(1119,17114833137),(1120,824258248953725061),(1126,7010605008561659625614),(1145,227059285286982),(1146,14295400517),(1148,860283745827127432),(1150,103366442524805),(1152,12101573076292473487368),(1153,869296994543485073),(1154,140202833830042),(1155,1396185707164459033),(1157,80273342496888),(1160,99517144965267),(1161,64079746868077093224218708),(1174,1139511323186667673),(1187,5192923324203904674262835413663903),(1197,140204644991030),(1199,9297992278594801811480),(1206,188023401332823),(1207,59847953106113079178043527),(1208,1720444882952577055),(1209,68010121088617062100770900),(1210,108313439240333),(1211,959372836119945369),(1212,106115020071065),(1213,3383639),(1215,628940642424331268322051145870),(1216,3383607),(1217,154485544902678),(1218,1400689309610598431),(1219,1396185707164590121),(1220,1720444884228038718),(1222,17181942001),(1223,9445746390018349588600),(1224,188574767759422),(1225,9335065917328211706009),(1226,3383679),(1228,7822108621017824526366),(1229,9445881522747457396856),(1230,69824827285535),(1231,1153045214363582623),(1232,1067469668241768532),(1234,869299742987010207),(1235,10921089541962360733732),(1237,118761551470745),(1242,1860038328989442073),(1243,118209580613684),(1245,1157494381789249600),(1250,139104395632809),(1253,689132662241525788),(1254,1720444884026400827),(1256,7822288786995836600404),(1257,7748333607848509722282904150597726),(1258,227055460081686),(1259,689132664657707060),(1260,140754468872380),(1263,8855126288044705611828),(1264,262470492037476332793191841836),(1265,959370087072440467),(1268,9445881489759491457183),(1270,15503179896),(1271,59848580340445931772117127),(1272,140754468380829),(1275,1153060609002676412),(1276,8892267487367984693388),(1277,1139511872942481556),(1278,1139527816062607517),(1284,689133764974657566),(1285,1139516821281816738),(1287,9445872482560236716189),(1290,1396185707835744294),(1291,42207532655818064223487422192606650504),(1292,628941247698974383220349649038),(1293,86871619936321),(1294,89464532510089730620424200),(1295,1540282755446136851),(1296,3449175),(1297,1720444882952609847),(1298,210562785665094),(1299,3449161),(1300,9445818456959444779153),(1301,572008833883758630),(1303,262470492258846274375257702404),(1304,1139514621721690274),(1305,13614165527149926465544),(1306,3837346153530684653636),(1307,122060488827037),(1308,139103791849636),(1309,103366442524845),(1310,9335092938925975871650),(1311,628940642424331266672783704206),(1312,2810167),(1313,846777897163399315),(1314,572008834085085222),(1315,170437120548902),(1316,12080291892),(1317,31435023104310517017395208),(1322,12101573072442370629657),(1323,846779544954445964),(1325,869298644079460514),(1326,851279847053607069),(1327,140202430685341),(1328,101167217877140),(1329,71333560125763489279221905),(1330,5645361291824506896504),(1331,16980082861),(1332,92368640614409),(1333,139103791587492),(1335,864776896872185881),(1336,105563586043929),(1337,257506036793989630105254789128),(1338,10920940892388331913241),(1339,14497259541),(1340,127557644353669),(1342,127007821119572),(1343,7674638263315883761806),(1344,14295400581),(1347,716158662482231443),(1348,12101532530699741241369),(1350,7674552683927042113669),(1351,72543814246061062355009672),(1352,986391683158745236),(1353,7010478906672111837326),(1354,58035486826500206351319188),(1356,38387564223371075324862505),(1358,118761551241349),(1360,10920940892388331929625),(1361,10920981424784978264089),(1362,77378373754333815486300305),(1363,77380661164111953577394321),(1364,1153060604975915181),(1365,12101573076290661130248),(1366,7674638264415529607304),(1367,1720444884228038750),(1368,314470926191642825358326612016),(1370,846771848238760081),(1372,869298644079460476),(1374,6789090952341408063623),(1378,77380144655277889709949087),(1379,9445818456959042117839),(1380,9334881263145278742681),(1381,77378373727310567179542673),(1384,9335137974922451017890),(1385,4464580488032411901977),(1386,207264250781718),(1387,139103321989308),(1388,59847953106111429574983815),(1389,855787295844065437),(1390,846779544954445972),(1391,138552693194873),(1392,16913170553),(1394,8855473099851636269140),(1397,855771350442295391),(1398,968391031027835033),(1399,636364051456599911014633447560),(1402,118761551700173),(1403,1067447680156934276),(1405,8892344059559316725922),(1407,7674561686727914750087),(1408,13208364209916567281702),(1409,15237582615368918556697),(1410,79172890468361),(1411,111225861386506744800010288),(1412,85769960562713),(1413,8191183131675536384150),(1414,9445602261634725044374),(1416,77378373727307819071586463),(1419,9445818439365111021743),(1421,123709353795737),(1422,1139516820946329748),(1423,120410952949917),(1424,968373436358566035),(1425,869296994543140880),(1426,14429388854),(1427,869298094457921700),(1428,8191322747111201710215),(1429,13208337187766832390185),(1430,869294244422172820),(1431,118761551470749),(1432,1004420928095117432),(1435,1080987069898653895),(1436,8781695123062088728678),(1438,1153027620096835647),(1439,14429438072),(1440,968361341193584760),(1441,1396185707433091110),(1442,9334876755697226473629),(1443,959370087072440477),(1444,18858582120),(1447,1139516820879220900),(1449,140204713017569),(1453,1157494381789184064),(1455,12101532530699875459097),(1456,108312969494662),(1457,12101532540045589946385),(1458,76170185763930494244798588),(1459,19932323944),(1461,14294753301),(1462,117111143178397),(1463,8892262985418564313228),(1465,83570937569345),(1468,77378373745326616365891759),(1469,10921224649951181832200),(1470,227053312335894),(1471,959372835784401053),(1473,9445818439365111021713),(1474,72846488539946319787450513),(1475,999917878961684551),(1476,4685909874125201203225),(1477,9372080983420290474079),(1480,633889380303826250389373829136),(1481,8892267488467496321164),(1482,10921269704093625294886),(1483,4685765761687045406742),(1484,7859209291242790887558),(1486,923341288241266833),(1487,7674638264415529607308),(1488,8892267488468435869836),(1489,7859141737249185743005),(1490,6493970066010503446663),(1492,1396151622303997977),(1493,1477290084553752584),(1495,1148541613997826207),(1496,936845489248256133),(1497,1585329197751713884),(1501,1139511872942481561),(1503,16980517089),(1506,8892344073304956797065),(1507,140754468438189),(1508,7010591510958125006983),(1509,7969822201690033627269),(1510,227056064118871),(1511,7969822189595405721735),(1512,77379812613882363310842020),(1514,126455112474729),(1515,972878684850651271),(1517,7674638263315883761800),(1520,6789108968389319204997),(1521,117110337872005),(1523,1540287703718486038),(1524,6004063715513162776193889242218504),(1525,140204712665245),(1527,38387564200843728251985937),(1529,12101573076290526978065),(1530,227054990180374),(1531,9445881505702812721327),(1532,8264713368152836989015),(1533,1035925232349929606),(1534,3837386685927330594824),(1536,12618586375094706823190),(1537,101167217877149),(1538,959367887847760019),(1539,1540278906014588953),(1540,1540287703248216083),(1541,4685981958660562739208),(1542,14497259653),(1543,16980222140),(1546,9445881505701805940886),(1547,6789163011584847675537),(1548,959367887847719065),(1553,100617462030484),(1554,25233924209),(1556,1153054010859307153),(1557,4685981958108659130390),(1561,99517144965268),(1562,981901280825409620),(1563,1697914238821498888),(1564,123709353599129),(1565,77075699505508196780597405),(1567,9445881514501254660255),(1568,7969862727489610236052),(1569,140754468479133),(1570,1697904892972556313),(1572,10330568524683177787400),(1573,13577312605488242237457),(1576,139104396050596),(1577,14093884491596093202487),(1578,119861264687310),(1579,8191210140077684539527),(1580,38387195238940657437827113),(1581,631422264494694302494345109649),(1582,14093884482798926438455),(1583,138546921832502),(1584,4442283510990026319052137879928964),(1585,25233924137),(1586,1720444884026400823),(1587,118211795460249),(1590,27649843304),(1591,2576128490155799620174094440783916),(1592,170434436251703),(1593,8892253978219175354504),(1595,11806425149670295044137),(1596,1459217412196442116),(1598,1139543212715155613),(1600,981897982155882520),(1601,59243416400319521383055493),(1602,131956831363177),(1605,67101360449850463841599636),(1607,76472859994754359093379231),(1608,67707742059747067812823188),(1609,112713096601764),(1612,13208440776058102145062),(1613,1540282755445891091),(1614,1396163716931960851),(1615,7969961814929628668051),(1616,12281954424),(1617,1720444884026662999),(1618,8301994201055266766984),(1619,13909417045358889328681),(1620,4685981958661636341798),(1624,959372835650085017),(1625,1153045213960855705),(1626,7121289988698641997972),(1627,1540300897387995167),(1628,139103791653037),(1630,572023680109625406),(1631,123709488275652),(1632,61147003104704681136571173945312116802),(1633,999917878961578119),(1637,17181941933),(1638,1860056472005386327),(1641,262470492037476332790507159556),(1642,116558434082840),(1643,13577312605488242360365),(1646,58337533764408135539343493),(1648,188025011888207),(1650,119687567288493311217205314),(1651,100617461899397),(1653,959367338091946117),(1654,544992735825420310),(1655,1860056472676524126),(1658,14647106646730057334788),(1660,14905541226988472623148),(1661,544992733677674534),(1663,1157564208629153856),(1665,14227767349),(1669,108202919607636518030991401),(1671,1396163717401862163),(1674,111225344855152482161532969),(1675,631419243803530814097991131260),(1676,9297875169613139968124),(1678,981897982156111924),(1679,7010591510957722427527),(1682,9408708777335999340706),(1683,9408852893623049855138),(1686,1013429776952729720),(1689,981897982156013608),(1690,111225344864159681416372293),(1691,140201960308790),(1692,139103791587497),(1693,103366375415977),(1695,127006747828393),(1696,1261089810957910024),(1698,959370085260206213),(1702,1153061707239112815),(1703,1153060604506030237),(1704,170437120548886),(1705,6494042131301458346120),(1706,6420241645857945133211),(1707,76470978287233507569860753),(1714,59848285192545700758487175),(1716,10330568524684251570196),(1717,1153060604975890594),(1719,9298172442926566744188),(1720,76470978332271153245298836),(1724,8191286718314182787217),(1726,463918594066292761),(1727,9335137974922786513058),(1728,1720444884227702831),(1730,6789226074075533926550),(1731,8301967182756440096913),(1732,105563586232345),(1736,1139543211977072799),(1737,1157557610485874752),(1738,8228180198764080906376),(1740,77380144655278989490208930),(1741,7969822202789947973780),(1742,824246153117728888),(1743,62568921720526025079791752),(1744,716156463525953656),(1745,86869472452637),(1746,7822243731756700311687),(1747,202865734369302),(1748,1013432525396369528),(1749,89620667891809),(1752,752181411314696312),(1754,17113743462),(1757,1044951675004289156),(1760,5866771765802279403640),(1762,13577744987886713684072),(1763,9298240007364928577684),(1764,572019281996030039),(1765,819742002123833431),(1766,1153054010859258061),(1767,986375740105851020),(1769,1139541012484046968),(1771,15503130678),(1775,38387564200843729392771080),(1780,936828446616649777),(1781,6862963503626974257287),(1782,860289795288826018),(1783,6494015102006911402117),(1785,9408915957763271942264),(1786,140754468577468),(1787,1040401340964724767),(1792,123709488275589),(1793,111225861422538290866479152),(1795,12281905254),(1796,85769960824897),(1797,711638568166744151),(1798,14905446628856040898589),(1799,15495837029652341907482),(1800,963887428447404129),(1801,1747442840008957956),(1802,524943402037294886083166781524),(1805,8892168410377017901201)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2612788 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10b46b28d550379 0x70a34ec1470132 0x22941c5809f07aa 0x214426b84cf03ce) (w 0x13c445785310fd2 0x2ea354c5e5021e 0x22940d283050362 0x1aa42f981e70102)) (q (w 0x13c445785310fd2 0x214434e85e5021e 0x1f0c0e7882f0363 0x1094223805916c6) (w 0x1cbc5448887087e 0x13c4457863f0f3a 0x14c43f488b7029e 0x14c43f486a7021e))) (q (q (w 0x17ce08784f1115e 0x22bc29881db0fd1 0x17ca34ec10f09e2 0x165c0de45f391ea) (w 0x6c40a38099085e 0x1943e185f30bca 0x1fa40e7882f00b2 0x43c27888af0a62)) (q (w 0x1e82032c69d101e 0x269421680871bde 0x2840de81c302ee 0x1f0c1828a371a3a) (w 0x79c0f28113114a 0x1aec428806502b2 0x18fc0e7882f0f3e 0x22dc29887e9029e)))) (q (q (q (w 0x203c08784f1115e 0x291c0e140658d3a 0x22c468e821f0142 0x18ec4518637146e) (w 0x7940ac87c30226 0x203c032888700d2 0x1fa40e7882f0d3a 0x1e7c35d87090a62)) (q (w 0x53c27888af0c7e 0x2dba032c10f116e 0x87418089a5010e 0x6f40e1849d02f2) (w 0x28431d84eb09d2 0x7ae5d081ea8363 0x43c32a88510361 0x12ac45a849f0ca6))) (q (q (w 0x22bc03284ad0f86 0x1fa4353810f09e2 0x43c27888af0a62 0x6c60e7882e80cb) (w 0x22bc29887e900ca 0x43a032c10f09e2 0x2842cb442d89d6 0x6aa274c1c3037e)) (q (w 0x13a44d280870736 0x76c452882f101e 0x1f0c42881e7039e 0x35429887e903ca) (w 0x43c27888af00ca 0x106c2214065885a 0xe7c2b1441b888a 0x2240f381ab114a))))) (q (q (q (q (w 0x14c40d887e8885b 0x6c608784f1115e 0x13a645889891169 0x13a425f81eb0181) (w 0x6f40e18179075e 0x22442881470132 0x7ac2f2842c83d7 0x1fa431f8793132a)) (q (w 0x13c4457814f0a62 0x1a74407810f116e 0x1960d8863700ca 0x1fa403281e50f85) (w 0x43c27888af0a62 0x22bc0e787e880cb 0x6c6298810f09e2 0x2240d58ba10715))) (q (q (w 0x3020f5c8510bca 0xc2c0f5842d8132 0x295a0f5c089097e 0x13a617a89030716) (w 0x7ac45a8aaf0c35 0x79c0ed88a5101e 0x26540d8882f0bd2 0x7943e1863f0f26)) (q (w 0x22bc0a780650a4a 0x1fa408784f1116e 0x1742032c9b70a62 0x804269410f8cca) (w 0x6c61dc8ca8829f 0x108a0f5c5af1a71 0x1cfa019c03308f6 0xae066802b008a)))) (q (q (q (w 0x33609c812f0e7d 0xa861b482a11bd9 0xda648183cd1199 0x206a211ca6902b1) (w 0x11fa23dc7f501be 0x2482042c41f010a 0x14c631284eb8c56 0x158e492862712d1)) (q (w 0x165e41c86271089 0x1d6a2e8c6251261 0x30dc63145e581c2 0x258a2f4c0690b52) (w 0x189449145f38c4a 0x5ec2a181bc8c37 0x17ce00185f28ca7 0x2c9a332c2131925))) (q (q (w 0x1a761e58a5b0426 0x247a353c1cd100d 0x189c44846a98c4e 0x1ab631388da8d57) (w 0x1abe07a81070bc9 0x1ac63f9808d0fe9 0x2fe05084b7017d 0x10e61b784391139)) (q (w 0x1ae6490840b1261 0x1afe490808d1261 0x1862360c62f1241 0x3ac046800310c6) (w 0x19d44a3461982a6 0x114c2ad46c38732 0x4cc55e46c5889e 0xaec15b80508d93)))))) (q (q (q (q (q (w 0x5e40e040518772 0xaee313840a856f 0x11a2063c587018d 0xf4414d440b8a82) (w 0xa061408cdc8537 0xe72234c4a11479 0xf4434e439d879a 0x7de0fb87388943)) (q (w 0xa722a0c6731885 0x424280429d896e 0x5a62d081688a03 0x17fa1f0c59907c1) (w 0x166413345ff8222 0x7c633b81f084cf 0x2ff2291c5a10a45 0x169c2e3469d8b32))) (q (q (w 0x1b462ce894c8b8f 0x15ca369c19d12d5 0x3c2f246d58a86 0x1bb60bd81770dd3) (w 0x1bbe69f820d1b75 0x224237bc5a9113d 0x6aa37ec9190b3e 0x4403e4701874a)) (q (w 0x1ab4474400b8016 0x1f608088828023 0x26941c580870351 0x15242b8470387aa) (w 0x5b402485268e17 0x12609b830d09ea 0x2462186c4c11725 0x17f2293c08d0006)))) (q (q (q (w 0x10bc0e1849d059e 0x20438042cf828e 0x17f659085e50d5e 0x1c3e25b85450add) (w 0x1c4649485271295 0x18a448c83b31161 0x1c464a587110c4e 0x31e40c80c7104d)) (q (w 0x1c7644f80031121 0x216a390c4f715bd 0x87c0d847238772 0x1bfc19a41b18b36) (w 0x48420d43359546 0x106e2cd8b068243 0x22e2072c42101c9 0x1804137459b8c52))) (q (q (w 0x1bfe1a8820d1096 0x1cae314820d1171 0x29f2399c6311299 0x25aa39ac5270006) (w 0x18943ae87350e66 0x85445c4733823e 0x189c60c89228e6b 0x34a39ac3150e6a)) (q (w 0xa343a98179025a 0x3f4440809f0132 0x33840284739810e 0x14f42a88933194e) (w 0x1c244ac86030972 0x288c16e897b0f3e 0x144c2928793132a 0x25ac32f82e512c6))))) (q (q (q (q (w 0xebc1f1852507da 0x68404481bb1916 0x26543cf871b1102 0x14604f83710f26) (w 0x24cc56c84250e8d 0x5dc29285570ea6 0xafc0dd81c30f92 0x14405d88f905aa)) (q (w 0x22041b88a5d013e 0x3f468c879f0e36 0xc6c01d4051908e 0xee23981ab00a2) (w 0x70c14f82a1064d 0xa7e440853d091a 0x5ec0d182a10375 0x59c1ac803b053e))) (q (q (w 0xcac1f3889f1102 0xee42380bd0176 0x68e07e80ff06bd 0xee0d1803b0c7d) (w 0x22040d1ca5d0355 0xa7e423809f0b36 0x1f6a150c72102d5 0x1054373447383be)) (q (w 0x2f3439384430aaf 0x18e4296894d0852 0x16437b88d318be 0x250415d892302ce) (w 0x70a2cdcc330542 0x17d44d2809f0d8a 0x214c4b5899d108e 0x220424f84ab12c6)))) (q (q (q (w 0x197e55c894109b6 0x1e743978557088d 0x29842cd865f0c7e 0x1cc036875313c6) (w 0x1bdc0b3805908e6 0xaec49182a11282 0xa864b38c33104e 0x11ce15d89ab1245)) (q (w 0x155e15d8be31245 0x155c68c81c9108d 0x209c23987211282 0x209a150c9670542) (w 0x1f6a239c8eb03c2 0x754423455783d2 0x1b43a980d302ee 0x11ce23988eb0aae))) (q (q (w 0x2c9a2abc63112d5 0xdcc31f459b9572 0x2c6c4a043738dee 0x1b9e31989328cbf) (w 0xa8647589790541 0xee37b829f0075 0x25ac31e85790831 0x70c19383dd09ae)) (q (w 0x204043873900a2 0x1f6c0f088270076 0xd24082888103d2 0xdcc423816502c2) (w 0x24cc0a9895f11d6 0x197c1a98c6309e6 0x26ac4b38355113e 0x18416e85c4853f))))))) (q (q (q (q (q (q (w 0x179c3bf86850d4a 0x121c331867f0c06 0xc5c5e68c9d0bba 0x2534214821f08be) (w 0xed41d8896b0c62 0x256414f83af0772 0x13cc499855f121a 0x1bdc475815312be)) (q (w 0x25ec3cf86e10e12 0x197c1a98c630f26 0x26ac4b38355113e 0x6de0db81a6853f) (w 0x1d4c14685590a05 0x14240bb81790a7a 0x1ce402881b70376 0xec0448081010e))) (q (q (w 0x7a40f087db104e 0x5842af81051102 0x23ac1b9884702ca 0x13cc499815312be) (w 0x227c32f835318c6 0xa7c4d5896706aa 0x346423981668077 0x4141b988470e6a)) (q (w 0xf9c01d84f31266 0x1464d589670cbe 0x414028872b0649 0x414150803b12ce) (w 0xec4d584f31266 0x1b446668c6c8077 0x24cc4b58639129a 0x197c01d88d309e6)))) (q (q (q (w 0xec4ad89ab12ce 0x112201dc96715be 0x14614d8753008a 0x25ac4238b8b12e1) (w 0x6de31b894c82c3 0x136214dc21f0b11 0xc0c70d429f883e 0xb762d48b5e8543)) (q (w 0x15ba1b9c08713f1 0x19413143b18982 0x19652488ab116e 0x1aa131c2b115ed) (w 0x1ae304860d052a 0x296a14ac495086d 0x189c48a42b195de 0x130c24680a6876b))) (q (q (w 0x1b406180bb08ee 0x11dc04a40a78132 0x9fc17a88f90186 0x107e52d806485eb) (w 0xa6a21bc39900c9 0x3e402844498772 0x18046118ceb0b36 0x2d92028c8811096)) (q (w 0x220452d843b13c6 0x2b4c469443b86a2 0xec401872b00a2 0xc4a684290da2) (w 0x1442d786fe80a3 0x10ea239c0031102 0xc2398235045e 0x1324128405180a2))))) (q (q (q (q (w 0x227c37b80690852 0x166c0fc803b1006 0x1d4c11d894d0432 0x220452d89e311fa) (w 0x4fc420423b868a 0x71409fc8d3108e 0x220452d88fd0476 0x234c5bf8827068a)) (q (w 0x33b211dc03b1006 0x44c5f1813f0a72 0xd1431a834312d6 0x2d9c128413f91a6) (w 0x10ee034889e84a3 0x942239c03b1006 0x227c0fc84730432 0x3e45b242518dee))) (q (q (w 0x11cc128832488e7 0xf4409f8345046e 0x259c46986f70476 0x4fc31d8932827f) (w 0x1a40ac413f91a6 0x269452d8a3a846f 0x211a11dc88107aa 0xec401823b038a)) (q (w 0x3b211dc10b104e 0x211c01d8803038a 0x22041918a61134a 0x2d9c291423b8476) (w 0x211c4818d5284a3 0x22040eb81c50fb6 0x1d4c26b800b0552 0x3b401d880317c6)))) (q (q (q (w 0x2ae419283970712 0x8da005c4730646 0x15240e142379692 0x44c08c8847014a) (w 0xc9455c80d5046e 0x253412881f90642 0xec401889f0c6e 0x2c11d86f7027e)) (q (w 0x42c0ed8826846f 0x8ee01d88031282 0x200c154c1db1281 0x76c07643d18076) (w 0x8dc4a0823b0646 0x171a11bc03b1006 0x35c06e85350d0e 0xcc46b484e10782))) (q (q (w 0x1c2435d897b0f16 0x302c3cf87930f36 0x7c44b589630c7e 0x24344ac88471a2e) (w 0x2534034811f1102 0x71401d88031afa 0xf437b889f07a2 0x4fc11b89330016)) (q (w 0x209a005c03b1006 0x2e00580ed168e 0x250401d81e51005 0x10545b642378fb6) (w 0x258c413843b1202 0x1bdc31f879d0e5e 0x8ee01d88031282 0x171414882b905d9)))))) (q (q (q (q (q (w 0x1a4511895904a2 0x2bc4da8933036e 0x1e7c370860316b6 0x1bdc31f8793132a) (w 0xae601d8803113e 0xa441118b4305d9 0x253410f82510b8a 0x14b449980690c6e)) (q (w 0x1c24370876d0572 0x2d6c31f879f0f26 0x8ec301830b080a 0x25641f38237015e) (w 0x4fc37b894101da 0x88e44f803b1006 0x22041e789a502c1 0x8de2d685ce82c3))) (q (q (w 0x5840f28ab50fb5 0x88c31f8793132a 0xec401813f1282 0x209c08580ed0dee) (w 0x200c179893282c3 0xecc31f83af0076 0x15cc43a87528447 0x17dc169417d82fa)) (q (w 0x22404d80150472 0x6bc11487db0ea6 0x1cbc3cf86e1113e 0x18fc3cd878b0f3a) (w 0x69c0bd886d0dee 0x42c0d5884f12c6 0x1f6c0438903051a 0x258c615894d035e)))) (q (q (q (w 0x88c08f81ab1102 0x1e74397879f0dc2 0x1bdc31f879b0f16 0x267442381a702f2) (w 0x227c09f83b31266 0x584085803b1006 0x366204dc0ed104e 0x211c0bc809b1b26)) (q (w 0x69c44083e7133a 0x88c1d989330216 0x1bdc076882702c2 0x2fdc61d409b827e) (w 0x2e40be423b8a9e 0x1f6c6a280891206 0xa8c11d88470396 0x26c4b5866f080a))) (q (q (w 0x42c0d581a71102 0x584111803b1006 0x4fc37b80ed104e 0x2e627883328137) (w 0x211c01d81c51005 0x35f449941618136 0x258c56a8c2482fb 0x14942df8223823e)) (q (w 0x24cc29e84bd0ae6 0xec401817d129a 0x8ee2a6877482fb 0x26c0eb87db02c2) (w 0x111a128c03b1006 0x1aec3978d6916d6 0x18fc034879f0f3a 0x5f42a18573093e))))) (q (q (q (q (w 0x1bdc499816104a2 0x75c3ed889f027e 0x5f601d88030136 0x1a1a128c3c10dc5) (w 0x65c12885c701d2 0x35a406b80dd031e 0x14d438486bb0f16 0x1e7c3ca879b0a6e)) (q (w 0x318c4b5822312c6 0x25640be866f0cee 0x26c44f813f121a 0xaa401d88031266) (w 0x4fe04d803b1006 0xa540e183f50ae1 0x152427884ef0c6e 0x1d4c23980e482fb))) (q (q (w 0xf440be8141028e 0x26c0058161027e 0x6845d0409b92ce 0x15b2072c09f0382) (w 0xb0c061413f8ce2 0x269415b4141896e 0x17920b0c90305fe 0x5f62698e0101e6)) (q (w 0x3062111c15f0c2d 0x30343a042918692 0x4b42f242a98a36 0x24cc15d8922856f) (w 0xe642db84088573 0x42407b85e48587 0x42608e852881ef 0x20e208ec985120d)))) (q (q (q (w 0x18ac15c42ed933a 0xf462a18a3685e7 0x10ee001808d123d 0x192243c63312c9) (w 0xd1403244c98c52 0x140e31282b8868b 0x206228dc6271249 0x1141a145298c4e)) (q (w 0x189c48c453d808e 0x15b65bf80648ab3 0xbdc180838b15b9 0xae4028800a8603) (w 0xec401400b9266 0xe2e313891680a3 0x24a22cdc6251281 0x103c49345e78a4e))) (q (q (w 0x196651286588c7b 0x38232fc08d124d 0x2782070cd4510da 0x12f42bb46859532) (w 0x12262448ca28dc7 0x1bde40c808d1035 0x1bfe40c81071225 0xc9a390c2bb1269)) (q (w 0xadc0b5472b81f2 0x1ce64ca8c648e6b 0x19232fc65f122d 0x349455243238646) (w 0x2f2c39a473b954e 0xf8c0e04735979e 0x29741124743813e 0x3d40bb87431876)))))))) (q (q (q (q (q (q (q (w 0x1d0e1728b96844b 0x30c05e82a30129 0x6400a86e8817b 0x69404084c48547) (w 0x2372374c0090dda 0x35aa376c8db011a 0xa742bb47458bda 0x142c06784108e8f)) (q (w 0x105a067c4d1181a 0x7344454417843e 0xa845d8450b905a 0x1d561cb80648e9f) (w 0xe5e1cb83cd15b5 0xf3644f86251139 0x189438ec6270e39 0x1d6647e80648eaf))) (q (q (w 0x100a3adc7571125 0x22223b7c4071afe 0x18dc5ea47758c76 0xd744fe84c88eff) (w 0x1e1631988a08f07 0x19239cc7390f25 0x42c03243b38766 0x4fe25d813e8f33)) (q (w 0x34ca3d0c0fd00c9 0x42c0d147a78aaa 0x18cc31d83e48217 0xc48d41a389f6) (w 0xd4c36143e592b2 0x1ebe26d863d0e2e 0xebc0b68b9507fd 0x13e432e8113065a)))) (q (q (q (w 0x1ebc361852d0d9a 0xe6443184db06a6 0x32dc41c865506be 0x247a3d7c6270006) (w 0x18642ba84051b8a 0xebc32b863d0cea 0x138419886cd0a4a 0x1ebc35884fb023e)) (q (w 0x1b84384862709b6 0x1e4c4ca897b0f3e 0xe6431f879b0f16 0xc53e800306be) (w 0x11a4264435f8c4e 0xd7e320835f0e3a 0x192124c6730491 0x16745694399877a))) (q (q (w 0xd4c03243bd8852 0x2245d0839286a7 0x364436a8c3513ee 0x11a643184c10ce2) (w 0xbfc53f81b50e05 0x272c27d44c9934a 0x18a403283a5034e 0x6340bd8b1f1242)) (q (w 0x30416081a28aeb 0x6a44e581b502f2 0x132403283a50e02 0x68e0448863031a) (w 0x69c70a806d0281 0xe9443180fd1aae 0x18e421a40fd8142 0x10bc0a382cf093a))))) (q (q (q (q (w 0x28407e84fb0bfa 0x340c03281a3186a 0x199c33a856b0ad2 0x2640a381c301fb) (w 0x2c7c14e85fd0ae6 0x13ea0d1c4690a92 0x25ca160c56918ae 0x183c27d42cf897a)) (q (w 0xb3c2a682a30112 0x15cc07e82c0885f 0x68c23482cf085e 0x3f62ba809900ca) (w 0x3f40d1c6af1c29 0x340c2348065074a 0xb0651b82ce81fb 0x1aec31c8c491185))) (q (q (w 0x1fcc02c8c250f3e 0x68c06a89cb15fe 0x1c5c18a83a50e02 0x22449083131232) (w 0x249416782a3122a 0x14942a785430a92 0x574234891f0abe 0x15ba0aec18d01fa)) (q (w 0x3f60ae80fd0582 0x1920aec3a100c9 0xc9403241a38642 0x84610880648583) (w 0x192190c38900c9 0x4140324325872a 0xc9e1938064820b 0x192194c32900c9)))) (q (q (q (w 0x3d40324107820e 0x3c6078806481eb 0x19207cc0f900c9 0x43403241018202) (w 0xc7618e8064821b 0x1921a8c35100c9 0x82c032435586aa 0xd1e1a380648417)) (q (w 0x1921a4c34900c9 0x8340324389871e 0x84e1098064841b 0xd6a10ac21500c9) (w 0xc541ac435b862a 0x85e18a821686b3 0x19218dc31b00c9 0xe94032431f863e))) (q (q (w 0xe564d58064871f 0x1921d0c9fb00c9 0x297403243a593e2 0x11a65768064885f) (w 0x192264caa900c9 0x28c4032457594c2 0x183e55280648bfb 0x19230ccb2f00c9)) (q (w 0x230403247039642 0x1ebe58e80648e3b 0x1923e1c87300c9 0x2db403247d3969e) (w 0x1a7e34f80648fab 0x192076c0ed00c9 0x2e4403247d79746 0x1f9656580648fbb)))))) (q (q (q (q (q (w 0x1923f4cc0300c9 0x2c6c03247ef965a 0x1eae3d580648ff7 0x192404c81500c9) (w 0x3064032480b911a 0x20566118064901f 0x192410c91100c9 0x190c032482b98b6)) (q (w 0x20be65880648c87 0x192418cc9f00c9 0x301403248359796 0x21065cc8064907f) (w 0x192421cce700c9 0x24b403248499326 0x214669f80649097 0x192429cc3b00c9))) (q (q (w 0x290c0324855952a 0x216e69d806490b3 0x19242ecd2700c9 0x1e8c032486795f6) (w 0x21be56480648f47 0x192439c9c500c9 0x32e4032487593fa 0x21fe5dd806490f3)) (q (w 0x932441c97700c9 0xc5438b424d862a 0x8a611480648e2f 0x1921d1c3a300c9) (w 0xd3c03241f183e2 0x7d60fa8064869f 0x3aa252c4a500c9 0x32d403240eb862a)))) (q (q (q (w 0x12062408064910b 0x19218ac3150755 0x1b0c03243ab8942 0x199633280648943) (w 0x192361c6ef00c9 0x1abc03245cf8b9e 0x1bbe5f180648d5f 0x19203ec07d00c9)) (q (w 0xec03247018e02 0xa4614880648077 0x192028c05100c9 0xaa403242c38586) (w 0x2e00580648553 0x192158c2b100c9 0x11cc032472b8e56 0x1bfe37f806488e7))) (q (q (w 0x19204dc09b00c9 0x1cec0324237846e 0x1cd639a80648e77 0x192112c22500c9) (w 0xe5c03247458e8a 0x1960858064872f 0x245441c899d13a1 0x24c46e589688217)) (q (w 0xc0468838910f 0x20e4046883a911b 0x10bc55a8852911f 0x225e1c483269123) (w 0x10bc15f82c90185 0xb262fa841e857f 0x1d7402c811302cd 0x1dcc3978691088a))))) (q (q (q (q (w 0x10a42cc84ab1656 0x111414b8968888b 0x1032222cdb51b92 0xeb43df82f716de) (w 0x5dc0c0828d012a 0x21f46d080d306d6 0x210c3f840959216 0x15d41e583430303)) (q (w 0x2cac2c788d10432 0x23a4417889d0b42 0x10a449f887d03c2 0x1e3217bc74d0ee2) (w 0x5dc2f2436b8cee 0x87c2cf8cfa881b 0x17d61dc8a7c8b1f 0x17d62fa835f11b5))) (q (q (w 0x18a43b8c43715ad 0xd54194478d9242 0x189449048998202 0x22962ce863e9147) (w 0xc1eb80cb0409 0x234a207c4db081e 0x22ae49988a98c76 0x22b6065863b0409)) (q (w 0x13c465f867509c5 0x22b446188c5117a 0x22b631d88c689c7 0x138e45584e3124e) (w 0x23ac49186290135 0x2a04dc4e3081e 0x136c04d834b0c52 0x138c20788d311d6)))) (q (q (q (w 0x26e1dd83c50c4e 0x1db41d78d4d1a15 0xb021ddc7930cc2 0x44c314815901aa) (w 0x14a4412440f89de 0x19861a9873a89c7 0x1dba39dc1fb1439 0x174449948ab8ce6)) (q (w 0x220c46e48af886e 0x2b12457c8dd115e 0xe46339876f0722 0x2a1a3b7c1e11035) (w 0x20ec082875f1412 0x7543fd89269163 0x4140b548b3915e 0x1b24458876e916b))) (q (q (w 0x13dc49381e90f9e 0x41410a8a09116a 0x414160883b115e 0x22be49883b51166) (w 0x18943ed48b186a6 0x22d631e859a9167 0x22de10c821f1671 0x22e61d583450685)) (q (w 0xd9a347cc9b0d1d 0x18a41ca48bb8baa 0xec4211439589e2 0x432460ca770763) (w 0x50c39e829f0c52 0x34cc4b888890296 0x15242a288a1105a 0x265427885250a8e))))))) (q (q (q (q (q (q (w 0x50e3bf863f0f26 0x44c53b84f10761 0x1dfc31f879f0d76 0x50c27883950fce) (w 0x50c29f88c08287 0x1e7c35d84f10226 0xe543f3877f0c7e 0x10fc24f856e8287)) (q (w 0x13bc21284d1082a 0x1e7439784f10297 0x50e0a1877f0c7e 0x50c2a2853f18a9) (w 0x25c43ba414389e2 0x1dfc31f8793132a 0x15c433a83cc853f 0x6b414f85250a16))) (q (q (w 0xa7e1ca87e709e2 0x33c20a81470a55 0x127c25e82a309a2 0x13c442684230e26) (w 0x52a067c54901aa 0x13c42a480cf0226 0x20b414f8784819f 0x1cbc3cf86bb019e)) (q (w 0x1f9c3bf863f0f3a 0x13c42698143072a 0x2fcc38787c0819f 0x226c0678cbf082a) (w 0x18fc3ce872f0286 0x13c41ca87e70efe 0x50e33585ee819f 0x2dba067c0cf0eb5)))) (q (q (q (w 0x1e9a0a5c82b0102 0xe7c6a2429f8aa2 0x1d5c31d8892872b 0x227c63387828763) (w 0xec43ab88930c4a 0x1041d243b187ce 0x189444f8c250c52 0x133c14f8b28879b)) (q (w 0x2fcc41687c1083a 0x10541fa836f039e 0x1f5443a86730082 0x22544268619074a) (w 0x224c63387e7019e 0x227c445839f0eae 0xf343ce872f0c4a 0x2032020c6290762))) (q (q (w 0x33c44a804103b6 0x10440487e68083 0x227431487571126 0x6aa020c89d0d56) (w 0x1ad2067c081020e 0x854193429f8956 0xec617c87f286df 0x20921e6c67510ed)) (q (w 0x37e06f847b0006 0x15cc69681d70fb1 0x20940e288451b52 0x18a433a8459089e) (w 0x34b4582869c8847 0x15044c78961093e 0x9344ce894b108a 0x18a44988969023e))))) (q (q (q (q (w 0x1164227842317d6 0xf3427886751966 0x108e5f38930879b 0x1fd42a284f10ae1) (w 0x32cc1e688010006 0xd5c02043cd8cea 0x18a41e686c086af 0x13c41998c54879b)) (q (w 0x11ee31b894a887f 0x14ec31489610b32 0x13dc00280528a17 0x169c4a580eb03d6) (w 0x258421c89310b32 0xf3433a83e70d7e 0x14ec314850b0b2a 0x7ae33a8df480a7))) (q (q (w 0x15cc0ac8d2d1609 0xc4c5fa85250d66 0x258406f894b0852 0x14ec33a811f01d6) (w 0x7ac1cf84530c52 0x7ae2ea8b5281bf 0x18a449880df12d2 0x182206fc6291002)) (q (w 0x198c24f85dd1b4e 0x15ca285c54b0ae6 0x2114292809f098a 0x25a416981c50626) (w 0x25841f7850b0bf6 0x10a434a8219023e 0x71442242d39296 0x10430082d3191e)))) (q (q (q (w 0x2004412894b1afa 0x18a449880eb00a6 0xe3432585c11886 0xf3406f864f1416) (w 0x10fc29d81110cea 0x18a436083cd0cea 0xa9431486be80a7 0x3cc63040df80a6)) (q (w 0xab4151890309a6 0x15dc54e8af5098a 0xe7c50580df09ee 0x4440298ad7071a) (w 0x14e33a83cd0a76 0x100c26481050215 0xd4c42484a10f5e 0x19d415282fb091e))) (q (q (w 0x1dc206fc053086e 0x10dc4ec405380a6 0x76407e86f68217 0x7340f1888f0f9a) (w 0x14c04682050006 0x187c3a285e685a7 0x26842c786710982 0xb5417283e90876)) (q (w 0x81400188630c82 0x179a17dc053011a 0xc19884cd0bea 0x318c3cf87090b52) (w 0x6bc48f438d811a 0x2340ee86f70c86 0x111c25389e0879b 0x249401384851c1e)))))) (q (q (q (q (q (w 0xdfc1ba86310d1a 0x247c706819b0322 0x86c196844b07da 0x171412981f90bce) (w 0xc195818504aa 0x1e4c2d4864107ca 0x1e7c370871b0f2e 0x814631879d0e5e)) (q (w 0x4a40918053011a 0x18a417d4191871a 0x23407e86f70322 0xc1c68127111e) (w 0x1f3431483cc8323 0x1b842d480030322 0x1e2c3ce872f0f3e 0x2341028c630f36))) (q (q (w 0x10a4685419180a6 0x188c2ee85ad0bce 0x1f3433884c10c3e 0xb94171843b1342) (w 0x16a4001864105aa 0x81463187930eda 0xeea17dc053011a 0x179c333854f0852)) (q (w 0xedc2fa851b111e 0x318c2d480030772 0xdd6029808d040a 0x38341bf821b0405) (w 0x1b3c363817303da 0x1a3434389250e2e 0x19c030805d0c62 0xfb42c781910bce)))) (q (q (q (w 0xb4c17d83751a1e 0x1e4c38d87090dc2 0x6142d48c630f3e 0xf94001855f0656) (w 0x14c04682050c82 0x1b0c44c86b080bb 0x249438b819d041a 0x17d41f683710c62)) (q (w 0x1e4c001855f0b5e 0x81431f879f0e36 0x17fa0c8c053011a 0x199c2a7864d0bae) (w 0x229c48f85330a36 0xfb43ae83710226 0x179c40b888f0e36 0x25ec02e80410322))) (q (q (w 0x18fc3cf87090f26 0xc029808d040a 0x17743338c3e83db 0xebc1dc83170a36) (w 0x10a440b888f03da 0x1e4c38481910bce 0x814001863f0f3e 0x1740208053011a)) (q (w 0x168c5df843a8323 0x25c05f825c83db 0x223c51c8033005e 0x5cc10688510d86) (w 0x1f3431889250e2e 0x16bc4c6891f05d2 0x23410280030abe 0x202a019c2d500a6))))) (q (q (q (q (w 0x305c16780c30132 0x247c17487cd0f46 0x25c314887306aa 0x311444781130d62) (w 0x179c21488170eba 0x1e4c4bd80030066 0x1e7c384819105aa 0x17402081ed0c7e)) (q (w 0xce029808d040a 0xbc358835504ed 0x1b0c0ce820d10a2 0x99c2f385af0e2e) (w 0x19c4333891f124a 0x157c0c882d50066 0x7b431f87930006 0x234102805d0082))) (q (q (w 0x21dc6e9402f80a6 0xce3338b530816 0x194202ec11f0e45 0x2ec25e82ad04c6) (w 0x10cc1bc40978186 0xd6404b871704b6 0x1b45e780990066 0x24fc3ec84f7065e)) (q (w 0x242c1f381e103ba 0x21146d0832b01e6 0x209404689d7038e 0x136c35f810301fe) (w 0xce457583128067 0x1c5c21980571296 0x2645e7896112d2 0x2efc31a832f00da)))) (q (q (q (w 0x24fc42287d909ee 0x1fc40f081c703ba 0x2094485803311a2 0x275c08180ff01e6) (w 0xce26d86bf011a 0x156c485848d1519 0x6ec0e1817b02ee 0x136c54086be80af)) (q (w 0x242a019cda10066 0x361421788590eb2 0x2ee1a38d1f10fa 0x2ec6ce81070e39) (w 0x1d4037890a8177 0xcc49840bf8082 0xc3584033826e 0x1fd2081c4db08de))) (q (q (w 0x20020b9c1030c76 0x216c02041918c4a 0x80e31388c283db 0x24c44b483131295) (w 0x976106804084b7 0x98e02980cb1189 0x22c2156c3b51261 0x9dc02042cf9012)) (q (w 0xba6312893e85a7 0xbee21b862b0075 0x221218bc627127d 0xea19cc101042a) (w 0x14c401d43758c4a 0xb3c1a981010f5e 0x20c4254803a86f3 0xdfe1a982a509ea))))))))) (q (q (q (q (q (q (q (q (w 0xca21c6c7c30081 0x3c419143bb8eaa 0xb3c1bf838a879b 0xdfc49f83791162) (w 0x245a1bcc8b106f2 0xb3e1678317862e 0x15da1bfc43706e9 0x11ea205c677178a)) (q (w 0xb9c2578ab10bbe 0x102c02089610872 0x23444228969078e 0x14fc2a3806d0fb2) (w 0x1c466185250a92 0x13d409d816d0c76 0xa9401d862506a6 0xb3e4588379059e))) (q (q (w 0x70a1bcc0f10581 0x29e04c80a707ee 0x1eba161c6730585 0x29a1fbc35301e2) (w 0x4ec036816d09ce 0xfdc21b83390bca 0x29e1a9848f0586 0x1e8419cc3530645)) (q (w 0x77c3e643f7886e 0x20e405387dc8817 0x20642af83530392 0x206420580af1012) (w 0xec31383f71012 0xfde45882cf0c4a 0x1792205c39906e9 0xb8413b443980e2)))) (q (q (q (w 0x9de410820d0b66 0xd4c0e4887f1049 0x29c3f242e1908a 0x157c1a981df0fb2) (w 0x1f62053c82510fa 0x29c458443f83be 0x1eba053c2cf07ee 0xd4c17080a70f42)) (q (w 0x13aa053c3f7059e 0xfdc053803b1106 0xec40484ea814f 0x20d43ec42cf886e) (w 0x22c416780a685c3 0x4ec48540a787ee 0x12e43df41318262 0x20ac5ed8852859f))) (q (q (w 0x36840e143f78a26 0x136c164874f0d8a 0x27c1908755014e 0xd4c3078679083e) (w 0x252223c43710fa 0x111c25f86130746 0x18ac49089d70d92 0x2c8c307867904ee)) (q (w 0x26941a9855f0fb2 0x10dc4b3887d0642 0x1d540ef8824812b 0x135a04ac325012a) (w 0xbb446142778df6 0x21140e4882485db 0x11be3138886888f 0x104a242c447127d))))) (q (q (q (q (w 0x203c4e8448f8c4a 0x29c176835300b6 0x183c269846f064a 0x136c0a880170cc2) (w 0x5ac5eb8339014e 0x6e420344a186a6 0x128439a8a290616 0x1f720dcc35302d6)) (q (w 0x2bc0d687e50962 0x21f43308886815f 0x128605384db0c4e 0x248417686610a35) (w 0x13dc05784a110c6 0x2be05383530372 0x13dc30b8bd700f5 0x1ee2478353194a))) (q (q (w 0xce421b803b015e 0x1ec05340af814e 0x1ee19c84370076 0x15a40e1815f0561) (w 0xd4c39a809f0ad6 0x19dc088841f07e6 0x136c23741b98672 0x1fec17689248563)) (q (w 0x19bc03d81b90562 0x10e203dc0a7015e 0x329427b883f0c2e 0xac445140af86a6) (w 0x2bc01488a28373 0x10dc01d80a70cee 0x21a2057c07b0672 0xc941a982b110fa)))) (q (q (q (w 0xac605386270642 0xbb60888bd1083d 0xd4c0a8883f0371 0x10dc01d80a709b6) (w 0x26941a7899882a3 0x9a42038151035a 0x5ac03e820d05da 0xc941a98bd702de)) (q (w 0xce403d80af0562 0x180458881b882a3 0xac40a884f710c6 0xc841928353014e) (w 0x2bc19c84370076 0xa439f40af80f6 0x5c0068013069e 0x29c03d80af10ba))) (q (q (w 0x2be17d833880f7 0xce20a8c1f510c5 0xd4c20341b986fe 0x2bc0a88325079e) (w 0x1d5424241f58672 0x1ec21b803b0c4a 0x10fc412420d8672 0x1ec3aa81b9127e)) (q (w 0x5440fa83211206 0x24fa0a8c339015e 0xaec0534095812a 0xec312809483eb) (w 0x54403d8339086e 0x1f415b4151841a 0x1f6106815b1882 0x1ec32a81b90129)))))) (q (q (q (q (q (w 0x1f20adc20d0672 0x29c26d882f09f2 0xa4492407d80f6 0x29c417807d0cda) (w 0x2bc451402982a2 0x1f619c84370076 0xd4c05384450081 0x19b44b0815b0052)) (q (w 0xce403d820d012a 0x24fa014c1b902a2 0xa603d80290372 0x18d402d82f70e95) (w 0x1d544128291098e 0x1f431c894b0852 0x6e401483530672 0x16e0dc893f014e))) (q (q (w 0xce420f81811619 0x1ee014887d06a6 0x15a4189804d1c15 0x210c40a87f102d6) (w 0x219c4b0894b014e 0xd4c31c863512d2 0x1ec014805b10fa 0xce421b803b0c4a)) (q (w 0x13606583748053 0x13446180df06e9 0x13601481050c4e 0x1afc01d862b13ad) (w 0x136c0148105009a 0x1a7c01d404d814e 0x16e01489d70c4a 0x277c31282c30075)))) (q (q (q (w 0x275c02d89251b92 0x245c0a9845b06a6 0x29c0268029020a 0x102026c0a70576) (w 0xd7c1ba405b80e2 0x246431c88c30b46 0x4140fa804d1242 0x277a026c0a70052)) (q (w 0x7d4490804d0816 0x191a014c029020a 0x87c525404d8f52 0x31424880ac80e3) (w 0x1cc13f82ff0502 0x1f601c898c80f7 0x5b204ac2730081 0x2646e040a78276))) (q (q (w 0x3602056c1c3037e 0x168c4a5409b8136 0x71c3de40af8b32 0xb8448540df83ba) (w 0x1f2c15780cc82a3 0x33609781390036 0x1f320adc6271071 0x1f820c0c7d90c4e)) (q (w 0x1f7a0dcc1d9038e 0x1fda0dcc1b90d4e 0x7d650d883d039a 0x8360f081d5100d) (w 0x3c400d81c7106d 0x71c2cb42698202 0x1ef2139c4f709c6 0x201c41b81dd00e6))))) (q (q (q (q (w 0x6c03987ba8503 0x4bc14081c703a2 0x5be0b58bd702de 0x5b403680df09c5) (w 0x5bc08282691b4a 0x60206fc34904e6 0x215408284e303ba 0xf9c036853d07be)) (q (w 0xf0a0b7c34901be 0x97a134c6270d7e 0x246437e863f0852 0x864134891513ae) (w 0x60404c8ad913de 0x59c08284e303ba 0x18e4024843302de 0x37c09a8349065e))) (q (q (w 0x3c415e880a8093 0xd240b380f18202 0x189c3df416f826a 0x97e228845708ba) (w 0x5fc1e685750759 0x189c48586bf01a6 0x1cc27a84f707ce 0x7e41ed8be881a7)) (q (w 0x1e7c37082c10aea 0x24840bfcc630b52 0x60460b804101a6 0x366c27b84e303ba) (w 0x1240b7805901e2 0x116c1a480df026a 0x212c1ba404982a6 0xf6a06fc04901a7)))) (q (q (q (w 0xb02078c53d0aea 0x3c4485802d805a 0x4d42408a8701be 0x1e840a9845b0692) (w 0x1a4c4a540df8092 0x22bc312884512d2 0x5ac31c84f50692 0xec3d083490c6a)) (q (w 0x5be06f80491096 0x116c421825f0199 0x97e097813902a6 0x54642281d102a1) (w 0x56a066c6270199 0x1cc111818103a2 0x4bc0af8151019a 0x116c1a4816f0272))) (q (q (w 0x37c024818d02a6 0x63412f8166819b 0xd2402487a1019a 0x1e440ea88368093) (w 0x4d409c812f1086 0xb40b340cd8092 0xb606683490202 0x59c0788a870f21)) (q (w 0x54c22d83490f42 0x116c02c817e81bf 0x24fc020834902a6 0x1f441a48167182e) (w 0xb406f881d03ba 0xc5a016c049019a 0x12441e802d020a 0x209431389ca805b))))))) (q (q (q (q (q (q (w 0x209206fc1e10f42 0x83413d804102fe 0x7840a9845b0656 0x37c0b3805903d2) (w 0x4be1a480cd005a 0x27c02b40d381a6 0x21143ec80f107be 0x116c27987d701a6)) (q (w 0x59c0f4804902a6 0x33401680df02d6 0x15e09786350692 0x15c1a4863b1921) (w 0x334024802d01be 0x212c174803a805b 0xb40e381d5103a 0xecc66a402d8092))) (q (q (w 0x7340fa81030fea 0x56a024c02d035a 0x124312884710ea 0x2d840a28bc88093) (w 0x1c9426b82c107be 0x6343cc84a50fae 0x15c1d0850280af 0x1bfa066c63b0092)) (q (w 0x37e0a280d38c4e 0x2bfa078c1030fe9 0x6ec00a819f097a 0xf4419f80471b0e) (w 0x1fa41ed412f8132 0x60409783430273 0x34c078801303c6 0x18ec02b80cd01be)))) (q (q (q (w 0x4e024818d005a 0x1263dc81e70fa1 0x18ec07881e71169 0x24fa009c013005a) (w 0x15e016801316e6 0xc3425b84bd0dd1 0x27c08380811762 0x5463d58d9c819b)) (q (w 0x57e42281cd1001 0x546016801302a2 0x4c0b5c1e30fb1 0x5be009802d1002) (w 0x5fe009802d1001 0x14f46d4808915fd 0x2641b983db0d12 0x1efa0e8c4c110fa))) (q (q (w 0x9041e88ba10112 0x18e41a18d870176 0x242a0eec1d10982 0xf6c217821110b2) (w 0x7440ee820d87be 0x21f410641d190fa 0x2a1c066890a83bb 0xd0c05d824117f6)) (q (w 0x74435781dd0c72 0x4bc15f83228177 0x34b409c83430a7a 0x21f405d80990ca6) (w 0x5bc0bf81cd108a 0x4e009805702a2 0x15e41281d91001 0x206c3138625018d))))) (q (q (q (q (w 0x15c07881d9103e 0xb400986390c76 0x206c00185288027 0x31e413863b0177) (w 0x31c016862500ad 0x5cc016805703b2 0x2002063c02d00ae 0x3f2066c02d02e6)) (q (w 0x9fc5a240f18c4e 0x3c435f40fd818e 0x303c15140f18302 0x1e645488d710152) (w 0xf6c0a2838f01e2 0x69c018840c8153 0xe3c3578701064e 0x3c431d80a881e3))) (q (q (w 0x3340f180fd0c86 0x692054c111018e 0x2ac0838285010e 0x1c0c0a4817b08ba) (w 0x6d40d440ab8a92 0xf6c217808706e6 0xa32078c4c107be 0xdcc56d80891742)) (q (w 0x367405680991b52 0x3c426080cf1216 0xc340448da8815b 0x130421780e5013e) (w 0x5dc07a81a681cb 0x3c407280ad01eb 0x2640dd40ad8fb2 0x69c3cc80d301be)))) (q (q (q (w 0x67c21640df831a 0x34e0c6879901a6 0x3960a28d870029 0x104431384d70e7d) (w 0x34c0d5808901ca 0x37c0bd81790542 0x37e07a80cf0982 0xc0c0d580d30351)) (q (w 0x130406f83db010e 0x68419e81ba81a7 0x10bc1ed809f061a 0xcec0de40df82ba) (w 0x37c06940e58382 0x31c06681e3015a 0x31c05688b30026 0x115405480cd03c6))) (q (q (w 0x1b5413b40ad8152 0x19ec063823b0f32 0x2b41f386350152 0x150c04c80e481a7) (w 0x1ba415185e502f6 0x1c9411d80d3097a 0x2b433d80c70f32 0xf9c31a80a90026)) (q (w 0x39404c80aa81a7 0x2ae0bd85430ffa 0x1b8c25e831109f5 0x8ec08880ab0546) (w 0x18d433d80c7005a 0x4c1f380a9015a 0x22cc3ec40ab81a6 0x3340f180a90156)))))) (q (q (q (q (q (w 0x2ae31c89368153 0x166c056c38f0ca1 0x2a449f80c70b82 0x2aa069c0cd03ce) (w 0x1e6c3c580d31c06 0x10449e82e5184a 0x24fc31a8943068e 0x3340f380130152)) (q (w 0x10bc15089d28157 0x7e410c8327112e 0x1b844ca84d51542 0x1e64631879f0f26) (w 0x24fc43583470082 0x78c02480c70716 0x24fc31a8943005a 0x3340f380130152))) (q (q (w 0xfa465e40d38156 0x24fc31a894301a6 0x34e06681e70152 0xc0c159831d1aad) (w 0xa1413f85d3010e 0x21ac49f838f0c7a 0x31c06985250b36 0x24fc01681e30092)) (q (w 0x3340f380130152 0x18e405940498156 0x79c054893f0092 0x4e0098347019a) (w 0xb4009862502bd 0x20ec1d9815a8093 0x7340248847111a 0x7d40dc815f019a)))) (q (q (q (w 0xf5a009c02d0026 0x1182016c8c50006 0xd72024c53f0a8a 0x13bc207814d06d6) (w 0x2d84278841d0092 0x1472024c1530656 0x314425940a988ce 0x1da2055cb610bca)) (q (w 0x2a2431d849f0092 0x1e7421286bb0e5e 0x105445285e90f3e 0x104034877b0b2a) (w 0x2ac2d6845b0b66 0x1262f2890b0822 0x2ae06580530ed1 0x12648580490791))) (q (q (w 0x1243af82cb10f9 0x31f43a040498822 0x1243c881e71b56 0x54c2f288810b96) (w 0x242c312841108b6 0x2ac0ed87908093 0xe9200dc01b0ea6 0x1794339801b0c52)) (q (w 0x115c22e87bf0ea6 0xa200dc11108a2 0x115c00d8c810dea 0x6e088845108ba) (w 0x1d7c055c0031215 0x1d4c02486f508d2 0x2ae05587528167 0x1e02063c8730081))))) (q (q (q (q (w 0x32fc3c880b303ce 0x1d7c024801b0e82 0xaec1f2401b8156 0x2ae0a9824c8093) (w 0x5f2059c44f0b7d 0x2403d40cd89ee 0x28e051814080f7 0x1d1a069c2cd05e9)) (q (w 0x5c11240df8666 0x3963aa82c8802f 0x52a078c59f0891 0x7fc0f7400d801a) (w 0x41e17e804081fb 0x102097c2070081 0xc14020413985de 0x52618380408283))) (q (q (w 0x1020a5c5b30081 0x16c4020414d8b5e 0x56e1a5804082a3 0x1020b7c3510081) (w 0xbc402041738612 0x5fe130804082fb 0x10203cc0790081 0x1d4020407780ee)) (q (w 0x1be037804080eb 0x1020c0c20b0081 0x994020419f868e 0x6d611580408343) (w 0x1020dcc22d0081 0x8d402041c1845e 0x776104804083a3 0x1020f7c20f0081)))) (q (q (q (w 0x8c402041f584b2 0x8261aa8040840f 0x102105c26f0081 0x9d4020420d84da) (w 0x1061388040841f 0x902108c245047d 0x91410b4223848a 0x896122835c842f)) (q (w 0xd6a115c2450b69 0x9141ac422d848a 0x189400d84dc845f 0x8c612e85808037) (w 0x160200dc01b1215 0x56c1a142358296 0x9400382528477 0x179a003c32b030a))) (q (q (w 0x9626d83eb06be 0x1a1c1288e0f0b8d 0x3740cb818f01ae 0x49211fc32b030a) (w 0x18f2092c90108d6 0x2a120c4db005e 0x10742c2424582de 0x18a412e424d8b9a)) (q (w 0x94e2d48595049a 0x168c12985f3125d 0x972129c41d197e 0x16042d385d506ce) (w 0x114c05989610afa 0x966129841d0b2a 0x2bc4b085cd007d 0x113c2ca825304b2)))))))) (q (q (q (q (q (q (q (w 0x52c311425388a6 0xd9a12cc1490cee 0x2c14555425f8cea 0x113c01f42618fb2) (w 0x1572132c47d08a6 0x2c442b98407079e 0x160c0d0817f03ba 0x32fc43e8453089e)) (q (w 0x99423e8477083a 0x22ec23f417f84be 0x46a0d0c41d097a 0x8ec468411b8852) (w 0x1644089811f0432 0x252c21485df0d3a 0x25a447985fe8477 0x11fc2b585670476))) (q (q (w 0x46c42289a51176 0x180c4a5842910fa 0x160a12fc76d095e 0x1c9c12f85d903ba) (w 0x1f644a5842904c2 0x173412c425f960a 0x9742c142598976 0x107423f817f04cb)) (q (w 0x11dc12f826482ff 0x94c229817f1a5a 0x32fc49884f71002 0x5fe12c8961083a) (w 0x26945d7823b12d1 0x1c9c3b6811b108a 0x1f645828261095e 0x46e4a5842910fa)))) (q (q (q (w 0x1bc00d80f909ad 0x5040d080c500ea 0x175442785d90236 0x9644b0817f08ea) (w 0x107465f893104a6 0x88a08dc4f71002 0x2c2c0e188b90132 0xc4c29c88451b3a)) (q (w 0x18d4377856912d2 0x234443e83450c1e 0x252c27b88011afa 0x32c4b3862d02ff) (w 0x35f4468887d0796 0x24c44a584f71002 0x7e42c041a1997e 0x98439886e10256))) (q (q (w 0x258411581a10fb2 0x10a412985cd0bb2 0x252c27b88010236 0x68620e8cbf1262) (w 0x161437081f90255 0x180c130822b0e62 0x15b404842238fb2 0xc62c18031042e)) (q (w 0x11fc018808f04d5 0x1f6411189610976 0x35f4468842904a6 0x252c27b88010236) (w 0x68420e8cbf1262 0x219c0bf89608063 0x22c1e58583042e 0xc425e808508fe))))) (q (q (q (q (w 0x46c6be88d10342 0x107465f893110fa 0xc64a584f71002 0x11fc042c08900ad) (w 0x13dc01888e9083a 0x9c090408b897a 0x302455082550442 0x1a42148a210db6)) (q (w 0x106c650408f82d2 0x23a048c9611296 0x1e24048408f944e 0x17344b082e5011e) (w 0x94c263808b0b82 0x234401888e91212 0x252c27b88011afa 0x5ac20e8cbf1262))) (q (q (w 0xc447484f71002 0x17340a5803e8117 0x2460458453089e 0x20040f180850fb1) (w 0x21601888e909ee 0x11fa08dcd2d02d5 0xc4474811b010a 0x114c20e84f71002)) (q (w 0x14940898688810b 0x1e640d5412191a2 0x25b4090875c82d7 0x486214887d180e) (w 0x18b4032817d173d 0x15c0af81e30fb2 0x2142ea884f12ce 0x200443e84530236)))) (q (q (q (w 0x24404588e909ee 0x22ec11840318062 0x196227814d007e 0x21640080ab06cd) (w 0x10e06280430181 0x32fc49884f70109 0x192042c031083a 0x1a3a032c453083a)) (q (w 0x2784226852503fa 0x302c34b81c30436 0x1145518a7506c2 0x269416a8b2312d2) (w 0x10c04c8baf15fe 0x25ec36e87d9108a 0xf447481d7038a 0x15c41286b30d6e))) (q (q (w 0x3e43cc8d690036 0x242443e895501aa 0x434400811f00d2 0x118c2ea884f09ae) (w 0x114c05989611262 0x199412984f700ca 0xc4042863911a2 0x384a01ec41d197e)) (q (w 0xad460586e50002 0x25a434b80b117e6 0x25ec350872f051a 0x1b6436f8397175e) (w 0x72c09588e9108a 0x1f640f182e7095e 0x255426384630112 0x2cc4b0890910fa)))))) (q (q (q (q (q (w 0x94c032806908a6 0x18e4468811f0cca 0x24c427b8801010a 0xc42c181f9197e) (w 0x107401e847f00fe 0x1fe0cc823e8003 0x1adc16a86dd14e9 0xc7418f8d6907fe)) (q (w 0x21144d284d701aa 0x15c41288e9038a 0x194498887d0002 0x199427b880104a6) (w 0x21465f863911a2 0xc401e858303f2 0x1d540b54001883a 0x78c0eb88e9104a))) (q (q (w 0x469684770fb2 0x13dc2298801010a 0xc63cc83ba8003 0x29a01ec0450185) (w 0x1e40b6406580b6 0x22e079801a810b 0x6a048c63711c1 0x29e2053c133025a)) (q (w 0xcc2055c14d03de 0x2c61e3811903e6 0x13bc059c2950385 0x1961ab80648183) (w 0x40608081810651 0x25208dc2090719 0x6a095c2d30486 0x70c0bb81791bd6)))) (q (q (q (w 0x129c3be412d837e 0x177c2d0841b0c1a 0x24fc26d88b48267 0x5460a8820e82d7) (w 0x2e9203dc08300f5 0xd5c507408380de 0x6400d416d8292 0x236a007c00f002a)) (q (w 0x13dc62a40158f1a 0x25346be88d28033 0x6066e6800e82ff 0x6020d0c4f10e15) (w 0x2e62788ac70172 0x77404381070565 0x175c0ee857e8303 0x16c03b86f4837f))) (q (q (w 0x77631a82028397 0x11320f9c16b124d 0xa4c2de40db81b6 0x24540f4802283fb) (w 0x246448f84ab0c66 0x1e744bd872f0c4e 0x774642863f0f26 0x8e1c586ad02a6)) (q (w 0x195431987331229 0x1fcc31f879312f6 0x8c0ee8c850c4e 0x776639800e8047) (w 0x83e0f380130fd5 0x8e01188bf15c1 0xa8a110c209115d 0x10c0618089013a))))) (q (q (q (q (w 0x12f425b82a28087 0xbc69b40438086 0x864580402f922a 0x18cc0178ae0813b) (w 0x3a011c0230c4e 0xea446142238142 0x24543f9859d0c6a 0xa431986271232)) (q (w 0x602011c0230c52 0x5041ff41818bae 0xacc23a84c28477 0x31604380c50906) (w 0x176a011c6310045 0x7e444b423f88f2 0x864163828d049e 0x93e33383a48487))) (q (q (w 0xe3c10985d714c5 0x13fc5c38a548427 0x3392129c7f3122e 0x2f341b18d1508da) (w 0x327401086870956 0x87c22f84170b8a 0x1e7c370870905ca 0x1e74397879312f6)) (q (w 0x169431f879b0f16 0x236c31a88c304f2 0x245448b86290052 0x246c477891f0c66) (w 0x1fca010c6270046 0x189c48b802103ce 0x8434f88da8043 0x189431386291246)))) (q (q (q (w 0x84319802e8043 0x189431389230c4e 0x3403981dc8043 0x2b8445f8020801b) (w 0x1bc03a85e48043 0x9740a580408047 0x12c0228a8e805f 0x1be43085e48097)) (q (w 0x5b203ac0ff1739 0x88c061416d8ce6 0x1e40b981dd98e6 0x4441ab83908447) (w 0x97e25c800e84b3 0x7760b98c7303ba 0x622132c35707fd 0x4b2134c5e305b2))) (q (q (w 0x444040808707ba 0x9b645f896884d7 0x127c25682230fb1 0x24846338b728447) (w 0x53a137ce090c5e 0x5342bf427181fe 0x9d6388893684e7 0x60213bc3b90a65)) (q (w 0xd40624181874e 0x20c0bb80230036 0xe9c13f8d570352 0x20e0888087020e) (w 0xa720d4c6710171 0x24840af8713163e 0x24fc40081e30fb2 0x9c213cc62f04de))))))) (w 0x9c636084db02a6 0x2b1c007427984f2 0x4fe338813f0666 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1013429227465842808),(1,139102516093015),(2,833250051756654632),(3,402911604102194940475851719217039901081608),(5,76170222711481077169332276),(6,42374030966153729232641629577207128116),(7,14631420108),(8,14228652096),(9,12281454644),(10,1139534415010627648),(11,77077212070959999209316404),(12,1013429777221664921),(13,9798992004),(15,25388475337673277540737030),(16,17114497145),(17,1080944184649654312),(18,76469022671121575190200375),(20,12953264180),(21,954846144130785364),(22,1139528365683712054),(23,8892123368331013423144),(24,7859182271294428389428),(25,9334768657760558972993),(27,127557577244821),(28,1157564208629350464),(29,138548733771828),(30,7674638251220450525319),(31,1062977070039736526),(32,8560081975006121230376),(33,594279228977908990835833241735),(36,68177841971287),(37,72543814246061062757687431),(38,1927609367239819324),(39,117661570228367),(40,138546787024920),(41,139103321989175),(42,999917878961823879),(43,85772108496961),(45,84121834545192),(46,4685936913316963606553),(49,1860056471602651158),(50,7969961819875551797288),(53,500914421684389411279827512961182669799440),(55,1080981019094564998),(56,257522660963008507887502041096),(58,7859236316688510296209),(59,84121834528808),(60,84122371432488),(61,7121222422059109458053),(62,139104395132992),(63,314319406581570298937352156050340425437263245955211270),(65,626470203692499852028565135400),(66,7969822186296669511720),(69,959350843269759108),(70,16979255381),(71,8539151965798574574463154324316185),(72,118210385723456),(74,8560118003803140194344),(75,626465668449712297201789632644),(77,115457101804704690242060335),(78,13208620918393929523287),(81,68009715093584563504480391),(83,87421443301508),(84,2150173130585465956271489454456860),(85,127007888285736),(86,139104059891764),(87,15435964521),(88,572017629506822169),(89,8486502182437828944022),(91,14094348370055435001918),(92,1153054010859249877),(93,1139528363938881564),(94,62871669594184056575164548),(95,657605269384003624),(96,69521425955105634350522518),(98,4868332958840008307124918115508360),(99,139104394575912),(100,1657456611449176161),(101,139103321989303),(102,8855450583508538564742),(103,846763051340308532),(105,58337718240857721156993156),(108,12101573063096387575833),(109,2292174755704676234238833057022001),(111,9445746394417134182484),(112,64382236586409380491083889),(113,1589840493960421398),(114,515044718680813022298518986804),(116,1396163716931985415),(117,1139537709519003701),(118,869298640253255708),(119,999886538988003475),(120,38387859380282902230523945),(122,846764151657357364),(123,1080981019094589574),(124,117107988783156),(125,846763051877277829),(126,51509734987502575441508606129801043986),(128,6936804518167793008680),(129,83571004596248),(130,117108257234996),(131,97318390079528),(132,21103644608692608973194863281422131204),(133,1153060609002577972),(134,117107988668468),(135,140204713058509),(136,163),(138,1396149973036507155),(139,7181353014),(141,84122572062760),(142,572010482681241625),(144,6937009983882979716213103311642649),(146,29962166365311062950629437164219190286562611134472),(149,574473698252265853157117050920),(150,549702807765550168858441203844),(151,95118829854760),(152,968358042658701432),(153,500916748117353100192416018915258127450153),(156,106114751782952),(158,572008833883758614),(159,9335137992517187469527),(160,106114751537192),(161,1148550411231813822),(164,132504104607784),(165,16175145000),(166,15638257704),(167,959348092544139288),(168,72846303856302561189494824),(170,1013429777355940046),(171,2150098843603716459575852614696964),(173,106115288719400),(174,103915459944500),(175,86871620124737),(176,549703714644382320567417708686),(180,12101528030948404568089),(181,15033172055),(182,9335137974920638832680),(183,106115287646248),(185,132503030603816),(190,97318524297256),(191,76170812957718852141391897),(192,1139505824017817640),(194,1491011),(195,12214509622),(196,13577312605487772336169),(197,981886983952621719),(200,10201571352),(206,15237582609869884022809),(207,101717106917416),(208,1153045214095122591),(209,103366442385460),(212,1139543211977138389),(215,111233277801785856627122193),(216,4685981958109330333737),(217,7047503000308706107540),(218,100617059360808),(219,138552894521446),(220,96218475716648),(223,139103791587368),(224,127005338427432),(229,689131016530862120),(232,127004801294376),(238,72845824128356207287140392),(245,140204712927437),(246,103366374359080),(247,11074052136),(248,72846082535910471099473972),(249,15034138720),(250,91820295004200),(251,9445872482560236716199),(254,13577312602188096708653),(256,977398225181523992),(257,116560447348790),(258,9335016377178527531072),(259,100616522227752),(260,101715093651496),(261,8560118009300832780328),(262,6789194543930004275240),(263,684600474036781108),(264,1035927981531652137),(265,9334845229949743407156),(266,11074052148),(267,774709854475821097),(270,9372022455321329352886),(272,963854438668599336),(273,4888600504397775294408518267445288),(274,864792845495762985),(275,10847144907794660253702),(276,129756667355188),(277,131957033582633),(278,833265996822650921),(279,864792845494951977),(280,127556502585384),(281,16980517057),(282,132504305827880),(283,132506654711860),(285,7121298999747529547816),(286,14647106643980540108804),(287,1135039063399112893),(288,1139477232621379639),(289,402926061241778478375598382145070604615721),(290,76170222711448091618607144),(291,819740898450915353),(292,139104395731117),(294,1085495067840979108),(295,1148557008301170740),(296,15385156547615750807578),(297,54502891636643133790848298896300081193),(299,4685968444013859758102),(300,9335137974920773050408),(301,9371981935014545596510),(302,11073388584),(303,1085487370991141009),(304,99137230411186905348096025),(305,1139534415145738326),(306,7121298999746992742440),(307,1860056472676524119),(308,13577375657531822956585),(309,77077212070959999410643085),(310,139104395182200),(311,968339897092415541),(312,968360241816076341),(313,129757875568680),(314,1139537160098857056),(315,15237582624166085402679),(316,968360239601033269),(318,1806001728584532012),(321,16980517052),(324,12987079838376689066064),(325,12987079847173117673559),(326,102266259734690),(330,15436669071),(331,17113743414),(332,77078356138423473780547741),(333,38387453524891682654838825),(335,13577348635934931648609),(336,1085469776657268881),(338,1139534415212847257),(339,107763750641812),(340,7969952812125265592372),(341,1135039063063625924),(342,14363033686),(348,138552828133500),(349,712789),(352,101166076821556),(354,1144046262788145329),(359,8892312543159427145848),(361,8560118009300698333224),(363,1144000075715584065),(365,12281905238),(366,12101609091893540757529),(377,138552828133461),(380,10201243672),(384,72844901872220064820994196),(391,38387859353261304466300969),(393,572019281996005463),(394,76169410960151399978074165),(397,103916265316404),(403,103365100077108),(404,846777896022474804),(410,279793189258058012312113192982),(416,1400689310483095607),(418,106115288719412),(420,101717107744820),(433,12101573075742046683204),(434,986392784616775839),(435,16912416821),(436,477898356109135971996419629198),(439,103364026212404),(441,8892267487368790024334),(444,828752501658509364),(446,8377090783557078043452415968731206),(450,307041168638452088749129302044),(451,307041168527758110209454997532),(452,103916399468596),(453,123159530381408),(454,101165002293288),(455,139100905775156),(456,9335137974922450845855),(457,1139514621251829917),(458,9335011874131072393349),(460,139104395730996),(462,1139516821147476115),(465,127557644099636),(466,140754468184116),(469,869299743725207604),(472,14228324376),(473,1013428127953821748),(474,117661972242518),(478,544992185599582233),(479,144295676237479092629783422816950273032236),(485,869299743725289634),(493,860288145685758111),(494,1148522919883980959),(496,1612358493171146839),(504,309519165997544756919495245870),(507,5172611198900231592598311581843508),(509,1477295590098141252),(521,14228062295),(524,933476915841682148304714448951),(525,111225861386506744732450857),(527,869298643609600052),(529,12618536782715201241110),(535,851275997957562420),(538,72241841050086835198615702),(539,139101174472756),(541,1139542655241158743),(547,86871888560225),(549,139104396042404),(568,129661279064764051601522700),(569,9298118361792853803060),(573,14429388902),(579,131955824771184),(580,314470926191660845255535288400),(585,1720444884026351671),(613,12885598272),(614,463918594066292758),(615,4401810305995681375456423547379846),(623,1004420928699408543),(628,58337201673478512206553228),(629,14228103288),(640,7859051652060552429701),(643,231451358846998),(649,8892267488468435869832),(653,139652204839033),(655,118761551667348),(656,42207877481547381159018756632776679560),(657,10920936392636995239961),(659,1139537157682937943),(664,1736829),(665,1860056472676524094),(670,855785096552194183),(672,139104395731101),(677,1148541615004549240),(681,1148540514217484408),(683,138553968279676),(684,126458065264742),(689,17047388286),(690,63476640706440619343634452076992585736),(694,959372835784204340),(708,4685968447862754230310),(710,4464607518978239553577),(731,1139543209829343394),(732,6936818032266821402764),(738,89464975227449398050234376),(740,1639378441399271468),(743,132506721820724),(744,14362320982),(749,1135039063399170237),(754,131951194325124),(755,1139537163924217958),(760,9445881516150320652447),(764,1139543209829318818),(766,1139514621251829812),(767,77380661375799826956148886),(778,38387564200831634093973529),(780,118761551274036),(781,138552693170260),(782,1085491219751608513),(798,1139533865389334624),(812,572017632124526662),(815,1139533865390080096),(832,1751936540138848260),(833,11437553313091718209561),(834,11601929385437355783842170190130058251726380957737),(836,549700692145365843257385468049),(837,1878015339741216787),(838,1823994134176776196),(840,3514711),(842,31435871731111196889497625),(843,1540300897656692758),(844,3547445),(845,227052842434582),(849,1751958533056086060),(850,1769972931565568044),(852,131955623403632),(854,116561118437440),(860,14363033720),(861,3547417),(863,139102583947384),(864,14228062261),(868,6789117975588439728263),(869,421971238626495623837783361260723659489286),(870,1540300898059345942),(872,1135033558257049705),(873,1022615248536987143355796742169),(875,3350823),(878,3481897),(880,3547433),(883,140204644991062),(885,1819512527466643500),(886,1139528367697559616),(887,117110337478708),(897,968361341596360756),(898,38387859393784905019613209),(900,3547447),(902,14942340130748496445506),(905,1013428127954239647),(907,9372085527150213128245),(908,3023159),(909,3547457),(912,139652339056725),(914,959367336615452819),(917,959370085729984564),(918,3481929),(919,3514697),(923,14610298737421724516418),(924,1697926885889548343),(925,89464532510094128935411720),(929,38387564029692099474825238),(938,106115556941876),(947,3514721),(950,3383655),(951,963856088674517057),(965,3481969),(971,3449209),(972,117108525670452),(976,86321931657268),(982,508966136084504593),(991,119860593524856),(996,11806488200064943972400),(1001,1139516820879081524),(1002,117111142981684),(1003,7859141733400089698356),(1009,1139514613868953628),(1015,869281050081263668),(1016,824242854582845560),(1021,123709353566260),(1028,118211795427380),(1045,631422264347052794260856381492),(1050,7969822186296333869108),(1056,7859209280796557885492),(1063,138554573168781),(1067,12101951383609444933640),(1071,210560637919254),(1074,4685909891719199383574),(1075,8892344059559316570164),(1078,959370085394522259),(1079,9334881253798960111668),(1080,123709353566356),(1082,1139527816062410804),(1083,140752589619407),(1084,139103791587380),(1085,140204712665261),(1087,1139511871331835956),(1096,631402014286158415111895785524),(1108,138552894521398),(1109,9335137974922853679266),(1110,123159731503158),(1111,963871485595402292),(1115,71939646448099337735315495),(1116,7121267462454033694772),(1119,17114833137),(1126,7010605008561659625614),(1145,227059285286982),(1146,14295400517),(1152,12101573076292473487368),(1154,140202833830042),(1157,80273342496888),(1207,59847953106113079178043527),(1210,108313439240333),(1213,3383639),(1215,628940642424331268322051145870),(1216,3383607),(1217,154485544902678),(1219,1396185707164590121),(1220,1720444884228038718),(1222,17181942001),(1223,9445746390018349588600),(1224,188574767759422),(1226,3383679),(1229,9445881522747457396856),(1230,69824827285535),(1231,1153045214363582623),(1234,869299742987010207),(1235,10921089541962360733732),(1245,1157494381789249600),(1254,1720444884026400827),(1258,227055460081686),(1268,9445881489759491457183),(1270,15503179896),(1285,1139516821281816738),(1290,1396185707835744294),(1291,42207532655818064223487422192606650504),(1292,628941247698974383220349649038),(1295,1540282755446136851),(1296,3449175),(1297,1720444882952609847),(1299,3449161),(1301,572008833883758630),(1303,262470492258846274375257702404),(1305,13614165527149926465544),(1306,3837346153530684653636),(1307,122060488827037),(1311,628940642424331266672783704206),(1312,2810167),(1314,572008834085085222),(1327,140202430685341),(1330,5645361291824506896504),(1331,16980082861),(1333,139103791587492),(1335,864776896872185881),(1336,105563586043929),(1337,257506036793989630105254789128),(1338,10920940892388331913241),(1347,716158662482231443),(1348,12101532530699741241369),(1351,72543814246061062355009672),(1352,986391683158745236),(1353,7010478906672111837326),(1361,10920981424784978264089),(1366,7674638264415529607304),(1370,846771848238760081),(1384,9335137974922451017890),(1388,59847953106111429574983815),(1389,855787295844065437),(1392,16913170553),(1394,8855473099851636269140),(1402,118761551700173),(1407,7674561686727914750087),(1409,15237582615368918556697),(1410,79172890468361),(1412,85769960562713),(1413,8191183131675536384150),(1419,9445818439365111021743),(1423,120410952949917),(1426,14429388854),(1432,1004420928095117432),(1435,1080987069898653895),(1438,1153027620096835647),(1439,14429438072),(1440,968361341193584760),(1455,12101532530699875459097),(1463,8892262985418564313228),(1468,77378373745326616365891759),(1469,10921224649951181832200),(1470,227053312335894),(1473,9445818439365111021713),(1474,72846488539946319787450513),(1476,4685909874125201203225),(1486,923341288241266833),(1492,1396151622303997977),(1493,1477290084553752584),(1496,936845489248256133),(1497,1585329197751713884),(1503,16980517089),(1507,140754468438189),(1510,227056064118871),(1520,6789108968389319204997),(1525,140204712665245),(1527,38387564200843728251985937),(1529,12101573076290526978065),(1532,8264713368152836989015),(1536,12618586375094706823190),(1539,1540278906014588953),(1541,4685981958660562739208),(1542,14497259653),(1543,16980222140),(1546,9445881505701805940886),(1554,25233924209),(1556,1153054010859307153),(1557,4685981958108659130390),(1564,123709353599129),(1567,9445881514501254660255),(1569,140754468479133),(1572,10330568524683177787400),(1573,13577312605488242237457),(1577,14093884491596093202487),(1580,38387195238940657437827113),(1582,14093884482798926438455),(1585,25233924137),(1586,1720444884026400823),(1591,2576128490155799620174094440783916),(1592,170434436251703),(1593,8892253978219175354504),(1595,11806425149670295044137),(1596,1459217412196442116),(1601,59243416400319521383055493),(1602,131956831363177),(1612,13208440776058102145062),(1616,12281954424),(1619,13909417045358889328681),(1620,4685981958661636341798),(1627,1540300897387995167),(1631,123709488275652),(1632,61147003104704681136571173945312116802),(1633,999917878961578119),(1637,17181941933),(1638,1860056472005386327),(1641,262470492037476332790507159556),(1642,116558434082840),(1643,13577312605488242360365),(1655,1860056472676524126),(1658,14647106646730057334788),(1660,14905541226988472623148),(1663,1157564208629153856),(1674,111225344855152482161532969),(1686,1013429776952729720),(1690,111225344864159681416372293),(1696,1261089810957910024),(1703,1153060604506030237),(1704,170437120548886),(1705,6494042131301458346120),(1707,76470978287233507569860753),(1716,10330568524684251570196),(1719,9298172442926566744188),(1720,76470978332271153245298836),(1724,8191286718314182787217),(1726,463918594066292761),(1731,8301967182756440096913),(1732,105563586232345),(1737,1157557610485874752),(1738,8228180198764080906376),(1742,824246153117728888),(1743,62568921720526025079791752),(1744,716156463525953656),(1745,86869472452637),(1748,1013432525396369528),(1752,752181411314696312),(1754,17113743462),(1763,9298240007364928577684),(1764,572019281996030039),(1766,1153054010859258061),(1767,986375740105851020),(1771,15503130678),(1775,38387564200843729392771080),(1780,936828446616649777),(1785,9408915957763271942264),(1787,1040401340964724767),(1792,123709488275589),(1793,111225861422538290866479152),(1795,12281905254),(1796,85769960824897),(1799,15495837029652341907482),(1800,963887428447404129)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2612788 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x248213dc27900ad 0x4fc29f85450032 0x1b0200cc62f09ea 0x4fe29f854502aa) (w 0x312c16a80970fb1 0x177c38a878707da 0x2bc1dc8277052a 0x18dc46884ef1296)) (q (w 0x18ec700813b1986 0x13d41bd8921019a 0x209400c813f12c2 0x9e404bc62f0033) (w 0xd9c137893f04f6 0x5f46a940cd967e 0x4fe10f894e8277 0x310c137c1db1049))) (q (q (w 0x200406688e9127e 0xffc53389a484ef 0x3845a0809906d2 0x21140f287d9072a) (w 0x23a41cf8961039e 0x18ec1168111019a 0x9dc01c8801127e 0x200449f826f019a)) (q (w 0x4e40ad8b78845b 0x9de1ea840482b7 0x9dc13cc1cf1089 0x23a41cf8d4f0272) (w 0x4b213bc0cd0222 0x299c2ea89a51662 0x1bc00481470ca2 0x9e4088839f10da)))) (q (q (q (w 0x33413b803911d2 0x76c49f4009927e 0x8b40048277904a 0x261b386c11002) (w 0x2342116c4991b29 0x55213cc0530196 0xd9a0aac53f0a8a 0x33413dc8e904f2)) (q (w 0x19404540098012 0x2484100814f181a 0xd9a032c15309b6 0xf9c03e408b854a) (w 0x53e5b787be819b 0x13a2140c1e711d1 0x2d60888369016a 0x2692142c1110519))) (q (q (w 0x4441c9428d8222 0xa4e088842e8523 0x107a14ac111099d 0x444505429d8222) (w 0xa9608885fc8547 0x2b42157c1110fad 0x44441542b18222 0xade08888408567)) (q (w 0xf6a15ec1110795 0x44443342bf8222 0xb260888d4e8587 0x1a22165c1111ae1) (w 0x4442fc42e18222 0xbb60888d5685d3 0xf72177c1110755 0x4441b442f18222))))) (q (q (q (q (w 0xbde08885b685eb 0xc02150c1110541 0x4440b042fb8222 0xbf608888aa82c3) (w 0xe420f8c11103e1 0x44444842ff8222 0xc1608888b88603 0xa62072c11101c9)) (q (w 0x4441fb42998222 0x4b6088812c860f 0x23a2088c1110485 0x196317800900ca) (w 0x177c10f8a330311 0x137c26841898b4e 0x2ca121c13709de 0xa6c1d7824309da))) (q (q (w 0x4dc31b894b0bbe 0x248410089610b4e 0x368c26d800902a6 0x9a2059cb25127e) (w 0x2ca09bc9870e32 0x20940328b3f0c5e 0x20940f0893e80cb 0x22c474406580ca)) (q (w 0x25c4b3408b8012 0x2cfc00480650c5a 0xd9c03e80650116 0xa8c01a80d280cb) (w 0xbf42048167041a 0xd60a4807903ee 0x25a2045ce0900c9 0x131c00486330032)))) (q (q (q (w 0x24fc03286c106ce 0xb9c0c440198116 0x9c400c406580ce 0x2f8448540098012) (w 0x16e414240198d92 0x312045c13b0522 0x22c1488107025e 0xdf204bc0810276)) (q (w 0x10a42ef876d013a 0x9e45fc894a813b 0x2ce004893101d6 0x14b428685150d09) (w 0x259c05988e8818b 0x15a059c96912c2 0x1dcc14786910242 0x25544c483e119f2))) (q (q (w 0x34e40080091262 0x3dc21081ef1905 0x1c9401181451b3a 0x3dc0c082e081ef) (w 0x2fbc06987d881ef 0x2cc2ef89cd01b6 0x14dc3868539108a 0x252c4b088010626)) (q (w 0x24498896701d6 0x34e484895512d2 0x289c13080f700ad 0x149421480d30f62) (w 0x1afc057805d11a2 0xc4c29c88450166 0x3ac4a589611002 0x25a4004893112ce)))))) (q (q (q (q (q (w 0xb8447986d881a7 0x106c02b828f0e76 0x23c3ec87890266 0x242403482e51bbe) (w 0x14dc29284290576 0x2114057805d11a2 0x252c40083130a72 0x24498896701d6)) (q (w 0x25a44b080b301a6 0x1e1c69a8362811f 0x129c3b9876d0e5e 0x10a42ef808f0b16) (w 0x259c075894b015e 0x24498896112d2 0x23c29a8312811f 0x25844b380eb1296))) (q (q (w 0x23e004893112d2 0x47c1e2821b0669 0x18b404740b385b2 0x2fac13c8276811f) (w 0x2004474808f12ce 0x36e000851e81a7 0x79c069c62d01a5 0x297c6f940eb9002)) (q (w 0x76441282c903d6 0x199c66582f1187e 0x20041b381cd108a 0x3ac49f808f01a6) (w 0x34e1b3807d011f 0x3ae22784b5131d 0x24fa07bc0010c39 0x154c14c410784f6)))) (q (q (q (w 0x2fc0ee410f821e 0x4ce0f3893e825f 0x34a09dc80101a6 0x28dc3df414580ae) (w 0x46e641819b52 0x57c33880eb0302 0x23c4b386bf028a 0x18b409d800901a6)) (q (w 0x4e41518402811f 0x34e33489e907b2 0x744142839d0bc9 0x2ac2c98a6b0382) (w 0x7d40b340eb829a 0x2ac07585931b42 0x34c42240eb829a 0x4ee296852f12d2))) (q (q (w 0x111a0a2c7f102cd 0x6a0c0cbeb01a6 0x3ac2c980f303a2 0x95a075c0ab029a) (w 0x4ec35f80eb0bba 0x37244a5808f12ce 0x3ce4b080091262 0x1a2c0c9850502e9)) (q (w 0x9f437586bd0d1a 0x286424a804e8277 0x6fc14680f3009f 0x157c0a680ab1b42) (w 0x6044b48dc91296 0x24c404789670d7e 0x23a400289610012 0x116402540f3811e))))) (q (q (q (q (w 0xdb4068818b1216 0x3ec0a0823b02ce 0x3fc1cf81a700f2 0x7240e988250fb2) (w 0x23c00280f3108a 0x259c35f88e90abe 0x288c0ab404b8012 0x25ec4ca869b143e)) (q (w 0x26441e0813a81a3 0x1d8414586cd0e92 0x14b40fd81ff01a2 0x275437940d1826e) (w 0x14b421580d10632 0x3a4068831881e7 0x13943a887090d32 0x25ba068c52d01e6))) (q (q (w 0x3841768da10472 0x664412839f01f6 0x1e1c0d7828b0fb2 0x169c36c87270ec2) (w 0x109403180f381aa 0x13344a586bf011e 0x24c44b381ad01a2 0x4ee48489550012)) (q (w 0x6646d083951049 0x6bc145804f0fb2 0x1e2c3b080f3075e 0x25ec4c886e10e5a) (w 0x4ec27287510e9a 0x252c2d386bf011e 0x3442968655099a 0x24c44b3855f035a)))) (q (q (q (w 0x258448489550012 0x23a4266894b13da 0x12e02580091262 0x3464b48dc91c0d) (w 0x24c402588d10c6a 0x252a025c9610012 0x2fac4b48dc91bee 0x12c42281c9104a)) (q (w 0x244b3893111d2 0x12e4b3807d12c2 0x135c0d2839b12e9 0x12a079c17710da) (w 0xfbc55a404b8c5a 0x211409382968277 0xa8a069c96701a6 0x55e20184070272))) (q (q (w 0x70c0dd8509007d 0xa8c32482d10bee 0x126c24b81c2807f 0x55c01f83ff058a) (w 0x6fc146804f01d6 0x211401fc6bf029a 0x25a46e4894b024e 0x259c49880d312c2)) (q (w 0x24047855f0226 0x3ae0e58166809f 0x37244a5804f1bad 0x24c4069896912c2) (w 0x74c3ec404f8012 0x5b4422803501a7 0x259c027803904b2 0x14025811311d2))))))) (q (q (q (q (q (q (w 0x1e40794035811e 0x209407f81670396 0x23c28885191242 0xd63168034809f) (w 0x175414283650f7d 0x367c151865114ce 0x193a079c967142e 0x157c07983f907fa)) (q (w 0xfbc5e340f392ce 0x1f6407983f5051a 0x2114089882503be 0x12c1a688d1024e) (w 0x24c44b3808f11d2 0x31e43d640f38012 0x1a04328871f0b82 0x175c049401d803a))) (q (q (w 0x740abc6510baa 0x4a409189090fb2 0x3fc0d580350576 0xe7c04789310096) (w 0x259c00486bf11d2 0x5d650b82ec82db 0x1b8412886cb04a9 0xa2c3b587630e12)) (q (w 0x1f640b6806705ce 0x4a409189551212 0x69c0b880350b4e 0x12c1a688d101fe) (w 0x23a41cf808f1262 0x5c64b380090d7e 0x2d417683d5142d 0x157c07980ff02e2)))) (q (q (q (w 0x234409388450226 0x23a4498804b069a 0x244b386bf011e 0x134a079c96912c2) (w 0x23c079816502c6 0x3ce00489670d7e 0x19a443d899b0bfd 0x211408980f302c7)) (q (w 0x12c1a688d1024e 0x24c44b3808f11d2 0x26344b340f38012 0x18b44b380f30072) (w 0x4ee09d828c81e7 0x1be44ca86dd0ac9 0x7fc07383190de6 0x143c39b823d00c2))) (q (q (w 0x1962073c52d0a2e 0x620b2c5e1084e 0xe7c07f816d10da 0x259c35f80f30226) (w 0x24c40258127108a 0x5b604788e90012 0x14b42d3816501cd 0x2554484816d104a)) (q (w 0xd400489310096 0x59c19689a681cf 0x3f418c80d50cba 0x1b8434c89951446) (w 0x2ecc3b587610e12 0x2554296813701ce 0xd42d380f30226 0x24498804b0246))))) (q (q (q (q (w 0x58c4b44035811e 0x24c40938845006a 0x2584025811311d2 0x24c201ac00912ce) (w 0x24068c96101a2 0xd4468863501cf 0xbfc1b340358c5a 0x24c4093884502c7)) (q (w 0xac44b341658012 0x23440b6c62d11d2 0x12c079803502ca 0x7f41c2403591d2) (w 0x1d344c8878b0782 0x25540cd804b89c2 0x169c255852d006a 0x23444b08005026e))) (q (q (w 0x24c404788e9069a 0x38c14589690012 0x25a44b080091262 0x31632280c481e7) (w 0x1f62079c62d01e5 0x23c48480fb003a 0x6aa00ec03506e2 0x259c00e80ff02ae)) (q (w 0x209407981230252 0xdc400289610336 0x234415d8921006a 0x24c404788e9069a) (w 0x1b40ba40fb8012 0x179407d80b50276 0x209407f886d003a 0x248401a83710336)))) (q (q (q (w 0x157c4ce88450576 0x44c002896912c2 0x234407981290246 0x24c404788e9069a) (w 0x159205ac9670012 0x1bac07e868d00c2 0x26543c58a2303fa 0x1d843b287090dc2)) (q (w 0x12ac296828b0ed6 0x4a409181370b4e 0x3142f0848880c3 0x2d41bb83810c8a) (w 0x12ac2d380f300c2 0xd44aa890912c2 0x14004893112d2 0x23c474834d11a2))) (q (q (w 0xba41468b16800b 0xd41b880390492 0xd34468899d108a 0x23a4004893112d2) (w 0x4b2002c005011e 0x141b340b5851a 0x21b46d080ea800b 0x2a3a062c08f01fe)) (q (w 0xa140c582cd08b2 0x8ec043816706da 0x211406980790282 0x6ac0d380ab018a) (w 0x23c0cd882501fe 0x157c01a837111d2 0x252c15d8921000a 0x2449889611b92)))))) (q (q (q (q (q (w 0x18c49840ab92d2 0x44c01f40638012 0x25ec65b884500c6 0x37244a580050ec2) (w 0xa2c047855f11d2 0x24c44b489610156 0x13a01fc3670012 0x2a4411182890366)) (q (w 0x24841c1882501fe 0xebc32e87b50ece 0x23a40a4808f07fe 0x14b4002803506e2) (w 0xaec01f807d12ce 0x13e004893112d2 0x8644a5807902a1 0x74c19b84230fb2))) (q (q (w 0x28840278845024e 0x19743db87b10e12 0xfc0a483ff075e 0xd41b888e9011e) (w 0x2449889690a5a 0x56c174403f800a 0xe647489670072 0x1f6403c807b0289)) (q (w 0x18bc49081d301fe 0x9941e982bd108a 0x52401c8383104a 0x23c01f88d101a2) (w 0x2401a837111d2 0x14b40254039800a 0x66c09b85a70956 0x24c401a803912aa)))) (q (q (q (w 0x55a01fc9690012 0x48c0948019003a 0x21b40d5803f0226 0xdc40cd882501fe) (w 0xaec4908005006a 0xe4047899d108a 0x259c4b480091262 0xa2c03080e2803b)) (q (w 0xd44aa8909003a 0xe44b480091262 0x21140b189610c5a 0x24c44b488e9133a) (w 0x234200ec0050012 0x23440b6801d01ce 0x193a002c005003a 0xd41b886551376))) (q (q (w 0x16316800512ce 0x123456c80ef0bc9 0x7040618a8f0916 0x27c03c809702fa) (w 0x2a1c00c401d85da 0x209407f801d045e 0x211408987d903c2 0x75443281e91296)) (q (w 0x25a4195808f1b92 0x2449889670d7e 0x157c00283e712c2 0xc6400f8440803b) (w 0x10a45e686f30e4e 0x1ddc2d58a34803f 0x109452282270dae 0x7e400f894b0b26))))) (q (q (q (q (w 0x135c20a814b0082 0x144c10e82c7093e 0x1e40ba8287056a 0x7a43ec817305da) (w 0xaec195852d02a6 0x48c089801d0c06 0x1afc07f88650252 0x21140f0882512ce)) (q (w 0x24498855f133a 0x23c4b4800507ce 0xd60f487d8803f 0x21b454881cb03ba) (w 0x3fc00e801f06e2 0x78441289670d7e 0x24498899d108a 0x7e0478969000a))) (q (q (w 0x2f8413f82170895 0x252c01a80ff05da 0x209400f8c59045e 0x2674089884503c2) (w 0x24c41f3808f10ca 0x1afc4b480050656 0x18b400e800912ce 0x7406888d0803b)) (q (w 0x784002401f8012 0xe60398a64806b 0xc541818c73029d 0xfe04780ff1b9e) (w 0xfa020c3df0a41 0x233201fc00507ce 0x242c15f82850132 0xbb401f8081010e)))) (q (q (q (w 0x3fc39280390082 0x1f6409a82bb1242 0x23c0ea81e9108a 0x24498801d11a2) (w 0x2094002801f0abe 0x9ac045401d806a 0x1afc019808301fe 0x224045401f80f2)) (q (w 0x7c04180ff0aa6 0x1f641b380790d7e 0x23c0ea884503d2 0x157c0048005003a) (w 0x2a4a00fc035104a 0xbb400c83e3013e 0x21140f487d90066 0x741f3822f03aa))) (q (q (w 0x1afc07f8005003e 0x23c01a88250012 0x7e1b3801d0c6a 0x23c52f807903b9) (w 0x7c01a8825003a 0x75442281e90fb2 0x3bc00c4041800a 0x20401f404b81fe)) (q (w 0x7a43ec808f00e6 0x140ea8845021e 0x7401a8825003e 0x154c04481a4803f) (w 0x3684485804b02ee 0x23c07f86c9003e 0x1f6401a8825003a 0x8bc0ea884503d2)))))))) (q (q (q (q (q (q (q (w 0x104c00283e70082 0x72002c0091262 0x41c002c0050c6a 0x2bd469684c4803b) (w 0x21144cf857710ee 0x13dc412801f838e 0xd60478005127e 0xd8c304846d1981)) (q (w 0x1c9c3c3856f093e 0x99c29285350a6e 0x252c12d80af0bbe 0xd433d86410e2e) (w 0x242415d892109ee 0x241f3893112c2 0x25a4002893f011e 0x13dc00f4035803a))) (q (q (w 0x2449882bb1242 0x260478005127e 0x2094004866706cd 0x1449f8035003a) (w 0x23c002893f1872 0x2efc1b340098d82 0x16002893f0012 0x262d0842900e1)) (q (w 0x7604680150cbd 0x7e423899d11a5 0x2402002c6290009 0x253201ac05f004e) (w 0xc40d403f8bce 0x128c16e4041904e 0x37c3e2404b884e 0x13c426386750196)))) (q (q (q (w 0x13c20a8bf2809f 0x14c471404f997e 0x45c4ae895918ca 0x98c46e405f8b76) (w 0x1e4c4ca809a80c3 0x5600a892280c7 0x2352030c0611265 0x110a038c0530196)) (q (w 0x1ce517873719ea 0x1824305849f1bd1 0x14c06588ce80f3 0x231431988d480f7) (w 0x206373896a80fb 0x20e476863311b9 0x207a016c02d11a5 0x249a044c94d04ea))) (q (q (w 0x5448b406180c2 0x18cc03889428117 0x24ba038c08100c2 0x15546bc408d890e) (w 0x25e0be8aac811f 0x5202fc05f1271 0x18f403086270006 0x1c603880828137)) (q (w 0x27e41486331035 0x2492055c0211249 0x3a062c0210e42 0x31a065ca91173a) (w 0x1440440d1800a 0x14082811a81a7 0x38e2ef858c81bf 0x1942073c5a9061d))))) (q (q (q (q (w 0x39c01f844b0636 0x22bc1a485cb005a 0x8842638029040a 0x14069803b0006) (w 0x3ac45f893481d7 0x14069803b0006 0x2b600280ac81d7 0x1e2c68a85c10ede)) (q (w 0x16a4255863f0f36 0x131c1028003125e 0x3bc3fd81f281df 0xa4001822101d6) (w 0x3ae00280d30076 0x2b62e580ad1c11 0xa433e83a51c11 0x1405686550abe))) (q (q (w 0x9aa077c26d015b 0x2e740d580330aa6 0x38240028105071e 0xb9400480670fb2) (w 0x37c0ea88450956 0x18d446880ef12c2 0x25a46da80ad12d2 0x7ca019c931015a)) (q (w 0x14082803310e2 0xec06980eb11d2 0x200a019c0050052 0xfa01dc03303ce) (w 0x1b42056c3bd0c62 0x76441340eb8c6e 0xcc40189330766 0xee002803b1282)))) (q (q (q (w 0xa1419383890081 0x31240e080d503b2 0x301c212843d0b26 0x1c1c1a086910bba) (w 0x6743c983310c7e 0x52c1de803f046e 0xee44c1825d09b6 0xcc401803b023e)) (q (w 0x1ce431f403f800a 0x1c144b140ef8bbe 0xcc401803b007e 0xec26d80ac807f) (w 0xfc4b580331006 0x18c43698792807f 0x200c01d817f18c6 0xfe01f832b0066))) (q (q (w 0xfc056c0130059 0xee002803b09b6 0xb4c02384730581 0x9740a581490416) (w 0x1c4a01fc00502de 0x3ce66b8047893e 0x1ac70184a70b91 0x1bc43bc81d705d6)) (q (w 0x18c07986a50d46 0x124c42381db1282 0x256440185df0162 0x265407588270102) (w 0x30943cd878b0f26 0x24cc12e816f0062 0xec475803f12c6 0x253445480050066)))))) (q (q (q (q (q (w 0xc9a01fc9330c6e 0x209c07680eb8f32 0x148c0fc88eb03b6 0x14631879f0dc2) (w 0x25046c981a081db 0x87c341884701da 0x6dc631879f0e12 0x204499803b1006)) (q (w 0x38a076c03f0066 0x6dc4b180e38b4a 0xfc499808101da 0x101201fc9331152) (w 0x206002875505f6 0x1040eb8c290fb5 0x149406a8d930102 0x27546b4828d1282))) (q (q (w 0x25ac35d801f1606 0x8dc318879f0f26 0x47c122817f18c6 0x136c005834511a6) (w 0x200c01f803b11d6 0x492040c0050066 0x1a42d2828b03b6 0x58401e40ed8096)) (q (w 0x35bc2a680a11b0e 0x2a4406580e10276 0x10201ec0050eaa 0x3b44a0803d00fe) (w 0x2434263801f0d2e 0x1d9c3cb879512b2 0x25ec074879b0f16 0x1cbc02587090f26)))) (q (q (q (w 0x1aec6b480d50f3a 0x9142d2863f0f3e 0x2c1a288d3023e 0x1f6c2ab800509b6) (w 0x1cbc3c5817f035e 0x1e7c3ce879b0dc2 0x2044b185a50c7e 0x136c122800b068a)) (q (w 0x23ac0198803007e 0x1ce2005c0050076 0x18dc3fc401f8bbe 0x18cc40287ed003e) (w 0x1ffc61280030fea 0x10dc0b781a28077 0x974068803b007b 0xee00280330016))) (q (q (w 0xec01fc63b0fd5 0x2c00180330fea 0x14063800a8077 0x19f41d2881c8083) (w 0x7c40f404b800a 0x12c1d988230c6e 0x18cc31f81d903ce 0x321200fc00507ce)) (q (w 0x76404f40818c6e 0x7c0f389430766 0x34404086330006 0x7e002803b0016) (w 0x157c33e83a514e1 0x18cc12e803d000a 0xf446f40c7800a 0x1aa076c00504ba))))) (q (q (q (q (w 0x124c0318833008e 0x10542ef8bf30162 0x14c65f809111ce 0xc063805f01da) (w 0x1cbc3c989950c66 0x18fc3cd878b0f3a 0xec00580d10102 0xf40414047803e)) (q (w 0x2c001801f008e 0x83a00fc00504ba 0xecc1234047800a 0x11e0028047118e) (w 0x18ec023803d1179 0x9740058033003e 0x186200fc0050076 0x294061405f800a))) (q (q (w 0x17c011856b02fa 0xe94176886d01c2 0x2ec3e78799071e 0xc49781d903c6) (w 0x20ec0f38927000a 0x30943cf87091752 0x206a031c003125e 0x26c0b7887503b6)) (q (w 0x131c0208063040a 0x7c01d800b0006 0x4c102403b800a 0x7c01d802d0fa6) (w 0x1400584c704ba 0xee00280ea803f 0x614615810919dd 0x51c04740418656)))) (q (q (q (w 0x1e64381806f0196 0x140094063800a 0x39c1cc87ec80d7 0x18cc40286370ff2) (w 0x87c64c406f800a 0x1db431988050ff2 0x1bc3ff863f0f26 0x2c01f86370b52)) (q (w 0x29ba01fc033003e 0x14195822510ea 0x1be00281e70732 0x22f2040c1e7007d) (w 0x20403780838c76 0x7c01f80330466 0x11b4020406f8016 0x177c4808035053e))) (q (q (w 0x148c0fc803b1046 0x1cbc370879300d2 0x1e7c0f387e30f3a 0x1e6c3c580c903b6) (w 0xd600285a90c7e 0x207c48084150fa9 0xd431b80051292 0x1e74397806903b6)) (q (w 0x11a01ac5a90c7e 0x10601a803b8c76 0x15b43ea8857119d 0x18ec4084047800a) (w 0x104041804703b6 0x1e743978069006a 0x27a01ac5a90c7e 0x240420a87d503b6))))))) (q (q (q (q (q (q (w 0xcc0378035011a 0x1cbc034800b0006 0x16a401f863f0f3a 0x207201ac005003e) (w 0xf9c0ec822510ea 0x42a020c0050656 0x1402088df19fe 0xd141778400808f)) (q (w 0x33fc037c2f7086e 0x11c463806b11be 0xfc01a80330352 0x11e002800b003e) (w 0x18dc41185330111 0xee40ec80410766 0x142d4863f0f26 0x45430280068083))) (q (q (w 0x4641e380b102b2 0x3643e88063107a 0x24f41fa8415035e 0xe3c1d287d50096) (w 0x131c0c683b310ea 0x1aec38480690c66 0x1e74397879f0dc2 0x16a431f879b0f16)) (q (w 0x181c03c4007800a 0x171441980991512 0xaa466184150bbe 0x2440e287c702aa) (w 0x204c0d784f1197e 0x1b8403488e711be 0x1e2c3ce872f0f3e 0x1c2d4863f0f36)))) (q (q (q (w 0x18dc49b4007800a 0x1c029893d01c6 0xfc00580330082 0x1e0238035003e) (w 0x1ea01dc03b0105 0x1c01d88ad009e 0xd43ce872f0066 0x7c2d4803f0c7e)) (q (w 0x1f2003c0470016 0x18ec31b8aa3027e 0x1c046807105ca 0x1e7c3708035008e) (w 0x18cc2d4803f0c7e 0x1e00f800b0006 0x206c2a0822510e9 0xc3fa832b03b6))) (q (q (w 0x19cc0374035800a 0xd401681e7040a 0x131c00187f5003e 0x1401980070016) (w 0x206c3cc84d8805b 0x1a448081db082a 0x1e74397855f09fa 0xb449785a50c7e)) (q (w 0xc00387f5003e 0xb600280330016 0x89443a81d91035 0x98c01987f50656) (w 0xc016892700c2 0x1400f80070016 0x1c0168061015a 0xe002800b0006))))) (q (q (q (q (w 0xcc400400792ce 0xc140800b8006 0x974003803d003f 0x14c6c4402d800a) (w 0x2344016893f0766 0x1c001863b0016 0xecc02b400b800a 0xcc474801f127e)) (q (w 0x18a016c0050006 0x20944228213051a 0x76c0e782d50fb2 0x10dc4a5818900ca) (w 0x258413c893f00d2 0x2004066863b11a2 0x1c016800b0066 0x2cfc31b80050006))) (q (q (w 0x367458540078006 0x67c0f686ef054a 0x149429c88d1108a 0x25844a5831300ba) (w 0x28a005c005177e 0x69c06582cb0046 0xe3c02f886d052a 0x1f6402b8799000a)) (q (w 0x21e44ce81e3108a 0x18e40a688d10462 0x79c49f8bbf0016 0x1c49880331002) (w 0x2e002800312ce 0x7c49f824f1611 0xcc400800b12d2 0x1400188e912ce)))) (q (q (q (w 0x7e6be8db48017 0x1ac112887500ad 0x23a4005803312ce 0x9ba005c0050006) (w 0x13f413c893f00be 0x20044b3800b04f2 0xe00380030066 0x642003c6770171)) (q (w 0x23a2005c00301be 0xa40c8402d8c4a 0xd631280028067 0xee00180d30ba1) (w 0x5ec2898c73059d 0xf60de8a3f12fe 0xa842c9811115b5 0x10d4116843105aa))) (q (q (w 0x142d682370196 0x10541fd8592807f 0x16042f682390a26 0xf401f831b0526) (w 0x2a1c01c80190132 0xf600285ad020a 0xfe00282150a01 0x10d421888b71429)) (q (w 0x2eaa020c32b0196 0x92c20a8593093e 0x16042f682390a26 0xdc418d829307da) (w 0xcac2d6803d0082 0x6c00c83b90caa 0x4145438039007e 0x191468a4019800a)))))) (q (q (q (q (q (w 0x169c255828b18ee 0x252c412801912c2 0x1e2c3b38c5903c2 0x1c6c38486e1144e) (w 0x1ed442287d90226 0x4f43db87b10f66 0xee462e862503d2 0xb4001899d0a5a)) (q (w 0x143fd40198006 0xec00c816b005b 0x2e00181910016 0x6600287550195) (w 0x1400180330015 0x9cc11f85808017 0x9740018641029a 0x4e414e4033800a))) (q (q (w 0x330c02a81a3041a 0x31cc12f4039800a 0x2a1c00d806d060e 0x414159800d014e) (w 0x24c2006c00514be 0x7540f9403b8c66 0xa4474802d09b6 0xb8c004403d800a)) (q (w 0x3822020c4ad00ce 0x25a402087d9001a 0x36002802911d2 0x36d2023c0050745) (w 0xf44228969001a 0x2b62006c4db03e6 0x84457f8b9d166e 0x1460a826b0526)))) (q (q (q (w 0x107418d85808097 0x6c025855300ea 0xfc6d08a8702ce 0x2411587d900b2) (w 0x41419585870082 0x78441286410cfe 0xc26d81f30956 0xa4474896105ca)) (q (w 0x25a40068db5000a 0xec016803d108a 0x2c06f803512d2 0xc0401180968013) (w 0x142a78799002e 0xc00481908017 0x3607c82c08013 0x5e002816f0061))) (q (q (w 0x13c427782b70581 0xcc6e3402d800a 0x974001864104e6 0x22018c0050f32) (w 0xee01a893f03ce 0x1645828173005d 0x5c137402f800a 0x2449f803b11d2)) (q (w 0xee002803504ba 0x23a401ecb090011 0x258401d83b3000e 0xfe00280351262) (w 0xec00283b30079 0xb201ec0351262 0x46442285490072 0x140b784f10226))))) (q (q (q (q (w 0x15245a080c0805b 0xe61d783c7108a 0xb401c885f1311 0x18dc4a5863312d2) (w 0x303401f803d11d2 0x24498803b09e2 0xb6002803504ba 0x82a006c0050019)) (q (w 0x5241d182d31b62 0x9740b7800d0296 0x173c142403d800a 0x17c43df89050306) (w 0x2114335854b0286 0xebc1dc83b712d2 0x2a44097403f800a 0x10600287990e56))) (q (q (w 0x5741988a410241 0x54c0af80570082 0x1408f81e30fb2 0x93401f8009005a) (w 0xd401d814b04ba 0x2a4220404b800a 0x2df43d287270c8e 0x7040178593084a)) (q (w 0x10430883710526 0x15c0ec87d91852 0x14dc29a884503c6 0x105409e899d0a4a) (w 0x18c411a85c112d2 0xfc025894b04e6 0xc263814b049a 0x9740a9832b030a)))) (q (q (q (w 0xd4016811f12aa 0x1401d855f0012 0x297c696800a805f 0xc44a5805d12d2) (w 0x78c0af80570fb2 0xd40168153005e 0x68a005c03b0012 0x1412e816f0066)) (q (w 0x50405f820c805f 0x75c34a87d90432 0xbc057894b0852 0xf4006882512c2) (w 0x2c474816f002e 0x2412e8035005a 0x17dc142400b800a 0x5e42188087093a))) (q (q (w 0x6ac2a684b70142 0x1d5400c87ef01c2 0x4ca00bc0050f32 0x1400480350766) (w 0x2ec45a080b4805b 0x2cc405084b906e6 0x1f641858b9d0032 0x1e645c4884503ca)) (q (w 0x20943aa83b3127e 0x11ec59f8005043e 0x2094005802d11d2 0x2cfa00cc0350012) (w 0x2c004847b0c2a 0xb601a801912c2 0x19e416a8b3d0b11 0x190432a81890bbe))))))))) (q (q (q (q (q (q (q (w 0x87c3aa85a700d2 0x2c0018b3f000a 0x258400483b3127e 0x209401688e90032) (w 0xd423d8005006a 0x640ed80088033 0x2582016c0351262 0x23a401c80071952)) (q (w 0x87c2c384f103b2 0x2c0048b3f0b42 0x24fc2788c0d0032 0x11ec01a8931005a) (w 0x3842003c0351262 0x240a9800709b6 0x2e1200cc0050f32 0xb0426b82af0af6))) (q (q (w 0x130400285ad0f32 0xf9c11281e30fb2 0x6449f81530656 0x240038d7d1296) (w 0x3a016c0350016 0x30a431085090bd6 0x6ac049830b0982 0x23a433b87550fde)) (q (w 0x8dc2d68047005a 0x240038d7d1296 0x6449f80db0016 0xb60028799006a) (w 0x1d0c69683711521 0x19ec0f1898f0fb2 0x1e6408f86410caa 0x25840e6884507ce)))) (q (q (q (w 0x35f44a589ed000a 0xcc434b8c6e805f 0x1c9c2e1870912f6 0x105454487ad0e62) (w 0x24c257828f054e 0x302c42280170fb2 0x25541958185133a 0x25842d3811f00d2)) (q (w 0x1d540d5884f0452 0x1e6406d802f11d2 0x19040168019127e 0x1c6be894b0006) (w 0x1401a800b0012 0x1c6be894b13da 0x5e01a800b0012 0x1f6426080e51705))) (q (q (w 0x76c49f867703ae 0x8dc4ce8845051a 0x5c41281d911d2 0x2c0038d7d1296) (w 0x3dc00280350012 0x76c49f81d911d2 0xd40048017104a 0x1c6be894b13da)) (q (w 0x6601a800b0012 0xcac0c283bf0661 0x129c238804c805b 0x1a5c669402f8b86) (w 0x6144c0897b01d2 0x181c54440318656 0x1b64393864714ea 0x65c01780310f4a))))) (q (q (q (q (w 0x35c06e81950332 0x169c0348c0b023e 0x2a24253802c805f 0x25ec4ea872d0d2e) (w 0x1acc35b82df1302 0x47c0178d6914e6 0x169c0348c0b0166 0x15fc2ed8326805b)) (q (w 0xaac20a802d03f2 0x24fc06d89550c82 0x644b0800303b6 0x2c0038017104a) (w 0xb600280350012 0x3940168579064d 0x23a40e28845093e 0x1e2c0d787d903b2))) (q (q (w 0x1adc36e872d0b4e 0x25840ed893f01b6 0x2c00b88250032 0x135c00280350012) (w 0x3a403f8158805b 0x289c38486bb0f1e 0x47c39887290e5e 0xbe2d380691816)) (q (w 0x383a018c8f501b1 0x66403986971442 0xce06b80dd031e 0x129c019802d1ad1) (w 0x614263802f0062 0x169c60589550656 0x2c00c896100d2 0x1c08f8017104a)))) (q (q (q (w 0x3002016c009006a 0x1382000c001097a 0xf041f886090cae 0x2cc19581850662) (w 0x1a5c2d380691816 0x35440e1402f823e 0xbc24f80bd008a 0x1f6404c80011b52)) (q (w 0x1b74396878b035e 0x1acc35b898112f6 0x3e40868d691216 0x76c49f802d01aa) (w 0x25842d381c5108a 0x209400580030032 0x24003811f002e 0x2a000c005006a))) (q (q (w 0x25a40048007003e 0x832000c0350002 0xbbc14e853d0272 0x1410381ed04ba) (w 0x1e00988e88007 0x200400088d10052 0x1a004c005006a 0x34377890b0006)) (q (w 0x4468825d033e 0x2342001c005006a 0x1e000803505b6 0xd4000801311a1) (w 0x14161400b800a 0x9c5bd8304801b 0x2d7c6ce8465145e 0x1b64393884502d2)))))) (q (q (q (q (q (w 0x302c04e85350a72 0x24fc00689610626 0x24244aa84c703b6 0x2400185a100d2) (w 0x18e44a580070852 0xd14377856d104a 0xd4468800b11d2 0x234465080050002)) (q (w 0xec2000c0350002 0xe00280010412 0x1e00d80770255 0x2540dc82a50345) (w 0xa92004c00500b6 0x1dc08080950382 0xde4004801b000e 0x78440c4009800a))) (q (q (w 0x382400086270017 0xc12e805110de 0x42984003800a 0x142001c003001b) (w 0x22009c9210c56 0xc1d84009829a 0x457040038002 0x24940738918802f)) (q (w 0x14400b84ea8033 0x6200fc0050002 0xc9a013c0010c6e 0x9a016c7a1071e) (w 0x9e00082030c4e 0xb2017c31b0505 0x140178e09000a 0x18cc001801f004e)))) (q (q (q (w 0x843138018803f 0x410180010c6e 0x9e00084ea8033 0x400180190025) (w 0x1443f4013800a 0x7c00c80131c12 0xec400082ad0006 0x18dc57240138002)) (q (w 0x1e4c4ca86270cb6 0xee400085a90c7e 0x193200cc0030026 0x170416b8005071e) (w 0x644b284ab1a2a 0x1e2c2af80210cfa 0x42d4863f0f36 0xc1f38013002e))) (q (q (w 0x41018001076a 0x7e0d8894a8033 0xc59f89610c6e 0x4c00c893111a2) (w 0x401486ac8007 0x466a80050027 0x1400180128033 0xb60dc80948027)) (q (w 0x4e000801319a9 0xbe400802911d1 0xe00280030026 0x4e00080d115c1) (w 0x18fc65384190a4d 0x16a429385ad0772 0x431282b918b2 0x314000820309b6))))) (q (q (q (q (w 0xc00084db0026 0xaec437800a8027 0x97426d80010572 0x2e31280050412) (w 0x288c25581fd070d 0x1c6c4ca878b0f92 0x1e4c3cd821b03c2 0xb9431f8a2b0f3e)) (q (w 0xae4024843b0b4a 0x136c00086250772 0x80c28d80050a5a 0x8400180130016) (w 0x104c00181030002 0x64001c0030002 0xe0028003005e 0xe6430d400b83ce))) (q (q (w 0x446d80050002 0x68a009c00b0c4e 0x10dc002816f04ba 0x6600280010c36) (w 0xa340478c0f001d 0x2c7c0a382f50426 0x3d4067801b0132 0x2452007c005086e)) (q (w 0x1f34677800f004a 0x47441c81e50ac2 0x18fc3c98021124a 0x5c48f80190b4a) (w 0x2062012c00111b6 0x2c012802f83b6 0x9600180010026 0x51c6a0836f0035)))) (q (q (q (w 0x2ecc29282530226 0x54c2af870300d2 0xc60028001123e 0xce010828b1249) (w 0xbc00284370061 0x5c0128033122a 0x1e7435d872f0ece 0x642d2863f0f3e)) (q (w 0x247c46d811d1072 0x2c0008021124a 0x80c31380030026 0xa04001400b8002) (w 0x3c3ec40138016 0x259c0e7884503ca 0x449082bb1262 0x2c001801304de))) (q (q (w 0xca2001c00b004e 0x2e0028001006e 0xe3a007c0050689 0x1414e4013800a) (w 0x9600282a48033 0x1f4a017c0050e05 0x140284031800a 0xd600281f08067)) (q (w 0x20d201bc005019d 0x141824039800a 0xf6002825c8077 0x822014c0050051) (w 0x140cf403f800a 0x11600283788083 0xe32023c00503d9 0x16c0164005800a))))))) (q (q (q (q (q (w 0x1140058007004a 0x22003c03d007e 0xe2a004c03d007e 0xc49f80030002) (w 0x2efc00b89668017 0x46428340178016 0x3400b40258772 0x5e313808a801b)) (q (w 0x42016c0030002 0x3435440118002 0x3600689610002 0x11600081871185) (w 0x312c08980850f99 0x1ecc384878b0662 0x32145728c530f6e 0x2c27a86031232))) (q (q (w 0x24841dc800d007e 0x1fcc00a80090002 0x189c019800b0002 0xe40988084802b) (w 0x14cc3c38c4b0fb2 0x13d401f80070b2a 0x20044a5800d0bbe 0x200447483b90012)) (q (w 0x2c0198053002a 0x1c0138625000f 0xb4077800c800f 0x18940068603190a) (w 0x32004c0010ab2 0x14c47483b9016e 0x56004800b12ce 0x6c021809912fd)))) (q (q (q (w 0xbc01b8c710046 0x15240298013163e 0x1f64012884500ae 0x1edc3d8870903c6) (w 0x14c47483b9002a 0x54c32a860312ce 0x2c0068009000e 0x400489210c56)) (q (w 0x2b9407840078c6e 0x180c00086271232 0x400b8007001a 0x7c00640098006) (w 0x23a2003c009000e 0x24003896700a6 0x1894003c6370016 0x248431580068013))) (q (q (w 0xed4003c0010012 0x90457040098002 0x1ae400180010012 0xab2001c0070002) (w 0x2ac49040078002 0xc00086270013 0x2c59f89308017 0x400482bb0006)) (q (w 0x18ec001c0450006 0x2e03580028013 0xc00080310dd9 0x36004800b007a) (w 0x6d4106802b0075 0x446d80190272 0x1040028047007a 0xbca002c00b0006))))) (q (q (q (w 0x140008009001a 0x360008562800b 0x1fca003c009000d 0x2c00088db0052) (w 0x2c01484ca8013 0x245a004c00905f2 0x189c0008839039e 0x21140e7893e8027)) (q (w 0x2b82004c0090026 0x2c2af8013803a 0x2435c800109b6 0x26000800709b6) (w 0x245a008c00b0021 0x2448f8035199a 0x840068011001e 0x24642cf863f0f26))) (q (q (w 0x1400186390002 0x14b40094009800e 0x18fc3c9800919de 0x2c31c89190b3e) (w 0x34002800309b6 0x189c00380010042 0x80070826 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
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
  intro h16 h28 h36 h44 h58 h59 h64 h110 h114 h123 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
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
  have good : Claims4 f s2612788 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3937 u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z906 u50 50),Z1654,Z2856⟩,⟨⟨Z284,Z4014,Z284,Z284⟩,(R u85 Z1062 85),(R u37 Z1960 37),Z3317⟩,⟨⟨Z499,Z4093,Z499,Z499⟩,Z1223,Z2276,Z3574⟩,⟨Z657,Z1518,(R (R u114 (R Z2591 u113 113) 114) u122 122),Z3823⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3956,(R u1 Z38 1),(R u1 Z38 1)⟩,Z946,(R u114 Z1758 114),Z2910⟩,⟨⟨Z335,Z4033,Z335,Z335⟩,(R u85 Z1104 85),(R u36 Z2016 36),Z3397⟩,⟨⟨Z525,(R Z4121 u124 124),Z525,Z525⟩,(R (R Z1336 u89 89) u122 122),Z2354,Z3633⟩,⟨Z705,Z1543,(R u36 Z2657 36),Z3866⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3976,(R u1 Z104 1),(R u1 Z104 1)⟩,Z985,(R (R u36 Z1840 36) u44 44),Z3158⟩,⟨⟨(R Z403 u80 80),Z4052,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u85 Z1157 85),Z2057,Z3458⟩,⟨⟨Z551,Z4139,Z551,Z551⟩,(R u123 Z1387 123),Z2411,Z3680⟩,⟨(R Z774 u80 80),Z1566,Z2753,Z3900⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3995,(R u36 Z157 36),(R u36 Z157 36)⟩,Z1028,(R u101 (R Z1904 u69 69) 101),Z3247⟩,⟨⟨Z472,Z4072,Z472,Z472⟩,Z1197,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3515⟩,⟨⟨Z601,(R Z4162 u124 124),Z601,Z601⟩,Z1447,(R u16 Z2439 16),Z3758⟩,⟨(R u16 Z793 16),Z1598,Z2814,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3941,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u114 Z922 114),(R Z1658 u80 80),(R Z2880 u64 64)⟩,⟨⟨Z288,Z4018,Z288,Z288⟩,(R u85 Z1068 85),Z1983,Z3322⟩,⟨⟨Z503,(R Z4097 u124 124),Z503,Z503⟩,Z1227,(R u101 Z2317 101),Z3579⟩,⟨(R Z669 u69 69),Z1527,Z2613,Z3828⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3960,(R u65 Z62 65),(R u65 Z62 65)⟩,Z962,(R u36 Z1773 36),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z346,Z4037,Z346,Z346⟩,(R u85 Z1108 85),Z2025,Z3417⟩,⟨⟨Z532,Z4126,Z532,Z532⟩,(R Z1340 u122 122),Z2385,Z3653⟩,⟨(R (R Z721 u80 80) u110 110),Z1547,(R u36 Z2667 36),Z3878⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3980,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1001,(R u37 Z1875 37),Z3199⟩,⟨⟨(R u1 Z417 1),Z4058,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1167 85),(R u58 Z2134 58),Z3475⟩,⟨⟨Z557,Z4150,Z557,Z557⟩,Z1423,Z2415,Z3718⟩,⟨(R u16 Z781 16),Z1579,(R Z2778 u50 50),Z3904⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3999,(R u36 Z161 36),(R u36 Z161 36)⟩,Z1034,(R u37 Z1908 37),Z3294⟩,⟨⟨Z480,(R Z4076 u124 124),Z480,Z480⟩,Z1202,(R u123 Z2204 123),Z3522⟩,⟨⟨(R Z613 u80 80),(R Z4166 u124 124),(R Z613 u80 80),(R Z613 u80 80)⟩,(R u85 Z1475 85),Z2467,Z3763⟩,⟨(R u16 Z797 16),(R u16 Z1614 16),Z2832,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3945,(R u65 Z25 65),(R u65 Z25 65)⟩,Z926,(R u101 (R u65 Z1692 65) 101),Z2887⟩,⟨⟨(R Z294 u69 69),Z4023,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u21 Z1077 21),(R u101 Z1988 101),Z3328⟩,⟨⟨Z507,Z4101,Z507,Z507⟩,Z1231,Z2341,Z3612⟩,⟨(R u16 Z674 16),Z1533,(R Z2619 u59 59),Z3854⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3965,(R u65 Z67 65),(R u65 Z67 65)⟩,Z970,Z1810,(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨Z376,Z4043,Z376,Z376⟩,(R u85 Z1112 85),Z2031,Z3430⟩,⟨⟨Z542,(R Z4130 u124 124),Z542,Z542⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2390,Z3660⟩,⟨Z761,Z1554,Z2680,Z3883⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3984,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1013 u28 28),(R u101 Z1890 101),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨⟨(R u65 Z443 65),(R Z4062 u124 124),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1171 85),(R (R (R Z2164 u105 105) u110 110) u122 122),Z3500⟩,⟨⟨Z564,Z4154,Z564,Z564⟩,Z1431,Z2421,Z3724⟩,⟨(R u16 Z785 16),Z1584,Z2793,Z3909⟩⟩,⟨⟨⟨Z175,Z4006,Z175,Z175⟩,Z1038,Z1931,Z3304⟩,⟨⟨Z488,Z4082,Z488,Z488⟩,Z1214,Z2250,Z3546⟩,⟨Z618,Z1500,(R (R Z2484 u80 80) u110 110),Z3789⟩,⟨(R u21 (R u1 Z836 1) 21),Z1634,Z2841,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3950,(R u65 Z32 65),(R u65 Z32 65)⟩,Z936,(R u36 Z1727 36),Z2906⟩,⟨⟨Z331,Z4029,Z331,Z331⟩,(R u21 Z1083 21),(R u101 Z1999 101),Z3339⟩,⟨⟨Z518,Z4117,Z518,Z518⟩,(R (R Z1309 u25 25) u28 28),Z2345,Z3616⟩,⟨(R u16 Z684 16),Z1539,(R u36 Z2653 36),Z3861⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3970,(R u65 Z71 65),(R u65 Z71 65)⟩,Z981,(R u36 Z1822 36),(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨Z395,Z4048,Z395,Z395⟩,(R u21 Z1131 21),Z2047,Z3437⟩,⟨⟨Z546,Z4135,Z546,Z546⟩,Z1372,Z2401,Z3666⟩,⟨Z769,Z1560,(R u37 (R u21 Z2710 21) 37),Z3895⟩⟩,⟨⟨⟨Z141,Z3988,Z141,Z141⟩,Z1018,(R u101 Z1895 101),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z462,Z4066,Z462,Z462⟩,Z1189,(R (R Z2169 u110 110) u122 122),Z3508⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4158,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R Z1442 u124 124),Z2428,Z3746⟩,⟨(R u16 Z789 16),Z1589,(R u114 Z2798 114),(R Z3915 u124 124)⟩⟩,⟨⟨⟨Z184,Z4010,Z184,Z184⟩,(R u21 Z1044 21),(R u101 Z1937 101),(R Z3311 u124 124)⟩,⟨⟨Z495,Z4086,Z495,Z495⟩,Z1218,(R (R Z2270 u100 100) u124 124),Z3568⟩,⟨Z647,Z1511,(R u114 Z2583 114),Z3810⟩,⟨Z883,Z1643,Z2852,Z3933⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3938,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z908 u50 50),(R Z1655 u80 80),Z2859⟩,⟨⟨Z285,Z4015,Z285,Z285⟩,(R u85 Z1064 85),(R u37 Z1969 37),Z3318⟩,⟨⟨Z500,Z4094,Z500,Z500⟩,Z1224,(R u37 Z2278 37),Z3575⟩,⟨Z660,Z1519,(R (R u114 (R Z2592 u113 113) 114) u122 122),Z3824⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3957,(R u1 Z39 1),(R u1 Z39 1)⟩,Z954,(R Z1760 u100 100),Z2911⟩,⟨⟨Z336,Z4034,Z336,Z336⟩,(R u85 Z1105 85),(R u36 Z2017 36),Z3403⟩,⟨⟨Z528,Z4122,Z528,Z528⟩,(R (R Z1337 u89 89) u122 122),Z2355,Z3635⟩,⟨(R Z718 u80 80),Z1544,(R u36 Z2664 36),Z3868⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3977,(R u65 Z115 65),(R u65 Z115 65)⟩,Z988,(R (R u36 Z1842 36) u44 44),(R u58 Z3176 58)⟩,⟨⟨(R Z404 u80 80),Z4054,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u85 Z1158 85),(R Z2058 u100 100),Z3469⟩,⟨⟨Z554,Z4140,Z554,Z554⟩,(R Z1388 u89 89),Z2412,Z3690⟩,⟨(R Z775 u80 80),Z1569,Z2767,Z3901⟩⟩,⟨⟨⟨Z158,Z3996,Z158,Z158⟩,Z1029,Z1905,(R Z3261 u125 125)⟩,⟨⟨Z473,Z4073,Z473,Z473⟩,Z1199,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3517⟩,⟨⟨Z605,Z4163,Z605,Z605⟩,(R u21 Z1449 21),(R u16 Z2444 16),Z3759⟩,⟨(R u16 Z794 16),Z1599,Z2815,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3942,(R u65 Z21 65),(R u65 Z21 65)⟩,Z923,Z1659,(R Z2881 u64 64)⟩,⟨⟨Z289,Z4019,Z289,Z289⟩,(R u85 Z1073 85),(R u101 Z1985 101),Z3323⟩,⟨⟨Z504,(R Z4098 u124 124),Z504,Z504⟩,Z1228,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3591⟩,⟨(R Z670 u69 69),Z1529,(R (R Z2615 u49 49) u59 59),Z3829⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3962,(R u65 Z63 65),(R u65 Z63 65)⟩,Z967,(R u36 Z1774 36),(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨(R Z349 u69 69),Z4039,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1109 85),(R u36 Z2028 36),Z3422⟩,⟨⟨Z533,Z4127,Z533,Z533⟩,Z1341,Z2387,Z3654⟩,⟨(R (R Z723 u80 80) u110 110),Z1548,(R Z2669 u50 50),Z3880⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3981,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1008,(R u37 Z1879 37),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨⟨(R (R Z429 u25 25) u41 41),Z4059,(R (R Z429 u25 25) u41 41),(R (R Z429 u25 25) u41 41)⟩,(R u85 Z1168 85),Z2135,Z3488⟩,⟨⟨Z558,(R Z4151 u124 124),Z558,Z558⟩,Z1425,Z2416,Z3719⟩,⟨(R u16 Z782 16),Z1580,(R u114 Z2790 114),Z3905⟩⟩,⟨⟨⟨Z162,Z4000,Z162,Z162⟩,Z1035,(R u37 Z1910 37),Z3298⟩,⟨⟨Z481,Z4077,Z481,Z481⟩,Z1203,(R u123 Z2206 123),Z3524⟩,⟨⟨(R Z614 u80 80),Z4167,(R Z614 u80 80),(R Z614 u80 80)⟩,(R u85 Z1481 85),Z2478,Z3764⟩,⟨(R u16 Z798 16),(R u16 Z1620 16),Z2838,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3946,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u114 Z927 114),(R u101 (R u65 Z1698 65) 101),Z2902⟩,⟨⟨(R Z296 u69 69),Z4024,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1078 21),(R u101 Z1995 101),Z3333⟩,⟨⟨Z512,Z4102,Z512,Z512⟩,Z1232,Z2342,Z3613⟩,⟨(R u16 Z675 16),Z1536,(R Z2643 u113 113),Z3858⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3966,(R u65 Z68 65),(R u65 Z68 65)⟩,Z971,(R Z1812 u100 100),(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨Z380,Z4045,Z380,Z380⟩,Z1128,Z2035,Z3432⟩,⟨⟨Z543,Z4131,Z543,Z543⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2392,Z3661⟩,⟨Z762,Z1557,(R u114 Z2686 114),Z3884⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3985,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1014 u28 28),(R u101 Z1891 101),(R (R Z3210 u110 110) u122 122)⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4063,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,Z1180,(R (R (R Z2166 u105 105) u110 110) u122 122),Z3501⟩,⟨⟨Z565,Z4155,Z565,Z565⟩,Z1432,Z2424,Z3735⟩,⟨(R u16 Z786 16),Z1585,Z2794,Z3911⟩⟩,⟨⟨⟨Z178,Z4007,Z178,Z178⟩,Z1039,(R u101 Z1932 101),Z3305⟩,⟨⟨Z489,Z4083,Z489,Z489⟩,Z1215,Z2253,Z3563⟩,⟨(R Z639 u5 5),Z1501,(R (R Z2485 u80 80) u110 110),Z3791⟩,⟨(R u21 (R u1 Z842 1) 21),Z1636,Z2849,Z3929⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3951,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z941,(R Z1737 u50 50),Z2907⟩,⟨⟨Z332,Z4030,Z332,Z332⟩,(R u21 Z1085 21),(R u101 Z2000 101),Z3341⟩,⟨⟨Z519,Z4118,Z519,Z519⟩,Z1325,Z2350,Z3619⟩,⟨(R u16 Z687 16),Z1540,Z2654,Z3862⟩⟩,⟨⟨⟨Z87,Z3971,Z87,Z87⟩,Z982,(R u36 Z1825 36),(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨(R Z400 u80 80),Z4049,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u21 Z1133 21),Z2051,Z3439⟩,⟨⟨Z547,Z4136,Z547,Z547⟩,Z1373,Z2404,Z3668⟩,⟨(R Z771 u80 80),Z1562,(R u37 (R u21 Z2716 21) 37),Z3896⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3990,(R u36 Z150 36),(R u36 Z150 36)⟩,Z1020,(R u101 Z1896 101),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z466,Z4068,Z466,Z466⟩,Z1191,Z2170,Z3510⟩,⟨⟨Z593,Z4159,Z593,Z593⟩,(R Z1444 u124 124),Z2429,Z3747⟩,⟨(R u16 Z790 16),Z1591,Z2803,Z3916⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4011 u124 124),(R Z190 u100 100),(R Z190 u100 100)⟩,(R u21 Z1046 21),(R u101 Z1938 101),(R Z3312 u124 124)⟩,⟨⟨Z496,Z4089,Z496,Z496⟩,Z1219,(R (R Z2273 u100 100) u124 124),Z3569⟩,⟨Z648,Z1512,(R u114 Z2586 114),Z3811⟩,⟨Z894,Z1647,Z2853,Z3934⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3939,(R u1 Z7 1),(R u1 Z7 1)⟩,Z920,(R Z1656 u80 80),Z2869⟩,⟨⟨Z286,Z4016,Z286,Z286⟩,(R u85 Z1065 85),(R u37 Z1971 37),Z3319⟩,⟨⟨Z501,Z4095,Z501,Z501⟩,Z1225,(R u37 Z2285 37),Z3577⟩,⟨(R Z665 u69 69),Z1524,(R (R u114 Z2593 114) u122 122),Z3825⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3958 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,Z956,Z1765,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z343,Z4035,Z343,Z343⟩,(R u85 Z1106 85),(R u36 Z2022 36),Z3408⟩,⟨⟨Z530,Z4123,Z530,Z530⟩,(R (R Z1338 u89 89) u122 122),Z2382,Z3641⟩,⟨(R (R Z719 u80 80) u110 110),Z1545,Z2665,Z3873⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3978 u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,Z989,(R (R u36 Z1843 36) u44 44),Z3178⟩,⟨⟨(R Z405 u80 80),Z4055,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u85 Z1159 85),(R Z2060 u100 100),Z3470⟩,⟨⟨Z555,Z4148,Z555,Z555⟩,Z1421,Z2413,Z3708⟩,⟨(R u16 Z778 16),Z1571,Z2768,Z3902⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3997,(R u36 Z159 36),(R u36 Z159 36)⟩,Z1030,(R u37 Z1906 37),Z3292⟩,⟨⟨Z475,Z4074,Z475,Z475⟩,Z1200,(R (R Z2195 u44 44) u59 59),Z3519⟩,⟨⟨Z611,Z4164,Z611,Z611⟩,(R u21 Z1455 21),(R (R Z2456 u44 44) u64 64),Z3761⟩,⟨(R u16 Z795 16),Z1601,Z2829,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3943,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u114 Z924 114),(R u37 (R u1 Z1666 1) 37),(R Z2884 u64 64)⟩,⟨⟨Z290,Z4020,Z290,Z290⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1986 101),Z3325⟩,⟨⟨Z505,Z4099,Z505,Z505⟩,Z1229,Z2332,Z3593⟩,⟨Z671,Z1530,(R (R Z2616 u49 49) u59 59),Z3830⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3963,(R u65 Z64 65),(R u65 Z64 65)⟩,Z968,Z1785,(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨(R Z352 u69 69),Z4040,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1110 85),(R u36 Z2029 36),Z3424⟩,⟨⟨Z539,Z4128,Z539,Z539⟩,Z1358,Z2388,Z3656⟩,⟨Z724,Z1550,(R u114 Z2674 114),Z3881⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3982,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1010 u28 28),(R u37 (R Z1888 u5 5) 37),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u65 Z434 65),Z4060,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1169 85),(R (R Z2139 u41 41) u44 44),Z3491⟩,⟨⟨Z559,Z4152,Z559,Z559⟩,Z1426,Z2417,Z3721⟩,⟨(R u16 Z783 16),Z1582,(R u114 Z2791 114),Z3907⟩⟩,⟨⟨⟨Z172,Z4003,Z172,Z172⟩,Z1036,(R u37 Z1911 37),Z3299⟩,⟨⟨Z484,Z4078,Z484,Z484⟩,Z1206,(R u123 Z2213 123),Z3525⟩,⟨(R Z616 u80 80),(R u85 Z1487 85),(R Z2482 u110 110),Z3784⟩,⟨(R u16 Z799 16),(R (R Z1628 u28 28) u64 64),Z2839,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3947,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u114 Z929 114),Z1712,Z2903⟩,⟨⟨(R Z298 u69 69),Z4025,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1080 21),(R u101 Z1997 101),Z3335⟩,⟨⟨Z515,Z4114,Z515,Z515⟩,Z1288,Z2343,Z3614⟩,⟨(R u16 Z682 16),Z1537,Z2647,Z3859⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3967,(R u65 Z69 65),(R u65 Z69 65)⟩,Z972,(R Z1813 u100 100),(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨Z382,Z4046,Z382,Z382⟩,Z1129,Z2045,Z3433⟩,⟨⟨Z544,Z4132,Z544,Z544⟩,(R (R Z1366 u28 28) u59 59),Z2394,Z3663⟩,⟨Z764,Z1558,(R (R Z2698 u100 100) u124 124),Z3885⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3986,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1015 u28 28),(R u101 Z1892 101),Z3211⟩,⟨⟨Z459,Z4064,Z459,Z459⟩,Z1182,(R (R Z2167 u105 105) u122 122),Z3505⟩,⟨⟨(R u16 Z570 16),(R Z4156 u124 124),(R u16 Z570 16),(R u16 Z570 16)⟩,Z1434,Z2426,Z3737⟩,⟨(R u16 Z787 16),Z1587,(R u114 Z2796 114),Z3913⟩⟩,⟨⟨⟨Z179,Z4008,Z179,Z179⟩,Z1040,(R u101 Z1934 101),Z3306⟩,⟨⟨Z491,Z4084,Z491,Z491⟩,Z1216,Z2256,Z3564⟩,⟨(R Z642 u5 5),Z1503,(R Z2486 u80 80),Z3792⟩,⟨(R u85 (R u65 Z862 65) 85),Z1639,Z2850,Z3930⟩⟩⟩,⟨⟨⟨⟨Z35,Z3952,Z35,Z35⟩,Z944,(R u114 Z1755 114),Z2908⟩,⟨⟨Z333,(R Z4031 u124 124),Z333,Z333⟩,(R u21 Z1086 21),Z2009,Z3352⟩,⟨⟨Z520,Z4119,Z520,Z520⟩,Z1328,Z2351,Z3620⟩,⟨Z696,Z1541,(R u36 Z2655 36),Z3863⟩⟩,⟨⟨⟨Z88,Z3972,Z88,Z88⟩,Z983,(R u36 Z1828 36),(R (R u123 Z3050 123) u124 124)⟩,⟨⟨(R Z401 u80 80),Z4050,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u21 Z1144 21),Z2052,Z3446⟩,⟨⟨Z548,Z4137,Z548,Z548⟩,(R u123 Z1377 123),Z2406,Z3670⟩,⟨(R Z772 u80 80),Z1563,(R u101 (R u85 Z2736 85) 101),Z3897⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3991,(R u36 Z151 36),(R u36 Z151 36)⟩,Z1021,(R u101 Z1898 101),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z470,Z4069,Z470,Z470⟩,Z1193,Z2188,Z3512⟩,⟨⟨Z594,Z4160,Z594,Z594⟩,(R Z1445 u124 124),Z2434,Z3752⟩,⟨(R u16 Z791 16),Z1595,Z2806,Z3917⟩⟩,⟨⟨⟨(R Z191 u100 100),(R Z4012 u124 124),(R Z191 u100 100),(R Z191 u100 100)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1941 101),(R Z3315 u124 124)⟩,⟨⟨Z497,Z4090,Z497,Z497⟩,Z1220,(R (R Z2274 u100 100) u124 124),Z3570⟩,⟨Z650,Z1513,(R (R u114 (R Z2588 u113 113) 114) u122 122),Z3816⟩,⟨Z895,Z1650,Z2854,Z3935⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3940,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z921,(R Z1657 u80 80),Z2875⟩,⟨⟨Z287,Z4017,Z287,Z287⟩,(R u85 Z1066 85),(R u37 Z1972 37),Z3321⟩,⟨⟨Z502,Z4096,Z502,Z502⟩,Z1226,(R (R Z2299 u41 41) u61 61),Z3578⟩,⟨(R Z666 u69 69),Z1525,Z2594,Z3826⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3959,(R u1 Z45 1),(R u1 Z45 1)⟩,Z959,(R u36 Z1770 36),(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨Z344,Z4036,Z344,Z344⟩,(R u85 Z1107 85),(R u36 Z2023 36),Z3412⟩,⟨⟨Z531,Z4124,Z531,Z531⟩,(R (R Z1339 u89 89) u122 122),Z2383,Z3652⟩,⟨(R (R Z720 u80 80) u110 110),Z1546,(R u36 Z2666 36),Z3875⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3979,(R u65 Z117 65),(R u65 Z117 65)⟩,Z995,(R (R u36 Z1844 36) u44 44),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u1 Z408 1),Z4056,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1166 85),Z2117,Z3471⟩,⟨⟨Z556,Z4149,Z556,Z556⟩,Z1422,Z2414,Z3716⟩,⟨(R u16 Z780 16),Z1572,Z2769,Z3903⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3998,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1033,(R u37 Z1907 37),Z3293⟩,⟨⟨Z476,Z4075,Z476,Z476⟩,Z1201,(R u123 Z2202 123),Z3521⟩,⟨⟨(R Z612 u80 80),(R Z4165 u124 124),(R Z612 u80 80),(R Z612 u80 80)⟩,(R (R Z1470 u25 25) u61 61),Z2466,Z3762⟩,⟨(R u16 Z796 16),Z1606,Z2830,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3944,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u114 Z925 114),(R u37 (R u1 Z1672 1) 37),(R Z2885 u64 64)⟩,⟨⟨Z293,Z4021,Z293,Z293⟩,Z1076,(R u101 Z1987 101),Z3327⟩,⟨⟨Z506,Z4100,Z506,Z506⟩,Z1230,Z2333,Z3602⟩,⟨(R u16 Z672 16),Z1532,(R (R Z2618 u49 49) u59 59),Z3831⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3964,(R u65 Z65 65),(R u65 Z65 65)⟩,Z969,Z1809,(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z353,Z4041,Z353,Z353⟩,(R u85 Z1111 85),(R u36 Z2030 36),Z3427⟩,⟨⟨Z541,Z4129,Z541,Z541⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2389,Z3658⟩,⟨(R u16 Z730 16),Z1553,(R u114 Z2677 114),Z3882⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3983,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1011 u28 28),(R u101 Z1889 101),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨⟨(R u65 Z437 65),Z4061,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1170 85),Z2158,Z3495⟩,⟨⟨Z562,Z4153,Z562,Z562⟩,Z1428,Z2418,Z3722⟩,⟨(R u16 Z784 16),Z1583,(R u114 Z2792 114),Z3908⟩⟩,⟨⟨⟨Z173,Z4004,Z173,Z173⟩,Z1037,(R u37 Z1913 37),Z3300⟩,⟨⟨Z486,Z4081,Z486,Z486⟩,Z1213,(R Z2218 u105 105),Z3545⟩,⟨(R Z617 u80 80),(R (R Z1496 u89 89) u125 125),(R (R Z2483 u80 80) u110 110),Z3787⟩,⟨Z830,Z1633,Z2840,Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3948,(R u65 Z31 65),(R u65 Z31 65)⟩,Z930,(R u36 Z1723 36),Z2904⟩,⟨⟨(R Z326 u5 5),Z4027,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u21 Z1081 21),(R u101 Z1998 101),Z3337⟩,⟨⟨Z516,Z4115,Z516,Z516⟩,Z1305,Z2344,Z3615⟩,⟨(R u16 Z683 16),Z1538,Z2652,Z3860⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3968,(R u65 Z70 65),(R u65 Z70 65)⟩,Z979,(R Z1814 u100 100),(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨Z392,(R Z4047 u124 124),Z392,Z392⟩,(R u21 Z1130 21),Z2046,Z3436⟩,⟨⟨Z545,Z4134,Z545,Z545⟩,(R (R Z1367 u25 25) u59 59),Z2399,Z3665⟩,⟨Z766,Z1559,Z2700,Z3886⟩⟩,⟨⟨⟨Z139,Z3987,Z139,Z139⟩,Z1016,(R u101 Z1894 101),Z3231⟩,⟨⟨Z460,Z4065,Z460,Z460⟩,Z1187,(R (R (R Z2168 u105 105) u110 110) u122 122),Z3506⟩,⟨⟨(R u16 Z576 16),(R Z4157 u124 124),(R u16 Z576 16),(R u16 Z576 16)⟩,Z1437,Z2427,Z3742⟩,⟨(R u16 Z788 16),Z1588,(R u114 Z2797 114),Z3914⟩⟩,⟨⟨⟨Z181,Z4009,Z181,Z181⟩,Z1041,(R u101 Z1935 101),Z3310⟩,⟨⟨Z492,Z4085,Z492,Z492⟩,Z1217,Z2262,Z3566⟩,⟨Z645,Z1507,(R (R Z2487 u80 80) u110 110),Z3800⟩,⟨(R u85 (R u65 Z868 65) 85),Z1641,Z2851,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3954,(R u1 Z37 1),(R u1 Z37 1)⟩,Z945,Z1756,Z2909⟩,⟨⟨Z334,Z4032,Z334,Z334⟩,(R u85 Z1103 85),Z2011,Z3384⟩,⟨⟨Z522,Z4120,Z522,Z522⟩,Z1331,Z2353,Z3632⟩,⟨Z702,Z1542,Z2656,Z3864⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3974,(R u1 Z103 1),(R u1 Z103 1)⟩,Z984,(R (R u36 Z1839 36) u44 44),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨Z402,Z4051,Z402,Z402⟩,(R u85 Z1156 85),Z2053,Z3447⟩,⟨⟨Z550,(R Z4138 u124 124),Z550,Z550⟩,(R u123 Z1385 123),Z2409,Z3677⟩,⟨(R Z773 u80 80),Z1565,(R u101 (R u85 Z2742 85) 101),Z3899⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3992,(R u36 Z156 36),(R u36 Z156 36)⟩,Z1022,(R u101 Z1901 101),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z471,Z4070,Z471,Z471⟩,Z1195,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3514⟩,⟨⟨Z600,Z4161,Z600,Z600⟩,(R Z1446 u124 124),Z2435,Z3756⟩,⟨(R u16 Z792 16),Z1596,Z2811,Z3918⟩⟩,⟨⟨⟨Z247,Z4013,Z247,Z247⟩,(R u85 Z1060 85),(R Z1957 u110 110),(R Z3316 u124 124)⟩,⟨⟨Z498,Z4092,Z498,Z498⟩,Z1222,(R (R Z2275 u100 100) u124 124),Z3572⟩,⟨Z656,Z1514,(R (R u114 (R Z2589 u113 113) 114) u122 122),Z3820⟩,⟨Z897,(R Z1653 u80 80),Z2855,Z3936⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
