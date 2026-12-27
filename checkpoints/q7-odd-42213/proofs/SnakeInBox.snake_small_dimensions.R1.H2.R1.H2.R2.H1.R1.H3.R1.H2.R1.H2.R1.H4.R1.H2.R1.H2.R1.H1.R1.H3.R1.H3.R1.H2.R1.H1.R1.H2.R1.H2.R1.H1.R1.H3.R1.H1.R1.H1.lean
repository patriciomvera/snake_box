import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2514247 : Store4 := (node (node (node (node (node (lf 155655) (lf 14295801989) (lf 8121131061) (lf 155655)) (node (lf 46732801122323) (lf 114912858284177) (lf 3547567) (lf 46732801122323)) (node (lf 56627600613383) (lf 53332555767885) (lf 3449251) (lf 56627600613383)) (node (lf 1532083) (lf 66528037642281) (lf 126458199326806) (lf 1532083))) (node (node (lf 1105927) (lf 963883583378350214) (lf 7986798679) (lf 1105927)) (node (lf 117108257235077) (lf 1744981) (lf 3244331) (lf 117108257235077)) (node (lf 792726454291169416) (lf 53332690034775) (lf 131951059927056) (lf 792726454291169416)) (node (lf 8120606745) (lf 15638012073) (lf 8120606745) (lf 8120606745))) (node (node (lf 40133852274697) (lf 14631420108) (lf 14020088513050675216444) (lf 40133852274697)) (node (lf 14496768136) (lf 12618104422856248672278) (lf 3490121) (lf 14496768136)) (node (lf 15906250925) (lf 1585320401457348640) (lf 116558702215196) (lf 15906250925)) (node (lf 12685058205) (lf 131407143362735) (lf 12685058205) (lf 12685058205))) (node (node (lf 95118293082253) (lf 16040730831) (lf 17249018097) (lf 95118293082253)) (node (lf 53328528793625) (lf 136903762026697) (lf 3318163) (lf 53328528793625)) (node (lf 11879702697) (lf 108203214782563847118798918) (lf 116560312827956) (lf 11879702697)) (node (lf 12752224432) (lf 1007699) (lf 12752224432) (lf 12752224432)))) (node (node (node (lf 1204359) (lf 56630151028807) (lf 16980582645) (lf 1204359)) (node (lf 46732801187861) (lf 1728595) (lf 3227925) (lf 46732801187861)) (node (lf 11342766215) (lf 68725987057693) (lf 3187075) (lf 11342766215)) (node (lf 846776247694688404) (lf 16712016103) (lf 131956831289446) (lf 846776247694688404))) (node (node (lf 4764917767) (lf 12101532530700077023300) (lf 140754200461544) (lf 4764917767)) (node (lf 47830433718291) (lf 12544308438262509879316) (lf 3522869) (lf 47830433718291)) (node (lf 1044931881915941000) (lf 53332689936415) (lf 98966247473176) (lf 1044931881915941000)) (node (lf 16845889723) (lf 1941613) (lf 16845889723) (lf 16845889723))) (node (node (lf 92919001325703) (lf 7315497029) (lf 139104127525053) (lf 92919001325703)) (node (lf 981886983952621714) (lf 122060287959250) (lf 3293515) (lf 981886983952621714)) (node (lf 15906218125) (lf 1153045214564942040) (lf 1277980) (lf 15906218125)) (node (lf 16980091037) (lf 13577312605488242360368) (lf 16980091037) (lf 16980091037))) (node (node (lf 96217938927759) (lf 13893165199) (lf 3162371) (lf 96217938927759)) (node (lf 53328528744465) (lf 136904298930329) (lf 3473761) (lf 53328528744465)) (node (lf 16174686383) (lf 131407143297191) (lf 136351522422836) (lf 16174686383)) (node (lf 17181409456) (lf 2056437) (lf 17181409456) (lf 17181409456)))) (node (node (node (lf 4630683653) (lf 56630687948871) (lf 2072821) (lf 4630683653)) (node (lf 99516071190675) (lf 6107619411) (lf 3473689) (lf 99516071190675)) (node (lf 15503515783) (lf 121510733455517) (lf 3441021) (lf 15503515783)) (node (lf 1098981675319459988) (lf 136904835915977) (lf 2064508) (lf 1098981675319459988))) (node (node (lf 13356032135) (lf 119310502109321) (lf 2056315) (lf 13356032135)) (node (lf 47830836371463) (lf 8117540287063797563540) (lf 3547567) (lf 47830836371463)) (node (lf 1532077) (lf 12913148743045081579550) (lf 126454038577176) (lf 1532077)) (node (lf 68723570745373) (lf 16980517101) (lf 68723570745373) (lf 68723570745373))) (node (node (lf 92919001325701) (lf 15906480325) (lf 9445872513899808129212) (lf 92919001325701)) (node (lf 990895282651873428) (lf 119311441764505) (lf 3391829) (lf 990895282651873428)) (node (lf 11879702695) (lf 15906709669) (lf 1294366) (lf 11879702695)) (node (lf 1564859) (lf 8892402629997261095088) (lf 1564859) (lf 1564859))) (node (node (lf 82209907429028706310520840) (lf 62128917192783) (lf 3252619) (lf 82209907429028706310520840)) (node (lf 95119098552453) (lf 1794139) (lf 3178861) (lf 95119098552453)) (node (lf 11879686289) (lf 1071983720075411622) (lf 126457259802696) (lf 11879686289)) (node (lf 1459208065542299652) (lf 2056419) (lf 1459208065542299652) (lf 1459208065542299652)))) (node (node (node (lf 11074183301) (lf 127007083520135) (lf 2007221) (lf 11074183301)) (node (lf 86321931657349) (lf 14295916691) (lf 3211559) (lf 86321931657349)) (node (lf 97318121824421) (lf 139103053717709) (lf 85771570872336) (lf 97318121824421)) (node (lf 1556646) (lf 16175145161) (lf 1556646) (lf 1556646))) (node (node (lf 40133852209159) (lf 181425459019852) (lf 16980598971) (lf 40133852209159)) (node (lf 10268868744) (lf 9003002018649834291348) (lf 3342663) (lf 10268868744)) (node (lf 4094009381) (lf 53332690051153) (lf 1245208) (lf 4094009381)) (node (lf 16980091067) (lf 1135039063399170220) (lf 16980091067) (lf 16980091067))) (node (node (lf 110512261177481) (lf 6375989319) (lf 141304224751841) (lf 110512261177481)) (node (lf 104464276209806) (lf 119311441666201) (lf 3539285) (lf 104464276209806)) (node (lf 11745419407) (lf 1062977070576468132) (lf 131952670539816) (lf 11745419407)) (node (lf 12819226783) (lf 958547) (lf 12819226783) (lf 12819226783))) (node (node (lf 1543675923) (lf 53331750363153) (lf 3350935) (lf 1543675923)) (node (lf 12148121765) (lf 1810525) (lf 3252619) (lf 12148121765)) (node (lf 132503030800529) (lf 62129454243881) (lf 1638472) (lf 132503030800529)) (node (lf 14295834821) (lf 1728691) (lf 14295834821) (lf 14295834821))))) (node (node (node (node (lf 141838207991812) (lf 954875284611965060) (lf 8389566549) (lf 141838207991812)) (node (lf 46731190542357) (lf 114912724066449) (lf 3326221) (lf 46731190542357)) (node (lf 1324083581899038726) (lf 68725987057749) (lf 3473785) (lf 1324083581899038726)) (node (lf 1466515) (lf 62129453998121) (lf 1753174) (lf 1466515))) (node (node (lf 1543577607) (lf 1035941177416278150) (lf 2039929) (lf 1543577607)) (node (lf 117110136316053) (lf 51132995510293) (lf 3309867) (lf 117110136316053)) (node (lf 1044931881915957412) (lf 53332690034719) (lf 1179664) (lf 1044931881915957412)) (node (lf 8120508441) (lf 136905372803241) (lf 8120508441) (lf 8120508441))) (node (node (lf 40134926016521) (lf 5436448837) (lf 14020088513050138345532) (lf 40134926016521)) (node (lf 118757524668552) (lf 12618104419007622332438) (lf 3162443) (lf 118757524668552)) (node (lf 12684992677) (lf 1585320401457250336) (lf 123155772080156) (lf 12684992677)) (node (lf 16980091061) (lf 131957436039342) (lf 16980091061) (lf 16980091061))) (node (node (lf 112710479126669) (lf 14027448463) (lf 17249018081) (lf 112710479126669)) (node (lf 53328528793617) (lf 119311307448473) (lf 3375457) (lf 53328528793617)) (node (lf 97318524493969) (lf 108203214755541699262988326) (lf 123157382692916) (lf 97318524493969)) (node (lf 140750240579760) (lf 1007667) (lf 140750240579760) (lf 140750240579760)))) (node (node (node (lf 9798992004) (lf 56630687899719) (lf 2040053) (lf 9798992004)) (node (lf 46732801122309) (lf 5839167571) (lf 3293461) (lf 46732801122309)) (node (lf 15503532199) (lf 68725718556749) (lf 3219847) (lf 15503532199)) (node (lf 1098981675319574692) (lf 15638257865) (lf 1884262) (lf 1098981675319574692))) (node (node (lf 11208302727) (lf 12101532530700077023240) (lf 140754200461528) (lf 11208302727)) (node (lf 17044108140551) (lf 12544308434414017740820) (lf 3195197) (lf 17044108140551)) (node (lf 385069) (lf 52232909938719) (lf 109961363914776) (lf 385069)) (node (lf 1548349) (lf 68727060930637) (lf 1548349) (lf 1548349))) (node (node (lf 110511187370119) (lf 5167947789) (lf 9445872513900345131228) (lf 110511187370119)) (node (lf 33537319477269) (lf 118761685926086) (lf 3342667) (lf 33537319477269)) (node (lf 8707709976289488437388) (lf 1153045214430691536) (lf 109961766567966) (lf 8707709976289488437388)) (node (lf 139100905971885) (lf 13577312604388730732592) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 113810124972175) (lf 16040845519) (lf 3187075) (lf 113810124972175)) (node (lf 10625473221738958618640) (lf 136903761928345) (lf 3490145) (lf 10625473221738958618640)) (node (lf 11879686313) (lf 1071984270166999238) (lf 138550545711156) (lf 11879686313)) (node (lf 1613893) (lf 2007267) (lf 1613893) (lf 1613893)))) (node (node (node (lf 10000343173) (lf 12027736546106405347334) (lf 16980549845) (lf 10000343173)) (node (lf 117108257235091) (lf 5839151123) (lf 3522845) (lf 117108257235091)) (node (lf 1035923583082487942) (lf 139103053766813) (lf 3506557) (lf 1035923583082487942)) (node (lf 12752142502) (lf 136904835915945) (lf 12752142502) (lf 12752142502))) (node (node (lf 1122313) (lf 8560262138234951729288) (lf 8389615707) (lf 1122313)) (node (lf 10256524826167014998022) (lf 9003002018649834406036) (lf 3178821) (lf 10256524826167014998022)) (node (lf 12483674284) (lf 1008928926708973774) (lf 131951596797976) (lf 12483674284)) (node (lf 11658617006051033448476) (lf 16175177901) (lf 11658617006051033448476) (lf 11658617006051033448476))) (node (node (lf 110511187370117) (lf 15906480269) (lf 9335178535360133824700) (lf 110511187370117)) (node (lf 990895282651873420) (lf 136904298930391) (lf 3424597) (lf 990895282651873420)) (node (lf 12819243183) (lf 15906414757) (lf 109962437656616) (lf 12819243183)) (node (lf 12819325087) (lf 9445818464106941382832) (lf 12819325087) (lf 12819325087))) (node (node (lf 792713258540826760) (lf 53331750395977) (lf 3260675) (lf 792713258540826760)) (node (lf 11611218085) (lf 6376104027) (lf 3285391) (lf 11611218085)) (node (lf 16174686381) (lf 1908841) (lf 131954818023496) (lf 16174686381)) (node (lf 1459212463857246212) (lf 2056371) (lf 1459212463857246212) (lf 1459212463857246212)))) (node (node (node (lf 13221666949) (lf 127008023109831) (lf 16443416757) (lf 13221666949)) (node (lf 99516339658901) (lf 14698602707) (lf 3309863) (lf 99516339658901)) (node (lf 92919941079177) (lf 121510330736797) (lf 98965710602256) (lf 92919941079177)) (node (lf 12752142502) (lf 16175145129) (lf 12752142502) (lf 12752142502))) (node (node (lf 40134925950983) (lf 1695949) (lf 138555311210682) (lf 40134925950983)) (node (lf 118757524668552) (lf 1761367) (lf 3408201) (lf 118757524668552)) (node (lf 3020201997) (lf 53332690051105) (lf 86871887822876) (lf 3020201997)) (node (lf 139100906021045) (lf 62129856897103) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 110512261243017) (lf 7449862223) (lf 17249050873) (lf 110512261243017)) (node (lf 122058542669978) (lf 136903762043033) (lf 3359063) (lf 122058542669978)) (node (lf 16040452263) (lf 1099005867595432100) (lf 138549740404776) (lf 16040452263)) (node (lf 12819226783) (lf 1007735) (lf 12819226783) (lf 12819226783))) (node (node (lf 945853788618653843) (lf 62128917192721) (lf 3416479) (lf 945853788618653843)) (node (lf 12148056197) (lf 53332555817045) (lf 3375481) (lf 12148056197)) (node (lf 1482931) (lf 66527500755017) (lf 136353669906516) (lf 1482931)) (node (lf 117111478853765) (lf 1126034062429536434) (lf 117111478853765) (lf 117111478853765))))) (node (node (node (node (lf 1106053) (lf 1630279) (lf 8389566517) (lf 1106053)) (node (lf 46732801155093) (lf 132506252353741) (lf 3522833) (lf 46732801155093)) (node (lf 1324114368627269638) (lf 53332555767837) (lf 3506553) (lf 1324114368627269638)) (node (lf 1482805) (lf 66527500509225) (lf 138553498501216) (lf 1482805))) (node (node (lf 2617368583) (lf 1035945575865442438) (lf 1693419988264583272) (lf 2617368583)) (node (lf 117108525670533) (lf 12544308438262509879364) (lf 3424565) (lf 117108525670533)) (node (lf 1044928033423917192) (lf 53332690001999) (lf 86871619387416) (lf 1044928033423917192)) (node (lf 12819341499) (lf 132506789159081) (lf 12819341499) (lf 12819341499))) (node (node (lf 40134926082057) (lf 7315529805) (lf 14020088509751603462204) (lf 40134926082057)) (node (lf 87421711769747) (lf 12618104422856248573974) (lf 3195211) (lf 87421711769747)) (node (lf 15906218149) (lf 1585320401323032608) (lf 131951865233436) (lf 15906218149)) (node (lf 12684992669) (lf 131407076245678) (lf 12684992669) (lf 12684992669))) (node (node (lf 918828891648401540) (lf 14966972615) (lf 17248952545) (lf 918828891648401540)) (node (lf 53328528777241) (lf 136903762026649) (lf 3408225) (lf 53328528777241)) (node (lf 132503030849705) (lf 128108608413863) (lf 126455917625396) (lf 132503030849705)) (node (lf 17181425852) (lf 811091) (lf 17181425852) (lf 17181425852)))) (node (node (node (lf 4630585349) (lf 47833655336967) (lf 16712114389) (lf 4630585349)) (node (lf 83417800140907063963435012) (lf 6107603027) (lf 3211543) (lf 83417800140907063963435012)) (node (lf 11745419399) (lf 68725718556701) (lf 3391869) (lf 11745419399)) (node (lf 1098981675319574676) (lf 15638257833) (lf 1966192) (lf 1098981675319574676))) (node (node (lf 13355786375) (lf 119310502125705) (lf 136905574121688) (lf 13355786375)) (node (lf 47830836387863) (lf 12544308438262509764628) (lf 3309885) (lf 47830836387863)) (node (lf 163831125229612) (lf 52232641437727) (lf 116558433779736) (lf 163831125229612)) (node (lf 68723570860061) (lf 68727060930605) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 110512261111943) (lf 15906513101) (lf 9445872513900345131196) (lf 110512261111943)) (node (lf 85837127663781805736230924) (lf 122060220809414) (lf 3178833) (lf 85837127663781805736230924)) (node (lf 1433647) (lf 1892579) (lf 126454441230366) (lf 1433647)) (node (lf 139100905971869) (lf 141303419347121) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 927837190414786694) (lf 1712209) (lf 3195139) (lf 927837190414786694)) (node (lf 1351717) (lf 9150593986187843240136) (lf 3514795) (lf 1351717)) (node (lf 97318390276241) (lf 1071984270166999206) (lf 1474612) (lf 97318390276241)) (node (lf 46734412161093) (lf 2007251) (lf 46734412161093) (lf 46734412161093)))) (node (node (node (lf 11074084997) (lf 113812943986823) (lf 16980549813) (lf 11074084997)) (node (lf 117108525670547) (lf 14430150867) (lf 3244321) (lf 117108525670547)) (node (lf 1384489) (lf 139103322218709) (lf 3539325) (lf 1384489)) (node (lf 1556658) (lf 128108608430249) (lf 1556658) (lf 1556658))) (node (node (lf 22541129293831) (lf 8560262142083443769480) (lf 8389615675) (lf 22541129293831)) (node (lf 1253401) (lf 9002984002601856041108) (lf 3227973) (lf 1253401)) (node (lf 4094042157) (lf 1004422578034032798) (lf 136349643374616) (lf 4094042157)) (node (lf 12685107381) (lf 16980484301) (lf 12685107381) (lf 12685107381))) (node (node (lf 110512261111941) (lf 1695823) (lf 9445872510601273245884) (lf 110512261111941)) (node (lf 990895282651824268) (lf 123709622509721) (lf 3473749) (lf 990895282651824268)) (node (lf 16040468655) (lf 1099008067021586628) (lf 123156577386536) (lf 16040468655)) (node (lf 1564847) (lf 9445818463007429755056) (lf 1564847) (lf 1564847))) (node (node (lf 936845489248256136) (lf 62128917192781) (lf 3293443) (lf 936845489248256136)) (node (lf 12148088997) (lf 8255168603) (lf 3457393) (lf 12148088997)) (node (lf 11879653521) (lf 66528037642343) (lf 136352864600136) (lf 11879653521)) (node (lf 117111747322053) (lf 1859795) (lf 117111747322053) (lf 117111747322053)))) (node (node (node (lf 13221798021) (lf 118211393151111) (lf 8121147495) (lf 13221798021)) (node (lf 117108525703317) (lf 14430134419) (lf 3326247) (lf 117108525703317)) (node (lf 97318121824393) (lf 139103053717661) (lf 109960827043856) (lf 97318121824393)) (node (lf 3557105689) (lf 16712016073) (lf 3557105689) (lf 3557105689))) (node (node (lf 40133852209157) (lf 1794253) (lf 2072701) (lf 40133852209157)) (node (lf 14496768148) (lf 12618104422856248672326) (lf 3424585) (lf 14496768148)) (node (lf 11879686309) (lf 53332689952801) (lf 98966515908636) (lf 11879686309)) (node (lf 139100906021021) (lf 62129856897071) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 9887797121270329483268) (lf 14027448519) (lf 17249050865) (lf 9887797121270329483268)) (node (lf 122058542669966) (lf 136904298930389) (lf 3473751) (lf 122058542669966)) (node (lf 16040583343) (lf 1099008066618687652) (lf 1376296) (lf 16040583343)) (node (lf 17248542909) (lf 974931) (lf 17248542909) (lf 17248542909))) (node (node (lf 1220629) (lf 101553901350691461298487312) (lf 3449251) (lf 1220629)) (node (lf 810742502202318980) (lf 68725987057755) (lf 3408249) (lf 810742502202318980)) (node (lf 12550840499) (lf 66527500754985) (lf 138552693194836) (lf 12550840499)) (node (lf 13490495621) (lf 8389599349) (lf 13490495621) (lf 13490495621))))) (node (node (node (node (lf 1204357) (lf 47834058006599) (lf 7852433461) (lf 1204357)) (node (lf 46731190509573) (lf 132505178579089) (lf 3178773) (lf 46731190509573)) (node (lf 11745435815) (lf 68725987057741) (lf 3539321) (lf 11745435815)) (node (lf 93091568025196665124454420) (lf 16175145191) (lf 1835104) (lf 93091568025196665124454420))) (node (node (lf 2617434119) (lf 1646665) (lf 141303956185305) (lf 2617434119)) (node (lf 117110136283269) (lf 12544200348022960848916) (lf 3506485) (lf 117110136283269)) (node (lf 1044931881915957384) (lf 53332690001951) (lf 92369177608216) (lf 1044931881915957384)) (node (lf 16845873339) (lf 136904835670185) (lf 16845873339) (lf 16845873339))) (node (node (lf 92918464454791) (lf 6241755205) (lf 141304224653501) (lf 92918464454791)) (node (lf 102815008792731) (lf 119311441748167) (lf 3244363) (lf 102815008792731)) (node (lf 15906349229) (lf 141302345474265) (lf 138548935098396) (lf 15906349229)) (node (lf 16980091053) (lf 1974385) (lf 16980091053) (lf 16980091053))) (node (node (lf 87420906365063) (lf 16040714439) (lf 1157563659344281824) (lf 87420906365063)) (node (lf 53328528777233) (lf 123709622395033) (lf 3440993) (lf 53328528777233)) (node (lf 11879702673) (lf 127008828350631) (lf 131953475846196) (lf 11879702673)) (node (lf 17181425840) (lf 679987) (lf 17181425840) (lf 17181425840)))) (node (node (node (lf 2483134469) (lf 56629748359175) (lf 16712114357) (lf 2483134469)) (node (lf 86321931657363) (lf 5704933395) (lf 3277079) (lf 86321931657363)) (node (lf 15503581351) (lf 139103053766869) (lf 3416479) (lf 15503581351)) (node (lf 1098977826827436180) (lf 132506789404841) (lf 2031736) (lf 1098977826827436180))) (node (node (lf 11208351879) (lf 128106595147913) (lf 140754200363224) (lf 11208351879)) (node (lf 47830836371475) (lf 9003002018649834406084) (lf 3350935) (lf 47830836371475)) (node (lf 1433773) (lf 12913153249393756454942) (lf 123155503644696) (lf 1433773)) (node (lf 68723570810909) (lf 1639371844329504812) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 92918464454789) (lf 14832738501) (lf 9445872513900345000124) (lf 92918464454789)) (node (lf 846763051944411276) (lf 136903762043093) (lf 3375445) (lf 846763051944411276)) (node (lf 7449468967) (lf 15906709701) (lf 131951999451166) (lf 7449468967)) (node (lf 139100905906333) (lf 9445818464107210014896) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 26940249612297) (lf 53331750412361) (lf 3227907) (lf 26940249612297)) (node (lf 99517413531813) (lf 8265118743802991411352) (lf 3359079) (lf 99517413531813)) (node (lf 132503030833321) (lf 1044962122311188646) (lf 116561655005256) (lf 132503030833321)) (node (lf 46734143692805) (lf 2007219) (lf 46734143692805) (lf 46734143692805)))) (node (node (node (lf 13221568645) (lf 127008023060679) (lf 2007253) (lf 13221568645)) (node (lf 117110136283283) (lf 14698586323) (lf 3326241) (lf 117110136283283)) (node (lf 89464347790445215167578120) (lf 123709890863261) (lf 3383707) (lf 89464347790445215167578120)) (node (lf 1458342) (lf 16712081641) (lf 1458342) (lf 1458342))) (node (node (lf 40133315338247) (lf 8560262142083443753096) (lf 16980599003) (lf 40133315338247)) (node (lf 10330320810210796666888) (lf 9003002017000365523092) (lf 3211591) (lf 10330320810210796666888)) (node (lf 7315267629) (lf 1843297) (lf 138548666662936) (lf 7315267629)) (node (lf 12685107357) (lf 16980484269) (lf 12685107357) (lf 12685107357))) (node (node (lf 92919001391241) (lf 6376005711) (lf 141304224751857) (lf 92919001391241)) (node (lf 1302559) (lf 136903762043081) (lf 3490133) (lf 1302559)) (node (lf 12819226791) (lf 1099008067021586596) (lf 126455112319016) (lf 12819226791)) (node (lf 1564831) (lf 1007733) (lf 1564831) (lf 1564831))) (node (node (lf 936845489248239752) (lf 62128917192777) (lf 3326211) (lf 936845489248239752)) (node (lf 11342749829) (lf 14967070875) (lf 3482023) (lf 11342749829)) (node (lf 16174686377) (lf 62129454243913) (lf 138551887888456) (lf 16174686377)) (node (lf 13758963909) (lf 1859763) (lf 13758963909) (lf 13758963909)))) (node (node (node (lf 7231862348606289805445) (lf 127008023044231) (lf 8121147479) (lf 7231862348606289805445)) (node (lf 99516071190661) (lf 981902380739747986) (lf 3522857) (lf 99516071190661)) (node (lf 128104984289447) (lf 1826911) (lf 126453501706256) (lf 128104984289447)) (node (lf 8120606761) (lf 16712016041) (lf 8120606761) (lf 8120606761))) (node (node (lf 40134925950981) (lf 1794255) (lf 14020088513050675347548) (lf 40134925950981)) (node (lf 118757524668552) (lf 12617996332616565440534) (lf 3457353) (lf 118757524668552)) (node (lf 12685025453) (lf 1585320401457348688) (lf 109961632350236) (lf 12685025453)) (node (lf 12685058221) (lf 132507192058031) (lf 12685058221) (lf 12685058221))) (node (node (lf 86321394720901) (lf 14966989007) (lf 17249050849) (lf 86321394720901)) (node (lf 53328528793629) (lf 123709622493337) (lf 3211615) (lf 53328528793629)) (node (lf 1450033) (lf 1099008067021340836) (lf 109963242962996) (lf 1450033)) (node (lf 17248542897) (lf 1007715) (lf 17248542897) (lf 17248542897))) (node (node (lf 46731190509587) (lf 132505178595529) (lf 3514795) (lf 46731190509587)) (node (lf 1368103) (lf 68725718605909) (lf 3424633) (lf 1368103)) (node (lf 12148170899) (lf 66528037642313) (lf 1736788) (lf 12148170899)) (node (lf 14295867589) (lf 8121131093) (lf 14295867589) (lf 14295867589))))))
set_option maxRecDepth 65536 in
private def p2514247 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6422c9c20b0579 0x6520c4c18907de 0xf84152419182f6 0x14c0054595887e) (w 0xf7415f45978096 0xfa422842bf858a 0xc9c15f42c588aa 0x11460e0818c87d3)) (q (w 0x143222ac51709b5 0x166e27285998a1e 0xd7a0cdc15b0335 0xdb21acc35907d6) (w 0xfb4158435f87ee 0xa2c15442b18572 0x24404f800a8573 0x27e05683e88123))) (q (q (w 0xfa62b383b10ad5 0x74e0e981d90265 0xfb617282eb0add 0xfb42ba82e30af5) (w 0x14ac170852c87db 0x16421f6c3ed0a6a 0x142c262452b88b6 0x15be28b84e28a5b)) (q (w 0x10ba2bac52b0b1d 0x143c268459d874e 0x136a2d0c4e50b3f 0x15be15e84db8ade) (w 0x13aa2d1c10b06dd 0x102421544eb89da 0x134e28084d28b4b 0x161a0fac1f5055d)))) (q (q (q (w 0x2ca2d3c57905ce 0x28c2a0448d891a 0x5ac09945418a7a 0x103c204856a8b53) (w 0x1024209857a8b57 0x15b4051857e8af7 0x128c27084c88b5b 0x2a251c12d0472)) (q (w 0x70c2274097812e 0xf6415644c9882a 0x4240cc42a7854e 0x4ca2d8c1d70b5f) (w 0x2742b045b38872 0x6322a0c5410136 0x4f4099456182f6 0x16de2d083448b6b))) (q (q (w 0x6620e6c1cd0319 0x16dc15645b9820e 0x16ee27684d6855b 0x13f22dec50109fd) (w 0x145c27745bf8b3e 0x145e1fc819689df 0x7322e0c5bf0849 0x7a20e6c17b082a)) (q (w 0x140428845c38392 0x25e05380968b8b 0xad2053c40d0859 0xf6c22042b583f2) (w 0x93612683548b8f 0x30a2e4c40b0859 0x23c2cb45cb8132 0xee22cbc0c1017a))))) (q (q (q (q (w 0xbdc19945cd84a2 0x37406c826505ef 0x173e0fc835a8667 0x174620682e10859) (w 0x139c2e9c5010979 0x175e1a185d58456 0x7ca2ecc4f908dd 0x8e4261846b0966)) (q (w 0xd6c0a283b88bb7 0x72c09945dd86aa 0x176426341bb8376 0x10ea2ecc2390006) (w 0x60c1fd81950352 0x166e2cd84408bbf 0x8042ee45e1868a 0x17960bd818e8bc7))) (q (q (w 0x4ca2f3c3b506a9 0x11da0dec1bd039e 0xf342e641cf88f2 0xd5c094835b0282) (w 0x12cc0f843cd81ea 0x7c611c84c308d6 0x14a223bc1810265 0x22415444798322)) (q (w 0x10a2259c407060a 0x7440f245cd881e 0x15be2b783408bd3 0xd942f5c40b0851) (w 0x17be13b83448bdb 0xd022cdc59b0681 0x27e070809f09b6 0x74a260c4ed0981)))) (q (q (q (w 0x13b60f481e7038a 0xaa2269c4d30a21 0x135c2f8c44107c2 0x129c23e847f0a22) (w 0x11bc001447d894a 0x100c23e446f88e2 0x11f6205835488e3 0x65223fc249087d)) (q (w 0x129e08784a588ee 0x2c101823d0bbd 0x8f623e8357003a 0xfea26bc17b0315) (w 0x4cc25381810352 0x120424f41a9821e 0x14460bf800a893f 0x10b4163840b0479))) (q (q (w 0xe0c115423d8816 0x31c069438384ee 0x120624084a88bbf 0x6240c680fb0a21) (w 0x144607c84d68953 0x6a60c881a903ba 0x5c0eec2510405 0x3d41e6835706b6)) (q (w 0xc411e43cd881e 0x17ce230858c847b 0x15e42ae80450706 0x10fc286847b0976) (w 0xa740bf83fb0862 0xc410280fb0016 0x17920bfc3a90816 0xd6c12882030036)))))) (q (q (q (q (q (w 0x10f411e83cd02fe 0x6742b6417f8816 0x42c1e6c55d047b 0x14e41b3836502fe) (w 0xc0c20182170542 0x9dc114417f8bda 0x4b6250812c842f 0x4ca218c4c70471)) (q (w 0x13dc27a447b836a 0x12ee0a1818c8943 0x1024263c45b0851 0x12fe27b84be89eb) (w 0xedc22944918922 0x10241b284c689ef 0x17d61db83568a1b 0x11a623584690005))) (q (q (w 0x10a421682c70351 0x156c0ce856b0b56 0x14341b383650216 0xd020bfc53902fe) (w 0x14ac21441a9860a 0x27a163c40b06ca 0x75c0c8409f864e 0x5fe0bf858288d7)) (q (w 0x75c0ce81910ad9 0x42c04f85510aba 0xb1c181817f040a 0x3ec005409f8a72) (w 0xd6a0bfc3fb0532 0xb3c216450d8402 0x12a620784a88ab7 0x50c09981a702fd)))) (q (q (q (w 0x43c0bd85e5031a 0x103c1b38031012e 0x34204bc09f0afe 0x75c199409f818a) (w 0xafc26d834282ff 0xa640c183fa831b 0x254062807a834f 0x15b203dc2990306)) (q (w 0x42c2ae4097812e 0x14e404b819d018b 0x29e17280a6812f 0x1d2199c2db0859) (w 0x16dc259436780ae 0xcfa2d5c28b060a 0xcdc0bf45b789b6 0x1f401980b882ff))) (q (q (w 0x134425e82b90706 0x1394273850f0a02 0x11842c68277067e 0x15740bf8551064e) (w 0x15e411082690216 0xb6c17583030b06 0x102c053842d0afe 0x25c1b28031040a)) (q (w 0x137a0bfc2c7080a 0x9a619882390a5a 0x30a036c15900d9 0xcc617582c780b6) (w 0x11ea0bfc17f0ad9 0x5e41b341bf837e 0x4cc0d284a686cb 0x43c20785e50286))))) (q (q (q (q (w 0xc40bf80910952 0x1102048c5ed012e 0x10342ad409789a6 0xd9e1ce842e82ff) (w 0x6fc217c5110265 0x12a61f2836088f7 0x8f425ec17b032d 0x11341a8818a89a3)) (q (w 0xfcc09e818a86a3 0xaa2269c141089a 0x1a403a4097812e 0x143e0bd81928a03) (w 0x4ca296c30d0551 0x156e0e881d501f2 0x179620682dd0855 0x17b61c4834d06dd))) (q (q (w 0x6440ab81d108f5 0x17de0ab819488f7 0x163a2fcc29d0595 0x5ec2fb45fb8346) (w 0x17dc1c481128bef 0x173623185cd022a 0x7440df840f085d 0x4362e6810d0322)) (q (w 0x4ca217c3890851 0x10ba0dbc1b7038a 0x43411e41c58816 0x55e0ab81e6821b) (w 0x436268810d0bf5 0x2da11ec47b0979 0x64205bc22b0922 0x99c1e1442f83aa)))) (q (q (q (w 0x12461f2836288f7 0xdb225ec40b0855 0x7540db44d1869a 0x17a22e6c1e703d2) (w 0x5cc0b48133036e 0x10bc0df45e98b9a 0x17de0a88198885f 0x12f22fdc39d0af1)) (q (w 0x43429c84bd85d2 0x118c25e45fd88c6 0x30400980bc8bff 0x180e1c485c88c03) (w 0x7940f4817103a5 0x7540b981328c0b 0x181e0f281e903a2 0x109422085c509fd))) (q (q (w 0x67c217852889ff 0x115427d442f8a6a 0x7540cf84788b8b 0x10942e282c088f3) (w 0x74409946098516 0x4cc20c85108c17 0x67c294847903a2 0x342217c535085e)) (q (w 0x10bc0c84479818e 0x43429a819f0a52 0x16fc154410d8bfa 0xdf42b8442f884a) (w 0xea41ae4511870a 0x16fe1d8844c86bb 0xdba2dac1530b69 0x170429645fd805a))))))) (q (q (q (q (q (q (w 0x17162e284248a5b 0x18261ff841f0c11 0x18361f583f70315 0xa0aac15503cd) (w 0x106411e41cf839e 0x183e0ea8132847b 0x14b22e2c5c50579 0x63a296c3ff0516)) (q (w 0x107c29644bb8976 0x6640ac80dc8a5b 0xe5c214415983b6 0x7542fb81e683b7) (w 0x71c0dc81330bef 0x184e11e856c8c23 0xac0054615833e 0x71c0dc81328c2f))) (q (q (w 0x185630a858e8c33 0x185230dc1d70331 0xd3c22546158bfe 0x14a40d18568869f) (w 0x67c0ce85348ad3 0x185408645358ad2 0x1b6017806c821b 0x1142207c40f09ad)) (q (w 0x105c2e744518136 0x173e20885f48ad3 0x164a286c4170a19 0x72c26945938842) (w 0x178e20b85e289a7 0xa23ac4750005 0x11cc001446d88da 0x11ce26182388007)))) (q (q (q (w 0x8e2261c4c50471 0x12c424942398996 0x121625884848927 0x12aa239c50908e5) (w 0x142c23644ab8a16 0x12c628584c288db 0x12d2244c4f90911 0x13cc00144b589f2)) (q (w 0x122e270848a8007 0x127223ac4e108e9 0x12bc241449d895e 0x125e25784968907) (w 0x662257c41509a5 0x28400544a7894e 0x82c2b244c38126 0x42400544c58abe))) (q (q (w 0x5c430544cb8a2e 0x134e0f481e502ce 0xada270c1d503cd 0x5042d944f383d6) (w 0x10aa0a0c2c5089e 0x4ca27cc40d059e 0x8e20b8c17102ce 0x652138c27104ea)) (q (w 0x75c2a8450983ae 0x113e21c844e8a17 0xd120fac31903e9 0x10d422045b384ea) (w 0x11cc26641ad835a 0x4d609a8444899b 0x151a2fac02906c5 0x15822a3c1c30382))))) (q (q (q (q (w 0x17d2305c4150386 0x70c26b4027804e 0x11742c645f5882a 0x4dc09a46158b22) (w 0x90c1228594826b 0x91614a82ca826f 0x11322cac5d50689 0xa74166444d8872)) (q (w 0x5cc0b481328bab 0xd042d082a882d3 0xf741f084fe82e7 0x16862de842489ff) (w 0xd042cd84e707b6 0x166e275850487b7 0x169204dc09b0399 0xa2c21741cd88b2))) (q (q (w 0x73617481cc885f 0x6e430c816909c1 0x144c2e342e98c0e 0x167c27e85bb084a) (w 0x1696016822288b3 0x6540cc81830c2d 0xac2fe45c78c02 0x181e10585d68bfb)) (q (w 0xb061a084db0581 0xd0a26dc45b0855 0x30230bc4250b36 0xda408945c78b8e) (w 0xba21b4c03102b6 0x9dc30b42e988ba 0x102426d461786fe 0x18761cb842c89b7)))) (q (q (q (w 0xb2a30fc39d0b91 0x120c02e46218a2e 0x120e025800a80bb 0xb2c16482650445) (w 0x8241b04623853a 0xdec2ab42098776 0xb406046258aa6 0x106c05185608c4f)) (q (w 0x2fe00a80be8c53 0xdb2248c4910b25 0x11f2048c36b0122 0x66a23ec389069a) (w 0x4442f6419b82ba 0x76e22b81da8c57 0x76a22bc55b0321 0xb5c21641db8816))) (q (q (w 0x5c40f042d7873a 0x172e02885ca8ab7 0x112a0c4c0f50311 0xb2a316c3b10822) (w 0x136a317c2c904ca 0x15c05c463185ca 0x18d61cf80a68c67 0xad231bc3a70ba1)) (q (w 0x104c0fa42b5882e 0x18e60e981e083eb 0xf5231dc45f0691 0x55c091463d82ee) (w 0x11361d8844c82af 0xad20a4c1490771 0xd341ad42b58532 0x16fe20885be8c7f)))))) (q (q (q (q (q (w 0x173a11ac05b0469 0x18c03b4641827a 0xc9c1a04063850e 0xc0c2e082a4850f) (w 0x190e0c181968b83 0x302322c0930569 0x189c122404b8096 0x1034172842a848b)) (q (w 0x191e08581968c4f 0x28e051841b031d 0x1886015802d0c41 0xaf2324c397014d) (w 0x3d4051464b88aa 0x188406040a382f6 0x193e175861e8c9b 0x19460bd8419031d))) (q (q (w 0x1942329c05b0181 0x264005465181ea 0x5f40c54655811e 0x5842d4465781ea) (w 0x196600e80fc8b53 0xd841b1814f0205 0x53e1a685a28207 0x73a104c3770411)) (q (w 0x16221b1c0810116 0x66232dc37b06fe 0xb8c061406d80da 0x38c1a1465d80b6) (w 0xe340a7465f84f2 0x198e13b85948cc3 0x48a332c0f50be9 0x43c268412382a6)))) (q (q (q (w 0x19a61cf84288ccf 0x5fa335c0f90b9d 0xc0c15c466d873e 0x10640da86568573) (w 0xdb41338220836b 0x19c602480b88cdf 0x168a339c2e50179 0x384143466f8cde)) (q (w 0x19d60c08192850f 0x19822f5c4610bd5 0xb9c1634677840a 0x2e402d82ec858f) (w 0xc042d94679817a 0x58e0b185008b67 0x17aa1a5c25f0695 0x7540cc4397872e))) (q (q (w 0x94c0a4450188f6 0x94e17186448293 0x195a226c4110899 0x2431145eb8832) (w 0x10be20f842e8c47 0x13fa22cc3fd08b1 0x5840ab44ff87b2 0x4de201813682af)) (q (w 0x10ba1edc3fd07b5 0xc2c09b442f87fe 0x191607785f4826f 0xb12288c5110c49) (w 0x2a4161425184a2 0x2a6210820b0526 0x13ca162c20b06c1 0x115415e82290512))))) (q (q (q (q (w 0xa2628284c109f6 0xd86212859b0689 0xcbe25884df065d 0x12c6210820b0585) (w 0x167c185847f0549 0x121c04644df8b32 0xb7c061446988d2 0x13ce13c8360890f)) (q (w 0x18962a883270b05 0x195e13d82790ae5 0xd2233dc3ef0c8d 0x194c2ae43498696) (w 0xb9e173810d0697 0xade1f583f5056d 0xfae0248109024d 0xdb233ec39f0ab9))) (q (q (w 0x19fe1a6810b071a 0x5ce19082fb02e5 0x168217dc27703e1 0xb222d0c4e707b2) (w 0x93c128429d853a 0xfdc1f7835c849f 0xb2629a855c84a3 0xdb21aec41d0b15)) (q (w 0x123229ac3f7072a 0x1e4234448d88da 0xc94190843088d3 0x65408384768d03) (w 0x7b42ec44778332 0xac617182b08d07 0x8820fdc1fb0142 0x102c16b402d805a)))) (q (q (q (w 0x121e050848685af 0x8a2061c0a10185 0x19641aa46858416 0x26405c468786ae) (w 0x1a2e086855c8d13 0x1242346c0930179 0x145c16644918416 0xac08e81128d1f)) (q (w 0x115427784908057 0xc60188222823b 0x126a111c3bd0945 0x2f21dec10308ea) (w 0x133413e4475813a 0xc06180834484fb 0x137a248c1d703cd 0x144344449b8516))) (q (q (w 0xfe61fc82cc8947 0xf22266c08b08dd 0x11a212dc25b04ae 0xeac1e543c98052) (w 0x68c2ae4137826e 0x7bc10385d889bf 0x26e04d8548840f 0x1a262a4817b08a1)) (q (w 0x1a22348c11106dd 0x137c344c5390832 0x1a4e0868587060a 0x654307c1d10c1d) (w 0x10bc349856c8d2b 0x26e04d85388d27 0x1a5e2a384190ac1 0x123234cc19f0ac5)))))))) (q (q (q (q (q (q (q (w 0x1e40d4808701be 0x21e34b856a80f3 0x6a618582ff0861 0x15b2246c10d0b0d) (w 0xc14043809b8136 0x1f424684df0606 0xf22043c19f0d26 0x115415282bd0022)) (q (w 0x182427e84fb0b3e 0xa2c20f83ff084a 0x15ae305856c8793 0x13ac15e802900f1) (w 0x182427d850508aa 0xa2c20f83ff084a 0x67c34980870792 0x1632014c48d09be))) (q (q (w 0x164203cc5490bd2 0xbc08940878ad6 0x7b41068206805f 0xb0c05883628227) (w 0xa2c0f681130472 0x81e196832b0102 0x9c411c82490795 0xf2622f85868657)) (q (w 0x96419680b30585 0xd8c0018239091e 0xe040808b0516 0x22e2c285f50ac5) (w 0x137c182809b0b21 0x10bc0868587033e 0x2ce1f883548137 0x67c04d807d010d)))) (q (q (q (w 0xcc05c85388137 0x4d409c8105022e 0x12ac24e81b30256 0xb0c10984b70972) (w 0x416192807d08d2 0xd408b802500e1 0x6cc07581350272 0x122c24484ad092a)) (q (w 0x32c0828001011a 0x126c1a28445086a 0x90c0f682490496 0xc9c0cf84df0516) (w 0x4415181150052 0x16642838485093e 0x13ac27d845509fa 0x107c1ff84250a0a))) (q (q (w 0x9605e85288003 0x9401ac50b0321 0x40f8822705da 0xaec15080110136) (w 0x1f426f819f0846 0xc841928327066e 0x1702000c1150052 0x404d802587fe)) (q (w 0x608a841f0516 0x5ec20c84bb0d29 0x1f40cf810d0ac6 0x6c41d740018002) (w 0xe0c1ef843f0882 0x82c01d84f1004e 0x7c423981cf0962 0x32c222403b8472))))) (q (q (q (q (w 0xec1218249068a 0xa4190832500fe 0x940088303022a 0x115427e85990516) (w 0x13ac26084fb09de 0x107c1ff84250a0a 0xa4344856c8053 0x40cf84df0136)) (q (w 0x1582000c48d022a 0x10ba014c5490382 0x11442a1403b8606 0x158c20c817b0a5a) (w 0x4540cf84df0a5e 0x45434580010076 0x149a000c1150136 0x14e201dc00109be))) (q (q (w 0xbea038c56d0342 0x141427583610b66 0x111203fc3ff084a 0x10640d5818f04a2) (w 0x151a046c18901ea 0x20e29b81890106 0x166415281eb0119 0xa2c21284fd0b3e)) (q (w 0x1f401d841f07fe 0x10bc01d807d0106 0xdc115408380e2 0x125c1b1811301d6) (w 0x4409b832b03e2 0x157201bc0810112 0xbb405e409b8002 0x111412481f1044e)))) (q (q (q (w 0x142c0f040cb8356 0x3cc1d9835881d7 0x32c31c41058736 0x4427e8599020a) (w 0x1894012842503d6 0xa8419b83250642 0xffc211828b0576 0x960bb807d083e)) (q (w 0x32e07a8157037d 0x32c2b6808900f1 0x942c3846503d2 0x962c681770736) (w 0x6fc2d481d903cd 0x13b2065c1b50312 0x22401b854902be 0x1fc19e80cb0ada))) (q (q (w 0xc94190862508ce 0x108c15d8337064e 0x16641e3807d016a 0x140c25085050982) (w 0x13f42cf82a50022 0x26c2c88025084a 0xffc145841f0106 0x74c1a381e4806f)) (q (w 0x33c18b80650b96 0x5ac2d480c701a2 0x1962a880eb02ea 0x95c16180230455) (w 0x4b4197811308de 0x53417a8435075a 0x6ac0db8441088a 0x204103854900ca)))))) (q (q (q (q (q (w 0x7b4046856d0112 0xdc2c382c70af2 0x130415281eb0022 0x14142cf859908aa) (w 0x9421284fd09f6 0xffc145807d0b22 0x10bc041809b083e 0x80c02881288023)) (q (w 0xde2d481e0804b 0x4401d866500e1 0x1960dc85a88077 0xa8433c807d085d) (w 0x157403fc4230576 0x16a2041c3370002 0x2360f481e503a2 0x6e430c85a909c1))) (q (q (w 0x32e1e4809b811a 0x401d855d0106 0x9c08140118022 0xee1c6863e804f) (w 0x135a041c20d0585 0x1a403940cf81ea 0x81433084c481a3 0x5940b7813281d7)) (q (w 0x20e05880828207 0x704058c419019d 0x15b4008830d0a92 0x684067c0010aba) (w 0x31c0db855a8227 0x37406d810700da 0xcbc285819904aa 0x15e2036c31f0aa2)))) (q (q (q (w 0x162a08ac5a70ca6 0x12c410281178cc2 0x7bc23780af0586 0x2be145841f0106) (w 0x2bc04180030555 0x13f427d859f08aa 0xcb40d48115084a 0xa2c089853900da)) (q (w 0x1574179841f07fe 0x1524181830b0002 0xe0678011061a 0xda032c0650921) (w 0x152406d81c9018e 0xc9c31283050a16 0x44065831f0576 0xc2c880010aba))) (q (q (w 0x4619b807e8007 0x15b430480ad0069 0x4641ad40358a72 0x68401a4037823e) (w 0x4201ac0030a72 0xc142a440118606 0xbb41d083ea80db 0x1242d780c103be)) (q (w 0x264047808d0016 0x10bc18285490392 0x19e403e80110b22 0xd4000855d0b0e) (w 0x4615082bb0846 0x1fe102820b022d 0xa2c2e280010aba 0xc08a841f07fe))))) (q (q (q (q (w 0x157401a8011066e 0x11e409940018002 0xe540a74003837a 0xd60bd86948023) (w 0x6fc0ea81070a1d 0x117c032808c8107 0x236081812680cb 0x2e4083810b0055)) (q (w 0xae0eb819903c2 0x19fa047c1ef0d05 0x23204cc66108f6 0x44323822d0302) (w 0x53a046c3a50216 0x104405940af871e 0x2ce316839b0762 0x7a063c47b06d9))) (q (q (w 0x14d200fc3590292 0x42c00886470a02 0x4a411882ee8023 0x16e2065c359085a) (w 0x42c740cf8c1e 0x1a54077840e81b7 0x3be0bd80db0106 0x234016c02d024d)) (q (w 0x11ec133813302de 0xd7c2d1842d02ba 0x6041fb81990726 0x19a2046c10b032e) (w 0x3bc2b641138816 0x4561c9842881df 0x173a041c0830161 0x124005411781e6)))) (q (q (q (w 0xec41cd83568233 0x18342e78132823f 0x4a40a881bb0bd6 0x3d402d83a1024a) (w 0x4b621381288257 0xd6c1ab801b03b9 0xc9c07082c0826b 0x4e60e4853c826f)) (q (w 0x4d20a4c2030bb9 0xb209ac1890c1a 0x6041af82670206 0xb60858647015e) (w 0x8cc11b825d0449 0x23633d808c815f 0x1722081c1d308ed 0x2342c5414d873e))) (q (q (w 0x53e15d8421011b 0x36c0a8c4630b0d 0x9dc2db859282cb 0x144096860082df) (w 0x60c0f0800b0286 0x16c4081819502d6 0xc9c312850b0a72 0x5bc046412d8576)) (q (w 0x236181828b0576 0x63e03e83310af1 0x15e41d382eb0469 0xaf419f820504da) (w 0x133c2cf845509ca 0xa2c046818f0552 0xc0c06d80ef080e 0x17cc096853902ca))))))) (q (q (q (q (q (q (w 0x42ba816501b6 0x3a413d8344811b 0x102c07680ca825b 0xea41f18187073e) (w 0x7840d584450882 0x4b429181750a16 0x139428982870b1a 0x13642cf85bb0902)) (q (w 0xaec15083030552 0x2d419b84070516 0x42ba40cb810a 0x36c230808d0196) (w 0x36c0a780ef02ca 0x662046c0db0226 0x10f42ba40cb82ba 0x7240b0814081df))) (q (q (w 0x2242a4414f8b86 0x63e175836682cb 0x15e20c8c1530281 0xe0a0d4c4db05d6) (w 0x148c26e8043097e 0x142c19384d3057a 0x108410581db0b1a 0x7240f283890b16)) (q (w 0xa2c2ae85490b0e 0x102421480890352 0x10c1c141b3839a 0x6ce04681b28087) (w 0x115428583270b25 0x50417c82a9099e 0xa2c2e181e502a6 0x189430285228283)))) (q (q (q (w 0x115425f85930086 0x152425984cf09aa 0x101c14582bb0282 0x76c2c686110416) (w 0x15742c383890b16 0x73420484290352 0x10e29c808d0366 0xd420a0c1c30ad9)) (q (w 0x12bc099843902fa 0x7940f481530ada 0x10c0a084090852 0x6742ae404388b6) (w 0x10a41ce82ee8283 0x1a2c22d84090856 0x2d404682bb0542 0x108416240438086))) (q (q (w 0x10c1b984f482fb 0x80c0e3824e8087 0xd541ab801d0cb2 0xd3420883b1070e) (w 0x6a630784a6803b 0x190430741b3838e 0x36e02180da836b 0x6d60f281b503d1)) (q (w 0x186430781550ccd 0x5561a681b5038e 0x55201ac66b0069 0x163a0aac0db06e6) (w 0xd3401a40438086 0x6d61278202806b 0x5840f140fb81f6 0x64a0dec0990c1e))))) (q (q (q (q (w 0x9fc1ea41bf8306 0x10dc0b481f70482 0x67c2ae416986aa 0x7362d481268383) (w 0x16fc22683f102d1 0x7020b4c3b10822 0x16320e7c0430136 0x6f20ecc55d0702)) (q (w 0x16220dec34d022e 0x76e1b9838102d2 0x70c0ed812b0aad 0x55429885710aca) (w 0x4ae0e7804301b6 0xd5c1aa81c301f5 0x10441a683b1003a 0x761b985110ab2))) (q (q (w 0xec407b81b506a9 0x3ee208834d023e 0xdcc0de83730542 0x196c0bb81e8823f) (w 0xe141bf801d023e 0x32a08fc2a1044e 0x18641d883cf02b6 0x47c0d9865b02ee)) (q (w 0x89c1c2837f003a 0x36c1b982a10256 0x11740ec40cb8086 0x155c1c08588823f) (w 0x10c08f80da8257 0x3dc01d40cb8196 0x45c0d4403b83fa 0x32c1b98117869a)))) (q (q (q (w 0x65a065c58b01b6 0x5a42ac40db87e6 0xdcc04d811f8aa6 0x128c00541558002) (w 0xdd430a81548367 0x10f4021800106fa 0x6d630881558196 0x6d20dec1070399)) (q (w 0x6f430c40ef81de 0x15cc2ac853300b6 0xdf41ba81b508ba 0x6e4077800106e6) (w 0x2077c0cb02aa 0x32c077804306f6 0x31e063836e8197 0x183a077c39902d1))) (q (q (w 0x3bc2b341558c8a 0x47a077c1a10abe 0x78a08fc00106e6 0x47e08f817702aa) (w 0x3bc08f80b10ab1 0x442b240ef8346 0xf1c2ae81a10abe 0x4aa008c00106ea)) (q (w 0x2c401ac373006a 0x41ba83c70022 0x32c02181a301de 0x1864067855c8023) (w 0x10c00881a3038e 0x6fc00540118196 0x198408581d50432 0x10442b2803b0132)))))) (q (q (q (q (q (w 0x6842af856706ea 0x10c06584df0002 0xd201dc01108ba 0x68c058855906ea) (w 0x10c00080cb0076 0xec0e1801108ba 0xf3c1df86188023 0x15941f4817701f6)) (q (w 0x6841b9843d0ace 0xee07a8134806b 0x741bd80350195 0xdfc1c2843d0c2a) (w 0x10c0008011044e 0x70c01d40358542 0x185400e8035082a 0x41c2837f06e6))) (q (q (w 0xa8400882270086 0x7dc2f34011887a 0x10dc1898452803b 0xee0e984a4806b) (w 0x472021c3bb0445 0xa440b940cb8842 0xb61c7802c819f 0x1762077c0ad026d)) (q (w 0xdf42c5403f807e 0xfdc0ca40fb8aba 0x47e10c800a823b 0x10540dd844f0265) (w 0x4d60ae80988257 0x4de2b383750ac9 0x4ac08381230325 0x3d41ac84470892)))) (q (q (q (w 0x2c605881cb02f6 0x48e2b983750ae1 0x442bd8389098d 0x29406a412b8592) (w 0xe2c2b4415580be 0x97c03a4169869a 0x7a20b9c06b01ba 0xb220bdc1e50322)) (q (w 0x902095c12b0846 0x4ca0c8c30f0632 0x42c337415382a6 0xd3407b850c8327) (w 0x4d609a867e832b 0x45e095838d022d 0x174204fc095013d 0x7fc120412b8722))) (q (q (w 0x761fa801c836b 0xaba0dcc45f02f5 0x6ee209830f052e 0x3720dec0930015) (w 0x1a40b980d905ee 0x2cc21b81b480d3 0xb842ce40b38c5a 0x5ce0d1852e81b3)) (q (w 0xd220dac2e303e9 0x196c09141bf85be 0x3d41f9818a8247 0x6ea0c5c1c30992) (w 0x71e2098437069e 0xacc05d82990905 0x15ba05dc2e303f6 0x72e20f83410b42))))) (q (q (q (q (w 0x21a09cc1c30271 0x7040d185390b5a 0x21e2ae8011087a 0x94c0fd804b0015) (w 0x73e2a5852505c6 0xac205dc09d0175 0x14c06141d383f2 0x12e129804b0016)) (q (w 0x14e2a480df0aa1 0x15c034861903c1 0x30e0eb806982ea 0x37c073854f0a42) (w 0x14ea0eac3370a8a 0x194a05dc54b0176 0x18cc28e41d985c6 0x18f20eec65d03b7))) (q (q (w 0x1ac1e241df88ba 0xf4402b836502c6 0x185418e814e82c7 0x53e209843d0a8a) (w 0x724338809f0365 0x153c18e809f813a 0x26e22e809a8367 0x7820f1c02d0b15)) (q (w 0x147c0ba80610c1e 0x15320f7c0e30cc2 0x77a015c6610056 0x8da0f8c39b0762) (w 0x7e4171805b0742 0x27c0ec853e83eb 0x7d204fc4130176 0xc7419f853f04da)))) (q (q (q (w 0xa0412040bb85f2 0xb8c0fa82830376 0x7de29f851903f2 0x16bc09080f30c1d) (w 0x284049800b0212 0x147402b81750172 0x9b40fa81f10cae 0x7742d884c283e3)) (q (w 0x14720e7c0b5039e 0x9b40fa854b0186 0x39c0e782f9067e 0x30e19b82bb01be) (w 0x7dc04e81d303b5 0x30c05d809f01c6 0x1a4065851e813f 0x75c0cc80ff0216))) (q (q (w 0x2ca034c3370576 0x77c1e782610322 0xec41cd845d02ee 0x3ac32540b3810e) (w 0xf64200834309c6 0x28c2c6861704ee 0x2cc1138087083e 0x2ee0bc81628167)) (q (w 0x4e40c486330a35 0x30e06f80e30a82 0x53a075c09b010d 0x3ac04380b301be) (w 0x7240f780d481d7 0x27414482050416 0x3ac13b8549063a 0x37c0618401084a))))))))) (q (q (q (q (q (q (q (q (w 0x21c20f84130022 0x6cc0ea40c38166 0x1a42a8409b8136 0x82c015406981ce) (w 0x2740e48289040a 0xcfc17c80690a92 0x1414275809b04ee 0xaec200842509f6)) (q (w 0x2cc043841f0826 0x28c2b6402b8186 0xae043802b00d3 0x132a04dc0a30abd) (w 0x90417c81b503f6 0x8cc102825d0396 0x7e412983a10376 0x26c171805b03ea))) (q (q (w 0xd0a051c02b010e 0x109428284eb03e2 0x21c20f80a30802 0x13ac04f40a38056) (w 0x26c20084250a0a 0x107c01580a303b2 0x340f9402b810e 0x1a0204dc22b0452)) (q (w 0x8a4123809b096a 0x109428284c106c2 0x2ec291409b883e 0x82c04d826d04f2) (w 0xe6c1d8802d03c6 0xaec31282270022 0x26c13b858c805b 0xb603f8011005a)))) (q (q (q (w 0x10042b685ad0ca1 0xac0438011005a 0x7840f58036805b 0x186c30c8229023a) (w 0xc9c209807f0a16 0x109428284c1067a 0xc7c0ac841f0802 0x21c01582bb0c4a)) (q (w 0xae0438069005a 0x21c01581d90af1 0xae2b681a10a72 0xae0158665010d) (w 0x94c0fc811f0465 0xb60ca82e300b6 0x14ca01bc1a1026d 0x6d2034c53106ea))) (q (q (w 0x8cc12e8241003a 0xb8c02d81f50376 0x48c03481f90826 0xdec2bc401d86e6) (w 0x2c401b40698b16 0x21c091801d03f2 0x76174802b06e6 0xde0e681d10ce9)) (q (w 0x5a401680f5022d 0x88409a85ae805b 0x19fc3308267005a 0xac1b982e9003a) (w 0x155200ec2bb010e 0x5ca015c01d0d32 0x155401581c30c52 0x14e2015c68b003a))))) (q (q (q (q (w 0x24c08c402d8b5a 0xef203fc6010182 0x112a043c20b0152 0x71c0dd815706a6) (w 0x6e419a8619086e 0x19416f81bf0c76 0xf242c383150a72 0xac00e84130576)) (q (w 0x26e22f818a80cb 0x6842b180f50115 0x15b200ec01d087a 0x7418a84130136) (w 0x7601580650342 0xae22a84ef010d 0x44a032c2db09b5 0x1112043c68b08c6))) (q (q (w 0x1a12045c44307ae 0xe241ad409b86ee 0x129c0ae84d0813f 0x15f2051c12f021e) (w 0x6dc0f240a989ea 0x26605180988163 0x2ce10582770319 0xaa2040c0810999)) (q (w 0xca419f40bb89fe 0x2ee1ff80ba8187 0xdbc1b5815b0785 0x3ae17082ae81ab) (w 0x44e13b8321067d 0x25a08bc24d0bb9 0x11c40c383e307ce 0xc0c2c840978806)))) (q (q (q (w 0xe4210802a8233 0x115c2b6402b807a 0x1dc1318072807b 0x4760a0853880ef) (w 0x181a08fc4630c4d 0x37c31085830c4a 0x75c28580330016 0x2f40f080c10126)) (q (w 0x163413b84750a92 0x29c30e83730bf6 0x180c09e81430b16 0x161c172840d01fa) (w 0x2fa053c185023e 0x47417280a70142 0xc9c05940a18b1e 0x163c31a80a0814f))) (q (q (w 0x2c0c18508817f 0x2842d8810301e2 0x29a078c57f007a 0xe8c2c3858d01c2) (w 0x15e420684290bca 0x160c2c580ad01b2 0x14e420684f9022a 0x19dc0c640d98aa2)) (q (w 0x2b419380a70b16 0x29e13b853901c2 0x15e4053866d0b05 0x11842c3858d0c6e) (w 0x3c42a880d908c6 0x163c01e80a1017e 0x3d42ae403d8afe 0x2860d081a30ada)))))) (q (q (q (q (q (w 0x2fe01e80a78a72 0x24c00582d10489 0x24e2bf8019017e 0x15fc04982d10179) (w 0x902049c03d014e 0x1de18d831100ee 0xf6a03fc07f0179 0x28401e40a78c4a)) (q (w 0x3ec07c81a88143 0x6c41d6808a817b 0xff418484f2817f 0x109406584fa81b3) (w 0x6642c5806901fe 0x107c079860f0352 0xb8c1fe8579064e 0x1fc2c3801d0b22))) (q (q (w 0x2e400c81bc81e3 0x142c2d881990236 0x1fa00cc0f10aa2 0xf42bf801905be) (w 0x28429c80930b06 0xc2406f80a68033 0x158405e80290356 0x16440e0856d0836)) (q (w 0x642a88583003a 0xa6049803d0afe 0x15b203fc0e701b1 0x6401481c108d6) (w 0xb2014c03d0b0e 0x1574050803d033e 0x6434580290032 0x102c1a6809e8033)))) (q (q (q (w 0xb60ae81328053 0xf6051847b09a1 0xf541e981470059 0x7b4153402d834a) (w 0x116405d409380fa 0xc0c14580ee813f 0xd342fe80368143 0x29e0db81e0806f)) (q (w 0x59c0b881b70bbd 0x2f620680ea8177 0x3660d2813f02a5 0x18bc165822f0b49) (w 0xaf41f2802681d7 0x9e2778455057e 0xf0a077c21f0d21 0x662078c43b047e))) (q (q (w 0x6042da40f58222 0xb606c802c81f3 0x1a2a015c0450055 0x412022c0710106) (w 0xa1430780f3004a 0x5dc0f381e9005a 0x96345837308ca 0xd3408580370325)) (q (w 0x1a2c1b980250246 0xa8415d804505ce 0x9cc18040258002 0xde15b835a805b) (w 0x23a022c22101a9 0xa9c154828d051e 0xbfc185827c80e3 0xeac021817c8107))))) (q (q (q (q (w 0x110404583df0866 0xae01584e28087 0x175206cc41109ed 0x91c23f40fb840a) (w 0x6dc05d80d081ff 0x12cc1f085e08177 0x13942cf8403035e 0x1632068c303068a)) (q (w 0xb8c0254103872e 0x107c20e85808097 0x160c012857e820b 0x27e0d7809e804b) (w 0xee2085c4610785 0x102c014835703fe 0x44607e8389069a 0xd3420580f1034d))) (q (q (w 0x8f40888131025e 0x4561dc86868223 0xf204cc3890131 0x21415c403d86d2) (w 0x8f41e6411b880a 0x178c088800a823b 0x42c23d823b0c56 0x71422d8389069a)) (q (w 0x17b407a82208223 0x44408783c102ba 0x3d630182cf0256 0xe2420583330a71) (w 0x4463278538821f 0x43c14f80070292 0x45409880f107f6 0x66c085823b047e)))) (q (q (q (w 0x24404c80f5047a 0xe240e2845b069a 0x1402240078816 0x17740a280fd0476) (w 0xd34205847d0052 0x5c05c40058712 0x28c1e140178036 0x1400b81490476)) (q (w 0xcdc11e811105de 0x24404c80f50c06 0xe240e2845b069a 0x9ac1fc40058816) (w 0x1c002803d01aa 0x2441cb8099023a 0x712002c389069a 0x19ca002c00502a2))) (q (q (w 0x14542f84007813a 0x33200bc40309b2 0x5e18680170926 0x2c200dc30d013d) (w 0xc6c12040298bee 0x442c8403d8622 0x24632a80b8808b 0x6640ac802f01b9)) (q (w 0x25604a82b4805f 0x115427784a90579 0x26619283bb0422 0x1c204fc02100e1) (w 0x322038c4070102 0x19e069807300ce 0x160a039c3ed0c3d 0x1572008c57f0022))))))) (q (q (q (q (q (q (w 0x1fc2a440818252 0xd0203fc5790a46 0x1572064c02d04d2 0xdd400040cd829a) (w 0x163c034800081a7 0x126024855c81ab 0xa206ec4bd0b0d 0x162c0b783270a16)) (q (w 0x1e4181828b000a 0x63c2a4857901ba 0x1e617585968053 0x1894046850b005d) (w 0x5bc1bb831f064e 0xaec2c580790af2 0xc0c2a480050516 0x161c01484610b1a))) (q (q (w 0x161a014c02908c6 0xddc021402f8bfe 0x2fc0d6864f0af2 0x13bc289858b0206) (w 0xbc25984cf0b76 0x1401481af061a 0xa61458613080e 0xbe01482d70b05)) (q (w 0x193431186010015 0xb6c002802f0087 0x10a014c0290b06 0x160c11382db000a) (w 0x15da017c029008a 0xbc022858305ae 0xa4022858300ca 0x30414a80ea8053)))) (q (q (q (w 0x18c42c8402f82fe 0xa6014857e8087 0x18d401440438086 0xbe017858280cb) (w 0x1e601486490b19 0xa4172850b0b8d 0xd0c0038052811b 0x9dc04680d7064e)) (q (w 0x1e4014862702a2 0xa40258579000f 0xc24045405389d2 0x3fc01f40bf835e) (w 0xf8414982910202 0x32c11480990706 0x166422a82770b26 0x139427181510c4a))) (q (q (w 0x234003862701ae 0x12fc21082bb080a 0x12c2bc820b06f2 0x1e402986130086) (w 0x157401480050b16 0xa4172802f00ca 0x4942ae4007800a 0xc2407285e08053)) (q (w 0xfe002858a805f 0x112021c11b0089 0x17c03b40538142 0x1de210809880cb) (w 0x9a03cc3030105 0x5ac2ae40278842 0x2360b6855c8107 0x157204cc1610ab9))))) (q (q (q (q (w 0x5dc2ae40a182ea 0x35e1d3855c8197 0x157206ec39b0ab9 0xe842ae40eb871a) (w 0x3d61c7855c81e3 0x157207ec1790ab9 0x1642ae405780ae 0x16e02d855c80b3)) (q (w 0x1572028c0510ab9 0x11c2ae404f809e 0x136026855c808f 0x157207fc1070ab9) (w 0x3dc2ae40f381e6 0x15602a855c81ef 0x1572080c1090ab9 0x49c2ae41038242))) (q (q (w 0x260048066820f 0x29a033c0cb020d 0x3fc0db40a78c1e 0x75c0cc81e10213) (w 0x9e10580268217 0x43e02886430015 0x105c00a8013006d 0x5602884868027)) (q (w 0x1a3406080490015 0x66200ac01505be 0x28c06340378202 0x31e33e817e8147) (w 0x43a088c2650061 0x3e40834115818a 0x10a207cc199032e 0x15c05c411b8cfa)))) (q (q (q (w 0x47e06b85d0823b 0x170a014c0f90051 0x44414e40f98196 0x2340a541118bf2) (w 0x2a046c0f300c2 0x40a024c04900a2 0x30a028c101008e 0x82404740c384de)) (q (w 0x6e044801a811f 0x782046c3b70119 0x42408341038142 0x16605080590206) (w 0x2c60f380990161 0x3bc06281150051 0x2a014c0eb069a 0x183a023c047009e))) (q (q (w 0xb34018819901b2 0xd1417c829b047e 0x10dc28284eb04ee 0x185c2c8831f0392) (w 0x1634200835d084a 0xd14181857e8063 0x109428284eb04ee 0x1004018858d06ba)) (q (w 0x1b42bf40318052 0xd7413b836100db 0xc4014858d0802 0x40434740318a72) (w 0x3ec11540d9843a 0x1952019c0330092 0x9dc01980b901b2 0x109428284c1063e)))))) (q (q (q (q (q (w 0xd7430b840106ba 0x9ac1b840d98802 0x65c28b83f7059a 0x14e406c821b018a) (w 0xa41ae40d98b1a 0x1b413b836101df 0x1b6200858d0a72 0x15e4018824101b2)) (q (w 0x36c22940318342 0x195420883b50202 0xbe40e480330172 0x9dc1a283030b22) (w 0x100421285050982 0x3bc212859b063e 0x3bc30b40d98802 0x10042bf853901b2))) (q (q (w 0x75c01b40318062 0x684018858c806f 0x15e40d0806d0af2 0x1b630a80f88063) (w 0x10041b083030b22 0x190c02440d9878e 0x36e07a80c500ce 0x36606c80f586ba)) (q (w 0x10c403880210121 0xbc412040218646 0x842a880c900d6 0x15c07e806300ea) (w 0x9e413783390a46 0x167c15d80d904da 0x1414275802d09fa 0xb620080f5084a)))) (q (q (q (w 0x18e2c883c700d9 0xd0413c826f00f2 0x1414275802d0686 0x15fc29c80f5084a) (w 0x68401883c70802 0xba42c8402d8af2 0xb401885490036 0x24c010402d8afe)) (q (w 0x167c18f80330172 0x8628284c109fa 0xcc05c80370ca9 0x1f404f86548063) (w 0xc601885508067 0x1414260831f0042 0x8629c8401084a 0x148c0e4808d0c71))) (q (q (w 0x8ac276806f08ce 0x30c12c815f0aa2 0x13ac250802104b6 0x109428285030982) (w 0xcdc211858d01de 0xcf419d85390802 0x84061803080d7 0x109428284c109d6)) (q (w 0xcec19e806b01ea 0x8629c8401063e 0x65c00483ef0069 0x4040288061028a) (w 0x28402b860f03a2 0x2e432a81c90206 0xbe4071852300ae 0xa004c3030b22))))) (q (q (q (q (w 0xdc04180990caa 0x164400485510216 0x1092001c2f90606 0xcfc27385bd01de) (w 0x10042c682770006 0x148c019811c8007 0x13ac19f827904de 0xc0c27e85050b3e)) (q (w 0xc07a8063084a 0xb420085390042 0x28408540038af2 0xa004c5510a46) (w 0x3cc04040038342 0xe001857e8043 0x6640f080ff0c31 0x1644291850b0142))) (q (q (w 0x152400d80df01ce 0xe2bf802d0006 0xc03480290a71 0x46a001c19f0342) (w 0xb4c066401b8816 0x10240ce811a8053 0xc60ce852e805b 0x14e421e85750059)) (q (w 0xce08c857e805b 0xb429c819d018e 0x544018801a805b 0x13c05d402d805a) (w 0x163a018c15500be 0x20c307402d805a 0xa42c740358b9a 0xa6016810d005a)))) (q (q (q (w 0xa601480070b1d 0x42c04180990075 0x860788020805b 0x6a01dc0490171) (w 0x2da00dc58f08b6 0xe610780ab0072 0x23a027c0e501a1 0xf94146828f0072)) (q (w 0xb4154855107ba 0x1394271859f09de 0xddc04285ef055a 0x9dc0278549080e) (w 0x3840748008805b 0x9dc0278549005a 0x16342bc857f0b22 0x6c29c858b0b0e))) (q (q (w 0xb4c16780050052 0x67429c40098b1e 0x163a004c0090037 0x6c0048029819a) (w 0x6e01a80b08013 0xb5c2c780070011 0x262c783970b1e 0xd3407580c50145)) (q (w 0x79c04c8618805b 0xd40f2403983ca 0x1ec01d403588ce 0x2b4059403b813a) (w 0x67401c404f8aa2 0x1894027403983ae 0x13c22d8038809f 0x162c2c6857901ca)))))))) (q (q (q (q (q (w 0x160c00285490a72 0xe62c3858f0012 0x17bc33183df0055 0x82c13b8377005e) (w 0x15e420281af0612 0x164429c858b0b1a 0x2401c85830a92 0x14e2015c58f000a)) (q (w 0x161c2a4802b01ca 0x160a015c58f000e 0x1c29c402f8012 0x35c08f80a88073) (w 0x13e2c78045033a 0x114027822700e5 0x13e017802b0b1e 0x9c4007813b00b9))) (q (q (w 0x5c04b827b04ea 0x101404485ab019e 0x1742007c309035e 0x89c007857f0bf6) (w 0xbc015858f0b1a 0x39401c400f809e 0x161c2a4858f001e 0x5e043858e801f)) (q (w 0xae2c782dd0199 0x5ea007c017001d 0x164429581c9063a 0x15fc2c7800f081a) (w 0x5e0048583008a 0x8dc05e83f5022d 0x13e170840d03f2 0x26c149800d08d9)))) (q (q (q (w 0x9c2e985930932 0x8c27184e708aa 0xddc10585d70686 0x4c00f402384ee) (w 0x4e05280f70402 0x7e03d80370015 0x284018804700c9 0x4a013c07b003e)) (q (w 0x1042ca82f90cfa 0x9c00f852301d2 0x163c00b843d001e 0x15e410583770c4a) (w 0xbc2c7803f0012 0x4c13b85788027 0x7e01180b28027 0x3a42a880270a45))) (q (q (w 0xfc009801f01c2 0x15e42c7800f005e 0x154026800a8027 0x2bc10a803c8017) (w 0x254005804f0466 0xb8406b800503f2 0x5c21e80090026 0x16342c3858f001e)) (q (w 0x163c0038539033a 0x12003c02b000b 0xa2002c007021a 0x1400480b505de) (w 0xe40ce858f0072 0x16429140078b1e 0x139409680d70a16 0x10c18180530b3e))))) (q (q (q (q (w 0x163c01f84210afe 0x5c0038005001e 0x162c3819d005e 0x163400280390b1d) (w 0x118c00d800e800b 0x12003c0050b1e 0x163c1cb8007021a 0x44a003c1a1000b)) (q (w 0x342ed400985fa 0xc2c1400b8456 0x14e2001c0050b0e 0x9240454007800e) (w 0x3613983070452 0x202007c0db000d 0xb2009c0570142 0x474291400f801e))) (q (q (w 0xec2a886250cbe 0x1c00a8587013a 0x1fc06e8012802f 0x15e400b8005000e) (w 0x13ac2c382a10032 0x41420084250a0a 0x140038015001e 0x6ac01a85488027)) (q (w 0x2c1d5800d017e 0x2413b8077042e 0x162c2bc858d0416 0x166426084eb0026) (w 0x109427e84fb0a0a 0x3c08284010846 0x542c3801d0542 0x140348005000e)))) (q (q (q (w 0x1400e8591001e 0x262c180070096 0x25a005c0d50afd 0x3b40b28549035e) (w 0x3fc0108081014e 0x163401980670196 0x34c2c3805b06e6 0x162c0058001008a)) (q (w 0x108c2bf8011004a 0x1c002800f0012 0x30400340018b06 0x124088810e8013) (w 0x3c1a580090c42 0xa004c001000e 0x2416a82d105b2 0x67c00080070576))) (w 0x613000a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2514247 : (runProg 5 (evenMask 217) (s2514247,get4 s2514247 0) p2514247).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h63 h64 h75 h80 h81 h91 h96 h114 h123 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4015 u63 63) u127 127)
  have u33 := (R (R Z4101 u63 63) u127 127)
  have u97 := (R (R Z4102 u63 63) u127 127)
  have u53 := (R (R Z4160 u63 63) u127 127)
  have u117 := (R (R Z4161 u63 63) u127 127)
  have good : Claims4 f s2514247 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u114 Z1758 114),(R u57 Z2950 57),(R u1 Z9 1)⟩,⟨Z469,Z2044,Z3339,Z469⟩,⟨Z946,Z2340,Z3861,Z946⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2665,Z4126,(R u121 (R u91 Z1274 91) 121)⟩⟩,⟨⟨Z88,(R Z1813 u97 97),(R u57 Z3013 57),Z88⟩,⟨Z500,Z2117,Z3521,Z500⟩,⟨(R Z1036 u92 92),Z2383,Z3914,(R Z1036 u92 92)⟩,⟨(R u28 Z1410 28),(R u114 Z2689 114),(R u28 Z1410 28),(R u28 Z1410 28)⟩⟩,⟨⟨Z159,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z3181 u64 64),Z159⟩,⟨(R (R (R Z616 u75 75) u80 80) u92 92),(R Z2193 u44 44),Z3658,(R (R (R Z616 u75 75) u80 80) u92 92)⟩,⟨(R u85 Z1106 85),(R (R Z2458 u44 44) u64 64),Z3950,(R u85 Z1106 85)⟩,⟨(R u96 Z1538 96),Z2851,(R u96 Z1538 96),(R u96 Z1538 96)⟩⟩,⟨⟨Z287,(R u101 Z1987 101),(R u96 Z3308 96),Z287⟩,⟨Z784,Z2263,Z3756,Z784⟩,⟨(R u96 Z1213 96),Z2615,Z4039,(R u96 Z1213 96)⟩,⟨(R u96 (R (R Z1653 u80 80) u92 92) 96),(R u57 Z2924 57),(R u96 (R (R Z1653 u80 80) u92 92) 96),(R u96 (R (R Z1653 u80 80) u92 92) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1771,(R u121 Z2973 121),(R u65 Z25 65)⟩,⟨Z478,Z2064,Z3415,Z478⟩,⟨(R u91 Z970 91),Z2345,Z3866,(R u91 Z970 91)⟩,⟨(R Z1335 u92 92),(R u114 Z2675 114),Z4150,(R Z1335 u92 92)⟩⟩,⟨⟨(R u1 Z103 1),(R Z1839 u44 44),(R (R Z3100 u92 92) u123 123),(R u1 Z103 1)⟩,⟨Z516,(R Z2140 u44 44),Z3570,Z516⟩,⟨(R Z1041 u92 92),Z2391,Z3923,(R Z1041 u92 92)⟩,⟨(R u85 Z1488 85),Z2753,(R u85 Z1488 85),(R u85 Z1488 85)⟩⟩,⟨⟨Z175,(R u37 Z1911 37),Z3204,Z175⟩,⟨(R Z670 u69 69),(R (R Z2219 u75 75) u123 123),Z3668,(R Z670 u69 69)⟩,⟨(R u85 Z1112 85),(R Z2484 u80 80),(R (R Z3960 u63 63) u127 127),(R u85 Z1112 85)⟩,⟨(R u96 Z1542 96),(R Z2884 u64 64),(R u96 Z1542 96),(R u96 Z1542 96)⟩⟩,⟨⟨Z334,(R u101 Z1997 101),Z3317,Z334⟩,⟨Z795,Z2268,Z3761,Z795⟩,⟨(R u96 Z1217 96),Z2639,Z4047,(R u96 Z1217 96)⟩,⟨(R u96 (R (R Z1658 u80 80) u92 92) 96),(R u121 Z2931 121),(R u96 (R (R Z1658 u80 80) u92 92) 96),(R u96 (R (R Z1658 u80 80) u92 92) 96)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1782,(R u121 (R u114 Z2977 114) 121),(R u1 Z44 1)⟩,⟨Z488,(R u57 Z2076 57),Z3436,Z488⟩,⟨(R u91 Z982 91),Z2362,Z3876,(R u91 Z982 91)⟩,⟨(R Z1340 u92 92),Z2681,(R (R Z4167 u63 63) u127 127),(R Z1340 u92 92)⟩⟩,⟨⟨(R u65 Z130 65),Z1859,Z3105,(R u65 Z130 65)⟩,⟨Z530,Z2165,Z3620,Z530⟩,⟨(R u85 Z1062 85),(R Z2408 u63 63),Z3933,(R u85 Z1062 85)⟩,⟨Z1520,(R u114 Z2790 114),Z1520,Z1520⟩⟩,⟨⟨Z181,(R u101 Z1937 101),Z3208,Z181⟩,⟨(R Z720 u80 80),Z2253,Z3708,(R Z720 u80 80)⟩,⟨(R u85 Z1156 85),(R u114 Z2580 114),(R (R Z3980 u63 63) u127 127),(R u85 Z1156 85)⟩,⟨(R u96 (R u91 Z1580 91) 96),Z2908,(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩⟩,⟨⟨Z376,Z2019,Z3322,Z376⟩,⟨Z921,Z2276,Z3810,Z921⟩,⟨(R u96 Z1222 96),(R Z2646 u123 123),Z4107,(R u96 Z1222 96)⟩,⟨(R (R Z1735 u33 33) u50 50),(R u121 Z2939 121),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1801,(R u121 (R u114 Z2981 114) 121),(R u65 Z69 65)⟩,⟨Z496,(R u121 Z2100 121),Z3500,Z496⟩,⟨Z1016,Z2372,Z3896,Z1016⟩,⟨(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123),(R u114 Z2685 114),(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123),(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123)⟩⟩,⟨⟨Z150,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z3138 121),Z150⟩,⟨(R (R (R Z612 u75 75) u80 80) u92 92),Z2169,Z3651,(R (R (R Z612 u75 75) u80 80) u92 92)⟩,⟨(R u21 Z1081 21),Z2437,(R (R Z3939 u63 63) u127 127),(R u21 Z1081 21)⟩,⟨(R u96 Z1530 96),(R Z2803 u117 117),(R u96 Z1530 96),(R u96 Z1530 96)⟩⟩,⟨⟨Z186,(R u37 Z1969 37),Z3302,Z186⟩,⟨(R (R Z771 u75 75) u80 80),Z2258,Z3715,(R (R Z771 u75 75) u80 80)⟩,⟨(R u85 Z1167 85),(R u114 Z2590 114),Z4030,(R u85 Z1167 85)⟩,⟨(R u96 Z1587 96),(R u57 Z2917 57),(R u96 Z1587 96),(R u96 Z1587 96)⟩⟩,⟨⟨(R u1 Z408 1),Z2029,Z3328,(R u1 Z408 1)⟩,⟨(R u114 Z927 114),Z2329,Z3854,(R u114 Z927 114)⟩,⟨Z1227,Z2654,(R (R Z4113 u63 63) u127 127),Z1227⟩,⟨(R u114 Z1752 114),(R u121 Z2944 121),(R u114 Z1752 114),(R u114 Z1752 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R Z1760 u97 97),(R u57 Z2952 57),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z472,Z2050,Z3380,Z472⟩,⟨(R (R Z957 u17 17) u27 27),Z2341,Z3862,(R (R Z957 u17 17) u27 27)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z2666,(R (R Z4132 u63 63) u127 127),(R u121 (R u91 Z1277 91) 121)⟩⟩,⟨⟨(R u1 Z90 1),(R Z1814 u97 97),Z3052,(R u1 Z90 1)⟩,⟨Z501,Z2135,Z3524,Z501⟩,⟨(R Z1037 u92 92),Z2386,(R (R Z3917 u63 63) u127 127),(R Z1037 u92 92)⟩,⟨(R u28 Z1414 28),Z2691,(R u28 Z1414 28),(R u28 Z1414 28)⟩⟩,⟨⟨Z160,(R u37 Z1906 37),(R Z3182 u64 64),Z160⟩,⟨(R (R Z617 u80 80) u92 92),(R Z2194 u44 44),Z3661,(R (R Z617 u80 80) u92 92)⟩,⟨(R u85 Z1107 85),(R (R Z2460 u44 44) u64 64),Z3952,(R u85 Z1107 85)⟩,⟨(R u96 Z1539 96),(R (R Z2856 u117 117) u127 127),(R u96 Z1539 96),(R u96 Z1539 96)⟩⟩,⟨⟨Z288,(R u101 Z1988 101),(R u96 Z3309 96),Z288⟩,⟨Z786,Z2264,Z3758,Z786⟩,⟨Z1214,Z2618,Z4041,Z1214⟩,⟨(R u96 (R Z1654 u92 92) 96),(R u57 Z2925 57),(R u96 (R Z1654 u92 92) 96),(R u96 (R Z1654 u92 92) 96)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1773,(R u121 (R u114 Z2974 114) 121),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z479,(R u57 Z2067 57),Z3418,Z479⟩,⟨(R u91 Z971 91),Z2346,Z3868,(R u91 Z971 91)⟩,⟨(R Z1336 u92 92),(R u114 Z2676 114),(R (R Z4153 u63 63) u127 127),(R Z1336 u92 92)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1843 u44 44),(R (R Z3101 u92 92) u123 123),(R u65 Z117 65)⟩,⟨Z517,(R Z2141 u44 44),Z3599,Z517⟩,⟨(R u21 Z1044 21),Z2395,Z3928,(R u21 Z1044 21)⟩,⟨Z1500,Z2767,Z1500,Z1500⟩⟩,⟨⟨Z176,(R u37 Z1912 37),Z3205,Z176⟩,⟨Z683,(R (R Z2220 u75 75) u123 123),Z3670,Z683⟩,⟨Z1128,(R Z2487 u80 80),Z3969,Z1128⟩,⟨Z1544,(R Z2885 u64 64),Z1544,Z1544⟩⟩,⟨⟨Z335,(R u101 Z1998 101),Z3318,Z335⟩,⟨(R Z798 u32 32),Z2269,Z3762,(R Z798 u32 32)⟩,⟨(R u96 Z1219 96),(R Z2641 u123 123),Z4048,(R u96 Z1219 96)⟩,⟨Z1712,(R u121 Z2932 121),Z1712,Z1712⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1788 u33 33),(R u121 Z2978 121),(R u65 Z63 65)⟩,⟨Z489,(R u57 Z2080 57),Z3458,Z489⟩,⟨(R Z985 u81 81),Z2365,Z3878,(R Z985 u81 81)⟩,⟨(R (R (R u91 Z1389 91) u92 92) u123 123),Z2682,(R (R (R u91 Z1389 91) u92 92) u123 123),(R (R (R u91 Z1389 91) u92 92) u123 123)⟩⟩,⟨⟨Z141,Z1868,(R u57 Z3111 57),Z141⟩,⟨(R Z533 u27 27),Z2166,Z3632,(R Z533 u27 27)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z2429 u127 127),Z3936,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1521 u32 32),(R u114 Z2792 114),(R Z1521 u32 32),(R Z1521 u32 32)⟩⟩,⟨⟨Z182,(R u101 Z1941 101),Z3209,Z182⟩,⟨(R Z721 u80 80),Z2255,Z3710,(R Z721 u80 80)⟩,⟨(R u85 Z1157 85),(R u114 Z2586 114),Z4022,(R u85 Z1157 85)⟩,⟨(R u96 Z1582 96),Z2910,(R u96 Z1582 96),(R u96 Z1582 96)⟩⟩,⟨⟨(R Z400 u80 80),Z2022,Z3323,(R Z400 u80 80)⟩,⟨(R u114 Z922 114),(R u37 Z2278 37),Z3823,(R u114 Z922 114)⟩,⟨(R u96 Z1223 96),Z2647,Z4110,(R u96 Z1223 96)⟩,⟨(R (R Z1737 u33 33) u50 50),(R u121 Z2941 121),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1808,(R u121 Z2982 121),(R u65 Z70 65)⟩,⟨Z497,(R u121 Z2102 121),Z3505,Z497⟩,⟨Z1018,Z2373,Z3901,Z1018⟩,⟨(R (R u91 (R Z1393 u75 75) 91) u123 123),(R u114 Z2686 114),(R (R u91 (R Z1393 u75 75) 91) u123 123),(R (R u91 (R Z1393 u75 75) 91) u123 123)⟩⟩,⟨⟨Z151,(R u101 Z1889 101),(R (R Z3155 u117 117) u127 127),Z151⟩,⟨(R (R Z613 u75 75) u80 80),Z2170,Z3653,(R (R Z613 u75 75) u80 80)⟩,⟨(R u21 Z1082 21),Z2439,Z3940,(R u21 Z1082 21)⟩,⟨Z1533,Z2812,Z1533,Z1533⟩⟩,⟨⟨Z187,(R u37 Z1972 37),(R u96 Z3303 96),Z187⟩,⟨(R (R Z773 u75 75) u80 80),Z2259,Z3716,(R (R Z773 u75 75) u80 80)⟩,⟨(R u85 Z1168 85),(R u114 Z2591 114),Z4032,(R u85 Z1168 85)⟩,⟨(R u91 Z1596 91),(R u57 Z2919 57),(R u91 Z1596 91),(R u91 Z1596 91)⟩⟩,⟨⟨(R Z455 u75 75),Z2031,Z3331,(R Z455 u75 75)⟩,⟨(R u114 Z929 114),Z2330,Z3858,(R u114 Z929 114)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z2655,Z4121,(R u121 (R u91 Z1265 91) 121)⟩,⟨Z1753,(R (R u121 Z2945 121) u123 123),Z1753,Z1753⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1765,(R u57 Z2953 57),(R u65 Z19 65)⟩,⟨Z475,Z2051,Z3399,Z475⟩,⟨(R (R Z962 u17 17) u27 27),Z2342,Z3863,(R (R Z962 u17 17) u27 27)⟩,⟨Z1288,Z2667,Z4139,Z1288⟩⟩,⟨⟨(R u1 Z100 1),(R Z1817 u97 97),(R (R Z3073 u44 44) u64 64),(R u1 Z100 1)⟩,⟨Z503,(R Z2138 u44 44),Z3566,Z503⟩,⟨(R Z1039 u92 92),Z2387,Z3919,(R Z1039 u92 92)⟩,⟨(R u85 Z1475 85),Z2692,(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩,⟨⟨Z161,(R u37 Z1908 37),(R Z3184 u64 64),Z161⟩,⟨Z645,(R Z2195 u44 44),Z3663,Z645⟩,⟨(R u85 Z1109 85),(R (R Z2461 u44 44) u64 64),Z3957,(R u85 Z1109 85)⟩,⟨(R u96 Z1540 96),(R (R Z2858 u117 117) u127 127),(R u96 Z1540 96),(R u96 Z1540 96)⟩⟩,⟨⟨(R Z296 u69 69),(R u101 Z1995 101),(R u96 Z3310 96),(R Z296 u69 69)⟩,⟨Z790,Z2265,Z3759,Z790⟩,⟨Z1215,Z2630,Z4043,Z1215⟩,⟨(R u96 (R (R Z1655 u80 80) u92 92) 96),(R u57 Z2926 57),(R u96 (R (R Z1655 u80 80) u92 92) 96),(R u96 (R (R Z1655 u80 80) u92 92) 96)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1774,(R u121 Z2975 121),(R u1 Z39 1)⟩,⟨Z480,(R u57 Z2070 57),Z3424,Z480⟩,⟨(R u91 Z979 91),Z2348,Z3874,(R u91 Z979 91)⟩,⟨(R Z1337 u92 92),(R u114 Z2677 114),(R (R Z4164 u63 63) u127 127),(R Z1337 u92 92)⟩⟩,⟨⟨(R u65 Z118 65),Z1853,(R (R Z3102 u92 92) u123 123),(R u65 Z118 65)⟩,⟨Z519,(R Z2143 u44 44),Z3603,Z519⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2400,Z3929,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1510,Z2768,Z1510,Z1510⟩⟩,⟨⟨Z177,(R u101 Z1934 101),Z3206,Z177⟩,⟨Z697,(R (R Z2222 u75 75) u123 123),Z3689,Z697⟩,⟨Z1129,(R u121 (R u114 Z2516 114) 121),Z3974,Z1129⟩,⟨Z1545,Z2900,Z1545,Z1545⟩⟩,⟨⟨(R Z349 u69 69),Z2011,Z3319,(R Z349 u69 69)⟩,⟨Z883,Z2270,Z3763,Z883⟩,⟨Z1220,(R Z2642 u123 123),(R (R Z4049 u63 63) u127 127),Z1220⟩,⟨Z1723,(R u121 Z2933 121),Z1723,Z1723⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1798,(R u121 Z2979 121),(R u65 Z64 65)⟩,⟨Z492,(R u121 Z2093 121),Z3471,Z492⟩,⟨Z989,Z2367,Z3879,Z989⟩,⟨(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123),Z2683,(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123),(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123)⟩⟩,⟨⟨Z147,Z1869,(R u57 Z3112 57),Z147⟩,⟨Z565,Z2167,Z3635,Z565⟩,⟨(R u21 Z1078 21),(R Z2434 u127 127),Z3937,(R u21 Z1078 21)⟩,⟨(R u96 Z1527 96),(R u114 Z2796 114),(R u96 Z1527 96),(R u96 Z1527 96)⟩⟩,⟨⟨Z183,Z1958,Z3210,Z183⟩,⟨(R Z723 u80 80),Z2256,Z3712,(R Z723 u80 80)⟩,⟨(R u85 Z1159 85),(R u114 Z2588 114),Z4025,(R u85 Z1159 85)⟩,⟨(R u96 (R u91 Z1584 91) 96),Z2911,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩⟩,⟨⟨(R Z404 u80 80),Z2025,Z3325,(R Z404 u80 80)⟩,⟨(R u114 Z924 114),(R u37 Z2290 37),Z3829,(R u114 Z924 114)⟩,⟨(R u96 Z1225 96),Z2652,Z4111,(R u96 Z1225 96)⟩,⟨Z1749,(R u121 Z2942 121),Z1749,Z1749⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1809,(R u57 Z3001 57),(R u65 Z71 65)⟩,⟨Z498,(R u121 Z2106 121),Z3506,Z498⟩,⟨Z1021,Z2374,Z3906,Z1021⟩,⟨(R u28 Z1408 28),(R u114 Z2687 114),(R u28 Z1408 28),(R u28 Z1408 28)⟩⟩,⟨⟨Z156,(R u101 Z1891 101),Z3158,Z156⟩,⟨(R (R (R Z614 u75 75) u80 80) u92 92),(R Z2191 u44 44),Z3654,(R (R (R Z614 u75 75) u80 80) u92 92)⟩,⟨(R u85 Z1103 85),Z2444,Z3944,(R u85 Z1103 85)⟩,⟨Z1536,Z2813,Z1536,Z1536⟩⟩,⟨⟨(R Z270 u5 5),(R u101 Z1985 101),(R u96 Z3305 96),(R Z270 u5 5)⟩,⟨(R (R Z775 u75 75) u80 80),Z2261,Z3721,(R (R Z775 u75 75) u80 80)⟩,⟨(R u85 Z1170 85),(R u114 Z2592 114),(R (R Z4033 u63 63) u127 127),(R u85 Z1170 85)⟩,⟨(R u96 Z1636 96),(R u57 Z2921 57),(R u96 Z1636 96),(R u96 Z1636 96)⟩⟩,⟨⟨Z459,Z2035,Z3333,Z459⟩,⟨(R Z930 u81 81),Z2332,Z3859,(R Z930 u81 81)⟩,⟨(R u121 Z1268 121),Z2656,Z4122,(R u121 Z1268 121)⟩,⟨(R u114 Z1754 114),(R u57 Z2947 57),(R u114 Z1754 114),(R u114 Z1754 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1770,(R u57 Z2956 57),(R u65 Z21 65)⟩,⟨Z477,Z2053,Z3412,Z477⟩,⟨(R u91 Z967 91),Z2343,Z3864,(R u91 Z967 91)⟩,⟨Z1313,(R u114 Z2674 114),(R (R Z4140 u63 63) u127 127),Z1313⟩⟩,⟨⟨(R u1 Z102 1),Z1818,Z3095,(R u1 Z102 1)⟩,⟨Z505,(R Z2139 u44 44),Z3569,Z505⟩,⟨(R Z1040 u92 92),Z2389,Z3922,(R Z1040 u92 92)⟩,⟨(R u85 Z1482 85),Z2693,(R u85 Z1482 85),(R u85 Z1482 85)⟩⟩,⟨⟨Z173,(R u37 Z1910 37),Z3199,Z173⟩,⟨Z647,Z2198,Z3665,Z647⟩,⟨(R u85 Z1111 85),Z2473,Z3959,(R u85 Z1111 85)⟩,⟨(R u96 Z1541 96),Z2859,(R u96 Z1541 96),(R u96 Z1541 96)⟩⟩,⟨⟨Z331,(R u101 Z1996 101),(R Z3311 u127 127),Z331⟩,⟨Z792,Z2267,Z3760,Z792⟩,⟨(R u96 Z1216 96),Z2636,Z4046,(R u96 Z1216 96)⟩,⟨(R u96 (R (R Z1657 u80 80) u92 92) 96),(R u57 Z2928 57),(R u96 (R (R Z1657 u80 80) u92 92) 96),(R u96 (R (R Z1657 u80 80) u92 92) 96)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1775,(R u121 Z2976 121),(R u1 Z41 1)⟩,⟨Z486,(R u57 Z2074 57),Z3427,Z486⟩,⟨(R u91 Z980 91),Z2361,Z3875,(R u91 Z980 91)⟩,⟨(R Z1338 u92 92),Z2680,(R (R Z4166 u63 63) u127 127),(R Z1338 u92 92)⟩⟩,⟨⟨(R u65 Z126 65),Z1854,(R (R Z3103 u92 92) u123 123),(R u65 Z126 65)⟩,⟨Z525,Z2164,Z3613,Z525⟩,⟨(R u85 Z1060 85),(R Z2406 u63 63),Z3931,(R u85 Z1060 85)⟩,⟨Z1519,(R (R Z2776 u50 50) u53 53),Z1519,Z1519⟩⟩,⟨⟨Z179,(R u101 Z1936 101),Z3207,Z179⟩,⟨(R Z718 u80 80),Z2252,Z3707,(R Z718 u80 80)⟩,⟨(R u21 Z1142 21),(R u114 Z2579 114),Z3977,(R u21 Z1142 21)⟩,⟨Z1546,Z2907,Z1546,Z1546⟩⟩,⟨⟨Z370,Z2016,Z3321,Z370⟩,⟨Z920,Z2271,Z3784,Z920⟩,⟨Z1221,(R Z2644 u123 123),Z4103,Z1221⟩,⟨Z1727,(R u121 Z2934 121),Z1727,Z1727⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1799,(R u121 (R u114 Z2980 114) 121),(R u65 Z65 65)⟩,⟨Z495,(R u121 Z2096 121),Z3475,Z495⟩,⟨Z1012,Z2370,Z3881,Z1012⟩,⟨(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123),(R u114 Z2684 114),(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123),(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123)⟩⟩,⟨⟨Z148,Z1870,(R u121 Z3137 121),Z148⟩,⟨(R Z587 u44 44),Z2168,Z3644,(R Z587 u44 44)⟩,⟨(R u21 Z1080 21),Z2435,Z3938,(R u21 Z1080 21)⟩,⟨(R u96 Z1529 96),(R u114 Z2797 114),(R u96 Z1529 96),(R u96 Z1529 96)⟩⟩,⟨⟨Z184,(R u37 Z1960 37),Z3301,Z184⟩,⟨Z724,Z2257,Z3713,Z724⟩,⟨(R u85 Z1166 85),(R u114 Z2589 114),Z4027,(R u85 Z1166 85)⟩,⟨(R u96 (R u91 Z1585 91) 96),(R u57 Z2915 57),(R u96 (R u91 Z1585 91) 96),(R u96 (R u91 Z1585 91) 96)⟩⟩,⟨⟨(R Z405 u80 80),Z2028,Z3327,(R Z405 u80 80)⟩,⟨(R u114 Z925 114),(R u101 Z2317 101),Z3830,(R u114 Z925 114)⟩,⟨(R u96 Z1226 96),Z2653,Z4112,(R u96 Z1226 96)⟩,⟨(R u114 Z1750 114),(R u121 Z2943 121),(R u114 Z1750 114),(R u114 Z1750 114)⟩⟩⟩,⟨⟨⟨Z87,Z1811,(R u57 Z3002 57),Z87⟩,⟨Z499,(R Z2112 u97 97),Z3515,Z499⟩,⟨Z1022,Z2382,Z3911,Z1022⟩,⟨(R u28 Z1409 28),(R u114 Z2688 114),(R u28 Z1409 28),(R u28 Z1409 28)⟩⟩,⟨⟨Z157,(R u101 Z1895 101),(R Z3179 u64 64),Z157⟩,⟨(R (R Z615 u75 75) u92 92),(R Z2192 u44 44),Z3656,(R (R Z615 u75 75) u92 92)⟩,⟨(R u85 Z1104 85),(R (R Z2456 u44 44) u64 64),Z3949,(R u85 Z1104 85)⟩,⟨(R u96 Z1537 96),Z2839,(R u96 Z1537 96),(R u96 Z1537 96)⟩⟩,⟨⟨Z284,(R u101 Z1986 101),(R u96 Z3306 96),Z284⟩,⟨Z781,Z2262,Z3752,Z781⟩,⟨Z1182,(R u114 Z2593 114),Z4038,Z1182⟩,⟨(R u96 Z1641 96),(R u57 Z2923 57),(R u96 Z1641 96),(R u96 Z1641 96)⟩⟩,⟨⟨Z466,Z2043,Z3337,Z466⟩,⟨Z936,Z2335,Z3860,Z936⟩,⟨(R u121 Z1271 121),Z2664,(R (R Z4123 u63 63) u127 127),(R u121 Z1271 121)⟩,⟨(R u114 Z1755 114),(R u57 Z2949 57),(R u114 Z1755 114),(R u114 Z1755 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2514247 ok2514247)
