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
private def s2514247 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 56630687948871) (lf 16175145129) (lf 11274838056)) (node (lf 936828446616682632) (lf 14027448463) (lf 8121147495) (lf 15772418144)) (node (lf 18144022470681) (lf 123709622509781) (lf 3522845) (lf 18144022470681)) (node (lf 11879702673) (lf 12913153249393756454942) (lf 3187075) (lf 11879702673))) (node (node (lf 13221666949) (lf 57729796874311) (lf 68727060930605) (lf 15033172020)) (node (lf 46732801122309) (lf 123709085573321) (lf 14020088513050138345532) (lf 46732801122309)) (node (lf 94569275629700) (lf 123709622395033) (lf 3178821) (lf 94569275629700)) (node (lf 8120508441) (lf 53332690051105) (lf 138548129792016) (lf 8120508441))) (node (node (lf 84122371432583) (lf 8560262142083443753096) (lf 16175194287) (lf 15436636262)) (node (lf 1677910037) (lf 8855446076609906933904) (lf 2105593) (lf 1677910037)) (node (lf 15637749897) (lf 1810525) (lf 3539285) (lf 15637749897)) (node (lf 17181409456) (lf 15839592644) (lf 136349643374616) (lf 17181409456))) (node (node (lf 9887797121270329483268) (lf 7315497029) (lf 1007733) (lf 136352864600136)) (node (lf 14631010459) (lf 120960776315028) (lf 3326211) (lf 14631010459)) (node (lf 15906218149) (lf 123709890928797) (lf 3457383) (lf 15906218149)) (node (lf 11953868503918561476612) (lf 62129454243913) (lf 116558836432926) (lf 11953868503918561476612)))) (node (node (node (lf 13020217476) (lf 127007486189767) (lf 136905372803273) (lf 117659019165736)) (node (lf 1543675923) (lf 16040845519) (lf 8121147497) (lf 15772467302)) (node (lf 53328528777241) (lf 123709622509769) (lf 3162411) (lf 53328528777241)) (node (lf 11879686289) (lf 15101321423) (lf 3441021) (lf 11879686289))) (node (node (lf 4764917767) (lf 12101532526851584983048) (lf 16175177901) (lf 16107044916)) (node (lf 117108257235077) (lf 132505178595473) (lf 140754468700348) (lf 117108257235077)) (node (lf 15503532167) (lf 8265118743802991411352) (lf 3424585) (lf 15503532167)) (node (lf 68723570860085) (lf 1585320401457250336) (lf 92369177608216) (lf 68723570860085))) (node (node (lf 110511187370119) (lf 1794253) (lf 1974385) (lf 16107044931)) (node (lf 1677893641) (lf 5704933395) (lf 141304224751841) (lf 1677893641)) (node (lf 10994736881380318609442) (lf 53332555767885) (lf 3211615) (lf 10994736881380318609442)) (node (lf 17181409456) (lf 15839297700) (lf 92369446043676) (lf 17181409456))) (node (node (lf 112710479126669) (lf 14832738501) (lf 974947) (lf 126458065109076)) (node (lf 85837127663781805736280084) (lf 1761367) (lf 3514795) (lf 85837127663781805736280084)) (node (lf 1433647) (lf 139103053717661) (lf 3457393) (lf 1433647)) (node (lf 14295834821) (lf 66528037642313) (lf 11274616867) (lf 14295834821)))) (node (node (node (lf 4630585349) (lf 127007083520135) (lf 893035) (lf 131952670539816)) (node (lf 29139004465171) (lf 53331750412361) (lf 16712007896) (lf 16108052592)) (node (lf 303139) (lf 136903762043033) (lf 3391797) (lf 303139)) (node (lf 16174686353) (lf 14967070879) (lf 83572547584016) (lf 16174686353))) (node (node (lf 1171591) (lf 114912455614601) (lf 15906480301) (lf 13423370312)) (node (lf 47830433718291) (lf 132506252353741) (lf 2097390) (lf 47830433718291)) (node (lf 126455515512966) (lf 1794139) (lf 3195211) (lf 126455515512966)) (node (lf 68723570745373) (lf 123709890961617) (lf 109961363914776) (lf 68723570745373))) (node (node (lf 92919001325701) (lf 1925327) (lf 13577312604388730732592) (lf 16912449603)) (node (lf 118757524668552) (lf 51132995510293) (lf 141303956250849) (lf 118757524668552)) (node (lf 4094042157) (lf 68725987057693) (lf 3440993) (lf 4094042157)) (node (lf 680003) (lf 13208400238713586335814) (lf 116558702215196) (lf 680003))) (node (node (lf 96217938927759) (lf 15906480269) (lf 811091) (lf 138552693194836)) (node (lf 990895282651873428) (lf 12618104422856248672278) (lf 3326221) (lf 990895282651873428)) (node (lf 16040468655) (lf 9298167940976811278492) (lf 3252619) (lf 16040468655)) (node (lf 13758931077) (lf 16175145191) (lf 14227767331) (lf 13758931077)))) (node (node (node (lf 10000343173) (lf 8486466157489704943750) (lf 1941739) (lf 1597492)) (node (lf 46730922074117) (lf 62128917192777) (lf 2072701) (lf 16913358972)) (node (lf 95119098552453) (lf 136903762026697) (lf 3326265) (lf 95119098552453)) (node (lf 11363716799950764670996) (lf 14966972575) (lf 9664225296) (lf 11363716799950764670996))) (node (node (lf 40133852209157) (lf 7969930299079227113608) (lf 62129856897071) (lf 14362894422)) (node (lf 47830836371463) (lf 8855446076609906966728) (lf 17249050873) (lf 47830836371463)) (node (lf 11342749833) (lf 14967087323) (lf 3375445) (lf 11342749833)) (node (lf 16980091037) (lf 1153045214564942032) (lf 126454038577176) (lf 16980091037))) (node (node (lf 110511187435657) (lf 5436448837) (lf 141303419347153) (lf 123158724870216)) (node (lf 118757524668552) (lf 12544308434414017740820) (lf 3162371) (lf 118757524668552)) (node (lf 12685025453) (lf 123709890977949) (lf 3539297) (lf 12685025453)) (node (lf 1613893) (lf 16040911047) (lf 136349911810076) (lf 1613893))) (node (node (lf 82209907429036952849072136) (lf 6375989319) (lf 8121131061) (lf 131955757547606)) (node (lf 10671571086) (lf 14899937495) (lf 3211543) (lf 10671571086)) (node (lf 1450033) (lf 53332690001999) (lf 3449251) (lf 1450033)) (node (lf 56630151028807) (lf 136904835915945) (lf 1925155) (lf 56630151028807))))) (node (node (node (node (lf 1106053) (lf 56630151012359) (lf 16712016073) (lf 13087604776)) (node (lf 936845489248256140) (lf 14966972615) (lf 8121147479) (lf 131956428636256)) (node (lf 53328528793629) (lf 119311441764553) (lf 3326241) (lf 53328528793629)) (node (lf 16174686383) (lf 15101321435) (lf 3219847) (lf 16174686383))) (node (node (lf 13221798021) (lf 57729796874309) (lf 13429788191944845393964) (lf 15435874356)) (node (lf 83417800140907063963435012) (lf 132505178595529) (lf 14020088509751603462204) (lf 83417800140907063963435012)) (node (lf 1433769) (lf 136904298930329) (lf 3227973) (lf 1433769)) (node (lf 171531867324440) (lf 53332689952801) (lf 85772107743256) (lf 171531867324440))) (node (node (lf 92918464454791) (lf 12175328519692063703106) (lf 16040911055) (lf 1925187)) (node (lf 2214797335) (lf 8855446076609772716176) (lf 2105585) (lf 2214797335)) (node (lf 128104984289445) (lf 68725987057755) (lf 3359063) (lf 128104984289445)) (node (lf 2097340) (lf 15839592612) (lf 138548666662936) (lf 2097340))) (node (node (lf 86321394720901) (lf 14832771277) (lf 958563) (lf 138551887888456)) (node (lf 14631026843) (lf 118761551593620) (lf 3350935) (lf 14631026843)) (node (lf 12684992653) (lf 139103322218653) (lf 3506535) (lf 12684992653)) (node (lf 117111747322053) (lf 66527500755017) (lf 15771877406) (lf 117111747322053)))) (node (node (node (lf 1089541) (lf 113812943986823) (lf 132506789159081) (lf 123156577386536)) (node (lf 10109185061857406386195) (lf 14966972559) (lf 1693419988264583272) (lf 131956831289446)) (node (lf 53328528777233) (lf 136904298930391) (lf 3309867) (lf 53328528777233)) (node (lf 16174686381) (lf 15101321375) (lf 3506557) (lf 16174686381))) (node (node (lf 9597689991) (lf 12101532530700077023240) (lf 139104396091597) (lf 16643981364)) (node (lf 117108525670533) (lf 123709085556937) (lf 139104060407996) (lf 117108525670533)) (node (lf 1433735) (lf 9150593986187843240088) (lf 3457353) (lf 1433735)) (node (lf 68723570860061) (lf 1585320401323032608) (lf 10200973336) (lf 68723570860061))) (node (node (lf 84122371432581) (lf 1925325) (lf 13577312605488510992464) (lf 16107724912)) (node (lf 10330320810210796666888) (lf 6107619411) (lf 17249050873) (lf 10330320810210796666888)) (node (lf 1433773) (lf 68725987057749) (lf 3318163) (lf 1433773)) (node (lf 1597507) (lf 1892455) (lf 10469408796) (lf 1597507))) (node (node (lf 112711552966797) (lf 15906480325) (lf 974931) (lf 15772319828)) (node (lf 85837127663781805736230924) (lf 52232641470535) (lf 3547567) (lf 85837127663781805736230924)) (node (lf 7449485359) (lf 139103053652125) (lf 3482023) (lf 7449485359)) (node (lf 13490495621) (lf 66528037642281) (lf 426019) (lf 13490495621)))) (node (node (node (lf 2483134469) (lf 127008023044231) (lf 909419) (lf 136350717116456)) (node (lf 46732801122323) (lf 62128917192783) (lf 140754200363224) (lf 16643981419)) (node (lf 811043) (lf 123709622493385) (lf 3424565) (lf 811043)) (node (lf 8855234388183685070992) (lf 14967038159) (lf 85771570872336) (lf 8855234388183685070992))) (node (node (lf 1630343) (lf 119311039013061) (lf 9298240007368015970476) (lf 14227767363)) (node (lf 47830836387863) (lf 123709085556881) (lf 2097374) (lf 47830836387863)) (node (lf 1384489) (lf 6376104027) (lf 3244363) (lf 1384489)) (node (lf 11658617006051033448476) (lf 141302345474257) (lf 116558433779736) (lf 11658617006051033448476))) (node (node (lf 110511187370117) (lf 1794243) (lf 141303419363565) (lf 16913031292)) (node (lf 14496768148) (lf 12544308438262509879364) (lf 17249018097) (lf 14496768148)) (node (lf 7315267629) (lf 68725718556749) (lf 3473761) (lf 7315267629)) (node (lf 811075) (lf 13208400242012188368966) (lf 123155772080156) (lf 811075))) (node (node (lf 113810124972175) (lf 8707854109071898083468) (lf 13651140118578578866258) (lf 123159664394326)) (node (lf 990895282651824268) (lf 12618104419007622332438) (lf 3522833) (lf 990895282651824268)) (node (lf 1433743) (lf 9298167940976408625308) (lf 3375481) (lf 1433743)) (node (lf 14295801989) (lf 16712016103) (lf 14362001443) (lf 14295801989)))) (node (node (node (lf 11074084997) (lf 1646665) (lf 1958123) (lf 13422362676)) (node (lf 46732801155093) (lf 53331750363153) (lf 68727732019261) (lf 136355548954736)) (node (lf 11611218085) (lf 119311307448473) (lf 3178813) (lf 11611218085)) (node (lf 3557105689) (lf 8265145767599913156766) (lf 13087408144) (lf 3557105689))) (node (node (lf 40133852274697) (lf 8560226109437932765320) (lf 13503516619794991923246) (lf 15033172035)) (node (lf 10256524826167014998022) (lf 8265082710607389065360) (lf 17249050865) (lf 10256524826167014998022)) (node (lf 15637749925) (lf 14832853147) (lf 3391829) (lf 15637749925)) (node (lf 138551150084252) (lf 1153045214564909264) (lf 10201423896) (lf 138551150084252))) (node (node (lf 110512261177481) (lf 6241787981) (lf 132507057660081) (lf 126457259802696)) (node (lf 1269787) (lf 12544308438262509764628) (lf 3187075) (lf 1269787)) (node (lf 11879686285) (lf 139103053766869) (lf 3228003) (lf 11879686285)) (node (lf 46734412161093) (lf 130857454854342) (lf 138548935098396) (lf 46734412161093))) (node (node (lf 97316510998665) (lf 14027448519) (lf 8389566549) (lf 136353804124246)) (node (lf 14899470490) (lf 14497276102) (lf 3522841) (lf 14899470490)) (node (lf 62125695688745) (lf 53332690001951) (lf 3473785) (lf 62125695688745)) (node (lf 56630687899719) (lf 128108608430249) (lf 16643981347) (lf 56630687899719))))) (node (node (node (node (lf 1597573) (lf 56630687883271) (lf 16712016041) (lf 109962437656616)) (node (lf 936845489248256136) (lf 16040714439) (lf 7986798679) (lf 136354475212896)) (node (lf 53328528793625) (lf 136903762043093) (lf 3227941) (lf 53328528793625)) (node (lf 11879686313) (lf 123710025162959) (lf 3391869) (lf 11879686313))) (node (node (lf 7231862348606289805445) (lf 12101532530700077023300) (lf 16980517101) (lf 876596)) (node (lf 86321931657349) (lf 114912858284177) (lf 140754468831452) (lf 86321931657349)) (node (lf 1384583) (lf 136903761928345) (lf 3375433) (lf 1384583)) (node (lf 8254890043) (lf 1585320401457348688) (lf 86871619387416) (lf 8254890043))) (node (node (lf 110510650499207) (lf 1695949) (lf 16040911023) (lf 1597547)) (node (lf 1677910025) (lf 5839167571) (lf 2105569) (lf 1677910025)) (node (lf 128104447385737) (lf 68725718605909) (lf 3408215) (lf 128104447385737)) (node (lf 17181409456) (lf 129757942939812) (lf 86871887822876) (lf 17181409456))) (node (node (lf 95117487743109) (lf 15906513101) (lf 958547) (lf 117661971955796)) (node (lf 1286173) (lf 120960574849172) (lf 3416479) (lf 1286173)) (node (lf 15906349229) (lf 139103053717709) (lf 3309933) (lf 15906349229)) (node (lf 13758963909) (lf 66527500754985) (lf 136350046027806) (lf 13758963909)))) (node (node (node (lf 872488965) (lf 127008023060679) (lf 136904835670185) (lf 126455112319016)) (node (lf 1220629) (lf 16040714383) (lf 17181909224) (lf 136354877866086)) (node (lf 53328528744465) (lf 123709622509721) (lf 3326251) (lf 53328528744465)) (node (lf 11879653521) (lf 14967070935) (lf 3539325) (lf 11879653521))) (node (node (lf 1122439) (lf 12101532530700077006856) (lf 16980484301) (lf 16912449588)) (node (lf 85772108734596) (lf 132505178579145) (lf 1153060608667254972) (lf 85772108734596)) (node (lf 1892527) (lf 9150593986187843141784) (lf 3490121) (lf 1892527)) (node (lf 68723570810925) (lf 123710025212113) (lf 10201096216) (lf 68723570810925))) (node (node (lf 92918464454789) (lf 1695939) (lf 13577312605488510992432) (lf 16643981379)) (node (lf 119307280490633) (lf 5839151123) (lf 17249050865) (lf 119307280490633)) (node (lf 1925293) (lf 53332555767837) (lf 3375457) (lf 1925293)) (node (lf 565315) (lf 108203214782563847118798918) (lf 13087506460) (lf 565315))) (node (node (lf 918828892453707908) (lf 13758931085) (lf 1007715) (lf 131955623329876)) (node (lf 846763051944411276) (lf 12618104422856248672326) (lf 3383707) (lf 846763051944411276)) (node (lf 7449468943) (lf 9298167940976811344076) (lf 3359091) (lf 7449468943)) (node (lf 14295867589) (lf 62129453998121) (lf 1597475) (lf 14295867589)))) (node (node (node (lf 4630683653) (lf 7896134315035445444742) (lf 876643) (lf 138549740404776)) (node (lf 29139004497941) (lf 62127843418185) (lf 8389615707) (lf 16644923512)) (node (lf 1351717) (lf 136904298930389) (lf 3506485) (lf 1351717)) (node (lf 4094074901) (lf 122609976598687) (lf 92368640737296) (lf 4094074901))) (node (node (lf 1122313) (lf 119310502109321) (lf 1957999) (lf 14228676692)) (node (lf 47830433718279) (lf 132506252353737) (lf 17181819102) (lf 47830433718279)) (node (lf 2751766537) (lf 8255168603) (lf 3293515) (lf 2751766537)) (node (lf 12684992669) (lf 141302345441489) (lf 117657945423896) (lf 12684992669))) (node (node (lf 110512261111941) (lf 1925339) (lf 132507192107185) (lf 116561655005256)) (node (lf 118757524668552) (lf 12544200348022960848916) (lf 17249018081) (lf 118757524668552)) (node (lf 3020201997) (lf 68725718556701) (lf 3490145) (lf 3020201997)) (node (lf 1614019) (lf 131407277777095) (lf 126454307012636) (lf 1614019))) (node (node (lf 927837190414786694) (lf 1695823) (lf 8389599349) (lf 126458199326806)) (node (lf 1302559) (lf 12618104422856248573974) (lf 3358995) (lf 1302559)) (node (lf 1958063) (lf 1826911) (lf 3408249) (lf 1958063)) (node (lf 1630279) (lf 15638257865) (lf 15033172003) (lf 1630279)))) (node (node (node (lf 13221568645) (lf 44535120453701) (lf 1941613) (lf 14227767348)) (node (lf 46731190509573) (lf 62127843385361) (lf 14020088513050675347548) (lf 138554572243056)) (node (lf 11342749829) (lf 136903762026649) (lf 3350935) (lf 11342749829)) (node (lf 8120606761) (lf 1843297) (lf 15771762704) (lf 8120606761))) (node (node (lf 40134926016521) (lf 8560262138234951729288) (lf 16175194343) (lf 15033983072)) (node (lf 1253401) (lf 8855378520966094717072) (lf 17249050849) (lf 1253401)) (node (lf 11879653513) (lf 14967070875) (lf 3473749) (lf 11879653513)) (node (lf 17248526513) (lf 1153045214430691536) (lf 15771828248) (lf 17248526513))) (node (node (lf 110512261243017) (lf 7315529805) (lf 9445818464106941382832) (lf 15772221512)) (node (lf 17044376608787) (lf 119311307415701) (lf 3195139) (lf 17044376608787)) (node (lf 15906250925) (lf 121510733455517) (lf 3359079) (lf 15906250925)) (node (lf 46734143692805) (lf 1908841) (lf 92369580261406) (lf 46734143692805))) (node (node (lf 114910844559497) (lf 14966989007) (lf 8389566517) (lf 138552827412566)) (node (lf 122056462254222) (lf 122060287959238) (lf 3391773) (lf 122056462254222)) (node (lf 62125695688721) (lf 52232909938719) (lf 3506553) (lf 62125695688721)) (node (lf 47833655336967) (lf 16712081641) (lf 16912449571) (lf 47833655336967))))) (node (node (node (node (lf 1597575) (lf 118211393167559) (lf 15638012073) (lf 116559507521576)) (node (lf 936845489248239752) (lf 13893165199) (lf 2039929) (lf 138553498501216)) (node (lf 53328528793617) (lf 119311441764505) (lf 3375401) (lf 53328528793617)) (node (lf 132503030833321) (lf 15101321431) (lf 3416479) (lf 132503030833321))) (node (node (lf 1105927) (lf 99135754491495030974873608) (lf 16175177933) (lf 1925172)) (node (lf 117108525703317) (lf 123709085573265) (lf 140754468831420) (lf 117108525703317)) (node (lf 1892521) (lf 9150593986187843240136) (lf 3408201) (lf 1892521)) (node (lf 1548349) (lf 1585320401457348640) (lf 10200834072) (lf 1548349))) (node (node (lf 92919001325703) (lf 1679555) (lf 8855513644349823500462) (lf 1925315)) (node (lf 18143619751945) (lf 6107603027) (lf 141304224751857) (lf 18143619751945)) (node (lf 1044931881915941000) (lf 68725718605853) (lf 3473751) (lf 1044931881915941000)) (node (lf 2097328) (lf 15570862244) (lf 10469269532) (lf 2097328))) (node (node (lf 95118293082253) (lf 14027432077) (lf 1007735) (lf 123159530176596)) (node (lf 33537319477269) (lf 990910679573102740) (lf 3449251) (lf 33537319477269)) (node (lf 15906218125) (lf 121510330736797) (lf 3342703) (lf 15906218125)) (node (lf 112713432342661) (lf 57731273269289) (lf 138549069316126) (lf 112713432342661)))) (node (node (node (lf 2483101701) (lf 118210990497927) (lf 9150666052579047833768) (lf 15771959336)) (node (lf 46730922074131) (lf 1712209) (lf 17181909208) (lf 138553901154406)) (node (lf 10625473221738958618640) (lf 119311441666201) (lf 3375413) (lf 10625473221738958618640)) (node (lf 16174686377) (lf 122610245099679) (lf 3383707) (lf 16174686377))) (node (node (lf 13355786375) (lf 119311039013063) (lf 16980484269) (lf 13422362691)) (node (lf 116558702747780) (lf 114912724066449) (lf 17181819102) (lf 116558702747780)) (node (lf 1892487) (lf 9150593986187708924056) (lf 3162443) (lf 1892487)) (node (lf 68723570810909) (lf 123710025179345) (lf 13087473688) (lf 68723570810909))) (node (node (lf 110510650499205) (lf 1794255) (lf 13577312605488242360368) (lf 16644595832)) (node (lf 10268868744) (lf 1744981) (lf 17249050849) (lf 10268868744)) (node (lf 15704899756) (lf 68725987057741) (lf 3408225) (lf 15704899756)) (node (lf 581699) (lf 13208400242012188368994) (lf 109961632350236) (lf 581699))) (node (node (lf 87420906365063) (lf 15906611405) (lf 1007699) (lf 136353669906516)) (node (lf 990878240020267148) (lf 12617996332616565440534) (lf 3178761) (lf 990878240020267148)) (node (lf 1450159) (lf 9298167940976811344028) (lf 3391859) (lf 1450159)) (node (lf 117111747289221) (lf 66527500509225) (lf 13422362659) (lf 117111747289221)))) (node (node (node (lf 9463472261) (lf 8486430125394151096454) (lf 1007723) (lf 548916)) (node (lf 46731190542357) (lf 62128917192781) (lf 8389615675) (lf 16912449643)) (node (lf 10773096719422698307588) (lf 123709622493337) (lf 3522869) (lf 10773096719422698307588)) (node (lf 3557072917) (lf 14967038111) (lf 9664102416) (lf 3557072917))) (node (node (lf 40133315338247) (lf 8560262142083443769540) (lf 62129856897103) (lf 14362001475)) (node (lf 47830836371475) (lf 132505178546321) (lf 1949918) (lf 47830836371475)) (node (lf 10920940892388331913224) (lf 6376087579) (lf 3342667) (lf 10920940892388331913224)) (node (lf 16980091053) (lf 1153045214564942040) (lf 123155503644696) (lf 16980091053))) (node (node (lf 92919001391241) (lf 1053962173398220994) (lf 132507191877809) (lf 117661166649416)) (node (lf 14496768136) (lf 12544308438262509879316) (lf 17248952545) (lf 14496768136)) (node (lf 11879686309) (lf 123709890978005) (lf 3514795) (lf 11879686309)) (node (lf 1630403) (lf 15638257863) (lf 131951865233436) (lf 1630403))) (node (node (lf 927837191354310790) (lf 6376005711) (lf 8121131093) (lf 15772336214)) (node (lf 122606218076303) (lf 122060287959238) (lf 3178773) (lf 122606218076303)) (node (lf 16040452239) (lf 53332690034775) (lf 3424633) (lf 16040452239)) (node (lf 47834058006599) (lf 15638257833) (lf 15435874339) (lf 47834058006599)))) (node (node (node (lf 11074183301) (lf 57729259987013) (lf 68727060930637) (lf 14362001460)) (node (lf 46732801187861) (lf 62128917192721) (lf 14020088513050675216444) (lf 138555109113976)) (node (lf 11611185285) (lf 136904298930377) (lf 3547567) (lf 11611185285)) (node (lf 8120606745) (lf 53332690051153) (lf 136349106503696) (lf 8120606745))) (node (node (lf 79791760605864921497911300) (lf 8560262142083443769480) (lf 16175194319) (lf 15435874371)) (node (lf 18143619768341) (lf 8855446076609906966672) (lf 2105597) (lf 18143619768341)) (node (lf 15637815465) (lf 122060556427418) (lf 3490133) (lf 15637815465)) (node (lf 1540272) (lf 13060772241828601151522) (lf 131951596797976) (lf 1540272))) (node (node (lf 42333143965709) (lf 6241755205) (lf 9445818463007429755056) (lf 131954818023496)) (node (lf 120407194837147) (lf 120960776315076) (lf 3227907) (lf 120407194837147)) (node (lf 12684992677) (lf 123709890928845) (lf 3408231) (lf 12684992677)) (node (lf 11953832472922519257092) (lf 66528037642343) (lf 10603626526) (lf 11953832472922519257092))) (node (node (lf 792713258540826760) (lf 16040730831) (lf 7852433461) (lf 126458870415456)) (node (lf 14899470478) (lf 14899929286) (lf 3440925) (lf 14899470478)) (node (lf 11879702697) (lf 52232641437727) (lf 3539321) (lf 11879702697)) (node (lf 56629748359175) (lf 16175145161) (lf 11274715176) (lf 56629748359175))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbb2350c1fb05d9 0xbc2351c20106f2 0x11bc16946a5858a 0x13141de46a7893a) (w 0xbd423582ee8d53 0xbd61c982f685df 0x1494355c58f0a85 0x1abe2c385848d5b)) (q (w 0x4f40df46b18a9e 0x1ace0bb8074827b 0xb5a077c0e301dd 0xc9432a46b5858a) (w 0xc6c33746b7863a 0x196235bc6b70cc2 0x198235cc3250646 0x1ae635c86850642))) (q (q (w 0x17042d8831f0b6d 0x161c27e46b98d72 0xc6c30e44fd8a9e 0x12fc25446bb8c36) (w 0x150c2c785388d7b 0x144c2bc84fe8d7f 0x181c18b860a89ff 0x1b0e2c7854c8d83)) (q (w 0x11dc17686bf05b1 0x15b423946c5858a 0x13141db44ed89da 0x196418d86668adb) (w 0xc8418b86548cb3 0x12fc34f46598cb2 0x10f425846c78982 0x1b2e2c3853a8d93)))) (q (q (q (w 0x10941e046cd8a9e 0x1b4620383c08d9f 0x6622a1c6c30a85 0x155227fc0eb09fe) (w 0x83417d45558aae 0x1b4e0f182de8d87 0x2ea362c4830d89 0x102424940bb89f2)) (q (w 0x13e60c2814e8813 0x1b562e783210ba5 0x90c285854b0a69 0x83c004450b8292) (w 0xb5423282da8daf 0x524271850c85ab 0x172c053861c85b7 0x14462c385108a1b))) (q (q (w 0x12b2327c64f0011 0x14fa256c36b0856 0x12e424646d98aae 0x1b761a585c28db7) (w 0x15da36bc1d70dad 0x1b2c2ba46df8af2 0x1b8e2c7855c8dc3 0xa0c19c826904ad)) (q (w 0x122a134c3bb077a 0x61c0a346e58dc2 0x1ba60c781c68dcf 0x3aa375c38b01fd) (w 0x6e40e446ed86a2 0x1bc62bc85888ddf 0x127a379c1e905c5 0x5bc0df46f588ce))))) (q (q (q (q (w 0x1be60f483c68def 0x14a62a885790a51 0x1bee1d485798456 0x78226fc57109bd) (w 0x90c29784db0a42 0xf1c0b084328dfb 0x5840a346ff8782 0x14ca380c43302ba)) (q (w 0x137e121800109be 0x1c0e2728585093d 0xeac382c6b1093d 0x14ec2c385268e0f) (w 0x138627184e08e13 0x77e26d852103bd 0xb5a271c2430a5e 0x148623f834d013e))) (q (q (w 0xf5e26083d70919 0xe9a297c6b10755 0xa641d5470b8d9a 0x1c3e38283a68e1b) (w 0x13ea388c5570a59 0xa7c1d444fb89d6 0x25e04b85ca8e27 0x1c5624f846f05ad)) (q (w 0x139c27485890a7e 0x139e23d85130a2a 0x53a274c2610939 0xfb41154513825a) (w 0x13ac28b453f8532 0x145e14c822489d7 0x127a299c5330485 0x1614169858988de)))) (q (q (q (w 0x15a2272c4e50a76 0x15a62a9853b8ad6 0xcfa2c2c375096d 0x14aa19fc39101be) (w 0x26c04b452b8ad6 0x1c5e15c8086812f 0x238cc42f0785 0x136226dc4db09b2)) (q (w 0xe9a0efc00103be 0x7cc1e344d9869a 0xbbc2a183a88e37 0x1c7e0f482de8e3b) (w 0x123229fc6ad0a7d 0x12c04046ad8982 0x1c8e18e84908e43 0xe92273c4e70331))) (q (q (w 0x18c39047258a86 0x1d60b980748e43 0x1da393c05d01b1 0x100c248472982e6) (w 0x1cb623883cc8e57 0xc2c247472f85e6 0x1cce14e822a8e63 0x123a39ac35505ad)) (q (w 0x1ce626a8737862a 0x70c0b881590325 0xe1c259473b838e 0x1a9435f82d68e7b) (w 0x53c0ac81c68d4b 0x66c31384d50e7f 0x1d0e1f9848c8e83 0x12ca3a2c1b5029d)))))) (q (q (q (q (q (w 0x13543a147478716 0x1d2e0b781c68e93 0x70a3a0c4d50e82 0xf423a0c74109aa) (w 0x1d04315474d88e2 0xbca3a0c1a10336 0x12140fd86b50d7e 0x1354246474f858a)) (q (w 0x62c0c1814e8ea3 0xf4a3a9c1c70317 0x1d5e2588755886a 0x71c0e1816f0e89) (w 0xd041ba83b88eb3 0x8ac16b82ed051e 0x15ac29285390a8e 0xb142ae85610b1e))) (q (q (w 0x1d7621a84b08eb7 0x16ac0cb875b0ead 0x121c35c81fb026a 0x1cc42da8485073a) (w 0x135424783150b66 0x5bc0c4814e826b 0x16443abc1c7032f 0x163c2838137007a)) (q (w 0x16f43ae83d30aba 0x16aa09bc48503f6 0xf7409b813508fe 0xe7424386b90ea2) (w 0xc542d987310b6a 0x158209ac4d5091e 0x135424741378ad6 0x1576191848e8a0f)))) (q (q (q (w 0x4d626a8741026a 0x16e42aec4d50ab9 0x34a09ac741026a 0x12422b0c0d70032) (w 0x1d2409a456b87e6 0x127c3788576826b 0x1aac2b945778916 0x7ec24582ef0d73)) (q (w 0x122c35c82f08de3 0xc0417c4731858a 0x1d26262873c8e83 0x1b8624586e105ad) (w 0x122a3adc425094d 0x14b629685570afa 0x122a2abc6e50e69 0x120c39846b98d72))) (q (q (w 0xd542ec473188ee 0x1d7e0b884b08ebb 0x124a270c4e10001 0x7ec1e9476187fa) (w 0x1ae635c82ec8ec7 0x155e23b82c50aad 0x155a3b2c38705f1 0x10d425b45578906)) (q (w 0x1da60b980fe8ecf 0x1dae016803100fd 0x53a3b6c3fd0919 0x53a3b7c1b70e96) (w 0x189c0e3815902de 0x220b7c4c5033a 0x186406b8561005a 0x6dc0a74771862e))))) (q (q (q (q (w 0x13140b781c28ee7 0x11fc04f873482df 0x1dde0a581ba8eeb 0x70a352c2c50d49) (w 0x5bc34a874b0e7e 0x74171416f898a 0x1de604680d28e7f 0x18aa0b7c55d02dd)) (q (w 0x17023bdc5ab0342 0x1dec3bec19d0336 0x4d40bc81c68ef7 0x4d60b7877b09aa) (w 0x1aca0b7c41f09c5 0xc403a46b3851a 0x8660eb821880eb 0x85a223c41b088d))) (q (q (w 0x75c10a421783ae 0x10ce20c8432842b 0x782211c4110845 0x104c21d41e1839a) (w 0xefe20a83be8877 0x1a8208bc111022d 0x121435146a1890a 0x1cd623d87348d47)) (q (w 0x1c02134c1d504d1 0x121437844198832 0x5be208816e8de3 0x22a000c4dd0001) (w 0x14240a4408b89ea 0x137629882428293 0x90a27ac5350485 0x156c1df42438a6e)))) (q (q (q (w 0x11ce2b78472877f 0x11ca045c58f0115 0x147c28044738b0e 0x13ce28f84f28a03) (w 0x20a4c5810291 0x160c26e40018b06 0x14162b8850489bb 0xefa284c5710a45)) (q (w 0x152c27a43bf8ae2 0x13c628e84f089eb 0x1462281c51d0a05 0x191c00445198a3a) (w 0x93612680088a3b 0x220eac1d50011 0x1914004451f8bda 0x72e0e580088a47))) (q (q (w 0x220ebc1d70011 0x94c0044247848e 0x14c6301800884a7 0x2229ac6310011) (w 0x194c00445378c6a 0x156e32580088a97 0x222b7c6390011 0x16bc00445718c82)) (q (w 0x160e31e80088b03 0x222c3c6190011 0x1734004458f8b36 0x1600282568013) (w 0xefa003c00704ad 0xf8c37842578226 0x5be0e6816e877f 0x1a5400280070c9d))))))) (q (q (q (q (q (q (w 0xe0c1c480068b37 0x173605485308b5f 0x8fe15a840b047d 0x17b630d81fb0c45) (w 0x71a045c0dd0115 0x3760e187730302 0x137a301c76f0385 0x123a164c2c9058e)) (q (w 0xa5c12144df860a 0xdd425746198526 0x65c2cf44af886a 0x159421146318d2a) (w 0xe342cd442389ea 0x159603780fe89eb 0x62403646358c9e 0xd6c2cd406d84da))) (q (q (w 0x9b625384a904de 0x21a31cc3650da5 0x12fc259406380c6 0x19e033807e8c7b) (w 0x6ca320c2970755 0x105c0d281490a36 0x12720a4c4a3093a 0x125c24f41a5882e)) (q (w 0x73416941ab8356 0x12fc25341b383a2 0x71626181c48a37 0xbe2322c20d05ed) (w 0x10440d246478606 0x5460a884a2834b 0x192e25f84c30d39 0x542329c2b70475)))) (q (q (q (w 0x1c442be415182a6 0x4de09b857a8da7 0x97612c825d0d4d 0x15ba378c4c30965) (w 0x19de33b8005000e 0xbea294c5290459 0x15e41d54701841e 0x1dfe26184b08af3)) (q (w 0x1782322c3030c89 0xc1417045e1872e 0x1e0e25c84a68f03 0xae23c2c285096d) (w 0xd2c1d3478784f6 0x84e10982fa8f13 0x8e2294c5290749 0x13e02781e7055e))) (q (q (w 0x79e21583650949 0x10ae04280170105 0xf3a3c5c38d05ed 0x11b425b878d886a) (w 0x1abc371849f0f1f 0x120424585750ae6 0x11ac23785768f23 0x119c36f848a8aef)) (q (w 0x1e4e1d3870f0aa2 0xf561ea8285042d 0xe923cac311091d 0x9241b747978532) (w 0x15542be436f86e6 0x102618c840886e7 0x1e66086829b0751 0x862264c4c9091d))))) (q (q (q (q (w 0xb14370479b8506 0x35c02485308f3b 0x122a3cfc3210ac2 0xb429847a187c6) (w 0x132619184c88f47 0x35c17d802f0b99 0x133c30147a581a6 0x162c37a47a78c1e)) (q (w 0x1b2c2ba86d90916 0xc8c26a84928deb 0xe7436080d68f53 0x1eb626287588f57) (w 0xc3430485570b92 0x1854307808d01ae 0x157430980cf0f4e 0x1ea430947ab8f56))) (q (q (w 0x18443d583dd07d2 0x1dfa3d5c79f0c0a 0x183c0c547af887a 0x135c3d9c1c70f63) (w 0xbc10b47ab8f56 0x1ed617c82fb070a 0x117a3d1c5610f45 0x1ecc30847b7884e)) (q (w 0x1ea430983e90f67 0x13143cf860507ba 0x17243af87448f53 0xb1430785ff0eea) (w 0x15d436584c5038e 0x70c23d84830916 0x18542ae8613098a 0xbda3afc7a90f4e)))) (q (q (q (w 0x1f415e87b984f6 0xedc13181c70f62 0x182418683870776 0x1eac3cf84c50ebe) (w 0x1b043d2860680fb 0x12d23afc39d00fa 0xeec147844f086a 0x17323d2c179098a)) (q (w 0x8b40ec82e7005a 0xeb601a828f075a 0xd7c2d780050a61 0xe0c1c483ad0d52) (w 0x1c4429d860f0f4a 0x120c245857d0af6 0x1ec4308875f0c12 0x181426287a9038e))) (q (q (w 0x1b0430387ab0f3e 0x185423a839d00fa 0x181c39c86130f4e 0x1304247407d80fa) (w 0x16be01680d6875b 0xbc22e6c46f05e1 0x123a2a1c3a70a86 0x6bc3c946c18996)) (q (w 0xea239cc47906a2 0x146a3afc48b06e6 0x11043b981c108aa 0xdcc24544558962) (w 0x6bc237870e8a37 0x153c365847f0eea 0x35a3c9c34b074e 0x12fc301479f8f46)))))) (q (q (q (q (q (w 0x5d41ec81308c07 0x12fc25847a38066 0x1e9e1f4848a8f4b 0x1ea61f482990ebd) (w 0x85a278c4f10c31 0x1ec617c87ab8506 0x150a3ddc02f01ad 0xf323dec70f08de)) (q (w 0x12be0fd86a1095e 0x33a3dfc4c3038d 0x14bc25147c18092 0x1f0e35984b68a5f) (w 0x1bc042806d0101 0xa3c2ca85dd0476 0xe940fa810b0206 0x1b62e482ed074e))) (q (q (w 0x5940af82330791 0x19402981bf010e 0x53c29886b30312 0x3fc0188173096e) (w 0x183c1ba837b0bba 0x57e18786090c16 0x6fc1ef818b0c21 0x4ac09787450c1a)) (q (w 0x84298806d0c1e 0xe940fa828f0476 0x1b2c355854f05da 0x1e7416b83dd0a72) (w 0xb1423b808d019a 0x1824241831b0c0e 0x1b61928613061e 0x33603687c10a61)))) (q (q (q (w 0x1b40668053019d 0x65a036c60b02be 0x12aa066c1bf0c1e 0x6fc37b819302ba) (w 0x6e406681c3099a 0xd2c1a686150b92 0xc6c303806d0682 0x1b63cf807d0c16)) (q (w 0x56c0c9807b019d 0x12fc0e1407b81e6 0x12fc06e40cd8372 0x183c3d4810b0b2a) (w 0xdd431e40dd8906 0x17fc23c80dd02bf 0xc7418386130c12 0xbfc3d187a481bb))) (q (q (w 0x11ac245416586ea 0x154436586df0a42 0x17fc0b283a50a9e 0x121c1f48477064e) (w 0x374303834d0532 0x12ca0b2c60b0c0a 0x153c1d2819386ea 0xb142ff85210d96)) (q (w 0x184c18884cb0c12 0x374303834d02ca 0xa643cf80cd0b92 0x1f4305806d0c0a) (w 0x3762608192819b 0x1dd4365854f074a 0x18242ff82c506a2 0x1e7c18e86070622))))) (q (q (q (q (w 0x185403686050532 0x59603e860b019a 0x119c24f81af0bfd 0x154435786df0916) (w 0x1c5a119c4750a9e 0x14c412481630096 0x144c0c480e1037e 0xc40b980730262)) (q (w 0x16542ee80ff01f6 0xeac1ba810b0206 0x184c1f48233074a 0x183c072835102ca) (w 0x1b430282990892 0x1f430580cd0c2a 0x6fc0cb87c282c7 0x3fc01881730e8a))) (q (q (w 0x1e8c17f41658c1e 0xdec3048233896e 0x182c1ba81650bba 0xc1c16b860682cb) (w 0x127c30485ff032a 0x122c233846b0906 0x154436586af0dbe 0x1e7c0b283a50a9e)) (q (w 0x172403e860b0532 0x33430a847502c6 0x1b4302861307d2 0x122c1b983a482cb) (w 0x6fa235c48306f6 0x144c09681b500f6 0xd411581fb0c1a 0x15f4388860f019e)))) (q (q (q (w 0x29c30484830916 0xd041a58607060e 0xa64224879f02ca 0x58c2e4807d0c16) (w 0xfa4066861508ea 0x1b603686050c26 0x1d6203dc3f30d59 0x58c2e4806d0982)) (q (w 0xdd4378406d8c1e 0x336269876c80fb 0x1eca096c191038d 0x6d40df416380da) (w 0x1844261816282cb 0x1d34350406d80da 0x183c261875282c7 0xf5e1eb83da8bbb))) (q (q (w 0x1ace052804b019d 0x1db238bc3f30781 0x7ec17744c7898e 0x11b43c684b08edb) (w 0x70a3c6c6e308ce 0x11f43c6870f034e 0x15341f9860d07ba 0x100c3028299074a)) (q (w 0x33430884c1091a 0x1d5c2ca478d8bfe 0x1b42d4860f021a 0x1c7406286fa8eaf) (w 0x181c26f860903f6 0xa643ab878d0696 0x100c308860d0c0a 0x123406683dd07e6)))))))) (q (q (q (q (q (q (q (w 0x31603685a90982 0x137e309819f0bfd 0x31603685a9018a 0xda60dc83690d79) (w 0x183c3b981750f49 0x10d40bc844c8f1b 0x184425f87a50382 0x14ec22a841d07ba)) (q (w 0x1af41a083a70aa6 0x183c246878d0f06 0x31430a84bf0eae 0x31603685a909be) (w 0x70c25a81710e89 0x65c0df444d838e 0x154e26084b288ab 0x16a426f80dd0189))) (q (q (w 0xc4c38f40c580da 0x1aac371872e81bb 0x1cbe292822a89bf 0x184c06285070c15) (w 0x1b42d485ff033e 0x1aac0c982ec8eaf 0xec3994783890a 0x14940e381970b2a)) (q (w 0xfcc30681fb0f06 0x1774308848d07ba 0xc2c3028609058a 0x181c3078757063e) (w 0x31430584d50e6e 0x16a42ff819f0c26 0x1ac4251406d80da 0x3161a7841f0e1a)))) (q (q (q (w 0x8616f802105c1 0x6ce1a5847b0365 0x135625a817701fd 0x145a2cac1070e25) (w 0x17760e681cf07d2 0x482114c6d30451 0x6e4254460582c2 0xe2c25a4607897e)) (q (w 0x10fc1cc84b48c13 0x10bc0db84a68c1b 0x45e28281168c27 0x141617c828305f5) (w 0x1b02358c30505f1 0x15c06746d3863a 0x1cde26087948e27 0x145a3abc4350799))) (q (q (w 0x6ca28bc1cd039e 0x123235fc6510d7e 0xc0c31c478387ba 0x17741f4852c8f1b) (w 0xee61c583b88a5b 0x122a2eec1670865 0x8a60e681cf0452 0x1e7e13e827f0969)) (q (w 0x72a3d1c1e9046d 0x101424847b38152 0x1f1e151845c8f8b 0x81c15183ff0f45) (w 0x1f2618382f88f47 0x1f2e02380510395 0xb4a3e6c37b074d 0x1802372c34b0dca))))) (q (q (q (q (w 0xfbc31f87cf824e 0x1f2c30047d187c6 0x9023e5c617033a 0x1f2c06b47d3856a) (w 0x1f5602480d68f97 0x1f5e3e584910c99 0x14943ecc6e307a1 0x166414e82270fb7)) (q (w 0x121406b80350082 0x18bc0e981cd039e 0x89e3dd82fa8083 0x72c11380410c6d) (w 0x18fc1ee82e30152 0x145c283863a8083 0xb62113c53d0a56 0x7340e882270ef2))) (q (q (w 0x123c25c865108f6 0x1eec10b42278c5e 0xa7617d82f90506 0x192402082270c65) (w 0xf741fe856b0806 0x11dc24540418fae 0x1043e5864c8a0f 0x122c3ec85728083)) (q (w 0x16660ce86168a7b 0xd406b47798c02 0xf1c0b085128f77 0x121431f83f30e2e) (w 0x10432183110c6e 0x1f5e32185128f97 0x1f5c1e3811b0ef1 0x1f2c32684810c7e)))) (q (q (q (w 0x1f641fb87788fb3 0x1f2c32684810c7e 0x1de609387788f97 0x1c5c3eb8161078d) (w 0x5863bc864d07e6 0xb6438bc08d019d 0x15d401a87798d96 0x7340e8848b0452)) (q (w 0x14f2114c63308ee 0x74c0e7861708f2 0xdd43b3453d87c6 0x1b8c17683cd0ecf) (w 0x73c24585730d56 0x1f5e23b81d303a2 0x12cc25b84530781 0x7440e782ed06ea))) (q (q (w 0x114c3bc854488a7 0xf94324860100ba 0x11dc3eb83dd07be 0xc3c18d86370c66) (w 0x7340e8853d0c5e 0x58431f87cb0082 0x1f5e26986488ef3 0x114a3c1c78307c2)) (q (w 0x114e1fe84c70d7e 0x114c32487db0a2d 0x18dc31786330f06 0xc44192831d0c76) (w 0x18fc3bc864d0646 0x73c02087cb02c2 0x10f425b404183a6 0x123a229c37502c3)))))) (q (q (q (q (q (w 0x4dc245448f863a 0x14b6241852c826f 0x34c06b802d0f65 0x18dc23a852c8d7f) (w 0xc5c183864d0c76 0x7a431786bf063a 0xff4391452d8082 0x114c35582ec8ef3)) (q (w 0x14f4245863f0ae6 0x73c18386370906 0x1040f4862f03a2 0x19243bc864d08ea) (w 0x19343e886bf0a5a 0x18bc29686490ef2 0x180a229c04103d2 0x114e22986510c86))) (q (q (w 0x12441fe82270c91 0x1922113c4530c66 0x6cc28b8651098e 0x89c191863b098f) (w 0x114c31987110db2 0x1214257452d8c5e 0x12e424683f30c7e 0x149c36581b30ca2)) (q (w 0x74406686490a2e 0x18bc229863303a6 0x89a0d9c52d0ac6 0x6cc113c63b0646) (w 0x114c26386328367 0x151c365852b044e 0x6ce31781b30a8a 0x18dc188856b0539)))) (q (q (q (w 0xc9439541b38366 0x12420d9c1b3044f 0x1f5a14ec1b307ba 0x1234093860107da) (w 0xc9431787830c7e 0x6ce0d983dd053a 0x18bc3e884530451 0x1932114c1b30c9a)) (q (w 0xa763e781b30b32 0x33c29e82350c5d 0x1934240804101a6 0x141c31942358366) (w 0x23411a431188a6 0xc442ba86cb05b2 0x11dc0e681d107ca 0x193424084530c66))) (q (q (w 0x4940e542358366 0x1204114804103d6 0x8d430081b30c9a 0x35a020c29d0c7e) (w 0x17406b41b3861e 0x8d605285368453 0x86214ec17f09f1 0x8dc1208285005e)) (q (w 0x1484081870a8623 0x8c0904323869a 0x24c05084e08047 0x12461a584e488a7) (w 0x16f400280070b01 0xf8c1f4868a895f 0xa6c08383a88973 0x34c02c8326898f))))) (q (q (q (q (w 0x10c41e444e5819e 0x111a0f8c1f109f3 0x17a20bbc177051a 0x100c2f74507880a) (w 0x149e1f985f68a2f 0x44c24281fb07a1 0x14b2293c5270a5b 0x1c28f4137826e)) (q (w 0x1014246453d800a 0x15ae1a586b48ac7 0x29c0cc81af0b8d 0x17ac23e8111011a) (w 0x17bc18d86f28b33 0x18062f885110b32 0x4da317c047019d 0x49c2fb413787c6))) (q (q (w 0x11f40ce85e9026e 0xc7406946338bd6 0x14442cc86330bf6 0x1ab2288c6010be2) (w 0x66c2f48599880a 0x67c2fd46018bd6 0x18062f586010c67 0x1f32288c5110b4e)) (q (w 0x10fc3e34637820a 0x18ee1ee86ac887f 0x53c0288119028d 0x494091829d0a3e) (w 0x17a42d3851f8bf2 0xf7431fc19d033e 0x11f424546438bd6 0x190c28885750bd6)))) (q (q (q (w 0x100c29385ee8c87 0x17ec288855f0e46 0x17ea293c5f10c86 0x17a2324c6430d5a) (w 0x14b42fb83f90336 0x192428b83f98bd6 0x14442af85270b4e 0x17ea288c6430bf6)) (q (w 0x144628886430c76 0x15d424583dd0a3d 0x17ac0ce85e908fa 0x33c0a0851e8a2f) (w 0x17d41a582d7011a 0x1b2c3ba85c70f5a 0xb1423e85f90a2e 0x17ac0ce85e90a22))) (q (q (w 0x27c1aa84e68283 0x17ac23e8111035e 0x171c2fc87588a2f 0x5042fd84c10a2e) (w 0x10143a841418a22 0x66c2f483ad0652 0x169c16782e90bd6 0x100c35643298436)) (q (w 0x14440a083290bde 0x17ac0a085a70c66 0x17e414e86ee8283 0xeb614e81c88653) (w 0xd8c16b809f0b8d 0xd8e2f5847f0682 0x17f42fc876f0951 0xb141b184cf0282))))))) (q (q (q (q (q (q (w 0x17a21b1c1410bfa 0xca62f5819d0652 0x33a254c3210e4d 0x174193451180ba) (w 0x17a2293c0d3019e 0xd24320452d833a 0x171c25f83288abf 0x17f41b185f50a42)) (q (w 0x17ec2f582c50282 0x17a42fc83ac86c7 0x6621d6c5eb033a 0xeb42e381a7013e) (w 0x150427584bf0652 0x17f408885fb06c6 0xca62f5847f0282 0xc7c2d383f90bdd))) (q (q (w 0x1b6429085f50992 0x66428785150dc6 0x69c0dc85c7013e 0x17ac23f82c50222) (w 0x141a088c3dd0d82 0xd8e2f5831f8336 0xca424681110385 0xca426581410bfa)) (q (w 0x17f2088c1410bfa 0x17c2194c1410db6 0x5042fe81110da6 0xeb418f85a6875b) (w 0x1dca18fc3290bd6 0xd6c16f43298882 0x9ec10c8007075b 0x7a4203823d0482)))) (q (q (q (w 0x4dc2f7831b00ba 0x17c417485f90796 0x11e40a085fd0222 0x67c2d3819d0bd2) (w 0xfe62f5831f0bf6 0x4dc2f7831b0c71 0x17c409385f707f2 0x11e40a085fd0222)) (q (w 0x67c2d3819d0bd2 0x4462f5831f0bf6 0x44c1e784350f49 0x12143a185f68227) (w 0x44424185fb0982 0x4443ca85f28223 0xd8c2d341378982 0x14f209bc6ad026e))) (q (q (w 0x18fc2fd41418bf2 0x17a218fc5eb026e 0x17ec2f5819d024e 0xc3c3614363826e) (w 0x132623c848a87f3 0xf7408986e30ae6 0x4dc2fd8481063e 0x44e1b185f70bd6)) (q (w 0x71a18fc1b90959 0x17e40ce85e9053a 0xd8e09b85fb0bd6 0x48c09f8745037d) (w 0x6742f485f90a3e 0x44c2fe85170b8e 0x4442f983070be2 0x4dc2fd819f0b4e))))) (q (q (q (q (w 0x12fc2fe41138bd6 0x2a42e385f10a2e 0x91c02880d5014a 0xe341c98141024a) (w 0x17cc30085a705f2 0x14b408983630222 0x3562f581370bf6 0x95a020c0410b59)) (q (w 0x9c42ee411183a6 0x4de25f86128227 0xc7a09fc3030e3d 0x67c0204141899a) (w 0xc7e18187a284af 0x108a045c0910115 0x120c3ce40918822 0x108e23a86f486c7))) (q (q (w 0x137a232c4650aed 0x11ec12e44ad890a 0x137e23a879084bb 0xb0616182450581) (w 0x972161c47706c5 0x3540ef425d86a6 0x120c242868c83bf 0x118c23486e086c7)) (q (w 0x2c4178446388e2 0x122c1b983aa88d3 0x141e00180ae86e7 0xe0626e85490701) (w 0x35426d84f70145 0x137618b80d88147 0x12da27bc10b0b3d 0x142c7450f888a)))) (q (q (q (w 0x24228ac59d000e 0x246225844f02a6 0xbc20a9c02f05f9 0x1b2178c0b306fa) (w 0x8a619081350452 0x226dc0d509b5 0x354164400181aa 0x138606a84e08593)) (q (w 0x52216dc0d505b5 0x354285414981aa 0x35606a84528a17 0x114e2e083070cf5) (w 0x114c182831d0b69 0x145e202806c88a7 0x1a6a28fc0a50c9d 0x136c277452d8532))) (q (q (w 0x1c2c1403f807e 0x90a26dc681000a 0xa6427144ef89c2 0xca619487a48a7b) (w 0x3422a4c77b00d9 0x19403f40d182a6 0x2ea2bbc04b032e 0x22405140018002)) (q (w 0xde41bb85328147 0x1676091814e8177 0x169e348818f0c1d 0x14ca2d6c19d0c1d) (w 0x67434a41118222 0xf7c1f285a68b8f 0x177608683728b4f 0x8e1e080230785)))))) (q (q (q (q (q (w 0x130434a819d0c4d 0x106c25845e98c1e 0x17be210850a8bd7 0x17a620d85e90961) (w 0x13722f8c4c10961 0x1740d945f38152 0x178c08387a90cba 0x106c25b8375072e)) (q (w 0x17d605380ce8bc7 0xd2c070866b027a 0xdd41cd83a501f2 0x15f403a8555096e) (w 0x11d424085e30916 0xa7c20d85f10d2a 0x14542f584c509b6 0x4f6125825504a2))) (q (q (w 0x15f42aa85850751 0x4f4257810d0916 0x6f426284db053e 0x63428a84750bd6) (w 0x1a44125825504a2 0x169c24085e9031e 0x4f620d85f10d2a 0x106c09e87a50d31)) (q (w 0x6f60cf8626827b 0x892125c0a901b1 0xfcc344425183f6 0x1a2420d83d7027a) (w 0x49c2d64255827a 0x1a5409e86890c4e 0x294067413d84aa 0xe6e01880fe84ab)))) (q (q (q (w 0x58a1ebc13500d9 0x58e35586e303f6 0x85a16dc2db0acd 0x10e428545158066) (w 0x159e02e823c8873 0xdc220dc41b0be1 0x161616f82e3014e 0xb0a2d3c0a701a5)) (q (w 0x186205fc731017e 0x16b61d383a90686 0x2c605880b509c1 0x16f420d81bd0d29) (w 0x16f625f85ea837b 0xf3a2f1c4c50969 0x106c2e345e988da 0x147402882548837))) (q (q (w 0x6ec20d860f024a 0x5342de8627037e 0x28a09ec1bd027a 0x107c22840a38052) (w 0x5440a4414d84ba 0x1b20bdc45102f6 0x7dc12141bd8342 0x7740fb84ee84bb)) (q (w 0x147630385ca8837 0x12ac21786f7029d 0xd3431685cb0372 0x4d431083410696) (w 0x8da255c2c3027a 0x16f619082b507fe 0x22e3c19d0c41 0x10426c809d0206))))) (q (q (q (q (w 0x10f41ed409d8112 0x7ec08843db87e2 0xd14299411183ee 0xffc1e244d986a6) (w 0x4d431045eb884a 0x13141dc45f7833a 0xd3428e862c8773 0x17dc28ec3410696)) (q (w 0x5405145f9833a 0x1b2c35582d305da 0x122c39885750ae6 0x104162848308ee) (w 0xbb4014809c8147 0x15cc2be86ab0aaa 0x120c23b848b0e62 0x17e4014c0a3058a))) (q (q (w 0x17dc0de819d0956 0x76c0fe841a813b 0x3fc14684b68147 0xbcc05c80d483fb) (w 0xb140ed80a30486 0x984228428d8126 0x176a20dc6190486 0x12ae09e86870f5a)) (q (w 0xdd42fcc63d0c59 0xf022fdc19d013a 0x10bc09043f187e2 0x53e09e814e885f) (w 0x144a134c13d04d1 0x4f437f4513827a 0x180609e87448bfb 0x12307c13d0ee5)))) (q (q (q (w 0x4f40cb4005827a 0x1e09e8006832f 0x180a0c5c13d0315 0x4f43a94603827a) (w 0x115609e84548c27 0x1eb2226c13d0899 0x4f414e4627827a 0x15de09e8576853b)) (q (w 0x1672194c13d0651 0x42c1d5413d827a 0x4cc24c85fa8b3b 0x6960d286968c67) (w 0x70c31cc4c30c51 0x128c073817b034e 0x67412c82610756 0x15542ba86af05a2))) (q (q (w 0x122c2bd853b0afa 0x16aa0bdc48308ee 0x138c10d832701a6 0x15d435781a502f6) (w 0xb4400a85fb0916 0x11dc24382e9059e 0x6f4020819d0906 0xde41ce808d0c66)) (q (w 0x276099809d06ee 0x17ec0bdc4770dc9 0x4cc24182c5013a 0x1040448000813b) (w 0x22604e85f68003 0x171c04ec34b0585 0x22609983d70112 0x161a0d2c4c50899))))))))) (q (q (q (q (q (q (q (q (w 0x2242fd4259800a 0x6f42d440898266 0x130c34141bd8112 0x131425942d1898a) (w 0x18822e3c5b7089b 0xb0c04d8097034a 0x5fc30045c78b8e 0x13142fbc1c70386)) (q (w 0x17420587d28bf7 0xdcc2af853c8c67 0x122c2be8555039a 0x39c0a4453d88ee) (w 0x128c225815102d6 0x734271816f029a 0x28c11540e7802a 0x23e0e6808f018e))) (q (q (w 0x12d40e284410c01 0x6fa063c4c3031e 0x9842f74149853a 0x127c2518169092e) (w 0x6f20b5c1a70c02 0x31c2df816b0292 0x122c2d185750d5e 0x170c2d5817b013e)) (q (w 0x120c23b82c50082 0x23c073416b837a 0x31c314853d0746 0x1b2c35787110a76) (w 0x122c2ba857d0af6 0x26404d862d02f6 0xde41bb816b012e 0xdd42418477058a)))) (q (q (q (w 0x5e40e4408f837a 0x23c1ba85c6818f 0x5ae0038258811f 0x100408d84290785) (w 0x23e04782c2838b 0x28c08780370455 0x106c271850301aa 0x27c00a8041029a)) (q (w 0x22403640378126 0x35619380d28147 0x984271814d8436 0x1abc0a481a70946) (w 0xddc0bd848b0aea 0xba4167839d06f2 0x120c23b8487058a 0x5ee34e80bd0082))) (q (q (w 0x2840bd82d10965 0x5ee04683750c52 0x5ec0e4c4c30dd1 0x39a0bdc08f0146) (w 0x234167862d029a 0x5360bc81be81cf 0x142c281817d021d 0x54424b82610486)) (q (w 0x10401b849f0946 0x14ec2be87110d5e 0xb4c00a853d0af6 0xb1424585750d96) (w 0xde04f848308ee 0x176c087c1b50279 0x2f40a481a7006e 0x14f41d180e7013e))))) (q (q (q (q (w 0x1abc29d82d3002a 0x122c2ba857b0d96 0xe741bd837906ee 0x11dc24382c505d2) (w 0x5ec04780a30906 0xdd42268620802b 0xc9c0d286d4806f 0x33c01a805d0456)) (q (w 0xe0413c827701a6 0x127c251833504c2 0x1b2c357871105a6 0xb3c24585750afa) (w 0x104241848705d2 0xdd40a481a7017a 0x176a073c2c508ee 0xdd40738687034a))) (q (q (w 0x5bc0ca84a281cf 0x1abc35582d3051a 0x122c2ba85730d96 0x2842418477058a) (w 0x39c255837d06fe 0xdc04f80bd0082 0x28c046817b002a 0x3fa00ac2c3011e)) (q (w 0xde31787130f86 0x71a00ac15f0029 0x39e25f808f853a 0xb3c293808d0585) (w 0x51a0a8c48705d2 0xfdc1e3417b8236 0xc8402e823e82fb 0x6961908632832b)))) (q (q (q (w 0x25c2d1809f0b55 0x8fe26a814e812f 0xdd412cc34b0bf1 0x17ec2ff4261802a) (w 0x172c13086210112 0x12ca13bc01506aa 0x188413b862d097a 0x16da130c37504c2)) (q (w 0xd2c1308277833e 0x14443054279802a 0x160a06ac2e901aa 0x49406a828d814a) (w 0x182c13c8487059e 0xd2c1aa85d30112 0x10d404840d5802a 0x12cc25d84b70b7e))) (q (q (w 0xde41ba819f0b86 0x122c2bd853b04ae 0xe7c1a4848308ee 0x9dc13080150666) (w 0x179a048c0d504c2 0xde3018615006e 0x180c30a81250a95 0x176a01bc037014a)) (q (w 0x22401b85c901ce 0x2441bd8015069a 0x1a1a00ac37501aa 0x5606a801502be) (w 0x113201bc6270b91 0x1e2200ac01506ea 0x24624184770a36 0x27404880bf0051)))))) (q (q (q (q (q (w 0x6f4073862c8053 0xa600a851d0052 0x24609e818502c9 0x2760de809d012e) (w 0x2740cf80e70b85 0x2014c029037a 0xe740a840018142 0x180c30a409d8146)) (q (w 0x39c04885da814b 0xd2c1a68089014a 0x22014c029013a 0x5ea048c005000e) (w 0x1314047409d830e 0xa40518621017f 0x356132823a8147 0x39e15a840b08b9))) (q (q (w 0x54601482770145 0x57e2e9828d0a4d 0x7020b2c09f0aad 0x59434384bf036e) (w 0x4f4092818502be 0x182c24382e9059e 0x28c01481510112 0x5460c281c68053)) (q (w 0x57e01480bf0379 0x17520b2c5fb0b9d 0x1ae40fd81270c4e 0xb1401b84a902ca) (w 0x54044848308ee 0x57c051809f011a 0x13140a840158052 0x22405f80368147)))) (q (q (q (w 0x5600a80290aae 0x5404480bf0149 0x135c30940158052 0xde0cf85808053) (w 0x15d2044c25b0449 0x1054162841708e6 0x120c00a84770916 0xf140898024802b)) (q (w 0x5462b4844e814b 0x18aa0afc4cb011d 0x3f20b2c0150b32 0x46c38c418782ee) (w 0xa9c159859a837b 0x9861c8859a84b7 0x124a13cc0850b3d 0x4142a1428d89a2))) (q (q (w 0xb0e20f85ee853b 0x9a214ec37b0539 0x6560d28195056a 0x6961c183890b35) (w 0x862130c39904c1 0x9a611e824104f6 0x12da058c0b10485 0xf12168c0ff02ee)) (q (w 0xcce203811d03d6 0x1a1219ac4670e1d 0xd262608015098a 0x90a0a4c1a70291) (w 0x125420f86a30a32 0x127c251868d0346 0x1a6c3268149024e 0x1b642c585390d56))))) (q (q (q (q (w 0x4cc293808d05ae 0xb3c174839d0b82 0x11fc162869f0696 0x5941a484c30347) (w 0x1e3c346437d802a 0x1a7c0a48127093e 0x1b8c35283750293 0xb5c36c858b0a72)) (q (w 0xd2c23f82c50136 0x5941a4837d0d3e 0x30c3c4437f802a 0x1b8c1bf814906ea) (w 0x153c36c858b0a72 0xb1404d82d70d96 0xdf434f834b08fe 0x30e00a81650692))) (q (q (w 0x30e061812706c5 0x52614c87250d41 0xd26086829f0755 0x6ea061c4c10185) (w 0x28e2fb81c30146 0xdf616b86cd0749 0x1ba40d180a30d09 0x68e00a80c302ca)) (q (w 0x28a1bfc0c30dd1 0x6340e340a38186 0x153c1a4859f0703 0x1a141a582d70d96) (w 0x26c1bf869b0146 0x59423f82c50346 0x28e00a869f0186 0x28e05180c30ac5)))) (q (q (q (w 0x30e102820109dd 0x540b2c4990d8d 0x6340df40a38146 0x28e051808e8347) (w 0xdfe22585690751 0x70c1cfc74b0c1d 0x12c414484b2882f 0x105e26584168837)) (q (w 0x71a214c19b00d9 0x5d42234441832e 0x9bc19c859a88bb 0x111430784a70d7a) (w 0x11ce25987a50836 0x193a249c1b70a25 0x124c0e144a7825e 0x12a602982548927))) (q (q (w 0x10be1e0842f078d 0x1a3424c86c708e5 0x6740364417882e 0x105e20b808f08e7) (w 0x12ae31483eb0bfd 0x105e20b84930c45 0x105a0dec1bd0a25 0x5c42234417897e)) (q (w 0xf2c0e0841b0f4a 0x126436384170eb6 0x23c3ad861082e3 0x541f283df0c96) (w 0x5c620b849902e2 0x124e0b2839f873e 0x133430881230c1d 0x541f283df073e))))))) (q (q (q (q (q (q (w 0x5c620b81710926 0xe7e00280070a69 0x183c20bc12300d9 0x37c035859a8927) (w 0xf0a035c0f101e6 0x12c2011c02302ae 0xdac25240f1888e 0x106c0784157885a)) (q (w 0xdae21b843881e3 0x1d1a11ac0a70469 0x7441644439898a 0xb2616582f083a3) (w 0x1e9a0e6c1cd03bd 0x26c00041df88ea 0x65619081948003 0x58a165c47b0921))) (q (q (w 0x74c0884163890a 0x74e20882c28223 0xdaa061c1cf0185 0x105408841cf8826) (w 0xa76059829c8223 0x75a161c2db0875 0x17437342db8422 0x17404e813c85e3)) (q (w 0x18a41ef8622813b 0x197c1ef865a8643 0x5460a883a886d7 0x10462a483f30db5) (w 0x1be220ac07301fd 0x121c2a4443b87ea 0x12f608e871a8923 0x6f620883f70379)))) (q (q (q (w 0x7cc0f6800703a9 0x133608285de8823 0x13461ad836502d5 0x1982040c06f0101) (w 0xb9201dc59f0076 0x10b42088005015a 0xdae25c836a89ab 0x12e60f4831b05bd)) (q (w 0x156a125c0530495 0x440f044e38152 0x2ea0f0c22b044a 0x8ea277c1e10a12) (w 0x7d4281c40703d2 0x7a416d823c8a17 0xb6e25e831b00ba 0x14462dc83df0b7d))) (q (q (w 0x146631183e30c35 0x146e120802f046d 0x147615182ad0009 0x2d605a820505dd) (w 0x362166c2cd08d1 0x138c06940d98a1a 0xa16142844688d3 0x10a2271c12708e5)) (q (w 0xc343b2450d8b32 0xa1e14380fe8a4f 0x19ea29ec19f0b65 0x12ca2a1c5b5033e) (w 0x23c1eb43838706 0x1c10b408f899e 0x11e430e44cf84f6 0x1184251455788ee))))) (q (q (q (q (w 0xd7419f44618942 0x9461f08250867f 0x12862cb80590c35 0x1bea2afc03307b5) (w 0x12540e945698536 0xd440d5849f03a7 0x74e24b81d28b33 0x154c2f8828908b9)) (q (w 0x70a2a9c0cd00f6 0x7420c45c78c02 0xb6c3ea82688b93 0x9a602e840703d2) (w 0xb6e1c9838d02d5 0xff41e386050781 0x7ec14c871c87fb 0x17be18683ba8b9f))) (q (q (w 0xbea044c25f0111 0x17c618387c90f56 0xbfa2fbc1af0011 0x9ec10b45f9842e) (w 0x119623282d68c0b 0x17be26283870bdd 0x183e0ed841f0d4d 0x12dc1eac3d505fd)) (q (w 0x18be1b082e68c23 0x1192319c3870e81 0xc5c01b446588ee 0xbfa31fc4c5077a) (w 0xd1424f4641872e 0x190e20f849c868b 0x193a324c1d705f5 0x132c2fe464b833e)))) (q (q (q (w 0x1802265c563080a 0x10cc1e4456380e2 0x194618082de8867 0x161a264c4c90b0d) (w 0x138e240857109c6 0xa642a5834b0749 0x111c29a85370f4a 0xbec093830f060e)) (q (w 0x75c22484730246 0x9341c384db06ea 0x111e2c38253048e 0x14c41cf830f0acd) (w 0x13241ee83eb07d2 0x138c22385510dbe 0x91c12681d703aa 0x1cdc2cd444784a6))) (q (q (w 0x91c129824d088e 0x161a223c1d705fe 0x10a42c344c9833e 0x1124264859b0996) (w 0x91c129824d03aa 0x111e22384cb8b02 0x112424c84030bf9 0x10ba271c1d5048e)) (q (w 0x754271854b0806 0x67432744038266 0x934129839f0806 0x180c2fe4403848e) (w 0xe7c0ea8449080e 0x14c4123824d04a6 0x16c15f439f8806 0x161a15fc237047a)))))) (q (q (q (q (q (w 0x10142fe439f873e 0x48609084328807 0x1014090814b0261 0xf2c0ea84490bfa) (w 0x934223867702e2 0x17f2090c253048e 0x1124090857107e6 0x111c33b817103aa)) (q (w 0x4861298247049a 0x75422484990805 0x57c2a543f3848e 0x1304247415f87e6) (w 0x16121f9c19b095e 0xfcc2984403863a 0x161c090853702be 0x4861298247049a))) (q (q (w 0x24418b823505cd 0xd041a1834709b6 0xd842fb858682bf 0xe921a3c31705be) (w 0x136c1f9c29906ee 0x12540af849f068e 0x5429b847503aa 0x15542ba86af07d2)) (q (w 0x180c2a581df0afa 0x93422386770906 0x4843278253048e 0x13b20afc4cb073e) (w 0x14240f082eb0222 0x12741d2841f0176 0x5423a81cb0a46 0x15d4357857307d2)))) (q (q (q (w 0x77c2be85550e22 0x19dc24186030a96 0x94c123824d088e 0xa640af81210c9e) (w 0x8d41724111873e 0x4441a083510122 0xfa400a853703aa 0x111c33b86030a96)) (q (w 0x193c1298247049a 0x246265839f0242 0x24426d831705bd 0xfa400a85370996) (w 0x19dc090864f073e 0x94c123824d088e 0x17dc24f411183aa 0x161c088834106c2))) (q (q (w 0x14dc23a809109b6 0x15d435783e9002a 0x120c301854b03be 0x91c12684470cee) (w 0xe7c090864f04a6 0xb9426e83708123 0x664239808d028a 0x10742fe83c9022a)) (q (w 0x112400481af08c2 0x5429b847503aa 0x1abc2bf84eb07d2 0x180c2a581df0aea) (w 0x93422386770906 0x4843278253048e 0x15c2088c4cb073e 0x7840fd847307ee))))) (q (q (q (q (w 0x107c05d85fd0a12 0x72c291844908c2 0x1abc1f4801503aa 0xa641d287110aea) (w 0x152c0ef857d0aaa 0x48432784830c06 0x91c12684470cee 0x114205dc39f04a6)) (q (w 0x2ec0d3849b029a 0x15ec29d83e90532 0x2441cf848303be 0x48432786030a96) (w 0x91c12684470cee 0xc5c317409184a6 0x44411a809109b6 0xfa400a853703aa))) (q (q (w 0x19dc090864f073e 0x94c123824d088e 0xb92048c5870996 0x5429b80910682) (w 0x484327839f07d2 0x91c12684470cee 0xaf205dc1d504a6 0x136c31f84c50702)) (q (w 0x29c004847306a2 0x2441a085870176 0x152c00a85370996 0x484327860307d2) (w 0x111c33b839f0436 0x1124129824d048e 0x5c423d869e8123 0xb4c38482508177)))) (q (q (q (w 0x1140404111858a 0x20623d84e6808b 0x1802090c34f0755 0xdec2e741458302) (w 0xd74002414d820a 0xcec071415f86ce 0x6c4210846081c7 0x6c600f81d68333)) (q (w 0x117a0e5c04707ad 0xdc20f0c4270802 0x1211ac245049e 0x5aa15ec6d7040e) (w 0xbae19c827d04c6 0x2b21a3c73b0961 0x9ac2e4434f8006 0x9ae08e83c3078e))) (q (q (w 0xe7a1b0c5530c55 0x186c06b85610092 0xe7e38283a48703 0x127a1e1c47b0696) (w 0x18040b484a303a6 0x62c0e041d3834e 0x70626987608317 0x5aa202c2990895)) (q (w 0x60c300443381be 0x70a0c1c1c70386 0x1eda0a2c1c7028a 0x1c0a223c3ff055a) (w 0x109c1f8444b88ce 0x12f42c343f18822 0xfbc2ff81298252 0x11461ee861b0a32)))))))) (q (q (q (q (q (q (q (w 0x191410682eb046d 0x8dc17582fc891f 0xccc22d814685fb 0x8c40b58253023a) (w 0xbf4107831f055a 0x161a118c1e9027e 0x83c118824100aa 0x17fc0f4813f05fa)) (q (w 0x123c311832107ca 0xf7422881e9027e 0x8c418184508463 0x5f40d085fe8463) (w 0xb8c054801f0b56 0x7e109858703e6 0x7e00f83070921 0x7e00f83f70251))) (q (q (w 0x4a628c82b50641 0xc5c30f80150c39 0xc1c17b417d861a 0x84e18782f88343) (w 0xbe417f822f065d 0xb5c162861f045f 0x1b2c23a848705d6 0xa3c1a083ab0a9e)) (q (w 0x180c31686210c3a 0x121c175822e85fb 0x186c37882be845f 0xb4c0fa821f03b2) (w 0x187c19582c505e6 0x152417e80c1045e 0x153c2a686cb0d56 0xbac1a0828f0756)))) (q (q (q (w 0x18b41ee8475090e 0xdb4127861d0c42 0x3062d5860304c6 0x6340df856301f9) (w 0x177c07ec4870a92 0x16ac0868597020a 0x98c1b6833b0182 0x188430182eb06de)) (q (w 0x49c2ff40c18912 0x87e30d851907de 0x8be09387af0955 0xc841f2809d0bfd) (w 0xf7410f822f0c46 0x1ba42ff409d8182 0x8be07d85de8183 0xfbc1f480c10c51))) (q (q (w 0x30604e83b30c36 0x304150838302d5 0x27604e83b304c6 0x1ebc1ee81e90bf9) (w 0x27410f860304c6 0x2743788320813b 0x3fc2ef409d85d6 0xa04150862108d6)) (q (w 0x98c1a0828f02d6 0x274301862d08ea 0x30617586450c3e 0xcec310846b045d) (w 0x191430f80c106ae 0x11d41758341051e 0x306301862d013a 0x152207ec33b01f9))))) (q (q (q (q (w 0x8be243821f824e 0x187c10682f7061e 0xbac060861d002a 0x7c1b640c1813a) (w 0x98c15c824f041b 0xbe215fc0c10c06 0xbac15f82fd8762 0x5ac14080fe857f)) (q (w 0x187413182eb06ae 0x27415f861f002a 0x8d40e98454865f 0xcbc15c82c104ea) (w 0x120c24585750d5e 0xd0430b82bf0c3e 0x18a404e847504c6 0x74e06086030c5a))) (q (q (w 0x11ac127820d0c3d 0xd0414786210572 0x18b404e847504c6 0x74c2ef80c10c06) (w 0x74e09383d68183 0xbac0b040c18182 0xbac10940c18182 0x61e0c384b682c3)) (q (w 0x177c152816b0676 0xdcc1a481050b2e 0x98c1758341051e 0x15f42aa81610b56) (w 0x11d404e86290916 0x188c24086030c5a 0x31c227420d8182 0x69c24e841f039e)))) (q (q (q (w 0x66416b846508de 0x18742e580970356 0x5ac198835706b2 0x83431083b30542) (w 0x15ec36586af0a76 0x185c314848b0aea 0x11d41318341051e 0x120404e86030c5a)) (q (w 0x31e0b080c10c46 0xad42cb85dd0c41 0x5842d580c7056e 0x18b423a8341051e) (w 0x188c240809d0c06 0x3f40b540c78182 0x172c2cb85df0552 0x2f4084810d020a))) (q (q (w 0x12041b9826305d6 0x11d404e80c10c46 0xd0414786030c5a 0x5860c887be81fb) (w 0x93c13d81a106d9 0x3f42d581610576 0x180c13182eb073a 0x141c06840fd818e)) (q (w 0x188417582fc81a3 0x25c23140fd81fa 0x7d430283cd01a2 0x6640e7878b0902) (w 0x18742e5860f0356 0x185c198835706b2 0x27423a82eb0682 0x1b8c2ba86af0d96)))))) (q (q (q (q (q (w 0x3f431481df0ae6 0x188c24080c70c36 0x346301862d0182 0x3440b584cf05e9) (w 0x34606080c704c6 0xbac068878705ed 0x34606380fd04c6 0x3441d8878705fd)) (q (w 0x98c17580c701fa 0x11ac16885de818f 0x18b422484750682 0xd5c3cf816a81a3) (w 0xa3c06886210766 0x304301826305d6 0x31c30f80150c3a 0x115c0e3409d813a))) (q (q (w 0x27431484c3096a 0x188204ec36105d6 0x108c23240c181ba 0x346225854e818f) (w 0x3f61c7839502d5 0x18a0d0c4bf0835 0x2741db4063809a 0x744169409d8776)) (q (w 0xe5c2b240998132 0x41408685df0b2e 0xd2c162829c8357 0x186c181870083eb) (w 0x84e054873e841b 0x84c17d802f0b0d 0x131404e402f860e 0xbc06b4213870e)))) (q (q (q (w 0x121c1b0402f860e 0x9ee055858684eb 0x85a14ec35f02d5 0xa1e0928127050e) (w 0x3fc07d80730865 0x4242ef85cb054b 0x18040df42a9820a 0x1fc00e82e4856f)) (q (w 0x3cc30080710b0e 0xc04109407f84f6 0x6ac0cb807e8427 0x84c31081050bbe) (w 0xaa203fc02f0b56 0x177c1cb807f00d2 0x16ac1098621020a 0x165c08485cb005e))) (q (q (w 0x16ac1098621021a 0xe3426a407f805e 0x12fc25284b30836 0xd0401783510c5a) (w 0x7cc17241ab8b96 0xaee13d85870553 0xaee15d803305fd 0x21c015827b01dd)) (q (w 0x165c03481910106 0x15541d48799051e 0x122c3d4857d0c52 0xda431684750b56) (w 0x8bc31140ef86c2 0xb6c1c680ef0902 0x84c3108375072e 0xd84017823100fe))))) (q (q (q (q (w 0x78c13d82e681df 0x3bc30d820d0606 0x18840d582bb05b6 0x79a077c3410426) (w 0x12ec25941ab8976 0x8361ab829c83cf 0x112109c45305c1 0x1d341764045855e)) (q (w 0x1e12117c6e30d56 0x156a10ac2150506 0x40c39c40918122 0xa0e20883c084f7) (w 0x187a0bec17d0c55 0xa7630e862b002a 0xaee33781710cf5 0x90215fc31b0495))) (q (q (w 0xb52156c1e3055a 0x17ec2e540998132 0x23c31683550583 0xb4e14c862107ae) (w 0xb860ef808f0c59 0xa5410e82d30131 0x7fc2d584770c4a 0xd4c0e8409983f2)) (q (w 0xe406482d905aa 0x1c442ba86cb045a 0x1cd416040c98afa 0x8762ba86cb0c42) (w 0x74410e85fb012d 0x26406481db03ba 0x11dc31281ff03f2 0xb842ba86cb07d2)))) (q (q (q (w 0x16ac047862d0902 0x12da04cc62107ae 0x166a064c46d0eae 0x2ea0e8c35706be) (w 0x130c30640bb88ee 0x65626b819483f3 0x5f20ffc3930f71 0xe640fe417d8aba)) (q (w 0x87618d826883fb 0x9a633183e30d1d 0x4f409381c506d5 0xf1414484af03ca) (w 0x118420e84b10966 0x1b64040858b022a 0x168c39a8355035e 0x13142fd8383012e))) (q (q (w 0xb140b885c30b56 0x25e1eb801507ba 0x63c21f81e102d5 0xf7428c83210252) (w 0x13141c18127098a 0xf5c00a8097033e 0xa4093836a812f 0x5404b822907ae)) (q (w 0x18541f5869c812f 0x1a741ef868e8253 0x8a60028090838b 0xa2630d83ef0bfd) (w 0xa561fa81eb078d 0x16e2022c0690089 0x97c32142c1833e 0x41c1bd875e85a7))))))) (q (q (q (q (q (q (w 0x37216cc483053e 0x67c31642e186ae 0xbc40e242eb8d3e 0x46c1ee812704d2) (w 0x170c34f8015027a 0x1ebc347413d85d6 0x4f430a812907ca 0x61a094c69f002a)) (q (w 0x65c1a340df81be 0x33409484c1038e 0xe44259413d8252 0x28c31d8128830f) (w 0xf02051c13d0d2e 0x1f5206ac1e501aa 0x18640904129861e 0x16b41bc83770486))) (q (q (w 0x165c1cb82a48243 0x1fc08685df06ce 0x1fe01785ab020a 0xdd41cb84cd074d) (w 0x42403f85ca827b 0x165a03fc02f0b56 0x1c3414d862902c2 0x3bc03f81618756)) (q (w 0x1fc323861a80ff 0xbc2d580ef027a 0x7c240862280ff 0x1fc2a886df0916) (w 0x7e1b0823108ea 0xe3426884d50949 0xda4017863d0836 0x7e00f862d097e)))) (q (q (q (w 0xbe14f81070755 0x15541d28767089d 0x1fe2bd853b0afa 0x3be30d84a10365) (w 0x188c19084810915 0x6ce0b18572827b 0x71623a84850f42 0x7ec37183e30ea9)) (q (w 0x11d424087a10ae6 0xdd425b86030c5a 0x12043d08573045e 0x18b423a81fb07c6) (w 0x7bc17342318c06 0x90e237870283df 0x7de14881f70df5 0xe0a134c12f0b0d))) (q (q (w 0x13e40b54291898a 0x9d410f42a58822 0xf0413785fc843f 0xa7418d81e905be) (w 0x9d431586030956 0x87c09383f50f5e 0x157c10a83da84df 0x144c08f82a4842b)) (q (w 0x9bc144829d04d2 0xa9613a81270c56 0x12dc152833905c9 0x87c13480a903e6) (w 0x18ac1378289053a 0x172a152c275024e 0x1ea42cb81030e42 0xe242ef8621098e))))) (q (q (q (q (w 0xdd41cc827d0516 0x11d425b82750c56 0x18ac0ef857d0aaa 0x4bc152858704ea) (w 0x18b424182150c52 0x187c30d821f0c06 0x85613a862b04de 0xf24310841d0809)) (q (w 0x53c171811f02fa 0x14ec13480a903e6 0x10f431481df0af6 0xa7410a8435088a) (w 0x87c137861b0512 0x187c30184830c5a 0x77e09382750c56 0x85617f83d9096d))) (q (q (w 0x47c10a81f105b5 0x184a0efc1df0a26 0x77c13441f18986 0x11dc24087a083bf) (w 0x9a60378586843f 0x362137c3a302c5 0x41c08186bb0942 0xdec31b83a70b56)) (q (w 0x9f618d85a681b3 0x9f430d85190389 0xd2c1a8861d0b96 0x180c31681df0c46) (w 0x18e20e2c2750c56 0x18c2c342898532 0xc842ff818f024a 0xa2406c801507ca)))) (q (q (q (w 0x40c2cb85cb028a 0xe941d3828f020e 0x18ac0ef8623038a 0x142a031c37b04ea) (w 0x15cc2cb822f00b6 0x18a4190813d05b2 0x7d430e85490392 0x4141d4828f0902)) (q (w 0x188c05983bf0c36 0x16ac23a837b03be 0x18ac301862d00c6 0x7242ff406384ea) (w 0x4f424583e501b3 0x11d403185510dbe 0x188c24086030c5a 0x18e13a862b03be))) (q (q (w 0x188c1f280d90641 0x36613a862b03be 0xbc0e2c1f10c51 0xa2e301862c845f) (w 0x1554145834b045d 0x120406c848b0afa 0x155c30e81df0c46 0x18ac031861f003e)) (q (w 0x69c26f422f84ea 0x6340e481bf0642 0x9d431581df0c46 0x18741a5822f0b2e) (w 0xdd4031861f003e 0x18c30f83750466 0x3bc14481448467 0x41408185ab0b96)))))) (q (q (q (q (w 0x8bc2cb83a7074a 0x187c00f861d0696 0x122a077c23300c6 0x77c311848101b2) (w 0x18c30f801f0aae 0xa2a031c2750c56 0x18c2be855501de 0x7c12c861c80c7)) (q (w 0x188c118861e81b3 0x3be13a862b03be 0x1ea431681410c51 0x155c1ba80fd0696) (w 0x3bc00f80d90c3a 0x77c31184810b96 0x18c2ef82750c56 0x3641a8828a81b3))) (q (q (w 0x3be03e862881b3 0x15f42aa80d902c1 0xc4143813081b3 0x77c07f876905fe) (w 0x18c2ef80fd872e 0x9bc1d241058436 0xf8c2be85550ae6 0x187c06c81df0c46)) (q (w 0x50613a862b020a 0x89406482d309dd 0x5041ba83a301de 0x542f6862d08ea) (w 0x1894082861f0c06 0x15d435784810c2e 0x15f438885730dc6 0x9d431583e30436)))) (w 0x32606c81df0c46 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3136185199805092503558),(2,119860593524869),(3,119860593524871),(4,85770900635676),(10,66527433515093),(15,118211794968628),(16,120960776315013),(17,129757942784168),(20,1974497),(23,12987016787981905420305),(27,684620819498737717),(29,9150485859658302169097),(31,178283314408939000453610389508),(32,548888),(34,7564070381167729320071),(39,7969916788280344584325),(49,6509985823),(51,6494033123002691993736),(53,5030582337589516297595148469174392),(54,1376296),(58,13825605775),(61,2040039),(62,1974367),(63,113945427931267151809871920),(64,37782326446705681499455508),(68,12101532537847171063878),(69,124824616379946375282081811),(71,2072801),(72,16107225220),(75,123703179010133),(76,3083225875400515832251264507895860),(78,1153045214564909108),(81,138546787311701),(82,623994323909180582197724250245),(88,2150158273491163044391430960373764),(90,12618036868861837647879),(93,136347294294101),(95,1843369),(96,990909029499535412),(97,262474421489161483201370275844),(98,309520072839514945129158246432),(99,37783396443447943907213332),(100,1697910392007237684),(102,2040049),(104,13023964331421091987516),(106,1044947826982305928),(108,1697910390731997216),(110,123709823819977),(111,8855473105355368816797),(113,14832353435),(115,77380144857960215047700649),(120,140753596367022),(126,118210923061300),(135,12684959901),(136,2353039319605706712966174352154692),(137,138554573168781),(139,1787953244006555652),(144,8276094665860639745236720230613024),(148,118210990121095),(150,17181843601),(154,1843241),(155,2072749),(158,13873032533792110051380),(159,120960709206217),(162,17181155473),(164,279805582297442758076450619465),(166,279805582297411222429939998742),(167,1425580),(168,279807698175895012607363776544),(169,999917878961578119),(171,140754468577437),(175,995412629462950021),(177,15237479035876493942857),(178,17249050744),(181,119860593524788),(183,309519165997544756919897989124),(184,16979255381),(187,131957436235919),(189,1044931882184417416),(190,1013429223438483508),(193,17181843613),(195,17181663391),(197,17181843644),(201,2097247),(202,1085491218744680601),(203,1450129),(204,14020088508101261893661),(208,2072783),(209,12617851025),(210,1117016417612955768),(213,139104395894989),(216,109412481147014),(217,13909313462569406226505),(222,16980435096),(224,16712081624),(226,917556),(228,1974441),(229,123705326903431),(230,2804229396311381688324),(231,279808000370424893023302664236),(232,9150598491986426708088),(233,1892577),(234,13221544068),(235,13355761796),(239,1892404),(240,9445818447612454764713),(243,16980517086),(247,8117540287063461625989),(248,241),(250,37783285731455555479003161),(251,257520848090864494397089906696),(252,16174932127),(254,1695903),(255,118761685917903),(262,1013431426489106484),(265,8117526740524746850328),(266,15503966423),(267,1035941177416278150),(268,1035945575865442438),(270,963887431735910553),(271,1693419987257696329),(275,16711753881),(276,1080983771162443910),(282,1135030266232430748),(287,140752387932319),(289,15385147571205036466236),(291,13758414980),(293,972894630990520453),(294,13892632708),(296,99136086636478846428848196),(297,14697939076),(298,86321931550853),(299,8120721461),(301,9150598490336890331256),(302,1010191111911895880212456988738),(304,1117015316825890936),(308,716152064942571572),(309,1135039063063339141),(310,77380587624847383616520312),(314,2039860),(315,1008889887535661109),(316,74961075454353280875823120),(317,309521583664748079433361121309),(318,117111478526105),(321,1062977070039736526),(322,1080995317645107374),(326,1121528813937500376),(328,1843419),(330,127007083233413),(334,1117010369559986228),(340,120960574455941),(342,72846340893926240267346056),(347,11812585629),(349,1139547059529613432),(350,981902929958609095),(351,117111478493317),(352,1035911485299933237),(353,33551602663459632861003820),(356,12618104421206980812825),(357,15385147560759206117436),(358,12618104422856248205331),(360,131956832190623),(362,1531274456545656852),(368,123709756711113),(375,1540282755446259734),(392,591805464962424588981524570308),(399,1085485721992159433),(400,1080990362527146036),(401,29319919496391666742583325),(404,16980517053),(410,309520979644560129890420490272),(415,120410818732189),(418,114852565098911131306205244),(419,140753595859088),(420,12987016787981905371153),(423,85772108734599),(433,136354877857879),(436,16980287645),(437,1080990367828877417),(439,1135030266232471708),(446,287231409033736142291944996884),(447,279807698323500492044639010848),(448,972861639735443508),(461,14899470471),(463,309521886338924840862301683772),(470,1139531116745236676),(476,123709823778975),(481,37783433305411993446514748),(490,8818593128006563725446),(491,1843368),(504,8892371094902989766861),(505,106389641527147773230243913),(508,127008023060633),(510,1121528811521114244),(513,623997043697225916067610132633),(516,1153058409979486409),(520,119861063303365),(522,122059683520657),(523,1433640),(524,76171182140357687318487176),(532,11274723353),(533,936845489248256133),(535,1139538262228271236),(540,1843359),(541,127007888842916),(544,2097297),(547,1153054009516957872),(550,1843422),(553,977398225181523992),(554,1540241),(558,131957436235982),(560,1711436585126035516),(564,8855410050008353914992),(569,11275280437),(585,16980090920),(595,136354945073272),(596,110511455936645),(598,124825649627337670324174870),(599,981897982155882520),(604,120960574890137),(606,127557644394629),(611,12986944728737324982289),(612,73676138422297),(620,119688268305299409180672066),(621,1008926177124515936),(623,67099995219623083013537852),(624,1842008532686258180),(626,74961665921338909469606033),(628,114852565098911131373248581),(632,81304430810679363213336642),(633,3547409),(634,9150589481488167305336),(635,9150233644883486449693),(637,3547417),(638,2892061),(639,2352987313126665090386894138802188),(640,3547421),(641,7859249834636969582728),(642,14497276111),(643,116558702747783),(646,16710541337),(647,15503966383),(648,8855473066865884733464),(649,1892524),(650,126457663258823),(651,16712015912),(653,8560262142083443753095),(654,1085487370991116421),(655,9150292209824074612856),(656,12544222866021097578525),(659,15101255833),(660,257520848090887012944982867976),(661,3481929),(662,9150665990447714410569),(663,309520072655047512638869700640),(665,14610298737421724516418),(666,109960156446792),(667,116557226213460),(670,954846692007116853),(671,103669558433004410817028104),(673,1117010365533306933),(676,16644374680),(677,138547458769020),(681,249),(682,3514721),(688,14496768133),(692,257520848090801439051752808456),(693,102763306875732796166021140),(694,123709958095064),(695,117656737841238),(696,126452830863462),(699,779206857906569349),(700,257520848017045989606123896840),(704,83571877380120),(705,123154295980128),(708,14020088509750529646652),(711,79173830869008),(714,12987016787982039638033),(716,517249969260299925194123394567616422330397),(717,1117012568181407864),(718,12986944727638283100177),(723,118761551274137),(727,14496768135),(734,8892344063958369992857),(739,17181294749),(742,12618126954048994861078),(752,1004420928631373854),(753,15973753054),(756,13208422764408774393959),(757,1139543210366369956),(758,1035937871297044532),(759,123709488234649),(760,8486470664937689784454),(761,1013427024415490181),(762,117108525703304),(764,8486502191234996043910),(765,15100879005),(766,1135039063063625924),(768,12685000861),(769,253),(771,16980344989),(772,140753462108319),(776,1049460773398052998),(787,1843357),(792,136351321096208),(793,15101255893),(794,9150584947098120126584),(798,2072798),(800,14430027935),(803,122060220833993),(804,118761685303428),(805,1116966383725748249),(807,136348435513464),(808,1013430876867567812),(809,72846340826363998915141768),(812,977365238222061640),(848,12618036868861838114889),(849,12618036870511105556559),(850,292188911588520833979833827348),(852,123709823844560),(853,3383639),(854,2040040),(855,3416445),(856,136904097587413),(857,86321931624581),(859,977365239832674376),(866,36573474423088291454156820),(867,17247993976),(868,17181843687),(869,3416405),(871,139104396050628),(872,129755862565033),(876,3514709),(878,9297843613625530097688),(881,3383655),(885,15100797070),(886,703187724824897537175839735820),(889,118761551634580),(891,1540271),(892,127557644656804),(893,257520848090832965900962103304),(894,262470492258846274375257702404),(899,309521886338924839761984585760),(900,2793801),(902,12987016787981905764384),(904,3514697),(906,940937193163764738970586939412),(907,10268770325),(909,127557644353669),(911,120960776315081),(916,113260302033030),(918,108203214782563847118676038),(919,15200585535083281694728),(921,99136086640974748803276808),(926,17181712599),(932,1843415),(933,2097327),(935,287233222348656069942127542292),(942,9150287690829337960533),(945,108203214782563847118708809),(948,14899601567),(949,96766755176583),(950,12618036868861838041110),(952,123709353566260),(954,12544348966810663952413),(955,138551150108828),(958,136349642825769),(959,1974510),(960,1121517267924459668),(962,14899863751),(964,12987070831177568526368),(966,1139528917520589001),(969,37782510954692559136620573),(971,12987016787982040137801),(973,1035950524204638342),(976,13872496543863466156105),(978,2072814),(983,1974503),(984,8486475169636829159558),(986,8486515702584237949065),(989,14496768009),(990,20771581045703950444968154482511970326),(991,1974448),(992,110511187460231),(994,16711876777),(1002,118760745934983)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2514247,get4 s2514247 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2514247 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x9d431583e30365 0x3241d081df0c46 0x3f430f40c981b2 0x86c03185df0192) (w 0x3dc0ef82d08193 0x71422480630bbe 0x3ec1ba878881b3 0x18c2ef801f0c3a)) (q (w 0x180c316857d0aaa 0x2c1348596803f 0xb341d484e1053e 0x48407d8375016a) (w 0x189406c801f0c3e 0x18c2ef84810c2e 0x15f42aa85730d56 0x18ac0e286030c5a))) (q (q (w 0x7e0ef862304ea 0x5ac03481970105 0x172c1c883990b2e 0xea41a8828f053e) (w 0x18c2ef8375074e 0x180c316857d0aaa 0x177c00f80ff038a 0x43c0d1401f80c6)) (q (w 0x1bc0388130816b 0x4342cb80b503be 0x177c00f81090b96 0x1a4041407180c6) (w 0xcf41cc816b055e 0x1c407f80f9032e 0x42408685cb0b2e 0x186c03185df003e)))) (q (q (q (w 0xc6c1c0401f8192 0x186c1688397053a 0x7141ef84490192 0x77c31182750c56) (w 0x18c2ef801f0b56 0x61c223816a803f 0x4f40c784c303f2 0x122c30d83e50bfe)) (q (w 0x180c31684750f42 0x120403185df003e 0x9d431581df0c46 0x7c0148620803f) (w 0x1c605982ee80c7 0xe2c30f85df0bda 0x1134041c375070e 0x120424585730d56))) (q (q (w 0x23c31684750c46 0x18c190801f0c42 0x2d613a862b03be 0x188405a87710b55) (w 0x1ed406b40b5803e 0xa7400f862102fa 0x77c0318321016a 0x12d2064c2750c56)) (q (w 0x188421a84c50106 0x87c2b986ab003e 0x188c30d80b50c3a 0x16ac13a862b03be) (w 0x5141a340838192 0x103a06cc4c50bf6 0x3be1e083c9023a 0x18c190848107a5))))) (q (q (q (q (w 0x187410f85730dc6 0x77c311861b016a 0x26404182750c56 0x18c314801f0c46) (w 0x186c13a862b03be 0x20e06480b50c3a 0x5ac10682ab0d51 0xc4c262809d0712)) (q (w 0xb3c3a4829c8133 0x18c190801f0c42 0x18e13a862b03be 0x1874041801f0181) (w 0x7c310820d00c6 0x188204ec0630c3a 0x1874041801f0132 0x7e04e824f00c6))) (q (q (w 0x13a201cc0390459 0xd34338406384be 0x2661c984f48107 0x1c1a04ec4830915) (w 0x11ec0d7852108de 0xd2c1d5854f0d96 0xc94066865e816b 0x3040e0865e8183)) (q (w 0x28c33840c1844e 0xe3425940c98cfa 0x10a420686ac81ef 0xd2c16b40fd8b7e) (w 0x43e0558090820b 0x7c06080fd0cbd 0xe3417c40c1819a 0x486105823681fb)))) (q (q (q (w 0xc3c09485610121 0xafc3ea80908253 0x1f54234413d8636 0x9ac04841418636) (w 0x541ee8603024a 0x4a433c81410cda 0x1a6c00f84730d36 0x5160cf801e8283)) (q (w 0x3040a085bf0d36 0x5142df40c18cbe 0x120c24086748283 0x16cc04b85b482c3) (w 0xc4410484ae82d7 0xc4c0f482e1046e 0x65415a801f033e 0xf5c0c780e70816))) (q (q (w 0x5140b540e789ae 0x3041eb819501ce 0x39c26b873c81cf 0x102c1eb40e78182) (w 0xf5c0c781e082fb 0x30407382b509ae 0x61e0cf85b081cf 0x39c0cac1450b61)) (q (w 0x35c0e585348347 0xe7416786590ac2 0x68a0d9c0e70346 0x195404b86570a4e) (w 0x31a073c0e70366 0xd442e840c7835e 0x6412641a38696 0x70638482d48367)))))) (q (q (q (q (q (w 0x15aa0e2c27f0571 0x3b20e5c47d0136 0xc1416f40e381c6 0x140af81ee81db) (w 0xd0c24a839e83bf 0x7be14d80b483c3 0x8a2011c15d0045 0xd6c1b2815d800e)) (q (w 0x826155815c83f3 0x82e14983790749 0x1052106c0ab0551 0x71425b42258732) (w 0x7fe0ff85ee838b 0x11ec2a0858d0e29 0x89c28080ea844f 0xc3407e422986aa))) (q (q (w 0x31e1aa80c681fb 0x171a05fc0bf07ad 0xd9c0ae422d8e96 0xa84104422f86ba) (w 0x1e627980788413 0x3fc2cd806f048d 0x9e2118c0df044a 0x17a2119c28f053e)) (q (w 0x18c4119424f88ce 0x98c2cd4233853e 0x8f4103813f0672 0x54c0d942078606) (w 0xe140f486f30472 0xc240ae8209057a 0x54e09f835f06ae 0x5f411b41b3863e)))) (q (q (q (w 0x1c00281d703aa 0xd7c0a982b50366 0x54e184813f06ae 0x1b12051c1710145) (w 0xb141be82230442 0x5f6051834b002a 0x6ce2d481270b71 0x234174832701a6)) (q (w 0x28c0fa837b02fa 0xb3c04b84830176 0x541f183ef0436 0x182c093867e82fb) (w 0xf8c1f7809702fa 0x34c2e04097802a 0xdf4046801f0136 0x2ec162869b0532))) (q (q (w 0xe7419380a30696 0xdec10d82cf05d2 0x5f43d7868c82fb 0x17040e5801e82fb) (w 0x15ac04680d30146 0x5f435085450d96 0xb3c1ce837b064e 0x28c16282e90436)) (q (w 0x189c34240bb8176 0x74c346417d8176 0x1dd429c86ab0d42 0x176405d8685058a) (w 0x13140c980a302fa 0x25c00f80bb0d0a 0x2ee28f80ce812f 0x394057802d019d))))) (q (q (q (q (w 0x18c4033417d859e 0x103c01140678b3e 0x130c0a78601037e 0x86c116812f0256) (w 0x494327817d0bb2 0x38c07940238c9e 0x130c07740e3836a 0x1a7c1a5852f083a)) (q (w 0x8b437b81a70372 0x41c0718513029e 0x167c00e80170536 0x86c28f86b3019e) (w 0x1dda0bec00301ea 0x53c3a586f702ca 0x130c29680b482cb 0x6dc0ac869f038e))) (q (q (w 0x7bc31841598206 0x56430181bf0d3e 0x5f42ec810302ca 0x11fc2b0830d0d0a) (w 0x8e04b867b0046 0xe1c2f782630ad9 0x109c1ff83c0812f 0x6040df415983ca)) (q (w 0xffc28e824082cb 0x53c0c2817a82fb 0x59c01241238246 0xdc208fc11f0792) (w 0x1240eb416784c6 0xff20bdc241046e 0x75c327823d00ba 0xffc18d824b03d2)))) (q (q (q (w 0x60618d87d5027a 0xffc11e820f0439 0x7a418d8049027a 0x60600f818108e6) (w 0x8f41b8805d085d 0xad40c081d704a6 0x4f41ff817b04c6 0xc6c13e84b90496)) (q (w 0x1094141413d83d2 0x64056417b86e2 0x4f40f4823d0de6 0x6c437940ad87fe) (w 0x1e341d6817a8303 0x5ee18f83ff03d2 0x135c15a879b0775 0x6c600c86f28327))) (q (q (w 0x5ec19c815906e1 0x8d20a9c64702a6 0x2b20acc2190326 0x17ac0ac417b8302) (w 0x2b40f4817b0876 0xd3c37940ad82a6 0x7a416f813d015a 0x1c1518120815b)) (q (w 0x1164204864a8243 0x75c2c082370782 0xd9c1ae8121027a 0x7a41ff80ad0e3e) (w 0x4840d8817c8243 0x7a4056871f06ba 0x11d424e40ad803e 0x54e09e85488243))))))) (q (q (q (q (q (q (w 0x2b60e480ad0632 0x17f40acc4070a91 0x5ee09e80ad03d2 0x193a0bec13d02b1) (w 0x5f437c801b005a 0x8240ac82408037 0x7a4342831305c2 0x56600d813d015a)) (q (w 0xc0c12082070c8d 0x5f6203801b03d2 0x8620c0c2630bf9 0x5f40c085030066) (w 0x8d42a48407024e 0x4f405681e901ca 0xce0ac839d0036 0xcc2ec836702f5))) (q (q (w 0x24425e85488067 0xfd42fe80d50422 0x4f4056801b03d2 0x1b8c39682ec81ab) (w 0xde421b82010d56 0x99410c850281cb 0x101c0568419048a 0x6c0f481250da2)) (q (w 0x54c06a8033027e 0x35627e80e88067 0x6c2a484070245 0x5d4078401b827a) (w 0x1042078c4bf0962 0x1db433d41238726 0x10b40ae41538cc2 0x5ee24a834482b3)))) (q (q (q (w 0x16dc03fc17900fd 0x5f62df80d9037e 0x176a0c0c34d0b45 0x2d2041c1a30106) (w 0xa7c2ce41938216 0x51e0a3806c8347 0xdd41d381030bc1 0x6c63e2806c8207)) (q (w 0xd44230820b0b31 0x6e600d866e836f 0x1b20e4c3df0029 0xa0403b4047808e) (w 0x52c0c48577010e 0x4f433140778096 0x6bc1a88460827b 0x72e18681fe8297))) (q (q (w 0x74e1f083e90d19 0xff40f2c4010d9d 0x7fe205806c83df 0x75404881e508e5) (w 0x7bc2cd41e58a96 0x94c0ea809103ca 0x79612682470a96 0x77a0f7c2b50411)) (q (w 0x9141f841df8156 0x25e18680968403 0x28a0bdc47b02f5 0x11ec08241f583ea) (w 0x81e20982c2820b 0x7da001c00300ed 0x1214072407786f2 0x37e1c880de81cb))))) (q (q (q (q (w 0x1b20c2c18500d9 0x5fc03641198232 0x6360c6806c82ff 0x1b20c7c18f00d9) (w 0xfdc03641f78802 0x82e203806c8413 0x1b2107c3fb00d9 0x15c03641438286)) (q (w 0x16e02d806c80af 0x1b202ec05d00d9 0x134036405180a2 0x10e021806c809b) (w 0x1b2093c12700d9 0x474036411b8236 0x15602a806c823b 0x1b209cc13900d9))) (q (q (w 0x494036413b8276 0x496099813080db 0x7a098c1e5003d 0x13242c04133833a) (w 0x244066864e83cb 0x21432087288423 0xa3c14d858f00ae 0x87c2be8555074a)) (q (w 0xdd41a581270ae2 0xbfc29a853709b6 0xc3c183830d031e 0x75c09880910c92) (w 0x7941268253048e 0x15e10881330422 0x2160ff805b0ca5 0xada0f2c1f7078d)))) (q (q (q (w 0x64c004821d882e 0x21414785830b1e 0x7c02e823b0b7a 0x4c41ee83e30a6a) (w 0x14dc04881d703aa 0x21618d823c8013 0x1b8c1e984350efd 0x7ec04e84810ae6)) (q (w 0x15c42f883e30ade 0x2440988475024e 0x4e409d80850a6a 0xa32042c1d503ae) (w 0x2143278403063a 0x4c424c81d50122 0x79409d8253048e 0x7c0ce81d50122))) (q (q (w 0x240938570810b 0x15c2b78015031e 0x24409980850a6e 0x105c30040098422) (w 0x4c60c781c6810b 0xde1088009006d 0x4e60368133803e 0x11fc007800d09fd)) (q (w 0x3e1cb82d0801b 0x4ee08e81eb0149 0x198433d81fb00e1 0xc4c18b81948327) (w 0x63c26b845e83ab 0x804160801e83af 0x7541f183170492 0xc5c0ea83e90282)))))) (q (q (q (q (q (w 0xf0421885128283 0x75a0eac1ed07ba 0xf9c34d82b1084e 0x19840ea868d03a6) (w 0xc5418983dd0282 0x135c0fb845e8283 0xec39941d5831e 0x91414141d78b3e)) (q (w 0x71a0f2c2710492 0x9c40f683c90286 0x19820a1c4c503ca 0x10c09941d783ae) (w 0x178a021c087009a 0x1c42568375086a 0x13635581fb0166 0x8fa038c2650771))) (q (q (w 0x1c413983b5075e 0x1c6346804d0bca 0x1c4218811b0791 0x1a340fd81d70a4a) (w 0x109c0ea40718cc2 0x50c13940878562 0x1c20a1c1ed06be 0x9240a1825b04ce)) (q (w 0x19ec18b85c10282 0xc4c1af81ed0ca2 0x1c618a80870d36 0x149402683b90bc9) (w 0x198434681fb03ae 0x1340c68042809b 0x1c4132842d0226 0x50418980870d36)))) (q (q (q (w 0xd7c0f686510cf6 0x4d418a83170b82 0x13602885f28087 0x1c606b802d0265) (w 0x4ca043c6030b85 0x13418b80d7008e 0x50e2b080708283 0x14520eac04701ad)) (q (w 0xbea0f2c2fb0a0a 0x47438d41eb8f62 0x105c0a741ed8412 0x87e28b848c8403) (w 0x482001c0650005 0x1292032c41f0112 0x18f40fc838d02b2 0x1c09940898342))) (q (q (w 0x1340384121800a 0x140038036809b 0x1604b81cb01fa 0x1e0238051006d) (w 0xe5c25b806d07a9 0x14610183cc808f 0x1842038c45d0f49 0xc2d084c706ea)) (q (w 0x6140a380470bce 0x15c00382010232 0x7c078868700da 0xdac245857d0aaa) (w 0x3c4331404788ee 0x1204078868e812f 0x952023c097008e 0x7c0368057000e))))) (q (q (q (q (w 0x164c1a5802e812f 0x31a017c5d30bae 0xc01740c7813e 0x1b404b80570402) (w 0x155400f80c701ea 0x11dc240848b0afa 0x7f410b86408007 0xbe04b85c500da)) (q (w 0xbc00180970ba9 0xe1b5801f018e 0x11a017c07f037d 0x67c04340038006) (w 0x5f2023c003003e 0x16fc2d18299010a 0x9dc063834b033e 0x61c24084770916))) (q (q (w 0xc1b5801f0582 0xca40c54003808e 0x80408d8146808f 0x7c0fb800700af) (w 0x170a03fc003031e 0x11e0a284c3008e 0x130c2d180850315 0xb041f180c7033e)) (q (w 0xc03f8047003e 0xe3a4807f032a 0x20c0d7810309bd 0x3c404b86710ba2) (w 0x122c2be85550cce 0x19a424083e308f2 0xc29e80030caa 0x1fe2618130808f)))) (q (q (q (w 0x14f2023c01f008e 0x7c0018047000a 0x150c00380d68007 0xc1b58015090e) (w 0x1fc0018487064e 0xa643dd822a800b 0x15f438881fb0cce 0x14f423c83e30916)) (q (w 0x11c03f866c808f 0x1432a86690cca 0xc0b08487064e 0x6140bf814e8007) (w 0xc26281c7000b 0x12a409c4003803e 0x14cc20f8460808f 0x412041c4d902f6))) (q (q (w 0xd2c36586af0b12 0x3dc0ab8120810b 0x19ca04bc4bf0342 0xf0207bc67f0392) (w 0x73c1e740fd8416 0x11bc23882c700c6 0xb5408281a9035a 0x1abc365834b010a)) (q (w 0x122c2b986e30aea 0x142031c4770902 0x5bc23681cd086e 0x5ec230849f083e) (w 0x146357834b0596 0xba081c18d037d 0x69c0818591053e 0x18c04980a100a2)))))))) (q (q (q (q (q (q (q (w 0x122c2ba85730dc6 0x16e42e184810696 0x67c23b80c10082 0x4a410d8277012e) (w 0x168c06385c2805f 0x4a40178603033e 0x67c288402f8006 0xc094802f00a3)) (q (w 0x234031402f8e92 0x3c401b80c90276 0x3dc12b805d00da 0x5433a821b0182) (w 0x150c001820b005e 0xbe0178015090e 0x18e08e8005028d 0x14402e806d0ae2))) (q (q (w 0x30401783dd07be 0xbe05f80030436 0x1460c6805b028d 0xda017c02f003d) (w 0x82c02e806d00c6 0xe001802f0a7a 0xbe0e3817f0b8d 0x7a028c20b00a1)) (q (w 0x49c001c07f0006 0xa7c38b837c80b7 0x16c2031c37b058a 0x1652049c5bf07d2) (w 0x5d425b409786f6 0x12dc14282fe8143 0x67402d40bf8142 0x3061cb821480b7)))) (q (q (q (w 0xada02dc05b003d 0xda050c0a1032e 0x5740228219009e 0x792022c0df044a) (w 0x1b42fc404f860e 0x31c3c282fe818f 0x674093805b0c8e 0x12fc04440c7803e)) (q (w 0x2a400440c98356 0x484064805a8013 0x37e0638393071a 0x170c027c127009d) (w 0x37e02d819f01be 0x37a078c41105c9 0x3c206fc01f0436 0xe4c1c6822f021e))) (q (q (w 0x3c602d806d018e 0x24c078827b0b45 0xdd402d804f0b4a 0x37c10d80c7072e) (w 0x37c02785b681bf 0x86c063838700b6 0x8bc08782e481bf 0x37e0cf80de81e3)) (q (w 0x37a07bc1270be1 0x7c0ce801f00fe 0x170c3c685b081bf 0x7fc02e82ac8207) (w 0x43e05685b0820b 0x16c08180c90279 0x31c1c9838d0242 0x13c02d40c981be))))) (q (q (q (q (w 0x13c15f8036809f 0x13e02d830703aa 0x4fc10581670481 0x3c401b80550606) (w 0x78c24c838700da 0x37c064804f0b62 0x31c1c9838d0242 0x41407b404f80b6)) (q (w 0x48402d830703aa 0x43c0638393071a 0x67406f805b009e 0x13e00f819f003e) (w 0x6fa063c1810b65 0x6ac04c40c98926 0x6c330409983ce 0x4fc0f540df83a6))) (q (q (w 0x29c10940f1869e 0xc14078878081ef 0xacc09040f180f6 0xc2c0d84103854e) (w 0xd54319866e820b 0x4660cd821e821f 0x16ca090c19b0b6d 0x6140a741298dba)) (q (w 0x462098c21d0ed2 0x31a08cc4990d8e 0xd0408c860701e2 0x3b41c68122818f) (w 0x1ec05f40ed8d62 0x3c622e84b0817f 0x130403d80bf0726 0x1434076812880f7)))) (q (q (q (w 0x87a05fc341018e 0x2fe05f84c10242 0x2fc36380990111 0x181c2ec40898932) (w 0x2243378099869a 0x22605f86850682 0x19842cf803b0ad1 0xd4410685d8818f)) (q (w 0x22434f834b0cde 0x2261a080bf0d0a 0x22401bc06d006d 0xe2044c0bf0efa) (w 0x43c2ec403983ba 0x364044808f0d3e 0xa404440bf8112 0x4d40448105017e))) (q (q (w 0x8c2f240298112 0x842d782108113 0xd04174866f08a6 0x1a7c04c8029017a) (w 0xa2010c6850682 0x3dc2ec409981a6 0x841a583510cde 0x2f41a082e90d0a)) (q (w 0xc3402640218052 0x17640ea851e809b 0x264026866f06aa 0x84047869f061a) (w 0x154c01081350052 0x1b8c0e7824e8043 0x153424a84970842 0x1c3406287070a5e)))))) (q (q (q (q (q (w 0xa632686610532 0x8433780df027e 0x6bc23e868d0212 0xcdc278404d8d36) (w 0x55400980e900c2 0x2042808297053e 0x89c05a82290f26 0x180c34f81af009a)) (q (w 0x19343498021024e 0x25434281090d36 0xa2026c5c10bb2 0x8434680df0036) (w 0x860d7847d0212 0x1a7c01081ed006d 0x1764026860306de 0x8634d86850b82))) (q (q (w 0x1fc01080050439 0xe2010c7490efa 0x29201bc1dd0382 0x140644039823a) (w 0x136011866e800b 0x132030c1410cdd 0x17940a18021060e 0x7c43308021001e)) (q (w 0x841878142801f 0x224060800f801e 0x8433083070cde 0x82026c0210286) (w 0x3e007804d07f2 0x3e00780cd00f6 0x8634f801b0575 0x1264019404d801e)))) (q (q (q (w 0xdd421a837e8067 0x129420e863d0f4a 0xda42ec81090682 0x1a1414c800f0576) (w 0xea03dc661011e 0xa6403d85790882 0x176434281fb0212 0xda4047868d01be)) (q (w 0x1a7c36381bd0576 0x3c330869b0cf6 0x1df4093403b8b82 0xa2044c68d00f7) (w 0x19841f083510212 0x65c0e2842a8053 0x8c40ef824500e6 0x66c0984073867e))) (q (q (w 0x1a141bd85e506ea 0xa2047c00f0cf6 0x31a014c47d035e 0x24204ac59f021a) (w 0x65c0ef80690ed6 0xcfc039839904c2 0x1a1404a832d0796 0x19ec0fd869b07c2)) (q (w 0x1a62e0800f0cc2 0x1a42f280b30299 0x1a1401485d9011e 0x1a6c2e0800f0cf6) (w 0x1bac2f240298cc2 0x224226802880d3 0x10c1de40738076 0x151c29581d70206))))) (q (q (q (q (w 0x6942f281d10326 0x1cc1ba838b0712 0x170401484c50522 0x19ec0fd83cb0076) (w 0x1a6c04483e1001e 0xde405840298cc2 0xdc3a781db06ee 0xa641a5811106fa)) (q (w 0x1d7201bc2c507c2 0x1794059874f01b2 0x26c01b86850872 0x11f404480290cde) (w 0x1a4c32686610076 0x1a6c2e0800f0cf6 0xa4019804c8053 0x1a1406c85d88067))) (q (q (w 0xcc337834b06aa 0xde00780290042 0x20c0cd8013022d 0x42437681990102) (w 0x150428080a3035e 0x26c16b86d90b16 0x1762009c2c508fe 0x17942cf8013008a)) (q (w 0x7d435183490656 0x1a6c349864d073a 0x22424283cb0052 0x1b2c2a785390d56) (w 0xdc2e0809b05ae 0xcc33782c508fe 0x1a2009c00f0cf6 0x131407a860902ee)))) (q (q (q (w 0xfc02f80c28077 0x32c0758205001a 0x404045819b05e6 0xec2f280b30592) (w 0x1a4c32685d9035e 0x13ec05184850796 0x14e435585410a02 0xb1423f809b05ae)) (q (w 0x1a1406c800f0cf6 0xdc019866f0026 0x1704014821b0112 0x1a7a006c77d00fe) (w 0x180c34f4005800a 0x70c0c281ba8027 0x3ba014c1c7005e 0x4740f980250226))) (q (q (w 0x9624c800d0152 0x167c08580d50345 0x23406d809100de 0x9406780fb01fe) (w 0x1a6c00685d906a2 0x17941ba800d0bea 0x96007867b06f6 0x94017c0070019)) (q (w 0xf1c08d814e804b 0x33c07f82dd02e6 0x341ba80d70412 0x3c33d837b0bca) (w 0x960098025005e 0xe74193802f01ad 0x96012800f001a 0xd442ec85f50019))))))) (q (q (q (q (q (q (w 0x153411583a5006a 0x54c2a386ab0a56 0xa6434680df03f6 0x3c33d869b0cc2) (w 0x1aac2e6849e805f 0x1e5c2a7854d0d5e 0xbe093802e8067 0xd2c1e184670065)) (q (w 0xa64012802f0cde 0x1a6c009847d0cc2 0x167a012c00f0cf6 0x153c08a81a300a2) (w 0x11f404f80850102 0xbe00d866f0696 0xbe01780470bb1 0x4c006869b004a))) (q (q (w 0xde19a87bc804b 0x18d2012c07f0049 0x7f403a403b8152 0x3fc193803b007f) (w 0x341ba80d7019e 0xb9201dc39d001e 0x7419380e10676 0x2440a180fb0032)) (q (w 0x341ba803b005a 0xc9a00cc39d001e 0x3c06b80cf014e 0x3ca01dc00d073a) (w 0x180415b814f02b6 0x12da021c0a70a1e 0x10e021822f0886 0x34c28f802b01fd)))) (q (q (q (w 0x6401d8043064e 0xe74007837505a2 0x3441d24019801a 0xb42015c2990066) (w 0x54a019c00d0086 0x19ec33081fb0a7e 0x144c0da806a8087 0xcc1cc80430d1a)) (q (w 0x1764053803b006a 0xd041a583510cde 0x11f400680190056 0x1a6c330800f0cf6) (w 0x19ba00cc013004a 0xd442ec834b0bea 0x19842f2837b0056 0x3c33d847d0d36))) (q (q (w 0x38c2894033801a 0x1a340168091002e 0x29c01980350086 0xd2c1a8866f0bb2) (w 0x642f2837b0056 0x4c23e800d0cc2 0x3c33d869b004a 0x2bc14a8124802f)) (q (w 0x6dc06781690a0e 0x2042a7858b022a 0x148404f86cb0db2 0x11f432685d906a2) (w 0x6e416282cf001a 0x147a00cc00f0cf6 0x341ba80cf0736 0xdf401882328057))))) (q (q (q (q (w 0x33c046851f0067 0xb1400c834b0056 0x19ec34d847d0372 0x1762015c00d001e) (w 0xd633786b70b4e 0xac02980490121 0xd8c352402b801a 0x1394327808d025e)) (q (w 0x167c337867b0952 0xc8c01b85d9020e 0x6c33782c50696 0xdec23e839d001a) (w 0xee2f2800f0cf6 0xd61a583510069 0x4c00b802b0075 0x42c01b4017804a))) (q (q (w 0x6442ec859f06a2 0x11f426187bf0306 0x96007867b00fa 0x7ec1f381630e5d) (w 0x4c01280168057 0x5e00385f48027 0xe940a482430a9d 0x5c2ec40258532)) (q (w 0xd2c1a8866f002f 0xdd41684037801a 0x19ec34d803b804a 0x1a3401b847d001e) (w 0x14330807f024e 0x941a88016806f 0x3c33d847d001a 0x5c093868c802f)))) (q (q (q (w 0x19bc03f86610d36 0xdc2f2837b0046 0x3c33d8661000a 0xbc0064005801a) (w 0x7fc02b4017809a 0x17400b869b031e 0xbb2002c00d000a 0x11bc20f84e104ba)) (q (w 0x6842898070802f 0x242011c69f026e 0x33c172802d003a 0xd4433785d9014e) (w 0x1a32016c3410696 0xbe34d86610076 0x3fc19c815f01c1 0x7403a82e501f2))) (q (q (w 0x24405480cf0096 0xb40fe802f025e 0x2c2338016803b 0x1aac048849f08c2) (w 0x153c2a6812f0d5e 0x78401287970d1a 0x19341bd80b70172 0x198434d82990d26)) (q (w 0x7419381428017 0x11f4016800b0bca 0x34007867b0046 0x1bea005c013073a) (w 0xaa00bc1fb07ce 0xdd4346803d0536 0x4b425986c90b3e 0x19ec330800b0986)))))) (q (q (q (q (q (w 0x62005c005001e 0x7f403a80590142 0xdd41bd85e501fe 0x76006800f0cf6) (w 0x643c9805909ed 0xca00cc00d0bb2 0x24401380490002 0x11f434d80190952)) (q (w 0xb14006821b006a 0x3c33d801b0cde 0x53c03180668003 0x24402480310256) (w 0x419185d90952 0x6c33782c5003a 0x1a6c011847d006a 0x4c006800f0cf6))) (q (q (w 0x7c4005821b000a 0xaec0d0826c8003 0x69c007869f0d8e 0x1c05d40058002) (w 0x6bc2ec800d00da 0x3fa005c001000a 0xdec2f28455007e 0x69c007867b06ea)) (q (w 0x8bc17240138002 0xc9c0ec81fd014e 0xe7401681430a52 0x66330869b0532) (w 0x1564103816d00f1 0x25c03b801702a2 0xf400c85e5020e 0x19841f682990cf6)))) (q (q (q (w 0x6240a740178d36 0x5e400b859f02ca 0x3c0058013037e 0x17640d681a9034e) (w 0x340008005035e 0x12a4253400b83e2 0x840d785d905a2 0x19ec1ba837b0bca)) (q (w 0x2c000800d001e 0xb14046837c8027 0x50c04886b70f82 0x86c14f84a9005a) (w 0x3c33d869b0016 0x176423e800d0026 0x160008005035e 0x69c00284550b3d))) (q (q (w 0xa2000c1f10002 0x1843424005898a 0x1a12005c00d0002 0x2c0b88001000a) (w 0x1a1409a800f0cf6 0x862000c5530002 0x2002c2370a36 0x121c03d400b833e)) (q (w 0x3600585b90002 0x1bf2007c34307e5 0xf42008c22b0022 0x944008806508da) (w 0x3c00680e503f6 0x1abc37187110aaa 0x2742ba85730afa 0x16d414c8483010e))))) (q (q (q (q (w 0x24c2df85bb0b6e 0x13c167800b0082 0x86c000847900b6 0x3e00581b2801b) (w 0x131407883890965 0x67400783cb001a 0x13c2da400d8002 0x1d8a008c00b0002)) (q (w 0x3426184b1086a 0x2742b986e30902 0x3c1f184790022 0x36000819d0002) (w 0x7a42fe835f01b9 0x44174816b0c06 0x2c2d8820f0002 0x2ac01c400f801a))) (q (q (w 0x3a009c13900aa 0x400680e70892 0x1412285fc801f 0x82c0f482e103de) (w 0xc4c0738449001e 0x342d885b702d6 0x44043849905d2 0x16a002c0010016)) (q (w 0x2c00685b1015a 0x49c288400f8002 0x5e00780010016 0x168c0a5841d01f9) (w 0x16c40f485750d5e 0x11e42458087001a 0x542d980050906 0x2c0088001002e)))) (q (q (w 0x82c24c8012800b 0x16cc007808703d2 0x440008017002a 0x14006800b0b62) (w 0x47a002c001033a 0x1c099820103e6 0xc002806d0012 0x40ce8001024e)) (w 0x3e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h44 h64 h75 h80 h81 h91 h96 h114 h123 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u95 := (R u127 (R u96 (R u91 Z1586 91) 96) 127)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R (R (R (R u91 (R Z1390 u75 75) 91) u92 92) u95 95) u123 123)
  have u83 := (R (R (R (R u91 (R Z1392 u75 75) 91) u92 92) u95 95) u123 123)
  have u122 := (R u121 (R u89 Z2934 89) 121)
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u19 := (R u83 Z936 83)
  have u25 := (R u89 Z1235 89)
  have u90 := (R u121 (R u91 (R u89 Z1265 89) 91) 121)
  have u93 := (R u121 (R u91 (R u89 Z1274 89) 91) 121)
  have u73 := (R u121 (R u91 (R u89 Z1277 89) 91) 121)
  have good : Claims4 f s2514247 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1782,(R u114 Z2686 114),Z4020⟩,⟨(R Z401 u80 80),(R u101 Z1988 101),(R u57 Z3001 57),Z4136⟩,⟨Z778,Z2250,Z3458,Z778⟩,⟨(R u96 Z1216 96),(R Z2406 u63 63),Z3866,(R u96 Z1216 96)⟩⟩,⟨⟨(R u65 Z70 65),Z1824,Z2768,(R Z4041 u90 90)⟩,⟨Z479,Z2042,(R Z3182 u64 64),Z479⟩,⟨(R (R Z930 u81 81) u90 90),Z2267,Z3632,(R (R Z930 u81 81) u90 90)⟩,⟨(R u28 Z1414 28),Z2439,Z3916,(R u28 Z1414 28)⟩⟩,⟨⟨Z172,Z1870,(R u127 Z2841 127),Z4090⟩,⟨(R u28 Z568 28),Z2062,(R u127 (R u96 Z3297 96) 127),(R u28 Z568 28)⟩,⟨(R u83 Z1025 83),Z2329,Z3715,(R u83 Z1025 83)⟩,⟨(R u96 (R (R Z1654 u92 92) u95 95) 96),(R (R u114 (R Z2588 u113 113) 114) u122 122),Z3937,(R u96 (R (R Z1654 u92 92) u95 95) 96)⟩⟩,⟨⟨(R Z270 u5 5),(R u37 Z1911 37),(R u57 Z2915 57),Z4111⟩,⟨(R (R (R Z669 u69 69) u73 73) u93 93),(R (R Z2166 u105 105) u122 122),Z3327,(R (R (R Z669 u69 69) u73 73) u93 93)⟩,⟨(R u85 Z1109 85),Z2368,Z3789,(R u85 Z1109 85)⟩,⟨(R Z1737 u50 50),Z2653,Z3970,(R Z1737 u50 50)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z1797,Z2690,Z4024⟩,⟨(R u1 Z408 1),(R u101 Z1998 101),(R u28 Z3061 28),Z4149⟩,⟨Z790,Z2254,Z3517,Z790⟩,⟨(R u96 Z1222 96),(R u127 Z2416 127),Z3876,(R u96 Z1222 96)⟩⟩,⟨⟨(R u1 Z103 1),(R Z1842 u44 44),(R u114 Z2792 114),(R Z4046 u90 90)⟩,⟨Z500,Z2047,(R (R Z3207 u122 122) u125 125),Z500⟩,⟨(R u83 Z972 83),Z2271,Z3654,(R u83 Z972 83)⟩,⟨Z1507,(R (R Z2460 u44 44) u64 64),Z3922,Z1507⟩⟩,⟨⟨Z176,(R u101 Z1891 101),Z2859,Z4095⟩,⟨(R u28 Z579 28),(R u57 Z2074 57),Z3302,(R u28 Z579 28)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2340,Z3752,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u96 (R (R Z1658 u80 80) u92 92) 96),(R (R u114 (R Z2592 u113 113) 114) u122 122),Z3943,(R u96 (R (R Z1658 u80 80) u92 92) 96)⟩⟩,⟨⟨Z288,(R u101 Z1936 101),(R u57 Z2920 57),Z4117⟩,⟨Z694,Z2170,Z3337,Z694⟩,⟨Z1129,Z2374,Z3829,Z1129⟩,⟨(R u114 Z1752 114),Z2664,Z3981,(R u114 Z1752 114)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1801,(R u37 (R u21 Z2710 21) 37),Z4030⟩,⟨Z465,Z2016,(R (R (R Z3102 u92 92) u122 122) u123 123),Z4155⟩,⟨(R u21 (R u1 Z836 1) 21),Z2259,Z3564,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u96 Z1228 96),(R u127 Z2424 127),Z3895,(R u96 Z1228 96)⟩⟩,⟨⟨(R u83 (R u65 Z126 65) 83),Z1851,(R u114 Z2798 114),Z4080⟩,⟨Z516,Z2051,(R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127),Z516⟩,⟨(R u83 (R Z985 u81 81) 83),Z2276,Z3663,(R u83 (R Z985 u81 81) 83)⟩,⟨Z1520,Z2472,Z3928,Z1520⟩⟩,⟨⟨Z181,(R u101 Z1896 101),(R Z2885 u64 64),Z4099⟩,⟨(R (R Z613 u75 75) u80 80),Z2135,Z3307,(R (R Z613 u75 75) u80 80)⟩,⟨(R u21 Z1078 21),Z2345,Z3760,(R u21 Z1078 21)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z2618 u19 19),Z3950,(R u37 (R u1 Z1677 1) 37)⟩⟩,⟨⟨Z334,(R u101 Z1941 101),(R u57 Z2926 57),Z4122⟩,⟨(R Z720 u80 80),(R Z2193 u44 44),Z3380,(R Z720 u80 80)⟩,⟨(R u85 Z1159 85),Z2379,Z3854,(R u85 Z1159 85)⟩,⟨(R u114 Z1757 114),(R u114 Z2674 114),Z3995,(R u114 Z1757 114)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1817,(R u101 (R u85 Z2736 85) 101),(R Z4037 u90 90)⟩,⟨Z474,Z2028,Z3158,Z4159⟩,⟨Z921,Z2263,Z3587,Z921⟩,⟨(R Z1313 u25 25),(R u127 Z2428 127),Z3904,(R Z1313 u25 25)⟩⟩,⟨⟨Z156,Z1866,Z2813,Z4084⟩,⟨Z530,Z2058,(R u127 Z3291 127),Z530⟩,⟨(R u83 Z1018 83),(R u101 Z2304 101),Z3707,(R u83 Z1018 83)⟩,⟨(R u96 Z1542 96),(R Z2485 u80 80),Z3933,(R u96 Z1542 96)⟩⟩,⟨⟨Z185,(R u37 Z1906 37),Z2899,Z4105⟩,⟨(R (R Z617 u80 80) u92 92),(R Z2141 u44 44),Z3317,(R (R Z617 u80 80) u92 92)⟩,⟨(R u85 Z1104 85),Z2359,Z3764,(R u85 Z1104 85)⟩,⟨Z1712,(R u83 Z2639 83),Z3958,Z1712⟩⟩,⟨⟨Z378,(R u37 Z1969 37),(R u57 Z2950 57),Z4129⟩,⟨(R (R (R Z771 u75 75) u80 80) u95 95),(R (R (R Z2219 u75 75) u105 105) u123 123),Z3424,(R (R (R Z771 u75 75) u80 80) u95 95)⟩,⟨Z1182,Z2387,Z3861,Z1182⟩,⟨Z1771,Z2682,Z4006,Z1771⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1784,(R u114 Z2687 114),Z4021⟩,⟨(R Z403 u80 80),(R u101 Z1995 101),(R u57 Z3002 57),Z4137⟩,⟨Z781,Z2251,Z3475,Z781⟩,⟨(R u96 Z1217 96),(R u127 Z2411 127),Z3868,(R u96 Z1217 96)⟩⟩,⟨⟨(R u65 Z71 65),Z1830,(R Z2778 u50 50),(R Z4043 u90 90)⟩,⟨Z480,Z2043,(R Z3184 u64 64),Z480⟩,⟨(R u91 (R u83 Z967 83) 91),Z2268,Z3635,(R u91 (R u83 Z967 83) 91)⟩,⟨(R (R u28 (R Z1419 u27 27) 28) u32 32),Z2444,Z3918,(R (R u28 (R Z1419 u27 27) 28) u32 32)⟩⟩,⟨⟨Z173,(R u37 (R Z1888 u5 5) 37),(R u127 Z2849 127),Z4092⟩,⟨(R u28 Z571 28),Z2063,(R u127 (R u96 Z3299 96) 127),(R u28 Z571 28)⟩,⟨Z1028,Z2332,Z3716,Z1028⟩,⟨(R u96 (R (R (R Z1655 u80 80) u92 92) u95 95) 96),(R (R u114 (R Z2589 u113 113) 114) u122 122),Z3938,(R u96 (R (R (R Z1655 u80 80) u92 92) u95 95) 96)⟩⟩,⟨⟨Z284,(R u101 Z1933 101),(R u57 Z2916 57),Z4112⟩,⟨(R (R (R Z670 u69 69) u73 73) u93 93),(R (R Z2167 u105 105) u122 122),Z3328,(R (R (R Z670 u69 69) u73 73) u93 93)⟩,⟨(R u85 Z1110 85),Z2371,Z3791,(R u85 Z1110 85)⟩,⟨Z1749,Z2655,Z3976,Z1749⟩⟩⟩,⟨⟨⟨Z35,Z1798,Z2692,Z4025⟩,⟨(R Z429 u25 25),(R u101 Z1999 101),(R (R Z3073 u44 44) u64 64),Z4150⟩,⟨Z792,Z2255,Z3524,Z792⟩,⟨(R u96 Z1223 96),(R u127 Z2418 127),Z3878,(R u96 Z1223 96)⟩⟩,⟨⟨(R u65 Z115 65),(R Z1843 u44 44),Z2793,(R Z4047 u90 90)⟩,⟨Z503,Z2048,(R (R Z3209 u122 122) u125 125),Z503⟩,⟨(R u91 (R u83 Z979 83) 91),Z2272,Z3656,(R u91 (R u83 Z979 83) 91)⟩,⟨Z1510,(R (R Z2461 u44 44) u64 64),(R Z3923 u90 90),Z1510⟩⟩,⟨⟨Z178,(R u101 Z1892 101),(R Z2880 u64 64),Z4096⟩,⟨(R Z587 u44 44),(R u57 Z2076 57),(R u96 Z3303 96),(R Z587 u44 44)⟩,⟨(R u85 Z1060 85),Z2341,Z3756,(R u85 Z1060 85)⟩,⟨Z1659,Z2594,(R Z3944 u90 90),Z1659⟩⟩,⟨⟨Z293,(R u101 Z1937 101),(R u57 Z2921 57),Z4119⟩,⟨Z697,Z2181,Z3339,Z697⟩,⟨(R u21 Z1133 21),Z2375,Z3830,(R u21 Z1133 21)⟩,⟨(R u114 Z1754 114),Z2665,(R Z3983 u90 90),(R u114 Z1754 114)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1811,(R u37 (R u21 Z2716 21) 37),Z4031⟩,⟨Z469,Z2019,(R (R Z3103 u92 92) u123 123),Z4156⟩,⟨(R u21 (R u1 Z849 1) 21),Z2260,Z3566,(R u21 (R u1 Z849 1) 21)⟩,⟨Z1231,(R u127 Z2425 127),Z3896,Z1231⟩⟩,⟨⟨(R u83 (R u65 Z130 65) 83),Z1855,Z2803,Z4081⟩,⟨Z519,Z2052,(R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127),Z519⟩,⟨Z989,(R u37 Z2278 37),Z3665,Z989⟩,⟨(R Z1521 u32 32),Z2475,Z3929,(R Z1521 u32 32)⟩⟩,⟨⟨Z182,(R u101 Z1898 101),Z2887,Z4100⟩,⟨(R (R (R Z614 u75 75) u80 80) u92 92),(R Z2138 u44 44),(R u96 Z3308 96),(R (R (R Z614 u75 75) u80 80) u92 92)⟩,⟨(R u21 Z1080 21),Z2346,Z3761,(R u21 Z1080 21)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z2619 u19 19),Z3952,(R u37 (R u1 Z1678 1) 37)⟩⟩,⟨⟨Z335,Z1957,(R u57 (R Z2929 u25 25) 57),Z4124⟩,⟨(R Z723 u80 80),(R Z2194 u44 44),Z3399,(R Z723 u80 80)⟩,⟨(R u85 (R u83 Z1167 83) 85),Z2381,Z3858,(R u85 (R u83 Z1167 83) 85)⟩,⟨(R u114 Z1758 114),(R u114 Z2675 114),Z3997,(R u114 Z1758 114)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1818,(R u101 (R u85 Z2742 85) 101),(R Z4038 u90 90)⟩,⟨Z475,Z2029,Z3167,Z4162⟩,⟨(R u114 Z922 114),Z2264,Z3598,(R u114 Z922 114)⟩,⟨(R u28 Z1408 28),Z2430,Z3905,(R u28 Z1408 28)⟩⟩,⟨⟨Z159,Z1867,(R Z2832 u63 63),Z4085⟩,⟨(R Z533 u27 27),Z2059,(R u127 Z3292 127),(R Z533 u27 27)⟩,⟨(R u83 Z1019 83),(R u101 Z2311 101),Z3708,(R u83 Z1019 83)⟩,⟨(R (R Z1551 u90 90) u93 93),(R Z2486 u80 80),Z3934,(R (R Z1551 u90 90) u93 93)⟩⟩,⟨⟨Z186,(R u37 Z1907 37),Z2901,Z4107⟩,⟨Z618,(R Z2143 u44 44),Z3318,Z618⟩,⟨(R u85 Z1105 85),Z2361,Z3769,(R u85 Z1105 85)⟩,⟨Z1723,(R (R Z2641 u113 113) u123 123),Z3959,Z1723⟩⟩,⟨⟨Z391,(R u101 Z1985 101),(R u57 Z2952 57),Z4130⟩,⟨(R (R (R Z773 u75 75) u80 80) u95 95),(R (R (R Z2220 u75 75) u105 105) u123 123),Z3439,(R (R (R Z773 u75 75) u80 80) u95 95)⟩,⟨Z1189,Z2389,Z3862,Z1189⟩,⟨Z1773,Z2683,Z4011,Z1773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1785,(R u114 Z2688 114),Z4022⟩,⟨(R Z404 u80 80),(R u101 Z1996 101),(R u57 Z3013 57),Z4138⟩,⟨Z784,Z2252,Z3491,Z784⟩,⟨(R u96 Z1219 96),Z2413,Z3874,(R u96 Z1219 96)⟩⟩,⟨⟨Z87,(R Z1839 u44 44),(R u114 Z2790 114),(R Z4044 u90 90)⟩,⟨Z496,Z2044,(R (R Z3205 u122 122) u125 125),Z496⟩,⟨(R u91 (R u83 Z970 83) 91),Z2269,Z3652,(R u91 (R u83 Z970 83) 91)⟩,⟨(R u21 Z1456 21),(R (R Z2456 u44 44) u64 64),Z3919,(R u21 Z1456 21)⟩⟩,⟨⟨Z174,(R u101 Z1889 101),(R u127 Z2850 127),Z4093⟩,⟨(R u28 Z573 28),(R u57 Z2067 57),(R u127 (R u96 Z3300 96) 127),(R u28 Z573 28)⟩,⟨Z1031,Z2335,Z3718,Z1031⟩,⟨(R u96 (R (R Z1656 u80 80) u95 95) 96),(R u114 (R Z2590 u113 113) 114),Z3940,(R u96 (R (R Z1656 u80 80) u95 95) 96)⟩⟩,⟨⟨Z285,(R u101 Z1934 101),(R u57 Z2917 57),Z4114⟩,⟨Z671,(R (R Z2168 u105 105) u122 122),Z3331,Z671⟩,⟨(R u85 Z1111 85),Z2372,Z3816,(R u85 Z1111 85)⟩,⟨(R u114 Z1750 114),Z2656,Z3978,(R u114 Z1750 114)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1799,Z2693,Z4027⟩,⟨Z459,(R u101 Z2000 101),(R (R (R Z3100 u92 92) u122 122) u123 123),Z4151⟩,⟨Z795,Z2256,Z3525,Z795⟩,⟨(R u96 Z1225 96),(R u127 Z2420 127),Z3879,(R u96 Z1225 96)⟩⟩,⟨⟨(R u83 (R u65 Z117 65) 83),(R Z1844 u44 44),(R u114 Z2796 114),(R Z4048 u90 90)⟩,⟨(R (R Z506 u73 73) u90 90),Z2049,(R Z3210 u122 122),(R (R Z506 u73 73) u90 90)⟩,⟨(R u91 (R u83 Z980 83) 91),Z2274,Z3658,(R u91 (R u83 Z980 83) 91)⟩,⟨Z1518,Z2463,Z3926,Z1518⟩⟩,⟨⟨Z179,(R u101 Z1894 101),(R Z2881 u64 64),Z4097⟩,⟨Z606,(R u57 Z2080 57),(R u96 Z3305 96),Z606⟩,⟨(R u85 Z1064 85),Z2342,Z3758,(R u85 Z1064 85)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z2615,Z3948,(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨(R Z298 u69 69),(R u101 Z1938 101),(R u57 Z2923 57),Z4120⟩,⟨(R Z718 u80 80),(R Z2191 u44 44),Z3341,(R Z718 u80 80)⟩,⟨(R u21 Z1145 21),Z2376,Z3833,(R u21 Z1145 21)⟩,⟨(R u114 Z1755 114),Z2666,Z3990,(R u114 Z1755 114)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1813,(R u37 (R u21 Z2719 21) 37),Z4032⟩,⟨Z471,Z2023,(R u57 Z3111 57),Z4157⟩,⟨Z883,Z2261,Z3569,Z883⟩,⟨(R u28 Z1300 28),Z2426,Z3900,(R u28 Z1300 28)⟩⟩,⟨⟨Z141,Z1859,Z2806,Z4082⟩,⟨Z521,Z2054,(R u127 (R (R Z3262 u95 95) u123 123) 127),Z521⟩,⟨(R u28 Z1003 28),(R u37 Z2290 37),Z3668,(R u28 Z1003 28)⟩,⟨(R u96 Z1540 96),Z2478,Z3930,(R u96 Z1540 96)⟩⟩,⟨⟨Z183,(R u101 Z1901 101),Z2889,Z4103⟩,⟨(R (R Z615 u75 75) u92 92),(R Z2139 u44 44),(R u96 Z3309 96),(R (R Z615 u75 75) u92 92)⟩,⟨(R u21 Z1082 21),Z2348,Z3762,(R u21 Z1082 21)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z2626,Z3954,(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨(R Z349 u69 69),Z1958,(R u57 Z2947 57),Z4126⟩,⟨Z724,(R Z2195 u44 44),Z3401,Z724⟩,⟨(R u85 (R u83 Z1168 83) 85),Z2382,Z3859,(R u85 (R u83 Z1168 83) 85)⟩,⟨Z1765,(R u114 Z2676 114),Z3999,Z1765⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1819,Z2753,(R Z4039 u90 90)⟩,⟨Z477,Z2030,(R Z3179 u64 64),Z4163⟩,⟨(R u114 Z925 114),Z2265,Z3613,(R u114 Z925 114)⟩,⟨(R u28 Z1409 28),Z2435,Z3913,(R u28 Z1409 28)⟩⟩,⟨⟨Z160,Z1868,(R u127 Z2837 127),Z4086⟩,⟨Z565,Z2060,(R u127 Z3293 127),Z565⟩,⟨(R u83 Z1021 83),(R u101 Z2317 101),Z3712,(R u83 Z1021 83)⟩,⟨(R u96 Z1647 96),(R Z2487 u80 80),Z3935,(R u96 Z1647 96)⟩⟩,⟨⟨Z187,(R u37 Z1908 37),Z2910,Z4109⟩,⟨Z619,Z2158,Z3319,Z619⟩,⟨(R u85 Z1106 85),Z2362,Z3784,(R u85 Z1106 85)⟩,⟨Z1727,Z2647,Z3963,Z1727⟩⟩,⟨⟨Z398,(R u101 Z1986 101),(R u57 Z2953 57),Z4131⟩,⟨(R (R Z774 u80 80) u95 95),(R (R Z2221 u75 75) u123 123),Z3452,(R (R Z774 u80 80) u95 95)⟩,⟨Z1192,Z2395,Z3863,Z1192⟩,⟨Z1774,(R u114 Z2684 114),Z4013,Z1774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z1796,(R u114 Z2689 114),Z4023⟩,⟨(R Z405 u80 80),(R u101 Z1997 101),Z3052,Z4139⟩,⟨Z786,Z2253,Z3508,Z786⟩,⟨Z1221,(R u127 Z2414 127),Z3875,Z1221⟩⟩,⟨⟨Z88,Z1841,(R u114 Z2791 114),(R Z4045 u90 90)⟩,⟨Z498,Z2046,(R (R Z3206 u122 122) u125 125),Z498⟩,⟨(R u91 (R u83 Z971 83) 91),Z2270,Z3653,(R u91 (R u83 Z971 83) 91)⟩,⟨Z1500,(R (R Z2458 u44 44) u64 64),Z3920,Z1500⟩⟩,⟨⟨Z175,(R u101 Z1890 101),Z2855,Z4094⟩,⟨Z576,(R u57 Z2070 57),Z3301,Z576⟩,⟨(R Z1041 u92 92),Z2339,Z3721,(R Z1041 u92 92)⟩,⟨(R u96 (R (R (R Z1657 u80 80) u92 92) u95 95) 96),(R (R u114 (R Z2591 u113 113) 114) u122 122),Z3941,(R u96 (R (R (R Z1657 u80 80) u92 92) u95 95) 96)⟩⟩,⟨⟨Z287,(R u101 Z1935 101),(R u57 Z2919 57),Z4115⟩,⟨Z683,(R Z2169 u122 122),Z3333,Z683⟩,⟨(R u85 Z1112 85),Z2373,Z3825,(R u85 Z1112 85)⟩,⟨Z1751,Z2657,Z3979,Z1751⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1800,Z2698,Z4029⟩,⟨Z463,Z2011,(R (R (R Z3101 u92 92) u122 122) u123 123),Z4152⟩,⟨(R Z798 u32 32),Z2258,Z3563,(R Z798 u32 32)⟩,⟨(R u96 Z1226 96),Z2421,Z3881,(R u96 Z1226 96)⟩⟩,⟨⟨(R u65 Z118 65),Z1849,(R u114 Z2797 114),Z4079⟩,⟨(R (R Z510 u73 73) u90 90),Z2050,(R u127 (R (R Z3258 u123 123) u125 125) 127),(R (R Z510 u73 73) u90 90)⟩,⟨(R u91 (R u83 Z982 83) 91),Z2275,Z3661,(R u91 (R u83 Z982 83) 91)⟩,⟨Z1519,Z2466,Z3927,Z1519⟩⟩,⟨⟨Z180,(R u101 Z1895 101),(R Z2884 u64 64),Z4098⟩,⟨(R (R (R Z612 u75 75) u80 80) u92 92),Z2117,(R u96 Z3306 96),(R (R (R Z612 u75 75) u80 80) u92 92)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u93 93),Z2343,Z3759,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u93 93)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z2616 u19 19),Z3949,(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨Z331,(R u101 Z1939 101),(R u57 Z2924 57),Z4121⟩,⟨(R Z719 u80 80),(R Z2192 u44 44),Z3351,(R Z719 u80 80)⟩,⟨(R u85 (R u83 Z1156 83) 85),Z2378,Z3835,(R u85 (R u83 Z1156 83) 85)⟩,⟨Z1756,Z2667,Z3993,Z1756⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1814,(R u37 (R u21 Z2720 21) 37),(R Z4036 u90 90)⟩,⟨Z472,Z2025,(R u57 Z3112 57),Z4158⟩,⟨(R Z906 u50 50),Z2262,Z3570,(R Z906 u50 50)⟩,⟨(R u28 Z1302 28),(R u127 Z2427 127),(R Z3901 u90 90),(R u28 Z1302 28)⟩⟩,⟨⟨Z148,Z1865,Z2812,Z4083⟩,⟨Z525,Z2056,(R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127),Z525⟩,⟨(R Z1012 u19 19),(R u37 Z2291 37),Z3670,(R Z1012 u19 19)⟩,⟨(R u96 Z1541 96),(R Z2484 u80 80),Z3931,(R u96 Z1541 96)⟩⟩,⟨⟨Z184,(R u101 (R Z1904 u69 69) 101),Z2895,Z4104⟩,⟨(R (R (R Z616 u75 75) u80 80) u92 92),(R Z2140 u44 44),(R u96 Z3310 96),(R (R (R Z616 u75 75) u80 80) u92 92)⟩,⟨(R u85 Z1103 85),Z2356,Z3763,(R u85 Z1103 85)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R u83 Z2630 83),Z3957,(R u101 (R u65 Z1698 65) 101)⟩⟩,⟨⟨(R Z352 u69 69),(R u37 Z1960 37),(R u57 Z2949 57),Z4128⟩,⟨Z765,(R (R Z2217 u105 105) u123 123),Z3412,Z765⟩,⟨(R u85 Z1171 85),Z2383,Z3860,(R u85 Z1171 85)⟩,⟨Z1770,(R u114 Z2677 114),Z4003,Z1770⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1821,Z2767,(R Z4040 u90 90)⟩,⟨Z478,Z2031,(R Z3181 u64 64),Z4165⟩,⟨(R u114 Z928 114),Z2266,Z3620,(R u114 Z928 114)⟩,⟨(R u28 Z1410 28),Z2437,Z3915,(R u28 Z1410 28)⟩⟩,⟨⟨Z164,Z1869,(R u127 Z2840 127),Z4089⟩,⟨Z566,Z2061,(R u127 (R u96 Z3294 96) 127),Z566⟩,⟨(R u83 Z1022 83),(R (R Z2325 u105 105) u125 125),Z3713,(R u83 Z1022 83)⟩,⟨(R u96 (R (R (R Z1653 u80 80) u92 92) u95 95) 96),(R Z2511 u50 50),Z3936,(R u96 (R (R (R Z1653 u80 80) u92 92) u95 95) 96)⟩⟩,⟨⟨Z262,(R u37 Z1910 37),Z2911,Z4110⟩,⟨Z648,(R (R Z2164 u105 105) u122 122),Z3321,Z648⟩,⟨(R u85 Z1107 85),Z2366,Z3786,(R u85 Z1107 85)⟩,⟨(R Z1735 u50 50),Z2652,(R Z3964 u90 90),(R Z1735 u50 50)⟩⟩,⟨⟨(R Z400 u80 80),(R u101 Z1987 101),(R u57 Z2956 57),Z4134⟩,⟨(R (R (R Z775 u75 75) u80 80) u95 95),(R (R (R Z2222 u75 75) u105 105) u123 123),Z3454,(R (R (R Z775 u75 75) u80 80) u95 95)⟩,⟨(R u96 Z1213 96),Z2400,Z3864,(R u96 Z1213 96)⟩,⟨Z1775,(R u114 Z2685 114),(R Z4017 u90 90),Z1775⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
