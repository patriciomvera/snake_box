import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2722931 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 98966515908636) (lf 155653) (lf 155653)) (lf 1044931881915941000) (lf 14832771277) (lf 17248936145)) (node (node (lf 13490004101) (lf 17046986878) (lf 13490004101) (lf 13490004101)) (lf 12953460905) (lf 122610110881943) (lf 141304358772929)) (node (node (lf 14295474325) (lf 14362894422) (lf 14295474325) (lf 14295474325)) (lf 139100905971885) (lf 69825364418591) (lf 3522869)) (node (node (lf 52231030431771) (lf 138555109113976) (lf 52231030431771) (lf 52231030431771)) (lf 8412670172895966150788) (lf 130857454854310) (lf 3359079))) (node (node (node (lf 2483101701) (lf 11275583518) (lf 2483101701) (lf 2483101701)) (lf 7315267629) (lf 14027448519) (lf 679987)) (node (node (lf 112711552868493) (lf 17047027838) (lf 112711552868493) (lf 112711552868493)) (lf 103366241058964) (lf 16711885015) (lf 3252619)) (node (node (lf 14429642899) (lf 117661166649416) (lf 14429642899) (lf 14429642899)) (lf 140200686117051) (lf 122609976598687) (lf 3375433)) (node (lf 53330676293663) (lf 127008023109831) (lf 15638257833) (lf 3482023))) (node (node (node (lf 1105927) (lf 1376291) (lf 1105927) (lf 1105927)) (lf 1433647) (lf 123709085573321) (lf 8523849851)) (node (node (lf 114908697059469) (lf 12885426230) (lf 114908697059469) (lf 114908697059469)) (lf 4094124083) (lf 122060556427418) (lf 3227925)) (node (node (lf 14496727176) (lf 139652204838996) (lf 14496727176) (lf 14496727176)) (lf 141300197744817) (lf 1153045214564942040) (lf 3424597)) (node (lf 99517413531813) (lf 119311039013063) (lf 1941739) (lf 3416479))) (node (node (node (lf 11208417415) (lf 14362001443) (lf 11208417415) (lf 11208417415)) (lf 8781505959783715618958) (lf 5839151123) (lf 1720444884026638398)) (node (node (lf 10403111059) (lf 109964048269376) (lf 10403111059) (lf 10403111059)) (lf 68723570810925) (lf 9298154428528259072156) (lf 3309861)) (node (node (lf 33537319477275) (lf 15301697636) (lf 33537319477275) (lf 33537319477275)) (lf 46734412161093) (lf 1892455) (lf 3375457)) (node (lf 96218610196615) (lf 1794253) (lf 69826438291503) (lf 105562780467216)))) (node (node (node (node (lf 1106053) (lf 109961632350236) (lf 1106053) (lf 1106053)) (lf 1417379) (lf 15906480325) (lf 15638077617)) (node (node (lf 110512261177481) (lf 1376323) (lf 110512261177481) (lf 110512261177481)) (lf 3959873587) (lf 122060287959190) (lf 17249050849)) (node (node (lf 99516339626117) (lf 15302418532) (lf 99516339626117) (lf 99516339626117)) (lf 35738356244535) (lf 140202833862875) (lf 3211577)) (node (lf 122606218076303) (lf 56630687899719) (lf 1908841) (lf 3506535))) (node (node (node (lf 4630683653) (lf 10603749406) (lf 4630683653) (lf 4630683653)) (lf 7315234829) (lf 14966972615) (lf 2040021)) (node (node (lf 25840603766799) (lf 13087703092) (lf 25840603766799) (lf 25840603766799)) (lf 3691307031) (lf 16711885013) (lf 3416479)) (node (node (lf 118208171532435) (lf 13422649416) (lf 118208171532435) (lf 118208171532435)) (lf 140200551866527) (lf 9371950412022486253726) (lf 3490121)) (node (lf 10625612834976808796176) (lf 8486466157489704943750) (lf 16712016101) (lf 3506547))) (node (node (node (lf 2617368583) (lf 442403) (lf 2617368583) (lf 2617368583)) (lf 7449468967) (lf 123709085556937) (lf 8523833403)) (node (node (lf 936828446616682632) (lf 14227767350) (lf 936828446616682632) (lf 936828446616682632)) (lf 12819325083) (lf 139103053766869) (lf 3326235)) (node (node (lf 50029859676187) (lf 14362173526) (lf 50029859676187) (lf 50029859676187)) (lf 140750441922748) (lf 6913040483) (lf 3359063)) (node (lf 125906229469349) (lf 119310502109321) (lf 68726792429613) (lf 3359103))) (node (node (node (lf 1122313) (lf 15302156388) (lf 1122313) (lf 1122313)) (lf 1369121227842879504) (lf 1531270608053633044) (lf 140754603065534)) (node (node (lf 46731190509587) (lf 125357211287616) (lf 46731190509587) (lf 46731190509587)) (lf 106115557187765) (lf 69825498701915) (lf 3309863)) (node (node (lf 10478020867438799962124) (lf 139653278580836) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 55530236715013) (lf 57731273252903) (lf 3490145)) (node (lf 1035923583015338118) (lf 1925327) (lf 17114718439) (lf 116557896908816)))) (node (node (node (node (lf 1204359) (lf 125354795368476) (lf 1204359) (lf 1204359)) (lf 1532079) (lf 15906480269) (lf 1153052362329948336)) (node (node (lf 24740957921293) (lf 14362673238) (lf 24740957921293) (lf 24740957921293)) (lf 33538661834773) (lf 123709622509781) (lf 17249018049)) (node (node (lf 30238650327059) (lf 1925315) (lf 30238650327059) (lf 30238650327059)) (lf 69823350956087) (lf 123710025162911) (lf 3408193)) (node (lf 999886538786652302) (lf 56630687883271) (lf 66527500738633) (lf 3309933))) (node (node (node (lf 13221568645) (lf 117658348077086) (lf 13221568645) (lf 13221568645)) (lf 15906250925) (lf 14966972559) (lf 2072757)) (node (node (lf 96217938927759) (lf 123157382692916) (lf 96217938927759) (lf 96217938927759)) (lf 11437260579116744491030) (lf 16711885001) (lf 3383707)) (node (node (lf 14563860629) (lf 139651399532616) (lf 14563860629) (lf 14563860629)) (lf 1144019871287591070) (lf 1585320401457250336) (lf 3260747)) (node (lf 417827) (lf 57729796874311) (lf 16712016041) (lf 3424633))) (node (node (node (lf 79187223900077411688054791) (lf 548899) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 12819243183) (lf 15101206729) (lf 208915598884924)) (node (node (lf 936845489248239752) (lf 15435874358) (lf 936845489248239752) (lf 936845489248239752)) (lf 68723839311931) (lf 123709890928797) (lf 3522845)) (node (node (lf 102815008792731) (lf 139652339056726) (lf 102815008792731) (lf 102815008792731)) (lf 1597507) (lf 59930162520133) (lf 3490135)) (node (lf 125906229436549) (lf 8560226109437932765320) (lf 15906676941) (lf 3506559))) (node (node (node (lf 9731907719) (lf 1925155) (lf 9731907719) (lf 9731907719)) (lf 12953460911) (lf 14832803989) (lf 141304359002361)) (node (node (lf 46732801122309) (lf 136352327729216) (lf 46732801122309) (lf 46732801122309)) (lf 139100906021045) (lf 53332690001951) (lf 3260715)) (node (node (lf 121508719730829) (lf 138553901154406) (lf 121508719730829) (lf 121508719730829)) (lf 117111747322053) (lf 13208364209916567371814) (lf 3309923)) (node (lf 97318121808009) (lf 1679437) (lf 17114718383) (lf 126453501706256)))) (node (node (node (node (lf 1597587) (lf 138548935098396) (lf 1597587) (lf 1597587)) (lf 1417261) (lf 7449731143) (lf 1007699)) (node (node (lf 95117487743109) (lf 1376363) (lf 95117487743109) (lf 95117487743109)) (lf 11363464594523139899412) (lf 136904298930391) (lf 3162371)) (node (node (lf 47832446984199) (lf 16913031292) (lf 47832446984199) (lf 47832446984199)) (lf 69823216705567) (lf 140202699612375) (lf 3178821)) (node (lf 18144022470673) (lf 127007486189767) (lf 136904835916005) (lf 3260783))) (node (node (node (lf 11074183301) (lf 15771877406) (lf 11074183301) (lf 11074183301)) (lf 12684992653) (lf 53331750395977) (lf 2039929)) (node (node (lf 927837191354310790) (lf 15772057652) (lf 927837191354310790) (lf 927837191354310790)) (lf 8120705077) (lf 12765696389844703002650) (lf 3326221)) (node (node (lf 118757323341960) (lf 126458065109076) (lf 118757323341960) (lf 118757323341960)) (lf 4362592289) (lf 193520556703776) (lf 3178833)) (node (lf 1351717) (lf 12101532526851584983048) (lf 893035) (lf 3187075))) (node (node (node (lf 13355786375) (lf 13422362659) (lf 13355786375) (lf 13355786375)) (lf 16040452263) (lf 5839167571) (lf 2089087)) (node (node (lf 3422724115) (lf 16912449590) (lf 3422724115) (lf 3422724115)) (lf 35738221977629) (lf 121510330736797) (lf 3211553)) (node (node (lf 837756402579759250) (lf 136354475212896) (lf 837756402579759250) (lf 837756402579759250)) (lf 811075) (lf 13134568226422340206628) (lf 3440987)) (node (lf 56628540203047) (lf 647245) (lf 15906480301) (lf 10939924496))) (node (node (node (lf 110512261111943) (lf 16644333688) (lf 110512261111943) (lf 110512261111943)) (lf 106114751766673) (lf 1540282755446358038) (lf 141304358969569)) (node (node (lf 14295408787) (lf 13423370312) (lf 14295408787) (lf 14295408787)) (lf 106115557073053) (lf 69825364451415) (lf 3309875)) (node (node (lf 1302559) (lf 16912449643) (lf 1302559) (lf 1302559)) (lf 125907571875973) (lf 131407277777063) (lf 3424613)) (node (lf 1044931881915957412) (lf 5167947789) (lf 16040960233) (lf 139647641436176))))) (node (node (node (node (node (lf 155655) (lf 10469425180) (lf 155655) (lf 155655)) (lf 385059) (lf 15906513101) (lf 16040730801)) (node (node (lf 110512261111941) (lf 12080971828) (lf 110512261111941) (lf 110512261111941)) (lf 11879653521) (lf 122609976533143) (lf 17249050873)) (node (node (lf 12147925125) (lf 15033172035) (lf 12147925125) (lf 12147925125)) (lf 139100905971869) (lf 69825364353055) (lf 3424567)) (node (node (lf 86441664369572614550798358) (lf 139654620758136) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1630279) (lf 1071984270166769830) (lf 3408231))) (node (node (node (lf 4630585349) (lf 98966650126366) (lf 4630585349) (lf 4630585349)) (lf 4094009381) (lf 14966989007) (lf 1666398938913718322)) (node (node (lf 918828891648401540) (lf 12080037940) (lf 918828891648401540) (lf 918828891648401540)) (lf 3691405335) (lf 123709622493385) (lf 3293443)) (node (node (lf 10671546503) (lf 123158724870216) (lf 10671546503) (lf 10671546503)) (lf 106115691307167) (lf 140202699579551) (lf 3408201)) (node (lf 53328528777233) (lf 127008023044231) (lf 136904835915977) (lf 3359091))) (node (node (node (lf 1543577607) (lf 1376419) (lf 1543577607) (lf 1543577607)) (lf 3288719399) (lf 14027448521) (lf 8389615707)) (node (node (lf 97316511015049) (lf 548918) (lf 97316511015049) (lf 97316511015049)) (lf 94905178124558541550665754) (lf 123709890978005) (lf 3211543)) (node (node (lf 1269787) (lf 123159664394326) (lf 1269787) (lf 1269787)) (lf 141300197728433) (lf 1153045214564942032) (lf 3473749)) (node (lf 95119098552453) (lf 119310502125705) (lf 1958123) (lf 3441021))) (node (node (node (lf 13355901063) (lf 14362632278) (lf 13355901063) (lf 13355901063)) (lf 1450033) (lf 1744981) (lf 14093884496544365527102)) (node (node (lf 84672462880915) (lf 116561118134336) (lf 84672462880915) (lf 84672462880915)) (lf 68723570810909) (lf 9298167940976408625308) (lf 3326245)) (node (node (lf 33537051025429) (lf 15772450916) (lf 33537051025429) (lf 33537051025429)) (lf 55530505183301) (lf 57731273482279) (lf 3408225)) (node (lf 127005338443943) (lf 1925325) (lf 69826438094895) (lf 9664225296)))) (node (node (node (node (lf 1204357) (lf 116558702215196) (lf 1204357) (lf 1204357)) (lf 1532077) (lf 13758931085) (lf 1153052362330144976)) (node (node (lf 13490266249) (lf 1597608) (lf 13490266249) (lf 13490266249)) (lf 3691405331) (lf 118761685827734) (lf 17249050817)) (node (node (lf 117108525670533) (lf 15435874371) (lf 117108525670533) (lf 117108525670533)) (lf 69823350956091) (lf 123710025195679) (lf 3391803)) (node (lf 105014031999119) (lf 47833655336967) (lf 66527500755045) (lf 3539303))) (node (node (node (lf 9463472261) (lf 13087522846) (lf 9463472261) (lf 9463472261)) (lf 11879686309) (lf 16040714439) (lf 2039989)) (node (node (lf 43432789811215) (lf 109963242962996) (lf 43432789811215) (lf 43432789811215)) (lf 34638307680279) (lf 136904298930377) (lf 3449251)) (node (node (lf 118208171532423) (lf 15772221512) (lf 118208171532423) (lf 118208171532423)) (lf 140200551768223) (lf 1843297) (lf 3162443)) (node (lf 1335331) (lf 1646665) (lf 15638241481) (lf 3252619))) (node (node (node (lf 4764852231) (lf 1335350) (lf 4764852231) (lf 4764852231)) (lf 7449600047) (lf 14027432137) (lf 2072701)) (node (node (lf 7674638247921714299016) (lf 14362001462) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 104466222637210) (lf 121510733455517) (lf 3375389)) (node (node (lf 10404369013426366930962) (lf 15772336214) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 1153027620231151792) (lf 106993846205060452603936802) (lf 3408215)) (node (lf 125905424130181) (lf 128107668906121) (lf 13429720636300764741676) (lf 3383707))) (node (node (node (lf 40133315338247) (lf 15435874339) (lf 40133315338247) (lf 40133315338247)) (lf 106114751783081) (lf 1531270608053633044) (lf 140754602934462)) (node (node (lf 46732801122323) (lf 126456722931776) (lf 46732801122323) (lf 46732801122323)) (lf 106115557187741) (lf 53332690034719) (lf 3162411)) (node (node (lf 10478020865789331144716) (lf 15435915366) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 55531042086981) (lf 61029808365607) (lf 3514795)) (node (lf 97318121824421) (lf 1794243) (lf 16040911055) (lf 117657408552976)))) (node (node (node (node (lf 1335431) (lf 126454307012636) (lf 1335431) (lf 1335431)) (lf 1925295) (lf 5436465223) (lf 1153052362061512880)) (node (node (lf 42333143965709) (lf 15033761888) (lf 42333143965709) (lf 42333143965709)) (lf 4094074917) (lf 119311441764553) (lf 141303956119745)) (node (node (lf 47832446984211) (lf 16643981379) (lf 47832446984211) (lf 47832446984211)) (lf 69823350956079) (lf 140202833862863) (lf 3506497)) (node (lf 999903581552459926) (lf 98530627489893313900199942) (lf 1621361843598311524) (lf 3342701))) (node (node (node (lf 10000375941) (lf 123155906297886) (lf 10000375941) (lf 10000375941)) (lf 12684992677) (lf 16040714383) (lf 1876181)) (node (node (lf 113810124972175) (lf 125356405981236) (lf 113810124972175) (lf 113810124972175)) (lf 4362526773) (lf 9150593986187843240136) (lf 3522823)) (node (node (lf 14563860617) (lf 117661971955796) (lf 14563860617) (lf 14563860617)) (lf 1144019321196232862) (lf 193520556818464) (lf 3293515)) (node (lf 811043) (lf 57729796874309) (lf 15638012073) (lf 3449251))) (node (node (node (lf 9597689991) (lf 1597475) (lf 9597689991) (lf 9597689991)) (lf 16040468655) (lf 14027399313) (lf 1711436586065690684)) (node (node (lf 1204243) (lf 876598) (lf 1204243) (lf 1204243)) (lf 68723570860085) (lf 139103322218701) (lf 3359007)) (node (node (lf 120407194837147) (lf 125359358771296) (lf 120407194837147) (lf 120407194837147)) (lf 565315) (lf 59930162520101) (lf 3539287)) (node (lf 8412490009117514285188) (lf 8560262138234951729288) (lf 15906676909) (lf 3539327))) (node (node (node (lf 110510650499207) (lf 1335403) (lf 110510650499207) (lf 110510650499207)) (lf 11879702673) (lf 990910679573102740) (lf 17249067261)) (node (node (lf 10182836931262867980292) (lf 138551351017536) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 106115557138605) (lf 69825498701903) (lf 3309867)) (node (node (lf 846763051944411276) (lf 139653412798566) (lf 846763051944411276) (lf 846763051944411276)) (lf 125907840344261) (lf 13208337187768711561254) (lf 3342691)) (node (lf 128104447385737) (lf 5436448837) (lf 140203773452495) (lf 15771762704)))) (node (node (node (node (lf 873787397950718084) (lf 139648446742556) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288703013) (lf 5302181903) (lf 1007667)) (node (node (lf 112709673787525) (lf 1925288) (lf 112709673787525) (lf 112709673787525)) (lf 103915996881045) (lf 15101272279) (lf 3187075)) (node (node (lf 10256632915856606773254) (lf 17046683715) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 69823216672815) (lf 122610245099679) (lf 3227973)) (node (lf 35736342749213) (lf 127008023060679) (lf 128108608659657) (lf 3285391))) (node (node (node (lf 13221666949) (lf 136350046027806) (lf 13221666949) (lf 13221666949)) (lf 15906349229) (lf 53331750395921) (lf 25233924200)) (node (node (lf 1187857) (lf 136351522422836) (lf 1187857) (lf 1187857)) (lf 171528109342772) (lf 14967087323) (lf 3244303)) (node (node (lf 14496743572) (lf 15772319828) (lf 14496743572) (lf 14496743572)) (lf 4362575905) (lf 123709890961617) (lf 3293521)) (node (lf 55528894341157) (lf 12101532530700077023240) (lf 909419) (lf 3219847))) (node (node (node (lf 10134610055) (lf 13423108168) (lf 10134610055) (lf 10134610055)) (lf 12819226767) (lf 6107603027) (lf 1720444884832075870)) (node (node (lf 1812127763) (lf 17046683702) (lf 1812127763) (lf 1812127763)) (lf 68723839311925) (lf 9298167940976811344076) (lf 3178789)) (node (node (lf 981886983818403986) (lf 138553498501216) (lf 981886983818403986) (lf 981886983818403986)) (lf 1614019) (lf 13134550210374361710628) (lf 3490139)) (node (lf 56628003266567) (lf 12175328519692063703106) (lf 9298226494919463764140) (lf 11275468816))) (node (node (node (lf 9731907717) (lf 16912449571) (lf 9731907717) (lf 9731907717)) (lf 12953460909) (lf 1540278906820018198) (lf 141304358969537)) (node (node (lf 99516339626131) (lf 14227767363) (lf 99516339626131) (lf 99516339626131)) (lf 139101174472877) (lf 52232909938719) (lf 3375413)) (node (node (lf 34636831121435) (lf 16913358972) (lf 34636831121435) (lf 34636831121435)) (lf 117111747289221) (lf 128108608413863) (lf 3457381)) (node (lf 8560081976655523119240) (lf 7315496973) (lf 16040960209) (lf 86871887822876))))) (node (node (node (node (node (lf 286727) (lf 105563585773596) (lf 286727) (lf 286727)) (lf 10994736881380318609442) (lf 14027432077) (lf 15906513073)) (node (node (lf 11342585993) (lf 1376310) (lf 11342585993) (lf 11342585993)) (lf 12953460881) (lf 122060287959238) (lf 141304224751841)) (node (node (lf 14295408773) (lf 15033983072) (lf 14295408773) (lf 14295408773)) (lf 9298010295745849426076) (lf 105785658228184424664121374) (lf 3506487)) (node (node (lf 86441664369572614550798350) (lf 139654889193596) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 47834058006599) (lf 127558852591782) (lf 3424615))) (node (node (node (lf 2483134469) (lf 10603642910) (lf 2483134469) (lf 2483134469)) (lf 7315234853) (lf 16040730831) (lf 2072825)) (node (node (lf 918828892453732493) (lf 105565196386356) (lf 918828892453732493) (lf 918828892453732493)) (lf 4228309031) (lf 15101272277) (lf 3326211)) (node (node (lf 14429708439) (lf 125357748158536) (lf 14429708439) (lf 14429708439)) (lf 140200686117039) (lf 9371954918371161194702) (lf 3424585)) (node (lf 53330676293661) (lf 7896134315035445444742) (lf 136904835915945) (lf 3391859))) (node (node (node (lf 4764803079) (lf 12080021539) (lf 4764803079) (lf 4764803079)) (lf 4228259887) (lf 15101206735) (lf 8389615675)) (node (node (lf 114908697059465) (lf 1597494) (lf 114908697059465) (lf 114908697059465)) (lf 12819341499) (lf 139103322218715) (lf 3244315)) (node (node (lf 17044376608787) (lf 125358687682646) (lf 17044376608787) (lf 17044376608787)) (lf 106115624304816) (lf 1153045214564909264) (lf 3490133)) (node (lf 125905692598437) (lf 128106595147913) (lf 1941613) (lf 3506557))) (node (node (node (lf 13356032135) (lf 15033720928) (lf 13356032135) (lf 13356032135)) (lf 35737416622097) (lf 186922681647172) (lf 140203773386943)) (node (node (lf 1220629) (lf 117660629778496) (lf 1220629) (lf 1220629)) (lf 68723570745373) (lf 1826911) (lf 3211559)) (node (node (lf 33537319477269) (lf 136354743648356) (lf 33537319477269) (lf 33537319477269)) (lf 55531042054213) (lf 61029942616135) (lf 3440993)) (node (lf 127004935774343) (lf 1695939) (lf 13503516619794991923246) (lf 13087408144)))) (node (node (node (node (lf 1335429) (lf 117658213859356) (lf 1335429) (lf 1335429)) (lf 1925293) (lf 15906611405) (lf 1153052362330144944)) (node (node (lf 7379454313395251101828) (lf 13423149128) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 92484965266054652776169490) (lf 999917878962077846) (lf 141304224555201)) (node (node (lf 7822230220957683957892) (lf 15436636262) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 35738356211759) (lf 123710025162959) (lf 3178813)) (node (lf 122606218043535) (lf 56629748359175) (lf 57731273498697) (lf 3260777))) (node (node (node (lf 10000343173) (lf 109961766567966) (lf 10000343173) (lf 10000343173)) (lf 12685025453) (lf 13893165199) (lf 2072805)) (node (node (lf 9961593105863934074886) (lf 116560312827956) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 30239992635415) (lf 15101272265) (lf 3514795)) (node (node (lf 963857191810515078) (lf 136352864600136) (lf 963857191810515078) (lf 963857191810515078)) (lf 864796144299262110) (lf 53332689952801) (lf 3195211)) (node (lf 303139) (lf 44535120453701) (lf 15638241449) (lf 3375481))) (node (node (node (lf 2617434119) (lf 12885426211) (lf 2617434119) (lf 2617434119)) (lf 7449468943) (lf 15101206733) (lf 208915598884972)) (node (node (lf 936845489248256140) (lf 15033172022) (lf 936845489248256140) (lf 936845489248256140)) (lf 1548349) (lf 139103053766813) (lf 3440925)) (node (node (lf 10404369013426501148690) (lf 136353804124246) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 140750441922736) (lf 1876069) (lf 3424599)) (node (lf 99517413499013) (lf 8560262142083443769540) (lf 13429788191944845393964) (lf 3408255))) (node (node (node (lf 1188959098322862084) (lf 15436374118) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 11879702697) (lf 186922681532436) (lf 1153061708313116862)) (node (node (lf 46731190509573) (lf 12885778496) (lf 46731190509573) (lf 46731190509573)) (lf 139101174472891) (lf 53332690001999) (lf 3195179)) (node (node (lf 10478020867438799912972) (lf 15772467302) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 55531042021381) (lf 61029808136231) (lf 3539297)) (node (lf 97318121824393) (lf 1925339) (lf 16040911023) (lf 123154966773776)))) (node (node (node (node (lf 1597575) (lf 15771861020) (lf 1597575) (lf 1597575)) (lf 1925307) (lf 7449747535) (lf 1153051262549885104)) (node (node (lf 9887797121270329483268) (lf 15302197348) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 4094074901) (lf 14564384981) (lf 17248821441)) (node (node (lf 30238650327047) (lf 16644595832) (lf 30238650327047) (lf 30238650327047)) (lf 69823350956063) (lf 123710025097375) (lf 3522881)) (node (lf 999903581552427150) (lf 98531217785703672605851654) (lf 1621361843598295112) (lf 3211631))) (node (node (node (lf 11074117765) (lf 125354929586206) (lf 11074117765) (lf 11074117765)) (lf 11611185293) (lf 1712209) (lf 1876149)) (node (node (lf 96217938911367) (lf 126455917625396) (lf 96217938911367) (lf 96217938911367)) (lf 8120623157) (lf 1794139) (lf 3211529)) (node (node (lf 14563844233) (lf 123159530176596) (lf 14563844233) (lf 14563844233)) (lf 1581121) (lf 1585320401457250336) (lf 3342667)) (node (lf 1351843) (lf 12101532530700077023300) (lf 136904835670185) (lf 3506553))) (node (node (node (lf 10134560903) (lf 1335363) (lf 10134560903) (lf 10134560903)) (lf 12819226791) (lf 15101206673) (lf 208915598770236)) (node (node (lf 1543675923) (lf 1925174) (lf 1543675923) (lf 1543675923)) (lf 68723570860061) (lf 123709890863261) (lf 3440927)) (node (node (lf 102814874558611) (lf 126458870415456) (lf 102814874558611) (lf 102814874558611)) (lf 581699) (lf 59930430971973) (lf 3359067)) (node (lf 8412526040113556504708) (lf 8560262142083443769480) (lf 16980484301) (lf 85771570872336))) (node (node (node (lf 11342520455) (lf 1925283) (lf 11342520455) (lf 11342520455)) (lf 106114751766697) (lf 1761367) (lf 141304359002305)) (node (node (lf 10537312403) (lf 139650862661696) (lf 10537312403) (lf 10537312403)) (lf 106115557138589) (lf 53332689936415) (lf 3326251)) (node (node (lf 990895282651873428) (lf 16643981419) (lf 990895282651873428) (lf 990895282651873428)) (lf 125908377215173) (lf 13208364209916567142438) (lf 3375461)) (node (lf 128104984289417) (lf 7315529805) (lf 140203773452463) (lf 136349106503696)))) (node (node (node (node (lf 1089541) (lf 10603487262) (lf 1089541) (lf 1089541)) (lf 4094042157) (lf 7449862223) (lf 811091)) (node (node (lf 95118293082253) (lf 16644374648) (lf 95118293082253) (lf 95118293082253)) (lf 12685058197) (lf 136903762043081) (lf 3195139)) (node (node (lf 10256777044238822162438) (lf 17047249022) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 69823216672799) (lf 140202699612319) (lf 3211591)) (node (lf 53328528793629) (lf 118210990497927) (lf 16712016103) (lf 3309935))) (node (node (node (lf 13221798021) (lf 138549069316126) (lf 13221798021) (lf 13221798021)) (lf 15906218125) (lf 53331750363153) (lf 17249018073)) (node (node (lf 82209907429036952849072140) (lf 138550545711156) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1531963) (lf 14832853147) (lf 3522833)) (node (node (lf 118757323341960) (lf 136353669906516) (lf 118757323341960) (lf 118757323341960)) (lf 11806208975238779502624) (lf 141302345474257) (lf 3375445)) (node (lf 55528894275589) (lf 12101532530700077006856) (lf 876643) (lf 3375485))) (node (node (node (lf 11208351879) (lf 14227767331) (lf 11208351879) (lf 11208351879)) (lf 16040583343) (lf 5704933395) (lf 1720444884832075838)) (node (node (lf 10134659219) (lf 12885450816) (lf 10134659219) (lf 10134659219)) (lf 68723839311917) (lf 9298167940976811344028) (lf 3195173)) (node (node (lf 1286173) (lf 139653010145376) (lf 1286173) (lf 1286173)) (lf 1630403) (lf 13134568226422339960868) (lf 3211615)) (node (lf 56628540137479) (lf 1695949) (lf 1957999) (lf 98965710602256))) (node (node (node (lf 92918464454789) (lf 16912769148) (lf 92918464454789) (lf 92918464454789)) (lf 11879686289) (lf 1540282755446259734) (lf 17249067233)) (node (node (lf 10537312389) (lf 14228676692) (lf 10537312389) (lf 10537312389)) (lf 139101174472861) (lf 69825364451359) (lf 3424565)) (node (node (lf 34636696870935) (lf 17046683755) (lf 34636696870935) (lf 34636696870935)) (lf 7822338331541218279556) (lf 131407143297191) (lf 3506533)) (node (lf 1044928033423917192) (lf 12249124497688531337228) (lf 16040927441) (lf 10940022812))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 13087506460) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1433773) (lf 14832738501) (lf 17248886993)) (node (node (lf 13490069641) (lf 12886278208) (lf 13490069641) (lf 13490069641)) (lf 3691421747) (lf 999917878962077846) (lf 141304224751809)) (node (node (lf 14295670933) (lf 15301640259) (lf 14295670933) (lf 14295670933)) (lf 1564735) (lf 123710025195735) (lf 3522871)) (node (lf 86441664369572614550765582) (lf 56630151028807) (lf 130857387475110) (lf 3457383))) (node (node (node (lf 2483200005) (lf 105563719991326) (lf 2483200005) (lf 2483200005)) (lf 7315365933) (lf 14027448463) (lf 2040037)) (node (node (lf 918828892453707908) (lf 12080144436) (lf 918828892453707908) (lf 918828892453707908)) (lf 4228309015) (lf 14564368585) (lf 3350935)) (node (node (lf 14429642887) (lf 126457259802696) (lf 14429642887) (lf 14429642887)) (lf 140200686117023) (lf 9371954918371161129118) (lf 3457353)) (node (lf 53330676293649) (lf 8486430125394151096454) (lf 128108608430249) (lf 3424627))) (node (node (node (lf 1543626759) (lf 12080930868) (lf 1543626759) (lf 1543626759)) (lf 7449485359) (lf 14027448465) (lf 8523833435)) (node (node (lf 792713258540826760) (lf 13422362678) (lf 792713258540826760) (lf 792713258540826760)) (lf 12685107355) (lf 123709890977949) (lf 3277083)) (node (node (lf 32437673631771) (lf 126458199326806) (lf 32437673631771) (lf 32437673631771)) (lf 1153027620231151792) (lf 1153045214430691536) (lf 3539285)) (node (lf 99517145063557) (lf 114912455598217) (lf 68726792429645) (lf 3539325))) (node (node (node (lf 7305658333200028598407) (lf 15301640227) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 35737416605713) (lf 186922681647124) (lf 140754603065566)) (node (node (lf 29139004465171) (lf 123158187999296) (lf 29139004465171) (lf 29139004465171)) (lf 95507501207548606221221916) (lf 53332690034775) (lf 3227943)) (node (node (lf 10478020867438799962132) (lf 138553766936676) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 46734143692805) (lf 61029942616103) (lf 3473761)) (node (lf 783718705347707014) (lf 1794255) (lf 13503584176538449985582) (lf 109960827043856)))) (node (node (node (node (lf 1597573) (lf 123155772080156) (lf 1597573) (lf 1597573)) (lf 1433763) (lf 14832738445) (lf 1071986469257216176)) (node (node (lf 15944059559941) (lf 14228455508) (lf 15944059559941) (lf 15944059559941)) (lf 1482805) (lf 122060220711062) (lf 17249018081)) (node (node (lf 1237015) (lf 1925187) (lf 1237015) (lf 1237015)) (lf 35738356211743) (lf 140202833862871) (lf 3350935)) (node (lf 855771350710796430) (lf 56630687948871) (lf 66527500755017) (lf 3178861))) (node (node (node (lf 11074084997) (lf 116558836432926) (lf 11074084997) (lf 11074084997)) (lf 11879686285) (lf 16040845519) (lf 2072789)) (node (node (lf 87420906365063) (lf 117659824472116) (lf 87420906365063) (lf 87420906365063)) (lf 34638307581975) (lf 16711950553) (lf 3547567)) (node (node (lf 10134659209) (lf 138551887888456) (lf 10134659209) (lf 10134659209)) (lf 1144019871287689374) (lf 193520556818512) (lf 3244363)) (node (lf 319523) (lf 57729259987013) (lf 16712016073) (lf 3408249))) (node (node (node (lf 4764917767) (lf 12886237248) (lf 4764917767) (lf 4764917767)) (lf 11879702695) (lf 14027432081) (lf 1711436586065690684)) (node (node (lf 936845489248256136) (lf 15301640246) (lf 936845489248256136) (lf 936845489248256136)) (lf 35738222026805) (lf 123709890928845) (lf 3490077)) (node (node (lf 87421711769747) (lf 138552827412566) (lf 87421711769747) (lf 87421711769747)) (lf 140750441906352) (lf 57731139264549) (lf 3473751)) (node (lf 125906229502117) (lf 7969930299079227113608) (lf 16980484325) (lf 3441023))) (node (node (node (lf 1188989884648439812) (lf 876579) (lf 1188989884648439812) (lf 1188989884648439812)) (lf 106114751783057) (lf 121510330671253) (lf 140203706269886)) (node (node (lf 46732801187861) (lf 15772155968) (lf 46732801187861) (lf 46732801187861)) (lf 103916399665309) (lf 69825498701911) (lf 3244331)) (node (node (lf 103914386137229) (lf 136354877866086) (lf 103914386137229) (lf 103914386137229)) (lf 97926681079912863791333380) (lf 13208364209916567371846) (lf 3228003)) (node (lf 128104447402121) (lf 1053962173398220994) (lf 17114718415) (lf 125353990062096)))) (node (node (node (node (lf 1335443) (lf 136349911810076) (lf 1335443) (lf 1335443)) (lf 1053944579064430754) (lf 6375989319) (lf 1007715)) (node (node (lf 86321394720901) (lf 15436415078) (lf 86321394720901) (lf 86321394720901)) (lf 33538661720085) (lf 123709622509769) (lf 9482770506747171569856)) (node (node (lf 47832447049751) (lf 16912449603) (lf 47832447049751) (lf 47832447049751)) (lf 69823216705591) (lf 140202833862815) (lf 3547567)) (node (lf 8191210140077751713934) (lf 118211393167559) (lf 15638257893) (lf 3244399))) (node (node (node (lf 13221601413) (lf 126454441230366) (lf 13221601413) (lf 13221601413)) (lf 15906218149) (lf 53331750412361) (lf 1745077)) (node (node (lf 927837190414786694) (lf 12080472116) (lf 927837190414786694) (lf 927837190414786694)) (lf 8120705079) (lf 8255168603) (lf 3178765)) (node (node (lf 10067542152) (lf 125358553464916) (lf 10067542152) (lf 10067542152)) (lf 35738356260897) (lf 1585320401457250336) (lf 3391821)) (node (lf 1368227) (lf 12101424440460528091144) (lf 1925227) (lf 3539321))) (node (node (node (lf 11208302727) (lf 1597603) (lf 11208302727) (lf 11208302727)) (lf 11745419407) (lf 8265082710607389065360) (lf 1153060608667254972)) (node (node (lf 1812111379) (lf 16643981366) (lf 1812111379) (lf 1812111379)) (lf 35738221977645) (lf 139103053717709) (lf 3522847)) (node (node (lf 102815008776339) (lf 15772418144) (lf 102815008776339) (lf 102815008776339)) (lf 680003) (lf 13134568226422340206660) (lf 3391835)) (node (lf 1368103) (lf 8560262142083443753096) (lf 16980484269) (lf 86871082516496))) (node (node (node (lf 13490004103) (lf 16643981347) (lf 13490004103) (lf 13490004103)) (lf 11879686313) (lf 1540282755446358086) (lf 17249067257)) (node (node (lf 12147925139) (lf 13422362691) (lf 12147925139) (lf 12147925139)) (lf 139101174472885) (lf 69825498701855) (lf 3309873)) (node (node (lf 990895282651824268) (lf 16644923512) (lf 990895282651824268) (lf 990895282651824268)) (lf 117111478853765) (lf 131407277777095) (lf 3391845)) (node (lf 792726454291169416) (lf 7315497029) (lf 9372022478413690945710) (lf 138548129792016)))) (node (node (node (node (lf 1409359877) (lf 10940039198) (lf 1409359877) (lf 1409359877)) (lf 3288702989) (lf 7449731087) (lf 811059)) (node (node (lf 112710479126669) (lf 16912810108) (lf 112710479126669) (lf 112710479126669)) (lf 12148056213) (lf 14564384969) (lf 3227907)) (node (node (lf 10671546515) (lf 116561655005256) (lf 10671546515) (lf 10671546515)) (lf 106115691405471) (lf 140202699579599) (lf 3227975)) (node (lf 53328528793617) (lf 127007083520135) (lf 15638257865) (lf 3342703))) (node (node (node (lf 7231862348606289805445) (lf 139648580960286) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8707709976289488437388) (lf 12396576851988690042896) (lf 140754200363224)) (node (node (lf 82209907429036952849072136) (lf 139650057355316) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 4228358203) (lf 14967070875) (lf 3178773)) (node (node (lf 14496743560) (lf 138552693194836) (lf 14496743560) (lf 14496743560)) (lf 141300197744829) (lf 9445746397716005191888) (lf 3391829)) (node (lf 10773132750418740527108) (lf 110514274869385) (lf 1007723) (lf 3391869))) (node (node (node (lf 13355835527) (lf 14228414548) (lf 13355835527) (lf 13355835527)) (lf 16040452239) (lf 6107619411) (lf 1720444884831944766)) (node (node (lf 10403094675) (lf 13087801408) (lf 10403094675) (lf 10403094675)) (lf 68723839311901) (lf 9298167940976811278492) (lf 3227941)) (node (node (lf 18143888236565) (lf 126459138850916) (lf 18143888236565) (lf 18143888236565)) (lf 1613893) (lf 1062977070777794724) (lf 3318163)) (node (lf 10846928735012479320070) (lf 1679555) (lf 69826438291535) (lf 9664118800))) (node (node (node (lf 11342520453) (lf 17046683683) (lf 11342520453) (lf 11342520453)) (lf 106114751733905) (lf 122610110881991) (lf 17249067201)) (node (node (lf 12147990677) (lf 14362001475) (lf 12147990677) (lf 12147990677)) (lf 103915996946589) (lf 69825364418639) (lf 3506485)) (node (node (lf 52228882915351) (lf 17047576702) (lf 52228882915351) (lf 52228882915351)) (lf 8412634141899923931268) (lf 130857454854342) (lf 3539301)) (node (lf 1044931881915957384) (lf 14027432133) (lf 16040927409) (lf 11275567132))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11da4c3c2b71109 0x13b423b49898712 0x71c150498b871e 0x190432f41098212) (w 0x11e24c7c31d131b 0x8d40b9499188b2 0x186423249938466 0xc9410b49958c9a)) (q (w 0x186432f49978642 0x266e2d383d09333 0x1dda4cec6810a8d 0x18dc1c0499f8f82) (w 0x147c24249a18c6a 0x26963e587489347 0x13dc4c747218e42 0x26a63e087be934f))) (q (q (w 0x26b632689ab8ec6 0x7b41a249af8a66 0x26c612f80b683db 0x119a4d9c62108f1) (w 0x49424449b588b2 0x26e63e587c8936f 0x26f632f89bb8f7a 0x190428089bf8ca2)) (q (w 0x270e08b847a9383 0x173c45949c588b2 0x18c44c049c7917a 0x239a4e5c62b1393) (w 0x23ca342c6870d0a 0x1a16342895b0d26 0xc7e18f8323042d 0x247a4e6c5490add)))) (q (q (q (w 0x24f24e7c4a90962 0x27464e7892d094e 0x274e25884af1245 0x274c4ac84ad1259) (w 0x22ac25388ac93ab 0x1f243e587ac93af 0x1d243e5873c93b3 0x1bf43d986cc93b7)) (q (w 0x1ac43d1862293bb 0x19ec33888f28f47 0x261434388f48ce3 0x1eec39646718ce2) (w 0x223c25288928d0f 0x27863e5876093bf 0x279629b89e38f92 0x15024f3c9db08d1))) (q (q (w 0x129c49a49e98d02 0x129448f49eb9246 0x1bf24f5c9eb095a 0x1d8c29a49ed8f66) (w 0x148c24449ef8d52 0x27c64578823117e 0x27ce35687690a6d 0x27d6491849f1285)) (q (w 0x27d424d84ad1241 0x27de193866a93eb 0x26044c1867511e1 0x1e843a746718ce2) (w 0x16d431f49f98f0e 0x27f630e855a93f7 0x1d8c4ffc7c10e7d 0x280e3b085309403))))) (q (q (q (q (w 0x14c44f0c9e10e91 0x1aa43b18538940b 0x277414c4a078e7e 0x1ac450149dd82da) (w 0x278423b4a038f02 0x1ac43e486609413 0xe6c2c24a0b8ec2 0x283e3b58768941b)) (q (w 0x122a4f7c9ef0e7d 0x190432d4a118736 0x28563d987409427 0x285e0b6846b0d9a) (w 0x196a50cc5110911 0x27bc2364a1b8c32 0x238425688e693df 0x287e320865c943b))) (q (q (w 0x85a246c39d0919 0x6d40e081c912c6 0x288e188865e9443 0x1b0c08d4a258c82) (w 0x289e2d7863e8237 0x28a640081071015 0x22ea515c275042d 0x2502516c8ab0962)) (q (w 0x28be42f893b132e 0xd3a518c37108e5 0x11442a34a338502 0x223c0838882946b) (w 0x247c08388aa946f 0x28ee31288bc9473 0x41c49e4a3d8c56 0x1ab43674a3f9176)))) (q (q (q (w 0x1894317893c8d9f 0x18c431788ac9483 0x1bcc3af87329487 0x22ea522c20507b6) (w 0x22aa523c6310c4a 0x18ac4414a498c56 0x29361ce801a9497 0x1832527c1c10541)) (q (w 0x432528c5cf0be2 0xc9c1a64a5381be 0x81435386f494ab 0x295e29189b68deb) (w 0x28a407f81011159 0xf4c1ff83d49453 0x296e115821694b3 0x245643c89150035))) (q (q (w 0x297624f84b11299 0x297449684a11241 0x1dec3d0874294bf 0x122a531c46914c3) (w 0x18842354a65873a 0x281c2364a678532 0x29a63b58744940f 0x802526c35d1499)) (q (w 0x6dc0fe4a6b8502 0x1ecc3d84a6d836a 0x29c64ff87ae94df 0x1e02288c511090d) (w 0x191c32f47818f96 0x29d62d98a6c94e7 0x81253bc5cf0c19 0x95419946f38de6)))))) (q (q (q (q (q (w 0x7940ff4a79858a 0x10243054a7b8b4e 0x12ec20383ee8813 0x29f62a285470852) (w 0x80253fca710c75 0xd32540c2750382 0x3fc0a04a838502 0x207c415801a950b)) (q (w 0x20ae11b860c903f 0x7fa543c5b30402 0x2a2e2d98a898502 0x1f0a546c2fd069d) (w 0x13645184a8f8f66 0x2a4e0d185349523 0x2a5612a824f0689 0x2a5e07e80f50035))) (q (q (w 0x1e5254cc0fd0281 0x1794343c3db0d0e 0x2a763d9874c9537 0x1ecc3924a9f8f9e) (w 0xeec550c7650e4b 0x1ecc3814aa38a6e 0x2a963d5869e8e07 0x85a553c0070dde)) (q (w 0x1cba178c2f10602 0xc061ed8007154a 0x19424d6c9ad0a5d 0x1942552c6a90f7e) (w 0x2aae29c8aa99356 0x11da556c7ab0e5d 0x1f043914aaf89de 0x1f41004ab18e7e)))) (q (q (q (w 0x2ace4f1865e80fb 0x1caa352c6a70d49 0x1a9e1ed86b70f72 0x1ddc232861d0aad) (w 0x14ba35bc6a90e7e 0x13dc3bbc7d1141e 0x26943de4ab5934e 0x2ae63b58750956f)) (q (w 0xcdc4c647058e0a 0x1ef43e785330ca2 0x1d3435886ab0ec2 0x190422c84770e92) (w 0x2aee320864c866f 0x194255ec0ef08cd 0x26ac29c4abf8c82 0x199c23f863e9357))) (q (q (w 0x2b0e3de86509583 0x2382504ca090a65 0x11da562c8e906ca 0x2aa42994ac788b2) (w 0x184c118860a9593 0x2b364f085329597 0x2b2e3058acb0bb5 0x1832394c76b0e51)) (q (w 0xbe418f4acf8b8a 0x1192568c34f069a 0x28543e14ad386ca 0x119a56bc46d15ab) (w 0x1d1456cc6510c32 0x1bfc35586ad0f86 0x1a7c00346ad8dfa 0x1d04233469f8d42))))) (q (q (q (q (w 0x276c55746a18d56 0xd1a355c45908ce 0x182a37ec255049e 0x189c44a4745886a) (w 0x184c20185da95b7 0xb343284add8c1a 0x22ac1b288b295bf 0x2b8e37a879e95c3)) (q (w 0x2b964678365118d 0x11b2573c3f70c99 0x10f43ee4ae981ca 0x2bb6357870695d7) (w 0x2292577c1e3042d 0x1a444434af18d22 0x1abe357870095e7 0x2492380c6911181))) (q (q (w 0x81257ac36d06ce 0x2a8429c4aa7954e 0x1a4433b88f49543 0x1bbe377820495ef) (w 0xf6a57ccad508cd 0xba410b472f8e5e 0xbfc177821695f7 0x2bf60db81e685df)) (q (w 0x1efc23286190ca1 0x1302354c6a90e7e 0x1c9a3dfc51d02a6 0x186c32f47278f42) (w 0x1a6c34c800695ff 0x1a6e16683448d33 0x19ba19bc4ef066d 0x1d2423d4b018a3a)))) (q (q (q (w 0x1ac6233873d0d62 0x2c0e2778acd155d 0x2b8a582c459155d 0x197c12585e50616) (w 0x13bc4504b078cb6 0x53c0714b099122 0x2c36194866e9617 0x4da587c625113d)) (q (w 0xacc4424b11821e 0x2c5604280ce9627 0x236a58bc6830c25 0x54c0ba4b198566) (w 0x1f2c39e84649637 0x26145828b1d8e92 0xe941b284290cce 0xe0c31f84b1125e))) (q (q (w 0x15f42bd806506ba 0x253c22c862712ce 0x2c7e3128629127e 0x18fa590c4b10c7d) (w 0x15ec58f8b238942 0x2c9634888f2963f 0x1894593c8d90566 0x24c258fcb1f147a)) (q (w 0x19443208af30116 0x119c232829506ca 0x23d2594c7bd0e7a 0x1d245828b2b8d22) (w 0xacc22c8b290f96 0x2cb6087813e9653 0x2cc622c8b2f88f6 0xa5432886411655))))))) (q (q (q (q (q (q (w 0x1f2c3de873d08ce 0xacc5948b310e92 0x4ea594c4590c7a 0x1f2c5614b31952e) (w 0x2c143558749052a 0xe0c59489690c82 0x1a444724b298c4e 0x2ca658f8b290566)) (q (w 0x2cce159869111c5 0x2cca594c6291652 0x2b5c3284b338c52 0x2b1440282e301de) (w 0x2cc434882b30c4e 0x6dc1ae80650c7a 0x19041598af6966b 0x2cce5998125166a))) (q (q (w 0x1904595c2b31655 0x21454b87d4966b 0x67c087813f0276 0x14cc15882e315e6) (w 0x1ef43b087070ca2 0x1f243e987cb0e2e 0x75c27b89a7063a 0x18f4032835d036e)) (q (w 0x1a444134707850e 0xacc59a8af70e0e 0x2c7c594839b1666 0xb6c0d08ac88e0f) (w 0x1f2632084f70e02 0x1d0440180ef08d9 0x4943d98ae51662 0x194446587c30736)))) (q (q (q (w 0x209438082db066e 0x232446d86410f92 0xd741c181b70e0e 0x18a43138b1f00ca) (w 0x67456447018c7a 0x23923a0c2e30e0f 0x6cc57147c98566 0x105412586230bca)) (q (w 0x16e411382d30522 0x1944297865b131a 0x1d843e787a90c9a 0x1f2c3d9876b0f7a) (w 0x1aac3a4874d0ea2 0x13bc3208459160a 0x1d4621c852e8e9b 0x5023d4c257016d))) (q (q (w 0x2b8e2588a978116 0x2cba57bc10f08f5 0x2ca639f87c10e96 0x2012597c2b3118d) (w 0x1d2c23d4b3385c6 0xac4382847a966b 0x2cde31488c88e0b 0x50259cc2b31191)) (q (w 0x189c4744b3b80fe 0x1c0633b8700967b 0x2cfe16f81a51591 0x122459884e51002) (w 0x26642324b31824a 0x1dac3e087d10e7e 0x68429987690ec6 0x2cc441184f7062a))))) (q (q (q (q (w 0xd740db862715c2 0x18ac45f864100ca 0x18ac33b8af10942 0x1cfc31488ac8e7f) (w 0x1c0458f839b0c56 0x1da633b88be8e7f 0x22b458f8383066e 0x1c0439f88af0c52)) (q (w 0x2bea380c70115e2 0x45c417473f85e6 0x2bee1418b1495e3 0x22fa380c62b0e01) (w 0x68c5644b159632 0x2d062778b318c82 0xfa41ee84211595 0x189c25084b1074a))) (q (q (w 0x15ec032835d0c7e 0x1c0458f864b0afa 0x2574257863e8e03 0x199c21483a4963f) (w 0xd7431f8ac10962 0x15f43808065163e 0x18ac58a457b8af6 0x1c044ae869311ea)) (q (w 0x2b54232457d8af6 0x22c2560c3650caa 0x239c46682b30c56 0x19e4380867b162b) (w 0x1dd22bdc57b0afa 0xc5432f457d8f96 0x2b5432847758a02 0x2c7e17180ef136a)))) (q (q (q (w 0x1c1618e81170e09 0x2d0e30984030c19 0x198a5a2c2570171 0x1cfa5a3c56f0c2e) (w 0x2d261a6834904de 0xd241a78279132d 0x51c0a48a449697 0x125c22883ce969b)) (q (w 0x2d463d987ce969f 0xef25a9c5990b09 0x2a3c3bc4ab19562 0x15762ae864f16ab) (w 0x12125abc50d0909 0x8ac1504b598a0e 0x15e430a4b5b869e 0x14044c145798c22))) (q (q (w 0x26444ed846696bb 0xbdc4bd873e96bf 0xbac17c821696c3 0x2be657c865085d7) (w 0x27e423d4b638c82 0x177c2f08a4496cb 0x2da630e857296cf 0x4fa390c7210771)) (q (w 0xe243584b6b80ae 0x14044c746b188b2 0x2dbe138834c96db 0x299e07782e314cd) (w 0x134c5b8c4490a8d 0x2dd60a484b896e7 0x11ac5bbcad50ca5 0x1de63d9877888d7)))))) (q (q (q (q (q (w 0x1b2a530ca610aad 0x2dd40b387550f96 0x1e12365c45f0292 0x9ec18f4b5196a2) (w 0x1e1a5bac349069e 0x11142a247878f42 0x1114286854496f3 0x141c263854096f7)) (q (w 0x184421785f696fb 0x20454c442f8a8a 0x2e060548b4c96ff 0x4ea3bdc7a10ef5) (w 0x18fa3d0c13f005a 0x2e163478b838b3a 0xd325c3c0ff0541 0x1cfc18f8b89849e))) (q (q (w 0x9e418f4b8b85e6 0x9825c6c349069e 0x2e2c18f826f0162 0x2e2e5c682f30e7e) (w 0x18ec3288a8f0f61 0x11ea547c6410f63 0x26943d64b8f96d2 0xe2431d847d1723)) (q (w 0x27664ec863a9727 0x116431d8b9108f1 0xb2e0a882ca9723 0x26325caca9f1321) (w 0xbc1504b9793b2 0x29c42334b99805a 0x1840f34a718c76 0x14045cb41e784aa)))) (q (q (q (w 0x156c2be87489737 0x15241c4836508f6 0x1d261288a5a8afb 0x45c2808b9516d9) (w 0x2e56072846694b7 0x19725cec0590b09 0x94c3344b9f8f9a 0x151a5d0c997069a)) (q (w 0x104405344038806 0x2e9618e89c09747 0x2d32352c6a5000d 0x6640b3816d0122) (w 0x2ea62838486974f 0x9c41a6825d0c21 0x2d341728ba69757 0x61c0c180ab0152))) (q (q (w 0x1b360cc86cd0daa 0xc7c46d8b9b1049 0x33a36ac307132e 0xc544e04b9b815e) (w 0x2ebe2a48570975b 0x18ea5d8c45914e1 0x240964bb38f5e 0xb7c5d6412d8016)) (q (w 0x1c5638b8714976b 0x2ede1c485490ae5 0x14043ba8a9f08f1 0xb3454747758c82) (w 0x15c02e80c69773 0x2ef618f834c9777 0x85a3c2c7b30f09 0xc125dfc2fb05da))))) (q (q (q (q (w 0x2d7a5e0c2070422 0x1c5c36b4b5f88b2 0x2f0e2558a268daf 0x2f1646c82df1005) (w 0xdbc1ed8aad0e35 0x20f408b88d88e37 0xbcc13d834e955b 0x20dc08b88d0978f)) (q (w 0x24bc1b289669793 0x26c621989b09797 0x1ea25a2c05d1689 0x6dc0f347a980ba) (w 0x17de2e185f683cf 0xe9a1d4c35d0751 0xd741d243a786ba 0xe061ad8380874b))) (q (q (w 0xdf24d0c35b1341 0xd6c1bf437d86b6 0x7a60db81e886ff 0x74a2edc5c10bb5) (w 0x6d40ea41d3836a 0x1d260da874883ab 0x17325e1c68f1785 0x16e42e545cd8b72)) (q (w 0x77e0d781de8b97 0xdba146c1b10519 0xd541c9436f86a6 0xe561aa83948727) (w 0x179a0dfc1ad037d 0x16ec2f245e78b76 0x152e2de854a8bcb 0x2eda53dc07914f5)))) (q (q (q (w 0x9dc5434bb78b1a 0x29f61ad8a7c950f 0x2d9a27dc4fb0d95 0x235436a46cb8b76) (w 0x1a8e35180068dab 0x142003c69d000d 0x1bac10240518d66 0x1ace37682048d3b)) (q (w 0xa32102c6f10409 0x1c2c161428d8df2 0x1bae39583da8587 0xf6a376c72d07b5) (w 0x1ccc1ed46f18e62 0xf6e39a83da8df3 0x12e21fec73707f9 0x1d5c25c470b8eaa))) (q (q (w 0x1cb63ad84b88e57 0x152a25cc7590971 0x1dcc2a547318ede 0x152e3b8854a8e67) (w 0x188a39ac7a50c45 0x1f2c36946238f4e 0x1c2e3e5870a8da7 0xff2161c7c10585)) (q (w 0x1f0439543fd8f82 0x1cd63e087348e57 0x1cb2311c7b30c45 0x1c5c368472d8ed6) (w 0x1af638b86bc8da3 0x1a72028c71700a1 0x1ee4375469d8f72 0x1b763dd86dc8dd7)))))))) (q (q (q (q (q (q (q (w 0x1aca003c7bb000d 0x1eec37646b38f76 0x1b063d586c08ddb 0x1b9a36fc7ab0dbd) (w 0x1eac38f46e78f56 0x1c7e3d587308e2f 0x1e32398c79b0f31 0x1e6c10247378f36)) (q (w 0x1bc63cd86f0840b 0x1a8a39dc75f0e75 0x1d7c37c46a38ebe 0x1b8e38786e28df3) (w 0x1ae2364c70f0d91 0x244400d46b98e1e 0xf961f2801a8e1f 0x6a1adc35b0035))) (q (q (w 0xd4400d475590a6 0xd761ae801a86a3 0x6a1efc3df0035 0x222c00d43eb87d6) (w 0x1d66484801a8eaf 0x6a3adc8f90035 0x237c00d475f91fa 0x1dbe48c801a8ed7)) (q (w 0x6a3b8c91d0035 0x231400d47739202 0x1e66486801a8f1b 0x6a3cdc9050035) (w 0x1f9400d47a59152 0x6e403801a8f4f 0xfba00cc01907dd 0x3c1f747ab90ae)))) (q (q (q (w 0x5600a83ee801f 0x1c3a1f7c8750f55 0x6ac3aa470f90ea 0xd4642a83508eab) (w 0x152a399c1b30e65 0x6cc38f454b8366 0x1d5e42187568e3f 0x1d6a3acc8690eb1)) (q (w 0x217c3af475b90b6 0x1dae427876a8ebf 0x1dc23b7c87d0edd 0x218c3b947719102) (w 0x1e36425878c8ee7 0x1e6a3ccc86d0f31 0x211c3d2479b90ca 0x1e9e3ec87a68f4b))) (q (q (w 0x2e4a00dc7fd0035 0x212c36a47ab8b1e 0x15f62c6857c8dab 0x3c00a80191229) (w 0x144c00a47b392ee 0x8ac0ea47b98a12 0x169c53d87bb83fa 0x4143ab47c183ca)) (q (w 0x16cc1ea47cb81f2 0xae445147d988a2 0xe2445a47e5856e 0x17a430648079156) (w 0xe2c34f48538b42 0x215e23c847d08c2 0x21d64b483651261 0x222e18a830f11b5))))) (q (q (q (q (w 0x22a6498859112d1 0x231641a85911059 0x237e4678591118d 0x23e649b8591123d) (w 0x23f616d82df1001 0x240645585911165 0x24164b38591125d 0x24261b6808f142d)) (q (w 0x2ac0c18b81030d 0x17a4334490d830e 0x94412d80c69223 0x117422d83009233) (w 0x285e55083bc923b 0x187415081b90ab5 0x2a86236846501ca 0x85a5b3c9ff133e))) (q (q (w 0xd125c0c27904de 0x13a45394b93860e 0x2f36275853294e7 0x53c5e7c12901c5) (w 0x14ca5e9c0fb17a3 0x13a45398bd593c6 0x2f66274853297af 0x2f6e46d83271049)) (q (w 0x27fc4dc899908cd 0x2f7629987630ec2 0x74a5efc5190f65 0x9e40534be18456) (w 0x102c0534be38816 0x2f9e1cb89a297cb 0x2fa6290851b0f65 0xef25f5c09701a1)))) (q (q (q (w 0x1cc5cd4bed86ca 0x2fbe193834a80e7 0x219a18cc3190cbd 0x2fc60d681b30ab2) (w 0xb9a246c12b0919 0x16fc32642e78e1a 0x4ae0958a648e1b 0xb54532c6450ca1)) (q (w 0x914123865c97e7 0xd5c1a98464848b 0x1bac3c785cc97eb 0x19fc5f74bf78b72) (w 0x10fc375873897df 0x2fe61cd84848e73 0x199a5fdc4930911 0x16e43864bfd8ce6))) (q (q (w 0x172410e86548e1b 0x171c1b586b6843b 0xb461688a6497ff 0x2eba600c04f0ae5) (w 0x15ba121c2470486 0xbd440c4c03883a 0x1346004c0585ee 0x301e2f486129803)) (q (w 0x2302604c5490aad 0x196a605c8d90d16 0x197a606c5bf0b76 0x25e2607c30b0c92) (w 0x1a2c47a4c118c62 0x19fc4c24c138ce6 0x15fa609cc1311e6 0x17a42cf8c158736)))))) (q (q (q (q (q (w 0x30662a48c00982f 0x19ba60dc03d06b5 0x13dc5cb4c1d8bd2 0x308639487b4983f) (w 0x2d8617b887d16c1 0x1ada60dc1b51835 0x1792611c3f307ea 0xa143fc4c258f2e)) (q (w 0x30a62f78666984f 0x2652615c01906b9 0x27da616c3f307ea 0x1e442e54c2f8cfe) (w 0x193461682270df2 0x19045ec8539151e 0x30c63cf85e4985b 0x2a9a619c5c50c29))) (q (q (w 0x17a42c04c3585ba 0x1dca61cc59f186f 0x252c00c800f002a 0x30f62f4857e9877) (w 0x1ecc2258371079d 0x1214245851900aa 0x11925f3c39d17ce 0x265c3354c3f88b6)) (q (w 0x265c3344c418cfe 0x2fe2621c67f04f6 0xc6c3794bf98926 0x311e21a8530988b) (w 0x167c624c39b07a9 0x110c22587b29897 0x11942aa864c989b 0x31464ff89a9189f)))) (q (q (q (w 0x199a5eacbd51319 0x315633b8c538bd2 0x315e41e84f71309 0x13dc62cc6411591) (w 0x1e2e576878a98b7 0x317627984e90df1 0x13a627984e90e5d 0x2e2c5a4825d0e7d)) (q (w 0x9c410b4b8b971a 0x199c4bf4c5f84f6 0xb343544c618b86 0xbd41504c6396ce) (w 0x319e142834e98cb 0x30ae1cb839d1855 0x31a61cb85210909 0x31ae52c838107a5))) (q (q (w 0x16142bf825915f9 0xf5401883cc98db 0x31c61c083cc98df 0x31ce2998a0108cd) (w 0x2eba63ac055079d 0x278c32d4c778bba 0x17bc5654c798a66 0x31f62f8866898f7)) (q (w 0x2632274c69f09d1 0x31f439f4c7f93c6 0x105c29b4c7d868e 0x156a640c437076a) (w 0xe1c6014c83837e 0xd8c2e385569807 0x9dc136821686c7 0x32162f4860f161a))))) (q (q (q (q (w 0x321e3be8a6908c9 0x27fc2e3836b1329 0x104c2b74c899352 0x16846424c8b882a) (w 0x32363ca85e6990b 0x323e067802b0199 0x32462d085e90c1d 0x1212649c4f50a6d)) (q (w 0x8940df4c958a32 0x17a42cf857e992f 0x1ec630c87b09933 0x326e3b28a6f0c75) (w 0x15ec2c04c9d8a66 0xe9a2bdc6590afe 0xe922bbc5770856 0x327e03184290906))) (q (q (w 0xd94650c5a91129 0x26443a589ff08ca 0xf8426e4ca388b2 0x13c441044dd89c6) (w 0x33c01580a689c7 0x694299402b819a 0x11062208544994b 0x64c0c8825b016d)) (q (w 0xc8c5898886994f 0xcbc10883308647 0x10c402d80b8865f 0x4fc096810c80b7) (w 0xad444243318282 0x18c4589c8830863 0x1d5a654cbc3113a 0x4ec09f80f700ee)))) (q (q (q (w 0x20408181409957 0xf4a655ccab195b 0x11245d885891342 0x140445086810a8a) (w 0x18c4488b5f09ca 0x3dc0978757024e 0x32ac08780e5146e 0x26862568883195a)) (q (w 0x1a044cb82f316b5 0x2d6c52d88a096b7 0x48431b8891111e 0x26840a080770eae) (w 0x32ac4428987110e 0x227c2188883195a 0x12b4421889b1952 0x26864108bc3113a))) (q (q (w 0x317a654c581112d 0x1a041a4834d05d2 0x18c444f8a5b1142 0x22444418637111e) (w 0x261c09082b5110e 0x20403b8757110a 0x210c44d813b0282 0x20845e1889d095a)) (q (w 0x94c39f4caf9342 0x1a043368349069a 0x296c5af88a109ca 0x261c09388871122) (w 0x3dc0878757110a 0x220c51b8cad1956 0x227425688431136 0x3944d088211786))))))) (q (q (q (q (q (q (w 0x2f0c44e8431195e 0xd2417b8b128863 0x227c4c388870d1a 0x2f0c44e89a10862) (w 0x47c09187568863 0xad44418cad1956 0x2f0c44e8431110a 0x292c44e4431895a)) (q (w 0x268644289870566 0x163c31d4cab910e 0x434008808c995f 0x32c63d0813b027e) (w 0x220c15a86251139 0x2eca659c8850c62 0x22725d9c36518c6 0x261c4434cb5930e))) (q (q (w 0x32e6314889c996f 0x11ae30b861d08d5 0x194c2ab861914c5 0x1a4c31f4a6388d6) (w 0xad465c4cbb895e 0x49c4484cb9910a 0x1ebc3ab89ff136a 0xad4441863b0206)) (q (w 0x221409f80dd01ca 0x1cfc1388bbc997b 0xad44418bc7197f 0x1a54421889b110a) (w 0x2212660c9a1110e 0x3304661c82114b6 0x221c2c48cbb113a 0x3306659889f1342)))) (q (q (q (w 0x226c6608b751985 0x1a54659889f1086 0xe92660c9a1110e 0x15fc30980630842) (w 0x330445085e91886 0x4dc24d89df1122 0x14ac421889b0282 0x22742c788970d2a)) (q (w 0x268444385891976 0xd32660c431111a 0x17a4621858103ce 0x157a662c8431136) (w 0x151401c803b0bf6 0x16040318c9f06ba 0x79c663c0dd0b0a 0x4c42188843069a))) (q (q (w 0x33264d088870d2a 0x9c4663806115f9 0x1a5442181311992 0x164444a858f112e) (w 0x221c2c48cbb113a 0x331e218888d1342 0x20845e38cbf16e9 0x221415a8a5b1106)) (q (w 0x32fe34a88431136 0x18341a685d3132d 0x22842f48c431993 0x126c4ef8891197e) (w 0x22546608cc7027e 0x22742c78591112e 0x210c44d85891976 0x227c218888d0a56))))) (q (q (q (q (w 0x268444386951966 0x331e2f48c429983 0x221465d82b51139 0x1cfc4418c430bfe) (w 0x1a5462f83210692 0x210c4d0888704e2 0x15dc3334c439136 0xcc4004850f090a)) (q (w 0x50409f80dd021a 0x22742578cbb0c52 0xbac4428883056a 0xd341a783250e7e) (w 0x210c44d8c4314aa 0x268444386950862 0x49435888908663 0x15de08782c50666))) (q (q (w 0x49c665ca5b1121 0x2f0441080fd0eae 0x223444285770646 0x2284659889f0862) (w 0x1a541a7834d0662 0x37407289a1110e 0x18ac4418141027e 0x18a45c2888f112e)) (q (w 0x332c4ef4323895e 0x28da2bbc52b0936 0x20842bb8141197a 0xad44418bc7177a) (w 0x227c421889b110a 0x268444386951966 0x15de19888a11982 0xc8e2bb83231139)))) (q (q (q (w 0x6ec0ec81dd154d 0x188c53382b108ba 0x15de50a89ed0e06 0xa1c3ff83f10d9a) (w 0x7407e800f063a 0x18ac3ab88211106 0x49c092850d110a 0x139425d86b11122)) (q (w 0x15142a3854906ca 0x16a43048897112a 0x22244208cbb170a 0x1f6c32086951132) (w 0x226c62f82bd050a 0x37407288871086 0x32f444e4609821e 0x227c218888d0c12))) (q (q (w 0x228466089a11966 0x4fc0a083230662 0xd8c0dd86ca8c13 0x27b43bc856f0532) (w 0x194a381c5490f0a 0x1c0c3e186cd0b8e 0x225c44a838909f6 0x227465d8b850b52)) (q (w 0xad4143831d0a02 0x208444882e30332 0x48c09387ff110a 0x223c51b87cb0202) (w 0x4fc072810f0c12 0x226444488410282 0x19046608431111a 0x32cc44f83311142)))))) (q (q (q (q (q (w 0x317c15e82850fb6 0x221c421889b0646 0x32fc44843239342 0x126c4ef889d09f7) (w 0xcc44508323095e 0x221c659889f0a56 0x30c04643239342 0xcc61a0819500a6)) (q (w 0x221c2578cbf1139 0x1826659889f1342 0x4ec381c0e51761 0xb345b147cb8c12) (w 0x210c44d8b7508b2 0x3943e5889d0d26 0x221c659889f0276 0x32823e5c6091342))) (q (q (w 0x11ec3a587350a92 0x2e1444b49df8712 0x18ac441828713be 0x19044d088871976) (w 0x10c44468cb3113e 0x2214087860908b2 0x26a456f46098f96 0x220c3d78b9913bf)) (q (w 0x182444e82b50c76 0x2214659889f0c82 0x1f2c02a811f0eae 0xd941dc46098646) (w 0x227c3048cc28f97 0x1641d346099966 0x27b6244848b0a1a 0x317c36682bd0aed)))) (q (q (q (w 0x1ffc5d5842f01de 0x11342a384d5081a 0x2224420889b07e2 0x190432c88431132) (w 0xc7444b8549050e 0xe9c5ac800e885f 0x15dc21788208aef 0x1ec3ed8b7b024a)) (q (w 0x1540908757003a 0x126c44d89ed021e 0x10be446889506ca 0x15de24d81251431) (w 0x1824448849b1709 0x1b3421788848d9b 0xc8c659889f0862 0x1a4c31588830c4e))) (q (q (w 0x182444889a1110e 0x10845c283a6885f 0x12142a2848900c6 0x139421746cd8936) (w 0x221c21886930d9a 0x10be30488911342 0x221418e85771041 0x1baa50ccb9713db)) (q (w 0x172c410878f09fa 0x89c1b0836516ea 0x2a3c32683bd059a 0x226c34a8545086a) (w 0x190442188991112 0x1ed439487af1352 0x197420e84e50c76 0x1eb44dc8a1913da))))) (q (q (q (q (w 0x126c217889d0c76 0x10c444686091122 0xc8c03489a1110e 0x10be659889f0c82) (w 0x79c2af86050699 0x2341af87a1005e 0x16041c18059076e 0x79e21a80690afe)) (q (w 0x19741a789df0f99 0x181632085dd0c06 0xc432685c50abd 0x1c8c04689a9005e) (w 0x18142bf81e700b2 0x22342a289ed08aa 0x79e24d86950c82 0x113400a800f0119))) (q (q (w 0x15c5ce460588aa 0x3c2e8855e8c13 0x1852375c02f0062 0xa1400c89df8ba2) (w 0x1824375808d0eae 0x2dec0f385070c0a 0x13ec34a889b0936 0x163c2c88897112a)) (q (w 0x10bc2c48cbb113a 0x26844438431111a 0x79e659889f0646 0x225462185e91991) (w 0x22742c78591112e 0x210c44d85891976 0x221c3408431111a 0x1cfc589442f9342)))) (q (q (q (w 0x226c1a6834f064a 0x18d444144fb9086 0x189c44e8885056a 0x182662184fa8c0b) (w 0x22844d088870d02 0x1c844e246eb83ce 0x295444283891042 0x12bc5c28c43112e)) (q (w 0x22541b286eb113a 0x1a4218888d0c0a 0x268444386810646 0xc8e0f388a1085e) (w 0x143c36686091139 0x228434083231122 0x2684443843103ce 0x15e02b858683cf))) (q (q (w 0x221415a86371105 0xc8e44e81e7111e 0x10be0dc86af0531 0x79c44786290645) (w 0x1d844d2847883cf 0x10c632087408647 0x227a191c3230a65 0x13dc2184605957e)) (q (w 0x190455287cc8863 0x1b361718609931a 0xb8c375c6191591 0x14cc3b189ff157a) (w 0x138e27188908e83 0x5024d0c6750cd1 0x116419149c580f6 0x1d5a4f6c8911612))))))))) (q (q (q (q (q (q (q (q (w 0x26944c84a1981ea 0x299e33b863e946f 0x2c244fbc67b13ed 0x17fc3344aa789ca) (w 0x19ec193863f069a 0x11e4153865e8bff 0x119a5acc9a51372 0x1ef439e8651052a)) (q (w 0x2e7622c864116b2 0x2a9c2ff88a1161e 0xad444e82b3110e 0x32e444781e71126) (w 0x22322ffc8851122 0x19ec31f8ca30b5e 0x189444f89a71142 0x13c423c8ab90fa2))) (q (q (w 0x11642ff8821022e 0x223c0f388931122 0x227415988871972 0xbaa2ffc885056a) (w 0x317a553c2f91742 0x2a9c1a4834f0642 0x2862190c8431136 0x1e8409d848b00b2)) (q (w 0x14ba50cc125027e 0xa1444687db087a 0x1944166834f0b5e 0x1f343e889a9141e) (w 0x286441084f7134e 0x227c19088a10c82 0xac2190c63f0c4a 0x5fc0c08a4503b2)))) (q (q (q (w 0x2bb414387411902 0x27fc3b187430e4e 0x1b440b38149028e 0x3bc0ce846d0e8e) (w 0xa641b181bb05c6 0x1d1c3a186af0ef6 0x225c1b2854908da 0x21042d7859d111a)) (q (w 0x162414388991112 0x2254171888f01de 0x30c1a6417f8c4e 0x43406f8cb1031e) (w 0xc1c09f87a10276 0x22841e284e50d9a 0x295c09f848b0912 0x1ffc0bf8821024a))) (q (q (w 0x227c147863f0642 0x22742ff8af30c4a 0x221415982b5110e 0x30e0f388931972) (w 0x3844c9863503a5 0x1545cc82a10eae 0x3fc54282f50276 0x606278832282ff)) (q (w 0x5fc443862b1969 0xe9a0bfc0c31106 0x74e24584890852 0x47c091807b0ead) (w 0x4fa190c13b0282 0x1d0603885ff8246 0xc8408180f70ead 0x30c52543218e82))))) (q (q (q (q (w 0x265c1a44993996a 0x210c44d8a19978e 0x1cfc13884fa9497 0x220c421889b1496) (w 0x208419087da950b 0x2642190c19d0346 0x20844488aa789e2 0x43c08f812115e7)) (q (w 0x2e6608b8990961f 0x2a125d5c6351129 0x30c4c988870cfe 0x48c0938af29327) (w 0x163c44b4a85821e 0x3dc09d4af3911a 0x310c3d087569887 0x47c09084e29903))) (q (q (w 0xb3417b860489c7 0x328602c848a8c0b 0x119c22c8891027e 0x394299876313fe) (w 0x32c61908c810276 0x2c242438059027d 0x32066408cb109ca 0x269c658c631113d)) (q (w 0x13dc29987611372 0x22144f681251042 0x264c4508c81021e 0x5fc3ff8321111e) (w 0x79c44980c31106 0x5fc315889c82ff 0x14e20bfc0c31106 0x1540a043219936)))) (q (q (q (w 0x186419149938276 0x18dc0bf49ed9592 0x2952061c0c31106 0x1cfc138817f8cfe) (w 0x261c44388431136 0x2c2444884f11042 0x227424f81e71126 0xd22640c0c30962)) (q (w 0xc9c6408cb38cfe 0x13c44108987110e 0x22440f388931612 0x30c258889d093e) (w 0x226c4cb8cb2930f 0x19046284c819086 0x22845c88cb118a3 0x116423c874b1902))) (q (q (w 0x12c465a4c81912a 0x7346404cb58186 0x195444f4c818542 0x155464082cd05ee) (w 0x27fc23289a9112a 0x2e4422c84790e96 0x261c65a88870c6a 0x129c4478137021e)) (q (w 0x127c44884b1113a 0xf424c3c0810186 0x14bc2c4835f086a 0x27fc3b08b9108ca) (w 0x20843a589a509e2 0x43c0918063150a 0x2a1622c8077026e 0xdbe34c871906dd)))))) (q (q (q (q (q (w 0x19ba38cc9ab0ca9 0xc9c04381951362 0x13c42718821026e 0x138e44884e51612) (w 0xdb44c586430601 0x322463189a50f46 0x1ebc3d681190546 0x162c2a4863b1722)) (q (w 0xf0c63642a388b2 0x19fc66243018796 0x1d2c2c48c511142 0x4dc0878b0f1722) (w 0x227c15188970602 0x226444488410c62 0x138c44a80d308b2 0x261c3ab88850c6a))) (q (q (w 0x12c444e8891150a 0x30c24f84a7111e 0x227465b81e71126 0x322151c0c30962) (w 0xf4405780cf17c6 0x67421a87db1042 0x14cc29783830346 0x32ca180c7ff08ee)) (q (w 0xc9c0ca80b50e7e 0x139458484f11042 0x1d8c65a88870602 0x162439e89ff134a) (w 0x3dc3ab8bb108ce 0x4c409a810301fe 0x210c44d82a301ca 0x223c22c81e71126)))) (q (q (q (w 0x227424f8891094e 0x342098c0c30962 0x4c4589409d813a 0x4c606184b1113a) (w 0x13c4151cc9b0a5d 0x11941b28ada8603 0x1164297876313fe 0x208413d8a548787)) (q (w 0x139458484f11882 0xf2e44888431136 0x138e1b28b1d1311 0x13ea4c3cb691311) (w 0x128444e8c4104f6 0x19fc06188431136 0x79c449867f0796 0x19ec33543cb89ca))) (q (q (w 0x19ae1b28aa089f7 0x73c0348bed1129 0x13a20e7c2a1026e 0x11b422e836106ce) (w 0x40c3ab804108ce 0x222442080e501ee 0xcc41a244e99132 0x4dc0e7802f063e)) (q (w 0x27fc39484e90542 0x223431d87af0f6a 0x208444d8b7509ca 0x2eaa0e7c84309ee) (w 0x19ac61643318b22 0x27fc4cf89a9141e 0x73c3d787b50a5a 0x1a2c44f83310c76))))) (q (q (q (q (w 0x2264444889b16ea 0x494279888d1086 0x128444e84f71042 0x32a20e7c495111e) (w 0x16242c7825704be 0x227c18f8a8f032a 0xb3417b82f30e7e 0x49415a8883039e)) (q (w 0x13dc2508821113a 0x13941e588a11612 0x79c44988431136 0x2214098888d0186) (w 0x2c423f8194839f 0x20843ed857f063e 0x225c0ce81a30bda 0x128444e858f1592))) (q (q (w 0x19042c488431136 0x2c05380cc84af 0x14940ad83dd0846 0x2c40ca818f097e) (w 0x20821e5c26f063e 0x2cc43ed83cb0e0e 0x226c450864104ae 0x4c444680c31086)) (q (w 0x79c44987ff039e 0x19fc62f834c84af 0x11fe421889b132e 0x11645ac87bd0c09) (w 0x12842548891111e 0x19040e788850186 0x33a25fc2f7113e 0x1f6c29780b1086a)))) (q (q (q (w 0x68c1388a0f1042 0x181456487c5033a 0x228412b86410266 0xb340e780c308fe) (w 0x210c44d873f05e6 0x1ffc17b889f05d2 0x95e0f3889305ea 0xb3425f8a8f1139)) (q (w 0xf0a23fc2f7113e 0x223c5a487db087a 0x1284254867b1122 0x2d2225fc8431136) (w 0x32740d187db0cfe 0x22844cb84bf113a 0xbd43ff825708fe 0x224c421889b05e6))) (q (q (w 0x4c444680c303ce 0x328c30a4257839e 0x265c410823b022e 0x1f6c142834d14aa) (w 0x210c44d8435087a 0x45c5af447f8cf6 0x11fe23f83c2897f 0xf2c3ed843d1525)) (q (w 0x43c08b87631042 0x3bc55e8b5f13fe 0x2efc17682fd0ffe 0x22845ce889f05f6) (w 0x2244447845908fe 0xad444e84a10952 0x210c44d82571106 0x223406181e71126))))))) (q (q (q (q (q (q (w 0x95e0e788850262 0x223a1e5c0ef16bd 0x128425488910786 0x95c33f8a4a8787) (w 0x10f463387da88ff 0xc1c4c68cb089d3 0x14bc3b089b90692 0x22340f3889309d2)) (q (w 0x228412b81cf0262 0xf642f2460588fe 0x1bd43c9879f0b96 0xc5c18d85910b1e) (w 0x263432d863b044e 0x26a44dc8a6f0ca2 0x26b43b187610eca 0x2e5a1ecc6410a5e))) (q (q (w 0xa141a283070662 0x22741ec843d0fb6 0x227c44988991082 0x181434586911142) (w 0x4c444681e708fe 0xcc612b8885039e 0x224c34884e90785 0x73c098888d03ce)) (q (w 0x220c15a889d04ae 0x30e06188850662 0x4c62bf87010b01 0x32aa0e7c5911765) (w 0x1ec09b40c38186 0x93c06341e781fa 0x2afa12bcafd0162 0x10d4308433185be)))) (q (q (q (w 0xe2423e43c38b8a 0x11fe559853287b3 0x2fda274c5990261 0x27e42b74599844a) (w 0x50c0b3460588fa 0x19ae22886148287 0x11b2380cb510cb9 0x117c191470786ca)) (q (w 0x11442a2479389ce 0xd2416487488f3f 0x1fc54c4749869e 0xacc31588a68fb7) (w 0x27fc5fa482191ba 0x16c4444488f8e96 0x26ae2778ca4912f 0xc8a4d6c2b5114d))) (q (q (w 0x45c525c4f1033a 0xd5c1aa89c2950b 0x2a4e15b88dc9387 0xa82550c3990afd) (w 0x125452b4ab38392 0xb6c3d18ac295b7 0x2b0e1ac8357050e 0x270a584cc210771)) (q (w 0x1a41dc49c3911e 0x60608b8180961f 0x2952589c2811519 0x22c09e4b1d8502) (w 0x1d263a482a09663 0x4ea5a4cc6f18e1 0x21409b4b51895e 0x494250848896d3))))) (q (q (q (q (w 0x2ece0d085329757 0x2f8e2c68627120d 0x18fa513c677144d 0xc1c1a64bed912e) (w 0x121403184889843 0x314603a813e985b 0x122a633c3a30b09 0x223c5634c6d80c2)) (q (w 0x223e1aa862911f6 0x1a4c4104c7189de 0x15ee2f4857a9043 0x17743f182830c25) (w 0xed42b78435087a 0x2f8c1ac835306aa 0x2f8e2778a248fc7 0x19dc348891b11ba))) (q (q (w 0x246c48b8aaf153e 0xd5c1aa86770d06 0x1ca43da863a953f 0x326e03a81fe9903) (w 0x328e24f8077027d 0x241a654c31f0689 0x7940e4890b0b16 0x1d414081ff0402)) (q (w 0xad42c48889114e 0x10d42974cab8c76 0x100e20186569963 0x185232bc2870e69) (w 0x16b44444cb38502 0x48407b80e2996b 0x32e62c5863a996f 0x9b40fc82550699)))) (q (q (q (w 0x724519873f197b 0x243c42a86951112 0x32d64618a93196a 0x246c56e8589151d) (w 0x1cfc4cb825d122e 0x2f1c1a682cd05ee 0x243c42a82811466 0xadc46e86951112)) (q (w 0x329a65ac8c3196a 0x4e40298427018a 0xad446140538322 0x2b0a65accb5114e) (w 0x22c1ea4ac38c82 0x2b0e561891a997f 0x208465a8bed1225 0x208665a89131186))) (q (q (w 0x1a3c5f6c5b10c7d 0x244c25788209983 0x31c448d4821996a 0x27964f2866098e3) (w 0x1a4433b8ac311b9 0x189448b863f11bb 0x18ac453849d0b5e 0x12c45134ac39186)) (q (w 0x23fc410890318e2 0x23744534a279586 0x1a0c48b88c30c56 0x242a44bc8970c7e) (w 0x15ec3c087270fc6 0x2fd448d873d0e86 0x22242d8888f09de 0x12a447d8a2711ee)))))) (q (q (q (q (q (w 0x240c25088ff153e 0x1f8e46188971042 0x2086227809f01a1 0x14ca447c4430c25) (w 0x23760ce889789e2 0x2822481c3a70909 0x2e457d491789e2 0x23ec4e188fe9237)) (q (w 0xc7c253849f1052 0xa0404583450282 0x704483859111ee 0x243c42a82a11566) (w 0x20a63f189131186 0x11944ff87af1955 0x3dc08188fb06a2 0x230c1a98357020e))) (q (q (w 0x20a641487e31226 0x242c04581e31515 0x241c2c8858b11ee 0x2154414873f0c6a) (w 0x2a4c3f18913121e 0x222446187e31226 0x215653f84649053 0x1f8c489835306ae)) (q (w 0x222431b88fa9113 0x1f8c48989ad1052 0x164431d47e39186 0xf5a444c7af1053) (w 0x22c1eb48c388a2 0x23ee0ce8c9c91ef 0x12b447fc08b027d 0x242e2878666920f)))) (q (q (q (w 0x19f41ee844518f5 0x3c00c875e935b 0xb2a4e1c93b002a 0x40c3af42cb8652) (w 0x3f43af4a2781ee 0x9ac5154a9381ea 0x78c13681fe9457 0xec2378380953f)) (q (w 0x31c632089ae9587 0x15bc2b9824903bd 0x32ae3208c7898f7 0x32d607580f10d49) (w 0xb601c802d03ed 0x1904661c2e30ca1 0x33261708650998b 0x332e04584a70281))) (q (q (w 0x10f4666c19f0a6d 0x4ec04384b2999f 0x104c1ca4cd1826e 0x15f622c857c8827) (w 0xe245db89f908f9 0x33561c1847c99a7 0x14ca5b2cb650ae5 0x19fc63e4cd789ee)) (q (w 0x33661b2855a98fb 0x2e4266dc1b3035a 0x11443074cdd89e2 0x338638b879699bf) (w 0x212250dca1b08f1 0xfdc1da4ce3856e 0x339e08182a099cb 0x6cc0d884590e69))))) (q (q (q (q (w 0x1904277865a99d3 0x18ac671887699d7 0x18d42c8886699c7 0x336c31a886699db) (w 0x18dc3d7899f10ba 0x33b431588770c76 0x1d5266dc62b10ee 0x28440938121195a)) (q (w 0x1d5666d8859093e 0x2172676c43d0a71 0x17a456e4cef8c6e 0x32a440e4cf18cfe) (w 0x2174678887f14b6 0x18d454f86370e7e 0x21ec43881ab0502 0x2a043aa88610c62))) (q (q (w 0x336c42c85a70116 0x21244208ce3109a 0x2f1c5d0873e8357 0x32e443347559432) (w 0x21dc0d5886b0c6a 0x116c39a481d8c56 0xe4c38e86ed0c86 0x11d431b885d06ca)) (q (w 0x21bc42880050362 0x267c2ad8bf10b8e 0x18c443d81ad0f5e 0x1e042b985710832) (w 0x162c0d9881d0f5a 0x6ac435863510ce 0x160d7862b10ee 0x190432186870bcd)))) (q (q (q (w 0x171c43788510406 0x21ec3d7899f17e2 0x15cc2b884190c62 0x6cc40e87ad0f02) (w 0x21ac31a88670b16 0x6bc31588770356 0x6ac6748cee8357 0x20743d7800510c2)) (q (w 0x6ae15a8848800b 0x14422862910ee 0x10ac1d241ad90ba 0x16840ff42038b02) (w 0x6ac42243938502 0x17bc44741ab800a 0x1a1e2d888408bdf 0x21320d5c1ab10ed))) (q (q (w 0x15ec43f471d8566 0x1e8c5db864110d6 0x2164569873d0f02 0x18fc31384b110ce) (w 0x11640d981b1035e 0x1a4438e41ad835a 0x1a1c0d68005108a 0x6b415a8876835b)) (q (w 0x6b64248005108a 0x230a0d7c4ad1469 0x12b454b41b1895a 0x1a1e15988488367) (w 0x4ec09b808b0965 0x21ec31281aa8e3b 0x17c45df41ad835a 0x21262118546903b)))))))) (q (q (q (q (q (q (q (w 0x21122bdc59d0af5 0x2c8a002c0050d0e 0x1a440d688610b62 0x164208005109a) (w 0x14ca0d6c1211421 0x134c2014687941e 0x115622a85448807 0x152a002c0050355)) (q (w 0xd6438f41ab86b2 0xd661ac87328a97 0x2b0a02dc18d00b5 0x19cc488418d880e) (w 0x1c7e0838a26880f 0x2eba0d6c49f0359 0x162c60c47338b16 0x21161428bee9083))) (q (q (w 0x74a426c5a1153d 0xfa44d648518022 0x1f0600487c090b3 0x1d5242ec49317cd) (w 0x13bc5ce47558cfe 0x219e076890890c3 0x31aa03cc0790f81 0x152a3e0c3d30076)) (q (w 0x92c15f86ef0d96 0x19344c6865b044e 0x1cd439587d10e1a 0x26443a58ab91352) (w 0x1f8c145811301ae 0x1bba435c00508b2 0x196c113824b057e 0x1f44386864d131a)))) (q (q (q (w 0x11ec3a58ab91352 0x1b0434c838b0232 0x21be00287e30d7e 0x263411382bf1889) (w 0x26a43e8870d0c9a 0x21c6002874b1572 0x303432682270ddd 0x1cd43d187cd0f7a)) (q (w 0x1415582bf0636 0x3cc0b1872c90ef 0x1cd4386829107b6 0x197c3e687d11352) (w 0xe141c4835910ee 0x1a8c352887108ee 0x21bc3f181190d3e 0x1e3c2e54163800a))) (q (q (w 0x89c15f831b0d3a 0x1f44386864d131a 0x26443a58ab91352 0xd9422c886b02c6) (w 0x58e002836106ce 0xaac35283590f45 0x26341c583890226 0x26944dc847708f2)) (q (w 0x119a155c0050fc6 0x1ef439e865102c6 0x11641b283670556 0x89c37a8c3082c7) (w 0xe141c482bf0636 0x196c606864d0ca2 0x26e43e28477131a 0x119439e8a69134a))))) (q (q (q (q (w 0x58e002845902c6 0xd94155cab108c9 0x141b7472d88b2 0x21ae1c4856e86df) (w 0x1874538486f8a92 0x44004810c90e3 0x1bb43ae850490ef 0x1d761c4847a8a0b)) (q (w 0x26a44ff8ae708c9 0x19440148c3490f7 0x26a44ff846708ca 0x1afc079487f800a) (w 0x271234cc0050d32 0x48462146bf8206 0x24262528140911f 0x26b621e81a30641))) (q (q (w 0x271627b84f112a1 0x271441884ef107d 0x17d62fa866e938b 0x2866280831d172d) (w 0x48c513c11f0f35 0x1f5c0d187fa946b 0x6740cf87d4952f 0x643d347d5952e)) (q (w 0x2a5e3f98015001e 0x2642424c8490a81 0x1a624f0c52f13c2 0x150a54fc1130232) (w 0x19422a1c44d09aa 0x1642434ab185ba 0x145834ac380aa 0x2c1e0028b4c95cf)))) (q (q (q (w 0x1b2a591c005174d 0x1400346cb800a 0x2476002891c800f 0x1a7a352c0050d49) (w 0x14351469f800a 0x1bce00286f28d47 0x1bd2486c0051219 0x1437746f5800a)) (q (w 0x1a76002869c8ddf 0x812359c0050d65 0x1442b4205800a 0x29160028a4490af) (w 0x1852002c0051969 0x16c458b4b4d886a 0x12a424a894c962f 0x2e8631788d8973b))) (q (q (w 0x2e9e312813112e1 0x24ca5f3c68311b1 0x17745d34bef8942 0x2fc627b898d0cc2) (w 0x12844e889891265 0x2f9c31f4c358952 0x26945ee8c3517cf 0x6845f885330ec2)) (q (w 0xacc15c898d1332 0x30c2d8831509ee 0x2f9c25488c897bb 0x1c4e343871297cf) (w 0x2fc607a80fd1229 0xae41598bdd11ad 0x233c2c588d097bb 0x60c0238184986b)))))) (q (q (q (q (q (w 0x310e15988d6808f 0x1a8c3794c458572 0x1a8c37481de996b 0x1ba606a8c0103bf) (w 0x61c06b804903bd 0x1262b386e90306 0x1b0c0a5811d0305 0x1f8c34f80070d8a)) (q (w 0x1df45348ad2823b 0x1b0e3b0853283bf 0xe2c2f2869f0f2d 0x1ba64c48aaf0832) (w 0x3bc08e86d30d85 0x164a08ec0f101d6 0xeec1db873706ca 0x61c0a580430d8e))) (q (q (w 0x1d9436b8725008e 0x10542ef85370eda 0x10e27b8419083e 0x10e41b083fd0ec5) (w 0x1bc4110821f0a66 0x2362102c6c7040a 0x1d8429b8435162e 0x8140a580470da6)) (q (w 0x2664374811d0086 0x98c31c85bb0bba 0x3c407580ef048e 0x13dc33087e3159a) (w 0x15cc02581868087 0x1241b585951802 0x1cdc37885e508ca 0x11c0a586c70e62)))) (q (q (q (w 0x1d8436b89ff0f02 0x684299876d0ec6 0x2e9a023c2470b76 0x185c08e80470bbe) (w 0x3c407580ef0c72 0x29cc32f86490fc6 0x266433085dd0342 0x11e18a84f7131a)) (q (w 0x52c13380ad0309 0x1aec36286ef0dae 0x13c299869f0eda 0x11c55784790832) (w 0x16ec4cc85b10086 0x3ac0778247131a 0x19243f18acd01e2 0x6843308a730cbe))) (q (q (w 0x2fba021c31509ee 0x2f9a023c639173a 0x1c4c19e80430b62 0x26340d082b30186) (w 0x31145ee831509ee 0x12631288d88087 0x10c3e88a0f19ad 0x10f43fb40438342)) (q (w 0x8ac307404b925e 0x1a8c37040ad846e 0x52e042813e823b 0x6162ea844b0c15) (w 0x13c39a82910d31 0xa40b2855101aa 0x194432684771322 0x26a454e846708ca))))) (q (q (q (q (w 0x33ac3e687cf13fe 0x11643f186411956 0x1a941ed420589de 0x10dc1c283b4843f) (w 0x99e175834e8457 0x187c14c855308d5 0x11442e7861487fb 0x164e40e89a0883f)) (q (w 0xbe0ff802f03f1 0x2bba2cac49b0a8d 0x187e2c1860b836e 0x4e60938ac30271) (w 0x1ec5c08099018d 0x8ec118834a8d77 0x76c2f085748697 0x1cbc002854b0716))) (q (q (w 0x11da0edca4507b6 0xd622a5c4ff070a 0xd661c4838b000a 0x319a08dc0070235) (w 0x35434c457583ca 0x119c21b891c8d87 0x1b161b083670642 0x1b1e27684e70e5d)) (q (w 0x3a123c2470bc9 0xd8410f46e998c2 0x119407680e90ddf 0xe2c1c28459136a) (w 0xc401d81408de3 0x129c239403b86fa 0x2352389c377020a 0xa0444d4731856a)))) (q (q (q (w 0x1df602c83a48e6f 0xe5240ec5970b01 0x258a1cac72f0e2e 0x24ac0e787178c6a) (w 0x162c510889a9343 0x24ea557c2150426 0x2b0e07281071762 0x58e32084ef02c5)) (q (w 0x502398c7311171 0x25da06ec13f01ba 0x49c3874acd856a 0x4ea577c0dd027e) (w 0x4144844b178242 0x25ee318897a9703 0x2e9e31b82b51171 0x11e25eec0fd026d))) (q (q (w 0x40c3874be78226 0x3e409d4bef81ee 0x318631b893a988b 0x319e1668abf16c1) (w 0x2daa65cc36512c5 0x3e409e4b6b80c2 0xacc45c4cdb8242 0xadc46a4ce38c56)) (q (w 0x23ba677c97719d3 0xadc4774ce999d2 0x338c4bb4cf38e6e 0x235439b88ef19e6) (w 0x338e01381be8e6f 0x88e11182270ab1 0x242a679c125026d 0xacc46a490b8b86))))))) (q (q (q (q (q (q (w 0x33d6477862b1172 0x261a67bcc2d1205 0x4645c749878712 0x33bc4774b8f8722) (w 0x33be092848691df 0x7a4636c06518d9 0x26943c0898699f3 0x33ee320864e930f)) (q (w 0x17042e187370c19 0x80267accf50d22 0x1c45774cfd8372 0x2bbe44786bf0e1e) (w 0x33d667a85b11135 0x21aa67fc2f51029 0x2a743c289890c3a 0x21ae2778ceb0f9e))) (q (q (w 0x4ea680c4ef0a5d 0x2b545694d038202 0x17e02f83a695ab 0xef42ad806919f9) (w 0x156c64b855699fb 0x13cc2ef865a992f 0x117c27c84768cb7 0x1a743c74d058712)) (q (w 0x341e230869e8f1f 0x3426189830b0de5 0xd12685c45910f5 0x190439b830715be) (w 0x12b41d2858695bf 0x170c5f78afd0276 0x15a57ec3e90426 0x24ec381813700b2)))) (q (q (q (w 0x33d44bb85c3094a 0x33d4561897680af 0x161c0f7857e80b3 0x170c02b8afd074a) (w 0x12b409b847507d2 0x1a9202bc0590276 0xee408c811306ce 0x15c4b683890eba)) (q (w 0x24ec22c8d0b07b6 0x12b425280691256 0x243c2db813b026e 0x11ca02bc05911aa) (w 0xefc2af41ef8062 0x1d45f743c5878a 0x23ba2c3c13b027e 0x319c15048ef99ea))) (q (q (w 0x48c38781c71587 0x107427c8057023e 0x2b7c41c898d0cba 0x26e439488d516da) (w 0x1eb43da89a9134a 0x84c02c863b0f5e 0x25ec3208cf512ee 0x2fbc59d870e80af)) (q (w 0x126c2c3888f024e 0x30c47780571296 0x255c67a89770e62 0x25dc2728b9080af) (w 0x199c252893b19ea 0x295441c81170b86 0x16639b868111aa 0x2674155c4350555))))) (q (q (q (q (w 0x24ec270836508b2 0x18d4495863712c6 0x50403480c30366 0xd3c17a8059053a) (w 0x23bc4bd86810c96 0x255c39b83ed07c6 0x25dc398805712fe 0x33d4566405999ea)) (q (w 0x33a220ec8d5053b 0x1644a5890b0d02 0x33d44bb805712fe 0x164438b405792ae) (w 0x337a02cccf512ee 0x255c39b85c10b86 0x16449580570b12 0x107445c405780ae))) (q (q (w 0x1c7202bc0571217 0x2e44630495781fe 0x33d44bb88d5054e 0x267602b897f09de) (w 0x22e44ce8b9712f5 0x13bc67a8977083a 0x2f7220ec05712fe 0x21c067497b80fe)) (q (w 0x7dc2d081e8933b 0x1cdc0bf4acd8402 0x20e408b8cdc95bf 0x23bc31b893b15be) (w 0x33d44bb80571172 0x2e3a20ec8d5083a 0xad420e4adf83ba 0x107667a897711aa)))) (q (q (q (w 0xdf257ec1050279 0x33fc1a240318062 0x14cc02b87370346 0x26845b04b8f80ae) (w 0x1fcc5778345093e 0x18ec3da8a0f171e 0x2cc24d0c6371276 0x84c4d04b8f893e)) (q (w 0x252c67a89770e6e 0x4ea4d0c8ef083a 0x68c2994bdd893e 0x1fcc5ee80ff102a) (w 0x2bbe02b849f15de 0x4d40fb87071441 0x1cdc10a821301ca 0x18d465c83bc9443))) (q (q (w 0x1a404287f3087a 0x68c3f94c6180ae 0x205405385331776 0x40c07f8bef1442) (w 0x24ac2c38c61026e 0x1cdc1f1820d15de 0x18dc49d841d1296 0xcfc33347f380ae)) (q (w 0x71c0a082a10902 0xccc5f7870f00fe 0x1fcc09281270242 0x1ed44ff8729141e) (w 0x268444d863b0f5e 0x25dc10a82130b86 0x23bc20e894b19ea 0x1fce67a89770e62)))))) (q (q (q (q (w 0x205667a863b12ed 0x27f2477c49f11fd 0x170c33749a186ca 0x25fc19687f309ca) (w 0x4da196c83909ee 0x24ac39489fd98c2 0x205407f8b8f0f6a 0x205644d841d1296)) (q (w 0x15c10a82130659 0x2054398432d8fe6 0x1f5240accf512ee 0x1b1402e8bbb0322) (w 0x23bc2c3892b1442 0x252c39b890f0b6e 0x226c3f984e5083a 0x1ebc4ff80e508da))) (q (q (w 0x15c67a89770c76 0x40c0538bef0082 0x3dc0ad820d07c6 0x56e40a83ed042a) (w 0x56c5ee89fd1255 0x252c31d87b50e52 0x226c67a8977083a 0x56c14e88b882b7)) (q (w 0x1254244415b91aa 0x252c0ad893b041b 0x56e3f984e5083a 0x1c3c272867f0dd1) (w 0xf8c1f481270242 0x20e427b897f07da 0x49419680570fe6 0x56e20e894b02b6)))) (q (q (q (w 0x16407f8b8f1255 0x2fbc38e421582b6 0x24ac2c5896d14f6 0x25dc39b80590e2e) (w 0x56c02b852b19ea 0xa76485889b08c6 0x21404584570c1d 0x226c10a890a865b)) (q (w 0x2abc43b81e8842b 0x2e3c0ff820112da 0x84c2e1808b182a 0x162467a89770e6e) (w 0x1cc21f6c89b02b6 0x8541f6892b00b2 0x25dc231815b053a 0x13c44f0405999ea))) (q (q (w 0x47c3078839086a 0x17042e181c70e1e 0x184100810f00ae 0x162439b889b03fe) (w 0x25dc398805902b6 0x170c44d832d19ea 0x1cdc2e083e907c6 0x56c2c480570a56)) (q (w 0x258c2c8892a80af 0x8040f481cb182a 0x226c387807f005e 0x15c4a581270242) (w 0x1cdc10985c300b2 0x56c2c48cf512ee 0xaf 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089819494550180372486),(3,1769950938648330244),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(21,62871669684270893469147278),(22,792726454291046533),(23,1044931881915957381),(24,954875284611965065),(29,972894081436418245),(33,4685909879624235917343),(35,136903760986196),(36,16711122998),(37,9298059812248247607377),(40,130868802688602808906743815),(41,67103352923391505353326740),(43,1925205),(45,122607224676495),(47,1035941177416278159),(57,7674750854955969683591),(60,8523422693281852891271),(62,8560081976655388745861),(78,7674638263315883761800),(86,1071984268623061157),(97,168),(110,14496718984),(132,846776247090651269),(141,19949268407121976427069444),(142,1319590975911280644),(149,972895730502197383),(150,117658348609669),(152,1121527164670107745),(156,999917878961668231),(161,10478448724796764299284),(165,118758598426769),(177,38388006895679902000422967),(191,140200685994143),(192,3579060208550902235167),(194,9445872507302469804233),(198,125359158239381),(213,222108194734179),(214,127008023060627),(215,140752589652169),(216,1044958822098567304),(217,123708548391060),(223,1315079681447600132),(231,6678284371163511169097),(233,8486475169636828758150),(234,1026919682631049348),(237,147279036065467034142336513585044173315239148728465484673228046357),(239,1607840598013395017),(243,86321730297989),(244,126455515504774),(246,7121298999746523095177),(247,8117540287059636330629),(257,70126220897290830721892486),(258,38388006954234394543054933),(262,122060220833942),(270,1711436584655921197),(271,262470492037476332790507159556),(273,13134550210374361653293),(277,99135754568063921825587268),(289,13208337187768912715823),(290,1720444884831576111),(291,1648378493358686257),(299,50781046352487109069176966),(307,77379886400854260035371165),(326,14905230450026009223186),(337,544992736026804304),(341,63170211380482759167868936),(353,126035017979635242799349786),(357,1148521271623147677),(360,208915598417979),(371,117268165960611931365933084),(373,8633945525139679756445),(375,8633927506343123763357),(376,9335106447525834768546),(384,4464580493531111096351),(396,14093884496543291498527),(399,8633945526239057166495),(400,544992736026689568),(401,3579091736498884837398),(407,139650863194270),(408,1711437685778292765),(411,38388006895679902000398401),(421,1153051809688305837),(424,80273342496835),(428,2028486098790218399601680219283477),(429,887298196832829572),(430,896305396087570564),(433,107599010100150317097787465),(439,247610980104290664207699984388),(446,954875284611965060),(447,1026932878649892996),(448,1026937276964839556),(457,1040437628137422984),(458,2150187984958800258232302042628102),(466,963883583378350214),(467,1035941177416278150),(468,1035945575865442438),(481,1153052358302605393),(482,8707894637619850805385),(485,3468379745757778124822),(492,12618036868861838041110),(493,15053020595190753755202),(495,923326993851793540),(498,932334193106534532),(501,986377388634980484),(503,119860593524899),(510,6247291673463565619083815078502420),(513,9445872500154570481852),(515,140204712976574),(516,9445804950007913750725),(521,12027736547755672788998),(527,77380587552798586946789552),(535,15975623494759893843988),(536,4686035998005518393373),(544,9445746397715736682697),(554,1153045214564909201),(565,37782916805580179890470932),(575,4686022487209387999264),(582,8191327264457543114887),(604,15495814512753716641818),(607,3468379745757912358932),(622,1135030266232471708),(625,31133566520765790011670601),(628,1121527164602982497),(637,1148554809076883646),(642,2555846082366163931527589801771038),(648,8302007728899599098006),(673,1153045214564819101),(677,12618144951404268740681),(686,309521886043808464727020372004),(698,1044962121572753543),(699,15101255839),(700,9445795942258902958247),(701,17114800359),(702,31133566489239492302766102),(713,77078356106882335349645474),(714,1153045214430683344),(716,37480722203628425615786021),(741,1639370194458083372),(742,1639378441399271468),(749,1135037413527748780),(754,1648378493358686254),(755,1648386740299874350),(759,9445881511201511907504),(762,1148544913472209071),(763,1144045712428351662),(767,118757927223431),(770,272378244514564324466885181462),(772,572025878461530172),(773,8634116660276118233255),(783,589330189420618157237992784041),(785,1896082519909613618),(811,15385134050509878386741),(813,14093884496543895789647),(821,9445795942809799827632),(824,1157494381789249600),(834,1157562001754161216),(835,235851754487840),(844,19949194611137382822494212),(845,106115624206397),(846,1751958533056086060),(847,1787965337157812228),(848,231452902572052),(849,1823994134176776196),(850,1842008532686258180),(851,9924825742699498405954),(852,1878069769795043388),(853,4685909891720541683732),(854,1391681010038964244),(855,3547445),(856,3800421139085892173844),(857,1769972931565568044),(859,15385071003414905397316),(860,3350797),(861,579414275919322381736131805317),(862,3547409),(863,118759403692165),(864,3252501),(865,19949194611138482535448580),(867,119687567288493311217205314),(868,3350811),(869,314470321470415540720478142508),(870,4686035996356855111709),(871,3514653),(872,3547421),(873,3383583),(874,477902587718286362491094753334),(875,3547423),(878,3219749),(879,3252517),(881,3350821),(883,3252519),(885,4612122919273859874848),(886,14499618272979467206722),(887,17614096571487847391846150224063021060),(888,6896281735733937502404431210627101),(889,1819512527466643500),(890,1842030525603495980),(892,14942340130748496445506),(894,1153027620096827559),(896,1616862093402554430),(897,671102871911718997),(898,314463067140644518311135330335),(899,1531279404348022804),(901,15237560095721782919194),(902,25502392427),(905,120960574890117),(906,3547457),(908,4612172460518827065376),(909,2150183033198643116711202311913476),(910,74961665921338910543364244),(911,99515802632276),(912,12654934849062871531528),(914,3449161),(915,3481929),(916,3514697),(917,15385134048311459332122),(918,31435797944143150066507784),(919,14610298737421724516418),(921,13208413752811003355174),(922,1878068121400131634),(924,262470492148165809933201719312),(925,3318097),(927,8633945525140149616802),(928,118757927297159),(930,1153052362330144849),(932,77379886400860857574842516),(934,314474552673922235021151223861),(936,1585320401457225801),(938,1148546560793419938),(939,92368775725188),(940,1026900988382969956),(941,900800198816596040),(942,12618036865013211799574),(943,954843394345042004),(948,1157562005512503348),(949,864771401797632064),(951,1134987379439861884),(952,1143994578694602878),(953,963850593599782998),(954,38388006850641155605127190),(955,210562987049040),(956,3449189),(957,3481957),(958,963883583378350217),(960,3383655),(962,3449191),(963,3481959),(965,2941239),(966,80273342496822),(967,1643872141999194156),(969,436899197472735254),(972,1035908187637710950),(973,1008886589873487968),(975,1153045214564909257),(976,14496743557),(977,1860053722890649650),(978,810728206269186100),(979,657604719426961424),(980,113260906021007),(981,4464575988282216226838),(984,563016480854794300),(985,1117012568181407864),(988,9408893443614701092999),(989,574473093641759578005508784260),(991,1148538865956675741),(992,574473094970082794893888102536),(996,963875879145365557),(997,99135754586077220420763656),(1002,711654512695975969),(1004,8302007721203017785480),(1005,118758598484101),(1009,67),(1010,12080586817),(1027,8486403092793753395252),(1038,130857387729062),(1039,711649014467035166),(1040,923334691171475592),(1044,206716307021897),(1045,9445804950005766004901),(1056,13208413748962577801223),(1058,1148524020469325969),(1060,1153045214430691535),(1062,127005338443912),(1064,8486475169636828758163),(1065,9445881513402145570985),(1066,544992735221399620),(1067,983027757818548728225922727940),(1068,9408974512256620175567),(1070,77078171553884201188122744),(1072,38388006895679902000275509),(1075,250089580634849888059726635013),(1077,314474552969101674194794111049),(1079,108202919607636520111628361),(1080,544992736160948244),(1082,9371972920119111884869),(1083,954862087519248519),(1085,15385147574503101579341),(1087,4649875535349972475854475179078625561311068166),(1092,228706539577417),(1093,139642339319839),(1095,118761685688467),(1099,1585320400987095071),(1108,9371972920119112179817),(1121,8560302678878136598664),(1122,8412616104406569263134),(1134,1585320400987086877),(1135,1026930674324283446),(1143,118210990252182),(1147,8560262142083443753129),(1148,8412670170691841892436),(1149,4464580493531580456989),(1150,810733703222796349),(1151,118760746066070),(1152,8412616116501197168692),(1153,69521425955105635424600198),(1154,9298185943824139755625),(1155,123708548391062),(1156,123709353525384),(1158,3189150858733424164177580376726053472253952017),(1160,140754603008190),(1162,1116972980930379896),(1163,3579060208551908868127),(1164,860283745827127432),(1165,62871743462238339919388806),(1166,262468981064678267941168398340),(1195,614085967227608361769584795798),(1213,92919269867653),(1219,124825428261900238379884582),(1220,12618036868861838114889),(1221,12618036870511105556559),(1222,1720444885033271358),(1223,14093884498192558907423),(1224,1540282755446382614),(1225,14496727175),(1226,14021056788619290386500),(1227,9408893426020367302818),(1228,1720444882952806462),(1229,69823140833611887920095368),(1230,936859235224002702),(1231,3416421),(1232,107598235323379625314820132),(1233,1148536666665377990),(1234,3383639),(1235,14093884498192760234015),(1236,3416445),(1237,12987079838376353341469),(1238,4464580493530171154449),(1239,4612235516962065334304),(1240,131401304367238),(1241,1540282755446104086),(1242,186922815889428),(1243,122060287959199),(1244,3383679),(1245,3137917),(1246,1715941285204574270),(1247,4686036011752165457980),(1248,4686035992508564471839),(1249,981901280825409620),(1250,1144031963700273247),(1251,1067452076055625780),(1252,136351589564536),(1253,12147720312),(1254,13208364209916567396422),(1255,136903760969800),(1256,119305065365576),(1257,136903761068104),(1258,119305065463880),(1259,977380080823631924),(1260,25703686248),(1261,2810197),(1262,148568824826192081376132628492),(1263,9445777926760882086064),(1265,3137889),(1266,38387453493361538668937248),(1267,1544781406935744532),(1268,9408852909568586088641),(1269,119303454752840),(1270,37782510954693659118010390),(1271,29319919496390568237596692),(1272,65288635762665729982627870),(1273,1932097572764778528),(1274,119303454769224),(1275,1148554809076883615),(1276,2941271),(1277,1153058408301666473),(1279,3416405),(1280,2892117),(1281,1616845598848843808),(1282,1544788004810915872),(1283,3579051200253008281620),(1284,3579091736498885148704),(1285,1589840494832894014),(1286,1044962121573015718),(1287,3514721),(1288,1040450275608436886),(1289,1720444885033402462),(1290,3449173),(1291,31435650338658765123092488),(1292,38388007003775639040221215),(1293,115465033918161135642271766),(1294,977386678698704960),(1295,1720444885033402430),(1297,14093884496543291547703),(1298,14093884498192558989367),(1299,8264857500384752599136),(1300,81919253839900),(1301,8633945523490613698722),(1302,977380083239551028),(1303,7822288786995836600404),(1304,8117540287063462060180),(1305,140750441906345),(1306,1008893737839919200),(1307,1860038328989687830),(1308,900801844728102964),(1309,136901278269492),(1310,16711122996),(1311,1116974629257904180),(1312,16979525716),(1313,16979230772),(1314,262470492037476332793191841836),(1315,16979525684),(1316,136902620020788),(1317,3579060208549291597846),(1318,7933005284632488460420),(1319,846776247359185044),(1320,77380661434352123495448751),(1321,7822230220958086635652),(1322,1153061705292841119),(1323,140202229817503),(1324,8560262140434176327816),(1325,4686035992510107934751),(1326,119310501478486),(1327,119305065381960),(1328,12581165904211053658180),(1329,7707625167042290613441295746039828),(1330,208915598377019),(1331,140204444549336),(1332,3514709),(1333,1044941227764777096),(1334,127554691555464),(1335,3449209),(1336,544992735221399572),(1337,1720444883154198590),(1338,110512261324936),(1339,9445872507302470000816),(1340,1144019321397502110),(1341,1040442026653720711),(1342,77379886544991440625787077),(1343,22885113960),(1344,8560158544446727987336),(1345,140750441922729),(1346,3579060208550902226973),(1347,9445804932963134414984),(1348,1044941227764793480),(1349,905329639316308104),(1350,1153060605781213341),(1351,572025880273813564),(1352,7969952819276588228756),(1353,954849442665644116),(1354,106115489980583),(1355,981897982155816976),(1356,118757793005701),(1357,274854729019115366590001463342),(1358,3449175),(1359,215421516141055859897210675204),(1360,1071984270166843593),(1361,257520848090832965900962103304),(1362,229256563998780),(1363,12618009843415648559126),(1364,194072191909948),(1365,4612235510913610252320),(1366,1134993975838171159),(1368,1711436586065338413),(1369,1031427680908943508),(1370,4686035998007330529311),(1371,3121495),(1372,3514711),(1373,208915733127276),(1374,1531270608053510173),(1375,208915733127228),(1376,37782916814587380084842556),(1377,114855074121849424556753023),(1378,8412616123095850721344),(1379,1540282755446382662),(1380,4612235510914549776416),(1381,633901471222454571343560704204),(1382,6494037633200664150150),(1383,1153052362061250669),(1384,77379886400854259230040221),(1385,1531279404348096585),(1386,1715926989070286921),(1387,209462669901844),(1388,14021056788617746677780),(1389,140202162692255),(1390,633901471222454571343560442028),(1391,108211478896886720403791879),(1392,8412616116498780954676),(1393,136902687924372),(1394,1026930671908069430),(1395,7748194942241065255946334895611948),(1396,186926976639044),(1397,6641476438213530296372),(1398,3547447),(1400,7822131103828367826967),(1401,1035937876733272169),(1402,1026930671908069381),(1403,1540314091527749702),(1404,4612235504316674703380),(1405,114360551874702),(1406,972894627567829125),(1407,1720444882952634419),(1408,1148548761561579679),(1409,4685909891720340357152),(1410,12618144956902162473030),(1411,2150128559605231334346751075393563),(1412,13909313446075121041416),(1413,716158662482231443),(1414,1148548761762881695),(1415,12101681162681919782980),(1416,9933226007),(1417,1153060605781155997),(1418,136904231616608),(1419,118761685418131),(1420,139646432976949),(1421,8117553784115361456276),(1422,1153061705292783775),(1423,4612235505416387600413),(1424,140754200363209),(1425,386578382675346380550001040468561434411025),(1426,1157563659410440256),(1427,1157563659410440245),(1428,12581652310562056060998),(1429,9482770505089715462197),(1430,14496628759),(1431,109955995148341),(1432,972888031773245588),(1433,7084252354570109820981),(1434,1873545279245434902),(1435,16710795318),(1436,116553870221365),(1437,118758598410373),(1438,136902083379264),(1439,4612235510914549817373),(1440,38388006895679900322340881),(1441,1153052362061488304),(1442,113260906135695),(1443,7748766872050519959116362566647870),(1444,574473094970082798742581878982),(1445,77380661348762287347089553),(1446,1153051262549622865),(1447,8302003217603390636168),(1448,136904298381460),(1449,1121523316177813670),(1450,3121509),(1451,1013428677844263110),(1452,124826276897696021939372087),(1453,631420150497895528918162882708),(1454,9372062948129113825311),(1455,423386199433068564),(1456,869298644079460476),(1457,4686035991410395021332),(1458,257522661627167870579594543126),(1459,126037453485805520191922244),(1460,92918800089233),(1461,14496882823),(1462,14093884498192089145375),(1463,140750441922735),(1464,9445746396616225038537),(1465,9445872500154570481865),(1466,9445786914167584997535),(1467,1535796200598241340),(1468,1153045214564909263),(1469,1153045214162247887),(1470,9445746396066469306525),(1471,118760745967749),(1472,123709353427077),(1473,140754200355032),(1474,136904701649112),(1475,103366241058973),(1476,1153027620231045287),(1477,77379886400857008009109649),(1478,77379886400860856299806865),(1479,968384432145875092),(1480,4464580491881843695638),(1481,106115489988671),(1482,186926976639058),(1483,4686036011203080994878),(1484,12617996332616766644255),(1485,7674638255618496987271),(1486,119311306784854),(1487,1873567272162672702),(1488,14295203894),(1489,1067447680156934276),(1490,4686035992508430213151),(1491,129206911442999),(1492,8302021240249378193558),(1493,136904097587359),(1494,4686035992508765798431),(1495,13208364209916567396390),(1496,544992735355641876),(1497,1585320401457127455),(1498,4686035992508765560861),(1499,13208332683068834390054),(1500,851250156950986856),(1502,77379886400854259901153439),(1503,9335106449725394895010),(1504,1135011022027219100),(1505,16711950537),(1506,1134992872366907446),(1507,140750441849005),(1508,1035914782559625239),(1509,9298185943824139460677),(1510,1585320401255530527),(1511,968361341395042451),(1512,968361341596369043),(1513,968373436358566035),(1514,4686035998008270110752),(1515,572010485097414688),(1516,1585336894333083680),(1517,869299739899117598),(1519,77078171589914098054824056),(1520,1026918033095172228),(1521,115457101809195093984813111),(1522,887303695062114436),(1523,12617996332616565317651),(1524,9150589481488032718968),(1525,7674638254518985359493),(1526,140754200232105),(1528,1116979029250982008),(1529,208915598368797),(1530,22817710147),(1531,37480722203628425615786028),(1532,1040453574143418569),(1533,999917329072070806),(1534,140204713033950),(1535,15385147564608570695757),(1536,13208337187768711176199),(1537,108202698242201286787850313),(1538,869298644079050780),(1539,9445881511203122577584),(1540,13134568226422474448964),(1541,141295566192694),(1542,210015244607582),(1543,1720444882952659003),(1544,12147720299),(1545,141295700901952),(1546,1071984270166909129),(1547,140203236450505),(1548,13208337187768912502791),(1549,108312969494662),(1550,140203236507838),(1551,38388007003775639711367199),(1552,140750441807935),(1553,15385052987366054699085),(1554,1783486482179801134),(1555,1144020420103487504),(1556,140754602934479),(1557,579421832775745762476176982148),(1558,122060287959175),(1559,140202632290463),(1560,1837529677708247086),(1561,1153049061915754605),(1562,1035953266741813302),(1563,140203303690406),(1564,140203236335782),(1565,981902380337037398),(1566,140203303690438),(1567,186923084324932),(1568,9408893441963420123298),(1569,136347495440437),(1570,118761551216787),(1571,1585381974309847072),(1572,70126220906306276918108296),(1573,8523368657784785150088),(1574,1117012568382709880),(1575,940937193163791767716250689618),(1576,118758598426759),(1577,140754603008222),(1578,140204444541150),(1579,9372080983420290474079),(1580,4686035998008270094368),(1581,4686035998005988163615),(1582,122408425186410819356295234),(1583,1053948428160475298),(1585,126037194979186909125451844),(1586,869294244891959444),(1587,14020394794663338688639),(1588,972895730905194655),(1589,574473094970082794893887996036),(1590,118761685573767),(1591,8560262142083443769477),(1592,4686036004055785652256),(1593,3579091735399373209620),(1594,65289669010057028514799751),(1595,13208945174268498190374),(1596,4686022494356415168544),(1597,886453928013460644046087569414),(1598,77077654945958299792965794),(1599,1589840495839526974),(1600,22079807592),(1601,7221260807318735326679160785829892),(1602,5172598827360402500727639825989791),(1603,196268530483268),(1604,1878069770868924493),(1605,13208337187768711651407),(1606,1765480330611507246),(1607,936845489248256133),(1608,9408902454111483855017),(1609,12986944721041146249247),(1610,1148538315999994054),(1611,881501563393400308432514744324),(1612,140203236335814),(1613,1044931881915957383),(1614,544992736026804256),(1615,122608969900183),(1616,972895727079465095),(1617,118210990096519),(1618,1585320401457127453),(1619,67102983763327300746215558),(1620,70729281737441757120184479),(1621,4686036005155297280032),(1622,118760746164357),(1623,206716307038281),(1624,193528073035870),(1625,9445795942808658911401),(1626,262463237744553761983627837444),(1627,118209647952019),(1629,136904768757953),(1630,9445777906967457898660),(1631,8560262142083443769513),(1632,136904298922153),(1633,1711436586065240093),(1634,1711437685778194461),(1635,9408893446911222489250),(1636,1711436586065240109),(1637,117111478624404),(1638,12986944728737794744337),(1639,12986944728737324982289),(1640,74961665921338909268279441),(1641,31133566520765789206003734),(1642,1540340480276619286),(1643,1585336894332600351),(1644,107598235323386772274618404),(1645,972895731307405448),(1648,3006791),(1649,1315079681447600149),(1650,99135939067026007887781958),(1651,103366241058949),(1653,14093884498193632993367),(1654,1585320400047570961),(1655,999917878962077855),(1656,5172638441441696566927977390407852),(1657,118208171507848),(1658,2040043),(1659,8486502191785355886792),(1660,1035946675980845223),(1661,1711437685778645052),(1662,484616593549198387544603745687694238883908),(1664,1585336894333050960),(1665,118761551274134),(1666,12618144960200965808201),(1667,14647106653327127003140),(1668,14905541226988472623148),(1669,15385147574503235821645)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722931,get4 s2722931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15c49d8ba711a9 0x1b0a02bccf512ee 0xdac2324059809e 0x11dc20c8a1282b7) (w 0x2bc1d4421389fe 0x8561e880cf085a 0x197214ec5c90c9d 0x18c446c432d8622)) (q (w 0xfa6351828c87c7 0x13fc3208d0b07b5 0xb7414e43ed89f2 0x167c22883cc853b) (w 0xe1410f42dd895a 0xd841ed421f86ce 0xc663248318883b 0x197c20c864707b5))) (q (q (w 0x191c3d145878cc2 0xd941b0821f06b2 0x197a1acc0eb08b2 0x30f22dbc649057e) (w 0x1be40d545c18b2e 0x22d20d5c3850712 0xd7c4588ae105ba 0xe1620e846485bb)) (q (w 0x22da20ec6430de1 0xa402c45c39822 0x27fc4d2846508ee 0x18ec5c887af0f5a) (w 0x1e7a02cc7e308b2 0x44c23d464f895a 0x1ba62f4881c8d8b 0x22d2378c6891161)))) (q (q (q (w 0x1c3e45988bf0dd2 0x1c5e02b8b5b0691 0x265a398c62d1165 0x15c10b473780ae) (w 0x1fce02b8a7c842f 0x2b4218fc057063d 0x15c56e481580ae 0xbbe02b82ee903b)) (q (w 0xbaa39fc0570e7d 0x15c56542eb80ae 0x226e02b8b749073 0x2ef245cc0571719) (w 0x15c5df48d580ae 0xbc602b82f09217 0x2d2a007c057001d 0x15c00a490f80ae))) (q (q (w 0x6602b8018802b 0x31023dcc0570f71 0x15c63e492b80ae 0x252e02b8b5a9277) (w 0x2e2a4b1c0571909 0x15c62f496d80ae 0x1d5602b875492ef 0x30aa4bfc057198d)) (q (w 0x15c3a4499780ae 0x278602b8a2a8e93 0x33c24fec0571951 0x15c1334a2180ae) (w 0x187e02b861e84cf 0x182a35dc0570d75 0x15c2c9460b80ae 0x164e14487a280af))))) (q (q (q (q (w 0x6941ed83f30a71 0xa43f186990d4a 0x28ae386897887e7 0x46e3f180d50235) (w 0x1cfa53ec11f0edd 0x1a0438b834d04a6 0x164e322859284a7 0x94e4a582530cd9)) (q (w 0x1bca38bc00f0f49 0x193c570494b861a 0xb9e34e82e6955f 0x2abe4528695155d) (w 0x1e32565c0f70ed5 0x20da568c00f0032 0x28840eb881d18ee 0x22c2d98a8b1502))) (q (q (w 0x19fc1408a55105a 0x18ec0e787ad0f02 0x304c58e4add8a9a 0x2b760618add107a) (w 0x2f6a577c8650ea9 0x2954411834d056a 0x23625a5c67f0502 0x2dd645e8b5b856a)) (q (w 0x2b7656e8b4b0185 0x24ba5a5c9ff15a5 0x208a5c5c95b0366 0xbbc0524b1d963a) (w 0x8e4225845304da 0xfc1e882a10402 0x11ec3b58383038e 0x1c74087811f0246)))) (q (q (q (w 0x18e422c847508c6 0x3942958827109e 0x18ec3d689a50116 0x2302052c8870b66) (w 0x2e36452884f856a 0x2ec41af8ac5014a 0x2962a6845910aa 0x17742f4886f11d5)) (q (w 0x2eee53f8ad2974f 0x6cc4704bbd88b2 0x239c44380e5177a 0x29656e80a51762) (w 0x8040e382b5117d 0x48c3b882810b66 0x22c46d8137023e 0x21545d8887501ca))) (q (q (w 0x21d6450854d08b2 0x1a541408bc711a9 0x6cc5dd893095bb 0x2ec4450845901ca) (w 0x21d447a4bbb92ba 0x21b2052c0a5107e 0x1cf42d089a50eba 0x1e3456981f9022e)) (q (w 0x6d40db875b0502 0x94c00b800d0026 0x116433f8aef0366 0x1cda129c0e50186) (w 0x21b61a6834f05e6 0x9d439f87370691 0x2ec2436c86d04d6 0xbe439b425384a6)))))) (q (q (q (q (q (w 0xa0443ac34d069e 0x21945dec67f15df 0x22c45d880ef101e 0x2f6e4ed875c977f) (w 0x228c45a8465022e 0x2abe22c8aaf1156 0x2abc07782b51005 0x99c39b823b10a6)) (q (w 0xc9414086810a9a 0x2f7615a87a4955f 0x5c00680130daa 0xd341a78aaf0412) (w 0x6cc5df86810502 0x214a104cbbf01ca 0x8245d846d58b8a 0x30c5ba84f109ca))) (q (q (w 0x29427884e504a6 0x82605284f11776 0x94e04585b31185 0x11944708a1d06be) (w 0x2bda557c8e715a6 0x22c3ec813d0706 0x2e9c3334af7895a 0x26943c08af711c2)) (q (w 0x116433e8aaf0e7a 0x23d438188e7110e 0x139405284f10412 0x82631a8868814b) (w 0x64443c0150e2d 0xd3c13a8736955f 0x8243aa4ba78692 0x2efe03a81e89777)))) (q (q (q (w 0x2fbe10081f910a6 0x16b439b81c50ba6 0xa0433f88b3108e 0x16b45f74c11864a) (w 0x1cdc40881c50ba6 0xc94140867f05d6 0x21a42d681f897df 0x3bc5f781b5036e)) (q (w 0xa041a7834d1822 0x2940618bbb0cfe 0x2eee15a878c90d3 0x16b40e285d30abd) (w 0x30ae15a88da97df 0x25a431a8c41917e 0x72465e873e98bf 0x21a40528c5e98c3))) (q (q (w 0x34009878c90d3 0x1a41554c5f802e 0x2fbc100861506be 0x21a64348bb08557) (w 0x141263bc6351719 0x12de30b84b71806 0x300e1be807f0401 0x2944348c7711d1)) (q (w 0xc7c4f08344814b 0x3c00c875690d3 0x1cdc4f0834c98ef 0x19d45d382fb05da) (w 0x31f2642c84718fb 0x18c464282b518be 0x80262fc0a50186 0x3102654c9fd038a))))) (q (q (q (q (w 0x31060528c5f0c62 0x85a62fc6311719 0x317c0524cb98656 0x17144b140a59882) (w 0x210416f88d10caa 0x11ec06a811b01e6 0x16cc53a83d10706 0x23644678ae50116)) (q (w 0xa41af8459104a 0xa3c0618635056e 0x300463d40f38d82 0x71c04b803e8d83) (w 0xc8421a80f2807f 0x1eb43c089a51352 0x18ec3d789ff08ca 0x1e32079cbb108b2))) (q (q (w 0x47c0918085007e 0x69c38e88030fbe 0x118c41280f3034a 0x394295863908ea) (w 0x27fc232835f1762 0xadc22c863b0f5e 0x2fd427884e50d8e 0x29431d87af13fe)) (q (w 0x18d4467403f8186 0xfc1b582b701e7 0x18ec3d789ff08ca 0x2943f28459014a) (w 0x210615b88da807f 0x2b9201fc0a5007e 0x2334079854d15ee 0x26945d880e5110a)))) (q (q (q (w 0x1ebc4ff84650f5a 0x3ce15b84590c76 0x236201fc03f014a 0x12b45984a75856e) (w 0x29401f87e495ef 0x12b404587d8807f 0xfe318803e97eb 0x94a600c38b08f5)) (q (w 0x15242ad4253895a 0xcae19585f49883 0x2922fac1191801 0x23ca01fc03f0fca) (w 0x1a0443640a5856e 0x2e2e5c5889e9803 0x2b1263dc71d1125 0x18c44794cc78c6a))) (q (q (w 0x337e070817499bb 0x2292674c68115dd 0x3f43cd4cf1856e 0xad44664cf581ea) (w 0x200c67488c099ff 0x2382686c84b110a 0x46a47fca1d11fe 0x5241ed4d0f81e2)) (q (w 0x10ae21586669a23 0x2ec4689c0e50e39 0x14ac31c847508c6 0x2e4408780c31a2b) (w 0x34662d983d29a2f 0x34565c8810f1a29 0x345a68dc2b51179 0xad44524d17807e))))))) (q (q (q (q (q (q (w 0x78405a80669a3b 0x2d60878b9080cf 0x5c10483650eb5 0x1fc03a808b1802) (w 0x27fc09b871d08ca 0x18ec5d887af01ca 0x18e422c847508c6 0x27fc66384649a3f)) (q (w 0x18ec1d584590f5e 0x43c68f88ff1a43 0xfc68b80c31722 0x11dc20e88aa9a3f) (w 0x26a44d281b30ca2 0x29fc3d787ad01ca 0x1f8c22c863b1762 0x22f44008ba7059a))) (q (q (w 0x22c46428ce90d02 0x30c68f88a5108e 0xcf220ecd17007e 0x190c3954c858486) (w 0x347e15b88cc8e57 0x15341c780f305b9 0x190c10f836f07b6 0x1a9432a865107ee)) (q (w 0x35402c80ed05be 0x27fc3f1846708ca 0x13c1c187af1352 0x18ec3d689a508ee) (w 0x1fba02ccb9108b2 0x20d2079c0850c6a 0x184a10fc82d15a6 0xf8a16ec4510b66)))) (q (q (q (w 0xfc68b841d00b2 0xadc451841d056e 0x345c67f4059883a 0x3bc686436f80b2) (w 0x16415a836f00b2 0x9dc306436f9762 0x2fa1fbc5a10bd2 0x5463b40bf84ca)) (q (w 0x1fbe00a8ad0883b 0x16602c82b906dd 0x228401f8d1512b9 0x2b7441f436f80b2) (w 0xdbc5c888db022e 0x2284440803f117e 0x30aa01fc05911ea 0x236c15b803f00b2))) (q (q (w 0x17142ac403f80b2 0x54443440598372 0x28a0bac17502a3 0x5cc1a2840f04fe) (w 0x28e0a8831f02ea 0x54663d8a351065 0x5440d98add043d 0x118c1508ab3038e)) (q (w 0x27fc31c845908ea 0x14045dc863b0f5e 0x2b0a0bac03f09de 0x26a40ba81b5041e) (w 0x5d601f863b0f5e 0x259c31d8b670f5d 0x5440d986311796 0x118c1508ab3038e))))) (q (q (q (q (w 0x13bc280863908ea 0xe120a8c175007e 0x27fc4d285f50d4a 0x3a431d87af0f5a) (w 0xbdc6028b8b01da 0x3940ba83e302a2 0x13fc27c87e308b2 0x30c5d8803f09de)) (q (w 0x2acc56988e882a3 0x48c09b417591c2 0x2ee40ba420f80ea 0x27fc47384590366) (w 0xfc277863b0f5e 0x30c0a88cdd0e06 0x1cd456981aa82a3 0x1e9400e86a50516))) (q (q (w 0x1f8c087811f08f6 0x228c2fa89ff041e 0xd9c232417588b2 0x1fc3d280d30d3e) (w 0x228c2fa8175026e 0x27fc10787e308b2 0xfb468589a50e5e 0x190431d87af0f5a)) (q (w 0x208c27f84f90fc6 0x22c40d988ab0a02 0x54401f84ef0186 0xd3c13a831e81a7) (w 0x278446a41758692 0x5d417d82ed0357 0x34a145c68d043f 0x208c14588bd0e06)))) (q (q (q (w 0x54442388b1114a 0x30c01f84ef0a02 0xa840f8834481a7 0x43c09b8bb902a3) (w 0xfc5cb8b91060e 0x5421b7c0c301a6 0x43c5568137063e 0x2e4415081c1036a)) (q (w 0x2b7455641518c62 0xbdc4ad887d1722 0x34c68a836f02a2 0x239a0a8c7030186) (w 0x3484470436f9a2a 0x30c069836f0366 0xeac663438582a2 0x43c4ff88ff08d2))) (q (q (w 0x116431d8b910f5e 0xdbc295838501ca 0x54606980c302a2 0x11d423180b50e39) (w 0x7d42c140b58c72 0xc1c2ee834503da 0x228a0f6cb971426 0x22f41458823022e)) (q (w 0x7b642381ed06df 0xb341b78a8f007d 0x11dc1c1880703da 0x43c4d289b9026e) (w 0x116431d8b910f5a 0x2d40d988a5108e 0x54401f80c301a6 0x7fc2d681d4816b)))))) (q (q (q (q (q (w 0x16b430640d383ee 0x2d20a8c8b3138e 0xd9c37740b58e06 0x1e8c06c828c83db) (w 0x1c6c1688abb0aa2 0x36637c86410052 0x2ac455d83650b95 0x1e444d4845901b2)) (q (w 0x3663208d0b0df2 0xa3646681b3118d 0x1eb422c80d908c9 0x1f8c27f84f913fe) (w 0xfc05a863b0f5e 0x2d415b83e31762 0x2e5c189887e81b3 0x26e460787af0c82))) (q (q (w 0x116423b804f06aa 0x2e4431d87ad134a 0x2e4406a83e3007e 0xadc5d880b501b2) (w 0x2d415b88a3016a 0x36614588c0816b 0x2d2168c45910a9 0x15440ed43138572)) (q (w 0xd9e140881483b7 0x76c146436f8d2a 0xa4416980e50f46 0x2a3c5d88abb1992) (w 0x1eb44d48d0b0f02 0x1164320863b0f5e 0xd4c27f84f9016a 0x76e01f84ef05a2)))) (q (q (q (w 0x2364189884b01b1 0x13bc41288cd03b6 0x366061803f0a02 0x76e1c4872108ed) (w 0x2382146cbf511c1 0x1a2c58942d184a6 0xc4e470892f1012 0x1e321c2c62d15c9)) (q (w 0x1b9c39743e398a2 0x186c0be870a87db 0x152c1ac81ed0b0e 0x26e4075846506c2) (w 0x269423b804f000a 0x344a002c45908ce 0x118c5c88bb1021e 0x231c57b863908ea))) (q (q (w 0x11dc0278d0f000a 0x43c07289ff134a 0x2e445d887af0f5a 0x1f8c06c803f0c76) (w 0x160618459016a 0x1600282b50169 0x170a01fc0ff0365 0x18ec3d789a90e1a)) (q (w 0xa1c46940b5800a 0x16fc31d87af0e6a 0x1405a85bd08b2 0x2af41718b76800b) (w 0x1d744fc8bb6816b 0x1694101858481b3 0x80e25589fa82fb 0xc8a1acc57b1169))))) (q (q (q (q (w 0x89c17344698342 0xafc255c24b05cf 0x263450986510c9a 0xb7c57c44ff8c82) (w 0x19e4101454b8c82 0x78c06c896e8407 0xbbc13681f703ae 0x24540e3810900fe)) (q (w 0x43c43c811f0246 0x16f656a8abe8b0f 0x161c40b45bf85be 0x20ec22c892d0b7e) (w 0x161e00288d714b6 0x3940d945c3807e 0x161c2e188170a96 0x24522c3c00508b2))) (q (q (w 0x13fa2e1c11f0246 0x1f443288a2502ca 0xc8c3a58ab91352 0x11642778b5f1322) (w 0x293c05144ff8c82 0x23c2051c2f50212 0x13fc4ac858715ba 0x296c41d8879021e)) (q (w 0x16022c3c00511ae 0x2c2c48a46e78bda 0x3fc107813700fe 0x1452d883b0ddf) (w 0x1c0e2c3800511ae 0x2bdc50789ab12b1 0x1944072892d0f8a 0x205c16f854b0b7e)))) (q (q (q (w 0x190400284590e06 0x21e456e47038b0e 0x319c1408b928e17 0x26e43e28067131a) (w 0x245439e8a690706 0x3dc0818b950d56 0x24b4045871d01ca 0x1c2c4ac84ef02c6)) (q (w 0x20ec2c3870311e2 0x235c22c846314b6 0x7da033c475000a 0x25bc06c81d704da) (w 0x42403f82ef0656 0x43c43c85c3038e 0x1c9c5874587925a 0x6e40eb874f03ee))) (q (q (w 0xe242be80d90eba 0x9b440e85a112de 0x1422c867d0be2 0xbfc381c3650a9a) (w 0x192c002887905de 0x7ac64f858285ff 0x17a42d0881d18a6 0x15f44b7854d0cfa)) (q (w 0x14496810f0372 0x3fc17f82a10382 0x24b408789830c96 0xb2c10b470b800a) (w 0x19c01f870a8597 0x1c0c0aa82168e17 0xbfc15081c101c6 0x1d441d8915022e)))))))) (q (q (q (q (q (q (q (w 0x3fc09b86ef00fe 0x24b400288790c96 0x1c2c01f80051306 0xbfe002806711ae) (w 0x139427885871075 0x1d2c22c810f1322 0x14496836518c6 0x1bbe0d38cec8b0f)) (q (w 0x20ec381c117154d 0x118c2c389568e17 0x161e002895908ea 0xbbc2d9826d0401) (w 0x22c2e181c70212 0x11a2084c00510f2 0x42441d846989e2 0x43c002895908b2))) (q (q (w 0x4243aa88f08213 0x4262c3800510f2 0x255a07dc0fb1615 0x426084847508c6) (w 0x422234c11708d1 0x14033898305fe 0x105c32185048213 0x1f1423d89910ca2)) (q (w 0x318c53485c70e96 0x11641b28ad31582 0x275465685c285ff 0x43c17f892d0a56) (w 0x5e416f852b000a 0xe2425b8ac685ff 0x194433e8c5312de 0x171c3a587830f8a)))) (q (q (q (w 0x2b4c5608c6314d2 0x5e4295845906ca 0x5e600289830a2e 0xbfc0bc89071259) (w 0x25ba0bcc2df000a 0x1d7433e826310a6 0x1714388874b067a 0x11641b28ac118c6)) (q (w 0x318c59a42ff800a 0x94c3ec835f0706 0x24b44ea808b08b2 0x45c187819b05fe) (w 0x260c16f81791076 0x5e62958005102e 0x1f8c0bc8c0111e1 0x19c4c1887911ae))) (q (q (w 0x25ba0bcc0050212 0x29144b1830d190a 0x2fcc27284e7086a 0x1f141158ca50a72) (w 0x1c4439187630f06 0x29a42e285c90b8e 0xd945698ac118c6 0x694002887908b2)) (q (w 0xe444b742ff85be 0x3a41af83f31336 0x11ec23384650706 0x10d44d28a15141e) (w 0x1c643de87c30f8a 0x13b43c982df0caa 0x105e0d284590646 0x194443386171905))))) (q (q (q (q (w 0x14e43bd87c50e72 0x11943b1874314d2 0x12de16f81a518c6 0x291418682650679) (w 0x1db43b087150b26 0x10d422985390fea 0x15cc0ec8a44861b 0x1d3c4d4878717e6)) (q (w 0x25bc1c1847b0e96 0x1544186896307a2 0x16cc36f84b706be 0x17142e485c70d8e) (w 0x1e4c27284ed082e 0x69443c84590646 0xbfc496808b05be 0x260c40b817912b2))) (q (q (w 0x235c08487e300ce 0xdb425b4417800a 0x171c36386df0d3e 0x13b427384590b92) (w 0x119c1f98464896f 0x1f0c3e28a15141e 0x139c27684b70caa 0x2fa1f9c2df08b2)) (q (w 0x1ad4379841b00de 0x1a8c3fa8435061a 0x2da42e483d1000e 0x2e5432a835f06da) (w 0x27fc4d48bff18c6 0x190c32283830d7a 0x28243b687630c2e 0x16cc1f985331592)))) (q (q (q (w 0x22c16f81a508b2 0x5e44ac82ff125a 0x1f8c0338983102e 0x464089810f0212) (w 0x1be00288d7082e 0x69403781811075 0x42440b88d708b2 0x1be002817912b2)) (q (w 0x24ea05fc5c3027d 0xc9c00288790502 0x604542883a8303 0x5e44ac806f11e2) (w 0x19c4c18109102e 0x19e00288d708b2 0x2b4a037c0751229 0x2722084c45917b6))) (q (q (w 0x1aa2033c00500ce 0xc0c5c3417986be 0x19c31a89648303 0x47c3c64067800a) (w 0xc0e56a865085ff 0x2892186c0750bfd 0x1a440ba43f39376 0x16fc18188e7059a)) (q (w 0x58c432880f1066 0x105e52d864108b2 0x106e03f80750edd 0x12de07f82ef0541) (w 0x11642a481df0ab5 0x321c2ad41df86ca 0x19e31580668a0b 0x1d1228bc1d703f9)))))) (q (q (q (q (q (w 0xe2443783b50bba 0x161e08f87a48aa3 0x22c42dfc4af1981 0x22ea322c0051176) (w 0x7a236fc0050b62 0x7f4100824f0af6 0x22ec0ef83588e1b 0x2edc45a41df800a)) (q (w 0x7f438681d703ca 0x214575872c8e1b 0x6e4386471b80d2 0x22fc00288bb03be) (w 0x1cf436f878102c6 0x1c6c451845915a6 0x22cc455864500ce 0x8cc1a741df80ce))) (q (q (w 0x6e428b464591aa 0x36622c857d01b2 0x145e26384d50031 0x189c03381df1179) (w 0x77e03380051176 0x1e942a580fd1001 0x2b8c06e812301ca 0x229452d8823120e)) (q (w 0x11641018cbb117e 0x13fa101c08b0b6a 0x298423244ff965a 0x15f63dd81fe8a97) (w 0x22ec2da87690c7d 0x80c45884ff000a 0x1445d8a2d0116 0xeac03388bd1146)))) (q (q (q (w 0x1445d862503be 0x3743d2406780ce 0x276c2fa41df96fe 0x152a101c45915a6) (w 0xd942a485510b8a 0x1d0c393873d0f02 0x1fca27fc45915a6 0x94e1298bf508a2)) (q (w 0x259c5e58b0f01b1 0x1d743a787270712 0x27ea06cc459125e 0x3945af454b8962) (w 0xbe42f8881c8beb 0x145c44346df85d6 0x182c3734517898e 0x134c557470d842e))) (q (q (w 0x14621471b898a 0xacc46c472180ce 0x29f23a2c0670e73 0x10841d447918246) (w 0x1e323c9c3d307ae 0x12bc091811f0fb6 0xacc4128b1f1006 0x19c22c86410eea)) (q (w 0x1dd60338b19021e 0x2d4407a80fd07c5 0x19041598b1f1006 0x1dd458c8067095e) (w 0x1d14390867900ce 0xbfe09182fe87c7 0x1dd6091811f0ee1 0x264221fc1a7087d))))) (q (q (q (q (w 0x23323ddcabf156e 0x16f446d47d98566 0xb6c22c82b3119e 0x1eee27787ba8b7b) (w 0x201e2d285b5124d 0x13c3e18d0f0d41 0x116419b8043157e 0x1eec55f83f305b6)) (q (w 0x19c16d8b1909de 0xf8e1f180670fb2 0xf8a1f9c4f11765 0x2eba1f1c7210cee) (w 0x116427146a18e02 0x19c1f1873889c7 0xd944f3898887c7 0x93c0f4470188b2))) (q (q (w 0x1eee10081fd049f 0x203a42ac2b31049 0x3d440248698fb6 0x203a43fcb1f0ed6) (w 0xb8c5b14887963e 0x256434a88f091ff 0x39447f493b800a 0x1fc3ed8141100a)) (q (w 0x209c091811f0ed6 0x19e446088f514b6 0x23fe22c8693095e 0x190458f863d10d1) (w 0x20cc091811f0f36 0x239c33d895d14b6 0xf8c49d88ff119a 0x21fc09d486980ce)))) (q (q (q (w 0x190409f807f00ea 0x1a4c257867911ea 0xf8c31e893a8cf3 0x4ec03a8cf490ff) (w 0x2c7c407887f027e 0x239c33d895d0c82 0xf8c49d88690cf2 0x1a144c0467980ce)) (q (w 0x19e61f180050cf2 0x2634342c2cd1725 0x26a43e888698ca2 0x2644140874b1572) (w 0x2604478864109de 0x21fc33f898290ff 0x19e41f188f1021e 0x1f14434487f800a))) (q (q (w 0x119c39e8a691372 0x11d4231871d01ca 0x13bc140864108b2 0x19fc4c0852b1306) (w 0xf8c478867910fe 0x45c46b4869800a 0x1e3c2e5487f9076 0x19c43088c08b97)) (q (w 0x19e41f188f311ea 0x25a21f1c8690cee 0x1a441f146798c4e 0x310c47843e390d2) (w 0x23fe002806710d3 0x24ee55f89bb17c5 0x255e46b8a5b1075 0x154c4b285ad0555))))))) (q (q (q (q (q (q (w 0x1cf43d186af0532 0x2af405a82870e8e 0x205c46b823b01de 0x21e41b788d50c8a) (w 0xaae140834f059a 0x187c30984450ef9 0x15ac4b785a1109a 0x1cd43e882b10cc6)) (q (w 0x1d4c3a58ab915da 0x45c103825d1322 0x140446b8333050e 0x260c32082ab1076) (w 0xeac002845908ea 0xd34183834f058a 0x1ac44b742ab8502 0x8ec08b80ef07ee))) (q (q (w 0x1cdc41d88d7102e 0xd341558a5519d2 0xa040028879069e 0xdbe0b188d68557) (w 0xbac08b83cb102d 0xd3c1a6832511ae 0x260c52a883b09e2 0x21e4155895906de)) (q (w 0x94a155c281000a 0xdbe496895913aa 0xac21fbc86111ad 0x26443a98aed1842) (w 0x13c446b8287022e 0xfdc4c18a551076 0x22c54581d706de 0x1414082ab125a)))) (q (q (q (w 0x144c083e300ce 0x11342a342ab91fe 0x14bc2ee83c287ef 0x19042778ceb0c9a) (w 0x191622586148787 0x18fa47fc5bf0555 0x1ce447949638b4a 0x1b041b183ec9337)) (q (w 0x15421f6c4ed09ce 0x1e0c15988d10b62 0x2b0435485c50e46 0xaac1f1845906ca) (w 0x19c597806705b6 0x154615583e30a96 0x1534033857b0b79 0x15442a58067165e))) (q (q (w 0x233a2a8c2ab07c6 0xaac15985bd8c4e 0x1a7a2a8c55100ce 0x141408986c7037a) (w 0x152408484e306c6 0x1d0c3bd820306ca 0x23d2089c45915a6 0x4c42ee8ceb0af6)) (q (w 0x26e408988eb0b4a 0x19c22c8ad30e7a 0x23fc47388c10fc6 0xf8c155854b11c2) (w 0x15441558b3d0aa2 0x80c3a288f28407 0x14162df89548407 0x20722a8c5a51975))))) (q (q (q (q (w 0xd9c419474584ba 0x105e4328a5b082e 0x233420b857b12b9 0x18fa20bc5050aa2) (w 0x1420b89d5100e 0x105c2d884fe882f 0x14160878990882f 0x275415583e317d9)) (q (w 0x80c1f18005082e 0x15ec46d44178556 0x2f24553455191a2 0x25cc47fca55106e) (w 0x33f42e28b4c9357 0x3bc17183fd14c6 0x17b444082671036 0xf0c4d581310af6))) (q (q (w 0x1d1c35783650502 0x1d0c3bd8727134a 0x27fc3b18a690f8a 0x16c4569873d1372) (w 0x80c1f1806708b2 0x138a1fec4170556 0x44c1c4810907da 0x1cf43c080670a92)) (q (w 0x116456987430ef6 0x44e20b87e307fa 0x1774102857b1261 0x201c2a589270262) (w 0x1d843e683c2840b 0x19043d187350f7a 0x202436f834e8787 0x13c408b8b5f01de)))) (q (q (q (w 0xf0c4988a55105a 0x16c414088c7050e 0x8142a4854d08b2 0x105c089854b10b6) (w 0xaac10183e300ce 0x8165a68cfc8227 0x7e21e1c2070e89 0x254a1f6c1b5036e)) (q (w 0x24921fec6270b7e 0x233c0b184178a96 0x1b7c5d347358c4e 0x45c35880ef1022) (w 0x25a44af8a55106a 0x189c14083ed119e 0x80c2d8811300ce 0x19e236fc3e30556))) (q (q (w 0x189c20b46798af6 0xff439a86790dbe 0x44e08982ab07c6 0x2c421feccbb12a5) (w 0x76c06c80e500d2 0xd942a684590e02 0x185c10240d9925e 0xc1c18f86630476)) (q (w 0x1dec5568175069a 0x1d0c5af89b90e4e 0x20640778abd0e7a 0x4c42ee85ed04ce) (w 0x16c414080d912e2 0x256c277887d08b2 0x152c49783650b7e 0x364313896681b3)))))) (q (q (q (q (q (w 0xaac10183e300ce 0x13fc4b840d98226 0x152c49785b10af6 0x3644c2862712ce) (w 0x36608983e30556 0xacc089c68b11e1 0x36403388d7000a 0x841dc41db800a)) (q (w 0x80e31689648043 0xa2c63e8b5d1075 0xed2102c87911e2 0x1c84102428b886a) (w 0xaae00280d912b2 0x1c8443c8c7d11e1 0x36415584ef1306 0x2c4c40b42ab800a))) (q (q (w 0x26443a589ff157a 0x1c8447883e388b2 0x140ed80d900ce 0xc244a542ab8556) (w 0x105e00288d68613 0x105c08b821f1075 0x364155872111e2 0x76e00281db10f2)) (q (w 0xaae41d811707c5 0x76a1f1c4f1097d 0x1daa06cc0d90c4a 0x151220bc11f0246) (w 0x3bc40d44bf895e 0x184c12e890a89ff 0x14bc21a834f069a 0x19e6258888c8a97)))) (q (q (q (w 0x4fc09d80771595 0x7b220bccad082e 0xe041e841ed86a6 0xe062eb873686a7) (w 0x235a2ebc077026d 0x76c44e46df950a 0xaaa380c625000a 0x189443c889d043e)) (q (w 0x1832155c8d709de 0x25fc2f484070702 0x32f421787528703 0xb34485899101de) (w 0x2a341a78117102e 0x87c10282811076 0x162446b8287113a 0xaac4ac862510f2))) (q (q (w 0x260a102c68b0c4a 0x192c10286710702 0x25bc43c87010b12 0x22c54042058c4a) (w 0x8161028a468557 0xbc30685cf03a9 0x242c30585ed03f2 0xfb451982fb05da)) (q (w 0x231a203c28f0502 0x101c0614671856a 0x7fa203c7010b12 0x2342390ca6d13c2) (w 0x8142038735856a 0x216c0458a6c880f 0x252e51980c2900f 0x182c455808b0e41))))) (q (q (q (q (w 0x252c17d82ed05ee 0x101c38085890186 0x252c31888b49297 0x18b444a4407880e) (w 0x16444d5ca331297 0x108464d83a49377 0x242c2f686130c3e 0xbec305828107da)) (q (w 0x22d24e4c47505da 0x26ec17b89c90e6a 0x101c1d585911296 0x81610287010b12) (w 0x1c82203c2b51815 0x1a2c10247018c16 0x252e3168960840b 0x1a2c1028a331131))) (q (q (w 0x1c06045870092c3 0x258417d82ed1132 0x142c4896b1252 0x2266312820512ea) (w 0x1444c85911295 0x816312820512ea 0x2a3440b84590dbd 0x87c41d836f0502)) (q (w 0x1a2c312889d10f2 0x162c34589aa86df 0x1b7e102836f000a 0x226639082590c19) (w 0x2784045890b0b9e 0x1ffc3fe83131022 0xc4e17e82ed0c96 0x13bc55e8a010a95)))) (q (q (q (w 0x152e002858908b2 0x223444a841f1125 0x18342e78952883f 0x22c390825905ba) (w 0x152c20f86710ffb 0x242c002858912ee 0x201c421441f85da 0x1b7c189841f0a97)) (q (w 0xdbc002858b0b12 0x2944450441f840a 0x173c46747ff912a 0x1c8412c860d056a) (w 0x5b40498b22900f 0x1f543f38929105a 0x262c40380850116 0x1d1c39e86d1134a))) (q (q (w 0x162c2c48459157a 0x201e12080ef000a 0x201c3fe8c7d1261 0x16244bb87ff043e) (w 0xb3448580050b16 0xc4c2a582fd05da 0x162436f87e3083e 0x8141b780050b16)) (q (w 0x242c4f0889885fb 0x211c44189c70116 0xbb432582fd1156 0x162c2c486df05ee) (w 0x1a2c102836f000a 0x1894519889c85fb 0x259412e8a768627 0x27842c4858d069a))))))))) (q (q (q (q (q (q (q (q (w 0xbb4485889d03b6 0x25d417e82050626 0x76e345862510f2 0x76c176c58f0009) (w 0x1d6a0edc20505fa 0x81600c800f002a 0x240217ec28107d9 0x347447843138c5a)) (q (w 0x76c460862503b6 0x17ac55041db8c62 0xca61948cb886df 0x2f9220fc9b91819) (w 0x404549454b806e 0x1ff628c848e8dbf 0xdba3ffc49519b5 0xd5c48e436f8b3e))) (q (q (w 0x1a663f1869886af 0xb2a361c7e30d85 0x12b412942cb85de 0xe0633f838084a7) (w 0x1aea380c5a70e01 0xd541ca46bb801a 0xe566068ae686ab 0x21ba403c1991219)) (q (w 0x16bc590486f8b1a 0x47608e81be9127 0x18940ed8c431175 0x104c67085e4912b) (w 0x225631888948827 0xf3a0a9c1530325 0x200a0c6c141031a 0x3bc455489981de)))) (q (q (q (w 0x13fc45f489d9012 0x1ee400c8716921b 0x25ca38bc5130a12 0x22d248ec9690b16) (w 0x76a494c8b30b16 0x11da0edc8950fca 0x18c40ed494b8aca 0x258615b8c3483b7)) (q (w 0x262e2c8858b124d 0x262c492858f12bd 0x6dc61b88809317 0x21343be861e9357) (w 0x161a4ddc2110bda 0x8dc0ea45878246 0x85a4e3c1f9005e 0x76c520425184a2))) (q (q (w 0x117c32384b89393 0x106461249db89f2 0x279e23e8a1b10ae 0x286c23c824b1331) (w 0x279e4d289b913ce 0x132626484d7155d 0x135e27c845f08f1 0x1ba27cc46117cd)) (q (w 0xae4427406f80fe 0x27ee37a8c3093f3 0x76c500c2b51191 0x76c31788ad127a) (w 0x9544854a358c4a 0x2a2a523c34d069e 0x7840694a4f8116 0x18342e789c694a3))))) (q (q (q (q (w 0x22fa2e7c5a10c16 0x82c1994a618c6e 0x1cdc02b4a6d840e 0x1424629405785f6) (w 0x2a4e68f88e694fb 0x32fa550c2b311e9 0x12a431f4aa78b4e 0x2ade14181fe9563)) (q (w 0x14e2561c2711215 0x8e40154acb8872 0x9cc10b402b819a 0x2b46038813684e7) (w 0x11dc23c804f06a9 0x2b5603d875a86ab 0x216a56ec19d107d 0x206a573c1b7149e))) (q (q (w 0x1a2c6594add95ba 0x2bde2538b3095d7 0x25ae2dd886f12d5 0x2edc37682491919) (w 0x1b12124c96b10de 0x1b435a800708c2 0x2b7c1da83bb0046 0x23a2003c7e30712)) (q (w 0xadc46740238b22 0x23ac2c588e88777 0x23a42c888e088c3 0x2b7e15a89008d8b) (w 0x24c2587c5911021 0x22aa588c9730b1e 0x1eaa589c8b50b1e 0x1941d24b218a02)))) (q (q (q (w 0x1e6a591c57f0b02 0x1a0c0894b2d80ea 0x192418b865e8227 0x14ec25e84da9663) (w 0x3440bb81730802 0x2bf60408afc966b 0x30a59ec5ad0185 0x17ac2bf4b4d8b66)) (q (w 0x107e20f87bc8bd7 0x2b25a8c2e31591 0x81c1ee844b0bee 0xfee1fd8094815b) (w 0x1a822fbc5b114cd 0x2e62350c31b03b2 0xba44bb4a678a02 0x2f1c44d88d516bb))) (q (q (w 0x194e567865296bf 0x225644a89571301 0xe9a4abc2551711 0x2b7c46f4acf985a) (w 0x2dde15b88ca95bf 0x13142a04b8791ca 0x2e2615b88c8898b 0x76c4574b8b91c6)) (q (w 0x27244a64b91915a 0x2e661cb84849393 0x2e625d3c3651811 0x11025ccc50d092e) (w 0x1074220c4970a1a 0x76c4e14bb196e6 0x2ea400c49c39876 0x21dc086812f074e)))))) (q (q (q (q (q (w 0x126c31780d30b9e 0x255c10882070c62 0x9ac1a6825d151a 0x16522e7c0c30d1a) (w 0x173c2698595889a 0x2f7448a44d38d1a 0x4ec4c981210f1a 0x18c4312849b09a6)) (q (w 0x134c0168b3a89a7 0x126c346826b12ae 0x141c262402d8186 0x211c15a8878898b) (w 0x126c201890b1096 0x100e318868d0c4a 0x100c1f7890b1465 0x30c34684c5005a))) (q (q (w 0x1a3424d8b7b0936 0x126c2628bb1005b 0xfbc4cb8bf50d1a 0x126c2628b73001e) (w 0xb6346802d0882 0x1efa201c1f70185 0xe842bf44418996 0x19c51444d38be6)) (q (w 0x27422e7c8b7115e 0x21c45545f38c76 0x47c3d3468d8fba 0x20604380810fae) (w 0x20b43f3811f15a9 0x50409d89930102 0x2b5617d831e8103 0x1ba62e080650dd1)))) (q (q (q (w 0x2dce46581db1191 0x10a5d4c00511c9 0x12bc5c242d985b2 0x2ec616d8042970b) (w 0x2cb25e3c5bf0185 0x16c45354b2d80fe 0x2f6e14081f69793 0x218c1cd81b70b09)) (q (w 0x147c28c8aae97bb 0x2e463178b9097cb 0x211a5f3c5b107d9 0x5c3b582b30c56) (w 0x1e3443c8013001a 0x303600b800d0026 0x1512607c2b70f19 0x303c3b54c218936))) (q (q (w 0x5c009800d181f 0x1d5e2d38756984b 0x1eaa2d3c5a70185 0x190c12442af855e) (w 0x3032618c5610c82 0xe1c1da4c0d984a 0x211a61bcc8b184b 0x10b40c84c3b8c6e)) (q (w 0x2f9a628c487194e 0xad406188790502 0x1a445f64be7981a 0x319e21083a697db) (w 0x224a5b8c4cf16e1 0x2f9c3c64c778d22 0x2f9e009800d002e 0x18dc42f81cf0411))))) (q (q (q (q (w 0x210a104c87d108e 0x2f9c1048c0d15ce 0x210e31888468413 0x210c104862b10f1) (w 0x284a104cbe7108e 0x143c610484393b2 0x1d5c5ee49d98d02 0x2f7626185408eaf)) (q (w 0x3192538c7b114e1 0x2f9e0da8c0d01fe 0xfbe26784c307dd 0x144624d81250a21) (w 0x1dba1d6c3ad0aad 0x14346164c0d8c4a 0x31962838c2c9843 0x4da63dc67d18a5))) (q (q (w 0xe645a44c8381fe 0x188457c43998b46 0x168e35682990c36 0x27fc4cf89a108c9) (w 0x188631489408c37 0xe842f546ad9306 0x34421380c68743 0x17ae28d8488818f)) (q (w 0xc7a4d0c9f30dfd 0x22e413f834d0466 0x1364265800e9173 0x2be626783f693e7) (w 0x250446d82b514c1 0x8d42a546ad8d5a 0x298601c8b3a8a97 0x1eea642c19d0a65)))) (q (q (q (w 0x38a3ddc1fd18da 0x18941014c6d81ea 0x321e33e8c068407 0x1912645cc5d0de5) (w 0x16b430a45d98bb2 0x58432846458ba2 0x14cc22f86430972 0x228a25cc6c70e5e)) (q (w 0xe2e1c5847d0232 0xb3416f88451149 0x195411480948d8f 0x1ae40a686c702d2) (w 0xf6c41188bf0d92 0x139c27884ef0a5a 0x26b43ee869f0716 0x1eb44d287b70da2))) (q (q (w 0x283c21b84b917e6 0x29bc3d789a90f6a 0x11d45c888bd0c76 0x5aa04ac8a7116e) (w 0x9c01286c9029a 0xda4115855b07b6 0x19fc62988b4829b 0x139427688a51862)) (q (w 0x229c29c852f034a 0x229c0a680948457 0x35c0b44095916e 0x67408d40d782da) (w 0x215c27c80db02d6 0xc1fd80d70a5a 0x237404a40018002 0x12e41ed86b90002))))))) (q (q (q (q (q (q (w 0x171c2e4822b086e 0x194432a86170c86 0x1e043948a0f17e6 0x1b444cf89a9134a) (w 0x1ebc3d687b514de 0x26b445f863b0f6e 0x22dc4538901151e 0x3162000c3ab1166)) (q (w 0xe5c007400389de 0x10045574095932e 0x75206bc4bb0846 0x288c45140db840e) (w 0x130c557411b8c82 0x5a62df8882829b 0x30a0b5c25f0171 0x97e0a0822b80fe))) (q (q (w 0x1e921c5c0751105 0x122425cc1270242 0x14b6045888289f3 0x85a35cc5b10185) (w 0x49441146c784ba 0x1ede2238aae8d93 0x2dec38d83f7155d 0x113455743f7898a)) (q (w 0x145c2a044c5888a 0x131228bcb7b0a86 0x150e2a085470a0e 0x1854309823b0d8d) (w 0x2be40a646c7858a 0x536248854316f6 0x1e043bc83ad1399 0xeb62a487bd0f86)))) (q (q (q (w 0xb3418386a9173d 0x150e320834f069a 0x150a422c4a1115d 0x4c445683650bba) (w 0xa0431386291166 0x150e51d86910b62 0x1634422c0671089 0x189c31488b3115a)) (q (w 0x22d42d8863f116e 0x1a440b488b10a86 0x215e092848e8a87 0x22ea03ec27f00f9) (w 0x211445645438a86 0x22d42c688b70c52 0x17dc31388b30af6 0x265e0dc8cd8908b))) (q (q (w 0x22ec2a18845117d 0x21162ce81308a87 0x208a2a1c5431105 0x28a4082819d0b0e) (w 0x31dc4554a23915a 0x30c622c8c72973f 0x150e45d8543173d 0xd62554caa90a5d)) (q (w 0x189c03388b30b1a 0x220a1acc883116e 0x1a445c14b9f8bee 0x31660ce88009707) (w 0xbac17c85ed1039 0x327e2278aae991b 0x205444d827105d5 0x32ce22589de994f))))) (q (q (q (q (w 0x12e265cc08b1895 0x284465c80d70e26 0x2404494888317f2 0x122a5fcc4950c66) (w 0x2f942444cbf8972 0x331e5dc88bc9983 0x2292567cacf1929 0x10cc0b54cdb8fca)) (q (w 0x22bc00288ac82d7 0xdfa219c49b094a 0x11cc1ff83c70c66 0xf1e042888286ff) (w 0x215a66ec1a71149 0x1f7242bc42101ae 0x215c411819f088e 0x125424248579162))) (q (q (w 0x208c24f8cee99c3 0x33a63ee8321033e 0x33b65c8802d19b5 0x33be2c4857f1625) (w 0x33bc21a88570641 0x109429584210886 0x144445848579722 0x215e5c8842110ae)) (q (w 0x33bc21a84f70545 0x33b445884210886 0x68419042a3884a 0x22fc3338675114a) (w 0x110c67784350546 0x109467688b10842 0x215c41142a381ae 0xd9439842a38546)))) (q (q (q (w 0xe0c21a88ab076a 0x109424f813e884b 0x4940c880c5091e 0x1ed441187dd0e52) (w 0xc8431d819d0346 0x12f45c880d7086a 0x100455784cd1002 0x1c6c45884c9115a)) (q (w 0x72c49440c58546 0x122424284b90736 0xa040458201093e 0x336c5c885891106) (w 0x31418980c501ae 0xa8e02786c2818b 0x119423b89910052 0x1d844ff89a508ce))) (q (q (w 0x1164277852f0ec6 0x25ec63687a4884b 0x64422b80af1106 0x22bc09280d7097a) (w 0x2ad4411815d084a 0x228c45888bd086a 0x22b420084db07ce 0x3142264c0c509ba)) (q (w 0x132424f848d08a6 0x2ad44578823024a 0x22f406b8435084a 0x228c0ae84bd1162) (w 0x31426e840109b6 0x1ba41d2448d915a 0x2bbc44143a58b82 0x211c15b88a50cfe)))))) (q (q (q (q (q (w 0x1374451848d117e 0x2fbc182448d818a 0xd3c01d834d058a 0xee45288830502) (w 0x100448084c5098e 0x123429d853d018a 0x123624684510fca 0x502264c9010c66)) (q (w 0x118c1d589d708e2 0x220c24684c90116 0x123624f848488e3 0x1ca41da803b15c1) (w 0x18ec47e83830f6a 0x22fc4578a8f090a 0x131c4568c53000a 0x114426288ab0986))) (q (q (w 0x35c21a853d0a76 0x11c406288bd0802 0x314c33f88a4898f 0x2ad419088bf0342) (w 0x132609288a31046 0x1222266c67f18a5 0x3f41f544c98992 0xe8c060817301ea)) (q (w 0x208c092848f0322 0x1ed4507852f09ee 0x211c547863b059a 0x22f423888b1097a) (w 0xf9c22b843501ae 0x31426e840109b6 0x2fbc12b4675898e 0xd7c1b28ae10e1e)))) (q (q (q (w 0xe0c1d180c1076a 0xcac3fe8191042e 0x1ca44118125161a 0x18ec19087b50342) (w 0x22ac25e8561108e 0x11c445888ad078e 0x17a41f38457086a 0x19d445f84cd114a)) (q (w 0x31420084c709b6 0xe6c674425781ae 0x35c21a825708a6 0x95e26388b108e2) (w 0x35c21a84950991 0x22f426388b108e2 0x229212bc257018a 0x132c40084cd034a))) (q (q (w 0x30bc66e87dc8657 0x22fc1958aaf088e 0x1ed4507852f09de 0x22b431d83211046) (w 0x95c45780050602 0x11c420080d7086a 0x50212bc4c71162 0x1222195c4b9020a)) (q (w 0x67c19044c7893e 0x11443ee88b10993 0x494411843508a6 0x133623880d7098e) (w 0x319c03180af0321 0x3941b0846c815f 0x13cc1758b350dda 0x121c45f825b0182))))) (q (q (q (q (w 0x1b643fe81910326 0x208c0d48125015e 0x35c42388b7114e 0xf1c05d88ab04ae) (w 0x12f425a84cd018a 0x132c456815d066a 0x22fc33f88748177 0x2abc42380bb09ee)) (q (w 0x2ee1428401088e 0x208c09280af090d 0x200426e819d092a 0x133412b80c501ae) (w 0x2ec66d40af8a56 0x111c55784bd015e 0x14bc3d789ff0802 0xc8431d87b5141e))) (q (q (w 0x121a057c43508e2 0x208c26d8125092a 0x115c0cf83e70842 0x14ac19080af0fba) (w 0x31420080d7086a 0x14a057c4cd08e2 0x14440928c6710ee 0x2ee43b813880a7)) (q (w 0x1b2c5ff803b1165 0x2a3c18e865d05ca 0x319c64a88bf0c82 0x14c41182b70176) (w 0x133420088a71146 0x12f425a87ad1372 0x2fcc0a688ad098a 0x35c29d85171002)))) (q (q (q (w 0x26a405788b10a7a 0x22d4238863b0f5e 0xee06288bd04ae 0x1eda029c38703d9) (w 0x208c3ee88010882 0xc8418081a7034a 0x144568401086a 0x2be238803b115e)) (q (w 0xd3205dc4c30989 0xc9c33f866d0c06 0xc040578823114a 0x35c21a80bb1162) (w 0xec4578005115a 0x2ec45840af88e2 0x18ec3da8a0f1a02 0x1445680af117e))) (q (q (w 0x10d4238803b115e 0x22ec0b488b08077 0x10844d140af8076 0x30613286f48177) (w 0x22ec31f85fd0ccd 0x22ba062c0d70076 0x22ec51684a106b2 0x31431488ad0076)) (q (w 0x14d2062c03b1176 0x4e627b831518fe 0x26e451d84ef0235 0x2ad4411414d8ec2) (w 0x128424488a3024a 0x28ec29c814d115e 0x2eac21288ae829b 0x200441184cb115a)))))))) (q (q (q (q (q (q (w 0x22fc0a681a50342 0x2bc06b8435018a 0xec2a188a51176 0x31431484da818b) (w 0x192c20080af0a56 0x31601d88bb1476 0x1da4277877717c5 0x28ec2a188a51146)) (q (w 0x31401d88bb086a 0x2eac411414d815e 0x22fc51d81390353 0x150c45280c50cee) (w 0x22ec06b80af086a 0x3160a688af0076 0x22bc06281a10351 0x150c45280af029a))) (q (q (w 0xee06b803b1176 0x22ea057c7e51175 0x1b2424340c58c52 0x22f206bc4e509ee) (w 0x178c3c7414d8c5e 0x23da0d4cbf70b9a 0x14bc21a88830b66 0x283c45e8b91093e)) (q (w 0x28ec45d863b0f6a 0xa044524257931e 0x1bc444182dd056e 0x177457082571162) (w 0x22ec45e831d0cc2 0xd7c2a6898f1476 0x9964c7814c84af 0x95e13282571159)))) (q (q (q (w 0x155c2ad82250351 0x2cc445b88a704ae 0x197c32386170cc2 0x18ec3d7899f063a) (w 0x6a64c78a3b1176 0x26640d4815b1485 0x1ebc4ff831d117a 0x263c51d88bb0c76)) (q (w 0x306c53588a48353 0x22c0d683d30fca 0x22ec5c8839b093e 0x220c03c864b1476) (w 0x28ec45d89290b12 0x2aba03cc62d0c96 0xaa12bc51b0a42 0x4fa015c26f0162))) (q (q (w 0x2240614265824a 0xc0660d83d285bb 0x28421c3cc590a65 0x6a445143c7824a) (w 0x1e431d87ad1372 0x1e920d4c62d1166 0x23bc441442581f2 0x2aba220cb91024a)) (q (w 0x1c6c29f44578166 0x22c43788451092e 0x6a441144719722 0x28ec45d84e50882) (w 0x1a1c3c444bd8c96 0x16cc0c285dd139a 0xe0c31688b300f2 0x220c5c8839b116a))))) (q (q (q (q (w 0x22c40cf88bf0ce6 0x12f445f850f17ca 0x208c3ee8b9109ca 0x335c45f41858882) (w 0x283c4e685dd17fa 0x18ec3d687b50f02 0xe6c45a838300f2 0x11c40cf862d1166)) (q (w 0x22ec5c88397030a 0x1104411864b1476 0x16cc57541858fba 0x1640fd44419106) (w 0x16cc14180890c1e 0x15cc2ee81d71106 0x1eb44cf8781139a 0xe0c03c863b0f5e))) (q (q (w 0x2e441cd88b50a92 0x22cc3258a3b1176 0x1660c284530c5a 0x22c402c8bf50185) (w 0x2e4402c848c8113 0x22403c8c9c830b 0x6843258a3b1176 0x112c2ea8441114a)) (q (w 0x13942918be51046 0x2245c888bf030a 0x35e24f80d680f3 0x28ec45d81a900f1) (w 0x4945c841858c96 0x2e4424581851046 0x35c5c8849f00b2 0x2e4402c808900f2)))) (q (q (q (w 0x1e61b0846480b3 0x14ba044c5970741 0x2fdc06bc4f3086e 0x192c02c88ab114e) (w 0x9c022811c830b 0x117423683bd076a 0x8940c2815b1846 0x267c4538cd90aae)) (q (w 0x30fc3da8a0f0e52 0x164431d87af13fe 0x28ec45d80591156 0x187456940458c96) (w 0x1ebc4ff8ae1008a 0x22ac45985910c76 0x192c51d88bb00b2 0x19342558a12808b))) (q (q (w 0x1eb415f89a91372 0x18ec5cb8a8f0f5e 0xbe4528411d8c82 0x1d4004828105d6) (w 0x2b8430d87ae82b7 0x16b40dc863b1166 0x7fc0fb88ab0b12 0x61614085431516)) (q (w 0x241c5b58b130865 0x1840f285431162 0x211c14082668353 0x1ca421a800685f3) (w 0x9fc06789a50f02 0x18ec3ee87ad0f6a 0x275c4578b13135a 0x4342318495094e)))))) (q (q (q (q (q (w 0x174004801102ba 0x150c45181e5116a 0x18403a81370352 0x296c411400796d6) (w 0xa0433f8ca9117e 0x22bc2e785891252 0x211c02c849f117a 0x14a02eca290a86)) (q (w 0x11b42b9845d08b6 0x1ebc4ff887108ce 0x2c4c31d87ad0f02 0x394514805d1156) (w 0x20041758b6b026e 0x1d40208847116e 0x22d403081e103ae 0x1c2a188a303ca))) (q (q (w 0x1c17c880080a7 0x22f2003c1e100a6 0x16241838823183e 0x1c841a68815151a) (w 0xbe445f821104d6 0x1d42a1884715de 0x9ac0694053800e 0x1c03a8009040e)) (q (w 0xbac140834480bb 0x34e400884700ba 0x34c1a085ad03fd 0x2004029800700ea) (w 0x28a4107882281a7 0xc1c5cb8cd909ee 0xd1445e88bf0372 0xa04345867f03ee)))) (q (q (q (w 0x152431d87af133e 0x22ac58980d31166 0x14c2a1800700ea 0x211c02e82eb116a) (w 0x1c03a8a8b1002 0x1764ff870680a7 0x1c03a839300a5 0x50425c85ce80a7)) (q (w 0x2a22069c433027e 0x22c406981a98b12 0x1d4004854300a6 0x1d40d44053800e) (w 0x181c06840d3800e 0x7541668235069e 0x2e4445e88af0002 0x7fc0fb85ad0a86))) (q (q (w 0x244d687dd04fe 0x34c029800700ea 0x225c41140018a86 0x332c09f85871446) (w 0x283c00088ab13ae 0x19c456863b0f6a 0x1d400488b7115e 0x432000c54301a6)) (q (w 0x49c09b813f092a 0x1502003c0090022 0x1ee2086c5450076 0x22fc340810d15f2) (w 0x161c41188a31432 0x22c44568433027e 0x2e440008067117a 0x22dc0698007115e))))) (q (q (q (q (w 0x57403a80090a86 0x341c397400180a6 0x1e27785df1312 0x834029c22b0971) (w 0x12e409781ee81a7 0x4140f741a9892a 0x78462287a483c3 0x141c55784cf0352)) (q (w 0xe2c24a80d30a1a 0x139426c838681a7 0x269c45f84891982 0x1eb43da89b9141e) (w 0x12540a68bf90c76 0x125412b8488829b 0x6244bb80cc8353 0x1e9407c80e302ae))) (q (q (w 0x1f74038807b0912 0x200447e89ad114a 0x2a3c0d484d9081e 0x208c01d8bf9108e) (w 0x125423a805313e2 0x22aa066c62f117a 0x53406681898a5a 0x30a0a6c8a300a6)) (q (w 0x333c3ee81a9810a 0x13941dc87270ece 0xd7c24584890706 0x1e9407c814d08e6) (w 0x6245fc8069092a 0x7be24a8ca0829b 0x12241c184e51545 0x1f7421e819f0916)))) (q (q (w 0x6240f7814d00f6 0x5365fc8069092a 0x5360a680d31161 0x122c31d83831611) (w 0x1e920f7c47306be 0x7840f780f91942 0x34c4588189019a 0x1a424a8bf9029a)) (q (w 0xcac029c053018a 0xa1406840cd892a 0x41400087a481a7 0x1ffc09e8883114a) (w 0x33402984950fca 0x53818a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,869293695471509556),(1,4686035998007800332320),(2,66527433515093),(3,31241013746371141844342455478259598410942477549572),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(16,99135754459968184181366789),(17,8412580055267511181376),(21,515044718680813029445344657553),(22,139103322169537),(23,1044931881915957381),(24,954875284611965065),(29,121510062096436),(31,1013420429225042077),(33,4685909879624235917343),(34,76472970616640665281011764),(35,136903760986196),(36,16711122998),(37,9298059812248247607377),(40,130868802688602808906743815),(41,118211795648564),(43,1148557006153949346),(44,139101711269940),(45,122607224676495),(46,1878056575655550996),(47,1035941177416278159),(51,6235476935654773530676),(55,1116985626119446648),(57,7674750854955969683591),(60,1531270608053706825),(62,8560158537849054044293),(64,972858888204566544),(68,127008962699471),(74,8043748802220925706402),(78,7674638263315883761800),(81,58337349278957948676317332),(82,1135012667536121911),(86,76775349870719781553152165),(87,136351521972276),(90,37783433354946641343717405),(93,1148536666665394383),(95,9150557925499751923832),(96,123616576058105324443631633),(97,168),(99,932341889620869256),(105,936854835097075848),(107,1585336894332985417),(108,761166618121920597),(109,1026919682832375940),(110,14496718984),(121,815244450481340432),(125,815238954265788563),(132,3800484190580992712726),(134,9445746397715736461364),(137,141304223694912),(141,115459057173089500084576308),(142,2576175541247500710422227242614812),(149,972895730502197383),(150,117658348609669),(152,1121527164670107745),(156,38388006895676052367212575),(161,10478448724796764299284),(165,118758598426769),(168,633897237842002364171157274676),(169,8191340761509711290518),(173,58337644476406572422242439),(177,38388006895679902000422967),(180,136904298627124),(181,131402243891334),(186,9445602263832808669343),(188,1878109354898137148),(190,75264155630653002701127814),(191,140200685994143),(192,139100368961693),(194,58337312385471998736375860),(198,68916926151806324791885960),(212,1187977),(213,77378373736312819101745311),(214,127008023060627),(215,140752589652169),(216,1044958822098567304),(217,123708548391060),(223,1315079681447600132),(231,6678284371163511169097),(233,8486475169636828758150),(234,1026919682631049348),(237,16979255381),(239,65289410661041860391256116),(243,86321730297989),(244,126455515504774),(246,262470492295739760873408970758),(257,16979525732),(258,981897982156275784),(260,163),(263,92919404068999),(265,115465033918169381509677135),(266,38552277361872608571644550915734773896),(267,102266259734690),(270,1711436584655921197),(271,9445872482559229968543),(273,13134550210374361653293),(277,1122437),(289,13208337187768912715823),(290,1720444884831576111),(291,1648378493358686257),(292,487322567291501352247799435107966036549698),(295,126455716831366),(296,860289795288826018),(297,140752589496489),(299,8228216242956611608628),(303,14496727173),(306,118761685508232),(307,9445602257236074447005),(313,837766849014022289),(325,12102005421855090458692),(326,8301926651459975839808),(334,14020088513049668362285),(337,2619671861042086060036),(341,8560194579841353621673),(343,299612622815296842388216406055),(353,126035017979635242799349786),(357,77075699505508196780597405),(360,8301917644260721098816),(364,4685909879623765975069),(366,13490069641),(371,269902967459890680502558244892),(373,869298643609600157),(374,544992185599828041),(375,851279847053607069),(376,1139514621721690274),(382,127556302217379),(383,87421308928054),(384,574469467639158558605595181190),(385,37783433323421443952287804),(388,14905446628856175190060),(390,118758598500487),(393,9334953320186674749492),(396,1720444882952609823),(399,869299742987010207),(400,544992736026689568),(401,3579091736498884837398),(404,1148522919883980959),(406,14093884496544365289527),(407,139650863194270),(408,1711437685778292765),(411,38388006895679902000398401),(421,1153051809688305837),(424,80273342496835),(425,4706083592785844875715963922743428),(426,56826647007791321735487001621160362056),(427,32039670540121858879045636),(428,77078208289677084631572532),(429,887298196832829572),(430,896305396087570564),(433,107599010100150317097787465),(435,9445602253386978418845),(439,15503843529),(446,954875284611965060),(447,66498890031626076663390340),(448,9408979015856448610466),(450,1139520662592331830),(457,1040437628137422984),(458,945824577910268267328631742508),(460,5050891988524157447601058555199689),(466,9408879935014238273736),(467,1035941177416278150),(468,1035945575865442438),(470,943343559380464322689574248521),(477,125352446558273),(481,77380550659309887489966255),(482,8707894637619850805385),(483,1040450275608436895),(485,3468379745757778124822),(492,12618036868861838041110),(493,15053020595190753755202),(495,923326993851793540),(497,3579060210200169668628),(498,932334193106534532),(500,163425616602537183589726994436),(501,986377388634980484),(502,127555161366691),(503,1013431426489106595),(505,1585320400987365407),(507,77380587521266242058354740),(509,9887945740058032709636),(510,9187523509178185056352),(513,96768164659336),(515,1157493282075836469),(516,9445804950007913750725),(521,274853519318478454370626551814),(523,7969898768932892041280),(525,1135000024628928636),(526,119860593524904),(527,209465488793694),(530,7859123705255805616180),(533,1153061707239252167),(535,15975623494759893843988),(536,4686035998005518393373),(543,831925025839625061987854589985),(554,1153045214564909201),(555,65893984251314717351600180),(560,8486529200182671515712),(564,3579060208551573512223),(565,37782916805580179890470932),(575,4686022487209387999264),(603,815247201072857245),(604,968372886065676340),(607,1153058408905818320),(611,122060220735638),(612,4464580493530640932881),(617,1148545463832207567),(619,1540300897656692758),(625,3800484194429417726025),(628,1121527164602982497),(636,8191327264456133607476),(637,1148554809076883646),(639,9371648620261259255829),(642,1540314091997552725),(673,106114952658996),(677,108312969576589),(680,136897654210614),(686,309521886043808464727020372004),(698,1044962121572753543),(699,15101255839),(700,9445795942258902958247),(701,17114800359),(702,70126110063686956488917124),(707,810735354235617332),(713,15237573608719084118071),(714,1153045214430683341),(716,37480722203628425615786021),(721,4612068857384620294164),(723,15638257865),(731,1720444882952626235),(734,16710926390),(735,16711950505),(736,140203236565190),(737,1116980128896811128),(741,32947139744644019507281964),(747,110510986133639),(748,9445777913566272553133),(749,1135037413527748780),(754,1648378493358686254),(755,1648386740299874350),(757,986407080079646870),(759,9445881511201511907504),(761,1693472763882930248),(762,671088027363876886),(763,140204444418217),(767,118757927223431),(770,272378244514564324466885181462),(772,572025878461530172),(773,1040433780048076967),(781,126034354072502719557959716),(783,71939646596761015184359593),(784,139654687866964),(785,1896082519909613618),(802,9445764404416926318761),(807,140752589668553),(809,940911809891039456155224981564),(811,15385134050509878386741),(813,14093884496543895789647),(821,9445795942809799827632),(824,109959283540021),(828,136903761657928),(834,106114683756605),(838,810723254305456144),(844,1918587496001439842308),(845,106115624206397),(846,1751958533056086060),(847,1787965337157812228),(848,314473646274736963223181254703),(849,1823994134176776196),(850,1842008532686258180),(851,9924825742699498405954),(852,1878069769795043388),(853,4685909891720541683732),(854,17046683732),(855,3547445),(856,3800421139085892173844),(857,1769972931565568044),(859,15385071003414905397316),(860,2040041),(861,7121280977100065587333),(862,3547409),(863,118759403692165),(864,886453928013460644046087569431),(866,8412616123098266935360),(867,77379812681440206951678114),(869,314470321470415540720478142508),(870,4686035996356855111709),(871,3514653),(872,3547421),(873,3383583),(874,9445881510649675456621),(875,3547423),(878,3219749),(879,86321663098964),(881,3350821),(883,127558852403366),(885,4612122919273859874848),(886,14499618272979467206722),(887,1585320400047841297),(889,1819512527466643500),(892,14942340130748496445506),(894,1153027620096827559),(896,8523301091694270054569),(897,12618009843415648755743),(898,314463067140644518311135330335),(899,1531279404348022804),(901,846825946101727827619488636983),(902,8560329683981280026786),(905,120960574890117),(906,3547457),(907,9408852910117267865652),(908,4612172460518827065376),(910,74961665921338910543364244),(911,99515802632276),(914,3449161),(915,3481929),(916,3514697),(917,15385147559110341443610),(918,31435797944143150066507784),(921,13208413752811003355174),(922,126451958202421),(923,1148524020670759074),(924,138546787131445),(925,3318097),(927,869298644079460514),(928,118757927297159),(930,633901471001066598317803561132),(932,9445602263833613918356),(934,314474552673922235021151223861),(936,1585320401457225801),(938,140200686035106),(939,69822882408029478682918998),(940,1026900988382969956),(941,900800198816596040),(942,12618036865013211799574),(943,954843394345042004),(949,864771401797632064),(951,1134987379439861884),(952,1143994578694602878),(953,963850593599782998),(954,1144001726661034110),(955,210562987049040),(956,3449189),(957,3481957),(958,963883583378350217),(960,3383655),(962,3449191),(963,3481959),(965,2941239),(966,80273342496822),(968,1134994527406293116),(969,574473699433001609407595872390),(972,1035908187637710950),(973,1008886589873487968),(975,1153045214564909257),(976,14496743557),(977,1860053722890649650),(979,657604719426961424),(980,113260906021007),(981,4464575988282216226838),(984,563016480854794300),(985,1117012568181407864),(989,70126184012818126881456264),(991,1148538865956675741),(992,574473094970082794893888102536),(996,963875879145365557),(997,99135754586077220420763656),(1002,711654512695975969),(1004,123151745294389),(1005,118758598484101),(1009,67),(1015,119860593524790),(1017,9445746394416664862917),(1022,1148538315932745878),(1023,118211795378312),(1027,389300641935232441916208542080267184160785),(1034,9445602257235269116061),(1038,77380550686333686760472748),(1039,711649014467035166),(1040,923334691171475592),(1044,206716307021897),(1045,9445804950005766004901),(1052,77380550686333686760734924),(1056,139646433435713),(1057,4686036011203483730014),(1058,136905171460193),(1060,1153045214430691535),(1062,127005338443912),(1063,105561236963381),(1064,8486475169636828758163),(1065,9445881513402145570985),(1066,86865781104670),(1068,9408974512256620175567),(1070,77078171553884201188122744),(1072,38388006895679902000275509),(1075,250089580634849888059726635013),(1076,136352327729205),(1077,314474552969101674194794111049),(1078,9445881489759290073250),(1079,13208364209366677250121),(1080,544992736160948244),(1082,9445881489758954471581),(1083,954862087519248519),(1085,15385147574503101579341),(1087,1116979577060253719),(1091,554644290319050844056945598517),(1092,228706539577417),(1093,139642339319839),(1095,118761685688467),(1097,17181909193),(1098,9150296699128104280149),(1100,702608274738290709),(1101,1153027620096721055),(1102,7379508363184359145493),(1108,9371972920119112179817),(1116,77378373659747776675963025),(1121,8560302678878136598664),(1122,8412616104406569263134),(1130,9445602257235940229279),(1134,1585320400987086877),(1135,1026930674324283446),(1143,118210990252182),(1148,8412670170691841892436),(1149,4464580493531580456989),(1151,56829689748082628785673965767320330325),(1152,8412616116501197168692),(1153,69521425955105635424600198),(1154,9298185943824139755625),(1155,123708548391062),(1156,123709353525384),(1157,1139516821281816738),(1158,9371756723147742289941),(1159,9445881489759759777937),(1160,140754603008190),(1162,1116972980930379896),(1163,3579060208551908868127),(1164,860283745827127432),(1165,62871743462238339919388806),(1166,9371981942711529709673),(1173,1148539963723579554),(1181,38388006895679900658139191),(1189,103367253227169749989515346),(1195,140750441799847),(1200,1035953266741813313),(1201,1153058409308422313),(1205,13208904643520984965193),(1206,9445602259984048185489),(1211,106115355779234),(1213,92919269867653),(1215,1148544911525945506),(1219,124825428261900238379884582),(1220,12618036868861838114889),(1221,1035953272043544681),(1222,1720444885033271358),(1223,14093884498192558907423),(1224,1540282755446382614),(1225,14496727175),(1226,14021056788619290386500),(1227,107600485839676213861982281),(1229,138551351017525),(1230,936859235224002702),(1231,3416421),(1232,1391665617480319008),(1234,3383639),(1235,14093884498192760234015),(1236,3416445),(1237,127558852305022),(1238,4464580493530171154449),(1239,4612235516962065334304),(1240,131401304367238),(1241,1540282755446104086),(1242,186922815889428),(1243,122060287959199),(1244,3383679),(1245,574474001590633507421867573417),(1246,1715941285204574270),(1247,4686036011752165457980),(1248,4686035992508564471839),(1249,9335034403677772824780),(1250,1144031963700273247),(1251,71637415128336662732808358),(1252,139104865665144),(1253,12147720312),(1255,136903760969800),(1256,119305065365576),(1257,136903761068104),(1258,119305065463880),(1259,977380080823631924),(1260,1148541614467711169),(1261,1891581668591591450),(1262,148568824826192081376132628492),(1263,9445777926760882086064),(1264,869296994543542434),(1265,3137889),(1266,38387453493361538668937248),(1267,8376949633909195151592244694401028),(1268,9408852909568586088641),(1269,119303454752840),(1270,37782510954693659118010390),(1271,29319919496390568237596692),(1273,995412629462950021),(1274,119303454769224),(1275,1148554809076883615),(1276,12885893173),(1277,33551602663459632861003820),(1278,7121289985950399873183),(1279,3416405),(1280,116556353404981),(1281,1616845598848843808),(1282,1544788004810915872),(1283,3579051200253008281620),(1284,3579091736498885148704),(1285,1589840494832894014),(1286,1044962121573015718),(1287,3514721),(1289,1720444885033402462),(1290,3449173),(1291,31435650338658765123092488),(1292,38388007003775639040221215),(1293,115465033918161135642271766),(1294,977386678698704960),(1295,1720444885033402430),(1296,631425590922509368908993396908),(1298,14093884498192558989367),(1299,8264857500384752599136),(1300,81919253839900),(1301,25503432811),(1303,7822288786995836600404),(1304,8117540287063462060180),(1305,140750441906345),(1306,16980017239),(1307,1860038328989687830),(1308,900801844728102964),(1309,136901278269492),(1310,16711122996),(1311,1116974629257904180),(1312,16979525716),(1314,262470492037476332793191841836),(1315,9445872482559699771554),(1316,136902620020788),(1317,3579060208549291597846),(1318,7933005284632488460420),(1319,110513871986854),(1321,7822230220958086635652),(1322,1153061705292841119),(1323,140202229817503),(1324,8560262140434176327816),(1325,4686035992510107934751),(1326,119310501478486),(1327,119305065381960),(1328,118758598549637),(1329,7707625167042290613441295746039828),(1330,208915598377019),(1331,12618144951404469870623),(1332,3514709),(1333,1044941227764777096),(1334,139650795937950),(1335,3449209),(1336,4612231011162609123348),(1337,1720444883154198590),(1338,138546787590209),(1339,9445872507302470000816),(1340,1144019321397502110),(1341,1040442026653720711),(1342,1153061707843379419),(1343,22885113960),(1344,8560158544446727987336),(1345,140750441922729),(1346,3579060208550902226973),(1347,9445804932963134414984),(1349,905329639316308104),(1350,1153060605781213341),(1351,572025880273813564),(1352,7969952819276588228756),(1353,123158188204128),(1354,106115489980583),(1355,981897982155816976),(1356,118757793005701),(1357,274854729019115366590001463342),(1358,3449175),(1359,215421516141055859897210675204),(1360,1144019866924539957),(1362,229256563998780),(1363,8523368653936024666281),(1364,4612235510914549940284),(1365,4612235510913610252320),(1366,1134993975838171159),(1367,981897982156111924),(1368,140754200363221),(1369,1031427680908943508),(1370,4686035998007330529311),(1371,1044928033423761544),(1372,3514711),(1373,208915733127276),(1374,1531270608053510173),(1375,208915733127228),(1376,37782916814587380084842556),(1377,1139516821281841314),(1378,8412616123095850721344),(1379,1540282755446382662),(1380,4612235510914549776416),(1381,1585320400316342304),(1382,6494037633200664150150),(1383,631418941461512557183219908808),(1384,82473305383047),(1385,1531279404348096585),(1386,9334921801041160978591),(1387,209462669901844),(1388,14021056788617746677780),(1389,140202162692255),(1390,9371657643955940237345),(1391,1026930678283837545),(1392,8412616116498780954676),(1393,136902687924372),(1394,1026930671908069430),(1395,106114214813768),(1396,186926976639044),(1398,3547447),(1399,9445881489758484709533),(1400,7822131103828367826967),(1401,1035937876733272169),(1402,1026930671908069381),(1403,959377232891134100),(1404,1153045214162231501),(1405,114360551874702),(1406,972894630990495877),(1407,1720444882952634419),(1408,1148548761561579679),(1409,4685909891720340357152),(1410,12618144956902162473030),(1411,2150128559605231334346751075393563),(1413,716158662482231443),(1414,1148548761762881695),(1415,8412417925680925843484),(1416,9371981927318366920809),(1417,8486403092796035375156),(1418,136904231616608),(1419,118761685418131),(1420,139646432976949),(1421,8117553784115361456276),(1422,77380661164107554523349022),(1423,4612235505416387600413),(1424,38387859348748909282582550),(1425,8781695141207252517064),(1426,1157563659410440256),(1427,1157563659410440245),(1428,12581652310562056060998),(1429,9482770505089715462197),(1430,1008899235062554720),(1431,109955995148341),(1433,7084252354570109820981),(1434,41875083675052245073436103541651505288),(1435,16710795318),(1436,116553870221365),(1437,118758598410373),(1438,1908965),(1439,4612235510914549817373),(1440,38388006895679900322340881),(1441,1153052362061488304),(1442,113260906135695),(1443,7748766872050519959116362566647870),(1444,574473094970082798742581878982),(1445,1878056575655624777),(1446,1908937),(1447,8302003217603390636168),(1448,37783433305411991298637853),(1449,1121523316177813670),(1450,3121509),(1451,1013428677844263110),(1452,124826276897696021939372087),(1453,138546787590197),(1454,869298644079485090),(1455,1153027619626959007),(1456,869298644079460476),(1457,4686035991410395021332),(1458,257522661627167870579594543126),(1459,126037453485805520191922244),(1460,92918800089233),(1462,14093884498192089145375),(1463,140750441922735),(1464,9445746394417000456393),(1465,139102583947318),(1466,138550545711225),(1467,117655865049153),(1468,1153045214564909263),(1469,1153045214162247887),(1470,9445746396066469306525),(1471,118760745967749),(1472,123709353427077),(1473,136904701575361),(1474,16711999713),(1475,117660630065238),(1476,116556353404993),(1477,116561118437460),(1478,105565196853312),(1479,968384432145875092),(1480,139102583685172),(1481,106115489988671),(1482,186926976639058),(1483,4686036011203080994878),(1484,123709488226505),(1485,7674638255618496987271),(1486,119311306784854),(1487,1148554808674123828),(1488,14295203894),(1489,1067447680156934276),(1490,4686035992508430213151),(1491,107598382910852910686052425),(1492,7896071221203576725568),(1493,136904097587359),(1494,4686035992508765798431),(1495,13208364209916567396390),(1496,4686035998006323879967),(1497,1585320401457127455),(1498,4686035992508765560861),(1499,13208332683068834390054),(1500,851250156950986856),(1501,657599221734514741),(1502,1148524019194282141),(1503,1035923583149596809),(1504,1135011022027219100),(1505,16711950537),(1506,1134992872366907446),(1507,2040033),(1508,1121502421430075528),(1509,9298185943824139460677),(1510,1585320401255530527),(1511,968361341395042451),(1512,968361341596369043),(1513,968373436358566035),(1514,4686035998008270110752),(1515,572010485097414688),(1516,1585336894333083680),(1517,869287647956467848),(1518,9445746397715938083029),(1519,77078171589914098054824056),(1520,1026918033095172228),(1523,12148039837),(1524,9150589481488032718968),(1525,7674638254518985359493),(1526,136903694753961),(1527,125907236135081),(1528,1116979029250982008),(1529,208915598368797),(1533,999917329072070806),(1535,15385147564608570695757),(1536,9408852893623049855138),(1537,574468258824028433212132106404),(1538,869298644079050780),(1539,9445881511203122577584),(1540,13134568226422474448964),(1541,141295566192694),(1542,1121476580557750396),(1543,864771401797632121),(1544,77076142303931557990924340),(1545,141295700901952),(1546,1071984270166909129),(1547,140203236450505),(1548,13208337187768912502791),(1550,140203236507838),(1551,38388007003775639711367199),(1552,1013428677844263047),(1554,99135754595081671299113028),(1555,1144020420103487504),(1556,140754602934479),(1557,139646433435701),(1558,122060287959175),(1560,3579091736499086163988),(1561,1153049061915754605),(1562,1035953266741813302),(1563,886464203882927368394676707396),(1564,140203236335782),(1565,14295523380),(1566,140203303690438),(1567,186923084324932),(1568,13134550211474074664996),(1569,136347495440437),(1571,1585381974309847072),(1572,70126220906306276918108296),(1573,8523368657784785150088),(1574,1117012568382709880),(1575,940937193163791767716250689618),(1578,140204444541150),(1579,9372080983420290474079),(1581,4686035998005988163615),(1582,122408425186410819356295234),(1583,139101106806848),(1584,633895426261130433643538620578),(1585,126037194979186909125451844),(1586,1013430327178879111),(1587,1035942826683719814),(1588,972895730905194655),(1589,574473094970082794893887996036),(1591,8560262142083443769477),(1592,4686036004055785652256),(1593,3579091735399373209620),(1594,65289669010057028514799751),(1595,16711753921),(1596,4686022494356415168544),(1597,140203236532446),(1598,1148557006153785506),(1600,22079807592),(1601,99516339634312),(1602,1585320401456848925),(1603,9408884439714115485872),(1604,1878069770868924493),(1605,2576128492272046993798201285656620),(1606,42540407606811430260952449279627378845),(1607,936845489248256133),(1608,9408902454111483855017),(1609,12986944721041146249247),(1611,881501563393400308432514744324),(1612,140203236335814),(1613,1044931881915957383),(1614,544992736026804256),(1615,8043721781721263382580),(1616,972895727079465095),(1617,118210990096519),(1618,1585320401457127453),(1619,1153027618351866013),(1620,4706086062922787807425692590923912),(1621,4686036005155297280032),(1622,118760746164357),(1623,206716307038281),(1624,193528073035870),(1625,9445777926760680726704),(1626,262463237744553761983627837444),(1627,118209647952019),(1628,8523368657784785150121),(1629,136904768757953),(1630,9445777906967457898660),(1631,7969961822626142781492),(1633,1711436586065240093),(1634,1711437685778194461),(1635,76169300315699260253077556),(1636,1711436586065240109),(1638,12986944728737794744337),(1639,12986944728737324982289),(1640,74961665921338909268279441),(1641,31133566520765789206003734),(1642,1540340480276619286),(1643,1585336894332600351),(1645,105565196853300),(1647,8117414155483945795731),(1648,122060220833990),(1649,1315079681447600149),(1650,99135939067026007887781958),(1651,103366241058949),(1653,14093884498193632993367),(1656,864790092622258228),(1657,118208171507848),(1659,8486502191785355886792),(1660,1035946675980845223),(1661,1711437685778645052),(1663,123153423269941),(1664,1585336894333050960),(1665,118761551274134),(1666,12618144960200965808201),(1668,14905541226988472623148),(1672,1010191111469124477347149619227),(1676,7969898772232433639560),(1677,1135006070466355255),(1679,123153423269953)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722931 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x324a062c157179d 0x96c05c40cd886e 0x6263208b50829b 0xde01b840b06f9) (w 0x78645580ff1011 0x127c0d6839b0601 0xb14116825083df 0x8b62b08248841b)) (q (w 0xda422f8c19000d 0xd8c2ad898908fa 0x1f3c4cf8a9d0f0a 0xe242a484ef0f9a) (w 0x8211ac58d10d6 0x13422f800706d2 0x2624437847d06c6 0xe2411a858d176e))) (q (q (w 0x2a743e6899f09de 0x15243e787850e4a 0x159c58285f2800f 0x8654e8a6f0ada) (w 0x35416082ad07d1 0x188c3288297004e 0x11644c8839108ce 0x19043f185f30ade)) (q (w 0x1f344d489ff09de 0x843c28a9d14de 0x2c144e8404d8f9e 0xfa211ac58b0ad2) (w 0x35416082ad0522 0x119c311865106da 0x11644c883910ab6 0x8d42f9856f009a)))) (q (q (q (w 0x13bc32087e30042 0x1f344d4899f13fe 0x1f3c3c28a9d14de 0x59434c40218a92) (w 0x194406a829106da 0xe44233862308ca 0x15cc22c85331322 0x1f344d489ff0be6)) (q (w 0x1f3c3c28a9d14de 0x1362a487d1141e 0x162c4e88459189d 0x13bc3208021009a) (w 0x863e689a913fe 0x1584010896b000d 0x1e3e787850fc6 0x15f2010c085156d))) (q (q (w 0x18ac0be800900ea 0x1362d284b10942 0x11f423b861d0d81 0x30a06ac781134a) (w 0x13c447d417d83f6 0x24f40ed894c83f7 0x92622d872a846b 0x94626184cf0839)) (q (w 0xf4a148c4a715f9 0xab61ae835b0b3e 0xdc4160c44b07ad 0xafe15f82e685f3) (w 0xb9e1ee83e10a49 0x1cda180c12315a1 0xfd4672432b8412 0x1ca43d789a91576))))) (q (q (q (q (w 0x284a1a0c63b0f6a 0x27221b4c98d0496 0x8a41fd437d8c4a 0xe1e28d8baa8453) (w 0x94a1c5c20b0d75 0x16ac65943a18d2a 0x862d8802087d3 0x1f2a1fdc1b7148d)) (q (w 0x6d445c440b8b22 0x83610686c6881f 0x27ea15fc5b9057d 0x1a545af441d8b76) (w 0xe661ee83988867 0x26ea220c3650c35 0x16341d6445f840e 0x4e60d08138875b))) (q (q (w 0x11c604584ad07a9 0x11c4246c63511bd 0x30c00285891146 0x108c21482b9056e) (w 0x24bc2c789708847 0x11c624688a28853 0x30c4838cad05fd 0x1aa43a5448d895a)) (q (w 0xf5c1c1835f08ee 0x14243f7844914b2 0x12344128bad11b6 0x2364451803f178a) (w 0x76c238808b095a 0x14061858908b2 0x108c27282b9056e 0xae415b847087af)))) (q (q (q (w 0x18d463d8c348847 0x200c4128bb511b6 0x2364451803f091a 0x108c1eb82b9056e) (w 0xfe00281db0186 0xf5e41b858b1069 0x108e4b8858b12cd 0x1192238c03f1719)) (q (w 0xd7c1c183bf1652 0xb4414688e1143a 0x11c431a88e90b22 0x30c22c80050a56) (w 0xe84061403f807e 0x117c39f8ade851b 0xd341a7820d088a 0xa344c586950502))) (q (q (w 0xb46061858905fa 0xefe0e28c0317dd 0x11c6463858f11a1 0x85c22f8b13056a) (w 0xb14222844d077e 0xa041a6834f041a 0x30c2c482fd0d2a 0xe84168863505a2)) (q (w 0x118c23a80c3007e 0x1a54327403f800a 0xe8633e8a7c85a3 0x117e16884bb035d) (w 0x20e223bc94b1425 0x25fc64344098812 0xa41598a9e891b 0xc8c3b189ff08ca)))))) (q (q (q (q (q (w 0xa622c853318e6 0x2392255c21b0ab1 0x12ee47888e3007e 0x107225ec1031675) (w 0x14bc365824b082a 0x1f9a20acb971426 0x49c3cd44c58346 0x166c50644cd8242)) (q (w 0x13762878c2c89b7 0x253a286c51d02a5 0x129424d893f007e 0x142e2858bdc8a23) (w 0x16c451e8cbb1335 0x2f2c1de4517913e 0x14863f988c28a3b 0x2602296ca7511e5))) (q (q (w 0x2dd228bc517007e 0x29d44c045358c6a 0x108c31a8d1a8a77 0x292a29ec981000a) (w 0x5d440c883d155a 0x22c4268b6104ce 0x227c31a8281120a 0x236429e82b5117a)) (q (w 0x2604002845910fa 0x14ec479851712b6 0x24bc2a583d082eb 0x10d41d880d30402) (w 0x1d8c3fb8d01010a 0x119c63989ff0346 0xe0c087871d01ca 0x118c23a8b051322)))) (q (q (q (w 0x13bc002858908b2 0x227c1408981130a 0x256c40c81750d2e 0x71c03e453b8a2e) (w 0x1c7441e87f70f22 0x22f4072819d0346 0x1d8455e84670a66 0x14ec3a589a513fe)) (q (w 0x116423184751032 0x261427780050b12 0x1a5c44f895b1302 0x2dd203ec51702ea) (w 0x241229dc87d0146 0xac455981d7149e 0xc7445e8aff05ea 0x14ec41e88d9056a))) (q (q (w 0x118c23a871d021e 0x1f444f84ef000a 0x1d4c57681750d2e 0x26044c28ab90fa2) (w 0x2dd229dc51712b6 0x1f44c0853b01fe 0x2ab465484228a77 0x1dbc0ff81e502b6)) (q (w 0x1c7407a80ff0836 0x14ec4c8810f12f6 0x1a5c44f828100fa 0x21f44c284ef02ea) (w 0x145c4ad846308ea 0x1f64c080050b12 0x8040f281c90845 0x40c07b841b0ede))))) (q (q (q (q (w 0x56e2c48b5b117a 0xbc3b780f71a35 0x142c4815b1936 0x23ca017c8d91302) (w 0x236401782b70502 0x2944c0402f9302 0x72c10040a591b2 0x21d45e086fc82b7)) (q (w 0xa0433f806103d2 0x10a42118a4f0c6a 0x174c195417590fa 0xa0433f88531222) (w 0x108e29a89808397 0x17a40458a871441 0x108c48282810cfe 0x2604002858902ea))) (q (q (w 0xbc38e80a500fa 0x227c28b846308ea 0xe4408c8b64805f 0x227c4bc80d880fb) (w 0x5d6593802e814b 0x1d8c58283b10a61 0x13bc39e89ff134a 0xecc5028b048847)) (q (w 0x11642118465075e 0x145c4ad80a509de 0xbc0ba8893125e 0x25c42c680d8814b) (w 0x2614313857b12ce 0x5d4449892f014a 0x296017889f12f2 0x5d644f85b1005d)))) (q (q (q (w 0x5d41008691081d 0x20f43fb808504fe 0x6940ce81a311e6 0x256c017889f014a) (w 0x843fb41758a2e 0x99c41e8957033e 0x23cc348828106ce 0x145c4ad887d0e72)) (q (w 0x2064052802f113e 0x28f401740a582ea 0x144409d402f814a 0x5ce0aa8172814b) (w 0x1dba0bac67f180d 0x24121d7c1270242 0xebc477440f8c6a 0x18dc49f802f129e))) (q (q (w 0x180c60a44238206 0x22c21181408853 0x24fc017894f093e 0x106c0a044238c6e) (w 0x24fc017894f111e 0x304c43645118c6e 0x21f44c2852d066a 0x12c31a851c8a2f)) (q (w 0x24bc2078069010a 0x12e31b893f0846 0x315c2968c851809 0x12c09b8125107a) (w 0x18ec3da8729141e 0xbc4a785170cb2 0x108c2078637127e 0xa84288849b12b6))))))) (q (q (q (q (q (q (w 0x18dc49f802f129e 0x4dc640804a8a23 0x253c1d78423081e 0x71c31b893f005e) (w 0x2944ad404b8a22 0x14440e383af0096 0x18dc49f802f129e 0x1d54296404b9396)) (q (w 0x4fc250898110fa 0x3dc20d8103075e 0x24fc017894f0096 0x11740f640a58c6e) (w 0x11b406b851188b6 0x1ed44ff8a0f172a 0x2944c2863b0f5e 0x12844ad8981081e))) (q (q (w 0x1dbc020813f0936 0x40c07b83af0836 0x108c497804b01ca 0x24fc017894f12f2) (w 0x1444233404b8c6e 0x49c65140a588da 0x12e025889e881f 0x5020c6c5ab0319)) (q (w 0x10442ed441b8202 0x88c67d4423847a 0x88e4d4899f0b92 0x14cc54781610239) (w 0x1ed45078a6f13b6 0x13bc1b4416189de 0x127c20781de8a23 0x22ac0ce88010d1a)))) (q (q (q (w 0x2be438b810c83bf 0x168406145178cfa 0x14b61bd84728a3b 0x22fa139c27d04e5) (w 0x13dc23f427d8bee 0x13944db45358342 0xc4429a882308fe 0x5a44588a3b0c82)) (q (w 0x14ee31c8543114a 0x694400812512f5 0xc4429a88230a76 0x28ec0b488b10c82) (w 0x9f431c8543114a 0x14d618a853484fb 0x13e413ec27d1145 0x69c0a587dc89f3))) (q (q (w 0x22fc320831108fe 0x229451d84830bee 0x5a445886390a86 0x32fc27c84e51146) (w 0x171c365414b84fa 0x52e0a5888284fb 0xa8a27ccb9f117d 0x1194233899106da)) (q (w 0x116419b89ff153a 0x46c45687cd0f9e 0x18e42a188a50c52 0x22bc0b488b109de) (w 0x22cc27c8a3b0296 0xc27c411b8c4e 0x150c45282df034a 0x22bc51d811b0c72))))) (q (q (q (q (w 0x46e0b488b10296 0x28ec45581631145 0x12a445681691162 0x52e08d84a1115e) (w 0x22b40a58359117d 0x46c25084a9115e 0x1d8c565414b9156 0x12c40a541699912)) (q (w 0xafc328411b8236 0xe520a5c6411576 0x10dc29b429d853a 0x22cc1af8bee8547) (w 0x30a15fc70708da 0xfd432643598506 0xa44212436d8a5e 0x114c039439595ee))) (q (q (w 0x20c0ad4073850a 0xfd6530858682b7 0x2bb454e89b30561 0xc74212c7d30f9e) (w 0x43c1fa8823134e 0x293c1ca820103ae 0xa0453d89d70116 0xeac45182b7114a)) (q (w 0x46c45d8059117a 0x14c45784ef08c6 0xe5644185b31162 0x7a41bb837501b5) (w 0x452782010f26 0xeac4eb85b30502 0xe5406dc08b08c6 0x14c15b88a51106)))) (q (q (q (w 0xdd608d88bb1146 0x22cc140815b0b0d 0x119407285550e3a 0x1ef439e8abb08ce) (w 0x142c4845908ea 0x22b44528a5b1046 0x22f415b888306ea 0x46c45d88a300b2)) (q (w 0x228c22c84ef16b2 0x22c41ba88ad0c82 0x77a0adc059117a 0x13dc23f81df833e) (w 0x127c1328823063a 0xeac44188a30116 0x16445e88b10c82 0xc120adc15b115e))) (q (q (w 0x2abc1df82c702a6 0x317427283f10326 0x22dc20e86f31426 0xd140ad88b1114e) (w 0x2a0c34588bd0502 0x228c15b88a51106 0x183a0a9c11b1176 0x284c22785dd0ba2)) (q (w 0x64c05b84e504ae 0x1c3410882c7031e 0x283c06b81530432 0x19443de87c51372) (w 0x1a2c16688bd0c82 0xa045418089068a 0x16244808b130b1e 0x56c45588b1108e)))))) (q (q (q (q (q (w 0xc1c441800100a6 0x208c092831b062e 0x228c15b88a5063a 0x331a0a9c11b1176) (w 0xa0454183450d16 0x95e441811b1176 0xadc452830702a6 0x54e08d88bb1146)) (q (w 0x1534485825d02a1 0x22f43458045069e 0x229414088b1108e 0x46c45d88a3056e) (w 0x2fbc57040459106 0x1f7421e83bd06be 0x39409b8b6900d2 0x208c092831f057e))) (q (q (w 0x1ca412b8045134e 0x1eb43da89ff1372 0x220c423863b0f5e 0x22b40ad88ab1162) (w 0x228c15b88a500a6 0x1912022c11b1176 0xdc1ff823f067e 0x174c0e28bef077e)) (q (w 0x2bec3ee41518502 0x2ad405c8435087a 0xc7c38688230422 0x22c4451884702a2) (w 0x220c000815b1156 0xecc34d86a882a3 0x8464d38ab50f9a 0xbac100803914a5)))) (q (q (q (w 0x1ea40f1808516d2 0x17740ca81930b02 0x26e44c6865d09ca 0xd1416686510f7a) (w 0x5441088823024a 0x22ac45888470c82 0x16240a98053115a 0x228c15b88a50502)) (q (w 0x240458980891106 0x46c45d815b008a 0x54418988bc82a3 0x56c08d88bb008a) (w 0x5462238c9e808b 0x34020a9c2af130d 0x22bc31d87b5141e 0x46c45d88b1008a))) (q (q (w 0x33ac0a98a9b086e 0x26a44dc8a0f06da 0x1eb43da81610636 0x22dc31d8b970f5e) (w 0x190427788ab114e 0x2e4445e88a3056e 0x114457811b1176 0x24020a9c8b102b6)) (q (w 0x58c45681530c66 0x1144578b91117a 0x22c4451815b1156 0x115a022c11b1176) (w 0x21406880cf013e 0x26ba04fc1510506 0x1eac30c88b50daa 0x45c2788a4b033a))))) (q (q (q (q (w 0x19fc5de8b1d1002 0x220c45188470502 0x2e4445e8045117e 0x22c408d88bb08ea) (w 0x54608d88bb19b6 0x2c72057c11b015d 0x2bc45281538cfe 0x56e02288bf1106)) (q (w 0x22b42e2885301b5 0x67430c8459135e 0x19fc5de88011496 0x22fc44188470502) (w 0x11d45c888bd008a 0x228c08b81511156 0x336c458815b09e2 0x22c206dc11b1176))) (q (q (w 0x54606d88af03be 0x14cc0a88a571045 0x11445f87b5141e 0x22bc458849f0756) (w 0x2f040f4415181b6 0x19fc5de8185068e 0x22d42c58c110502 0x22b402288bf108e)) (q (w 0x36c45780530c76 0x228c15b88a50002 0x14e441811b1176 0x14c0f7897f0401) (w 0xadc2c488a50002 0x16404581510c76 0x22fc44188a3108e 0x22ec06d88af008a)))) (q (q (q (w 0x72c66d40538236 0x46c45d89011626 0x14c02288bf1106 0x6745de880080a7) (w 0x22fc44188470a66 0x18ec3da8a0f008a 0x46c45d88b100a6 0x22940a980af114a)) (q (w 0x11445f8883015e 0x220c4238bbc80a7 0x22ba02cc045117e 0x14c27280db0912) (w 0x1394216848e82a3 0x36c45784b900a6 0x200402c8cda82a7 0x2e8a02cc11b1176))) (q (q (w 0x17c3fe415b847a 0x22fc0a88aaf093e 0x54606d88af008a 0x544050892b19e1) (w 0x211c0a9815b1922 0x22fc08d88bb1146 0x57402984e5008a 0xa0c0688afb00b2)) (q (w 0x4da02cc883010a 0x21406880590066 0x22ba019c8830506 0x14c27280db098e) (w 0xa042d0817480b3 0x28458983208143 0x22ec01987dd087a 0x229444188b10236)))))))) (q (q (q (q (q (q (q (w 0x22ac02288bf015e 0x72c589403380b2 0xcc21a83211202 0x11445f888300b2) (w 0x2294458811b1176 0x70c5664033815e 0x81c01984b900fe 0x229400082811256)) (q (w 0x22fc4418847015e 0x139406d88af008a 0x67458e400180a6 0x211c5de867f1002) (w 0x11445f88831162 0xec04e40338002 0x49428687bf0652 0x208c0428283013e))) (q (q (w 0x6940d087dd1002 0x401988a5034e 0x11445f80db115e 0x642388b11106) (w 0xce00084a50a2d 0x22bc287849b0219 0x22ec01988ad007e 0xce000867d0236)) (q (w 0x2e44344849b07ed 0xfc457403b8002 0x22ec252849b115a 0x22ea022c0010236) (w 0x26fa029c11b19b6 0x2a0c1a78307059a 0x139432080c30502 0xec08688bf117a)))) (q (q (q (w 0x14c34a80450066 0x10b402f40018002 0x33c20280a68067 0xee103826f1232) (w 0x1a441a48b5d0699 0x14e31a8944808b 0x1664a889c517a9 0xbcc1408c611039)) (q (w 0x73c31b893280bf 0x248402f85ad128a 0xd344ab825d149e 0x28cc39f862b129a) (w 0xa04318804b10c6 0x1c042c5894680bf 0x27616682e9151e 0xc7435987090575))) (q (q (w 0x11fc11382d50496 0x6746388cab1592 0x20c44a886411292 0x246c3f5409f938a) (w 0x2ad40cf836f086a 0x18418388cb00b2 0x1c741a28a95128e 0x203408e80ff0b16)) (q (w 0x27f441889c5013e 0x2a2c2d98a81013a 0x218c0e789210116 0xa0419a828f1292) (w 0x1a444a6867f12a2 0x18c402586371266 0x14c02f86951286 0x1662898b7880a7))))) (q (q (q (q (w 0x27a202fc7550001 0x1cfc000409d8a12 0x11442cf848c813f 0x2be31a80008143) (w 0x5206dc2f70001 0xb0a086cc651842 0x46e3248289062e 0x29208ec4cb1635)) (q (w 0x147c5ef415181ae 0x56e109835482a7 0xb8c55e86191555 0x57629c876313fe) (w 0x20b20c2cc771261 0x2184017419398ee 0xf8c0c941cb83b6 0x61443a8a55113a))) (q (q (w 0x433c82810396 0x2754258869110b6 0x18ac31c8a5f139e 0x22320c2c4b1118e) (w 0x614348863f0b62 0x1de03b85fe830b 0x20c2cc770309 0xbc49f41938c56)) (q (w 0x9540f441df929e 0x8f62778c308423 0xb4c125804f1969 0x3ac078847f05c2) (w 0x19040018cab0646 0x1164277823d1606 0x3c62678a3081d7 0x92e07b8121171d)))) (q (q (q (w 0x31ba12ac40d0bb5 0x176212bc59f0736 0xfc4a0426f84f6 0xfc405428392a2) (w 0x128c0784289901a 0xabe1718a7081e3 0x92215dc4f71319 0x14cc1b6841502f6)) (q (w 0x190427b8b970b6e 0x1ed450787ad1372 0x1ebc4d48abb044e 0xdb420a417b8c76) (w 0x5844d489b9141e 0xb543d787ad0f6a 0x1904547863b05ca 0x7360e68ce682c3))) (q (q (w 0x89e5cb8685151d 0xd1a124c5b30555 0x1284465427184e2 0xafe25888c68557) (w 0x13c446d89f71049 0x12a161c4e509de 0xb1e16682f718b6 0x11f20c4c1a30311)) (q (w 0x1d2a16ac7cf153a 0x114429042e1954a 0x23342df888485ef 0xc5e415881c8627) (w 0x116407282ab0281 0x1f7c569846d010a 0x1d8c3e186ef142a 0x190416d86a90ca2)))))) (q (q (q (q (q (w 0x18a4464819306ca 0x99c58f88028557 0x128400085ed1196 0x258c140862b108a) (w 0x190415588c10d22 0x158431485511192 0x189c467884b0626 0x2cfc40142ab910a)) (q (w 0x110c22587ee8637 0x209421a813886ab 0xe6c1f0851b1692 0x154094878c8273) (w 0x95c1cc85270916 0x189c09c83551896 0x2304189852b0b3a 0x15ec46d839b030a))) (q (q (w 0xaac46388cb093a 0x12741cd84850c52 0x4a615588c71196 0x26e43e282130539) (w 0x119439e8a69134a 0x4e6277864108b2 0x15841e6835f166e 0x236c1aa8627119e)) (q (w 0x614460812918aa 0x167418982ab118e 0xe0c19b8b3684af 0x236c0c288c104ae) (w 0xaac189812918aa 0x26944dc815a84af 0x2d2421a8d010ec2 0xcdc09c838306d6)))) (q (q (q (w 0x233c46988c908b2 0x18a409cc4ef118e 0xafc12b84b507c2 0x16742b08c5511b6) (w 0xaac0c288c10c4e 0x14920adc1290626 0x14ac313857b0732 0x231c1aa82bf0626)) (q (w 0x56c09484750556 0xaac15f415b8c52 0x15ec09c88da84af 0x56c25a83e104ae) (w 0x61446081290c52 0x167431385610556 0x50a094c0490626 0x1dc43fc80e30346))) (q (q (w 0x4cc03f8135010a 0xb8c14c81b91792 0xa04133881b121a 0x1b4455080011102) (w 0x79456987470d5e 0x189c026896903c6 0xa1c0ed802f08b2 0x24c400084af12ba)) (q (w 0x18ac31e81290962 0x2cac31f413992a2 0x4e400085a50252 0x2e0a09cc8a10c56) (w 0x4e609c81438942 0x2a820adc1e30dcd 0x18840c981290272 0x95e15980008273))))) (q (q (q (q (w 0x81c2f684e91039 0x27cc296429d8b3a 0x18ac12b42ab801e 0x4c215fc12904af) (w 0x1a441b343558bba 0xd9e15f88e310be 0x2e0a1b5ccd516a5 0xac40eb836b009a)) (q (w 0x1f4c3e78aed153a 0x20bc4c78117063a 0x15ec09c84ef06ce 0x24d4312893f1266) (w 0x169415f88e31976 0xd9e0948001050e 0x15d43af86df162d 0xdae2d284a10fb6))) (q (q (w 0xd9e1b5862b06cd 0x1ef44dc835519d5 0x4e43158001198a 0xd9c40589330af6) (w 0x32ec49a8625127e 0x50c2d282bf11c6 0x50e31482bf11c6 0xd940778ad71989)) (q (w 0xa741338945101a 0x1a4414086270002 0x15ec09c81630c56 0x18940ef8129030a) (w 0x169417e814308c6 0xd5665d8942853b 0x1e8c396854f0531 0x1d1c39e80690d5e)))) (q (q (q (w 0x8cc0778abd0402 0x323421a8217101e 0x78c10682c5059a 0x2a0c1a783fd050e) (w 0xa043138001009a 0x32ec3158b830d22 0x11642d282fd0c4a 0x50c0c286410252)) (q (w 0x118c31281df0272 0x169414e83550286 0xafc473404d8af6 0xd56026829d970a) (w 0x4a431587c90001 0x2a9c15988e086cf 0x4e40b1874d0706 0x77c1b3857b0c02))) (q (q (w 0x4c431f80010c4a 0x169409485610c56 0xd54026814308c6 0x58c2bd813886d7) (w 0x13409482bf11c2 0xd540a1836b0962 0x77a026c04d06ce 0x50c231804d0c4a)) (q (w 0x24ec19d8028809b 0x2ba2014c7e309de 0x4943e6813b13fe 0xcbe183832f0cba) (w 0x27fc354829508d9 0xd94320865d0f9a 0x37c4d8818e86ab 0x1e8409d80850ed6))))))) (q (q (q (q (q (q (w 0x4942ee832f027e 0xd941aa831d104e 0x238206fc6410bba 0x23cc09c80df1972) (w 0x2e0c2bd860111d2 0x189431381430252 0x15d431f862b0002 0x169402684a10262)) (q (w 0x12845c1829d057e 0x24d2026c0c3009a 0x206fccbb0c52 0x67423f41298c6e) (w 0x281a098c4f7063a 0x8bc0534139834a 0x2392053c0cf0192 0x14ca064c8e303b6))) (q (q (w 0x1a4465341439416 0x12142158cf6831f 0xa7615988d0845f 0xafe4d289b908ed) (w 0xafc3de873d189d 0x13bc06c84590c82 0x23b402688eb11ca 0x37401c876a81b3)) (q (w 0x22c3dd840f15c6 0x238c06c804d0b6a 0x23cc31388e911ce 0x234206cc6250b7e) (w 0x61406c432f809a 0xd5622c846481b3 0x323a1b3c3770f25 0xbd4000427384e6)))) (q (q (q (w 0xdae365866285eb 0x4ea1b7c61918f1 0x4045484375824a 0x5ee0bd8a8e872b) (w 0xe661a68ac30691 0x2b3a07fc0ff0001 0x28221dec3e70a32 0x190c56443bf8dd6)) (q (w 0x1e64ff807887c3 0xf8e2e3843b0e31 0x21fac6311469 0x2ec4ec43f78c62) (w 0x1d1c3e38ad88177 0xff4368816c87fb 0x7060e0800087ff 0x2174c2e90001))) (q (q (w 0x41c00042f385e6 0xa861508000820f 0x207bc0f70001 0xa7c00041038206) (w 0x71e0e38000853f 0x2182c28f0609 0x74400041c98392 0x75614781d483a3)) (q (w 0x214dc29b0001 0x2a0400044059396 0xbbe1778000882b 0x2f02178c2f10001) (w 0x2f4c000441d851e 0x10ee5b380008857 0x2223c96d0001 0x2acc000444b995a))))) (q (q (q (q (w 0x11963a4800088af 0x223bccb70001 0x223c000448d8e3e 0x12d635f8000893b) (w 0x21da0e7c1cf0001 0xb2c00044b9851e 0x3ee07d80008597 0x2263cc010001)) (q (w 0x3cc00044e990da 0x28e051800081e7 0x225bc4b70001 0x105c00041818302) (w 0xa3e14789c6882f 0x2219c4330001 0x2f9c00044f99906 0x12f625e80008a1b))) (q (q (w 0x2025c04b0001 0x114000451799ce 0x14e0298000808b 0x20e6c1cd0001) (w 0x924000424b8496 0xb1e16380008493 0x24e2000cc630001 0xef228dc93d009a)) (q (w 0x1a4c25f43bd8936 0x5360c5814c897f 0x62e4a688951305 0x1a540d7818d07a9) (w 0xad4029418d88a2 0x232a0d7c0c31196 0x125c6244521856a 0xae015809e8a4b)))) (q (q (q (w 0x149e6048b5514c5 0x2592296c619167d 0x31d424543bb8776 0x8241ae4537873a) (w 0xf7a29dc71301f2 0x14dc38980f90412 0x3c424b844906e2 0x112615b88e881e3)) (q (w 0xd6c245812f169d 0x3c424b810d0a76 0x4be10480f90e26 0xddc245c20906b5) (w 0x3c4097810d08e6 0x384260410d892e 0x43400c85070912 0x38624b80f11732))) (q (q (w 0x5c00c809516ad 0x38426784c3092e 0xf342d98250812b 0xfbc007835d06b6) (w 0x2542288b99002a 0x125c07084c3099e 0x38611084aa812b 0x199a078c39d18d5)) (q (w 0xa3c306410d8a32 0x334c30281d70bba 0x11c08b838909e2 0x37c49b858d0a92) (w 0x16c40c986270bee 0x19fc49e81850502 0x11d402340df8a36 0x4be4a0893d0bee)))))) (q (q (q (q (q (w 0x17743028a5515e1 0x88627d866909ca 0x88419380df105d 0x232409789330712) (w 0x189c49b85490b1a 0x250428d867f0502 0x121206fc93d030a 0x2dca097c3c50792)) (q (w 0x236423a82218c5e 0xbe0ed802e84a3 0x2242144c289102d 0x67466b428f80a6) (w 0x8045df81f886ef 0xf9c2708848878b 0x10044f443c987ba 0x24521e6c50f13b2))) (q (q (w 0x4fc0a081270206 0xe62037c49d00de 0x19fc13843e78d16 0xe6456a889a84e3) (w 0xdf44a743998d16 0x125e313894c87df 0x95e47282571299 0x232a255c1b90b45)) (q (w 0x1dec620425784ae 0x99c1e18a82899f 0x32f41e243c38502 0x11b43a1877b132e) (w 0x16c41e1880d01de 0x163402982810d22 0x218c0238a5f06ca 0x25142a4864b04ae)))) (q (q (q (w 0x2fb44a6804d128e 0xfbc12b894d092e 0x5760d1815c80a7 0x802029c0531121) (w 0x3fc0a042578b12 0x23940d780528787 0x125e21180d087df 0x138640182e311b1)) (q (w 0x30a26fc40109bd 0xa0406145078392 0x20e04180c28a6f 0x286a13fc27f0185) (w 0x14ee4dc89a509de 0xc620b0c4ef02c1 0x49c09b431989ee 0x10e41da407180e2))) (q (q (w 0x2ed401743b586c2 0x14f602080a48873 0x30a014c029005d 0xf644a6453f84d6) (w 0xb41be43d9925a 0x23e21bec3f7056a 0x6bc4a64543815e 0x153e0e382a08a97)) (q (w 0x30a186c30d0185 0x145e28b8551838e 0xd942c684cf0e85 0x15d406144cf8e0e) (w 0x58c01745578b12 0x7160e280c282c7 0x2e9a2adc50f18f5 0x76c4a845678b1a))))) (q (q (q (q (w 0x68c29c45699282 0x27fc4d489948adb 0x232401f88ca8adf 0x126c59d4575919a) (w 0xdbe1b78c728af7 0x15f60938ca10279 0x30a2c3c1030281 0x2cb4061459b8402)) (q (w 0x4da2c3c00b0b0e 0x7dc12c866f0902 0x30c0e3807f04d6 0x34179809f0e6e) (w 0x153c06142598206 0x96608182590903 0x120608180db0901 0x7442cec1cf12a5))) (q (q (w 0x8022d2c1030542 0x16240e8807f04d6 0x73c54789530186 0x12c2d282cd013e) (w 0x256412c895d0902 0x24d42c389f50942 0x7460068129051e 0x40c0e8857b0185)) (q (w 0x2ee451941d1851e 0x139422a808d04b3 0x1d62046c695172e 0x962135c591015e) (w 0x12c061826b0d2a 0x12740c98915005a 0x82402f42598936 0x1d6c12980c288ab)))) (q (q (q (w 0x1a5422a877104b2 0x254a129c49b093a 0x11562c88259815e 0x20cc0628977044d) (w 0x1eb44dc88cd131e 0x31622a88650c76 0x123c1c1840b04b1 0x102e17a82a084b3)) (q (w 0x13943da872904b1 0xfdc02580c50c76 0x3dc22a813700d2 0x31633f895c80d3) (w 0x24d4266846500d2 0x3dc24e89f508ee 0x4a40e882530f36 0x17c4ae4069851e))) (q (q (w 0x115403482cd151e 0x12c432849d13ea 0x744129879b07ee 0x7040614069851e) (w 0x1a40c9895884b3 0x1a614781d104a6 0x4fc0e8c0750185 0x30a22ac12704a7)) (q (w 0xfdc025446583ca 0x2bc2ce804a8903 0x103c4ac892307ee 0xe4a266c9350326) (w 0x1334034439383ca 0x94a266c28f0252 0x1a409384cd0936 0x269c4a04069851e))))))))) (q (q (q (q (q (q (q (q (w 0x269c3eb44cd905e 0x3fc205457b8ff2 0x73617981cc8817 0x2092156c7570559) (w 0x24c22c3c8db02f6 0x20d22cec82d02f6 0x16964b4881106ee 0x16d641683771011)) (q (w 0x2bc0e38a4d18d5 0x22c2d98ae714d6 0x92e1d5824b093e 0x17a2dbc1b500bd) (w 0xa042db81f7036e 0x10f426445b98186 0x1d6c3d3881f04d6 0x132400b805e8993))) (q (q (w 0x29542dc8075010a 0x4a4125867f0502 0x132614780c300d2 0x1326264800d00bd) (w 0x25a44a08ad31261 0x2a3c53f85b98f62 0x29ac16685890b5a 0x4a408181c70a9e)) (q (w 0x16e654785b88a9f 0x15c45f982e50d95 0x25a44af845b06c2 0x119c23688711022) (w 0x1ebc4d489ff039e 0xd8631d87ad0f02 0x171c2f08c8b044d 0x2aec5f982e50e66)))) (q (q (q (w 0x250440589371272 0x1eb43c087e306c2 0x18ec3d789a91456 0x2bd41ab43618c96) (w 0x19045ff865b0082 0x249c3ad846708da 0xd8451c8931124a 0xb3415080e501ee)) (q (w 0x26a44dc8a2b0b72 0x18ec3d787ad13fe 0x7dc2d085ad03ae 0x153c325828114d6) (w 0x4a4264828f0496 0x24c21b0c0690186 0x73c2d245718b6a 0x168426688c88b43))) (q (q (w 0x16e416689fd0ae2 0x1ed44ff89b9141e 0x133631d87af0f5a 0xd840da81c10392) (w 0xa3c094824b0502 0xd8603480c30992 0x23140988b0f1011 0x190446f82e913fa)) (q (w 0x7244c588a90c16 0xfb420a820103fe 0xa0426483610b12 0x30c094828f0496) (w 0x73c3af436180d2 0x484093875b0eb2 0x3fc17a8457026e 0x92c264854f06c2))))) (q (q (q (q (w 0x120414780c30252 0x1334386898a86c3 0xd140e081f30592 0x4a412582810542) (w 0x3dc0578477002e 0x231416388a887db 0xa041f682f3099a 0x2bc00b81290496)) (q (w 0x207c135817a858f 0x5ee3b8875f0eb6 0x9542ed841102ed 0x262c19084350c1e) (w 0x7cc10b870d04ba 0x102c0aa83450382 0x11dc05782c705ea 0x1f8c0bd801701ee))) (q (q (w 0x1d4094824b0502 0xa3c061836100fe 0x5de02580690992 0x28e28680ff0145) (w 0x13342c4815b1315 0x2bc1f682f3013e 0x12c094824b0502 0x9ac4d6415b8146)) (q (w 0x95600d875b0f4e 0x28c12a801702b5 0x4a412584c902ee 0x1fc03a828f00d2) (w 0x56e0618361010a 0x3ce40881a301e5 0x3cc0e784c51011 0xfb417984cd11f2)))) (q (q (q (w 0x28c12a8017015e 0x1d4094824b0502 0x247a079c08500fe 0x67c41a41778b3a) (w 0x9562c384410af6 0x9544a08c1f105d 0x1ebc3d689b902ee 0x1c34183898b0c76)) (q (w 0xd140dc81c103e6 0x2bc17a840b02aa 0x5ec3ea801708ee 0x1f8c025815b01e6) (w 0x1d4094824b0502 0x13241b0808500fe 0xfdc14780690186 0x1c40b580ce81e7))) (q (q (w 0x16243fa860f010a 0x42e28435087a 0xd943e6856f156a 0x259402588d7134e) (w 0x28c22b83f71076 0x24f414080ff05ea 0x4a41258193125a 0x28e09888d680e3)) (q (w 0x29cc2b38bf304f9 0x1dec3e2896f175e 0x16240eb87811372 0x1cf43a18a690726) (w 0x1c1c48a841503ee 0xa8407280f7026a 0xc1c10c81c1039a 0x21e43f1834513fa)))))) (q (q (q (q (q (w 0x24f432080a31076 0x10f42b6415b8252 0x1c1c0728b690fea 0x19443b187c3142a) (w 0xd940ad82cd0d52 0x1bc094893d0c82 0x1904051883b024a 0x205c0578965080a)) (q (w 0x64c4c1892d00e2 0x3cc14782810496 0xac2034c0690252 0x10f4503406f8f16) (w 0x49c48a407186ca 0x1a406140a38242 0x56e051848880d3 0x25ba0bbc1e30185))) (q (q (w 0x5ee220858d0aae 0x7360c9887900bd 0x14a034c0f300d2 0x5ec3b140f38afa) (w 0xa844b281b91766 0x20ec0f1c0c308ae 0x7de47884e50a46 0xa844b281b902f5)) (q (w 0x8663b180c308ae 0x1b20f1c1e311e1 0x1ad41dc86ef003e 0x1c8c3b184cf0b1a) (w 0xd940bd896f0dda 0x25941c183a302d2 0x25d43f180af091e 0x49c15081b90082)))) (q (q (q (w 0x6840f184f509d6 0x1bba00fc8f1080a 0x20ec18087f50432 0x24f40fb88f1003e) (w 0x297c24d8959092a 0x7e034805301e6 0x9cc17385c30329 0xbd403484750056)) (q (w 0x21e404f80b105d2 0xb345a080688057 0x260417a88171306 0x10d4554406d81b6) (w 0x190403687f50056 0x36c1798981063e 0x13bc2958879059a 0x175a015c98300d2))) (q (q (w 0xa044fe406d8246 0x30c15081b50382 0x3ce2db82a08163 0x5a649a84f1105d) (w 0x150c2ba8a19105d 0x14ac23a803f0506 0x6560c5893c82f7 0x4a4034847502f6)) (q (w 0xfdc02580f30326 0x231452d88de82f7 0x28620e0c0051152 0x232441781e391f2) (w 0x2bc0ca81c10d5a 0x3cc03484750252 0x64c05883f70096 0x20ec0988816832b))))) (q (q (q (q (w 0x4c64c1864111ae 0x296c0e0c1291269 0x1a44ae8833119a 0xc7408b842483ef) (w 0x86641788c9134e 0x1f3c54e85050e39 0x2e4c32084750cbe 0xa0409481d70432)) (q (w 0x1a423a89c5149e 0x65463b80b103ee 0x532125c0c301e6 0xf444ce8063085a) (w 0x10d46688087068a 0x14bc2bd8c2706be 0x1d843e8819f06aa 0x269455c832313fe))) (q (q (w 0x118c22c85890e96 0x20fc00281170e06 0x92c4c188db0d5a 0x1a423a81f7138a) (w 0x3cc0ca8c770162 0x112c5f040878902 0x28cc0bd80af095a 0x21c34a8433069e)) (q (w 0x14a2043c2a1036a 0x6cc06140b18792 0x5360948a2e81e7 0x5ee23a803f0315) (w 0x6aa0c5c0af126d 0xba4179817b10f2 0xd320cac069007e 0x7cc0f8809f0e8a)))) (q (q (q (w 0xbcc06d81b50392 0xbf465e809e8367 0x534046893c836b 0x36c02582f30252) (w 0x7d41a68307097a 0x5040d981b50b12 0x1a540c981951326 0x23604380f30186)) (q (w 0x235441780af03c5 0x24f4464894113c2 0x65404684a510be 0x12c17482f300d2) (w 0x64c079808701b6 0x19a046c0c30d2a 0x216c43c875f04d6 0x3400988731876))) (q (q (w 0x64c04684c7002e 0x3603480f30186 0x207200bc26b0eb5 0x36c04f85f1015e) (w 0x8244bb82f30b12 0xba403481cd000a 0x30ec42f408d810e 0x53608b89ec81e7)) (q (w 0x3cc17987370699 0x1fb20cac087011a 0x1f54419880f0332 0x65417489768333) (w 0x236043808d01e6 0x236c40d8a85107d 0x116423a89c50c12 0x23345d28832832b))))))) (q (q (q (q (q (q (w 0x5020cac19512ba 0x4a404280210966 0x2160348475149e 0xccc4ab81b38186) (w 0x21c1748285069a 0x6ca0dac08d001a 0x340da8447036e 0xae01589588367)) (q (w 0x116104831f0089 0x162406182fd0355 0x1a4022802b000a 0x3404382e905e6) (w 0xc7c5b74045811a 0xbcc02280f3013e 0xb340014045810e 0x27e03480db0096))) (q (q (w 0x27c46d814d107d 0xb340348475138a 0x12c0fb80db0096 0x1140cc808d01b6) (w 0x21c17a800d0366 0xb340ca81c0808b 0x196406d804b05ea 0x1a441988cd063a)) (q (w 0x34062800d010e 0x19fc022408d808a 0xbd43488130813f 0x11404380db0096) (w 0x862062c09f011a 0x19440eb87bd146e 0x2b743ea8641010a 0x4a438e810f13da)))) (q (q (q (w 0x271406286390186 0x1a423a808d013e 0x36c02582f5059a 0x24e2042c087001a) (w 0x17741c185650c3e 0x269429d899108fa 0x2a3c32885890f7a 0x11d4094871d021e)) (q (w 0x3417482f3059a 0x12c31c84ef0c82 0x30c034808701b6 0x27e0e38200811b) (w 0x196404686910055 0x2140438045001a 0x144ba80668057 0x1fc0e38256811b))) (q (q (w 0x25f44a0877500ce 0x4a4348871d0cfe 0xd0c006806908ea 0x30c0428087008a) (w 0x19c061402b8056 0x1fe348804480cf 0x2c0618b2d013d 0x1c72005c5890686)) (q (w 0x2c061820f144e 0x25640948935000a 0x114042802b00fe 0x21c0348475001a) (w 0xb4422f80b08017 0x14043d58a3913d6 0x1a54219882f022e 0x82407f84750cb2))))) (q (q (q (q (w 0xfc464837d0a56 0x36005810700d2 0xae34084e90185 0x41c23a800d0506) (w 0x3603482090016 0xaa022c193147d 0x1624033402b8412 0x260c4be80691976)) (q (w 0x2c00680450056 0x1165f680c28057 0x10cc0bd4067895e 0x2c0348067147e) (w 0xac32c800d0412 0xae0d1823c801b 0x1cc02f87f51306 0x1cf44d287031076))) (q (q (w 0x205c46b8915136a 0x3fc08180e512b2 0x614104800b01ee 0x1fe034800d0756) (w 0x20bc0b4858b11f5 0x28fc5148935126e 0x2bc006810700d2 0x29ac14d89fd030a)) (q (w 0x824005808b0b66 0x30c1d582490502 0xf5c52d891c810b 0x1fc04685b7186a) (w 0xa6c4fe8085005e 0x92414085b314d6 0x15840058069030a 0x30c057808b0756)))) (q (q (q (w 0xa7c5ed407f8412 0x2edc06181d700ea 0x1a441487ad0f02 0x123403f8a39147e) (w 0x41c0c540858016 0x2160c980850016 0x21e4c18b110009 0xe2415f80051259)) (q (w 0x116401786ab09de 0x29aa04fc9b50e7a 0x262c57980750392 0x24b43ad80050b12) (w 0x2c07b810300d2 0x64c042807f0ac2 0x27c02f80868163 0x8242b0800b01ca))) (q (q (w 0x64c034807f010a 0x1fc176895880ff 0x3404281930162 0x7944af400d80d2) (w 0xa0453581ff0392 0x9ac0618075001a 0x2c07b81030b22 0xac4b940758b12)) (q (w 0x20dc039805f0fe2 0x204c49388d1150a 0x2c07f80e512aa 0x1a401f8459001a) (w 0x79452740138026 0x4c039c0c30057 0xc34416401380ea 0x78449188c7150a)))))) (q (q (q (q (q (w 0x41c23a80130966 0xfc03a84590016 0xa6c4fe401380d2 0xa04124808b0402) (w 0x2a1440f80c305fa 0x1e6c00d80170f1a 0x3fc081803f0026 0x1a422c800b01ee)) (q (w 0xac48a40138b12 0x25bc00580f70206 0x5e00980c3001a 0x1a4219805f02f5) (w 0x14ba015c01310f2 0x1fe35584ef0762 0x19fc46b8a550e15 0x256403f898312fe))) (q (q (w 0x27fc4d287630056 0x5c49689b50e7a 0x394009887912de 0x4e034800d0016) (w 0x1a4009808d0185 0x20bc50c82828027 0x11d4079843300be 0x232403a83f50096)) (q (w 0x4c51c851b00d2 0x5e006800b020e 0x26e44a08b6d105d 0x1fa43d6805f0e82) (w 0x12cc49a89ad0c76 0x1d41fa804b002e 0x3cc51484751472 0x3446480690a36)))) (q (q (q (w 0x4c0058107091a 0x4c246893900e6 0x64c006800b020e 0x30c14088fe8017) (w 0x1cf44d2867b009a 0x2c077845908ce 0x340338954801b 0x2bbc061400d809a)) (q (w 0x82400688130027 0xf12006c04d0cf6 0xb8c07785b1085e 0x2b4c3fd80c30e8e) (w 0x189c13d883510ea 0x8241928737064e 0x61433d8459009a 0x13ea00bc00b050e))) (q (q (w 0x1cf44d2898909ca 0x3422c80ef08ce 0x2a0a015c00b030a 0x5e00b80c30cf6) (w 0x30c3138aef1021 0x45c27186b101de 0x2c104801709e2 0x5e0c2800d0cf6)) (q (w 0x8240618aef1005 0xb0c4c4405f8cf6 0x3bc233873d134a 0x1164005801700be) (w 0xa2a00bc185001a 0x189c25f858915ca 0x17e1d588cd1976 0xc9c3138bb71069))))) (q (q (q (q (w 0x17c08b802b0552 0x1e04393898909ca 0x1ac439e8743134a 0x116400580ef08ce) (w 0x5c0c2800d0712 0x2f1c009880e801b 0x5c006867b0412 0x332428885ca801b)) (q (w 0x21ec3e883190c9a 0x1d2c55c88251352 0x234c2718989194e 0x13bc320845911a2) (w 0x134104800b11b6 0x200c4638313001a 0x2d8a00bc69118ee 0xae07782e308b2))) (q (q (w 0x3446d800b002e 0x1fe421a8ccc802f 0x2a0c1a78021041a 0xa0427f826712ae) (w 0x30c35887610b52 0x138c08b89a512d2 0x8244e2883f1312 0x25cc22c84750016)) (q (w 0x86348804d02c6 0xa0414c81b90789 0x1d1c06186af0b62 0x13fc166841d157a) (w 0x840c7889b1036 0x8240c281630d22 0x3422c864b009a 0x860058017050e)))) (q (q (q (w 0x340108bc712b9 0x15ac2b18b46801b 0x2ae432b87870fa2 0xc74382874b0e9e) (w 0xa1c22c8a670a02 0x63c443405f8712 0x16fc4aa805f1066 0x2c00b804d0412)) (q (w 0x5e00686410042 0x274c2df80d91245 0x842318335002e 0x112006c0c3001a) (w 0x3400bc0530942 0x109c05c400d8c72 0x81c13c838b01a2 0x13542ca402180f6))) (q (q (w 0x1340908850808b 0xbc00b405f8942 0x24fa006c639001a 0x5e312800d0c52) (w 0x183440e83070695 0x1c27785dd131a 0xa04023893510d6 0x37c5f685b10b7e)) (q (w 0x163434880170c96 0x18e4006851b126e 0x1e2a680c3030a 0x5e08b82d516d9) (w 0x340038627126d 0x3631988ce800f 0x4fa003c629000d 0xad40054047824e)))))))) (q (q (q (q (q (q (w 0x1a60fe80c280cf 0xd74039cb4d07a5 0x1ffc023820906b6 0x6b41564047893e) (w 0x346203ac49f08ea 0x184a03dc35b06ba 0x17a41d2897f0842 0x1fe2cb867f0b82)) (q (w 0x2ea042c27b047d 0x54449640878936 0x26d4020894d081e 0x205c4ff8a0f17e2) (w 0x269c36687cd0fa2 0x13dc0038975063a 0x1c46b800b01ca 0x6940d087fa811b))) (q (q (w 0x2742858a6c813f 0x5ca04ec4c3094a 0x127c03d40b181ea 0xdf43c6407b8116) (w 0x2ee317876e8173 0x2ec4e1807b0185 0x8241f283df07d6 0xf7c1f582050ede)) (q (w 0x1d6203dc20907ca 0x6a05dc5910c5a 0xa0440f8a8d06ee 0xae43b5868b043e) (w 0x2ec31d87b5141e 0x30c104876f00f6 0x82463e876e8037 0x2ee15c876a80f7)))) (q (q (q (w 0x30c00d877100f6 0x1e6c05c80ba8037 0x1eca00dc76f0036 0x1dbc1f5801b0c4a) (w 0x6e10483e507be 0xba03dc49f18d1 0x296c01740b9866e 0x31608582aa8177)) (q (w 0xf3206cc4a316e1 0xc9413840db8936 0x3ce3a6802e81bf 0x105a010c0090041) (w 0x178435041078016 0x1f60ee807c8217 0xea098c5bb1535 0x3ac017403b84b6))) (q (q (w 0xae015802e81d7 0x30a0a6c2750185 0x70c061415184ee 0x5ce0f580c282d3) (w 0x30a0c5c26d0185 0x7e4061408b8116 0x30e0ff80c2831f 0x245400d800b181d)) (q (w 0xadc3b5401b981a 0x189c48a41958016 0x6ac5dd80ae8357 0x127c04583d28357) (w 0x122c3ad8b4d035b 0xad40ca41b386ba 0xbfc09b41958f1a 0x1ce0458072836b))))) (q (q (q (q (w 0xb1418241b7894e 0x70e30e85588383 0x110435482970e0d 0x22240e3c36513fe) (w 0x6cc0d587590b22 0x39425541ab8036 0xd640d481410b36 0x1f1450786ef152e)) (q (w 0x1dc40c982db157e 0x1cc31f875b0cee 0xf941ae80070ed6 0xf7c314875f0d72) (w 0x1e6c10483eb0916 0x6c0ca8915178e 0x6ce1da822c80e7 0x1c8c3c184ed09ce))) (q (q (w 0x64c2c681c709c6 0xe2405c86270eb2 0x128425887730eb6 0x1e6c314875f00e6) (w 0x1e6400d8351178e 0x245402680070ed6 0xd742bf401b832a 0x14743b885e91356)) (q (w 0x65635c863e80e7 0x114429241c98d1e 0x61431288f2839b 0x267c0e1846683c3) (w 0x1c47541c393fe 0x129c1b341e3809a 0x2d341ea41e58012 0x2cf430a41eb8116)))) (q (q (q (w 0x11342e885370d2a 0x7ce1158b8083e3 0x6a0fac1d10035 0x7e609181f7823e) (w 0x652071c15501c5 0x2c1c0b341558cee 0x11942c141fd8336 0x137c1e741ff873e)) (q (w 0xdcc2d582c08403 0x6563418194840b 0x2c52037c06f175d 0x93c034420d800e) (w 0x5442cd420f8b36 0xad400588e682a3 0x8344ac88cd056e 0x86628e80c2841b))) (q (q (w 0x1952010c0990041 0x6ec2ac40998aaa 0x14dc546421f8b92 0x19e03388cc847b) (w 0x24ac0bec16902f9 0x262c23085370106 0x14dc0be423f8b12 0x20e0418b4d1256)) (q (w 0x24ac02a85d306a5 0x293400a85190ffa 0x17ec2fc80110012 0x2d342f481fe80ab) (w 0x7fe11981d482fb 0xd3a06fc41d01bd 0x5dc373424985f6 0x6400d424b8a3a)))))) (q (q (q (q (w 0x8a2007c00f002a 0x5b40a480250d4e 0x1374481401582ce 0xef400740198a1e) (w 0x3a012c0db010e 0xb14182809d00b2 0x21d41a7834d15f2 0x14dc252800b0412)) (q (w 0x21e222800e80b3 0x147429b81751686 0x151204ec5e90742 0x130c00740db894a) (w 0x36c57c8541088a 0x145400740db894a 0x11400742298a16 0xd32022cb7b16fa))) (q (q (w 0x14dc1a7818f14f2 0x36c57c82290a3a 0x128c3cf40db894a 0x144c284800e8453) (w 0x63a06cc0d90452 0x9bc11b805503d2 0x824050850f1256 0x184c2f885ef0cd6)) (q (w 0x1565a684510a6e 0x2860e8822b0035 0x8a611882370b35 0x232a118cba911c5) (w 0x12da11bc8c9000a 0x2bc474424f84b2 0x6a42cd4255839e 0x1f7c59e850706b2)))) (q (q (w 0xc8421e8257919e 0xae41fb804b039e 0x73c12b425b918e 0xae41fb88c70096) (w 0xadc238825b034e 0x96e62f82579712 0x238c12a8257109d 0x95c12d88f311c2)) (q (w 0x126c11742579526 0x95c12dc50f0cfa 0x2ce059800e84bb 0x95c01f825d16ed) (w 0x12ec2b71192 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,126035128849273411139567668),(1,4686035998007800332320),(2,66527433515093),(3,2040001),(5,1581108),(6,14295007286),(7,14631420108),(9,1153061705292726429),(10,25942869597529531806139987013556648433904695541776),(11,38388006882169102111531039),(12,77077507516135194125517000),(13,9798992004),(15,631424380373002425892116021300),(16,869289846442696837),(17,8412580055267511181376),(18,9408875429215654707393),(20,38386973832974677137874972),(21,572004987136548893),(22,139103322169537),(23,8322211925),(24,954875284611965065),(25,126457260597391),(27,116561655931021),(29,58337718240857721156993156),(31,123703179010133),(33,4685909879624235917343),(34,1153045214162247837),(35,968391031363010692),(36,16711122998),(37,16912449588),(38,2040039),(40,130868802688602808906743815),(41,14362280022),(42,77380661308241986939592897),(43,1148557006153949346),(44,9445881522197836243137),(45,122607224676495),(46,1878056575655550996),(47,136903627702419),(51,123158255312992),(52,127554490237064),(54,110511590113415),(55,2231322579063421482364384059899926),(56,30528955996465788962897937),(57,1040411787265081470),(58,8523364146483743998084),(59,118760745984135),(60,1878047779361235017),(61,118211393167519),(62,31435871780660140451487751),(63,77077544427636639535734946),(64,972858888204566544),(65,77077212260130976043384965),(66,8707732500884695056524),(67,123709689569484),(68,127008962699471),(69,1646729),(70,477889892336973441700675100703),(74,123709488275657),(76,14020088503703819558972),(78,1153061707843379393),(79,711654509541597217),(80,1196169),(81,1117010915222388856),(82,102762605759835960454053894),(83,62871669594184056575164548),(86,76775349870719781553152165),(87,1876020),(88,846779544820146316),(89,981896879624298639),(90,37783433354946641343717405),(92,4685909891720541683777),(93,572004987136565279),(95,9150557925499751923832),(96,123616576058105324443631633),(97,127555161342088),(98,8043753310768690602117),(99,932341889620869256),(100,1139528367697559616),(102,12986944720490987782175),(105,936854835097075848),(106,1022627332334852472087108960310),(107,1585336894332985417),(108,1153061707440627913),(109,77380624441780934909894820),(110,14496718984),(111,9408974490812586098741),(112,13134550210374361554989),(113,842259452048605331),(117,314468810091766587698415312928),(120,4706083593995028985776417889378436),(121,38387158345452511361024053),(123,10000425012),(125,716158662482223156),(127,10537312308),(129,10000310324),(131,972888031101452340),(132,3800484190580992712726),(133,38387896246749454301323311),(134,1153061708313092311),(137,141304223694912),(141,15385156547615750807578),(142,8080633274370178130068),(148,1744948),(149,972895730502197383),(150,117658348609669),(151,584376917737195180433704517769),(152,33551455035463848864268334),(156,29319587432472646057697300),(161,4685968444013859553312),(165,940872817863636056841277259804),(166,12953460909),(168,127554959999112),(169,9408956492909435781240),(170,17114800344),(173,9150584978438899138680),(174,37782510914157413711192081),(176,172884214037704915515739414656665107464221),(177,4685909891720541708343),(180,11611185285),(181,131402243891334),(185,11879637157),(186,9408884439712974512304),(187,15503581351),(188,1878109354898137148),(189,9372063005857702142037),(190,140203236335751),(191,140200685994143),(192,139099228053556),(194,16711688264),(196,38388006895683748143276049),(197,1450159),(198,8302007721203017982088),(199,127555161342116),(201,2039860),(202,16980582616),(204,1008893188419747873),(212,1187977),(213,532363183775460735137344036917),(214,1044953324540444868),(215,117660697174102),(216,1044958822098567304),(217,267917366304858986892813368242517855957049888458981442),(218,716153713740251190),(219,117111478862020),(223,1315079681447600132),(224,9298019304593834606645),(225,126034501659974905014550548),(226,15369347237),(227,126035128849273411139608629),(228,16711950552),(229,4685909891720541560885),(230,8560329705424642711688),(231,4612231009513341788212),(232,1122439),(233,8486475169636828758150),(234,1026915284114505781),(237,16979255381),(239,138552828133500),(240,136897519747136),(241,16710942784),(242,70126184003809830262341765),(243,86321730297989),(244,126455515504774),(245,118761216090310),(246,262470492295739760873408970758),(247,70126220901794977823129734),(248,125909182554305),(249,15101239429),(250,9799016580),(251,87421308944516),(252,10671546500),(253,4464580493531110694941),(254,3166850110876437549467120197369369862517006356),(255,1026924629963341877),(256,41875225674211459761850737610986848392),(257,16979525732),(258,1031443075682607240),(260,163),(262,1835104),(263,1044961568394117254),(264,126456656355462),(265,115465033918169381509677135),(266,38552277361872608571644550915734773896),(267,102266259734690),(268,127005405528200),(270,1711436584655921197),(271,107599010100150317097590829),(272,16980295734),(273,126035202730826948493983789),(275,58337164622345683715555422),(276,130307698565256),(277,1122437),(278,59485508650031222213458178638443257922),(279,77380661330763833635692744),(280,7896161332229927927872),(282,1139547059529613432),(283,963886876610854966),(286,140754468479133),(287,42373807884420792755177063924278042688),(289,13208337187768912715823),(290,1720444884831576111),(291,1648378493358686257),(292,1153060605781213357),(293,1892527),(295,783721453791191092),(296,8322211894),(297,14496743559),(298,58033051572502916829282356),(299,8486511196784580624505),(300,11611185204),(301,1148544363917926600),(302,77077507457579601332478017),(303,14496727173),(306,118761685508232),(319,12953460881),(324,9150598488138068492316),(326,15101141185),(328,117111478468741),(334,126450682830901),(335,11074183220),(336,103365100077108),(337,12986944728737727979552),(343,37783396443444093468778516),(349,14093884498192760291359),(351,1022576860456655824562393112658),(357,77075441242078467832651828),(364,4685909879623765975069),(366,13490069641),(368,188574633771068),(373,869298643609600157),(375,851275997957562420),(376,1139514621251829812),(379,77379812758015145317818504),(380,8560262144832491298952),(383,87421308928054),(384,87421107708039),(385,37783433323421443952287804),(386,9298010295745312423989),(388,14905446628856175190060),(395,77380550686333686760472741),(397,47152719200481452363358262),(399,869299742987010207),(400,544992736026689568),(401,3579091736498884837398),(404,1148522919883980959),(405,140200686117036),(406,14093884496544365289527),(407,16710942774),(408,1711437685778292765),(416,38388007003775638369280070),(426,186922815889476),(427,32039670540121858879045636),(428,1450129),(433,107599010100150317097787465),(436,1720444885033271343),(437,519972560624336073418192845337930704044076),(438,114860939934234693262360653),(439,38387453493361539004235796),(442,118761685508244),(446,139103321989175),(447,66498890031626076663390340),(448,9408979015856448610466),(450,1139520662592331830),(451,136903896260767),(458,972894631259349149),(460,139101174251679),(464,140203236532443),(467,1035941177416278150),(468,1035945575865442438),(470,115154243088435036375621705),(471,1135025313731870844),(477,136354743484481),(479,37782510954693659789328416),(481,118757793005620),(483,1040450275608436895),(485,3468379745757778124822),(492,846825948168123464490605592598),(493,15053020595190753755202),(496,4612122919274396745760),(497,37782658542151550118395921),(499,139101174481058),(500,1153047412447191216),(503,14362001472),(505,1585320400987365407),(507,2072628),(509,1153060605781213351),(510,1945623764205535252),(511,37782068079683264107937804),(513,96768164659336),(515,1157493282075836469),(516,77380550686333686760734917),(519,14430052487),(521,274853519318478454370626551814),(525,118761551274120),(526,1135011021691519029),(527,209465488793694),(529,138554371768461),(532,8560329699926681919665),(533,968361341596360756),(536,4686035998005518393373),(540,4685864854623413854237),(541,126037453139026698543071284),(543,831925025839625061987854589985),(544,15385052987366054633508),(548,1026926276277731383),(549,118760745771060),(554,14497276039),(560,8486529200182671515712),(562,15503515783),(564,3579060208551573512223),(565,37782916805580179890470932),(568,1035937873579024438),(571,118207835955252),(575,4686022487209387999264),(576,1015860),(581,108311694327940),(587,76171071419347652396064904),(590,118761685409844),(597,6087988541010844491796),(602,118756987674676),(603,783716505988866100),(604,954848892909838389),(605,9150598488138068787264),(615,3800484189480675475476),(617,1148545463832207567),(619,1540300897656692758),(621,1040457422434017446),(624,1134992872098414645),(625,3800484194429417726025),(636,86321730224180),(651,12617556020),(653,116556286443604),(654,1908967),(656,117655865049141),(659,2535568626940816239302623504072724),(662,4612122919273859915805),(666,572024229395439647),(667,1581233),(669,15237582622516415488022),(670,102763675765571676409503764),(671,12953460911),(677,136353804722262),(680,11074052148),(685,140203236532439),(686,309521886043808464727020372004),(692,1144053407936053374),(698,963886876610789430),(699,15101255839),(700,9445795942258902958247),(713,15237573608719084118071),(716,37480722203628425615786021),(717,127555161325704),(721,4612068857384620294164),(723,15638257865),(734,16710926390),(737,1116980128896811128),(754,1648378493358686254),(755,1648386740299874350),(757,986407080079646870),(759,9445881511201511907504),(762,671088027363876886),(809,940911809891039456155224981564),(813,14093884496543895789647),(824,109959283540021),(846,1751958533056086060),(847,1787965337157812228),(849,1823994134176776196),(850,1842008532686258180),(852,1878069769795043388),(854,17046683732),(855,3547445),(859,15385071003414905397316),(860,2040041),(862,3547409),(866,8412616123098266935360),(869,314470321470415540720478142508),(870,4686035996356855111709),(871,3514653),(872,3547421),(873,3383583),(875,3547423),(878,3219749),(881,3350821),(886,14499618272979467206722),(887,1585320400047841297),(889,1819512527466643500),(892,14942340130748496445506),(894,1153027620096827559),(899,1531279404348022804),(905,120960574890117),(906,3547457),(914,3449161),(915,3481929),(922,126451958202421),(924,138546787131445),(925,3318097),(928,118757927297159),(936,1585320401457225801),(942,12618036865013211799574),(955,210562987049040),(956,3449189),(958,963883583378350217),(960,3383655),(976,14496743557),(977,1860053722890649650),(984,563016480854794300),(985,1117012568181407864),(992,574473094970082794893888102536),(1002,711654512695975969),(1004,123151745294389),(1009,67),(1023,118211795378312),(1027,389300641935232441916208542080267184160785),(1034,9445602257235269116061),(1040,923334691171475592),(1056,139646433435713),(1057,4686036011203483730014),(1066,86865781104670),(1068,9408974512256620175567),(1070,77078171553884201188122744),(1075,250089580634849888059726635013),(1076,136352327729205),(1079,13208364209366677250121),(1082,9445881489758954471581),(1087,1116979577060253719),(1093,139642339319839),(1097,17181909193),(1098,9150296699128104280149),(1100,702608274738290709),(1134,1585320400987086877),(1135,1026930674324283446),(1156,123709353525384),(1157,1139516821281816738),(1159,9445881489759759777937),(1162,1116972980930379896),(1163,3579060208551908868127),(1164,860283745827127432),(1173,1148539963723579554),(1200,1035953266741813313),(1221,1035953272043544681),(1222,1720444885033271358),(1224,1540282755446382614),(1231,3416421),(1232,1391665617480319008),(1234,3383639),(1235,14093884498192760234015),(1236,3416445),(1238,4464580493530171154449),(1242,186922815889428),(1244,3383679),(1246,1715941285204574270),(1248,4686035992508564471839),(1256,119305065365576),(1258,119305065463880),(1262,148568824826192081376132628492),(1263,9445777926760882086064),(1265,3137889),(1266,38387453493361538668937248),(1267,8376949633909195151592244694401028),(1271,29319919496390568237596692),(1276,12885893173),(1278,7121289985950399873183),(1279,3416405),(1280,116556353404981),(1281,1616845598848843808),(1284,3579091736498885148704),(1287,3514721),(1290,3449173),(1291,31435650338658765123092488),(1295,1720444885033402430),(1296,631425590922509368908993396908),(1298,14093884498192558989367),(1312,16979525716),(1314,262470492037476332793191841836),(1316,136902620020788),(1318,7933005284632488460420),(1322,1153061705292841119),(1324,8560262140434176327816),(1326,119310501478486),(1330,208915598377019),(1332,3514709),(1334,139650795937950),(1335,3449209),(1337,1720444883154198590),(1339,9445872507302470000816),(1351,572025880273813564),(1353,123158188204128),(1356,118757793005701),(1358,3449175),(1364,4612235510914549940284),(1365,4612235510913610252320),(1368,140754200363221),(1370,4686035998007330529311),(1372,3514711),(1374,1531270608053510173),(1375,208915733127228),(1376,37782916814587380084842556),(1378,8412616123095850721344),(1379,1540282755446382662),(1381,1585320400316342304),(1385,1531279404348096585),(1388,14021056788617746677780),(1389,140202162692255),(1394,1026930671908069430),(1398,3547447),(1408,1148548761561579679),(1411,2150128559605231334346751075393563),(1413,716158662482231443),(1414,1148548761762881695),(1420,139646432976949),(1424,38387859348748909282582550),(1425,8781695141207252517064),(1426,1157563659410440256),(1431,109955995148341),(1433,7084252354570109820981),(1434,41875083675052245073436103541651505288),(1436,116553870221365),(1438,1908965),(1441,1153052362061488304),(1442,113260906135695),(1445,1878056575655624777),(1446,1908937),(1465,139102583947318),(1467,117655865049153),(1471,118760745967749),(1475,117660630065238),(1476,116556353404993),(1477,116561118437460),(1483,4686036011203080994878),(1485,7674638255618496987271),(1486,119311306784854),(1488,14295203894),(1495,13208364209916567396390),(1496,4686035998006323879967),(1499,13208332683068834390054),(1505,16711950537),(1506,1134992872366907446),(1507,2040033),(1510,1585320401255530527),(1512,968361341596369043),(1514,4686035998008270110752),(1515,572010485097414688),(1516,1585336894333083680),(1524,9150589481488032718968),(1525,7674638254518985359493),(1528,1116979029250982008),(1533,999917329072070806),(1541,141295566192694),(1547,140203236450505),(1550,140203236507838),(1554,99135754595081671299113028),(1556,140754602934479),(1557,139646433435701),(1558,122060287959175),(1561,1153049061915754605),(1562,1035953266741813302),(1563,886464203882927368394676707396),(1564,140203236335782),(1566,140203303690438),(1567,186923084324932),(1568,13134550211474074664996),(1569,136347495440437),(1571,1585381974309847072),(1573,8523368657784785150088),(1574,1117012568382709880),(1582,122408425186410819356295234),(1587,1035942826683719814),(1589,574473094970082794893887996036),(1611,881501563393400308432514744324),(1612,140203236335814),(1614,544992736026804256),(1618,1585320401457127453),(1623,206716307038281),(1624,193528073035870),(1633,1711436586065240093),(1634,1711437685778194461),(1636,1711436586065240109),(1639,12986944728737324982289),(1647,8117414155483945795731),(1648,122060220833990),(1649,1315079681447600149),(1653,14093884498193632993367),(1657,118208171507848),(1660,1035946675980845223),(1663,123153423269941),(1664,1585336894333050960),(1665,118761551274134),(1666,12618144960200965808201),(1668,14905541226988472623148),(1672,1010191111469124477347149619227),(1679,123153423269953)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722931 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12ea127c24f0595 0x97412b863904b6 0x96e0ce832084af 0x233a12ec0ef055d) (w 0x236444c862d0e0e 0x82433f88750016 0x2342133c2570a6e 0x99c53487b5195e)) (q (w 0x95c00582b5118e 0x163c12e880284cf 0x14dc10488750016 0xad446888c70cfe) (w 0x280413382570016 0x4a12bc2570016 0xa544da42678d02 0x83c2a8801a84d7))) (q (q (w 0x542136c1270242 0x9b409f415184b2 0x95c5a6808b093e 0x2ddc118426d93f2) (w 0x1952136c00504da 0x26a456c426f978a 0x2bc230427193fe 0x27e4057896084e7)) (q (w 0x9b44fc827304da 0x9ce15b857484db 0x6a136c26d1715 0x22c1e142758242) (w 0x1941074277895a 0x18b446c406980d2 0x6be01f81ae84f3 0x9ee13f82dd0b35)))) (q (q (q (w 0x71400785191255 0x2d3429b85ef040a 0x30cc0e142058cfe 0x18ec19087af086a) (w 0x6741028c35119e 0x226440188250372 0x21d452a849f0b36 0x95c5a688cd0116)) (q (w 0x824136867f0a6e 0x166c097855e8387 0x146449581c50ba6 0x14dc2f783e9001e) (w 0x70a097c67f169a 0x138425541c3856a 0x22c43a859b1132 0x76c15a82058412))) (q (q (w 0xcd40e183ef005e 0x19fc29b8257169a 0x1540d741c384da 0x9b433f82570386) (w 0xbdc0c640559402 0x6365a6808b095a 0x15613680550015 0x238447481c711e5)) (q (w 0x16141d1816a835f 0x1d20b5cb450b02 0x169c04581ad06f2 0x1d626d84650736) (w 0x70e0a0811f0141 0x19fc08684d3001d 0x1fc46f410d8bd2 0xcd41f78005040a))))) (q (q (q (q (w 0xe045a1810d03be 0x14742f4867f0412 0xad44fc80550a6e 0x231c0e788ce838f) (w 0xfdc0258c17015e 0x2382102c055038e 0x120415b8c1704aa 0x81602a8205038e)) (q (w 0x30a12ac51d1879 0x62e28e818b02ee 0x95e102802f170d 0x2bc136c8df046d) (w 0x245c412427d838e 0x954127833b0706 0xd542aa826f0caa 0x116432589ff1352))) (q (q (w 0x1394652880284ab 0xfcc4128b0d049e 0x9bc12a876284df 0x22c0a8818b042e) (w 0x2bc467851d0bd2 0x82413e82371196 0x95c10281c700aa 0x2bc0114255856e)) (q (w 0x2c34413402391c2 0x183a137c4e509e2 0x20141e080b10846 0xe0c50481650282) (w 0x1cc61c8c9902e6 0x195416685170542 0xd544da855501ca 0x147432c89ff1352)))) (q (q (q (w 0x23a40be84590c96 0x1ce2f4826f0116 0xf4408180f70915 0xe0c0878435026e) (w 0x1d8c56384790a5e 0x85c13780730e96 0x17a404581510316 0x2bc0be84590a3a)) (q (w 0x95447282310046 0x71c02a820904ae 0x432011ca93040a 0x19fc2f4851d1686) (w 0x2c01140738a6e 0x2ddc25d4023838e 0xfc02a86390ab6 0x8e0e3800b0046))) (q (q (w 0x2c47140b19402 0x4340118b88821b 0x1be2011c0b10046 0x2c65e68acb019a) (w 0x23a2066c2d314c9 0x27e4094410d8016 0x11541d341658046 0x4a0b9c49519c2)) (q (w 0x29a009c2090cfe 0x319c1ee81a90042 0x11540b987df0066 0x200c4d6849519c2) (w 0x8c009892b118e 0x8c56d82b50412 0x20c0908a4c8043 0x124c5fd848519f2)))))) (q (q (q (q (q (w 0x24ac03382070042 0x86104802313f2 0x84033c07313f1 0x262a010c0230252) (w 0x9d2041c0230c66 0x2fec6168cf9047e 0x81c04184930c66 0x8c0b283351256)) (q (w 0x4a403382090042 0x30a400c40218046 0x19f404a84910ab6 0x6a00cc0230042) (w 0x1ffc0a08021820a 0x340c062827480cf 0x6a40334083892a 0x21d464e84950faa))) (q (q (w 0x1394011849508aa 0x6428788cd0a46 0x14dc1d584710412 0xad44fc80730cfe) (w 0x24ba033c0230252 0xbe2053c62f072a 0x802062cb4d0116 0x59614887130906)) (q (w 0x24bc1b8808b008e 0x8c24a80a70c5e 0x147c28c800f0a1e 0x19c2023c0670032) (w 0x59400d406780ce 0x19c1b8808b0ffe 0x8c24a84550106 0x147c28c800f0a1e)))) (q (q (q (w 0x66023864b0032 0x209a023c2db1665 0x19e04f8805033a 0x6601180190251) (w 0x30aa041cb3d13bd 0x1a2c11e409f8032 0x5bc203834e814f 0x34c04b83af026e)) (q (w 0x14dc05387f70352 0x208405980ce82cb 0xe62059c1a906b2 0x1040d5416f8412) (w 0x39407a80fd014a 0x2c2c05040fd8412 0x20940b9ccf3024a 0x89c0b2417d89ee))) (q (q (w 0x10d421e88c10a6e 0x234c07e817d0a5e 0x283c06b87af13fe 0xad404f863b0f6a) (w 0x27e50086710572 0x236207ec01911b5 0x226412e846d070a 0x18ec3d789ff1006)) (q (w 0x27e50082b5013e 0x71404280370abd 0x2164fe80378ba6 0xc1c5ea84f7104a) (w 0x236412582eb068a 0x11c44608537014e 0x27c104858911be 0x32c20b2c0fd0572))))) (q (q (q (q (w 0x1f440d480cf141e 0x13dc0cf898d0fbe 0x2242c4882502d6 0xc1c04288df08e2) (w 0x236412582eb068a 0x11c44608537014e 0xae4104858911be 0x2160b2809f01fa)) (q (w 0xecc0d4815d0fbd 0x6e450a846d0b36 0x331417185a30f86 0x2264460853704f2) (w 0x162446388df1006 0x27c04282b901fa 0x2792042ca01056a 0x27e27984370bbe))) (q (q (w 0x10d421e80b30fe9 0xc040f3801a8167 0x59624c81c8819f 0x2dfc20780dd0035) (w 0xdf446b40dd8116 0x126c34a804482d7 0x113c04d80ca808b 0x3a02dc15300b6)) (q (w 0x3a04dc4d90996 0x82410b40cb8bd6 0x6ae104831e82fb 0xbba0e3c2091029) (w 0x82417541c98412 0x806104890a83cf 0x243a102c20905e1 0x8244fe42078412)))) (q (q (q (w 0x89e10484b6842f 0x24aa118c2090651 0x8241f3423d8412 0x9561048a4c847f) (w 0x99a03fc20900fd 0x82409742578412 0x93e104824e825f 0x15a12ec20910e9)) (q (w 0xc42cd40578412 0x3e405040318abe 0x826092813f06ea 0x822133c03903a9) (w 0x20ec137c475173a 0x33143de89b9134e 0x205c49e8a411302 0xdaa13ac8d712b2))) (q (q (w 0x51c1fc80910c32 0x5b42368abd0292 0x1b444ff89b902ce 0x14c43b687630ec2) (w 0x13dc0ce80ef087a 0x80401c803a82db 0x8fc1a781370806 0xe629b81a907f6)) (q (w 0x3bc14984cf0405 0xd448c403b902e 0xd3c05184030402 0x6a401c83fb047e) (w 0xec0b640398a6e 0x20ec18e80390fea 0x23c4489811302de 0x1fd201dc959102e))))))) (q (q (q (q (q (q (w 0x166c1d981a902ba 0x7741c68b3d0ae6 0x1c1c052861d12ca 0x285406b846d157a) (w 0x1f0c3b187830372 0xb8c66282710b46 0x25d429b803b1302 0x256440b80ef11e2)) (q (w 0x25bc46b892d04ea 0x60c0558d108077 0x87c3bf86d7030e 0x76435186a50de6) (w 0x1524143806f03ba 0xa945018bae80df 0x268414c80e700de 0x5f430882bd0bba))) (q (q (w 0x5a421e8401081a 0x100c3fa84730372 0x41402d83f106f6 0x13940a980a1003a) (w 0x43c09080a30b1a 0x74c4b281e9045e 0x14dc22a863301be 0xa1c496891312ea)) (q (w 0x23c433f88d712de 0x26041718475173a 0x2b6c41d819d0c5e 0x205c4ac803b1306) (w 0x19fc02b834e80b7 0x7440f4406f8a6e 0x20a052c18f0b36 0x13940a98a0f188e)))) (q (q (q (w 0x71414c823d0dfe 0xa1c59e80a50372 0x20e29b867f11ae 0x4541c6806b00a1) (w 0x5435280a903b2 0x5240a283db160e 0x1c9c2e38167186e 0x1d0c29386d10f02)) (q (w 0x6f40dd87470e7a 0x152438383650b1a 0xb8c0418965099e 0x674037898101be) (w 0x25d429b8a551076 0x19fc46b896f1226 0x24f440b80ef11e2 0x24b401d898300b6))) (q (q (w 0x1743b1401592b2 0x3bc316853112ca 0x66427b843d1482 0x5bc01c883b0fea) (w 0x260c4ac88170226 0x65a01dc8f100e6 0x5f40ab81ab17d2 0x2842e985d1016e)) (q (w 0x157c02081770352 0x7b40c7859b0112 0x117422d896506be 0x1c1c23680d70372) (w 0x24f407785a308ce 0x269c41d812504de 0x1f144dc8a15141e 0xb8c66287bd0f86))))) (q (q (q (q (w 0x14744c1803b1302 0x205c4ba853700e6 0x235c00a895911e2 0x29b40e04015925a) (w 0xee1a68577069e 0x10634a802d0a6e 0x964788015004a 0x5401280730081)) (q (w 0x309200ac2b311e2 0x5446b4025886e 0x1bcc12081e8802b 0x51c09e86a30972) (w 0x59c08781150222 0x23c36986cf100e 0x1bec37f80910126 0x106143829913ba))) (q (q (w 0xd1c0ea80090421 0x1fd402082cd0c5a 0xe4124846301de 0x1b344c0868b1482) (w 0x25d448988d7063a 0x14dc2cd81b90186 0x13dc40b819d169a 0x22c132883b1306)) (q (w 0x33e201cc015093e 0x10633f80570dfa 0x7a4004885d01e1 0xe4097804101be) (w 0x2d3429b808b0186 0x25644788015093e 0x11940f740099886 0x14dc045859b0186)))) (q (q (q (w 0x127c1e340398b3e 0x2401c88f08083 0x205c4c182d9002a 0x24020883b12b2) (w 0x241cd8c99002a 0x21a400a828d002a 0x123c01981908013 0xd2200ac125029e)) (q (w 0x14fc0a681e70356 0x14f45f84033838e 0x28201cc97501ca 0x10609f813b01ea) (w 0x48405180a11531 0x2cf401b40518082 0xb342e3821712ca 0x3343268cc90d96))) (q (q (w 0x1f1450f8a730ca2 0x244c39e8a691372 0x35a01bc6410a6e 0x263202bc65b13c6) (w 0x1fd4272843d0eee 0x33cc05081a9002a 0x125449e80370072 0x29c4c0864100ae)) (q (w 0xde4b7892d0012 0x1fd4272843d1551 0x33cc05081a9002a 0x19443e18a150072) (w 0xdc1838345059a 0x15c24a893d0a6e 0x2405389810c82 0x28a00ac96f125a)))))) (q (q (q (q (q (w 0x6a40688137012e 0x2ad421a843d0fea 0x5441d88d7011a 0x14dc4968495127a) (w 0x5600480a71302 0x97201bc0510011 0xdc00a89830cfe 0x310c47880090a6e)) (q (w 0x178403c8a44802b 0xb3c04f86190ec6 0x2f5c299814305ae 0x13dc02183150a6a) (w 0x544ac40398342 0x10e24f8036802b 0xe5c0f54015802a 0xda02bc49f0886))) (q (q (w 0x5600a805b8936 0x4d45f884650185 0x2ad45e8883a80bb 0x2840d487f5087a) (w 0x29c4c088d7026e 0x14dc02e80731306 0x5428e803711e2 0x2cd43fa406f8012)) (q (w 0x2ad40f38035087a 0x4cc41d818b0b36 0x17403781250146 0x1cc24a89811306) (w 0x23c401b8537014e 0x5446b851d0012 0x235c49689590566 0x78a004c04300b6)))) (q (q (q (w 0x239a00ac04d053a 0x99441340358fb2 0x6bc46087cd134e 0x18a4479858d11c6) (w 0x189c0ca80a111d2 0x23ac470805f0942 0x1c47a8007009a 0x25e401c883c806f)) (q (w 0x25c4497893f130a 0x10e5d888548073 0x18a413280391632 0x128402681950142) (w 0xde01b805f0fc6 0xe64128bb111b1 0xd60038bc70069 0xde2508155006e))) (q (q (w 0x6e4413812b041d 0x1abc4dc8299134e 0x3bc66287c70f7a 0x3741438805008e) (w 0x23d447188c10116 0xeac003804d03c2 0x128401b85af0c52 0x99a02dc2b3008f)) (q (w 0x4f4007820f015a 0x10c09283870256 0x15c313808b009a 0x16c02484a10b5e) (w 0x16c46d8047006e 0x242508155006a 0x50408285c28013 0xbc520400f827e))))) (q (q (q (q (w 0xd6004894d1302 0xda420c87510261 0x283c1ec847d09ae 0x1f144d289b90a76) (w 0x24b44898cc50f7a 0x244a6898309de 0x26941ec89e6806f 0x170c00e86510f7a)) (q (w 0x13bc4968913026e 0x260c3208009129a 0x5fc01b88170202 0x47c585401d8a6e) (w 0x205c080801d0142 0x7629b817f006e 0x10e49e816311ad 0x25340bf8983003a))) (q (q (w 0x7649685370012 0x17a403f83170b35 0x11e33f85370a3a 0x34c1a682390655) (w 0x10d421e87f5040e 0xf644d287610a62 0x24b429b804712de 0x17a432940478cfe)) (q (w 0x11e44b786190a3a 0x1d844d489a507b2 0x1fd421e85310ec6 0xdc33f80470352) (w 0x24b429b864b033a 0x253400e883b09e2 0x269c46b40378012 0x2452023cab90fa2)))) (q (q (q (w 0x4b40f3846519be 0x25bc28e818b0186 0x13c429b804707b2 0x253408081371076) (w 0xd140b880c6808f 0x27040cf83070fea 0x14dc023809b0006 0x2aaa001c83b129a)) (q (w 0x11e320843d033e 0x1fd40d480030085 0x205c0098983008e 0x24b400e883b006e) (w 0x3a001c009129a 0x2642007c93d13a2 0x1904007801d85c2 0x3e0bf898309de))) (q (q (w 0xde4c18431102d 0x24f2021c4a70835 0x190401b8043003a 0x3c41d84f11306) (w 0x14dc00183ab0116 0x183200ec009129a 0x14dc2f48a210452 0x11bc26040378cfe)) (q (w 0x1940ac813d036e 0x19940f4801100c2 0x8a4119860d068e 0xdc0f281d50416) (w 0x129c31980c50f66 0x22c2cd80c30012 0x19fc5a685370bde 0x24f2008c01301be)))))))) (q (q (q (q (q (q (q (w 0x4c40b80110796 0x3c41d84f1003a 0x14dc00183ab0116 0x192c4788009129a) (w 0x5bc43f4003806a 0x253400188f11302 0xa9c4c6400f8012 0x190432887bd1372)) (q (w 0x14dc0bf898309de 0xc0078009129a 0x253443f88d711e2 0x3402001c0030012) (w 0x205c080811d0166 0x1f44507893d05c6 0x14dc1a28307131a 0x13bc00182cd11e2))) (q (q (w 0x24b40b18a411302 0x3e004894d1306 0x75c4b781a90431 0x333c15883d90fea) (w 0x283c007883b022e 0x1f3c3e88aed153a 0xd14183898d0fa6 0x58c29b8a411302)) (q (w 0xc16688f1050e 0x25344c184ef125a 0x205a007c8d70012 0x3c01a82e30026) (w 0x24f2007c00311e2 0x3c04580430396 0x253400182e3102e 0x235c4c180350012)))) (q (q (q (w 0xd417188170026 0x235c15988f10006 0x3e07c80208007 0x460d2852d1411) (w 0x1d0400ec00f0281 0x94c007813a8043 0x7cc25285c3006b 0x1a0406c404792b2)) (q (w 0xdfc34a85468093 0x13440f981011212 0x15e4ac88f1094a 0xc202dc25702f5) (w 0x154c4b281f1167a 0x1cf435787a30532 0x3bc05a8abd0e8e 0x1904023893d08b2))) (q (q (w 0x244a6898314da 0x6344c088d7050e 0x8cc11d8817059a 0x5ac1a682c5060a) (w 0x256434a8537069e 0x2592018c8f10006 0x20ec59e81170212 0x5fc4b780a5127a)) (q (w 0x8cc018809d00b2 0x244a6841d060a 0x634496816b11ae 0x14dc1a7834d058a) (w 0x23c400189590d2a 0xcc02d893c8063 0x23c434a803100ae 0xc4ac8009129a))))) (q (q (q (q (w 0x82001c8d70566 0x23d2010c1a90952 0x843f04031800e 0xce00388e88043) (w 0xa023c00711c5 0x189c01940578c52 0x176312894e80b7 0x17e08081c30081)) (q (w 0x209a030c00711c1 0x1a0c5924065800e 0x1ce27383e080df 0x8200ac0150005) (w 0x12a402f88050312 0x13bc001869100de 0xc4558800900a6 0x8600186b9008e))) (q (q (w 0x1e600186830e71 0x2ac4460801700dd 0x1941c484ef000e 0x11c0f180310042) (w 0xc35c800900a6 0x12a402f8802800f 0x1e41c484ef0022 0x1ae41598ab100a6)) (q (w 0x236c00a80090006 0xe400382b31192 0x2324558868311b6 0xc35c80070566) (w 0x563148046800f 0x1c33b86b91561 0xc00a8b390006 0x15c59c88e2800f)))) (q (q (q (w 0x1e0038003030a 0x1c00acbc70419 0x1c9c0d940078006 0x1d0c27384ed0f02) (w 0x163456984e30e7a 0x1f8c0f180330712 0x189c159801788b2 0x2402981630006)) (q (w 0x16c0014021800e 0x138c27780168067 0xc0f180330a9a 0x5e003800900a6) (w 0xce0018021065d 0x8600180210b79 0x13b42e387830459 0x138c56086a909ce))) (q (q (w 0xe2405c802106ca 0x1f8c00b82db0066 0x24029802f08b2 0x560018015000e) (w 0x5e299843f0a5d 0x3ac55f83391379 0xb6c3f1864109de 0x240298007005e)) (q (w 0x50408785f48043 0x13bc01588050082 0x61404581550062 0x12c4003800900a6) (w 0x834001801500c2 0x8610680210057 0x82018cb190055 0xc42778abf083e)))))) (q (q (q (q (q (w 0xbc106802b05b6 0x1e0048053000e 0xac00a8893165d 0x2f1c00180070cee) (w 0x1e15a80038006 0x232a004c2b90005 0x644ae401581fa 0x113404340219286)) (q (w 0xc611088d88057 0x2f6462e82a30df1 0x8c2b440339596 0x11e01189408073) (w 0xa029c54b11c9 0x1c46840578a42 0x28454c801a80b7 0x1060208121024e))) (q (q (w 0x7cc1a781ff01b5 0x73202fc5370d2a 0xea030c51d0116 0x6402285370d2a) (w 0xc32589f90006 0x236401688c08077 0xec00182b5005b 0x37201dc0570012)) (q (w 0xec67f4045893e 0x104401403b8006 0x83402f88c080cb 0x11d400485750cb2) (w 0xc15a80030076 0x7cc17f803480bf 0x15d2037c4a5104a 0x1a0402c4079856a)))) (q (q (q (w 0xc02388c111b6 0xfc02f80470c5e 0x2401d820d0006 0x1e43198003056a) (w 0x1cd4001803b08ea 0xdc356403b8006 0x2400388c0806f 0x1c00988da80b3)) (q (w 0x237c12d405f80b2 0x5fc03f8435104a 0x147429b88db02ea 0xc2b0803b08ea) (w 0x1c02c805f1006 0x169c01b88c080bf 0x118c02f86330116 0x543178009000e))) (q (q (w 0x72004c003000e 0x18cc46f401d80ee 0xd141838b97006f 0xec00484ef0006) (w 0x16400385370ac2 0x98419f861280bf 0x160c3be842d0842 0x79c0c585ed02ee)) (q (w 0x1c23a880300be 0x17e02c85370a3a 0x17c1718037151d 0xde00380090006) (w 0x209403b800f0101 0x10c40184310312 0xdc1d584a70116 0x158401d800909de))))) (q (q (q (q (w 0x18bc00388d9000e 0x76253801c801f 0x192007c00f00ad 0x125410488250862) (w 0x158401d800f006f 0x1c5d080070012 0x238c0b188e08013 0x9ac328400f856e)) (q (w 0x1963de873d00bf 0xc004802311b5 0x24464407f800e 0x26a402f4081800e) (w 0xec4463405f93fe 0x190402f87631a02 0x3cc004800703be 0x142b0803b00fe))) (q (q (w 0x2040ed80030102 0x84c02784128103 0x26446808ceb06d2 0x17c3a587630f9a) (w 0x116427781df0c82 0xeac5b988c901e6 0x242b0803b0102 0x1c465807f000e)) (q (w 0x49403d80ca809f 0x22644f7405f893e 0x16413d8a990faa 0x10d402f882509ee) (w 0x29641ea835f007a 0x31ac4648015035a 0x1d404585a70736 0x13c23a8085093e)))) (q (q (q (w 0x158401d8009000e 0x237441240098006 0x14dc009817f1006 0xc31d87b5141e) (w 0x43c3d8875c8027 0x129412b803509c2 0x1eb44d28013041a 0x11c446d88c70c76)) (q (w 0x18bc003800911a2 0x1c01880590006 0xc0fd820c8027 0x30d441288030092) (w 0x24319800311b6 0x22c021801d000e 0x1c46580590026 0x1b9468286ec8027))) (q (q (w 0x177c1a080d5134a 0x18ec42183890f5a 0x23444698471118e 0x1f8c00184ef000e) (w 0x2c84037403d8012 0xd40878007118e 0xf401d820d094a 0xc201ac0030026)) (q (w 0xc01a803b856a 0x20942188802806b 0xa34106403d800e 0x16400e8043007a) (w 0xec01a808b0026 0x30aa009c0570006 0xc004801300aa 0xd6004805a803b))))))) (q (q (q (q (q (q (w 0x8dc22c82bf00c9 0x13bc01a80071192 0x7432080130006 0xec009800300f2) (w 0x104009c0570006 0x67427b8c9c803b 0x741328803104a 0x1c46d849f0116)) (q (w 0xd600180130032 0x4c01a862f0109 0xdc042403b8006 0x236c01d88d9006a) (w 0xc0098019000e 0x302c2ee8a76806b 0x13dc218836f11b2 0x22644018825033a))) (q (q (w 0x14dc464801d04ca 0x30d4006849f0116 0xd42c4858b08e2 0x6446d8059066a) (w 0x1c46880030026 0xa34463400d8012 0x330c3e18a6f195e 0xb400e86411006)) (q (w 0x234400688cd0936 0x16419a800711b6 0xc00980190012 0x21bc68286ca8007) (w 0x2600180ae800f 0x83a006c0030325 0x52009c01b0456 0x190418d4015856e)))) (q (q (q (w 0x2f5200cc4ef056e 0x13bc1888029034a 0xbc02e401d805e 0xb615b893c8053) (w 0x3da01ac0030541 0xc08140378006 0xf600181be8077 0x4a2021c00307ed)) (q (w 0xc14f40498006 0x15600181c8809f 0x10aa02bc0030409 0xc21d40598006) (w 0x176001844a80b7 0x127202fc00308ed 0xc25a40658006 0x1d600181ce80df))) (q (q (w 0x89a03cc00301f5 0xc0c0407b8006 0x206001810680ff 0x325a041c00309f1) (w 0xc52440858006 0x226001814a810f 0x582025c0030095 0xc000408d8006)) (q (w 0x23e00180fe8003 0x1542005c0030015 0xc00f40978006 0x26e0018258803f) (w 0x9da04ec0030a2d 0xc127409f8006 0x29600181508143 0x432053c00319c5))))) (q (q (q (q (w 0xdc09d40038006 0x1dc02e81f90036 0x1de043892c80bb 0xa60ef80290469) (w 0x2562023c0471279 0x126c02840218042 0x77c01c802880a3 0xe600588e28053)) (q (w 0x21e15b8bc5157d 0x21e0438331102d 0x2a632c888b0575 0x1244718b891279) (w 0x25c0fa81368157 0x49403f8059011e 0x2b6024893c80ff 0x2532057c04911c5))) (q (q (w 0x12a059c8e516ee 0x26e405480b58086 0x1f02054c63b0f5a 0x4f401b803b04aa) (w 0x2424f8b4d0116 0x6945658598816f 0x200c35b844101ae 0x30fc000804b00fe)) (q (w 0x49405b8ae5118e 0x27fc50780a9104a 0x118c31d87af0f6a 0x1fe00488cf0fc6) (w 0x22c054c7c10281 0x30d446f839b093e 0x118c15b807f0b12 0x1fe68f80090156)))) (q (q (q (w 0x312a042c6e10109 0x25c009859b0852 0x2d3409381210146 0x2e624f808b016e) (w 0x14cc3b186191695 0x16406740c588fe 0x69c41d87f5024a 0x31e022892c80b3)) (q (w 0x16604781a100b1 0x31427b81731075 0x2ac04780c700b2 0x256446b831112ca) (w 0x24b2063c00900fe 0x2ac03f84630172 0x1a8c2a980848173 0x1ac4cf84410d6e))) (q (q (w 0x285c3b180ed01d2 0x69421e86ef00e2 0x10d45cd408586ca 0xdc01d81390036) (w 0xd640d4813701ca 0x91c12680bc8197 0xd5c3cb80930bca 0xe0c1db806b0d3e)) (q (w 0x2b4c30c832d091e 0x1af44ff89b90e4a 0x1d9407680e90b1a 0x2143b687630ec2) (w 0x1fd421e86ef00e2 0xd940d289750196 0x20ec004812512ca 0x31427284f709e6)))))) (q (q (q (q (q (w 0x31c40b81a50172 0x259446b83110fc6 0x2403f89590156 0x238403a80b480d7) (w 0x23c400488e9008a 0x19a022c06b0156 0xe6c05440678102 0x22c24f858908c2)) (q (w 0xec12a40718012 0x49409e8487006e 0x327427284f7104e 0x127c045806700e2) (w 0x46a033c8e708c6 0x1b8434e803302be 0x15c01e82410db6 0x1c1c0138225059a))) (q (q (w 0x110435b805b141e 0x1ebc3da804b13fe 0x2384562863b00ea 0x23b447480670d8a) (w 0x11400488e7100a 0x1ac47888c10fc6 0x26c0be40278156 0xdc02f80350592)) (q (w 0x2ca019c09d0036 0x25c00d4027804e 0x9e0058026806f 0xf6172809107fd) (w 0x9a022c0970b35 0xb7c1814027801a 0x24224896480af 0x24f415b80c880b7)))) (q (q (q (w 0xbc024802708ea 0x22202fc0270096 0x23408587af1352 0x23c4230863b172e) (w 0x1f8c01384ef11da 0x19e00486410ac2 0x19c15b801d0159 0x16e013805b00be)) (q (w 0x1b409b809703ed 0x19e045808f00f6 0x13bc5ea82a70645 0x30c24b857880d7) (w 0x68c3f0835908a6 0x209c033880500d6 0x22c22c80bb0316 0x3c47588e30b4e))) (q (q (w 0x243258027056e 0x23c400e851a801f 0x1a5c0138049001e 0x16c02f86590c96) (w 0x3c1288026801f 0x1c39d8016803b 0x1e04507836d1a12 0x177c4d48223134a)) (q (w 0x1eb43da830b0b76 0x18ec5cb88430f5e 0x1904277858b0a92 0x1e00487e3119e) (w 0x209403d80970369 0x234404585350316 0x23c320847504da 0x1c02480190012))))) (q (q (q (q (w 0x9c00e88d71182 0x834005800d001e 0x3e15b8964800f 0xe740348121006d) (w 0x7ac5a6808b016e 0x5e24d809508a2 0x24001800d001d 0x7d2001c009119e)) (q (w 0x5a007c13f0f42 0x2446f801780c2 0x2c00688f08033 0x1c24d8040803b) (w 0x1d402488c8804f 0x12c15b8017118e 0xf6c37180a6806f 0x31041b180e103fa))) (q (q (w 0x29a020c2df0a92 0x157423586dd0436 0x91c2e383630f2a 0x140c27e80410262) (w 0xcf4512832d048a 0x1c5436889b90ef2 0x21c3e387bd0f86 0xb7c03b80ad06ca)) (q (w 0x235c00b819b062a 0xdc4ba883b102e 0x1f8c0018027000e 0x9e021804b0c82) (w 0x5c4708075015d 0x1c05a80178016 0x15dc0018027003a 0x2ddc0294027800e)))) (q (q (q (w 0x340138037929a 0xadc00b804a804f 0xc00380190086 0x8ac0224017804e) (w 0x289413184e502b6 0x1ef438a89b9067a 0x66c18a80870f8e 0x12c16f883b11ae)) (q (w 0x7440b849b0aee 0x162400380510086 0x1c0b28027002e 0x251c2c68920802f) (w 0x5c01b804d1786 0x5e0038003004e 0x170c041807903e9 0x275402e4019813a))) (q (q (w 0xb341814027925a 0xb401840198032 0x20ea016c475005e 0x9cc49e8439004e) (w 0xeac024809f0512 0x9e00384750a56 0x225400c80570511 0x190449e807708b2)) (q (w 0x9c024802d04e6 0x5c23a80030a56 0xe2001c00d000e 0x1c00e803f0092) (w 0x97a001c003002e 0x19400780a30076 0x3e00483ba800f 0x1a00ac0030029))))))))) (q (q (q (q (q (w 0x5e00a894d14ba 0x4dc21a8beb0145 0x6602c808f0a72 0x872013c1250195) (w 0x9a42f385c9075a 0xcf437b879d0486 0x9c41d830f0162 0x205c16f81a50a72)) (q (w 0x1fd41ac81a90032 0x1d8c3c180250dde 0xd9400087110e46 0x24b42c68049008e) (w 0x3c05a87e3002e 0x5446b894d12ea 0x126c00340018006 0x544a680010042))) (q (q (w 0x12402340018006 0x3c2c58005000f 0x4a002c0030002 0x170c08f8097169a) (w 0x22c047806d026e 0x170c04b820e8027 0xe3c00840158246 0x13c09e401189da)) (q (w 0x216403483a900c6 0x22c2288b4d03d6 0xc4c1864b0012 0x164c060833c802f) (w 0xff439e83090e2a 0x1a9407489b5007a 0xf8c43383db0df2 0x69416f807308b2)))) (q (q (q (w 0x114c1af82148033 0x2d3404580cb06b2 0x26a404c86a88043 0xe4403e847b0e96) (w 0x9622c85490232 0x22c5a680150041 0x643fa8013102e 0x205c16f8011004a)) (q (w 0x1f8c234883b0026 0x11d400780b50a92 0x1446b89750ac2 0x4024804708b2) (w 0x275400b40118006 0x15841d58011041a 0x140008475016a 0x2edc5a587828023))) (q (q (w 0x11c22c81090552 0x3c008892d0092 0xc00288d70002 0x1600188408003) (w 0x1600280490045 0x26c12580e302f9 0x27401a80a30036 0x23c4a68983003e)) (q (w 0x1bbc3fa400f8006 0x1aa40c587630352 0xd9400782cd00aa 0x24b44b280490a36) (w 0x8340218981182e 0x25bc4c1894d0ab6 0x3e00480030002 0x307423282c50065))))) (q (q (q (q (w 0x62c05280c302fa 0x1fd427281a906b2 0x1aa43b186ef0a66 0x694024851b06ca) (w 0x2604007881705be 0x305c106892d0086 0x25bc4b2851d0ab6 0xc4a689830002)) (q (w 0xf42007c0050012 0x14cc1c1876302f2 0xb7c2728c4d077e 0x205c60e8b01034a) (w 0x62c05280a10462 0xa4234883b0116 0x146c22c88d708ea 0x17a428e800f0092))) (q (q (w 0x144c1800112de 0x1bc05f40118006 0x1d8c37787f50352 0x24b42598ad313fe) (w 0x11d4234883b12ca 0x146c22c88d70a56 0x1400780010092 0x6c2008c0110012)) (q (w 0x21642048b230116 0x17a433e83a10056 0x25644c1896f0a3a 0x12411a80010022) (w 0x24002800f08ea 0x23d2000c00d0006 0x1600180010016 0x72001c003000d)))) (w 0x1400184630046 0xd0002 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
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
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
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
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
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
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h44 h46 h58 h59 h64 h76 h80 h91 h120 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722931 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3944,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1041 u92 92),(R u101 Z1933 101),(R u120 Z2893 120)⟩,⟨⟨(R u76 Z182 76),Z4016,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u120 Z1226 120),Z2203,Z3300⟩,⟨⟨(R u76 Z498 76),Z4084,(R u76 Z498 76),(R u76 Z498 76)⟩,Z1544,Z2401,Z3570⟩,⟨⟨Z740,Z4165,Z740,Z740⟩,Z1763,(R (R Z2642 u113 113) u123 123),Z3784⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3963 u20 20),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1080 21),(R u101 Z1985 101),(R u57 Z2928 57)⟩,⟨⟨Z289,(R Z4033 u20 20),Z289,Z289⟩,(R (R Z1335 u89 89) u92 92),(R u76 Z2259 76),Z3322⟩,⟨⟨(R u76 Z542 76),Z4104,(R u76 Z542 76),(R u76 Z542 76)⟩,Z1583,Z2426,Z3652⟩,⟨Z787,Z1808,(R u120 Z2680 120),Z3830⟩⟩,⟨⟨⟨Z88,(R Z3981 u20 20),Z88,Z88⟩,Z1129,Z2042,(R u57 Z3106 57)⟩,⟨⟨Z383,(R Z4050 u91 91),Z383,Z383⟩,(R u21 Z1452 21),(R (R Z2325 u105 105) u125 125),Z3415⟩,⟨⟨(R (R (R u76 Z617 76) u80 80) u92 92),Z4123,(R (R (R u76 Z617 76) u80 80) u92 92),(R (R (R u76 Z617 76) u80 80) u92 92)⟩,Z1641,(R Z2484 u80 80),Z3710⟩,⟨Z920,Z1849,(R u101 (R u85 Z2736 85) 101),Z3875⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3997,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1180,(R u57 Z2080 57),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u65 Z443 65),Z4067,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1518,Z2380,Z3495⟩,⟨⟨Z674,Z4142,Z674,Z674⟩,Z1723,Z2594,Z3758⟩,⟨Z968,(R u101 Z1891 101),Z2824,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3949,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1061 85),(R u101 Z1937 101),(R u120 Z2904 120)⟩,⟨⟨Z186,(R Z4020 u20 20),Z186,Z186⟩,(R u57 Z1248 57),(R (R Z2219 u105 105) u123 123),(R u120 Z3304 120)⟩,⟨⟨Z502,Z4088,Z502,Z502⟩,Z1554,Z2411,Z3582⟩,⟨Z765,Z1773,Z2647,Z3791⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3967,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1086 21),(R u101 Z1995 101),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z308,Z4037,Z308,Z308⟩,(R u28 Z1349 28),(R u76 Z2265 76),Z3331⟩,⟨⟨Z551,Z4108,Z551,Z551⟩,Z1595,Z2434,Z3658⟩,⟨(R Z798 u12 12),Z1817,(R u120 Z2684 120),Z3840⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3985 u91 91),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u21 Z1142 21),Z2048,(R u57 Z3118 57)⟩,⟨⟨(R Z401 u80 80),(R Z4054 u91 91),(R Z401 u80 80),(R Z401 u80 80)⟩,(R u85 Z1487 85),Z2361,Z3449⟩,⟨⟨Z622,Z4127,Z622,Z622⟩,(R (R Z1655 u80 80) u92 92),(R u57 Z2490 57),Z3716⟩,⟨Z924,Z1859,Z2771,Z3880⟩⟩,⟨⟨⟨Z141,Z4002,Z141,Z141⟩,(R (R Z1205 u20 20) u56 56),(R (R Z2141 u44 44) u58 58),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z466,Z4071,Z466,Z466⟩,Z1527,Z2385,Z3505⟩,⟨⟨(R Z695 u46 46),Z4147,(R Z695 u46 46),(R Z695 u46 46)⟩,Z1728,Z2604,Z3762⟩,⟨(R Z988 u91 91),(R u101 Z1896 101),(R u120 Z2837 120),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3953,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1066 85),(R u101 Z1941 101),(R u120 Z2909 120)⟩,⟨⟨Z261,(R Z4024 u20 20),Z261,Z261⟩,Z1294,Z2250,(R u120 Z3308 120)⟩,⟨⟨Z524,Z4094,Z524,Z524⟩,Z1560,Z2415,Z3615⟩,⟨(R Z772 u80 80),Z1785,Z2661,Z3816⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3971,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1106 85),(R u101 Z1999 101),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z334,Z4041,Z334,Z334⟩,(R Z1367 u59 59),(R u76 Z2269 76),Z3341⟩,⟨⟨(R u76 Z595 76),Z4113,(R u76 Z595 76),(R u76 Z595 76)⟩,(R Z1604 u91 91),(R (R Z2457 u44 44) u46 46),Z3666⟩,⟨(R u21 (R u1 Z847 1) 21),Z1824,(R u120 Z2691 120),Z3860⟩⟩,⟨⟨⟨Z113,Z3989,Z113,Z113⟩,(R u85 Z1157 85),(R u120 Z2054 120),(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨⟨(R Z405 u80 80),(R Z4058 u91 91),(R Z405 u80 80),(R Z405 u80 80)⟩,Z1504,Z2368,Z3458⟩,⟨⟨Z647,Z4132,Z647,Z647⟩,Z1659,Z2547,Z3722⟩,⟨Z929,Z1867,(R u120 Z2791 120),Z3885⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4006,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u120 Z1217 120),(R u122 Z2162 122),Z3291⟩,⟨⟨Z479,Z4076,Z479,Z479⟩,Z1533,Z2389,Z3522⟩,⟨⟨Z717,Z4152,Z717,Z717⟩,Z1749,(R Z2616 u59 59),Z3773⟩,⟨Z1027,Z1905,(R u120 Z2841 120),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3959,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1076,(R u37 Z1970 37),(R u57 Z2924 57)⟩,⟨⟨Z285,(R Z4028 u20 20),Z285,Z285⟩,(R Z1313 u58 58),Z2255,Z3317⟩,⟨⟨Z532,Z4100,Z532,Z532⟩,Z1569,Z2420,Z3632⟩,⟨Z779,Z1797,Z2675,Z3822⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3976,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1110 85),Z2022,Z3052⟩,⟨⟨(R Z352 u69 69),Z4045,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u28 Z1407 28),(R Z2299 u46 46),Z3380⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4117,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,(R u28 Z1612 28),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3689⟩,⟨Z883,(R Z1842 u44 44),(R u37 (R u21 Z2710 21) 37),Z3866⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3993,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1168 85),(R u57 Z2067 57),Z3211⟩,⟨⟨(R u1 Z414 1),(R Z4063 u91 91),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1512,Z2373,Z3470⟩,⟨⟨(R Z665 u69 69),Z4138,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u37 (R u1 Z1678 1) 37),(R Z2563 u58 58),Z3737⟩,⟨Z954,(R u37 Z1873 37),(R u120 Z2795 120),Z3899⟩⟩,⟨⟨⟨Z177,Z4012,Z177,Z177⟩,Z1222,(R (R Z2193 u44 44) u59 59),Z3296⟩,⟨⟨(R u76 Z489 76),Z4080,(R u76 Z489 76),(R u76 Z489 76)⟩,Z1540,Z2394,Z3560⟩,⟨⟨Z724,Z4158,Z724,Z724⟩,Z1754,Z2627,Z3778⟩,⟨(R Z1037 u92 92),(R u37 Z1912 37),(R u120 Z2886 120),Z3917⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3945 u91 91),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1049 21),(R u101 Z1934 101),(R u120 Z2895 120)⟩,⟨⟨Z183,(R Z4017 u20 20),Z183,Z183⟩,(R u120 Z1227 120),Z2214,(R u120 Z3301 120)⟩,⟨⟨(R u76 Z499 76),Z4085,(R u76 Z499 76),(R u76 Z499 76)⟩,Z1545,Z2402,Z3575⟩,⟨⟨Z747,Z4166,Z747,Z747⟩,Z1765,(R Z2643 u113 113),Z3786⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3964,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1081 21),(R u101 Z1986 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R Z296 u69 69),(R Z4034 u91 91),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u28 Z1344 28),Z2260,Z3325⟩,⟨⟨(R u76 Z543 76),Z4105,(R u76 Z543 76),(R u76 Z543 76)⟩,Z1587,Z2427,Z3653⟩,⟨Z792,Z1811,Z2681,Z3833⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3982 u20 20),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1130 21),(R u120 Z2043 120),(R u57 Z3111 57)⟩,⟨⟨Z385,(R Z4051 u91 91),Z385,Z385⟩,Z1470,Z2356,Z3424⟩,⟨⟨Z618,Z4124,Z618,Z618⟩,Z1647,(R Z2485 u80 80),Z3712⟩,⟨Z921,Z1853,(R u101 (R u85 Z2742 85) 101),Z3876⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3998,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1182,Z2117,(R Z3237 u59 59)⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4068,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,Z1519,Z2381,Z3496⟩,⟨⟨Z677,Z4143,Z677,Z677⟩,Z1724,Z2598,Z3759⟩,⟨Z969,(R u101 Z1892 101),Z2826,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3950,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1062 85),(R u101 Z1938 101),(R u120 Z2906 120)⟩,⟨⟨(R u76 Z187 76),(R Z4021 u20 20),(R u76 Z187 76),(R u76 Z187 76)⟩,(R u57 Z1251 57),(R (R Z2220 u105 105) u123 123),(R u120 Z3305 120)⟩,⟨⟨Z503,Z4089,Z503,Z503⟩,Z1557,Z2412,Z3591⟩,⟨Z767,Z1774,Z2649,Z3792⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3968,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1103 85),(R u101 Z1996 101),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z309,Z4038,Z309,Z309⟩,Z1353,Z2266,Z3333⟩,⟨⟨Z556,Z4109,Z556,Z556⟩,Z1599,Z2435,Z3661⟩,⟨Z830,Z1818,(R u120 Z2685 120),Z3854⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3986 u91 91),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 Z1144 21),(R u120 Z2049 120),Z3158⟩,⟨⟨Z402,(R Z4055 u91 91),Z402,Z402⟩,(R (R Z1496 u89 89) u125 125),Z2362,Z3451⟩,⟨⟨(R Z643 u5 5),Z4128,(R Z643 u5 5),(R Z643 u5 5)⟩,(R Z1656 u80 80),Z2511,Z3718⟩,⟨Z925,Z1864,(R Z2776 u56 56),Z3881⟩⟩,⟨⟨⟨Z148,Z4003,Z148,Z148⟩,Z1213,(R (R Z2142 u46 46) u58 58),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z469,Z4072,Z469,Z469⟩,Z1529,Z2386,Z3517⟩,⟨⟨(R Z696 u46 46),Z4148,(R Z696 u46 46),(R Z696 u46 46)⟩,Z1729,Z2607,Z3763⟩,⟨Z1016,(R u101 Z1898 101),(R u120 Z2838 120),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3954,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1068 85),(R u37 Z1959 37),(R u120 Z2910 120)⟩,⟨⟨Z262,(R Z4025 u20 20),Z262,Z262⟩,(R u28 Z1299 28),Z2251,Z3309⟩,⟨⟨Z528,Z4097,Z528,Z528⟩,Z1562,Z2416,Z3618⟩,⟨(R Z773 u80 80),Z1787,(R (R Z2669 u20 20) u56 56),Z3817⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3972,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1107 85),(R u101 Z2000 101),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z335,Z4042,Z335,Z335⟩,(R u28 Z1395 28),Z2270,Z3349⟩,⟨⟨(R u76 Z600 76),Z4114,(R u76 Z600 76),(R u76 Z600 76)⟩,(R Z1605 u91 91),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3668⟩,⟨(R u21 (R u1 Z849 1) 21),Z1830,(R u120 Z2692 120),Z3861⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3990,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1159 85),(R u120 Z2056 120),(R (R Z3183 u46 46) u58 58)⟩,⟨⟨Z406,(R Z4059 u91 91),Z406,Z406⟩,Z1507,Z2369,Z3460⟩,⟨⟨Z648,Z4133,Z648,Z648⟩,(R u37 (R u1 Z1666 1) 37),Z2548,Z3724⟩,⟨Z932,Z1868,(R u120 Z2792 120),Z3886⟩⟩,⟨⟨⟨Z174,Z4007,Z174,Z174⟩,(R u120 Z1218 120),(R Z2165 u105 105),(R u120 Z3292 120)⟩,⟨⟨(R Z480 u12 12),Z4077,(R Z480 u12 12),(R Z480 u12 12)⟩,Z1537,Z2390,Z3524⟩,⟨⟨(R Z718 u80 80),Z4153,(R Z718 u80 80),(R Z718 u80 80)⟩,Z1750,(R Z2618 u59 59),Z3774⟩,⟨Z1031,(R u37 Z1906 37),Z2849,Z3913⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3960,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1077 21),(R u37 Z1971 37),(R u57 Z2925 57)⟩,⟨⟨Z286,(R Z4029 u20 20),Z286,Z286⟩,Z1331,(R u76 Z2256 76),Z3318⟩,⟨⟨(R Z533 u12 12),Z4101,(R Z533 u12 12),(R Z533 u12 12)⟩,Z1571,Z2421,Z3635⟩,⟨Z780,Z1799,Z2676,Z3823⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3978,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1111 85),Z2026,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z353,Z4047,Z353,Z353⟩,(R u28 (R (R Z1415 u12 12) u20 20) 28),(R u101 Z2304 101),Z3385⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u92 92),Z4119,(R (R (R u76 Z614 76) u80 80) u92 92),(R (R (R u76 Z614 76) u80 80) u92 92)⟩,(R u28 Z1618 28),Z2472,Z3694⟩,⟨Z901,(R Z1843 u44 44),(R u37 (R u21 Z2716 21) 37),Z3868⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3994,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1169 85),(R u57 Z2070 57),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u1 Z417 1),(R Z4064 u91 91),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1513,Z2376,Z3488⟩,⟨⟨(R Z669 u69 69),Z4139,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u101 (R u65 Z1692 65) 101),(R Z2565 u58 58),Z3739⟩,⟨Z955,(R u37 (R Z1888 u5 5) 37),Z2804,(R Z3900 u20 20)⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4013,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u120 Z1223 120),(R (R Z2194 u44 44) u59 59),Z3297⟩,⟨⟨Z491,Z4081,Z491,Z491⟩,Z1541,Z2395,Z3563⟩,⟨⟨Z727,Z4159,Z727,Z727⟩,Z1756,Z2630,Z3780⟩,⟨Z1038,(R u37 Z1915 37),(R u120 Z2888 120),Z3940⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3946,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1935 101),(R u120 Z2901 120)⟩,⟨⟨(R u76 Z184 76),(R (R Z4018 u20 20) u91 91),(R u76 Z184 76),(R u76 Z184 76)⟩,(R u120 Z1228 120),(R (R Z2217 u105 105) u123 123),Z3302⟩,⟨⟨(R u76 Z500 76),Z4086,(R u76 Z500 76),(R u76 Z500 76)⟩,Z1551,Z2406,Z3578⟩,⟨⟨Z748,Z4167,Z748,Z748⟩,Z1770,(R (R Z2644 u113 113) u123 123),Z3787⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3965 u91 91),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1083 21),(R u101 Z1987 101),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨(R Z297 u69 69),Z4035,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u28 Z1346 28),(R u76 Z2262 76),Z3327⟩,⟨⟨(R u76 Z545 76),Z4106,(R u76 Z545 76),(R u76 Z545 76)⟩,Z1588,Z2429,Z3654⟩,⟨Z793,Z1813,Z2682,Z3835⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3983,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1131 21),(R u120 Z2045 120),(R u57 Z3112 57)⟩,⟨⟨Z386,(R Z4052 u91 91),Z386,Z386⟩,(R u85 Z1475 85),Z2358,Z3445⟩,⟨⟨Z619,Z4125,Z619,Z619⟩,(R (R Z1653 u80 80) u92 92),(R Z2486 u80 80),Z3713⟩,⟨Z922,Z1854,Z2753,Z3878⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4000,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1190,(R (R (R Z2138 u44 44) u46 46) u58 58),Z3257⟩,⟨⟨Z459,Z4069,Z459,Z459⟩,Z1520,Z2382,Z3500⟩,⟨⟨Z683,Z4145,Z683,Z683⟩,Z1726,Z2600,Z3760⟩,⟨Z972,(R u101 Z1894 101),(R Z2829 u56 56),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3951,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1064 85),(R u101 Z1939 101),(R u120 Z2907 120)⟩,⟨⟨Z190,(R Z4022 u20 20),Z190,Z190⟩,Z1256,(R Z2221 u123 123),Z3306⟩,⟨⟨Z510,Z4090,Z510,Z510⟩,Z1558,Z2413,Z3598⟩,⟨Z768,Z1775,Z2650,Z3797⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3969,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1104 85),(R u101 Z1997 101),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨(R Z323 u5 5),Z4039,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1355,(R u76 Z2267 76),Z3337⟩,⟨⟨(R Z564 u91 91),Z4111,(R Z564 u91 91),(R Z564 u91 91)⟩,(R Z1600 u91 91),Z2444,Z3663⟩,⟨(R u21 (R u1 Z836 1) 21),Z1819,(R u120 Z2686 120),Z3858⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3987,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1145 21),(R u120 Z2051 120),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨(R Z403 u80 80),(R Z4056 u91 91),(R Z403 u80 80),(R Z403 u80 80)⟩,Z1500,Z2365,Z3454⟩,⟨⟨(R Z644 u5 5),Z4130,(R Z644 u5 5),(R Z644 u5 5)⟩,(R (R Z1657 u80 80) u92 92),Z2541,Z3719⟩,⟨Z926,Z1865,(R Z2777 u56 56),Z3882⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4004,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,(R u120 Z1215 120),(R (R (R Z2143 u44 44) u46 46) u58 58),(R Z3261 u125 125)⟩,⟨⟨Z477,Z4073,Z477,Z477⟩,Z1530,Z2387,Z3519⟩,⟨⟨(R Z697 u46 46),Z4149,(R Z697 u46 46),(R Z697 u46 46)⟩,Z1732,Z2613,Z3764⟩,⟨Z1021,(R u101 Z1901 101),(R u120 Z2839 120),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3956,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1073 85),(R u37 Z1961 37),(R u120 Z2911 120)⟩,⟨⟨(R Z270 u5 5),(R Z4026 u20 20),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u28 Z1300 28),(R u76 Z2253 76),(R u120 Z3310 120)⟩,⟨⟨Z529,Z4098,Z529,Z529⟩,Z1563,Z2417,Z3619⟩,⟨(R Z775 u80 80),Z1788,(R (R Z2673 u20 20) u56 56),Z3820⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3973,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1108 85),Z2011,(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z343,Z4043,Z343,Z343⟩,(R u28 Z1398 28),Z2276,Z3352⟩,⟨⟨(R u76 Z606 76),Z4115,(R u76 Z606 76),(R u76 Z606 76)⟩,Z1606,(R (R Z2459 u46 46) u64 64),Z3670⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1839 u44 44),Z2693,Z3863⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3991,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1166 85),(R u120 Z2057 120),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨(R u1 Z408 1),(R Z4060 u91 91),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1510,Z2370,Z3463⟩,⟨⟨Z650,Z4134,Z650,Z650⟩,(R u37 (R u1 Z1672 1) 37),Z2553,Z3733⟩,⟨Z934,Z1869,(R u120 Z2793 120),Z3896⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4008,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1219,Z2170,Z3294⟩,⟨⟨(R u76 Z486 76),Z4078,(R u76 Z486 76),(R u76 Z486 76)⟩,Z1538,Z2391,Z3525⟩,⟨⟨(R Z720 u80 80),Z4156,(R Z720 u80 80),(R Z720 u80 80)⟩,Z1752,(R Z2619 u59 59),Z3775⟩,⟨Z1034,(R u37 Z1908 37),Z2850,Z3915⟩⟩⟩,⟨⟨⟨⟨Z35,Z3961,Z35,Z35⟩,(R u21 Z1078 21),(R u37 Z1972 37),(R u57 Z2926 57)⟩,⟨⟨Z287,(R Z4031 u20 20),Z287,Z287⟩,(R u122 Z1333 122),Z2257,Z3319⟩,⟨⟨(R Z536 u12 12),Z4102,(R Z536 u12 12),(R Z536 u12 12)⟩,Z1572,Z2424,Z3644⟩,⟨Z781,Z1800,(R u120 Z2678 120),Z3824⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3979,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1112 85),Z2029,(R u122 Z3090 122)⟩,⟨⟨Z377,Z4048,Z377,Z377⟩,Z1447,(R u101 Z2311 101),Z3399⟩,⟨⟨(R (R u76 Z615 76) u92 92),Z4121,(R (R u76 Z615 76) u92 92),(R (R u76 Z615 76) u92 92)⟩,(R Z1630 u64 64),Z2475,Z3707⟩,⟨Z903,(R Z1844 u44 44),(R u37 (R u21 Z2719 21) 37),Z3873⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3995,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1170 85),(R u57 Z2074 57),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u65 Z434 65),Z4065,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1515,Z2378,Z3489⟩,⟨⟨Z671,Z4140,Z671,Z671⟩,(R u101 (R u65 Z1698 65) 101),(R Z2567 u58 58),Z3752⟩,⟨Z956,(R u101 Z1889 101),Z2806,Z3901⟩⟩,⟨⟨⟨Z179,Z4014,Z179,Z179⟩,(R u120 Z1224 120),(R (R Z2195 u44 44) u59 59),(R u120 Z3298 120)⟩,⟨⟨(R u76 Z496 76),Z4082,(R u76 Z496 76),(R u76 Z496 76)⟩,Z1542,Z2398,Z3566⟩,⟨⟨Z736,Z4160,Z736,Z736⟩,Z1760,Z2639,Z3782⟩,⟨(R Z1039 u92 92),(R Z1931 u46 46),(R u120 Z2891 120),Z3942⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3948,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1060 85),(R u101 Z1936 101),(R u120 Z2902 120)⟩,⟨⟨(R u76 Z185 76),(R Z4019 u20 20),(R u76 Z185 76),(R u76 Z185 76)⟩,(R u57 Z1239 57),(R Z2218 u105 105),Z3303⟩,⟨⟨(R u76 Z501 76),Z4087,(R u76 Z501 76),(R u76 Z501 76)⟩,Z1553,Z2409,Z3579⟩,⟨Z749,Z1771,(R (R Z2646 u113 113) u123 123),Z3789⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3966,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1085 21),(R u101 Z1988 101),(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨(R Z298 u69 69),Z4036,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u28 Z1347 28),(R u76 Z2264 76),Z3328⟩,⟨⟨(R u76 Z547 76),Z4107,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1589,Z2432,Z3656⟩,⟨Z797,Z1814,Z2683,Z3837⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3984,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1133 21),(R u120 Z2047 120),(R u57 Z3117 57)⟩,⟨⟨(R Z400 u80 80),(R Z4053 u91 91),(R Z400 u80 80),(R Z400 u80 80)⟩,(R u85 Z1481 85),Z2359,Z3446⟩,⟨⟨Z621,Z4126,Z621,Z621⟩,(R Z1654 u92 92),(R Z2487 u80 80),Z3715⟩,⟨Z923,Z1857,Z2770,Z3879⟩⟩,⟨⟨⟨Z139,Z4001,Z139,Z139⟩,Z1196,(R (R (R Z2140 u44 44) u46 46) u58 58),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z465,Z4070,Z465,Z465⟩,Z1521,Z2383,Z3501⟩,⟨⟨(R Z694 u46 46),Z4146,(R Z694 u46 46),(R Z694 u46 46)⟩,Z1727,Z2601,Z3761⟩,⟨(R Z983 u91 91),(R u101 Z1895 101),(R Z2830 u56 56),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3952,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1065 85),(R u101 Z1940 101),(R u120 Z2908 120)⟩,⟨⟨Z258,(R Z4023 u20 20),Z258,Z258⟩,Z1288,(R (R Z2222 u105 105) u123 123),(R u120 Z3307 120)⟩,⟨⟨Z512,Z4092,Z512,Z512⟩,Z1559,Z2414,Z3613⟩,⟨(R Z771 u80 80),Z1782,Z2655,Z3810⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3970,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1105 85),(R u101 Z1998 101),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z331,Z4040,Z331,Z331⟩,Z1358,(R u76 Z2268 76),Z3339⟩,⟨⟨(R u76 Z593 76),Z4112,(R u76 Z593 76),(R u76 Z593 76)⟩,(R Z1602 u91 91),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3665⟩,⟨(R u21 (R u1 Z842 1) 21),Z1821,(R u120 Z2690 120),Z3859⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3988,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1156 85),(R u120 Z2053 120),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R Z404 u80 80),(R Z4057 u91 91),(R Z404 u80 80),(R Z404 u80 80)⟩,Z1501,Z2366,Z3456⟩,⟨⟨Z645,Z4131,Z645,Z645⟩,(R (R Z1658 u80 80) u92 92),Z2545,Z3721⟩,⟨Z927,Z1866,(R u120 Z2790 120),Z3883⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4005,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,Z1216,Z2161,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z478,Z4074,Z478,Z478⟩,Z1532,Z2388,Z3521⟩,⟨⟨Z714,Z4151,Z714,Z714⟩,Z1735,(R Z2615 u59 59),Z3769⟩,⟨Z1025,(R u101 (R Z1904 u69 69) 101),(R u120 Z2840 120),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3958,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1969 37),(R u57 Z2923 57)⟩,⟨⟨Z284,(R Z4027 u20 20),Z284,Z284⟩,Z1305,Z2254,Z3313⟩,⟨⟨Z531,Z4099,Z531,Z531⟩,Z1566,Z2418,Z3620⟩,⟨Z776,Z1796,(R u120 Z2674 120),Z3821⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3974,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1109 85),Z2016,(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨(R Z349 u69 69),Z4044,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u28 Z1401 28),(R u37 Z2290 37),Z3372⟩,⟨⟨(R (R (R u76 Z612 76) u80 80) u92 92),Z4116,(R (R (R u76 Z612 76) u80 80) u92 92),(R (R (R u76 Z612 76) u80 80) u92 92)⟩,Z1609,(R (R Z2460 u44 44) u64 64),Z3672⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1840 u44 44),Z2700,Z3864⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3992,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1167 85),Z2059,(R Z3208 u125 125)⟩,⟨⟨(R u1 Z411 1),(R Z4062 u91 91),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1511,Z2372,Z3467⟩,⟨⟨Z656,Z4136,Z656,Z656⟩,(R u37 (R u1 Z1677 1) 37),(R Z2562 u58 58),Z3735⟩,⟨Z936,Z1870,(R u120 Z2794 120),Z3897⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4011,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u120 Z1221 120),(R (R Z2191 u44 44) u59 59),(R u120 Z3295 120)⟩,⟨⟨(R u76 Z488 76),Z4079,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1539,Z2392,Z3550⟩,⟨⟨(R Z723 u80 80),Z4157,(R Z723 u80 80),(R Z723 u80 80)⟩,Z1753,Z2626,Z3776⟩,⟨(R Z1036 u92 92),(R u37 Z1911 37),Z2858,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3962,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1079 21),(R u37 Z1974 37),(R u57 Z2927 57)⟩,⟨⟨Z288,(R Z4032 u20 20),Z288,Z288⟩,(R u122 Z1334 122),(R u76 Z2258 76),Z3321⟩,⟨⟨(R u76 Z539 76),Z4103,(R u76 Z539 76),(R u76 Z539 76)⟩,Z1582,Z2425,Z3645⟩,⟨Z786,Z1801,(R u120 Z2679 120),Z3825⟩⟩,⟨⟨⟨Z87,Z3980,Z87,Z87⟩,Z1128,(R Z2034 u56 56),(R (R Z3103 u92 92) u123 123)⟩,⟨⟨Z378,Z4049,Z378,Z378⟩,(R u21 Z1449 21),(R u101 Z2317 101),Z3412⟩,⟨⟨(R (R (R u76 Z616 76) u80 80) u92 92),Z4122,(R (R (R u76 Z616 76) u80 80) u92 92),(R (R (R u76 Z616 76) u80 80) u92 92)⟩,Z1636,Z2482,Z3708⟩,⟨(R Z904 u20 20),Z1848,(R u37 (R u21 Z2720 21) 37),Z3874⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3996,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1171 85),(R u57 Z2076 57),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u65 Z437 65),Z4066,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1516,Z2379,Z3491⟩,⟨⟨Z672,Z4141,Z672,Z672⟩,Z1712,(R Z2590 u113 113),Z3756⟩,⟨(R Z957 u20 20),(R u101 Z1890 101),Z2823,(R Z3902 u91 91)⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4015,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1225,Z2201,(R u120 Z3299 120)⟩,⟨⟨(R u76 Z497 76),Z4083,(R u76 Z497 76),(R u76 Z497 76)⟩,Z1543,Z2399,Z3569⟩,⟨⟨Z737,Z4161,Z737,Z737⟩,Z1761,(R (R Z2641 u113 113) u123 123),Z3783⟩,⟨(R Z1040 u92 92),(R u101 Z1932 101),(R u120 Z2892 120),(R Z3943 u20 20)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
