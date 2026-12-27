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
private def s2722931 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 125354929586206) (lf 286727) (lf 286727)) (lf 35737416605713) (lf 186922681647172) (lf 8523833435)) (node (node (lf 25840603766799) (lf 13087703092) (lf 25840603766799) (lf 25840603766799)) (lf 68723570810925) (lf 53332690001951) (lf 3522833)) (node (node (lf 50029859676187) (lf 17047249022) (lf 50029859676187) (lf 50029859676187)) (lf 125908377215173) (lf 127558852591782) (lf 3424597)) (node (node (lf 8412490009117514285188) (lf 139654620758136) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 7315529805) (lf 62129856897103) (lf 3391869))) (node (node (node (lf 4630683653) (lf 548899) (lf 4630683653) (lf 4630683653)) (lf 132503030800529) (lf 122610110881943) (lf 141304358887647)) (node (node (lf 10403111059) (lf 13422362678) (lf 10403111059) (lf 10403111059)) (lf 35738356244535) (lf 123710025162911) (lf 3227943)) (node (node (lf 12684861595) (lf 14227955796) (lf 12684861595) (lf 12684861595)) (lf 118211393167559) (lf 136904835916005) (lf 3408225)) (node (lf 1044931881915941000) (lf 6375989319) (lf 9372026984762365821102) (lf 10939924496))) (node (node (node (lf 4764917767) (lf 876579) (lf 4764917767) (lf 4764917767)) (lf 12685058197) (lf 14564384969) (lf 141304358772929)) (node (node (lf 14295670933) (lf 117660629778496) (lf 14295670933) (lf 14295670933)) (lf 140200551768223) (lf 193520556818512) (lf 3506487)) (node (node (lf 1302673) (lf 126458870415456) (lf 1302673) (lf 1302673)) (lf 57729796874309) (lf 132506789159081) (lf 3424615)) (node (lf 7315267629) (lf 53331750412361) (lf 9445818464107210014928) (lf 139647641436176))) (node (node (node (lf 13490004103) (lf 1597608) (lf 13490004103) (lf 13490004103)) (lf 94905178124558541550665754) (lf 139103322218715) (lf 3227907)) (node (node (lf 14429642887) (lf 15033172035) (lf 14429642887) (lf 14429642887)) (lf 581699) (lf 13134568224772871192612) (lf 3375433)) (node (node (lf 1351843) (lf 131956831289446) (lf 1351843) (lf 1351843)) (lf 8560262142083443769480) (lf 68727060930605) (lf 3457393)) (node (lf 7449485359) (lf 132505178579145) (lf 2039989) (lf 131951865233436)))) (node (node (node (node (lf 1335429) (lf 131951999451166) (lf 1335429) (lf 1335429)) (lf 106114751783081) (lf 186922681532436) (lf 208915598884972)) (node (node (lf 927837191354318991) (lf 123157382692916) (lf 927837191354318991) (lf 927837191354318991)) (lf 106115557187765) (lf 69825364451415) (lf 3244315)) (node (node (lf 120407194837147) (lf 125357748158536) (lf 120407194837147) (lf 120407194837147)) (lf 8412670172895966150788) (lf 66527500755045) (lf 3359063)) (node (lf 56628540137479) (lf 12249124497688531337228) (lf 69826438291535) (lf 3506557))) (node (node (node (lf 13221568645) (lf 13422362659) (lf 13221568645) (lf 13221568645)) (lf 3959873587) (lf 122060287959190) (lf 140754602934462)) (node (node (lf 46731190509587) (lf 15301640246) (lf 46731190509587) (lf 46731190509587)) (lf 69823350956087) (lf 140202699612319) (lf 3244331)) (node (node (lf 52231030431771) (lf 138552693194836) (lf 52231030431771) (lf 52231030431771)) (lf 127007083520135) (lf 132506789404873) (lf 3514795)) (node (lf 1417379) (lf 7449731087) (lf 62129856946257) (lf 105562780467216))) (node (node (node (lf 13355786375) (lf 16107044899) (lf 13355786375) (lf 13355786375)) (lf 4228309015) (lf 16711885013) (lf 141304224686305)) (node (node (lf 47830836371475) (lf 12885778496) (lf 47830836371475) (lf 47830836371475)) (lf 35738356260913) (lf 9445746397716005191888) (lf 3326269)) (node (node (lf 1581213) (lf 136354475212896) (lf 1581213) (lf 1581213)) (lf 12101532530700077023240) (lf 1925227) (lf 3260777)) (node (lf 7315365933) (lf 62128917192781) (lf 9445818464106941382832) (lf 11275567132))) (node (node (node (lf 110512261111941) (lf 15033761888) (lf 110512261111941) (lf 110512261111941)) (lf 104466222637210) (lf 121510330736797) (lf 3350935)) (node (node (lf 10134659209) (lf 15435874371) (lf 10134659209) (lf 10134659209)) (lf 1630403) (lf 61029942616135) (lf 3490121)) (node (node (lf 55528894275589) (lf 16107044971) (lf 55528894275589) (lf 55528894275589)) (lf 1695949) (lf 110016824881924623630434348) (lf 3506547)) (node (lf 7449468943) (lf 132506252353737) (lf 1876181) (lf 10603487262)))) (node (node (node (node (lf 1597575) (lf 1376291) (lf 1597575) (lf 1597575)) (lf 132503030849681) (lf 990910679573102740) (lf 208915598770236)) (node (node (lf 14027202705) (lf 15772057652) (lf 14027202705) (lf 14027202705)) (lf 106115557138589) (lf 52232641437727) (lf 3490077)) (node (node (lf 981886983952629915) (lf 131954818023496) (lf 981886983952629915) (lf 981886983952629915)) (lf 56630687899719) (lf 66527500755017) (lf 3490135)) (node (lf 127004935774343) (lf 14027432077) (lf 110621361578709332567638062) (lf 3408255))) (node (node (node (lf 7231862348606289805445) (lf 14362001443) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 33538661834773) (lf 123709622509781) (lf 141304359002353)) (node (node (lf 46732801122309) (lf 16107044918) (lf 46732801122309) (lf 46732801122309)) (lf 69823216705567) (lf 9371954918371161194702) (lf 3309873)) (node (node (lf 10671579287) (lf 126458199326806) (lf 10671579287) (lf 10671579287)) (lf 127008023044231) (lf 128108608430249) (lf 3375461)) (node (lf 1925295) (lf 16040730831) (lf 62129722695761) (lf 116557896908816))) (node (node (node (lf 13355901063) (lf 16912449571) (lf 13355901063) (lf 13355901063)) (lf 11437260579116744491030) (lf 16711885001) (lf 141303956119745)) (node (node (lf 47832447049751) (lf 138551351017536) (lf 47832447049751) (lf 47832447049751)) (lf 12953575601) (lf 59930162520133) (lf 3522881)) (node (node (lf 1843345) (lf 15301697636) (lf 1843345) (lf 1843345)) (lf 110514274869385) (lf 1007723) (lf 3244399)) (node (lf 12684992677) (lf 62127843385361) (lf 1007667) (lf 10469531676))) (node (node (node (lf 13490266249) (lf 1925288) (lf 13490266249) (lf 13490266249)) (lf 68723570860085) (lf 9298154428528259072156) (lf 3514795)) (node (node (lf 1220745) (lf 1925315) (lf 1220745) (lf 1220745)) (lf 55531042054213) (lf 13208337187768711561254) (lf 3260747)) (node (node (lf 95119098552453) (lf 16912449643) (lf 95119098552453) (lf 95119098552453)) (lf 1695939) (lf 139104396091597) (lf 3424633)) (node (lf 11745419407) (lf 8855378520966094717072) (lf 2039929) (lf 10603642910)))) (node (node (node (node (lf 1089541) (lf 442403) (lf 1089541) (lf 1089541)) (lf 132504104607917) (lf 1540278906820018198) (lf 1720444884832075838)) (node (node (lf 1812111379) (lf 139650057355316) (lf 1812111379) (lf 1812111379)) (lf 139100905971869) (lf 123710025195735) (lf 3195173)) (node (node (lf 1279055281468424212) (lf 117661971955796) (lf 1279055281468424212) (lf 1279055281468424212)) (lf 47834057990151) (lf 66528037642313) (lf 3490139)) (node (lf 1044931881915957412) (lf 14832738445) (lf 140203907735727) (lf 3539327))) (node (node (node (lf 1543626759) (lf 15301640227) (lf 1543626759) (lf 1543626759)) (lf 33538661720085) (lf 123709622509769) (lf 141304358969569)) (node (node (lf 12147990677) (lf 12885450816) (lf 12147990677) (lf 12147990677)) (lf 140200686117051) (lf 193520556818512) (lf 3473717)) (node (node (lf 122608365592719) (lf 136353804124246) (lf 122608365592719) (lf 122608365592719)) (lf 1646665) (lf 136904835899561) (lf 3506533)) (node (lf 1417261) (lf 14966972559) (lf 13577312604388730732592) (lf 15771762704))) (node (node (node (lf 40133315338247) (lf 12080971828) (lf 40133315338247) (lf 40133315338247)) (lf 8120705077) (lf 14967087323) (lf 9482761497348356702400)) (node (node (lf 10671546515) (lf 14227767363) (lf 10671546515) (lf 10671546515)) (lf 17248559281) (lf 59930162274341) (lf 3342661)) (node (node (lf 303139) (lf 138553766936676) (lf 303139) (lf 303139)) (lf 8560262142083443769540) (lf 68727060930661) (lf 3342703)) (node (lf 8707709976289488437388) (lf 132505178595529) (lf 1666398938913718322) (lf 117658213859356))) (node (node (node (lf 42333143965709) (lf 17047027838) (lf 42333143965709) (lf 42333143965709)) (lf 68723839311925) (lf 69825498701915) (lf 3211529)) (node (node (lf 118757323341960) (lf 16644595832) (lf 118757323341960) (lf 118757323341960)) (lf 97926681079912863791333380) (lf 128108608413863) (lf 3359055)) (node (node (lf 125905424130181) (lf 136355548954736) (lf 125905424130181) (lf 125905424130181)) (lf 1925339) (lf 8855504637150434525356) (lf 3539321)) (node (lf 16040452239) (lf 5704933395) (lf 140754200363224) (lf 109961766567966))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 126454441230366) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 62126769446957) (lf 186922681647124) (lf 8523833403)) (node (node (lf 43432789811215) (lf 109963242962996) (lf 43432789811215) (lf 43432789811215)) (lf 68723570810909) (lf 69825498701903) (lf 3178773)) (node (node (lf 10404224882845128286226) (lf 116561655005256) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 117111478853765) (lf 130857387475110) (lf 3473749)) (node (node (lf 8412526040113556504708) (lf 139654889193596) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 7315497029) (lf 62129856897071) (lf 3416479))) (node (node (node (lf 4630814725) (lf 1597475) (lf 4630814725) (lf 4630814725)) (lf 132504104607889) (lf 122609976533143) (lf 140203773386943)) (node (node (lf 84672462880915) (lf 14227767350) (lf 84672462880915) (lf 84672462880915)) (lf 69823350956091) (lf 140202833862815) (lf 3309863)) (node (node (lf 1302559) (lf 15772319828) (lf 1302559) (lf 1302559)) (lf 127007486189767) (lf 128108608659657) (lf 3440993)) (node (lf 385059) (lf 7449731143) (lf 9372022478413690945710) (lf 11275468816))) (node (node (node (lf 4765048839) (lf 1925155) (lf 4765048839) (lf 4765048839)) (lf 12148056213) (lf 16711885015) (lf 141304224751857)) (node (node (lf 7822230220957683957892) (lf 123158187999296) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 864796144299262110) (lf 23623114832) (lf 3522871)) (node (node (lf 1581215) (lf 15033262176) (lf 1581215) (lf 1581215)) (lf 12101532530700077023300) (lf 136904835670185) (lf 3457383)) (node (lf 4094009381) (lf 62128917192783) (lf 9445818464107210014896) (lf 86871887822876))) (node (node (node (lf 110512261111943) (lf 13423149128) (lf 110512261111943) (lf 110512261111943)) (lf 12819341499) (lf 121510733455517) (lf 3252619)) (node (node (lf 118208171532435) (lf 15033983072) (lf 118208171532435) (lf 118208171532435)) (lf 680003) (lf 13134568226422339960868) (lf 3408201)) (node (node (lf 1368227) (lf 136354877866086) (lf 1368227) (lf 1368227)) (lf 8560262142083443753096) (lf 68726792429645) (lf 3482023)) (node (lf 4228243495) (lf 114912724066449) (lf 2072805) (lf 136349911810076)))) (node (node (node (node (lf 1597573) (lf 136350046027806) (lf 1597573) (lf 1597573)) (lf 132503030849705) (lf 14832804037) (lf 1711436586065690684)) (node (node (lf 927837191354310790) (lf 125356405981236) (lf 927837191354310790) (lf 927837191354310790)) (lf 139101174472891) (lf 52232909938719) (lf 3277083)) (node (node (lf 102814874558611) (lf 126457259802696) (lf 102814874558611) (lf 102814874558611)) (lf 1630279) (lf 57731273498697) (lf 3408215)) (node (lf 10846928735012479320070) (lf 14027432133) (lf 69826438291503) (lf 3539325))) (node (node (node (lf 11074183301) (lf 13423108168) (lf 11074183301) (lf 11074183301)) (lf 3691405331) (lf 118761685827734) (lf 1153061708313116862)) (node (node (lf 46732801122323) (lf 15435874358) (lf 46732801122323) (lf 46732801122323)) (lf 69823350956079) (lf 140202699579599) (lf 3260715)) (node (node (lf 10551960982613777399830) (lf 139652204838996) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 127008023109831) (lf 132506789404841) (lf 3539297)) (node (lf 1532077) (lf 100949364644900102929432590) (lf 62129856946225) (lf 9664225296))) (node (node (node (lf 10134610055) (lf 16107462768) (lf 10134610055) (lf 10134610055)) (lf 3691307031) (lf 136904298930377) (lf 141304224686273)) (node (node (lf 47832446984211) (lf 15772155968) (lf 47832446984211) (lf 47832446984211)) (lf 4362575921) (lf 6913040483) (lf 3350935)) (node (node (lf 1843357) (lf 138553498501216) (lf 1843357) (lf 1843357)) (lf 12101532530700077006856) (lf 893035) (lf 3178861)) (node (lf 7315234829) (lf 53331750395921) (lf 9445818463007429755056) (lf 98966515908636))) (node (node (node (lf 11342585993) (lf 15302197348) (lf 11342585993) (lf 11342585993)) (lf 1548349) (lf 9298167940976811344076) (lf 3416479)) (node (node (lf 1237129) (lf 15436636262) (lf 1237129) (lf 1237129)) (lf 1613893) (lf 61029942616103) (lf 3162443)) (node (node (lf 10773132750418740527108) (lf 16108052592) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 1679555) (lf 139104396091621) (lf 3252619)) (node (lf 11879702695) (lf 132505178546321) (lf 1876149) (lf 10940039198)))) (node (node (node (node (lf 1335443) (lf 1376419) (lf 1335443) (lf 1335443)) (lf 106114751766697) (lf 1761367) (lf 1153060608667254972)) (node (node (lf 7674638247921714299016) (lf 131953475846196) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 139101174472885) (lf 69825364418591) (lf 3522845)) (node (node (lf 981886983952621714) (lf 136352864600136) (lf 981886983952621714) (lf 981886983952621714)) (lf 47833655336967) (lf 66528037642341) (lf 3539287)) (node (lf 1035923583015338118) (lf 15906480325) (lf 140203907735783) (lf 3441023))) (node (node (node (lf 1105927) (lf 14362632278) (lf 1105927) (lf 1105927)) (lf 4094074917) (lf 119311441764553) (lf 141304359002337)) (node (node (lf 10182836931262867980292) (lf 16643981366) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 69823216672815) (lf 8265145767599913156766) (lf 3309875)) (node (node (lf 12819095707) (lf 14362173526) (lf 12819095707) (lf 12819095707)) (lf 7896134315035445444742) (lf 136905372803301) (lf 3391845)) (node (lf 1532067) (lf 14966972615) (lf 13577312605488510992464) (lf 117657408552976))) (node (node (node (lf 13356032135) (lf 16912769148) (lf 13356032135) (lf 13356032135)) (lf 4362526773) (lf 9150593986187843240136) (lf 141303419248833)) (node (node (lf 47832446984199) (lf 139650862661696) (lf 47832446984199) (lf 47832446984199)) (lf 17248559295) (lf 59930162520101) (lf 3547567)) (node (node (lf 1843393) (lf 15772450916) (lf 1843393) (lf 1843393)) (lf 114912455614601) (lf 1941739) (lf 3260783)) (node (lf 15906218149) (lf 62128917192721) (lf 811091) (lf 13087506460))) (node (node (node (lf 1155085) (lf 16107503728) (lf 1155085) (lf 1155085)) (lf 68723570860061) (lf 9298167940976408625308) (lf 3547567)) (node (node (lf 1777813) (lf 16107044931) (lf 1777813) (lf 1777813)) (lf 46734143692805) (lf 13208364209916567142438) (lf 3293515)) (node (node (lf 125905692598437) (lf 16913358972) (lf 125905692598437) (lf 125905692598437)) (lf 1794255) (lf 139104396091565) (lf 3449251)) (node (lf 16040452263) (lf 8855446076609906966672) (lf 25233924200) (lf 105563719991326)))) (node (node (node (node (lf 1409359877) (lf 1335350) (lf 1409359877) (lf 1409359877)) (lf 132503030833297) (lf 1540282755446259734) (lf 1720444884831944766)) (node (node (lf 3422724115) (lf 12885426230) (lf 3422724115) (lf 3422724115)) (lf 9298023808194401632412) (lf 140202833862875) (lf 3227941)) (node (node (lf 1279055281468424204) (lf 123159530176596) (lf 1279055281468424204) (lf 1279055281468424204)) (lf 56630687883271) (lf 13282196226605860044900) (lf 3211615)) (node (lf 8560081976655523119240) (lf 5436465223) (lf 140203773452495) (lf 85771570872336))) (node (node (node (lf 2617368583) (lf 15302156388) (lf 2617368583) (lf 2617368583)) (lf 11363464594523139899412) (lf 136904298930391) (lf 141304358969537)) (node (node (lf 14295474325) (lf 13087801408) (lf 14295474325) (lf 14295474325)) (lf 140200686117039) (lf 193520556818512) (lf 3506485)) (node (node (lf 1302685) (lf 138552827412566) (lf 1302685) (lf 1302685)) (lf 44535120453701) (lf 128108474212521) (lf 3539301)) (node (lf 3288703013) (lf 16040714383) (lf 132507192074449) (lf 131951059927056))) (node (node (node (lf 1188959098322862084) (lf 1376310) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 171528109342772) (lf 14967070875) (lf 3162371)) (node (node (lf 14429642899) (lf 14228676692) (lf 14429642899) (lf 14429642899)) (lf 1153027620231151792) (lf 13134568226422340206660) (lf 3211591)) (node (node (lf 319523) (lf 139653278580836) (lf 319523) (lf 319523)) (lf 7969930299079227113608) (lf 62129722662989) (lf 3375473)) (node (lf 1433647) (lf 114912858284177) (lf 2072825) (lf 123155772080156))) (node (node (node (lf 9887797121270329483268) (lf 12080037940) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 68723839311917) (lf 53332690034719) (lf 3178765)) (node (node (lf 1269787) (lf 16912449603) (lf 1269787) (lf 1269787)) (lf 117111747322053) (lf 131407143297191) (lf 3178833)) (node (node (lf 99517413499013) (lf 138554572243056) (lf 99517413499013) (lf 99517413499013)) (lf 1053962173398220994) (lf 9298226494919463764140) (lf 3187075)) (node (lf 1450033) (lf 6107619411) (lf 8523849851) (lf 116558836432926))))) (node (node (node (node (node (lf 1106053) (lf 10604077086) (lf 1106053) (lf 1106053)) (lf 62126769446929) (lf 1531270608053633044) (lf 2072701)) (node (node (lf 9961593105863934074886) (lf 116560312827956) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 68723570745373) (lf 53332689936415) (lf 3227925)) (node (node (lf 10404369013426366930962) (lf 117661166649416) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 125907571875973) (lf 1908841) (lf 3490133)) (node (lf 1368103) (lf 5167947789) (lf 69826572574799) (lf 3441021))) (node (node (node (lf 10000343173) (lf 1335363) (lf 10000343173) (lf 10000343173)) (lf 8855301943827497320592) (lf 122060287959238) (lf 140754603065566)) (node (node (lf 1220629) (lf 14362001462) (lf 1220629) (lf 1220629)) (lf 35738356211759) (lf 140202699612375) (lf 3162411)) (node (node (lf 34636696870935) (lf 131955623329876) (lf 34636696870935) (lf 34636696870935)) (lf 127008023060679) (lf 128108608659625) (lf 3473761)) (node (lf 10994736881380318609442) (lf 5302181903) (lf 1974385) (lf 98965710602256))) (node (node (node (lf 79187223900077411688054791) (lf 1335403) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 103366241058964) (lf 123709622493385) (lf 141304224751841)) (node (node (lf 1237015) (lf 125357211287616) (lf 1237015) (lf 1237015)) (lf 1144019321196232862) (lf 15101305041) (lf 3211577)) (node (node (lf 1843359) (lf 15772418144) (lf 1843359) (lf 1843359)) (lf 12101424440460528091144) (lf 9150666052579048063176) (lf 3506535)) (node (lf 3020201997) (lf 53331750412305) (lf 8892402629997261095088) (lf 10469269532))) (node (node (node (lf 11342520453) (lf 14228455508) (lf 11342520453) (lf 11342520453)) (lf 12685107355) (lf 123709890928845) (lf 3293443)) (node (node (lf 118208171532423) (lf 15301640259) (lf 118208171532423) (lf 118208171532423)) (lf 811075) (lf 1062977070777794724) (lf 3424585)) (node (node (lf 1351717) (lf 138553901154406) (lf 1351717) (lf 1351717)) (lf 647245) (lf 68726792429613) (lf 3359091)) (node (lf 7449468967) (lf 132506252353741) (lf 2072789) (lf 138548935098396)))) (node (node (node (node (lf 1204359) (lf 138549069316126) (lf 1204359) (lf 1204359)) (lf 106114751783057) (lf 121510330671253) (lf 208915598884924)) (node (node (lf 10035389090457605750796) (lf 126455917625396) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 103916399665309) (lf 69825364451359) (lf 3293467)) (node (node (lf 837756402579759250) (lf 13422649416) (lf 837756402579759250) (lf 837756402579759250)) (lf 47834058006599) (lf 66528037642343) (lf 3424599)) (node (lf 96218610196615) (lf 14832771277) (lf 69826438094895) (lf 3359103))) (node (node (node (lf 13221666949) (lf 14227767331) (lf 13221666949) (lf 13221666949)) (lf 92484965266054652776169490) (lf 999917878962077846) (lf 140203706269886)) (node (node (lf 46731190509573) (lf 876598) (lf 46731190509573) (lf 46731190509573)) (lf 69823350956063) (lf 122609976598687) (lf 3309867)) (node (node (lf 10551960982613777399822) (lf 123159664394326) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 118211393151111) (lf 136904835915977) (lf 3228003)) (node (lf 1433763) (lf 14027448519) (lf 62129856913489) (lf 13087408144))) (node (node (node (lf 11208351879) (lf 16643981347) (lf 11208351879) (lf 11208351879)) (lf 34638307680279) (lf 15101272265) (lf 141303956250849)) (node (node (lf 30238650327047) (lf 131954281152576) (lf 30238650327047) (lf 30238650327047)) (lf 1441187619047702576) (lf 106993846205060452603936802) (lf 3408193)) (node (node (lf 15101075613) (lf 139653010145376) (lf 15101075613) (lf 15101075613)) (lf 114912455614661) (lf 909419) (lf 3309933)) (node (lf 11879686309) (lf 62128917192777) (lf 1007715) (lf 10469425180))) (node (node (node (lf 13490069641) (lf 15436415078) (lf 13490069641) (lf 13490069641)) (lf 35738222026805) (lf 9298167940976811344028) (lf 3449251)) (node (node (lf 1777815) (lf 1925187) (lf 1777815) (lf 1777815)) (lf 46734412161093) (lf 13208364209916567371846) (lf 3195211)) (node (node (lf 10773348923200854310916) (lf 16643981419) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 1794253) (lf 132507057823949) (lf 3375481)) (node (lf 16040468655) (lf 8855446076609906966728) (lf 1745077) (lf 11275583518)))) (node (node (node (node (lf 1597587) (lf 12080021539) (lf 1597587) (lf 1597587)) (lf 132503030833321) (lf 1540282755446358086) (lf 2089087)) (node (node (lf 1204243) (lf 136351522422836) (lf 1204243) (lf 1204243)) (lf 139101174472877) (lf 69825364353055) (lf 3359007)) (node (node (lf 1286173) (lf 138551887888456) (lf 1286173) (lf 1286173)) (lf 56629748359175) (lf 62129454227529) (lf 3391835)) (node (lf 128104984289447) (lf 13758931085) (lf 132507192058031) (lf 3473791))) (node (node (node (lf 1543577607) (lf 15033172003) (lf 1543577607) (lf 1543577607)) (lf 4094074901) (lf 136903762043093) (lf 141304359002305)) (node (node (lf 12147925139) (lf 16912449590) (lf 12147925139) (lf 12147925139)) (lf 69823216672799) (lf 9371954918371161129118) (lf 3375413)) (node (node (lf 122606218076311) (lf 15772336214) (lf 122606218076311) (lf 122606218076311)) (lf 8486430125394151096454) (lf 132506789388489) (lf 3424613)) (node (lf 1925307) (lf 16040714439) (lf 13577312605488510992432) (lf 123154966773776))) (node (node (node (lf 7305658333200028598407) (lf 17046683683) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8120623157) (lf 1794139) (lf 9482770506747171700960)) (node (node (lf 10256632915856606773254) (lf 13422362691) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 12953559217) (lf 55531981545509) (lf 3178821)) (node (node (lf 1008911880251736208) (lf 131956697071716) (lf 1008911880251736208) (lf 1008911880251736208)) (lf 128106595147913) (lf 1958123) (lf 3285391)) (node (lf 12684992653) (lf 101553901283135817486237712) (lf 811059) (lf 109961632350236))) (node (node (node (lf 15944059559941) (lf 16644374648) (lf 15944059559941) (lf 15944059559941)) (lf 35738221977645) (lf 1826911) (lf 3383707)) (node (node (lf 14563844233) (lf 16107724912) (lf 14563844233) (lf 14563844233)) (lf 55531042086981) (lf 13208364209366475784230) (lf 3342667)) (node (node (lf 99517145063557) (lf 17046683755) (lf 99517145063557) (lf 99517145063557)) (lf 1925327) (lf 132507057627309) (lf 3473785)) (node (lf 12819226767) (lf 5839167571) (lf 17249018089) (lf 10603749406)))) (node (node (node (node (lf 2483134469) (lf 12885426211) (lf 2483134469) (lf 2483134469)) (lf 106114751733905) (lf 12617996332616565440534) (lf 1720444884026638398)) (node (node (lf 10134659219) (lf 548918) (lf 10134659219) (lf 10134659219)) (lf 9298010295745849426076) (lf 123710025162959) (lf 3309861)) (node (node (lf 1279055281468375052) (lf 125358553464916) (lf 1279055281468375052) (lf 1279055281468375052)) (lf 98530627489893313900199942) (lf 13282196226605860028488) (lf 3318163)) (node (lf 1044928033423917192) (lf 6376005711) (lf 140203773452463) (lf 86871082516496))) (node (node (node (lf 4764852231) (lf 15435874339) (lf 4764852231) (lf 4764852231)) (lf 103915996881045) (lf 15101272279) (lf 141304358904033)) (node (node (lf 12147925125) (lf 109964048269376) (lf 12147925125) (lf 12147925125)) (lf 140200686117023) (lf 23623114846) (lf 3522869)) (node (node (lf 10671595665) (lf 139652339056726) (lf 10671595665) (lf 10671595665)) (lf 57729259987013) (lf 136905372803273) (lf 3359079)) (node (lf 4094042157) (lf 8781650092566125265038) (lf 141303419363537) (lf 136349106503696))) (node (node (node (lf 1188989884648439812) (lf 12886278208) (lf 1188989884648439812) (lf 1188989884648439812)) (lf 1531963) (lf 122060556427418) (lf 3187075)) (node (node (lf 10671546503) (lf 14362001475) (lf 10671546503) (lf 10671546503)) (lf 1597507) (lf 13134568226422340206628) (lf 3227975)) (node (node (lf 417827) (lf 15435915366) (lf 417827) (lf 417827)) (lf 8560226109437932765320) (lf 62129722662957) (lf 3408241)) (node (lf 3288719399) (lf 132506252353743) (lf 2040037) (lf 125354795368476))) (node (node (node (lf 112709673787525) (lf 105565196386356) (lf 112709673787525) (lf 112709673787525)) (lf 68723839311901) (lf 53332690001999) (lf 3326221)) (node (node (lf 17044376608787) (lf 16913031292) (lf 17044376608787) (lf 17044376608787)) (lf 125907840344261) (lf 130857454854342) (lf 3375445)) (node (node (lf 125906229502117) (lf 139654083887216) (lf 125906229502117) (lf 125906229502117)) (lf 1679437) (lf 1957999) (lf 3219847)) (node (lf 35737416622097) (lf 5839151123) (lf 8389615707) (lf 117658348077086))))) (node (node (node (node (node (lf 1204357) (lf 15771877406) (lf 1204357) (lf 1204357)) (lf 11216124826914795126800) (lf 1531270608053633044) (lf 68727732019261)) (node (node (lf 113810124972175) (lf 117659824472116) (lf 113810124972175) (lf 113810124972175)) (lf 95507501207548606221221916) (lf 69825498701855) (lf 3211543)) (node (node (lf 102815008792731) (lf 123158724870216) (lf 102815008792731) (lf 102815008792731)) (lf 117111747289221) (lf 62129454243941) (lf 3539285)) (node (lf 56628540203047) (lf 7315496973) (lf 69826572574767) (lf 3473789))) (node (node (node (lf 11074084997) (lf 1597603) (lf 11074084997) (lf 11074084997)) (lf 3691421747) (lf 999917878962077846) (lf 140754603065534)) (node (node (lf 29139004465171) (lf 15033172022) (lf 29139004465171) (lf 29139004465171)) (lf 35738356211743) (lf 122610245099679) (lf 3195179)) (node (node (lf 52228882915351) (lf 136353669906516) (lf 52228882915351) (lf 52228882915351)) (lf 118210990497927) (lf 136905372803303) (lf 3490145)) (node (lf 1433773) (lf 7449862223) (lf 62129856946281) (lf 9664118800))) (node (node (node (lf 10134560903) (lf 1925283) (lf 10134560903) (lf 10134560903)) (lf 4228309031) (lf 14564368585) (lf 141304224751809)) (node (node (lf 30238650327059) (lf 126456722931776) (lf 30238650327059) (lf 30238650327059)) (lf 1581121) (lf 17248821457) (lf 3359035)) (node (node (lf 1286289) (lf 131956428636256) (lf 1286289) (lf 1286289)) (lf 12101532526851584983048) (lf 9150666052579048063144) (lf 3539303)) (node (lf 7315234853) (lf 53331750395977) (lf 9445818464107209818288) (lf 10940022812))) (node (node (node (lf 13490004101) (lf 14362673238) (lf 13490004101) (lf 13490004101)) (lf 12819325083) (lf 139103322218701) (lf 3326211)) (node (node (lf 1237141) (lf 15302418532) (lf 1237141) (lf 1237141)) (lf 1614019) (lf 1892455) (lf 3457353)) (node (node (lf 55528894341157) (lf 139653412798566) (lf 55528894341157) (lf 55528894341157)) (lf 12175328519692063703106) (lf 110016382146554406048989228) (lf 3391859)) (node (lf 7449600047) (lf 132505178579089) (lf 2072757) (lf 139648446742556)))) (node (node (node (node (lf 1335431) (lf 139648580960286) (lf 1335431) (lf 1335431)) (lf 132504104607919) (lf 14832803989) (lf 1711436586065690684)) (node (node (lf 10035389090457605750792) (lf 12080472116) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 106115557138605) (lf 69825364418639) (lf 3440925)) (node (node (lf 981871590655615122) (lf 15772221512) (lf 981871590655615122) (lf 981871590655615122)) (lf 56630151028807) (lf 62129454243913) (lf 3473751)) (node (lf 127005338443943) (lf 15906513101) (lf 110620845065368920025317422) (lf 3383707))) (node (node (node (lf 13221798021) (lf 14228414548) (lf 13221798021) (lf 13221798021)) (lf 1482805) (lf 122060220711062) (lf 141304359002361)) (node (node (lf 46732801187861) (lf 1925174) (lf 46732801187861) (lf 46732801187861)) (lf 69823216705591) (lf 140202699579551) (lf 3326251)) (node (node (lf 10551960982613777367054) (lf 125358687682646) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 127007486173319) (lf 136904835915945) (lf 3342691)) (node (lf 1532079) (lf 14966989007) (lf 62129856716849) (lf 109960827043856))) (node (node (node (lf 11208417415) (lf 16644333688) (lf 11208417415) (lf 11208417415)) (lf 34638307581975) (lf 16711950553) (lf 141303956250817)) (node (node (lf 47830836371463) (lf 136352327729216) (lf 47830836371463) (lf 47830836371463)) (lf 12953575613) (lf 1876069) (lf 3506497)) (node (node (lf 1581201) (lf 126459138850916) (lf 1581201) (lf 1581201)) (lf 128106595147973) (lf 876643) (lf 3211631)) (node (lf 15906250925) (lf 53331750363153) (lf 1007699) (lf 105563585773596))) (node (node (node (lf 110512261177481) (lf 1376363) (lf 110512261177481) (lf 110512261177481)) (lf 68723839311931) (lf 9298167940976811278492) (lf 3482023)) (node (node (lf 14563860617) (lf 1597547) (lf 14563860617) (lf 14563860617)) (lf 55530505183301) (lf 13208364209916567371814) (lf 3244363)) (node (node (lf 99517413531813) (lf 16644923512) (lf 99517413531813) (lf 99517413531813)) (lf 1925325) (lf 132507057823917) (lf 3408249)) (node (lf 12819226791) (lf 8265082710607389065360) (lf 1135043460841767092) (lf 98966650126366)))) (node (node (node (node (lf 873787397950718084) (lf 12080930868) (lf 873787397950718084) (lf 873787397950718084)) (lf 106114751766673) (lf 1540282755446358038) (lf 1720444884832075870)) (node (node (lf 1543675923) (lf 138550545711156) (lf 1543675923) (lf 1543675923)) (lf 103915996946589) (lf 105785658223678075989245982) (lf 3522847)) (node (node (lf 33537051025429) (lf 139651399532616) (lf 33537051025429) (lf 33537051025429)) (lf 56630687948871) (lf 66527500738633) (lf 3440987)) (node (lf 792726454291169416) (lf 15906611405) (lf 140203907735759) (lf 3506559))) (node (node (node (lf 4764803079) (lf 15033720928) (lf 4764803079) (lf 4764803079)) (lf 3557072917) (lf 14564384981) (lf 141304358969585)) (node (node (lf 14295408787) (lf 17046683702) (lf 14295408787) (lf 14295408787)) (lf 69823216607263) (lf 1843297) (lf 3424565)) (node (node (lf 122606218043535) (lf 131955757547606) (lf 122606218043535) (lf 122606218043535)) (lf 8486466157489704943750) (lf 132506789388457) (lf 3457381)) (node (lf 1053944579064430754) (lf 16040845519) (lf 13577312605488242360368) (lf 125353990062096))) (node (node (node (lf 1122313) (lf 17046986878) (lf 1122313) (lf 1122313)) (lf 8120705079) (lf 12765696389844703002650) (lf 9482770506746634698944)) (node (node (lf 10256777044238822162438) (lf 13423370312) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 17248559293) (lf 59930430971973) (lf 3227973)) (node (node (lf 1335331) (lf 136354743648356) (lf 1335331) (lf 1335331)) (lf 119310502109321) (lf 1941613) (lf 3309935)) (node (lf 15906218125) (lf 123709085573321) (lf 679987) (lf 116558702215196))) (node (node (node (lf 24740957921293) (lf 16912810108) (lf 24740957921293) (lf 24740957921293)) (lf 35738221977629) (lf 53332690034775) (lf 3522823)) (node (node (lf 1777801) (lf 16643981379) (lf 1777801) (lf 1777801)) (lf 55531042021381) (lf 131407277777095) (lf 3391821)) (node (node (lf 125906229469349) (lf 17047576702) (lf 125906229469349) (lf 125906229469349)) (lf 1794243) (lf 139104127393965) (lf 3506553)) (node (lf 16040583343) (lf 6107603027) (lf 17249018073) (lf 13087522846)))) (node (node (node (node (lf 2483200005) (lf 12886237248) (lf 2483200005) (lf 2483200005)) (lf 132504104607913) (lf 122610110881991) (lf 14093884496544365527102)) (node (node (lf 10403094675) (lf 1597494) (lf 10403094675) (lf 10403094675)) (lf 1564735) (lf 140202833862871) (lf 3326245)) (node (node (lf 10537361557) (lf 126458065109076) (lf 10537361557) (lf 10537361557)) (lf 98531217785703672605851654) (lf 132506789404901) (lf 3375457)) (node (lf 1044931881915957384) (lf 7449747535) (lf 8855513644349823500462) (lf 9663963152))) (node (node (node (lf 2617434119) (lf 15436374118) (lf 2617434119) (lf 2617434119)) (lf 12685058213) (lf 136903762043081) (lf 141304358904001)) (node (node (lf 14295408773) (lf 116561118134336) (lf 14295408773) (lf 14295408773)) (lf 140200551866527) (lf 193520556818512) (lf 3408183)) (node (node (lf 12953313437) (lf 125359358771296) (lf 12953313437) (lf 12953313437)) (lf 57729796874311) (lf 136905372803241) (lf 3408231)) (node (lf 3288702989) (lf 1712209) (lf 132507191877809) (lf 138548129792016))) (node (node (node (lf 11342520455) (lf 1376323) (lf 11342520455) (lf 11342520455)) (lf 4228358203) (lf 123709890978005) (lf 3195139)) (node (node (lf 14429708439) (lf 14362894422) (lf 14429708439) (lf 14429708439)) (lf 565315) (lf 13134550210374361710628) (lf 3342663)) (node (node (lf 811043) (lf 15772467302) (lf 811043) (lf 811043)) (lf 8560262138234951729288) (lf 68727060930637) (lf 3441009)) (node (lf 4228259887) (lf 123709085556937) (lf 2040021) (lf 126454307012636))) (node (node (node (lf 918828892453732493) (lf 12080144436) (lf 918828892453732493) (lf 918828892453732493)) (lf 33538661785629) (lf 69825498701911) (lf 3244303)) (node (node (lf 32437673631771) (lf 17046683715) (lf 32437673631771) (lf 32437673631771)) (lf 112713432342661) (lf 130857454854310) (lf 3391829)) (node (node (lf 125906229436549) (lf 138555109113976) (lf 125906229436549) (lf 125906229436549)) (lf 5436448837) (lf 69826572574823) (lf 3375485)) (node (lf 62126769446959) (lf 1744981) (lf 8389615675) (lf 123155906297886))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10524c2c25710b5 0x11f420a49878622 0x14344584989862e 0x17ec30d498b9156) (w 0x105a4c7c2b5131b 0x173c200499187ea 0x1e1438189938c12 0x1cd439b866d0cde)) (q (w 0x1564178851509c6 0xae415d81b6932b 0x26662e7861a932f 0x1cca4cdc53106b9) (w 0x267e3ae899d8f06 0x1c224d0c4ab0849 0x121c4c749a38f1e 0x269e3c18780934b))) (q (q (w 0x26ae30489a98e42 0x26be2b189ad897a 0x4324d8c57f0c31 0x105a4d9c11f013e) (w 0xfd420149b58bae 0x26e606f8428936f 0x1dfc4ddc78f0f19 0x124c306861b137b)) (q (w 0x37400b49bf8bf6 0x34420c49c181b2 0x1d724e2c3f51387 0x16cc30489c7934e) (w 0x272e2f3897e9393 0x191446149cd8bc2 0x194446849cf8c8e 0x13b24e7c9cf1296)))) (q (q (q (w 0x114448149d18996 0x111c49349d38892 0x241a4eac9d31226 0x244a4ebc451089e) (w 0x27664eb8949089a 0x276e44184471109 0x27763c6878f0ed9 0x277e384878f0df9)) (q (w 0x278635b87730d1d 0x1d9633a87650bb1 0x23424f1c7830d99 0x234a4f2c63b0c5e) (w 0x279e4f289830c8e 0x1ffa4f4c77d0dd9 0x1c7a4f5c1530286 0x27be3c689ed8f1e))) (q (q (w 0x18e42fc49f18982 0x27d639084be93e7 0x14342db49f78cd6 0x19c439384c093f3) (w 0x241c220892c93f7 0x10f4226890493fb 0x27ac46149fd93fa 0x28060a287f293ff)) (q (w 0x1524ffc9ff02a6 0xaf43144a03864e 0x260431a88ce940b 0x1c3a503c9e712fe) (w 0x17e2504c7430ec6 0x174c26f4a0b8a86 0x283e3c186fe941b 0x14e44624a118e42))))) (q (q (q (q (w 0x12ea509c85d119e 0x27b43844a158e3e 0x130a50bc4bb13db 0x1bfc3358a198e42) (w 0x4744f0823a9437 0x1cf433a8a1493c3 0x19d43c6861c942b 0xc942804a1d8e3e)) (q (w 0x28863948726943f 0x10aa4fbc9f70dfd 0x17ec30b4a23864a 0x289e3b98700944b) (w 0x1a3e08e84070d1e 0x185a250c4a10851 0x27dc2044a298b9e 0x22f422688c29457))) (q (q (w 0x28be2fd8618945b 0x6da216c3270859 0x5840b7817712a6 0x28ce154861a9463) (w 0x127c2164a358bf6 0x28e609d87ce946f 0x5243e14a3b8286 0x28fe3c7877e947b)) (q (w 0x17e206ac68701a9 0x3043eb4a418a7a 0x2e43f74a438f96 0x84c0db4a458276) (w 0x220c2288894948f 0x292e17d84109493 0x293648180c11105 0x225a527c78f0eb5)))) (q (q (q (w 0x294e2f08a518bb6 0x295644a80c1124d 0x249a348c6710d21 0x221252bc5db0bca) (w 0x296e2f38a598bca 0x297644980c11249 0xd9c356871d0de5 0x176c44a4a5f834a)) (q (w 0x17844414a618bce 0x29962f0885894c7 0x5a533c21f05b5 0x16642e14a69864e) (w 0x69433486ae94d7 0x29b60a488be8d5f 0x3443e64a6f8fae 0x29ce4cc840694e3))) (q (q (w 0x221253ac4af1371 0x290e52180b90176 0xd8253bc57f0c39 0x5a1c5c35f0716) (w 0x24e247cc84f11f2 0x241253cc44108a2 0x29ee53c89130886 0x29f639b87630e05)) (q (w 0xc9c2154a7f880a 0x2a0e22d84b49503 0x15642bf85071391 0x175c2034a858bf6) (w 0x286c2044a878476 0x2a2e39487049513 0x2224546c15310f9 0x29a61748a68951f)))))) (q (q (q (q (q (w 0x2a4648d8153117d 0x24b4549c1531181 0x2a5e10f81a0952b 0x2a660a581491185) (w 0x2a6e0a5813b0ffd 0x2a760b081630339 0x1dba54fc7730ee1 0x1e3c39e4aa1941e)) (q (w 0x2a96300861a9547 0x2a9e54e85411095 0x6922b5c56b0b85 0x293c3c646ad8d5a) (w 0x14c40c8819e949f 0x2aae1c985c09553 0x682556caa10be5 0x105a557c21302de))) (q (q (w 0x1fdc00b4ab19332 0x38406d87f78fd6 0x27043fe4ab381be 0x2706559883311be) (w 0x67a559c1d30b85 0x241255ac541043e 0x1e1255bc32b0646 0x11a45254ab98ee6)) (q (w 0x24dc31b893c88d3 0x183430885fb0ab2 0x26940a187fc9577 0x18ec4954abd914a) (w 0x278c3c04abf917e 0xd9c4f4874e93c7 0x1c32561c58f1583 0x2b1e3c98ac58ee6)))) (q (q (q (w 0x1dcc3724ac9882a 0xd24566c7231597 0x1dac3304acf8982 0x2b4e00186a915a3) (w 0xd9c0018ad10ddd 0x26ae4d584b895a3 0x2b5633587810c19 0x130c56bc9a90c19)) (q (w 0x2b6e3b586ee95b3 0x105256ec5cd09b9 0x1e0c3714adf88fe 0x2b8e1a18ae18dfe) (w 0x199a572c9ef0c35 0x1dec37546678cd2 0x136a334c3670cf6 0x1ccc200867b8ba6))) (q (q (w 0x27c2399c66b0dfe 0x1dfa573c9a5090e 0x16a430b4ae99346 0x1dfc3c984b90c12) (w 0x1c3433a866d0e3e 0x1c42575c4150e12 0x1b063608aed8e52 0x19d4577c71f0979)) (q (w 0x1054579c70915e3 0x182257bc3f515eb 0x2bc2014af98bf6 0x2bf62fd860c95f7) (w 0x17e257fc9a90985 0x183220fc625083e 0xbc445e4b018efe 0x284425e4b03918a))))) (q (q (q (q (w 0x22a42ac88b0960b 0x2c261fa8414960f 0x170256bcad70979 0x17042bd85c9039e) (w 0x1ba639486e89617 0x1302586c5570b85 0xc944504b0f87a6 0x2c4e17884009623)) (q (w 0x1e1258ac3bf0985 0x2c662048b17944e 0x2c6e30685cf0805 0x19b433887850e0a) (w 0xa35bc6b70d76 0x100a330c6630cc2 0x2b7a331c66d0e02 0x19b61fa840313be))) (q (q (w 0x2c760f781eb05b5 0x21aa58fc3bf0b81 0xe3c2bd4b218bba 0x2442591c5c30b92) (w 0x222a592c9090ab2 0x1d62593c88305e2 0xbc44504b298d5e 0xe0c3044b2b9152)) (q (w 0x2cbe1e787a4965b 0x6da361c6730d85 0x193c4494b31831e 0x2cce445887d0ab2) (w 0x2422339c6730d79 0x69235ec2f705e6 0x1b8c1a14ad395a6 0x1e0428a83cd0cd6)))) (q (q (q (w 0x2c9c32786091126 0x220c445887d1666 0x2cd656684c29667 0x102259bc63711a5) (w 0x14541e682f115c6 0x2b8e48b897d12b6 0x145459cc3cd0685 0x1c0c33786e7117a)) (q (w 0x231458188cd0812 0x2cda337cae30c76 0x692337c66f0c9e 0x2c5c20146a98d52) (w 0x182259dc609166f 0x1bf43bf84030b9e 0x2cfe2e684da967b 0x6da377c6ef06cd))) (q (q (w 0x269c3714b418512 0x156417883430c12 0x6da5a1c515079a 0x1842146c297051a) (w 0x173c306429793c6 0x19ac37f87810802 0x1d863b1876093c7 0x130c2dc8b458e4a)) (q (w 0x130c5668342968f 0x2b361e682f10a2a 0x2d2617885150685 0x26743714b4b879a) (w 0x1b9e3b186e6969b 0x2d3e1e683d30f5d 0xa5a8c5d10c35 0x2bda32dc65d0cb6))))))) (q (q (q (q (q (q (w 0x12a4316465d88fe 0x2aec2ee892e8953 0x10625a9c7811577 0x100c37e86750e12) (w 0x11fc5798ade8ceb 0x2d5e1fa8ade96ab 0x2ca25acc93712fa 0x186c0f3858f0546)) (q (w 0x121c3fd4b5b8c2e 0x2d7e1e6893696bb 0x1822338c6710f11 0x19ae2ac866b0f02) (w 0x2d8606284750851 0x2ade1958b5f156d 0x18b25afca170835 0xf3450b4b63857e))) (q (q (w 0x228c45088b116ae 0xc2c12988a508fe 0x2d9e32185c896cb 0x23425b4c253116d) (w 0x94c4f34b6b84a6 0xfd450d8afa96db 0x1e3c37e84009437 0x260c5ab8b6f8e12)) (q (w 0xccc17883b30c4a 0xc2c2fc8451122a 0x13ec27c805305d2 0x24ec1fa85dd12b2) (w 0x2dc62ed85df1252 0x94c3f2814911a1 0x1c243c786fd15f6 0x17e25b9c3f516ae)))) (q (q (q (w 0x110c2fc4b7588a2 0x2dc627c8b7116ef 0x121c21480df1019 0x193c5b54b7988ea) (w 0x12e25bdc3cd12f6 0x2d2437287730e46 0x23443278b7b12f6 0x22d41858b7904a6)) (q (w 0x177c49485dd12b2 0x2db42ed89150bee 0x294c2ed88b5064a 0x94c4f245f796e2) (w 0x2dcc4c146e5916a 0x2dc42fb893b0dca 0x176c2ef88b51252 0x203a2fbc30b14a6))) (q (q (w 0x2db646986e58286 0xfd420c8b5701a2 0x234c327897c96e3 0x18442fd855916e7) (w 0x1bf420182350c1a 0x2dc4384878f0efe 0x2c025b8c3f504a6 0x19b438482350f1e)) (q (w 0x2dc44ad85fb16ae 0x2af25b8c5dd0616 0x18243c087830f22 0x230432789370ab2) (w 0x17ec2ee892f04a6 0x17dc5b8893d0bee 0x1e643618250957b 0x1fec4c782b501a2))))) (q (q (q (q (w 0x11fc12988bf0286 0x61455e89191256 0x2af611385df0bee 0x1dfc306828314dd) (w 0x263c3c682530f1e 0x29be2fd85df090e 0x1fec1298143117d 0x29be2ef892b14de)) (q (w 0xa0c0578b190c19 0x94c2ee8b030f9e 0x19ba5b8c13b0286 0x17ec3f380af04a6) (w 0x1774185813b16e2 0x2d2c4be466f94de 0x1b8c12988d30c9e 0xbc420086ff0f06))) (q (q (w 0x173c2fd895b122e 0x193c566897c96e3 0x17744ad891711a6 0x2bc6578878c96f3) (w 0x20225bdc487134a 0x1fe43f9864f1686 0x2dc45bc8b7b1002 0x19bc129830b0bba)) (q (w 0x17dc55e832514de 0x29be13c8ad68cdf 0x12e445283cd1621 0x1e0c385872116ae) (w 0x2c1c45886090f02 0x121c537889b0c9e 0x226a537c5fb0616 0x2bc2044abd8286)))) (q (q (q (w 0x2cac09d87010f9a 0x22943c283250ee6 0x2af413c865d0c1a 0x22dc2fd8a6f0fe2) (w 0x17dc185866f1146 0x219a337c5df0bba 0xa0c56b4a6f8852 0x2d0e2ac8608957b)) (q (w 0x2ca25b8c2531181 0x79c2ec858f02be 0x16a41388231073e 0x185c4c6854b0392) (w 0x1da4304860d0972 0x1ca43bf871f0f26 0x1c34388878f0ee6 0xfd45ab866d0e12))) (q (q (w 0x182a336c47f0bf6 0x12e2386c5610502 0x120457a4b29878e 0xc2c2408af696f3) (w 0x2df612988a496f7 0x19bc31d8b7b1182 0xd9c4f4871a96f7 0x1c0420083f7092e)) (q (w 0x1e141b1877305d6 0x24143d98abb00da 0xf241e683d314f6 0x12f426183bf073a) (w 0x1c8449988dd0be2 0x230413c8b530f06 0x94c3d34497926e 0x27a606284188e37)))))) (q (q (q (q (q (w 0x18442ac85dd1001 0x2bec38087730f0a 0x5040a388090f86 0x2dec24b83f50bee) (w 0x19bc30a86370c76 0x1c062fb827909f2 0x228255dc2050599 0x94c4584b5384a6)) (q (w 0x130c1e9871a96ff 0x8143d3471b8e4e 0x18b414f82cd04a6 0x1ca43678af508ea) (w 0x9e43808b7f0e36 0x125c1fa84fb0616 0x185431b863b16f6 0x1c0627c85f70cde))) (q (q (w 0x1f3a38dca1b1471 0x5043d44a398506 0x1c6e3f9871b07a6 0x1c2c20c4b81919a) (w 0x94436084189707 0x18545c084968d83 0x1c045bd84f90bee 0x125e33786370c76)) (q (w 0x1c063c787091611 0x19bc31d85df117d 0x228a384c253092e 0x125c3848b7b8bbe) (w 0x1c2612988a2892f 0x17744508acd1151 0x2afa5c0c2531162 0x23125c2c6150e12)))) (q (q (q (w 0x233445e85dd159a 0x2e0631d86371702 0x2e125c3c5dd1189 0x125c19285df1702) (w 0x222a24bc30b0cde 0x18dc44985dd159a 0x2b5a337c5e11106 0x11d43e58b8184fa)) (q (w 0x2e1606f84290276 0x1e5c37f89990801 0x1c9c39087290f06 0x1fbc24382ad097a) (w 0x17ec2ee8b27170a 0x1bfe22185e11132 0x17ec37f85dd1665 0x1784185866f1132))) (q (q (w 0x1bfe2ef88848cdf 0x17dc19285e10cde 0x1e245a1466f892e 0x197431688989667) (w 0x177c4428af708ea 0x1f2a5c2c8870616 0x1b3c166827d0276 0xf4c26187270e52)) (q (w 0x5043d24727840a 0x1fbc5c2829f0e4e 0x18dc4498af70902 0x13ec185865d1132) (w 0x221c2ef88850bee 0x2baa393c4970cde 0x226444985fb08fe 0x1c9c43e863b0c9e))))) (q (q (q (q (w 0xc2c443888507ea 0x177c33784970bee 0x19be1478b40892f 0x125a393c0d10ff5) (w 0x2d9444344978bc2 0x2262575c30b0cba 0x2bae5758af796d2 0x21f4469866d1181)) (q (w 0x24aa575c30b15d6 0x2bac44288bf16ca 0x2d062fd8ad695d7 0x2d244974b6588fe) (w 0x2d645ab8a7b156e 0x1e043c186e30e16 0x1e0618585fb0c1a 0x22643f380af15c5))) (q (q (w 0x26aa3c0c30b0f02 0x11fc1e685590bf6 0x240c48e892b124a 0x197444c4ab79232) (w 0x1f62571c283110e 0x2b8c3e587e70cda 0x2bac0a48ab70f02 0xecc1d686251616)) (q (w 0x1144199837506d2 0x177c2fc85dd0886 0xc2c2f884e70bc2 0x13ec27c805305d2) (w 0x125e24b85f70c0a 0x25342fbc44f0bf1 0x18941d983328f03 0xba42fc841f08a2)))) (q (q (q (w 0x13ec24b80530f02 0x178457b441f89f2 0x253432884f991a6 0x10023c0c41f092e) (w 0x2ade1788611162e 0x229c12985e11111 0x125c31d8ae39186 0x107e20f87810c72)) (q (w 0x186a3c0c78f0e61 0x1832575c493055a 0xa0c05789b7162e 0x17241c785c295ef) (w 0x7c60f8808a96b3 0x2e1620c85d309d9 0x297a5c4c57f0c2d 0x1e325c5c0ff0202))) (q (q (w 0x293c2db47818f02 0xd7c1f485468f1b 0x1e4a2a3c43906b6 0x2b841a54b8d8ee6) (w 0x2e4655c8734971f 0x10925c9c4e30c16 0x12642124b95893a 0x26444ef8402972f)) (q (w 0x2e6e25186289733 0x13bc3058a3f0e79 0x183239ec4cb0ab2 0x2cde2fd8a3f966e) (w 0x9125ceca090831 0x11c42644b9f82ca 0x2e8e1da85a09743 0x2e962c4858b14bd)))))))) (q (q (q (q (q (q (q (w 0x1d042da87730ebd 0x15fc39e4ba789de 0xc4433a473d8bf6 0x15645d3467587ea) (w 0x263a5d3c4cb0afe 0x267c2da4ba98926 0x1ca43a284f09757 0x2a1a388c7110baa)) (q (w 0x13b2543c0af0506 0x1c443604bad8b9a 0x2c5c30746c18832 0x1cd25d7c4070e23) (w 0x29f426d47358ee6 0x2e365c6874094fb 0x2e2a3a1c7630e85 0x15643054bb18102))) (q (q (w 0x1cde3b187369767 0x19343b1c5270bf1 0x2ede05c8244976b 0x18343b8cab90ee1) (w 0x2ee62fd8ab98be6 0x106c5ddc9a30ed9 0x17ca5dec3110be6 0x2eec20b49dd93ba)) (q (w 0x2efe1fa8bbb8be6 0x2642083c10704d1 0x27744c64bc1958e 0x2f160528b9e9787) (w 0x2a862f98aa10805 0x2f1e492857f123d 0x2f2649b83111221 0x3442498bc11751)))) (q (q (q (w 0x2f2e2498bbe9783 0x2e2a333c6670005 0x2f3608c811d00ee 0x17ca5e7c0d10ce9) (w 0x20225e8c6110ee2 0x26fa5e9c8b101a2 0x6bc14d49bf855a 0x2f5626584ee8537)) (q (w 0x10a25ebc3f51541 0x1dbc2f94bd9893e 0x1e5c576841c97b7 0x2f7e2bf85b497bb) (w 0x26fa5cfc26b173d 0x1b4c3684be184fa 0x1e645f1c2cd0da3 0x2f9e1e885b897cb))) (q (q (w 0xc445f4c4cb09e1 0x2fb6563841697d7 0x1872043c0870779 0x1dcc3a043bd971a) (w 0xa5414581b68e83 0x69c0d7829c8517 0x1dce1fa8b98853b 0xa5e2ac82970599)) (q (w 0x19c638286710c21 0x290234bc6d30d2d 0x17ec57547058896 0x22d413e87cc9733) (w 0xd9c56d86d697df 0x15642af86d785f2 0x203406888b495b7 0x200c06888aa97e3))))) (q (q (q (q (w 0x2454178895897e7 0x2fde15d862897eb 0x168a0f8c04d03e1 0xba419b45a38aaa) (w 0x167e2aa859e866f 0xcca19ac2e90669 0xb9c184433385d2 0x64e0b181928613)) (q (w 0x15e22d0c5550b41 0x154c2bd45798aa6 0x6060b081808af7 0x2e8a0c1c1610305) (w 0x19343824ba38aaa 0x15a62a585688e0b 0x62a2b3c54b0acd 0x574116418b82b6))) (q (q (w 0xbe616f82f8845b 0xc7a18ec2e10639 0x5640b5431f85c2 0x16462a6859082d7) (w 0x13322c7c54d0b1d 0x5640b644cd8a9e 0x28de21c8a3682db 0x2faa554c0631551)) (q (w 0x141c5d34beb8a16 0x1cf6283873c974f 0x2e9256dc54b15b5 0x19940014ba58a9a) (w 0xe32f80028ccb 0x692022c6770089 0x1a9c0d2465f8d4a 0x69635581a48cef)))) (q (q (q (w 0x982116c6b30459 0x1bac1b342618d8e 0x1a9e37683668d4b 0xd9a355c6f106cd) (w 0x1bd41b346b38de6 0xe2637b838886cf 0x115a1d5c6f90755 0x1c6422b46c78e2a)) (q (w 0x115e38b84568dd7 0x1332376c72d0999 0x1d9c2ec44cd8e5e 0x17663b485d88de3) (w 0x98234ac78f0d29 0x1e3c1d542618f1e 0xe263c183888757 0x1bc2363c7830d8d))) (q (q (w 0x1ca437546f18f06 0x1a4e36986928dd7 0x112340c6d30d01 0x1dec32f40458da6) (w 0x1a963bd86a48cbf 0xa34cc77d0d31 0x1df433b40038efa 0x1a9e3be86a68cef)) (q (w 0x1a6a342c76b0d09 0x1dac350469b8ed6 0x1b4e3b586dc8d43 0x1d4a36ec76b0dd9) (w 0x1d543a446ed8eaa 0x6963aa81a48de7 0x1a32355c7550d55 0x1c74332468d8e3a)))))) (q (q (q (q (q (w 0x1ace38e86b28ccb 0x1b2234fc6cb0d3d 0x1b2c33e46c98d96 0x1b2e47880168cfb) (w 0x5a1b8c371002d 0x208c00b42e785ce 0x1bde47780168deb 0x5a16ec2dd002d)) (q (w 0xdac00b42e985d2 0xdde1bb801686d7 0x5a37cc861002d 0x235c00b471591ce) (w 0x1c6646d80168e2f 0x5a38ec8bb002d 0x240400b472991fa 0x1cbe47a80168e5b))) (q (q (w 0x5a3a4c8df002d 0x23ac00b4753913e 0x1d9e47180168eab 0x5a3b4c881002d) (w 0x1f4c00b476b8f5a 0x5600a837a802f 0xdea3bdc82706f5 0x441bd400b8016)) (q (w 0xdee423877a8023 0x1bd2365c8470d95 0x211437b46f582ae 0xb7641282dc8def) (w 0x1b72266c15f0999 0x204c37c46dd82be 0x1c5641d87148df3 0x1c6238bc82b0e2d)))) (q (q (q (w 0x207c38e4719905e 0x1ca642987288e3b 0x1cba396c8570e59 0x20cc3a4472f9096) (w 0x1d4e40d87528e93 0x1d9a3aac83f0ea9 0x205c3b44767906e 0x1dae3d0876a8ed3)) (q (w 0x2ef200bc7c7002d 0xb7c56d477b8a22 0x4400a88f88efb 0x60a3c1c96f0016) (w 0x2aa43c7c19d039a 0x2f9a3d0c1910a62 0xd823d6c2050ab2 0x297a3e3c3e90a82))) (q (q (w 0x137c2a581c10706 0x96443d47d389ba 0xc44446481b84ae 0x164c2e148239106) (w 0x7dc16148278a56 0x2232430c6250c52 0x245a440c8930afe 0x22da44fc95b05e2)) (q (w 0x222a45dc2ad054e 0x22c246bc8930a26 0x256a46dc8a90a26 0x1fe246fc9170a2e) (w 0x2422471c8010a2e 0x2282473c5130a32 0x240a475c8a90a2e 0x2582477c91d0a2e))))) (q (q (q (q (w 0x1f2a478c5090a26 0x222a47ac27904fa 0x245247ec8830a2e 0x1a3a480c9590a2e) (w 0x4ba347c2f700ea 0x4bc041812b1762 0x2ec62c9862695b7 0x18225dec73709b9)) (q (w 0x269c26e8be78b9a 0xfdc5684bf9933a 0x2cd41a54ad187f2 0x9140b284de966b) (w 0x102420080a50ba6 0x2ff6507899d17f7 0x83610b820d036d 0xd9a10bc4791549))) (q (q (w 0x16ca5ffc3c30792 0x11ec25e4c018ab6 0x15f423a86249807 0x11e45788216980b) (w 0x302623c84bc980f 0x302e45b82bd0fe1 0x283c4dd89990805 0x303625e87210e3e)) (q (w 0x1872607c4a50f05 0x2682608c2b5090e 0x15fc2764c138642 0xc944b18c158996) (w 0x5438e4c178616 0x130a60cc00b0022 0xac430d4c1b8792 0x57c26e8838983b)))) (q (q (q (w 0x1a5c0954c1f82b2 0x23ec2ac84da9843 0x308e16f82e511ca 0x2fe2612c5fb1765) (w 0x15443044c278ab2 0x2a060728a809853 0x9cc615c5ff0c19 0x77c0f08618985b)) (q (w 0xb8c16f840083bf 0x1a943a58568985f 0x1a9437d4c318a96 0xc9421243d587aa) (w 0x30ce21984288df7 0x30a261ac6310c49 0x6f43084c298a96 0xbd43994c378aca))) (q (q (w 0x9bc6154c398ac6 0x30ee02084f084df 0x30f60f081dd17a9 0x30ea61fc7370ee9) (w 0x164c2e4403f807e 0x310626584da9877 0x22d444d864b1161 0x15442a686169887)) (q (w 0xa8c301861a988b 0x31262f38970988f 0x14a4625c32509f9 0x132c01f4c4d8b26) (w 0x15940de860a989f 0x2cfe59f860a837b 0x6f2628c02f05cd 0x1c520dec56515ba))))))) (q (q (q (q (q (q (w 0x314e00580150022 0x18a431685930cb1 0x315e2198a2298ab 0x314262cc6e90eed) (w 0x232c60c4c5182c2 0x316e30186189833 0xba262ec5970c49 0x1d342b34c5f802a)) (q (w 0x1d642c74c618d66 0x31962ab85ca98c7 0x13fa569c27b15a5 0x443a44c678b26) (w 0x31a649a80150016 0xd6a635c59309f9 0x11c3c183e105f6 0x304c212842b094a))) (q (q (w 0xfdc2004c6d864e 0x18fc4cb862898df 0x31ce4cb862698e3 0x136a63ac63f0432) (w 0x31e63048c779722 0x31d4294859316b1 0x1bea63dc63f0b26 0xacc3564c7d8866)) (q (w 0x32061df84ba98ff 0x14a4641c32506c1 0xf641f08782990b 0x100426b8608990f) (w 0x2bc6578898c9913 0x18dc645c5930c49 0x20342438982991b 0x2d062438b40991f)))) (q (q (q (w 0x1aca3a3c6c30e8d 0x1bba648c48308f2 0x16e223cc48308f2 0xeb41f64c938ab2) (w 0x86410781b6992b 0x15543128976992f 0x326e1e787b09933 0x2ff65fe826b13c5)) (q (w 0x136a64ec5590e65 0xc9c62f4c9f933a 0x443974c5f8642 0x130a650c96b002a) (w 0x2d1425f4ca397fe 0x17f43044b458b72 0xc842568424994b 0xe2c184835e994f))) (q (q (w 0xd841c583f29953 0xd8401483589957 0x32be1848358995b 0x284625e8a110805) (w 0x18a431281f70b3d 0x32c6023835a83ef 0x185a659c57d17a9 0x189a65ac4bd13de)) (q (w 0x86c10881b7057e 0x86e2cb8b0a8423 0x172265bc5990c4d 0x27bc4c642118422) (w 0xd0c1d084c09973 0x32f62c9886c9977 0x137a65dc3c11975 0x158c26d4cbf82d6))))) (q (q (q (q (w 0x30bc46c4cc185de 0x85410581b69987 0x33162c985c516c6 0x1002663c0430639) (w 0x332e39c8cc99516 0x283c2b182f51325 0xe6c2764993934e 0x14ac6624ccd873e)) (q (w 0x333e3a78590998b 0xb8416f834311a9 0x334e24284c099a3 0x109266ac5570c21) (w 0x71c0b54cd7894a 0x164c29484fc99b3 0x2ae62e78ab899b7 0x33763918a9f0be5))) (q (q (w 0x107c27f4cdf897a 0x182a670c61509fa 0xed419a4ce384f2 0x108c1994ce589ee) (w 0x44a673c0510766 0xf3425c4ce98142 0x21ac299887319d7 0x283c38f840105e2)) (q (w 0xfd44c8870b1346 0x11cc1b6846c8a67 0x11ce510877688db 0x33b629e864f0bf1) (w 0x33be2bf85fb1391 0x12e1dc804b0115 0x22e42c825510b5 0x26141298a6510e9)))) (q (q (q (w 0x54c678c85d10b6 0x33d628885f299e7 0x2f6a67bc7970c39 0x21d267cc2f117fa) (w 0x261442e4cfb930a 0x33f62ef8874930b 0x183a67fc559167d 0x174c5d74d018466)) (q (w 0x173c3074baf8b9a 0x1cdc5458787080e 0x29fa203c4db0e72 0x2ebc30784db0b9e) (w 0x113c32885f894ff 0x2f9e5f384da9a07 0x33f25edc99d17b5 0x31d267ec85b04aa))) (q (q (w 0x2945eb4c758b26 0x26744d38be69a0b 0x37c2504be78ab2 0xc2c21244a1887a) (w 0x15b62b685ca9a0f 0x2162684c00b0df1 0x19cc11d4d0b8bda 0x92c2784d0d82ca)) (q (w 0x2a8c20a841b0ba6 0x268c20b4d0f9346 0x17ec55e4d118e3e 0x34564d484be9a27) (w 0x105a67fc27919fd 0x31dc3084d178b9e 0x12f268cc2790ab2 0x33742604d119a22)))))) (q (q (q (q (q (w 0x21ac28988729a37 0x347e2438d129a3b 0x17ec690cad50f21 0x2b5a691c283131a) (w 0x2bec1418d258b9e 0x349e25e8721141e 0x17ca694c6350c4d 0xf3468d4d2b8a32)) (q (w 0xfd46884d2d8a32 0x34c631b85f89a5f 0x186a699c63b1409 0x268c4dd84170492) (w 0x183411a84029a6b 0x17ec69a877f0dfa 0x50c42e4d3587ea 0x21ca69bc85b04a6))) (q (q (w 0x14cc431853d184e 0x17742fc886b0a0a 0x100c43c82370c76 0x1e5c2ed8877134a) (w 0x105c3858aed141e 0x34dc3f680d10902 0x33cc434886707ea 0x94c42e8cfd10ca)) (q (w 0x14ce42d825510ea 0x18941da84f70b3d 0x16e227bc42517ee 0x61c1284bf787a6) (w 0x32ec093812914be 0x1b9c36182271a4e 0x3fc50787210e06 0x1c1c34981190202)))) (q (q (q (w 0x59c14180af0812 0x19cc39b823b1982 0x132c20487070e06 0x149c431886d05e2) (w 0x21bc42f88110a7a 0x21940578505044e 0x19f403d41278506 0xf4c1e48bff0cfb)) (q (w 0x21e427b8475097e 0x26940b481670202 0x288411d811d0232 0x1e2433986931376) (w 0x1564308878b0efe 0x21bc42f812710e6 0x2bc2ee886b044e 0x1fb2093c28310ca))) (q (q (w 0x1f240938cbb8286 0x176c43b85f90292 0x21ac5a58862824f 0x15fc43685dd064a) (w 0x10a418584750c2e 0x26943f680df0856 0x1dfc3c289bb1596 0x21cc43282830c1a)) (q (w 0x18ec43c85fb0c9e 0x49e2ed8877024e 0x14cc09381490f91 0x94c12a885d10ea) (w 0x33cc4348cfd10b6 0x14ce2408d10824f 0x52442e85e119f5 0x29ba5a5c12710b2))))) (q (q (q (q (w 0x2d1a537c4750902 0x33f61028b4787a6 0x10ac21483b30669 0x160418784ec9a4f) (w 0xab42438a769a6f 0x33ec0938a649a73 0x9144d9845c94cb 0xdb42bd81ab03a6)) (q (w 0x540088d0899f7 0x189463885970aea 0x50c409887119f6 0x74c63d857a8aeb) (w 0x1424431824510da 0x100c2f982f1014a 0x173c5078a9f0802 0x12f44d687210e46))) (q (q (w 0x204c438857508ea 0x15d62ab886b10ee 0x11d463dc50919bd 0xb6c63a862910da) (w 0x33ee438881310d6 0x14142848cbd0b85 0x21b40c38bd4997b 0x297c2e38c4d0afa)) (q (w 0x120424283bf10ce 0x12f42618c0310c6 0x2a8c5108c2d05e2 0x1ddc4d3899317fa) (w 0x32f42f9876f0eda 0xb444cb885b0372 0x50c2ba87ed19f6 0x21bc42f881110e2)))) (q (q (q (w 0x15d643588771026 0x32f623a850519bd 0x166415d862b1646 0x15d4337828f041e) (w 0x33cc434881310e2 0x2f461358bd08aeb 0x53c0fd8b470f45 0x1a7c5ff4b4785b6)) (q (w 0xbdc0b584c31806 0x1ddc5fe8c271442 0x1fb40dc85f30ede 0x2f445a382bd132e) (w 0x15d443985130ab2 0x204c437885f10e2 0x21dc679886910b2 0x12044c841b990d6))) (q (q (w 0x2d1e3f6886710df 0x2f4606280d901b6 0x21ca67dc0d11321 0x21ac0dc85130c7e) (w 0x21943e485f30bd6 0x299442e85e708da 0x33cc5a5812710b2 0x34263918a9f0373)) (q (w 0x31406e80e1168d 0x218c288886c968f 0x219c21688629a77 0x1fb43d18481079e) (w 0x2d1c23a8143029e 0x29be5378cba968f 0x15d4182853506c5 0xf3c43988630c7e))))))))) (q (q (q (q (q (q (q (q (w 0x53c07587a307a6 0x1be41df85e708da 0x130c5a38a6f17a2 0x2d2c3e48d09097a) (w 0x299442e812710b2 0x29be679886910ca 0x29bc4d1876d0371 0x29be2438cba8373)) (q (w 0x1fb443b89a510b5 0x1c7c4dd81430bce 0x10aa5a3ca6f097a 0x2d1c43c4b4b8092) (w 0x2f462f38876968f 0x299442e81b9168d 0x33cc434812710b2 0x29961e98cee8373))) (q (q (w 0x6e45a3c5e110e9 0x130a0dcc12710b2 0xb5c1224d0999ba 0x173c6884d3d805e) (w 0x13b26a0cad71a7f 0x30161888987180a 0x49c42c85ed0371 0x196c36a82f8824f)) (q (w 0x350e57f86108373 0x100420180210005 0x1c8412d8a0f0d8a 0x12f406880c9019e) (w 0x50c3f684811a22 0xfd442f8811058e 0x1104433844710ca 0x33cc4348127045e)))) (q (q (q (w 0x49c2288875130a 0x49c22888750116 0x10041788b208117 0xfd425c8721141e) (w 0x219c2408cba8193 0xbc45b78986930b 0x11b40be85749643 0x3cc0a482450f92)) (q (w 0x69c42c866f0bce 0x219443a8c7104aa 0x204c43884370886 0x18fc42d812719e6) (w 0x11d46798869130a 0x95468584528aeb 0x22c0938cf30be2 0x18ec314445390b6))) (q (q (w 0xaf42298875130b 0x21a443384810fda 0x3422229c47519e6 0x110c43a8b6f8a32) (w 0x15d443983cd08a6 0x218c0938cf310d2 0x29bc43c44538116 0x114e679886908a6)) (q (w 0x1dca2bac0d10ee5 0x21940688a6f815e 0x21d4221844910ce 0x114c42d812704aa) (w 0x50c3f681490f92 0xa4c57388768f93 0x1fb442d87c910b2 0x53c3d183cf0286))))) (q (q (q (q (w 0x33cc434808b10c6 0x141453588729977 0x184466f8d2d0aae 0x219c67d886494d7) (w 0x29ac43a84430892 0x1c8438f89a71346 0xa4c33788770976 0x32ec43c87c910b2)) (q (w 0xb543d187ed079e 0x9ac0a7814305ae 0x33cc434881310e2 0x216c229808b10c6) (w 0x32443247c9824e 0x326221844910ce 0x18fc43a8d2d10e5 0x164c63948658c76))) (q (q (w 0x914435886d02fa 0x17cc07985170a22 0x34b43918873153e 0x21944098871097a) (w 0x49c6798869168e 0x1f24229808b10c6 0xf3c0a787a28f93 0x1fb45738bd08f47)) (q (w 0x33cc43487a30286 0x21e442d808b10c6 0x1e8c06447c98f92 0x22c4318cf310d2) (w 0x216412a887508a6 0x22e093885b0f92 0x326202823709bd 0x49e27e849709fd)))) (q (q (q (w 0x261c2bf8aed19ed 0x283c4ce80c888a7 0x1e8e28b8cf88193 0x2bf2045c08b19e1) (w 0xefc2e347c984fa 0xc4420d47ed8aae 0x21ae2898cdc90cb 0x49a436cae50979)) (q (w 0x71c61845218a42 0x2d1e50484ec94d7 0x293c2d94bd18836 0x462527c57f1712) (w 0x2a8c5c24c7381f6 0x29f42024b859346 0x33c617884089977 0x33ce265850709b9))) (q (q (w 0x33de23b83fb1a21 0x308a67cc9a90c21 0x342e472851317b6 0x2352517c29f145d) (w 0x4aa6a2c8e9064a 0x121c3cc8697056a 0x14f46724d47934a 0x18ec2fc862509ee)) (q (w 0x352606f87f489ef 0x35226a5c5e110fd 0x31444e80fb1a8e 0x23826a4c45b0852) (w 0x23ec6a48d4d82a6 0x23ea6a4c4430bb6 0x94c6a54d4f8bb6 0x22746a48d519172)))))) (q (q (q (q (q (w 0x150c29783349a93 0x2b342838d449aa7 0x23cc47d88e51a32 0x18bc2ee887f11c2) (w 0x17e42f086390c6e 0x22e42ef88d91aa6 0xb84221842509ee 0x116c1b982e505be)) (q (w 0x13de6a488ff10be 0x1c2c566ca0f185d 0x35262ef88d89a8b 0x217a6a9ca0b10bd) (w 0xf346aac8f30a7e 0xb7c17085050686 0x1c0c6174d578dce 0x9f405781189ab3))) (q (q (w 0x42415e87d11172 0x34447f87f50c52 0x1a4c4d1841915be 0x236461787070dfa) (w 0x23ec2f085df10fe 0x3ec17182e10bb6 0x227427b88dd08b6 0x21fc2f588e49ab7)) (q (w 0x46430880af0ab2 0x22e447987d104fa 0x1fd431d86370212 0x106456f80d111fe) (w 0x2a2c34989a30f12 0xb8461787070dfa 0x1482084c0fb05c6 0x4246a745218afa)))) (q (q (q (w 0x177c46c88dd1ab6 0x21fa084c89d09ee 0x17840a988b904a6 0x227408488e109ef) (w 0x2e642498bdc8213 0x1f4617182e101a2 0x18aa5eec47f0979 0x2f416e4d5b8b32)) (q (w 0x357e12a887e9abb 0x358e47d8d618bce 0x23746b2c4410df5 0x14245ab88d511d2) (w 0x18fc2f988ff0a2e 0x283c47989a30ede 0x23946178d0b0dfa 0x21fc2f685eb11b2))) (q (q (w 0x359e30282e104aa 0x23fc2be8a2f05b5 0x6846388b23047e 0x145c46a8071155e) (w 0x1dbc10f85f30a0a 0x283c04588f31376 0x23946178d0b0dfa 0x20942f685eb11b2)) (q (w 0x359c6af860511da 0x359e0688532945f 0x353422d8a2f1ac5 0x28be44e810911ee) (w 0xb7c17085191671 0xb8c17089c29a9b 0x358e12b88b89387 0x227408488f7145e))))) (q (q (q (q (w 0x28be0bb82448213 0x35a645c82571139 0x344389cc210e25 0x29d2610c9c30902) (w 0x1d945804d6b886e 0xb94171822704f2 0x52c0a2810e9603 0xb84389841c9adb)) (q (w 0x35144e1441d85c6 0x30fe61f84de8e27 0x35be0a48143021d 0x35ba6b8c1430fe9) (w 0x3e26b9c0f90142 0x1c46b94d7580e2 0x357604f8d5c9ae7 0x99414881430221))) (q (q (w 0x237438987f49aef 0x35ce6b984410286 0x235428b8c3f0be5 0x35dc12281651ae6) (w 0x17b446c82e505be 0x21fc6ae85eb11ca 0x42444e808b04aa 0x32b46574c3f9ad2)) (q (w 0x30fc2ed88f6995f 0x10a41d9842a9abb 0x35ce2a1885e9ad3 0x35de61f85df11ed) (w 0x10a26bcc2270ec9 0x35f62558d7b8886 0x352e3b282271a95 0xb941718c2f0dfa)))) (q (q (q (w 0x35f66be88ff0bf6 0x304c3fa8d4711fd 0x3ec44e843f194e 0x30fc47b8d5d11f6) (w 0x26943fa4d47818a 0x268421288ff026a 0xb8c2fd8d4a826b 0x110c47b49a185ca)) (q (w 0x99c3164d4b987e 0x2840848a750226 0x44c4d088fe8227 0x352c09a8ce7076a) (w 0x351c61786fd1376 0x2364470889d1afa 0x23dc6ae88fb1aee 0x35ea089c8dd187e))) (q (q (w 0x268646e813581be 0xf3446a843f0df5 0x18dc479859f0986 0x6bc13386290c5a) (w 0x6bc6748d7a835f 0x26843fa89a511fe 0x1c8437e89bb11ba 0x23ec4708c2f141e)) (q (w 0x2c1461741af91b2 0x23640d7847511c2 0xc94296838a835f 0x227408981ae9343) (w 0x35dc61f88f70212 0x177447241139aba 0x130a673c50b035f 0x3012674c8d5079a))))))) (q (q (q (q (q (q (w 0x18dc64688e919ce 0xb8c46a8ce911e6 0x33a64d18aa305ca 0x28ea520c6371481) (w 0x178443f828304f2 0x177447285590c22 0x1c846748a4111e6 0x11d45458789141e)) (q (w 0x23fc4e187f51612 0x30bc37e89a316ae 0x6ba51dc2e111f6 0x23a464688f30a2a) (w 0x23fc584847519ce 0x114446a82e116ae 0x268c61f88f71476 0x35744708c2f0dfa))) (q (q (w 0x22740898d7711b2 0x23a42be84ec99d3 0x1eac31b8c8d0422 0xefc1e683cf11e6) (w 0x23546ab8ce919a2 0x23fc3fa8a3b08a2 0x2c245ab89c308ea 0x1c0c4d18aa30dce)) (q (w 0x23640898c2f0dfa 0x209417088e11aee 0x23dc44e82e511da 0x18a2089cd5d187e) (w 0x52c088421184ce 0x28ee31c8211028a 0x1c2c5078c2f1a91 0x127c3fa88dd1386)))) (q (q (q (w 0x1bf251dca3b0946 0x1784661887f1af2 0x28ec47f85fb0bbe 0x28ee47d82e505c6) (w 0x15fc4d88b8d09d9 0x22725c6c2e505c2 0x30fc47b81091476 0x1762084c1131aba)) (q (w 0x17ec17282e3044e 0x28ee6b988d48227 0x30fe21280510851 0x2ce2661c1ab0301) (w 0x22e259cc2df05c2 0x334647f82790c76 0x177c07c811f0185 0x38422185e100be))) (q (q (w 0x33a6002800d10be 0x2e32303c60709b5 0x33a40844b8d8552 0x351e198850099d3) (w 0x18a26a4c04f0855 0xb0a099c6390266 0x1894314859d029a 0x341088133021a)) (q (w 0x22e2099c6390212 0x3440a6841d054e 0x116c25187f5021e 0x4cc00680fb08ea) (w 0x33a446e8109113a 0x136c4cf85b28267 0x9e43388c2e8423 0x17842ef887f11b2))))) (q (q (q (q (w 0x6be47d81af0ab2 0xaf445c841d8bb6 0x128e64688f30c52 0x18ec31781af1171) (w 0xa7c61087f4835f 0x23cc0d786290946 0x237407d889d191a 0x4ce09988e119d2)) (q (w 0x177c46c8d451611 0x4cc23a84a385c2 0x128a099cce911ba 0x19446a8462f88fe) (w 0x23ec66481129843 0x177c2ed887f11b2 0xb8c09988ff0bc2 0x2382099c89d05be))) (q (q (w 0x1cdc6114cc9889e 0x30bc47987030a2a 0x177467088e50b26 0x143c5c64c238bb6) (w 0x23ec47988b90bf6 0x1914326865111fe 0x18a447f4b8d8c72 0x43445c82670fa2)) (q (w 0x35b40a5815308b6 0x176c47d81450fea 0x23a4470800d171a 0x30842fc47d191ba) (w 0x35cc44e88e11992 0x33a409987d111aa 0x354a3e8c89d0212 0x5043d54b8d88a2)))) (q (q (q (w 0x2a8c6024c21879e 0x308467383430dc2 0x270c56f87f511fe 0xb9416f82e305c2) (w 0x23cc11085c89387 0xf3c1e6857d0f56 0xb841a184ed077e 0x1eae67382e505be)) (q (w 0x1c3c37387431aae 0x2e3446a885f1386 0x23a444e8ce911ba 0x28d24e1c7d10266) (w 0x23fc45c8b8d88fe 0x2b7c56386370c9e 0x18dc32188ff11f6 0x22e2610c2e305c2))) (q (q (w 0x17ec15488fb0c8e 0x11fc2bf8b890c3a 0x30840d788f29993 0x2b7c5638cc8835f) (w 0x308447981af11fe 0x1f444e182e305c2 0x33a446e813311d2 0x1ddc2f94133913a)) (q (w 0x6be6a685190dd2 0x35ba3e8c05f033d 0xc9c220842708b6 0x38400681af11aa) (w 0x270e2f68d5e835f 0x5dc474850911c9 0x87c0cf81a10322 0x141442f887f00be)))))) (q (q (q (q (q (w 0x1dba563c5f304aa 0x6bc4798ac7159a 0x4246b189c311b2 0x42644e813311ee) (w 0x95c3898d711171 0x23620d7c8f711ba 0x23dc08481af1386 0x358a084c89d0266)) (q (w 0x4cc47b81af82a6 0x42608488e1113a 0x4ce19481910a01 0x22724e1c2270de1) (w 0x2d405141af835e 0x14242f94acd81b6 0x339e24c845c9993 0xd82580c5fb1601))) (q (q (w 0x13dc47b4ce980e2 0x23fa0d7c89d035e 0x14fc2fc44f79602 0x23826a2c64d1603) (w 0x1b9c28281af1672 0x356422185f91476 0x1fd251dc5df11b2 0x11fc24088ff140a)) (q (w 0x107425188b908ea 0x6bc4708a3b11ba 0x18be31788fe883b 0x1e240898cd10c21) (w 0x21fc4728a8b0ab2 0x23642f085dd185e 0x353c20e889d0bbe 0x10764f8861c8227)))) (q (q (q (w 0x193c31b84f71171 0x176c47d85f909ef 0x10fc08988f30a7a 0x281644e85e110fe) (w 0x23cc51dc4511481 0x6bc470862f0226 0x3552317ca0511ba 0x13dc43f4a058226)) (q (w 0x190c47d889d0bc2 0x28142fc811311e6 0x1b9c3d588e889ef 0x1bf43818c231546) (w 0x128c23f8c2f11fe 0x18bc46a885f0a7e 0x2374610844911b2 0x238408988f30886))) (q (q (w 0x44e44e84f7035e 0x30fa0d7c3d90b91 0x19416e44a388ea 0x120425e44f780be) (w 0x1eae19a84248c5f 0x2372470cd611139 0x672389c8d90e26 0x5dc47488fb8322)) (q (w 0x2b1c4798d0b0a1a 0xb742008a0f0ede 0x2d405e88d909ee 0x227416f82e30182) (w 0x13de282811311ee 0xb7456685ed0e25 0x2354474821f1552 0x145c28487f511e6))))) (q (q (q (q (w 0x5d447281430a26 0x227427b8245145e 0x42608988f70212 0x23a4038818f1569) (w 0x145c28488f311aa 0x19bc2f588e50a26 0x23dc47688250212 0x44c47b8d630226)) (q (w 0x1002084c85f113a 0xb7c17184f7955a 0x2362389c11311ee 0x357c08487130bda) (w 0x238444e811311ee 0x17ca084c11311ee 0xfa41b141138a2e 0x1fd603883628e27))) (q (q (w 0xa6014802d01f1 0x12d242fc2630c25 0x127c312489d86da 0xda41ee821a91ab) (w 0x5438c421b8c7a 0x238649180110016 0x1c62083c2bf020d 0x1682472c0b5017a)) (q (w 0x82452348e983da 0x63c105819e91e7 0x28165828afa91ff 0x290615782b314bd) (w 0x62a523c5fb1359 0x2b1e27684f103ca 0x2c162ac8bdb09b5 0x21a59cc55f0c11)))) (q (q (q (w 0x17ec65a408787b6 0x308e2878d369843 0x334605580b10ccd 0x2582673c46119cd) (w 0x3282685c5110a32 0x1832650c96b0016 0x183269bc5fb0506 0xf3c2604d4b8502)) (q (w 0x353e1cd831e9a9b 0xc445f58a090835 0x35462a188109413 0x20426a9c9951051) (w 0x2e742784d558a5e 0x35566aa883c973b 0x13c26abc4870979 0x35660af815b0622))) (q (q (w 0x156460f8b910c11 0x2f6c60f4d5d9072 0xbc426f4bdb8ab2 0x2efa6afc15f02b2) (w 0x2f437a4d618902 0x1b4c3a84d63816a 0x28a651484169adb 0xd0a6b8c2571031)) (q (w 0x2f41224d738706 0xef61de84ee9aef 0x57c0ae83f50de1 0x2e24290883c9af3) (w 0x11fc30b4d7b8c2e 0x35c44264d7d8bf6 0x63c0cb4d718bc2 0x5d4122866f05aa)))))))) (q (q (q (q (q (q (q (w 0x55c06d86f500ca 0x358c6b8881d1086 0x145c41c41578662 0xf3c5678d7f8bd6) (w 0x11d40a780570f3e 0x54c41a842901f2 0x21346b8881d1ac6 0x17ac41c479f8bc2)) (q (w 0x10dc41687a3159f 0x179c42881570f3e 0x20a418585e1109a 0x55e4088331064a) (w 0x26744168d5f159d 0x21342f985ed0ede 0x17844268d7f0bc2 0x12ac1c5800a8f3f))) (q (q (w 0x17cc42a8505094a 0x1c8c4dd8a9f131e 0x54c41a84bd0e3e 0x11d43f486f500ce) (w 0x109406f80e101b6 0x1e7c41484411446 0x213440c884302ae 0x20742f388510bc2)) (q (w 0xf3c26141579ae2 0x20e42ac8c1e8deb 0x358e2f6882c959f 0x35fe31f85931645) (w 0x21545e081430fd1 0x17ac2f6882d1afe 0x179c4288843043e 0x1c455781571062)))) (q (q (q (w 0x20743cf88290a62 0x55e40c88111ae2 0x212441c851317b5 0x21342f3885102ae) (w 0x20e20abc5eb0bc2 0x55c41e85eb1992 0x1bc23cfc5e1109a 0x1b6c35385fd07ee)) (q (w 0x17b441682f1063a 0x2084000815d0826 0x137c60f85631082 0x21440ac876f133a) (w 0x13c427783a30bce 0x57c3cf876d1546 0x20f42f588390a12 0x56c2f0884d02ae))) (q (q (w 0x17f456085908003 0x210441081a30bf6 0x267460f85590ac6 0xe8c2f388510ede) (w 0x1db455184f109de 0x20e4284815f0f3e 0x21340ab883d0bd6 0x358a0abc15b0bc2)) (q (w 0x441881571af2 0x2062000c79f0ede 0x177c426815784aa 0x68e4168001102a) (w 0xc7627f83b50665 0x55e00081571029 0x20e460f85591091 0x1e7e28285390a7e))))) (q (q (q (q (w 0x20420d7c597035d 0x55c42645978f3e 0x1e7e6ac8d5482af 0x20a23f4c2531039) (w 0x16b46ae48219aa2 0x11fc6be8d7b0972 0x21063c887210bf6 0x17742288d531071)) (q (w 0x210e42a863b0bf2 0x56468188351082 0x94c40a48358346 0x17ec42148418002) (w 0x210440e88351af2 0x338241ac1a302b2 0x20f442a88418b26 0x2a8c3b28beb0bf6))) (q (q (w 0x20e44148b130dfa 0x56c2fc85dd08a2 0x68c1fa815f02ba 0x205432787e882b7) (w 0x20d4424815b0002 0x5764ce859682b7 0x14140ae873f0f3d 0x56e0ad882102b6)) (q (w 0x20540ad82551099 0x1c4a0adc8190002 0x94c40c415d889a 0x20a46af88388347) (w 0x21442ed81568b2f 0x1664145415b82b6 0x1fa623a8c808f3f 0x205240cc5271081)))) (q (q (q (w 0x2dda0d1c0010346 0x193c0ad88310a7e 0x208640881a3103a 0x141429c85430b2d) (w 0x357a2cbc5df105a 0x20b441088490a2a 0x10fc41c88290bbe 0x56c41885f90bba)) (q (w 0x15642ee8838906b 0x215442885fb0c12 0x165c41a863b0c8e 0x1ae439b88211092) (w 0x68c40e86730f16 0x5243e245979022 0x150c41482f1150e 0x20b4000881502b2))) (q (q (w 0x2a2c41c85970bbe 0x21242ee8acf0e72 0x176c42885051042 0x640881a3103a) (w 0x1c419282eb06bd 0x2044414883d09c2 0x1e1428a85070e6a 0x15642fd86091aba)) (q (w 0x177431d883910aa 0x110c2ed85f910a2 0x56c418815f02b2 0x600088211092) (w 0x600081a31039 0x12f20acc0db1445 0x40ab415b9442 0x55e17286dc8003)))))) (q (q (q (q (q (w 0x12a0afc2e50999 0x18c45d8404b826e 0x68e06088e4826f 0x2fa20acc44102b1) (w 0x142462742e58a12 0x138621f89a0899b 0x30522cbc52b11fd 0x14543d646b98a0e)) (q (w 0x1eb60068d268dbb 0x1e8210dc3750435 0x10cc63647a1800a 0x20460168d3c8f8b) (w 0x2c1240ac47f1a69 0x2b4347481d8a26 0x6f60dd81bc8d1f 0x114a3d0c0630f41))) (q (q (w 0xb4654445388fe 0x1c2c602402d86be 0x2e940ab48218e7e 0x7240f3825f0d52) (w 0x30a4304898d0c2e 0x269c37886c70f2e 0x2644c8870b15da 0xfd4084822b0196)) (q (w 0x97c35441578002 0x263430b81c903ce 0x269c3cb8c290c12 0x34c20c870b15da) (w 0x1a0c342865b0626 0x31fa115c0010212 0x18244c681c904be 0x2bb44d387971852)))) (q (q (q (w 0x1aa2414c0010e16 0x1dfc62286090392 0xacc37887650f22 0x20b6000824d04be) (w 0xd9c05981170dd5 0x269c3788c290462 0x20b430d87910f2e 0x1054186831102be)) (q (w 0x198433286671052 0x4115810901a6 0x115c08b81028457 0x1d2c2b385850d66) (w 0x72412f82b30cbe 0x30a4304898d0c2e 0x20a44d387970d1a 0x26443858aed158a))) (q (q (w 0xfd408481570456 0xbb417982f11782 0x57c3b241038002 0xc44065824d0cce) (w 0x105420b898d0626 0x408489a31376 0x18340818402822f 0xbcc08b877f0dfa)) (q (w 0x163a081c3f505e2 0x1abc3ac815f0ab2 0x97c15981c90bb2 0x18341868311049a) (w 0x263430b8c450c12 0x26ec3c48415082e 0x100437e8a8b1346 0x40e00083f50206))))) (q (q (q (q (w 0x45e05880ad050d 0xfd41788b8f0801 0x57e00081b882af 0x6e61e685591a85) (w 0x132c115c31109d9 0x9364a98c528463 0x2a0a143c5d31541 0xace21584290766)) (q (w 0x115e00680050185 0x136a2ecc3110831 0x1bae2e982ef0ab6 0x269c5078b2d0801) (w 0x18340108ad28eb3 0x269c50784030802 0x1a0c05948298002 0x3422341c0010cb6))) (q (q (w 0x120449e482d879e 0x11fc4074831890e 0x2442418c8310ffa 0x20d647389550a2e) (w 0x34424982b51561 0x124c15a8bc29073 0x210656e8bb2907b 0xf4c487820d0f5d)) (q (w 0xf3c488420d879a 0x71c2b4484387a6 0x21262e984df09b6 0x4400580150ed5) (w 0x27b44c8484d8f72 0x7942db48518972 0xaf45cd41dd83ba 0x239613d860c90ab)))) (q (q (q (w 0x239e0278053084d 0x23fe0238049084d 0x297a3c6c78d0c39 0x137c26e83830aba) (w 0xc945cb49a18002 0x1b7e36f831e93db 0x2e2a541c00116b5 0x45e64ab18002)) (q (w 0x2b3e0008ba49583 0x196a3e9c0010fa5 0x4001465b8002 0x2b460008ad08007) (w 0x1982333c0010ccd 0x433246618002 0x1ab600086ac8ccb 0x1aba569c00115b5))) (q (q (w 0x435446af8002 0x197e000865e8d53 0x69233bc0010ced 0x452f41a58002) (w 0x29060008a4094bf 0x172a000c00119a1 0x14fc5b34adb877e 0x112421b893895bb)) (q (w 0x2cb62f288b4960b 0x253a5adc5af097d 0x25925b3c52f0a72 0x22c25bbc5db024e) (w 0x1aea5c5c8b50c86 0x136a5c7c48702b6 0x2d9c4858a5f05de 0x153469c85850b56))))))) (q (q (q (q (q (q (w 0x186c30185cd042e 0x121c156861d03c2 0x16ae2a1852f0a0a 0x94c102806b0f4d) (w 0x110c48c4b9b8116 0x18742be8b76974b 0x24625e6c487131a 0x112422189d5130e)) (q (w 0x2e2e5c585f897b7 0x1c7c4d18c0d17b6 0x6845cd8bcd097a 0x94c12c898d1332) (w 0xab424381fb0116 0x16142c489609737 0x26742d588b0979b 0x2e6c29f84bd0e42))) (q (q (w 0x8ec0b281090376 0x2d44129808b171e 0x228a5a8c2ad090e 0x1b3a5c7cb8b0892) (w 0x2d4416686cf82b6 0x35325a8c2ad090e 0x2d444594b9b890e 0x22aa5a8c25904a6)) (q (w 0x4b25edc8a90a12 0x41401cc12b0072 0x301612988b297d3 0x19943564c0d84b2) (w 0x1994351818a982b 0x307e04b803f0d47 0x4bc04c803b0d45 0xee2758c1f0256)))) (q (q (q (w 0x1a1c08280d70255 0x42433080030d12 0x34e42d58b768133 0x121c4c6861d0afa) (w 0x2a2c58940d7855a 0x24443e984eb8e72 0x14e42a18bcd12aa 0x784282853f0a5e)) (q (w 0x163c33087508b57 0x261c56f83a30626 0x26434a8aee8d0f 0x26605880ab015e) (w 0xd1437982f10a35 0x41401a868b0692 0x1a5c5658039025e 0x1624260872b0e46))) (q (q (w 0x121c1d183a9073e 0xbb41c48720873f 0x7040df84bd078e 0x69634581a50d56) (w 0x13041df8add1169 0x41401c86950e3e 0x1a1c04c839f034a 0x17c42a6857d1332)) (q (w 0x2ac05781e103f6 0x18740848af30162 0xf409741a5890e 0xbd428e803f09e2) (w 0x1aac2c784010076 0x41434586ed0de6 0x1a5c5078aa30072 0x12f439587210e3e))))) (q (q (q (q (w 0x2dda01cc1e10a9a 0x173404c80390b12 0x2c405580af0be2 0x85c30d86030212) (w 0x26344cc861d0afa 0x4b201cc2ad090e 0x1a5c0828201010a 0x1cac33f86890d52)) (q (w 0xe8c02084bd0cc2 0x69401c8adf082e 0x15344cc85ab1162 0x2bc0f085cd131a) (w 0x42457980b10156 0x187410b861b0c06 0x199201cc2ad090e 0x1ab434b868d17d2))) (q (q (w 0xe45ad82030e56 0x153405780ab0162 0x42430d8603042e 0x121c156861d03c2) (w 0x17c45828ba48073 0x1c844ce80d68077 0x4242d782030982 0xf624382ad0c3a)) (q (w 0x14bc2a18bc912c1 0x104c56f8b8f0a7e 0x2e2c29f88b0810b 0xf457980850076) (w 0x22c36782cd0072 0x121c4c6899904a6 0x8dc6068b51055a 0x1c40d0403996a2)))) (q (q (q (w 0x176c45a403d8a86 0x1e5c5108d56810b 0xf3c3df40398072 0x7342e24099922a) (w 0x141c1de40d783a6 0x62a082c4cb0afe 0x16da0c5c6a90d42 0x11dc50841a5879a)) (q (w 0x2c0088766837f 0x1702100c945002a 0x3082101c57107c2 0x199c1b3421788fe) (w 0xf041868342846f 0x8ec2698bae8713 0xf3436b439f8baa 0xef63cf8d288753))) (q (q (w 0x9e0cf80270331 0x280a260c1631661 0x146e07088e711fe 0x351a06ac00301a9) (w 0x25c341451d8322 0x100c1e08ad08ae3 0x16ae17682f31a12 0x170623e84770ddd)) (q (w 0x2a33fc1e10b1d 0xbb411b46839932 0x2fc22384108d0f 0x941ad46898606) (w 0x21c2012c3030822 0x954457468b8a5e 0x21c2351c96f0d1b 0x144c355c96b043e)))))) (q (q (q (q (q (w 0x1bb628c86aa8d9f 0x88e3dc822312d5 0x13f2379c51f09fd 0x1e7e2aa84ff00a6) (w 0xc7a0cac19510e1 0x2efa18fc6ef0da6 0x17ac4a947d381a2 0x1424518887091ff)) (q (w 0x40a501c1b50362 0x12ca081c5fb08fe 0xdd44bb8c99057a 0x1a344484a3186f2) (w 0xa0c2ac84068d1b 0x2b762ed8972880f 0x28c256fc25512dd 0x80449a83f508a6))) (q (q (w 0x113c2218923121e 0xdd41b7844908a2 0x1aaa229c29f06f2 0xf4c68446ab8a1a) (w 0x2bce2fd89b09463 0x18644c6848d159d 0x2d4610b89349663 0x189a5adc56114bd)) (q (w 0xc2c35c4b778c76 0x2e3e2f389729717 0x189a5d2c2551121 0x17b45d24bc98aaa) (w 0xdd468d8200979b 0x18b25f4c37906de 0x2ddc4b78be908ea 0x190410083d30aaa)))) (q (q (q (w 0xde41ba884d1792 0x87c4b5821d06de 0x2ddc4b786ab10e2 0x1a325e4c55505a2) (w 0x176c4b74b8f971e 0x33ba5c7c973171e 0x14e41e8824d0ab2 0x282c2fc890f0a0a)) (q (w 0x2fa61bc837506de 0xd0a606c5fb1685 0x30341264c1f8622 0x16dc3ae89a70bba) (w 0xdd41b7850f07a2 0x802627c57f06f2 0x243c225843f16a2 0xdd41b78be9189e))) (q (q (w 0x25125a8c57f06f2 0x1d844fc83d3089a 0x25bc2bf85f30eea 0x5342384be996a2) (w 0x254c4a285e90992 0x11d42ac83bf07a6 0x1d845c48bdf13f2 0xdbc3b687751376)) (q (w 0x17ec302857f06f2 0x25bc3558be90be6 0x25ac5e4897716a2 0xdd410e884d043e) (w 0x7ec438836f06f2 0x2a7c6954471971e 0x243c1e889f90ebe 0x7ec5a8896f08e2))))) (q (q (q (w 0xde41ba821d109a 0x25ac5c7857f06de 0x2f244bb8871043e 0x14b42fc447185b2) (w 0x257a355c47112be 0x17e23afc4710d16 0xccc4a286510876 0x1d7c27e879f024e)) (q (w 0x11c44af83750aaa 0x194422586aa8ebf 0x1d7c2968127128a 0x1aae238895f0aaa) (w 0x88a36fc6670dbd 0x6d4423820d079e 0x49c100420d921e 0x1b3c2f942239a06))) (q (w 0x22bc2f58ba48d9f 0x88a367c6cf12a6 0x1554367896f0d16 0x257c1bc837506de) (w 0x88c35146cf88e2 0x15541b7837506f2 0x351c47112be 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089819494550180372486),(1,1769950938648330244),(5,1053962173398220933),(8,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(18,66498890031625530464845957),(19,1044931881915957381),(20,118760477474949),(22,574473094970082794893888102536),(28,4685909879624235917343),(29,136903760986196),(30,1121506819946389668),(31,13208337187768711176199),(34,130868802688602808906743815),(37,122607224676495),(66,16711122998),(67,71939277553794800009076881),(69,168),(76,9298059812248247607377),(100,1032473428562000832011971362869),(106,19949268407121976427069444),(107,8892402627796626940069),(129,38388006895679902000422967),(130,38387564200851427920691238),(131,1148521271623147677),(132,67),(137,206716307021897),(139,782403796863485137507091390469),(147,1121527164670107745),(153,1044962120633229447),(154,136904097587359),(155,1148557009375518910),(171,31435797944143150066507784),(172,127008023060627),(173,28790497374),(174,8892375602350102446216),(175,247610980104290664207699984388),(181,1315079681447600132),(182,1315106069726666756),(192,1026915284316102788),(193,1026919682631049348),(197,32038674285319895036256262),(201,126455515504774),(202,129208254079143),(209,99515802632276),(210,111225344864159682557190192),(215,77380661380308926490812592),(220,4612194980717128130620),(222,114861087508177387602190381),(223,3579078225700204462100),(238,13577312602188096593959),(239,1720444884831576111),(248,113260906135695),(251,9445881515601102094542),(256,1008926177124515936),(257,77380587593335931865243849),(262,8670870540683714502737),(264,279807698323500494243930701892),(267,572025879535558743),(269,77078319244940828349309135),(273,616566079210716148911406940353),(277,108202919607636519910301769),(278,14905230450026009223186),(280,108202919607636520111628361),(283,262470492037476332790507159556),(294,1026940575633997924),(304,124826092160020613624643610),(311,208915598417979),(323,544992736160948244),(325,9335106449725394895010),(326,8633927506343123763357),(331,37783101282017120721797168),(333,9298023808193663434908),(334,1135011022027219100),(345,76775054659769702089449622),(366,80273342496835),(370,13208413748962578186278),(371,887298196832829572),(372,896305396087570564),(380,11953940561512800755716),(388,1026937276964839556),(398,70126220897290830721892486),(399,2150187984958800258232302042628102),(409,963883583378350214),(410,1035941177416278150),(411,1035945575865442438),(435,15053020595190753755202),(437,923326993851793540),(440,932334193106534532),(443,986377388634980484),(445,119860593524899),(452,99135754568063921825587268),(453,8560262140434176327816),(463,6247291673463565619083815078502420),(468,153825244147689483557369369362417890902020),(469,124825649582289029129879566),(478,631425893486019157450286407842),(490,2271892346101135253292025345753104),(515,20771479603946580317128939724305834004),(526,4685968444013859700798),(527,1121523314164293758),(534,8191327264457543041159),(553,633900564417332813292796518503),(555,954862087519248519),(564,7969952819276588228756),(566,1135030266232471708),(568,129205569724519),(569,3088737),(572,119688342092277903713206338),(587,1121523314164293729),(592,15101255839),(593,118761685311583),(596,1148548761561579679),(608,8634116660276118233255),(614,13208413748962577801223),(624,9187518998432538239112),(629,1607840598013395017),(635,544992735221399620),(636,139654688407678),(653,8191327264457542975623),(654,1044962121572753543),(656,1121523316177100897),(665,436896998113927190),(675,41210733388109899868707539066578862216),(691,13429734148748914294828),(692,13429788193594314162220),(693,77380587593335931865440432),(694,77380144830940816776732848),(696,19949194611138482535448580),(698,3468379745757912358932),(700,1080994217999302828),(701,1135037413527748780),(711,13503521126143398363182),(712,13503584177088541343790),(715,1085494515534733448),(719,1080995317645164718),(720,1144046262788145326),(721,1144045712428351662),(725,462804125736105495997602961172577650900998),(736,119687567288493311217205314),(748,12618036865013211799574),(763,140754200363233),(771,881451091441421184915596673085),(791,193520556761119),(813,1751936540138848260),(814,572010484829167686),(815,1751958533056086060),(816,1787965337157812228),(817,231452902572052),(818,1823994134176776196),(819,1842008532686258180),(820,9924825742699498405954),(821,1878069772278440037),(822,314474552673922235021151223861),(823,8633945525140149616802),(824,187475122028604),(825,3547445),(826,3800421139085892173844),(827,1769972931565568044),(829,13134568226422340083780),(830,15089778950056423038980),(831,13503521126143398363185),(832,3547409),(833,77379443791602976377839742),(834,3252501),(835,17614096571487847391846150224063021060),(836,120960574890117),(837,136904970150119),(838,15772057721),(839,30528513261090074024615941),(840,3514653),(841,3547421),(842,3383583),(843,3547423),(844,3219749),(845,3252517),(847,3350821),(848,3252519),(849,1058473468734349365),(850,14352044320389790793794),(851,14499618272979467206722),(852,1783483730447679532),(853,136904969822385),(854,1819512527466643500),(855,1842030525603495980),(857,14942340130748496445506),(859,1391681010038964244),(860,13208440776058035019846),(862,1026930671908069381),(864,2109625640725028670359478737354774),(865,3547447),(867,15385134048311459332122),(868,3350845),(869,129202415255684),(871,206723958186161),(872,3547457),(873,3252551),(875,2150183033198643116711202311913476),(878,111225787599526599590420497),(879,252563344724350999821138575364),(882,139650929770526),(883,3481929),(884,3514697),(885,107598567378292547061915721),(886,8670839006686471856201),(887,14610298737421724516418),(888,1878068121400131634),(889,1085498367584018598),(890,193520556646417),(891,80273342496875),(892,92368775725188),(893,1040453574210543817),(895,136901277941812),(896,1860038328989687878),(898,136905372737737),(900,116553870221365),(902,14020088513050473570349),(904,1535796200598241340),(905,72846340934460285912645768),(906,1026900988382969956),(907,900800198816596040),(908,954843394345042004),(909,475403130819050349036222980126),(910,864771401797632064),(915,7822131103828367826967),(916,1134987379439861884),(918,1143994578694602878),(919,1080944183911415920),(921,15385071003414905397316),(922,3449189),(923,3481957),(926,38388006967746293205008422),(928,3449191),(929,3481959),(931,2941239),(932,963850593599782998),(937,80273342496822),(938,1035908187637710950),(940,15385147574503101579341),(944,3481969),(945,1153058409979633880),(946,1860053722890649650),(947,1008886589873487968),(948,810728206269186100),(949,657604719426961424),(952,3121529),(953,423386199433068564),(957,4464575988282216226838),(958,309519165997544756919897989124),(960,3137893),(961,1117012568181407864),(966,314470926191642825358326612016),(967,574473093641759578005508784260),(976,8523422693281852891271),(977,6678284371163511169097),(981,69521425955105635424600198),(982,8486475169636828758163),(994,631424382328659081766752018552),(995,72846082639502610793832584),(996,1711437685778292765),(1000,1044931881915957383),(1001,36573843389496063554936863),(1012,193529013477473),(1014,9445818464103182475345),(1018,8560262142083443753129),(1019,711649014467035166),(1032,1157533419083047045),(1034,38388006895679902000275509),(1036,140204444623079),(1037,12080586817),(1038,4612231016111485501508),(1040,8438116297492067398187389888905289),(1041,8486403092793753395252),(1043,77380661380311127124476073),(1044,4649875535349972475854475179078625561311068166),(1046,544992736026632209),(1048,1144031963700273247),(1050,1080989268317249641),(1052,14094852773211485429791),(1054,38388007003775639040221215),(1056,7708197100478707265419444872511524),(1057,1080973868241920017),(1060,7383678546518012172228435154403396),(1062,981897982155816976),(1064,3579091736499086557206),(1066,1153061707440464031),(1071,9445872506202152755387),(1072,9445881505702947012766),(1074,12618036868861838041110),(1077,194071923400805),(1078,572024229395677246),(1079,12618009843415648559126),(1088,8855473082259450224692),(1102,9371954918370355814558),(1103,9371972920119111884869),(1117,139642339319839),(1130,1153061708313141463),(1131,8855464075059792781364),(1133,1080989263015518262),(1135,9371972920119112179817),(1136,981901280825409620),(1137,8412616104406569263134),(1138,1711436586065338413),(1139,999917878961823879),(1140,1144046262788145329),(1141,1026930674324283446),(1143,8412670170691841892436),(1144,1080990362527146085),(1145,8633945523490613698722),(1146,810733703222796349),(1148,1116972980930379896),(1149,8560329674634894049415),(1150,8412616116501197168692),(1151,15772065892),(1152,9298185943824139755625),(1218,1148554809076883646),(1219,12618036868861838114889),(1220,12618036870511105556559),(1221,1080990362527146038),(1222,1720444885033271358),(1223,14093884498192558907423),(1224,1540282755446382614),(1225,1878069770868924493),(1226,4612194980716322824228),(1227,9408893426020367302818),(1228,1720444882952806462),(1229,69823140833611887920095368),(1230,3416421),(1231,3023205),(1232,3969686470582679748221268326546125840978395172),(1233,3383639),(1234,14093884498192760234015),(1235,3416445),(1236,3121505),(1237,4612235516962065334352),(1238,563017030879158366),(1239,4612235513113774637133),(1240,14093884496544566927422),(1241,102265185853589),(1242,1540282755446104086),(1243,186922815889428),(1244,122060287959199),(1245,3383679),(1246,3137917),(1247,4686035992508765798431),(1248,83021986971678),(1249,15385134050509878386741),(1250,12617964806318856790047),(1251,3121521),(1252,37783433377478385121165392),(1253,136351589564536),(1254,12147720312),(1255,1157562001754161216),(1256,13208364209916567396422),(1257,136903760969800),(1258,119305065365576),(1259,136903761068104),(1260,119305065463880),(1261,977380080823631924),(1262,25703686248),(1263,2810197),(1264,18135842874291025357209612),(1265,1878069769795043388),(1266,1157565308677881920),(1267,1157562001888608320),(1268,1540314091527749702),(1269,12952797214),(1270,8523409192380991725769),(1271,3137889),(1272,210562987049040),(1273,1148554809748234456),(1274,228704928907344),(1275,187473242865744),(1277,235851754487888),(1278,119303454769224),(1279,6442975262),(1280,123707943551006),(1281,8670784956893873643623),(1282,3579091735399373381661),(1283,1157494381789249600),(1284,31133566520765789206003734),(1285,1153058408301666473),(1286,13134550210373355077668),(1287,3416405),(1288,436900846606368788),(1289,1049444274347475008),(1290,197368847515728),(1291,188572754493520),(1292,27918082128),(1293,3579060210201847570461),(1294,1589840494832894014),(1295,1044962121573015718),(1296,3514721),(1297,1040450275608436886),(1298,1720444885033402462),(1299,3449173),(1300,115465033918161135642271766),(1301,3579091735399239286804),(1302,977386678698704960),(1303,1031427680908943508),(1304,544997684298915857),(1305,14093884496543291547703),(1306,14093884498192558989367),(1307,9408852905719019782279),(1308,7084252354570109820981),(1309,140204444623049),(1310,106113475526684),(1311,4612235504316674703380),(1312,2576128490155799620174094440783916),(1313,81919253839900),(1314,86321662427166),(1315,572025879401341022),(1316,977380083239551028),(1317,8117540287063462060180),(1318,900801844728102964),(1319,314473646385435442613838397520),(1320,136901278269492),(1321,16711122996),(1322,1116974629257904180),(1323,16979525716),(1324,139100301197364),(1325,16979230772),(1326,1080945831702069300),(1327,262470492037476332793191841836),(1328,16979525684),(1329,136902620020788),(1330,314474553079800153585719451665),(1331,9445818439365111021737),(1332,7933005284632488460420),(1333,307042983687519092713074475045),(1334,116558769324096),(1335,3468379745757778124822),(1336,702609372706209815),(1337,945888953394594153323787960340),(1338,140202229817503),(1339,14093884491596093440062),(1340,119310501478486),(1341,119305065381960),(1342,12581165904211053658180),(1343,7707625167042290613441295746039828),(1344,972895730502197383),(1345,63473212966840620113051787592276123692),(1346,4686036006804967432272),(1347,841892318614237775160523653149),(1348,436895898468384788),(1349,3514709),(1350,123707138244660),(1351,98962489475124),(1352,116554675683392),(1353,123709420126272),(1354,117654187327552),(1355,8892375584755768656008),(1356,10536878144),(1357,10536878110),(1358,127554691555464),(1359,3449209),(1360,544992735221399572),(1361,3383655),(1362,1720444882952871998),(1363,905316444773875824),(1364,1040442026653720711),(1365,77380144857964063808397509),(1366,22885113960),(1367,8560158544446727987336),(1368,2150128559605231334346751075393563),(1369,77380144857964061660651685),(1370,8892235973167320187016),(1371,37782916814587380084842556),(1372,563016480854794300),(1373,11806425149670295044113),(1374,4612235510914549719069),(1375,9482747966750613733440),(1376,386578382675346380550001040468561434411025),(1377,2271904730338006202848682145497134),(1378,3449175),(1379,886453928013460644046087569414),(1380,1724930340168548422),(1381,3449161),(1382,118209647952019),(1383,314470321470415540720478142508),(1384,262468981064678267941168398340),(1385,389300641935232441916208542080267184160785),(1386,229256563998780),(1387,563017030140936252),(1388,563017030140821564),(1389,9445818463007429492817),(1390,16712032380),(1391,136355212877877),(1392,2793801),(1393,136904231616608),(1394,1589840495638200382),(1395,4686035998007330529311),(1396,3121495),(1397,14093884496542821785631),(1398,3514711),(1399,27649646686),(1400,572025878663118910),(1401,14093884498193834369086),(1402,436900846740586566),(1403,4612235505416387600413),(1404,208915733127276),(1405,1531270608053510173),(1406,208915733127228),(1407,25569271888),(1408,1153058409979510953),(1409,8412616123095850721344),(1410,119311306784854),(1411,1080989263283986486),(1412,1540282755446382662),(1413,5192920853161189796119410466488524),(1414,9445818464106941120621),(1415,1585329197751713809),(1416,1040449724777824310),(1417,1531279404348096585),(1418,23624032353),(1419,3121493),(1420,209462669901844),(1421,14021056788617746677780),(1422,1153027620096827559),(1423,9445818464107210014801),(1424,31133566520765790011670601),(1425,5192920853161189796119410466226348),(1426,8855464086055177527368),(1427,8412616116498780954676),(1428,1585320401457225801),(1429,1026930671908069430),(1430,14295203894),(1431,6641476438213530296372),(1432,519972560685230346670207241320874834755615),(1433,1927609368179515493),(1434,3837359660480806289416),(1435,4686035991410395021332),(1436,1711436586065731661),(1437,4612235516961259929620),(1438,1855551773201834004),(1439,940942028867007175288410374204),(1440,572025878662840351),(1441,1711436586065731685),(1442,34156139369260889317965872),(1443,12654961887705280823366),(1444,99136086627470547662479430),(1445,972895727079465095),(1446,2924873),(1447,900799097895395409),(1449,109955995148341),(1450,572010484829143110),(1451,12618144956902162473030),(1452,9445818464106941358256),(1453,20771479616327491572077834781940203566),(1454,7822131125819473125460),(1455,3579091736498750930966),(1456,118761684983831),(1457,1148548761762881695),(1458,572025878663061564),(1459,1121524411662123108),(1460,139646432976949),(1461,1135012667535581237),(1462,139646432968734),(1463,544997683829014601),(1464,963875879145365557),(1465,9482770505089715929152),(1466,140754200363209),(1467,1148554810150625470),(1468,436896998114246687),(1469,16710795318),(1470,117653516066869),(1471,131948912058421),(1472,4612235510914549817373),(1473,1873545279245434902),(1474,124825649627337670324174870),(1475,136902083379264),(1476,14093884496544566927454),(1477,13208765042928458195045),(1478,115457101809195093984813111),(1480,3121509),(1481,309521886043808464727020372004),(1482,1013428677844263110),(1483,1013430327178879174),(1484,14093884498192089227295),(1485,12987079838375413538833),(1486,257522661627167870579594543126),(1487,99515734925349),(1488,42540407589477549259031706479166587036),(1489,1144046262788087982),(1491,38388006967746293204910118),(1492,14093884498192089145375),(1493,13171484235866900856880),(1494,13208422760010325221446),(1495,37782916805580179890470932),(1496,1153061708514517182),(1497,14020088513050473963580),(1498,1121528813870391512),(1499,103366241058973),(1500,572025880273813564),(1501,4464580491881843671062),(1502,15680218908594258329636),(1503,4464580491881843695638),(1504,4686035992510107934751),(1505,4686036011203080994878),(1506,103366240018453),(1507,8855473099851636269140),(1509,38387859353252509715259414),(1510,129206911442999),(1511,31133049971391630902812692),(1512,272378244514564324466885181462),(1513,1080950779504418839),(1514,13208364209916567396390),(1515,544992735355641876),(1516,1148541614534877334),(1517,1035953266741813302),(1518,193522570109015),(1520,4686035992508765560861),(1521,1950094376940568624),(1522,1724914395572043824),(1523,15385147569556574478404),(1525,13208332683068834390054),(1526,1724930340168548374),(1527,1134992872366907446),(1528,1134993975838171159),(1529,1035914782559625239),(1530,9298185943824139460677),(1531,111225344855152483302244369),(1532,15385147566807795408932),(1533,881516073602648979636755275844),(1534,126037194979186909125451844),(1535,123314603042287727034376258),(1536,111225344864159682825683021),(1537,193520556793887),(1538,136347495440437),(1539,69825498669118),(1540,193522570109019),(1541,869299739899117598),(1542,1711437685778686053),(1543,77078171589914098054824056),(1544,14093884489946423025695),(1545,1148536666665377993),(1546,262463237744553761983627837444),(1547,59487983381331663684235822655876169829),(1548,981897982156210240),(1549,193521630584909),(1550,14093884496543291498527),(1551,99135754595085519656919108),(1552,572025879535558750),(1553,13208377720165357969481),(1554,14020097521898996146236),(1555,15385147569556574478372),(1556,25502392427),(1557,208915598377019),(1558,208915598368797),(1559,22817710147),(1560,307042983687519092713074475052),(1561,999917329072070806),(1562,1148557009375576286),(1563,1711436584655921197),(1564,15385147564608570695757),(1565,77380661380308928101482672),(1566,13208337187768912715823),(1567,122060287959175),(1568,13134568226422474448964),(1569,1157493281471856694),(1570,210015244607582),(1571,1720444882952659003),(1572,12147720299),(1573,1071984270166909129),(1574,1148550411634532553),(1576,108312969494662),(1578,631425591512805177070622081214),(1579,1040449725718405270),(1580,3088713),(1581,1720444884026376251),(1582,1153061708514443471),(1583,579421832775745762476176982148),(1584,2271899778577775274351287710793772),(1585,15053047628335000698926),(1586,9445818460806795624557),(1587,1148550411701772454),(1588,981902380337037398),(1589,1148550411701772486),(1591,186923084324932),(1592,77077913385040509440196770),(1593,1279107510351142932),(1594,77077913385045457242562722),(1595,14056905430107817787460),(1596,37783433354957087979618372),(1597,544992186539450462),(1598,1040453574143418569),(1600,193528073035870),(1601,70126220906306276918108296),(1602,72846304000439192561197192),(1603,9150670547930928717944),(1604,940937193163791767716250689618),(1605,1153061708514517214),(1606,1148554810352263390),(1607,9372080983420290474079),(1608,122408425186410819356295234),(1609,111225787599528250737033264),(1610,8855446076609772716231),(1611,8892384591956164354210),(1613,7822068058931142991945),(1614,126035128889807458127224900),(1615,15385071003414905503812),(1616,1080983771162443888),(1617,123323420617485105863802946),(1618,208915598770267),(1619,972895730905194655),(1620,574473094970082794893887996036),(1621,4868352776762445137906007257776264),(1622,8560262142083443769477),(1623,574473094970082798742581878982),(1624,65289669010057028514799751),(1625,13208945174268498190374),(1626,572024230268117086),(1627,1153061708514181295),(1628,1589840495839526974),(1629,267426484283635822124312592404),(1630,128108070903905),(1631,7221260807318735326679160785829892),(1632,107599010100150317097787465),(1633,1026923530653311108),(1634,42374031010737102727923642424743968927),(1635,12027664488512367419431),(1637,196268530483268),(1638,13208337187768711651407),(1639,14462814868921438027822),(1641,1585320400517718047),(1642,208923115102268),(1643,1148538315999994054),(1644,1315111018065862660),(1645,1148550411634417862),(1646,23690420328),(1647,66527433597022),(1648,1148554810150944999),(1649,14020088513050138124341),(1650,1076488417469587590),(1651,1139534415481462938),(1652,8560262142083443769513),(1653,1585329197751713865),(1654,1121528812863561921),(1655,38388006967749042185756752),(1656,1531279404348022804),(1657,13134590746619634556964),(1658,206716307038281),(1659,53332421566486),(1660,194072191795260),(1661,12617996332616766644255),(1662,4169450606599229415441),(1663,7708197100478707247403394881036341),(1664,14020088513050138026021),(1665,136904768757953),(1666,671102871911718997),(1667,122060287959111),(1668,66527433597008),(1669,1080990362527146057),(1670,15975623494759893843988),(1671,124825428261900238379860023),(1672,436900846740586518),(1673,4686035998008270037021),(1674,209463475421264),(1675,1540298698834763798),(1676,309519165813126866773551358005),(1678,1080989266169765993),(1679,4686035998005518393373),(1680,210564866326588),(1681,4686035996356855111709),(1682,563003286044172348),(1683,8486475169636828758150),(1684,1148557009173881022),(1685,206716307120201),(1686,544997683829129289),(1687,436900846740611094),(1688,1148554810352271576),(1689,1148554809076883615),(1691,1711437685778194461),(1693,1035937876733272169),(1695,553996086789464086),(1696,4612122919274128310294),(1697,563009333559427132),(1698,1121528813467664553),(1700,972895730300936327),(1701,1711436586065240109),(1702,1585320401457192977),(1703,12027736547755672788998),(1707,193522570108959),(1709,9445881516150320775343),(1712,36573843403006862436851734),(1714,127008492937417),(1715,436896998114123807),(1716,118761685901462),(1717,140202162692255),(1718,3006791),(1719,119859720708242),(1721,99135939067026007887781958),(1722,972888031773245588),(1723,103366241058949),(1726,14093884498193632993367),(1727,42374254129622143326086140134291800236)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722931,get4 s2722931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b7a3afc0cb082d 0x257c35188710a5e 0x12ca351c8af08e2 0x25dc313862d0c82) (w 0xdd42aa81231072 0x1b2a3cfc41306f2 0x1e7a423c0b5017a 0x1db445789a31376)) (q (w 0x201c16889350d9e 0xbc447f479f8286 0x54c4a2820d0686 0x1ba435188910616) (w 0x25bc37686cf0eee 0x1e7c192890f0d56 0x248a106c47112be 0x1a8c448820d0bda))) (q (q (w 0x1a8e0a18806841b 0x1554281819509f9 0x656106847112be 0x83606d80b701f1) (w 0x11c62f082531121 0x22ba355c25712dd 0x232a367c96f04ae 0x25ba376c19504ae)) (q (w 0x65446586ed08e2 0x7c0b54195915e 0x70c0e484dc88e3 0x1e7e2aa88d48ddb) (w 0x17844488253115d 0x5d40ce48d59196 0x1b41b049f980ca 0x2d4661f87aa80db)))) (q (q (q (w 0x232a036c44100d9 0x1a6c35446cf8d9e 0x14c6a44b8f82d6 0x297a5e4c193174b) (w 0x2d544bb4bdf8b06 0x114c1fa831116ee 0x25144918935121e 0x1124221845112be)) (q (w 0xdd41b782231a06 0x6542e1896b06f2 0x88e2fc85530aaa 0x2ada229c73109b5) (w 0x24d44878b7787ea 0x9e42ac844308a2 0x25cc44889531246 0x176c2f085dd0bbe))) (q (q (w 0x170c4b582231196 0x17e42a98555032a 0x85e2bf82168447 0x25ac2aa812712be) (w 0x251431d89770c9e 0x88c32389730ca2 0x2a8c5c5806c97d3 0xf4c3bf890f0f72)) (q (w 0x182449a83bf079a 0x15642838be91392 0x25cc2fd85dd12a6 0x49c4af857f0c8e) (w 0x25ac2aa8651128a 0x88c31d89770c9e 0x2e2e038835e8447 0x682111c22311a9))))) (q (q (q (q (w 0x327439048d582ca 0x1a2e345822297d3 0x88c4b5853f10e1 0x15641e68cee989f) (w 0xbc45f484b898a7 0x7dc2ef84751246 0x1694345850506ea 0x243c1e6853912a6)) (q (w 0x176c4b982230a86 0x314c4bb4be9989e 0x14142ed897317d2 0x254c627868b12be) (w 0x88c2a1890f0a72 0xbc4687845297d3 0x24d449188af0622 0x7dc3cf85df08ea))) (q (q (w 0x243c2d2850506ea 0x1a2c4af84cb0a86 0x2b742ac8be9128a 0x313c111853912a6) (w 0x248c1788c7888a7 0x114c4bb85fb0bbe 0x243c2658add0ab2 0x141429c854312a6)) (q (w 0x313c345895f0446 0x1a2e23f84b888a7 0x2ecc2da82c91361 0x1d0c4d3875b0f2a) (w 0x15fc2ac873f1546 0x2d341a142c98bf6 0x17d4229479f89b6 0x297a111c22310e2)))) (q (q (q (w 0x2c4a229c55d0ab6 0x17d6304855b962e 0x8aa4d8cac91711 0x26c43c985d30e82) (w 0x2b26188857f1712 0x235256ec2f10809 0x23561a584df00ae 0x2c5e26f8cd909b5)) (q (w 0x2d3624185890c2d 0x1d2a5f4c2f118dd 0x9c4305465f8cbe 0x17ec5c44c4f8bfe) (w 0x132c178881c98a7 0x1dbc4d38b38903b 0xe741d083429673 0xaac15186ac8743))) (q (q (w 0x31b61fa87588547 0xd461aa835109c9 0x54c1aac2230d9d 0x88c56f46cf928a) (w 0x23fa56fc8af128b 0x31e6111896f0a2e 0x13ba56fcadf1121 0x15fc5c48c7f8b9a)) (q (w 0x65c29581929933 0x3446b04cc98342 0x17b44918143100e 0x25bc367889106aa) (w 0x19821aac8af0446 0x79c2774cd181a6 0x9541aa41e383c6 0xd56111896f115e)))))) (q (q (q (q (q (w 0x1aaa66cc0bf01f1 0x1b3a355c8af0446 0x17cc3bb8a21097a 0x346e2208d749a1f) (w 0x343e1118d0f12dd 0x34d611185f312dd 0x18b2506c2f11419 0x34e668784750aaa)) (q (w 0x201c24389770586 0x343c36781b50362 0x1104193835a836b 0x17c17585ab121e) (w 0x29442384090066 0xd5449a88ed0a92 0xb0e367822312de 0x1a945fe874b1091))) (q (q (w 0x254c23d82f11626 0x17140a08537100e 0xf341e7896b0f72 0xb0c68d890f078e) (w 0x288426183bf073a 0x1dbc3bb8a0f133a 0x154c2a485551a6a 0xd5449a819511da)) (q (w 0xb0e36788711a1e 0x22bc16189451121 0x248c21b84288587 0x11d41aa89350586) (w 0xb4c69c42c39a1e 0x1b2c24389770d06 0x38406d8807036a 0x343c23a82c301be)))) (q (q (q (w 0xdd41b78355126a 0x243a0dac6cf06f2 0x6d463c80b91a36 0xd5605886608587) (w 0x25cc4bb8bc10d45 0x170c325863f115e 0x155447f851312d6 0x88c4b781950aa6)) (q (w 0x232c49a81b50a0a 0x25aa1bccadf0d56 0x243c1f785190b8a 0x2b7a1f7c06b00e2) (w 0x64a161c8710586 0x6844af8a0308ae 0x1c46258d1b033e 0x25bc0ca81b10aaa))) (q (q (w 0x21c40da85050446 0x243c63c868c8a93 0x6d41bc82c30a92 0xb0e111896f07fe) (w 0x201c1df848110a1 0x1b2c4b580d90b8a 0x155447f81750a26 0x25bc06286cf0aa6)) (q (w 0x67c02781a10446 0x6d4282819510e2 0x88c4b7868d0586 0xdbc2aa887107de) (w 0x25bc0ca855306ea 0x141436784b70446 0x145c487436f836a 0x64c0bc8c4b12a6))))) (q (q (q (q (w 0x1b2c03280270342 0x24d407080db10e2 0x6c42aa82c306de 0x1414111896f032a) (w 0x2f344574195836a 0x88c4b781951246 0x6c60208570832b 0x10020dac6330c51)) (q (w 0xe8c512422385ea 0x182a161c48f082a 0x16cc4b4436f8aca 0xde6154861886eb) (w 0xdba1f7c5e71169 0xfa41ac436f84f6 0x154e22685498a52 0xc36179830d046d))) (q (q (w 0x15561cd83a30b65 0x31aa2b8c6031839 0x154c44645ab8a3e 0xbac4448893164e) (w 0x1716624888e8aa7 0x100420a80210361 0x1dbc3b68a0f1346 0x4241fa85f3177e)) (q (w 0x1a0e0a287c28363 0x1bca346c4811019 0x192444946a38b26 0x6544cb46499112) (w 0x6de0ca81b68d57 0xa32365c1951645 0x654337428d832a 0x1b3e0ca8b0a8cdf)))) (q (q (q (w 0x2a145c1950515 0x654008400b832a 0x560ca80148023 0x3312379c19518e1) (w 0x65464b474b832a 0x201e0ca8c748f73 0x23ca423c19518bd 0x6546bf4849832a)) (q (w 0x13060ca84c090a3 0x1d920cac1950779 0xdfc26143bd8452 0x84084866706ce) (w 0x21c6614897086ff 0x356084809701a9 0x1f6a1dec5ff0779 0x1da2448c14902a6))) (q (q (w 0x31b452f48af8016 0x232e4d3826f11ca 0x1842476c2a50d59 0x23fe5fc88f3973e) (w 0x243e00580150ea5 0x2c00a80110ea9 0x24d629883589247 0x309c30881c302d5)) (q (w 0x19ba0e1c9a70ab2 0x18fc4a349458b32 0x269c47f49538c82 0x257e11c861091ff) (w 0x20224b5c18517a9 0x32cc401496f8286 0x2abc42881850d96 0x1fe40388541156a))))))) (q (q (q (q (q (q (w 0x25bc31f821f0286 0x17cc3d1876d1546 0x50c4064973899e 0x25da4b9c97312ef) (w 0xbd42e0869b0386 0x1dbc507840105ee 0x4241fa89730be6 0x1dba4b9c08b045e)) (q (w 0x23fe2ac85f311fe 0x28f24b9c97313d5 0x50c4bbc7ef015e 0x309c4af81c2932f) (w 0x22d20e1c9a70ab2 0x25cc4cb495f84aa 0x283c589497397ae 0x280e0a187ee932f))) (q (q (w 0x198418580d30831 0x1f3c1df80a906ba 0x4241fa813b1a12 0x1db44d1885d00e2) (w 0x15043f9889b0be6 0x95444d4adf90ba 0x2332591c87d1617 0x170434d81c315be)) (q (w 0xbdc17a8b030ede 0x13dc5eb85f305d6 0x234408484cf07ea 0x164c11888c68387) (w 0x51446144f78afa 0x25cc0e18adf8fe6 0x16640c941c396da 0x2abc55a86cb10a2)))) (q (q (q (w 0x199c03885410066 0x30e45898367120e 0x87c08484cf141e 0x25164a282da92e7) (w 0x150455786ab0d96 0x25025b6c21f00e2 0x2db448385d91916 0x2a406889730e16)) (q (w 0x20dc4538947015a 0x133c1fa81531122 0x29447f89530116 0x25cc0a9894a92e7) (w 0x2bc5eb497397ae 0x2db62408a8f1122 0x1da25cfc9df0bb1 0x155c4134bcd84aa))) (q (q (w 0x11d44b98b6c983b 0x70c24084910916 0x12460a9894c8917 0x122e0e184810916) (w 0x25ce03885410e25 0x100445e8a2d05d6 0x27a2516c8c31626 0x1c43e380f90616)) (q (w 0x13dc31249e9889a 0x268c55189e9117a 0x233431e8a2d0dfa 0x234442e83f511fe) (w 0x234c5918d051186 0x11d40e184810916 0x342460d83a88387 0x17cc3bb8a2105be))))) (q (q (q (q (w 0x122e2f5883a8753 0x13de00a8011115d 0x217624085eb1001 0x22be0a985eb127d) (w 0x2176457814310b9 0x22be0a1848112ed 0x2a3c4bbc0af1121 0x2db602f8192945b)) (q (w 0x15bc0d08199104e 0x205c29b86ab02e6 0xaec10f863f1116 0x21744578a2c9893) (w 0x9543a9485d8386 0x4c004800f115f 0x317e12a88b6945b 0x4c004800f0ea5))) (q (q (w 0x217642e8bd698e3 0x217446285eb1645 0x4fc3f841c38386 0x280c05782550f9a) (w 0x2f5c24081c30bce 0x2c00a86f890bb 0x31e60a988a698eb 0x28f264bca8f04aa)) (q (w 0x179c64b4cb38286 0x2c8a42ec1c310ba 0xb040db4c978bce 0x217464b81c2998b) (w 0x18442ab874a8387 0x2cc266827d1156 0xc2c20c809701aa 0x1c42a08aa706ba)))) (q (q (q (w 0x1fc445a88a91656 0x169401082eb07ea 0x8bc04585eb04ae 0xfc56340b38d0a) (w 0x133613c8610807f 0x2cc45888ff0751 0x269c0528d09077e 0x843b68aa31346)) (q (w 0x17cc3b78a0f0802 0x95c45a8bd707ea 0x11f424084750b82 0x1dbc5078c2f08ee) (w 0x22a2059c1c30be6 0xbd412b83a98bd6 0x1dbc50784010166 0x206c1fa81c30be6))) (q (q (w 0x95c45b40b38386 0x2ce0e180b30d0b 0x23fc59589e91161 0x216c45383a9099e) (w 0x1db44d18bd7014a 0x17cc3b78a0f0802 0x70c1d4c25707ea 0x95c45a40b38166)) (q (w 0x206c0e180b310bb 0x1c43e340b38386 0x179c05949e9889a 0xc4e18984188167) (w 0x137a4b9c44d12e5 0x34c1894aa78996 0x2a6c34187da8627 0x2cc40d81c28d07)))))) (q (q (q (q (q (w 0x4ec0a0879a8167 0x1f0c0a3879c8387 0x95c46841c38386 0x138e2ac84e29537) (w 0x2b1e038844d01f1 0x229a617c2591531 0x4ec3f94d0584aa 0x52c3e74d0f9966)) (q (w 0x2c406a4d3582a6 0x34e6080836681ab 0x1dda69ec3b50c49 0x15041af4d4782b6) (w 0x35460598cde9a93 0x226a6a9c25510f9 0x27fa6aac8a702a6 0x35545df89ff81a2))) (q (q (w 0xb326aac0b31aa2 0x17f43634d59987a 0x357612b88a68d8f 0x156418b83a90aa5) (w 0xc340af8367099e 0x184430683830bfa 0x6c4056827d0cce 0x4242018401012e)) (q (w 0xc2c3b789a7141e 0x1db44d184150082 0x6c65df83f50be6 0x2002186c5eb0f6d) (w 0x17221c1c7f91626 0xfba1d4c3e90a82 0x2cc6a88d550362 0x95c43d8d5504ae)))) (q (q (q (w 0x15041f940b39aaa 0x1e6a0d8c35f06b6 0x23a2a9c14b02a2 0x4463a408f83fa) (w 0x243e008890e8f37 0x2ce05982591aa9 0x27aa5e5c0d11795 0x31d6059847f0926)) (q (w 0x2cc23f849315bd 0x2f2c4534adf98ea 0x2f2e0a98cdf13d6 0x2ca538ca711965) (w 0x65a5e5cadf1796 0x230a63ac18d00be 0x1f4c3f94d5199be 0x2b7c44d8d51028a))) (q (q (w 0xbcc34347d39796 0x1d9404d822c8d0f 0x1b5c1378af909a2 0x26e35985fb0042) (w 0xa8c2b385870c31 0x23944658af905e2 0x26ec4d383f50136 0x17ec63686b30e9a)) (q (w 0x283c3b683f50802 0x1dbc084848f0912 0x2f5c05987d30be6 0x26e3e9825707de) (w 0x17ec5e182ab1051 0xb844dd8c470ede 0x268c1fa84150082 0x2cc5df85f30eda))))) (q (q (q (q (w 0x26c5df809707de 0x1f4c12b8bd70fa6 0x25e3e9825710f6 0x1fc204dc0af0d05) (w 0x229c249822d828a 0x2332059c0b308fe 0x1f6a151c8bd13d2 0x25cc46642ab985e)) (q (w 0x60c0cc43ef917a 0x5243ea4493804e 0x1f4e35086ee8e9b 0x2f5c66f80af0555) (w 0x2bc3e6814b012e 0x2ce04b80b317ae 0x25e0598255012d 0x1dbc4d38c290b89))) (q (q (w 0x22b2059c0970be6 0x17cc3b786f1044e 0x2cc2a783f50aa2 0xa0c3884097812e) (w 0xc7428040b395f6 0x112c50542ab8a5e 0x223440c8892863b 0x17ec13e8a3e8a9f)) (q (w 0x1bc631c831c8b8b 0x2e2430b85211119 0x156e2ad8afc8a43 0x514405461784fa) (w 0x25c4598bc10e23 0xfd423f8d109053 0x232c41489489197 0x13fa414c097018a)))) (q (q (q (w 0x4ec40545958b2a 0x25c4598bc111cb 0x28845ee894895bf 0x2944898789158e) (w 0x9f42e286170c1a 0x25c1fa8adf0fc6 0x233a2e2c8290bf6 0x202c2e288298286)) (q (w 0x171604b88b31782 0x21ba083c107036d 0x82c0d04ac781a2 0x14cc4054adf8a82) (w 0x2f0e0a488ce977f 0x4ec5e5cd671015 0x25c4a488b307ea 0x209c4b14bd78296))) (q (q (w 0xb342ec863d03f6 0x1564366870b12f2 0xbc455b8bfd0aae 0x2e0a5eec09707ea) (w 0x1f1c175830b17fa 0x25ce03883f512e6 0xa5c10281510f79 0x25cc617c9791707)) (q (w 0xa9c5ee891313b2 0x9f40a2880b01a2 0x12dc04b87e31302 0x2f760a988ce92e7) (w 0x2f5c2e288b312e6 0x35644b14973812e 0xefc52f874b054a 0x130c616847508ee)))))))) (q (q (q (q (q (q (q (w 0x1cfc3c48389097a 0x25e436686e30e42 0x2a2c2ab85650ac6 0x2c4c55b81b917fa) (w 0x25c42783f505e2 0xc6c4b1438984fa 0x2a4175837f1336 0x106420184010616)) (q (w 0xefc4d18a271442 0x350c3bf87850f12 0x11f467b827d0c22 0x32fa4cdc3f51a22) (w 0xf54306868f0b9a 0x2a2c26187370f12 0x2ff420087210e06 0x7f416643d584fa))) (q (q (w 0x1b441de8a5f054a 0x130c3de872b0e3e 0x297a152c3bf07d6 0x1d0c61684f1030e) (w 0x1064385870f134e 0x1d2c1ae89630616 0xf5417584d1054a 0x25e42e085410d36)) (q (w 0x155c2ac85650ac6 0x33dc23a847d1336 0x9f442783f51a22 0x25241c4891300e2) (w 0x17144c087e312e6 0x25c4598bd70212 0x198417b83d489a3 0x15942b185c10d36)))) (q (q (q (w 0xf5623e847707ea 0x2884201837f0801 0x18443c28789144e 0xfd423b847d07aa) (w 0x174047437f84fa 0xa9433c86ad074a 0xc33287bd077e 0xbdc0a0856506ba)) (q (w 0x30e45fe861105d6 0x17fc1858681134e 0x1cac39085cd0bfa 0xdfc25e8ad715ea) (w 0x9f41fa85a50a82 0x25241c4891300e2 0x17144c087e312e6 0x34c0658bd70212))) (q (q (w 0xe04b88b309a2 0xf4c02ec1410f79 0x25e42ac808f9a86 0x9f44b989490006) (w 0x2f2c04b8bd70fc6 0x25cc4a488b307ea 0x25143154003812e 0x2f2a152c63f043e)) (q (w 0xc467837f8286 0x22cc1fa89731292 0x2e7c5894003812e 0x8145f1438987ea) (w 0x25c00189ca874b 0xf5617589e28007 0x2eda268c57f1759 0x17ac4ab42998532))))) (q (q (q (q (w 0xa5a001c0970006 0x14c447d45c5840a 0x14c4194802c8c57 0x1d2e0628d108653) (w 0x28d247dc0cb0d0d 0xa341224945937a 0x11dc47d49738172 0x261c4c485d90686)) (q (w 0x23ee1fa83130622 0xfd426584eb09bd 0x332c26f44eb85e2 0xe2f080029313) (w 0x8c41a1857d163d 0x6ec2da499b8622 0xc6c0c486c09397 0x18ae031862a8d83))) (q (q (w 0x2c7e463863b12cd 0x160e2c1818709dd 0xc725adc55f16b5 0x5443d246458c8a) (w 0x132c3cf83d1173f 0x222c441888d1046 0x185c341479f964e 0x21f431c88991782)) (q (w 0x1e7c2978d030bf2 0x113c6a288930ab2 0x25c44a83f51112 0x23ea30bc88b1106) (w 0x14bc449888d079a 0x1e7e04b88950a7e 0x20642be81a51125 0x7ec0f58193024e)))) (q (q (q (w 0x153a0d2c19d0342 0x25c44a84eb132a 0x6445f5888c89d7 0x6960ce81a5030a) (w 0x15c0358b2f02ad 0x13ac0b281a49047 0x40c44c8097112a 0x1b9c3cf87611546)) (q (w 0x2c4c37e89a30e06 0x208c084887b07ea 0x220c43d86170006 0xc44b80031116) (w 0xc04b88950bba 0x13ae0a287ee834b 0x185e37888991782 0x291443e88f515ad))) (q (q (w 0x3143f7814301f2 0x11fc46585fb1782 0x208e53e84008f3f 0x14c3c7c78f033d) (w 0xd7c1d68337000a 0x132c41182eb06c6 0x150c1fa8413111a 0x232e4458097112a)) (q (w 0x208c54585cd1665 0x309a47dc5590802 0x16cc0ce875d02ca 0xd8c1af83bf083e) (w 0x49c2be88fb05d6 0xfd444585591196 0x17e444c86371126 0x177404b88950a86)))))) (q (q (q (q (q (w 0x1c430b88890f3e 0x21ec04b88951492 0x69419c8003112e 0x107e2e689a0834b) (w 0x25c44a85db0349 0x277c18940038006 0x35120d2c3f51626 0x155c4114313889e)) (q (w 0x2a8c17884cb1336 0x2c4c38186e70dfa 0xbc4411461787ea 0x208e2288a0a8f3f) (w 0x13da465c5990d95 0x30124cac46108ce 0x2dda4d0c003012e 0x1e2426649df8ab2))) (q (q (w 0x1a0a522cafb1516 0x2bac45b4a7d896e 0xfd42ac8a4514fa 0x9e45d9877f1376) (w 0xc5bf800304a6 0x29f42fd8b6894fb 0x94c45a4a7d8006 0xcda597c00315d7)) (q (w 0x2cce1af8363075a 0x1f325bbc2531151 0x17ec1298af70296 0x18e40018b690006) (w 0x26425d6cb2f1342 0x229a574cafd15d2 0x156c45b4bb784a6 0x9e41fa82531152)))) (q (q (q (w 0x2ba623f8ae88ab7 0x18dc5db827916d2 0x242a5ebc0c50006 0xa5f1c52f0a86) (w 0x4ec3e64c4796fe 0x291412987f1197f 0xc2998c470ab2 0x3145bb8a4587ea)) (q (w 0x2eb45eb8bb70006 0x198a5ebc0031342 0x2bf4020878501aa 0x9e41fa865d0072) (w 0x11fc5748afd128a 0x2edc001827916d2 0x2d2206acbad0006 0x2edc00146638dc6))) (q (q (w 0xbc447d8c46928b 0x5043d74ae987ea 0x11446ba43838706 0x100c0528cfd0706) (w 0x15642668785144e 0x2ba400183f5188e 0x1c844d384cc8707 0xe0c068862f160e)) (q (w 0xc5bb8003148a 0x2f5c06a8637128a 0x2c8206ac9a1175a 0x354575438387ea) (w 0x7ac0c940d58006 0x25160d0819d03d7 0x352522c2530fe1 0x186206ac9a10bba))))) (q (q (q (q (w 0x31b43cb870d1482 0x2bb424784890efe 0x2b241888b850e16 0x17ec1fa857f0bb2) (w 0x13cc12786189343 0x101437e8aa31376 0x123c24480cb0d0e 0x15fc56483111342)) (q (w 0x2522127c5fb07ea 0x13ce04b848f97ba 0x226c4698bc11401 0x1a0a500c6510c72) (w 0x25345e085fb15ee 0x280445388c30c76 0x13ce00180d509e6 0x2684069809b049d))) (q (q (w 0x25fa127cbc10212 0x35404b84f3139e 0x1a0e17888fa89e7 0x12044d0c1431015) (w 0xfd40a18bbe9403 0x25c06a84f3119e 0x25c06a88289483 0x202c06888b29053)) (q (w 0x20a604b8a411052 0x226a2b3c65f0acd 0x23444698003102a 0x23ea520c4f301aa) (w 0x1f3a574c8c51606 0x2ba2590c0af1a1e 0xfd4574c3390bba 0x23ea5c2c8cd11a2)))) (q (q (q (w 0x17741af88c505d6 0x2e1445e854308a2 0x1bf44d184190616 0x1c740328b210806) (w 0x12043f980dd01b2 0x23441fa80c51a5e 0x2c8400140d9919a 0x18dc57488cc81bb)) (q (w 0xa418448fb87ea 0x1c41af838b0bba 0x23ec45e854308a2 0x1bf44d184190616) (w 0x34bc24080dd0806 0x261a014c3f507fe 0x1c6a06ec3cd142e 0x364014889b01a2))) (q (q (w 0x233446884f30006 0x3544148a410c6e 0x35f42d48b3a8053 0x25f206cc3f50bf6) (w 0x20c2184c8b1102a 0x256a2d4c4130286 0x18ec2d4471b8bba 0x1c8406c84b88b53)) (q (w 0x100c37e8a0f1376 0x52453840d987ea 0x205669780d9015e 0x205445b80d10dc9) (w 0x18ec00185a91a5e 0xc2427988290052 0x193c31d84f30006 0x2d1a184c8290052))))))) (q (q (q (q (q (q (w 0x2b2418889870b9a 0x52450287e48b53 0xfd41848a0708fe 0x13cc06a8003012e) (w 0x11fc06c40298052 0x3661e984c281ab 0xc184cc05119d 0x54c4a444f3812e)) (q (w 0x20560a487e28dcb 0x20a60688773015e 0x50c40584811166 0x100a47dc0970dca) (w 0x23ec2794a4193ee 0xdfc45944f38006 0x1fb21bfc3f50dca 0x35f430484b90afa))) (q (q (w 0x13ca3f6c5fb08fe 0x14bc2fc48fb8626 0x2584265882094e3 0x2a2c39b878919fe) (w 0xbc42028703141e 0x29f45bb440587ea 0xc22785f90a72 0x1f8253ec4f30052)) (q (w 0x9e44ef80af0296 0x277e0018b7716a6 0x277c5a9840516ed 0x177418e85f90a5e) (w 0xc2798029089e 0x26c65d440594fa 0xe2426580d10137 0x284c4638b030ab2)))) (q (q (q (w 0x22f42fc852f0a72 0x233444d831d089e 0xc04b83f5080a 0x23ec25b84f30052) (w 0x23ee57588d0880b 0x1f4a202c003080a 0x11f423b803f1982 0x22ac29f899a8fa7)) (q (w 0x1b8c39f82531162 0x1a0c55b89e30aae 0x13cc01483f505e2 0xc5a9800304f2) (w 0x266e27980291046 0x156c12988191161 0x133c00183f50d06 0x266c411800316a6))) (q (q (w 0x22a22adc4f30052 0x13cc129899b8bba 0x19822adc55b0006 0x262406585c102d2) (w 0x132c1c483831982 0x1c0c39b81a505e2 0x23320d2c3f51626 0x35f446988190d06)) (q (w 0x231c29781270afa 0x2c4c37e89bb034a 0x226c084800307ea 0x208c45e84051186) (w 0x2e1c2ad802909e6 0x2342202c55b09e6 0x2502202c405165e 0x14bc681455b82a6))))) (q (q (q (q (w 0x277e5e089ea9313 0x101a509c2c71531 0x29f60578283175e 0x251c2ac8a130fb6) (w 0x229c4ef894d1032 0x156e2ad82f11312 0x156c4ec8be30bf1 0x14fc30b455b812e)) (q (w 0x26e178809a9313 0x26c2ac8989128d 0xe240a988a701a2 0x26e2ad84cb07ea) (w 0x282c48381530809 0xc04b809b13b2 0x26e27984050052 0x156e29f852f12c1))) (q (q (w 0x25864558819116d 0x50c4018bf310dd 0x23542ab8ada90df 0x2bc141839f14fe) (w 0x21bc40c81490fce 0x19cc178821f0fda 0x1cdc37389a30e0e 0x1c8454587890e06)) (q (w 0x2c4c37e89bb141e 0xe7e1fa86830ab6 0xe7c4588d6712dd 0x13cc20280290006) (w 0xe7e1fa809b0d06 0xc441c487d30705 0x2a8c00184cb034a 0x2c4c38187370dfa)))) (q (q (q (w 0x26c084839f07ea 0x2bec1418670834b 0x1d321cfcb250e9a 0x12040688773015e) (w 0x208c45081430ff2 0xa4001809b034a 0x66204dc4f3080a 0x24fa0d2c16102c6)) (q (w 0x2422338c5dd0626 0x22a408186839046 0x5243ee474d8bba 0x34433a80af0fa7) (w 0x22a44a781431002 0x101404d80030bba 0x206438d47ed89e6 0x1fb42ee868291ab))) (q (q (w 0xa4338874d11aa 0x2552338c09b09e6 0x14e45b388a9049e 0x340c49f424f8006) (w 0x93c3f6c5dd0e9b 0x13cc202809b0ce2 0x19c629c85f8849f 0x2002341c9d90d06)) (q (w 0x1f7442a80af179e 0x22a449f895b029a 0x93c3f6853916ce 0xa400180970d06) (w 0x93e04d84f3080a 0x22a46b381431001 0x26c202868387ea 0x26e27985dd049e)))))) (q (q (q (q (q (w 0x2bc3b9814317e1 0x252c23f81490fca 0x26c202800302a6 0x132c0648820849f) (w 0x25645fa852f12ca 0x24541fa85dd1a06 0x185c4b240c99046 0x12ea30bc53f1032)) (q (w 0x25ec1e681430d1a 0x1c8441189150c2e 0x5243f28afb141e 0x25641fa80c91296) (w 0x101412789830bba 0xc04d802909e6 0x26e2f189568053 0x4ca064c3d30b6d))) (q (q (w 0x8145fb41338a76 0xa8615088ec849f 0xb062ce82c10c4d 0x202a202c0d11341) (w 0x12042ba46179052 0xa42ed84f28aeb 0x16a62bf85a88053 0x1f9a346c8231215)) (q (w 0x2fb460847ed815e 0x1a1a410c47f01a2 0x15cc355468785be 0x161c2c2841e9053) (w 0x107e2b8861d0c36 0x176c04b84f310e9 0x176c0a1861690eb 0x1b942ed88b308fe)))) (q (q (q (w 0x20a42e146178bb6 0x4de4038593026e 0x120450783d313e9 0x202c57d87bd1053) (w 0x5240a187e3029e 0x213c09b897907ea 0x260437285db0a0a 0x21d43028617140e)) (q (w 0x25e230bc5db12c6 0x2982372c9570a2a 0x28143e646178c2e 0x34141fa847f04aa) (w 0x236a46ac14902a6 0x2282476c2550bc6 0x235430b496f84aa 0x2a74424819e91ab))) (q (q (w 0x277e12a88aa9313 0x1414409813710f1 0x284c2f18d1c9427 0x69409b8c5e9427) (w 0x2f4c3b94adb843e 0x1f8440480af0902 0x28162408a0495d3 0x2ba428988010fba)) (q (w 0x144c49f4ae987ea 0x54c5748b21928e 0x251a574c1430292 0x178c5744b2f82a6) (w 0x2a7256dc50515b6 0x284a54ec82b00e2 0x28144a04a1395b6 0x50c3ef81531006))))) (q (q (q (q (w 0xfd446a8a130292 0x21ea46ac61710ea 0x50c3f78a8f1ace 0x235646a85e707ea) (w 0x22a2502c5e311ad 0x192c4764a139ace 0x2622476c64b140a 0x179c47644c18982)) (q (w 0x185e43a88d50c2e 0x54c45688211285 0x20142a6813712ea 0x2542410c8450286) (w 0x21d64b485130bc6 0x14144ae83f51042 0x185c2ed896d012e 0x208432588749043))) (q (q (w 0x185c2ed896d012e 0x130603884c08c2f 0xdfa0f6c1ed0b3d 0x26ec64c459f8bb6) (w 0x178c40048219546 0x178c509893e90eb 0x50c1fa815310ea 0x185c2cf80970a12)) (q (w 0xfd423f8a108b3f 0x21d612a898a8c2f 0x2b0246aca9d1025 0x25a476c11d00f2) (w 0x4438b49518a22 0x6924bac0150016 0x14344a741a5843e 0x178c47e4a1392aa)))) (q (q (q (w 0x167c6a988ce9583 0x167e2cf889b0bb6 0x167a031c0630651 0x18402a43298bce) (w 0xafe15f8cc48b3f 0x311256dcbab19e5 0x16045ef4ae99376 0x27b621c89ec968f)) (q (w 0x1baa5b3c1151a1d 0x190442a46eb8a2a 0x146e220851a8c83 0x2b42106c4370419) (w 0xb7c0af42e385c6 0xb2628382c882bf 0x41a36fc2e10dbd 0x18fc09b4107851a))) (q (q (w 0x130629884c0826f 0xc7a16fc2df0dad 0x152c5ad42e185c2 0x114e2a58452863f) (w 0x2d1a360c0d30d81 0x2bc20346d78a9a 0x6fe1fd81be880f 0x16a242ac50f1591)) (q (w 0x141c56d45a98a1e 0x2a0e6228a829593 0x23fa118c50b0461 0x14f45ba48ff8a26) (w 0x2b6e28a802895a3 0x176c1948c051129 0x16142bf86de968f 0x353c6b6858e8dbf))))))))) (q (q (q (q (q (q (q (q (w 0x2d1e2f38b4696b7 0x220a5c2c0af0f99 0x22625d5c7d5015e 0x14244b34bad8fda) (w 0x14244464bbf92b6 0x206c1944bcf9116 0x2c542e54329968e 0x2c5627484148b97)) (q (w 0x2f6a194c5e70651 0x14244854b4784ae 0x14444a74bd78a2e 0x215a5ebcbd71212) (w 0x284a5efc16318ce 0x144c41d48f191e2 0x14344464a139096 0x1c44884be39126))) (q (q (w 0x2444286890a97db 0x9c0e9818297e7 0xca452b40278332 0xda41b684b297eb) (w 0x12241fd84168967 0xff61fe875e87f7 0xcbc28183bb00a9 0xeee12c8b0a865f)) (q (w 0x228a244c6af18c5 0x1c455a475f84aa 0x318e2f68898988f 0xb160d381ab0589) (w 0x65614a86ab0329 0x230a633c49b1915 0xf641b04c6d9aba 0x32ee12988d29933)))) (q (q (q (w 0x2fca662c53119d1 0x11242fc4bf39a16 0x33a61e384c29997 0xb6c25e829f15c9) (w 0x21542e785a895cb 0x105c02082e08b53 0x2ec20842e1882a 0x58c623882a90ab)) (q (w 0x33fe2a081a099ef 0x3342685c4471ae9 0x8c44ae40cb8196 0x15341ba4cd18a9a) (w 0x79466743758a96 0x33441188beb0d4e 0x8c628b88c483cb 0x333e45885191141))) (q (q (w 0x2312668c2571151 0x22f2687c8c70a12 0x23f268ec8c50a2e 0x14444414d4584aa) (w 0x144c4624d4f911a 0x111c42a4d51919a 0x1ab418d866490ab 0x13fc02983329aa7)) (q (w 0x17c3b34d5589fa 0x19841be86ee9ab3 0x107e552841e9abf 0x180e30182af0c35) (w 0x2a9628a82f11939 0x327624f84390849 0xdd64b483cd06e9 0x23224b4c06719b1))))) (q (q (q (q (w 0x22a66cc88f19c6 0x15040454ce38a6e 0x101e17884069ac3 0x13f2574cae90efd) (w 0x9a43dc4d638a5a 0x168c06b4d6d85b6 0x35e0d3836907c2 0x1ea2d1c9a70c21)) (q (w 0x12b419a407b870e 0x34c21c3c4290856 0x2c343074d318a7e 0x994090810c8c1f) (w 0xc2090c1310142 0x6ac0eb81d31366 0x15e41a6835305d2 0x184c2f18425187e))) (q (q (w 0x48605081310242 0x28409081b30219 0x5141b68ce70852 0x11840a584c907d2) (w 0x179c12c88868243 0x2a52098c1210652 0xca409884b70242 0x22f458183428263)) (q (w 0x17cc3bb86e91036 0x75c6a288ea83af 0xefc212830b0bce 0x118426485e302a6) (w 0x95c45241318262 0x4c4132c8c103af 0x24e2098c32902a6 0x4c419485db0242)))) (q (q (q (w 0x24e418988668243 0x2ed41848a60869b 0x4841f8834d16a2 0xca4098815302a2) (w 0x1184264836d06e6 0x4c612b88a28243 0x54c2f2834d917e 0x4860908a570242)) (q (w 0x15cc1a9c2950c25 0x2214194888687e3 0x26ce5fa89388af3 0x3102530c3210849) (w 0xbc46204b0d933a 0x127421c8a6097eb 0xb9c423854894c3 0x540058ca11246))) (q (q (w 0x2382491c4390022 0x482470cc690652 0x14ec04541218932 0x32860cb808a8a77) (w 0x13f260fc50f183d 0x222673c59b0656 0x6d209cc1390772 0x14c35141b5893e)) (q (w 0xba421243b98b56 0x35162f687188d47 0x35c645283291145 0x30026bac0971181) (w 0x11fc2d44c018792 0x9de13b80388b53 0xe25dac44f1769 0xc4c0454d7984f2)))))) (q (q (q (q (q (w 0x18342fe831e9af7 0x1946ac431f985a 0x35fe29f8a969ab3 0x67410f85eb0a89) (w 0x58c2804d81832e 0x13da6c1c833064a 0x15e26c2c4ab094a 0x58c28145798bca)) (q (w 0x362612987529b0f 0x94c6c5c5e1102d 0x3c00480130e3a 0x363e2ed88529b1b) (w 0x364638e825318e1 0x213a6c9c0290df1 0x2400787531b1a 0x4c37c4d8d8026))) (q (q (w 0x1d4a6cac00f0012 0x366638e8d9784ae 0x366e009800f0012 0x361a6cec5310df1) (w 0x14c40454d87864a 0x36366cd8d8c9b3f 0xd0a26cc4d90c21 0x36866668d9b861e)) (q (w 0x23526d1c5ed102d 0xd526d2c5050a22 0x78c52f43558156 0x211441285d307ee) (w 0x369e178871483c7 0x36a63f581431b19 0x2a726d5c25511f1 0x20ea54ec3390a86)))) (q (q (q (w 0x143c1e681570bba 0x69441b80571096 0x6cc0b18d031312 0x2454e87171b1a) (w 0xa20abc013001e 0x365442281570a0a 0x20ee6d2809682af 0x177442581b90e29)) (q (w 0x347c141872d1a62 0x54c0a48837002e 0x1c5c6c685db10a6 0x4c0078009153a) (w 0x36a40ab87490886 0x1be400780130012 0x55e00780090026 0x55c4c4c5df0e31))) (q (q (w 0x36ac00780090026 0x55e00780130012 0x2b4246ac50511a9 0x2a7437c4d958c9e) (w 0x3c0048013153b 0x4c0ab87529b53 0x20da0abc00f0012 0x54c6c64dad82a6)) (q (w 0x26940a187ea9b5f 0x1d4c4ee8daf106e 0x4c00780091b1a 0x1e8c2454daf9b4a) (w 0x214c40b85ed105e 0x1cbc67b88128917 0x17ac38a824111fe 0x363400780090026))))) (q (q (q (q (w 0xa140f182509b63 0x2ae46168189019a 0x100c00b82e30bae 0x2fec05280b905ee) (w 0x1fdc61c8db1048a 0x2a8c2f58a750e2a 0x1b0c507899d134e 0x17cc3bc876f0eda)) (q (w 0x20ac2208753108a 0x214c6d7872d0916 0x20bc41d87491b4a 0x5840ab88170bda) (w 0x78e00780130012 0x213a17bc5e7102d 0x205c17b81e30bc2 0x36a4415415782ae))) (q (q (w 0xbdc6d7885283c7 0x4c0f188f9145a 0x12e20f1c00f0012 0x1fdc2658485199a) (w 0x28842f58a750e2a 0x11043b687771546 0x20bc41d87490be6 0x20ac0ab88170bda)) (q (w 0x3c00981e30e5a 0x31c412a88d50012 0x78c54e884e83c7 0x3c00480131056) (w 0x1cbc29f81a483c7 0xd0c3708aa31846 0x1c54265850b05e2 0x177c41788130bba)))) (q (q (q (w 0xf0400780090026 0x36340ab81e3061e 0x3c00480131b56 0x122c47c415798e2) (w 0x4c0ab82f71b16 0x36b40f1800f0012 0x277451241579b1a 0xbde1638d8c83c7)) (q (w 0x2f32187caa513e9 0x1774427448b8bd6 0xf3418747799a5a 0x176c4298989061f) (w 0x34b442787790e2a 0x1de600780090026 0x12043f582bd0c59 0x15f423a82f7103e))) (q (q (w 0x1dd43b085b30ef2 0xbde2ac83cd0a2a 0xbdc3f5c4370e91 0x34ac00780090026) (w 0x215c23f87ea9077 0x3c00480131076 0x313c6d147eb8ef2 0x303438a483b94be)) (q (w 0x235600780090026 0xc2c1a182ef1075 0x215c17b8749084a 0xe9c0f087eb11aa) (w 0x32942dc85b3037a 0x26744d386e90ec2 0x34ac3b787770eea 0x14542ac85df11f2))))))) (q (q (q (q (q (q (w 0x3c00480130e2a 0x11d41e68845104a 0x6f62f488530ef2 0x6f2177c2af18b5) (w 0x65c40941bd8bca 0x16e41a581fb00ae 0x2a942ac86e30eba 0x14541e6816302c2)) (q (w 0x363c0de882f05e2 0x3c00480130e2a 0x1bac00d823680af 0x20945898cf107f2) (w 0x283c637899d108a 0xdc3bc83a10ede 0x1ddc374834b1692 0x145402b88f90be6))) (q (q (w 0x24009871505e2 0xf340de882f001e 0x24009848a806f 0x2400988f9001e) (w 0x177401b8c71001e 0x130437c4037806e 0x15e6c68157107e 0x6f62778cc709d9)) (q (w 0x15a17bcd9d1b05 0x3c00481b30352 0xde01b882b0026 0xc7202bc5cd1779) (w 0x14bc41f41a98ca2 0x20dc40981571a06 0x240098d91006e 0x4c2f08769001e)))) (q (q (q (w 0x16820d9c00f0012 0x6b46c38325193a 0x23fc47c41ad94c2 0x3c00980090366) (w 0x214c2f582410e2a 0x3c00980090bce 0xc762f58a128483 0x23e418e80971a89)) (q (w 0x3c00980090366 0x369c38b434b8b4a 0x2940d685eb0812 0x17b4122883f105e) (w 0x17cc3b78a0f02ae 0xc7401b883702c2 0xd2c3a482410b4a 0x4c00481b311f2))) (q (q (w 0x2ae45504037801e 0xdc5168768835b 0x4c00481b311f2 0x117c1bd4037801e) (w 0x22bc3b441b388ca 0xc7621d84248483 0xd6a1a5c55917e9 0x1da21d0c4250fd2)) (q (w 0x1e0c6c483a78bc2 0xddc1b583711b2e 0x300c651448b806e 0xcee19d84da8dd7) (w 0x156435c84cb149e 0x150c29c87170e2a 0x13f23bcc5fb0a0a 0x29dc2be87550a5e))))) (q (q (q (q (w 0x1fa601b82e90c3a 0x8023bcc7790ea9 0x1a8c4e0843d090e 0xdc41748377085e) (w 0x1c5a3f5c41306d6 0x110410088f91a5a 0xddc1b8843d0886 0x209623a803706d6)) (q (w 0x104c4e082b50ea5 0xdc174842a9057 0x20ac21788251056 0x1682412c03705d2) (w 0x140628084fd03e6 0x1be22d0c6d30379 0x1fa638f89bb0fd2 0x1d04045852f0ef1))) (q (q (w 0x26343c88793133a 0x11d468185db0e52 0x122c60c82e9063a 0xdc1b5837706e2) (w 0x176c394431d904a 0xba44e0842a8ef3 0x12e2415c0370826 0x1c5c1e688250fd2)) (q (w 0x804091882b087e 0xddc1b58371063a 0xc7430a84b5006e 0x48e01b837706e2) (w 0xdc09184430d45 0x48c23a87ea8247 0x17ac1264123806e 0xc72351cb43063b)))) (q (q (q (w 0xddc351431d8a26 0x269c01b836b06e2 0x17ec18e85f30ede 0xdac1bb83710e52) (w 0x179c09188f9006e 0x48e09188f90482 0x10ac2208ceb0e2d 0x127c100847505d2)) (q (w 0xdc41b581230e5a 0x33aa351c03706ee 0x1cb424f820108ea 0xddc1b8836b0246) (w 0x1c41d047e9806e 0x108437c87e912ea 0x80417482e70d46 0xdc4091872d093e))) (q (q (w 0xe8601b836b06ee 0x1be44ba84411715 0x2a7c2f985050a32 0xba417383a10e46) (w 0xdc1bb836b06e2 0x208c18787168743 0x1c642ee87150116 0x18ec2ed85df0e52)) (q (w 0x127c10083a10f06 0xdc42458c1908ea 0x1cb401b836b06ee 0xf345b741238246) (w 0x110447c82010e2e 0x48c2128443087a 0xdac1bb837105d2 0x282c0454123806e)))))) (q (q (q (q (q (w 0x1c0a210c43f0743 0x15e2018b3b00ae 0xa0c2ac85a30edd 0x144c42a80170be6) (w 0x177c2f288f90e52 0x25d417385e90e2a 0xdc1b5837106ee 0x9640a98c18802f)) (q (w 0x13340a48c188d47 0x11bc2f9876f134e 0x1ca428985590d46 0x17a42f288f90e2a) (w 0xdac1b883770bbe 0x23e200bc017006e 0xddc12685dd115e 0x1a8e01b837106d6))) (q (q (w 0xddc09188e10bdd 0x114401b837106d6 0x8bc4ba86a3099e 0xdc41b58377002e) (w 0x14145c545ef806e 0x31a417482e7012e 0xdc41bb89750246 0x1c6437c803706d6)) (q (w 0x2e2a00bc5ef002e 0x17bc00b87830a86 0x25d417482e70df2 0xdc1b5837106ee) (w 0x35121d3c3a7002f 0xe9c47c831d0006 0xddc0918c690dee 0x1da401b836b06e2)))) (q (q (q (w 0x7da00bc6f9002e 0x1774126431d88ea 0x31a437b8d92849b 0x2a9433143a78246) (w 0xdc41d345ef879a 0x145401b837706d6 0xdac1b8824d002e 0x9364c4803706ee)) (q (w 0x25c38c85ed0481 0x5c12688f90a32 0xdc41b5812318d2 0x30fa00bc03706ee) (w 0x126461f4123893a 0x93631e8c8a8483 0xfd42008ae1183d 0x173c2e6879e874f))) (q (q (w 0x1dbc4d38c0c8cc7 0x1bde33186088d47 0xc8e2968323195d 0x8ec2e885d7147d) (w 0x283420046b78d6e 0x24aa37cca0f133a 0x1fa64c0879f8bbe 0x1aea3f5c4a70851)) (q (w 0x17445d9482593f6 0x13f41db84248ba3 0xed41db84269057 0x22dc12a8c62876b) (w 0x18421dbc7e91256 0x8ea3f4c2850ac2 0x1cdc33987870ba2 0x17462ac8cf30e76))))) (q (q (q (q (w 0x25122a4c3250a91 0x181a417c19d174a 0x176c04d46078b9a 0x20ee06d842a8137) (w 0x211642383210015 0x14041b483b10645 0xe3427b48479ac6 0x60a22cc459075e)) (q (w 0x28cc43d4855834e 0xc4c42c48578bf6 0x23560018858915f 0x13aa2d1c5a30eb9) (w 0xa9c16644eb9732 0x221c25087ef10f6 0x8145cf44eb89d6 0x1b444dd84ea9313))) (q (q (w 0x1564305878b0efe 0x23d2275c9890bf6 0x177444584eb0296 0x13ae5298d0310fa) (w 0x113c27589f31131 0x182e457889289d7 0x113c4f944eb89d6 0x1e1439a8bf4915f)) (q (w 0x2706032808a9313 0x1e9447a85a30db9 0x222c2ac81510296 0x182c4418a530bba) (w 0x182e33185f48b47 0x17ec4c789bd1685 0x12dc2d18a8e93bb 0x168c2a188588b47)))) (q (q (q (w 0x1e0457944eb89d6 0x38406d87688b47 0xb2616486b88f03 0x27243ae85cd193d) (w 0x27724f9c5590b66 0x14fc04549f5890e 0x283606f87ee93f7 0x1a9c23c86011711)) (q (w 0x1aa223cc6db0da6 0xf9427b45a18b42 0x84c0c146a987ba 0x1b6e0d4808a8427) (w 0x2a8c39a833b13a1 0xcee265877f0f0a 0x1454509c5dd1115 0x155c39085ca945b))) (q (q (w 0x17ec20085f5141e 0x110c44345cb85e2 0x22142e583f50beb 0x87c2ee85df1116) (w 0x2944327853f0bf2 0x17d600185f48b97 0x2222519c8850a16 0x10ba2e5c4eb0b96)) (q (w 0xc2c44387ef01be 0x17bc0018475090e 0x222c4428515061e 0x294444785dd0bbe) (w 0x2d0c290888a947f 0x1c8438f89a71376 0x172c51f88928a43 0x172e44a84eb1112)))))))) (q (q (q (q (q (q (q (w 0x13ac444830f0dfd 0x28fe52885dd1116 0x223c2ef85f51109 0x222c40c888d0a16) (w 0x22322facd310bba 0x34c440c85df1466 0x222c4478a3f1126 0x30fc6724a338bba)) (q (w 0x110c2fc84250c4a 0xce44478003110e 0x222c2858a3308ea 0x27ca51fc63b0bba) (w 0x224c51686250afa 0x222c51f888d1032 0x22145938a5108ea 0x18ec2ee8a330bbe))) (q (q (w 0x17d444949f38672 0x172c44c89f3079a 0x216444a84eb1112 0x1fbc4fa887a8b97) (w 0x29943d245f581be 0x288c4468507029e 0x177444585590bea 0x3654449845114a2)) (q (w 0x148425f45f59106 0x17ec0a787a507a6 0x17d4443847f14a2 0x14864418d951126) (w 0x15642fac5071881 0x28ce1fa8a1093e7 0x220c36d85211111 0x2232290c8950b96)))) (q (q (q (w 0x28fe18583250d72 0x7b631381ed05b5 0x18ec21f8a0b10b1 0x141c46a4a659106) (w 0x17742ef888b110a 0x2994443888d111e 0x22542e585211132 0x23542968b7491ab)) (q (w 0x226431d85cb1106 0x224a46ac8950a42 0x148444c88d51476 0x148644a85cb1106) (w 0x222c516850b0a9d 0x216444785dd0006 0x172e69888588a9f 0x1d8a46ac3cd0b65))) (q (q (w 0x69c24947638c9e 0x26ec23c81bc8927 0x193c58044799546 0x26264c486f694cb) (w 0x15b253bc5d318ed 0x2f944c64a9d87c2 0x2b860388c849543 0x1164580c6890f01)) (q (w 0x216463e8a2315c2 0x17a447e88d7179e 0x20b43d24ae1886e 0x2dbe40d887c9677) (w 0x2dd644185191125 0xf644448a051a11 0x2dba5c5c3bf07ae 0x13f46a74b9f82a6))))) (q (q (q (q (w 0xefc68444fd8a0a 0xeb45c584fd1767 0x13f61d88b9f1112 0x13f44ca8bb31111) (w 0xc940bc8bce89fb 0x110421484250f02 0x216410f80710342 0x2dbc2bc8a050a0a)) (q (w 0x13f456084fd08b2 0x2e2e09d87ee89fb 0xcce2d583b90665 0x21ec12b814910f9) (w 0xee626284fd08da 0x13dc35483d716e9 0x13f61dc838d08be 0x1aa647e85e90771))) (q (q (w 0x1fba5cfc5e911ad 0x3140a18b5f0902 0x6c4207830b1a16 0xce44ed888906e6) (w 0x21f4205807107fe 0xe345cf83eb1036 0x221c27e83bf0d52 0x6c642c83b915c2)) (q (w 0x6c427b83d9173d 0x6c61c683b90d52 0x2eca1dcc4410849 0x6c626288890362) (w 0x2222205c4410851 0x7f4357440f898a 0xfb429681f683fb 0xdcc2fc86250b76)))) (q (q (q (w 0x6c444a840f096e 0x221a262c459071a 0x225452484430a9e 0x13142ef88850362) (w 0x12fa262c1b1112a 0x13f624382ad1972 0x26ec528847f10ad 0x2b9c3f745bb8e3e)) (q (w 0x110c214887b01be 0x294426185bb110e 0x11641df84c51132 0x148443e8895081e) (w 0x177c23544c58362 0x103c25b84c50b77 0x22545288605071a 0x10d421244c58362))) (q (q (w 0x11fc4f88b8c886b 0x359c09e87ee8d53 0xfcc231888507ea 0x13dc35488990c6e) (w 0x2944290887d10f6 0x13140d88895077e 0x4f620784b7071a 0x181409e85df08d9)) (q (w 0x2254528840f096e 0xdcc2dd413d8362 0x103c25b838d027a 0x6c444a8a510c0a) (w 0xfce21a846a827b 0xe341f68c9506e6 0xdcc1d683f287db 0x4d43f743f3871a)))))) (q (q (q (q (q (w 0x18dc44c8a5109fa 0x148443e84c507da 0x181420784b7077e 0x6c444a845914a2) (w 0x221a1f6c13d110e 0x6c444a813d026a 0xbd436b443588b2 0x26743ad8c410b66)) (q (w 0x118e283873f1546 0xbd42dc899f0c0d 0x118c27686d70596 0x141c265861104f6) (w 0x177444585591686 0x226431b889304de 0x2944290887d09fa 0x2bfc37f889510fe))) (q (q (w 0xc9444684350fde 0xfb421f84250616 0x221c1f984f708aa 0x103c25b84c5027a) (w 0x6c444a8a510c0a 0x4f61df8459071a 0x22520d8c81b1129 0x29440d843ed8bbe)) (q (w 0x103e23a8cde87e7 0x11d42438a0d084d 0x11662f28896886b 0x30c42b4858d0cbd) (w 0x225c17a8a5888c7 0x11b652c889688d7 0x2c9c51f84411269 0x21642dc83bf08da)))) (q (q (q (w 0xbac2358a5f0376 0x1614440845309b6 0x21fc2d2841f0b0e 0x173430e8603111e) (w 0x15e415a861b0c02 0x2a8c3b7899d112e 0x17cc3ba87610eda 0x133c4c78a51112a)) (q (w 0x114e2a087f4883f 0x12e444983bf10b2 0x288444b85790882 0x294444a85f30eee) (w 0x87c43e446b931e 0x192442c83a904ae 0x15f4593846b1112 0x225444b82b50c3a))) (q (q (w 0x224c267898f14a2 0x11621d4c2eb083e 0xea44424459931e 0x71c23143a988b2) (w 0x21fc1d484db09be 0x173430e8603111e 0x267415a861b0c02 0x294444a85f30ede)) (q (w 0x296a1d4c41f131e 0x225c4cc83a90446 0x17cc3b78a0f056a 0x88e4c78a51112a) (w 0x206c6288a9710f9 0x1104038815906be 0x294444a8579064a 0x141442c87a10c0a))))) (q (q (q (q (w 0x294444a8bcf140a 0x13da1d4c5e30c0a 0xfca20fc4a7095a 0x38c3b443f38c0a) (w 0xb7e01082de88b3 0x13b2037c06f0115 0x118e2e984250616 0xd7a021c0430315)) (q (w 0x8a4130418b98a2 0x9861f98a8c8453 0x37c20f83b5010d 0x88c58787ef0f4a) (w 0x1db43bb89bb1442 0x178c44583a90be6 0x13dc6098899086a 0x9844448817108a))) (q (q (w 0x181452888950af2 0x10d444c408790f6 0x7dc44c43b599ae 0x11d41da8325147e) (w 0x16942f1888b0af2 0x337c1b982611112 0xea42f9876d1546 0x22541308889010e)) (q (w 0x12f2043c60514a2 0x22640fb83b588ea 0x1ddc5518a21147e 0xea419285f30eda) (w 0xda42d285e31116 0x225413088890af2 0x288a21ac60514a2 0x103c212446b81be)))) (q (q (q (w 0x98444485790752 0x10d43028a51112a 0x88c43d4087810e 0xea42f9876d1376) (w 0x2254111c5e31116 0x2264243860514a2 0xfcc43e80870c6a 0x21f2043c2611112)) (q (w 0xfce1f982618286 0x15e422080870fde 0x10d61b4889c810f 0xfa421c89950991) (w 0x224c2bc88890c92 0x88c3f7446d810e 0x294444a847507e6 0x56c3a242238c0a))) (q (q (w 0x1504101857d13a2 0xc2c2f1888b0752 0x224c2bc8325111a 0x22643188859010e) (w 0x361444480871126 0x11d41118899093e 0x355c44c42038af2 0x28844e8857d186a)) (q (w 0x17cc3b687771546 0xc2c04388930752 0x178c4458325111a 0x15e4190820308da) (w 0x1fbc3028a51112a 0x27a4045420387e6 0x222404388930406 0x15e410183b8810f))))))) (q (q (q (w 0x21c1d48cde8407 0x11d43028a51112a 0xbb420040878406 0x88e1e084b88407) (w 0x3b421243a98906 0x1be43b740ed885e 0x5942f9888b164e 0x65c44185050a6e)) (q (w 0x87c2908ab5033e 0x11b61638a8e87e7 0x20b2256c1490f95 0x1484262c8831a9e) (w 0x221c1fa8d6689b7 0x136c19c844113b6 0x226431f8be289b7 0x26ec54f88390be6))) (q (q (w 0x12f438f87231346 0x146a27bc5210902 0x13dc4438ae1081e 0x3e4061804d0a42) (w 0x1e940a187ef09b6 0x64443d846d029e 0x34002804f00be 0x1e9426284ad022a)) (q (w 0x11b42908191029e 0x11d45708cde89b7 0x131468d851b0186 0x14006814f0f4a) (w 0x1484027804d0322 0x26c46d022a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089819494550180372486),(1,6235476935654773530676),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,80273342496881),(18,66498890031625530464845957),(19,71637415128336662732808358),(20,761166618121920597),(22,574473094970082794893888102536),(27,1335409),(28,4685909879624235917343),(29,136903760986196),(30,1121506819946389668),(31,886453928013460644046087569431),(33,32039153918684608174850087),(34,130868802688602808906743815),(37,122607224676495),(38,532372554205098990755048226845),(43,309517654655852341341196681236),(46,136350113136656),(49,571997214891512034342143697031),(54,8560257638483816398993),(55,13490069641),(61,9887945740058032709636),(66,16711122998),(67,139101711269940),(69,168),(71,614066318899104810371988070460),(75,66527433515093),(76,9298059812248247607377),(77,16979525732),(89,37783433354946641343717405),(100,111225344864159682556985361),(101,14647106643980540108804),(106,38388006967742993730805780),(107,628946386297930151885490462885),(108,193521630584849),(110,34155954870293305093668937),(118,14899929286),(129,38388006895679902000422967),(130,38387564200851427920691238),(131,77075699505508196780597405),(132,67),(137,206716307021897),(139,782403796863485137507091390469),(144,9445872500154771898583),(145,1013428677844263047),(147,1121527164670107745),(152,116556353404993),(153,1040457421494231175),(154,136904097587359),(155,77078356138428975969476770),(156,1004407731942195343),(158,121510062096436),(171,1335399),(172,127008023060627),(173,28790497374),(174,8892375602350102446216),(175,30225949719762040749342724),(181,1315079681447600132),(182,1315106069726666756),(192,1026915284316102788),(193,1026919682631049348),(197,574469467639158558605595181190),(201,126455515504774),(202,9408979020801700765858),(209,99515802632276),(210,1085495066498506915),(212,1121520015763841193),(214,4612231011162609123348),(215,77380661380308926490812592),(216,136351521972276),(217,1013431426489106595),(218,1148557008301646014),(219,102266259734690),(220,4612194980717128130620),(222,7261909808262209505806627541467208),(223,436899197473169428),(225,2013495312),(235,117655865049153),(238,13577312602188096593959),(239,1720444884831576111),(241,4686036011203483730014),(242,3992146471252161624255490651304732565120294978),(245,126455716831366),(246,633902377990588229915770339516),(248,113260906135695),(251,9445881515601102094542),(254,123616576058105324443631633),(256,1008926177124515936),(257,1531270608053706825),(262,118211795378312),(264,279807698323500494243930701892),(265,68915892971991565893673092),(267,4686036006804967399511),(269,77078319244940828349309135),(273,1585320401457242185),(276,124826092160020613624684570),(277,108202919607636519910301769),(278,15099936798),(280,8412580055267511181376),(283,262470492037476332790507159556),(288,1013430327178879111),(294,1148550411634614494),(295,111225344855152483302383633),(304,98966717333556),(306,117660630065238),(311,208915598417979),(315,4685909879623765975069),(323,544992736160948244),(325,1139516821281816738),(326,851279847053607069),(331,37783101282017120721797168),(332,139100368961693),(333,9298023808193663434908),(334,1135011022027219100),(336,14905446628856175190060),(337,68009383128760124764127296),(338,631422266007399389527205552290),(341,75264155630653002701127814),(345,76775054659769702089449622),(351,1148522919883980959),(352,1153061707842969759),(353,115465033918169381509677135),(354,139650795937950),(356,38388006967746293205090369),(366,80273342496835),(367,262473514794756239832910438421),(368,56826647007791321735487001621160362056),(369,32039670540121858879045636),(370,13208413748962578186278),(371,887298196832829572),(372,896305396087570564),(375,1720444884026351671),(379,69822882408029478682918998),(380,11953940561512800755716),(388,136352327729205),(390,99515466809360),(391,37783101282034715055530057),(393,136905372737705),(398,9445881515601101963359),(399,7707625168553632251807081982967837),(401,5050891988524157447601058555199689),(404,16979255381),(407,8523328098446211088519),(409,77077913371533560258347208),(410,1035941177416278150),(411,1035945575865442438),(413,943343559380464322689574248521),(421,881451091072486304541118734409),(422,116561118437460),(424,8707894637619850805385),(425,9445872506202152771757),(426,14647097636781151133702),(435,15053020595190753755202),(437,923326993851793540),(439,14020088513049668362285),(440,932334193106534532),(442,13577884560991651110985),(443,986377388634980484),(444,14093884496544365289527),(445,119860593524899),(447,1116998818513739861),(449,3800484194429417726025),(451,69521204589664901790875782),(452,3800484190580992712726),(453,8560262140434176327816),(463,4868342865987727022093293100531765),(464,140754200232137),(466,15975389310328653709329),(467,34155954825252360547803204),(468,1585336894332985417),(469,124825649582289029129879566),(474,23624147041),(475,17046683732),(476,122060220735686),(477,12885893173),(478,15237573608719084118071),(490,1878109354898137148),(502,117110068936756),(503,68009309341783829925920832),(504,9445872508950931841197),(505,596745436247938764500114251828),(509,1540300897656692758),(510,1540282755446136851),(514,9150454321264556695575),(515,2535581006341135292618279110483997),(517,122060220735638),(519,122603667521633),(526,4685968444013859700798),(527,8228216242956611608628),(528,140754200223945),(534,8191327264457543041159),(538,1144037465621373086),(553,8892303535410215682217),(555,954862087519248519),(556,64986404348308216452513844),(561,886432171481282662989499785299),(564,7969952819276588228756),(565,1040450275608436895),(566,106114952462388),(568,1315079681447600149),(569,3088737),(572,309054892152831567086397611950091439056867654382452802),(580,277332120402588641210264829996),(581,657599221734449217),(583,136347495694400),(584,139650929770592),(585,70126110063690805383864486),(587,1121523314164293729),(592,15101255839),(593,118761685311583),(596,1148548761561579679),(598,106114952101916),(601,1008928926440464542),(608,8523301091694270054569),(614,1711436585125814325),(616,108203546882508916916019270),(620,14020088501502648746021),(621,77680605164193229229318196),(624,9187518998432538239112),(625,107599010140684363212816420),(629,136904298627124),(633,9150346227178059522133),(636,139654688407678),(638,4686035998007330611231),(640,9372026980913873797318),(654,1044962121572753543),(656,106114952658996),(665,436896998113927190),(669,15638241481),(675,41210733388109899868707539066578862216),(676,72846304040972139433107652),(679,77078208289677084631572532),(681,15099723792),(682,13577312604388730724423),(685,1121524411662205030),(691,277331515939669825596911108140),(693,77380587593335931865440432),(694,77380144830940816776732848),(696,1720444882952609823),(698,3579060210200169668628),(700,139102583685172),(701,1135037413527748780),(705,108203030288100962167349295),(711,13503521126143398363182),(712,13503584177088541343790),(714,1085495069048692902),(715,1085494515534733448),(719,7416482921626991706247),(720,3991983132392807325053002493891056829720805420),(721,13171547294508356788286),(724,4685981958111478079561),(725,1148550411634647238),(736,119687567288493311217205314),(738,37783101282017120721797137),(741,9408961006404734713908),(744,309519165776233357734404456468),(748,12618036865013211799574),(759,37783101282034714451451974),(762,13134590746619634556996),(763,140754200363233),(773,37782916828106975261376585),(775,7707949547534311202693076325711932),(779,572010484829167636),(789,1040442026183917703),(791,193520556761119),(800,140202833617055),(802,1139547610023534761),(813,1751936540138848260),(814,572010484829167686),(816,1787965337157812228),(817,4538385488073689047113),(818,1823994134176776196),(819,1842008532686258180),(820,9924825742699498405954),(821,1878069772278440037),(822,314474552673922235021151223861),(823,869298644079460514),(824,1153058409174204585),(825,3547445),(826,3800421139085892173844),(827,1769972931565568044),(829,13134568226422340083780),(830,15089778950056423038980),(831,13503521126143398363185),(832,3547409),(833,8412584547321729704021),(834,139646433435713),(835,262470492295739760873408970758),(836,120960574890117),(837,1585336894333050960),(838,9445854488501685108808),(839,30528513261090074024615941),(840,3514653),(841,3547421),(842,3383583),(843,3547423),(844,3219749),(845,3252517),(847,3350821),(848,3252519),(849,1697926886896574565),(850,14352044320389790793794),(851,14499618272979467206722),(853,1148524020670759074),(854,1819512527466643500),(855,1842030525603495980),(857,14942340130748496445506),(859,4612068857384620294164),(860,13208440776058035019846),(862,1026930671908069381),(864,31435871731117794429165575),(865,3547447),(867,15385147559110341443610),(868,3350845),(869,633901471333153050184327233708),(871,633901471333153050184327495884),(872,3547457),(873,3252551),(875,279808000370424893023302664236),(877,136904298799297),(878,111225787599526599590420497),(879,314470926228392185669124931588),(882,9150666049822886010953),(883,3481929),(884,3514697),(885,123323420617485105863606303),(886,13134550210374361653293),(887,14610298737421724516418),(888,1148554809278275753),(889,9408924967160811716770),(890,193520556646417),(891,114852565035854140124340297),(892,126034354072502719557959716),(893,1040453574210543817),(895,136901277941812),(896,1860038328989687878),(898,136905372737737),(900,116553870221365),(902,14020088513050473570349),(904,136354542321694),(905,72846340934460285912645768),(906,1026900988382969956),(907,900800198816596040),(908,954843394345042004),(909,139654687866980),(910,864771401797632064),(915,7822131103828367826967),(916,1134987379439861884),(918,1143994578694602878),(919,1080944183911415920),(921,15385071003414905397316),(922,3449189),(923,3481957),(926,38388006967746293205008422),(928,3449191),(929,3481959),(931,2941239),(932,963850593599782998),(933,680096876355838034),(934,9187523509178185056352),(937,80273342496822),(938,1035908187637710950),(940,15385147574503101579341),(943,116556353404981),(944,3481969),(945,1121528813870317761),(946,1860053722890649650),(947,1008886589873487968),(948,810728206269186100),(949,657604719426961424),(952,3121529),(953,423386199433068564),(956,1121476580557750396),(957,4464575988282216226838),(958,309519165997544756919897989124),(960,968372886065676340),(961,1117012568181407864),(966,314470926191642825358326612016),(967,70126110063686956488917124),(973,119860593524904),(975,139654687866964),(976,8523422693281852891271),(977,6678284371163511169097),(981,69521425955105635424600198),(982,8486475169636828758163),(988,1085473625552068770),(994,631424382328659081766752018552),(995,72846082639502610793832584),(996,1711437685778292765),(1000,1044931881915957383),(1001,125357278396444),(1012,1711436585461194781),(1013,986407080079646870),(1014,9371648620261259255829),(1019,711649014467035166),(1027,9408924972108614082722),(1032,1157533419083047045),(1034,136352394838044),(1036,140204444623079),(1037,12080586817),(1038,37783396483986388941447241),(1040,124826276857169123925016614),(1041,140754200109225),(1042,169881056821328),(1043,77380661380311127124476073),(1044,12581188418359959740433),(1045,8560329700476840435910),(1046,544992736026632209),(1047,70126184012818126881456264),(1048,1144031963700273247),(1050,1080989268317249641),(1053,118761685827731),(1054,38388007003775639040221215),(1056,7708197100478707265419444872511524),(1057,1080973868241920017),(1058,8043748802220925706402),(1059,42208039780443733308574319003521589446),(1060,869296994543542434),(1062,981897982155816976),(1064,5172638443557316751253578446143660),(1066,1026919682832375940),(1070,138546787590209),(1071,9445872506202152755387),(1072,9445881505702947012766),(1074,12618036868861838041110),(1077,194071923400805),(1078,572024229395677246),(1079,103371643948575510516916309),(1080,25503432811),(1082,1080990362527146037),(1096,12952797212),(1103,9371972920119111884869),(1111,140204444549345),(1117,139642339319839),(1125,5192928284126082183796330581057708),(1130,111225344864161882050404425),(1131,8855464075059792781364),(1133,1080989263015518262),(1135,9371972920119112179817),(1136,9335034403677772824780),(1137,8412616104406569263134),(1138,136349978918942),(1139,999917878961823879),(1140,1144046262788145329),(1141,1026930674324283446),(1142,47189743978921096183509524786616369169),(1143,8412670170691841892436),(1144,1080990369707925609),(1145,14020340728924063236133),(1146,810733703222796349),(1148,1116972980930379896),(1149,138551351017525),(1150,8412616116501197168692),(1151,6678387956155306352741),(1152,9298185943824139755625),(1159,119860593524790),(1169,4564081967666118052877509807964262),(1186,8560325171035266678918),(1192,544992185599828041),(1193,1157565304919687264),(1199,138546787590197),(1200,1121528806822953014),(1204,972894630990495877),(1205,13208620918393929523301),(1207,109959283540021),(1209,815247201072857245),(1210,981897982156275784),(1211,869247510345326613),(1218,1148554809076883646),(1219,12618036868861838114889),(1220,37782916828108075846770761),(1221,1080990362527146038),(1222,1720444885033271358),(1223,14093884498192558907423),(1224,1540282755446382614),(1225,1878069770868924493),(1227,1878056575655624777),(1229,16710926390),(1230,3416421),(1232,136352394838046),(1233,3383639),(1234,14093884498192760234015),(1235,3416445),(1236,3121505),(1237,4612235516962065334352),(1238,563017030879158366),(1239,4612235513113774637133),(1240,314473646385412919117069566022),(1241,139104865665144),(1242,1540282755446104086),(1243,186922815889428),(1244,122060287959199),(1245,3383679),(1246,3137917),(1247,4686035992508765798431),(1248,1122437),(1249,15385134050509878386741),(1250,12617964806318856790047),(1251,3121521),(1252,37783433377478385121165392),(1253,111225344864161882049978405),(1254,12147720312),(1255,1157562001754161216),(1256,13208364209916567396422),(1257,136903760969800),(1258,119305065365576),(1259,136903761068104),(1260,119305065463880),(1261,977380080823631924),(1262,38388006967745193223577631),(1263,126451958202421),(1264,18135842874291025357209612),(1265,1878069769795043388),(1266,1157565308677881920),(1267,1157562001888608320),(1268,1085491218744918185),(1269,12952797214),(1270,1040455223679312073),(1271,3137889),(1272,210562987049040),(1273,13134644792563942072388),(1274,38388006967745193424904223),(1275,187473242865744),(1276,1044934630695026821),(1277,16712081641),(1278,119303454769224),(1279,432393397278793751),(1280,9150454321265228111959),(1281,106114952101918),(1283,1157494381789249600),(1284,31133566520765789206003734),(1285,1153058408301666473),(1287,3416405),(1288,436900846606368788),(1289,136901278072884),(1290,197368847515728),(1291,188572754493520),(1292,27918082128),(1293,3579060210201847570461),(1294,1589840494832894014),(1295,1044962121573015718),(1296,3514721),(1298,1720444885033402462),(1299,3449173),(1300,115465033918161135642271766),(1301,3579091735399239286804),(1302,9187289258769737392180),(1303,1031427680908943508),(1304,544997684298915857),(1305,436900846740611092),(1306,14093884498192558989367),(1307,9408852905719019782279),(1308,7084252354570109820981),(1309,140204444623049),(1310,106113475526684),(1312,3579091735399373602836),(1313,81919253839900),(1314,86865781104670),(1315,572025879401341022),(1317,8117540287063462060180),(1318,900801844728102964),(1319,314473646385435442613838397520),(1320,136901278269492),(1321,16711122996),(1322,1116974629257904180),(1323,16979525716),(1326,1080945831702069300),(1327,262470492037476332793191841836),(1328,123709488226505),(1329,136902620020788),(1330,1121528812863496361),(1331,9445818439365111021737),(1332,7933005284632488460420),(1333,307042983687519092713074475045),(1334,116558769324096),(1335,3468379745757778124822),(1336,1153058409308422313),(1337,945888953394594153323787960340),(1338,140202229817503),(1339,14056905430107817664580),(1340,119310501478486),(1341,119305065381960),(1342,2535581007550171806208149089067037),(1343,7707625167042290613441295746039828),(1344,972895730502197383),(1345,7748194942241286616875219410231340),(1346,4686036006804967432272),(1347,841892318614237775160523653149),(1348,436895898468384788),(1349,3514709),(1351,98962489475124),(1352,116554675683392),(1353,123709420126272),(1354,117654187327552),(1355,8892375584755768656008),(1356,10536878144),(1357,1135012667536121911),(1358,77380144830940816575373488),(1359,3449209),(1360,38388006882157006946795568),(1361,3383655),(1362,15385147569556373020745),(1363,13134550211474074664996),(1364,1040442026653720711),(1365,77380144857964063808397509),(1366,22885113960),(1367,8560158544446727987336),(1368,2150128559605231334346751075393563),(1369,77380144857964061660651685),(1370,8892235973167320187016),(1371,37782916814587380084842556),(1372,563016480854794300),(1373,11806425149670295044113),(1374,4612235510914549719069),(1375,9482747966750613733440),(1376,9334953320186674749492),(1377,2271904730338006202848682145497134),(1378,3449175),(1379,12618009843415648755743),(1380,34156213174254881670037540),(1381,3449161),(1382,118209647952019),(1383,314470321470415540720478142508),(1384,140754200436937),(1385,389300641935232441916208542080267184160785),(1386,229256563998780),(1387,563017030140936252),(1388,563017030140821564),(1389,51081285320315832667643977),(1390,12544240880419607224340),(1391,8892235963271715520648),(1392,7933059317379904643124),(1393,136904231616608),(1394,633883637721679581682416230494),(1395,4686035998007330529311),(1396,209465488793694),(1397,138546787131445),(1398,3514711),(1399,27649646686),(1400,572025878663118910),(1401,14093884498193834369086),(1402,436900846740586566),(1403,4612235505416387600413),(1404,208915733127276),(1405,1531270608053510173),(1406,208915733127228),(1408,66498853138133533345374260),(1409,8412616123095850721344),(1410,119311306784854),(1411,1080989263283986486),(1412,1540282755446382662),(1413,105561236963381),(1414,15385071003415039746116),(1415,1585329197751713809),(1416,1040449724777824310),(1417,1531279404348096585),(1418,103367253227169749989515346),(1419,881501563393400308432514744324),(1420,209462669901844),(1421,14021056788617746677780),(1422,1153027620096827559),(1423,9482747976646218530880),(1424,8855464099249048592480),(1425,105565196853312),(1426,8855464086055177527368),(1428,1585320401457225801),(1429,1026930671908069430),(1430,14295203894),(1431,131954348261472),(1432,519972560685230346670207241320874834755615),(1433,574473699433001609407595872390),(1434,3837359660480806289416),(1435,4686035991410395021332),(1436,1697925787183620173),(1437,54406975089944277239275572),(1438,1855551773201834004),(1439,940942028867007175288410374204),(1440,572025878662840351),(1441,1711436586065731685),(1442,34156139369260889317965872),(1443,1035953266741813313),(1444,99136086627470547662479430),(1445,972895727079465095),(1446,14093884496543895789647),(1447,900799097895395409),(1448,8486502191785355886792),(1449,109955995148341),(1450,572010484829143110),(1451,12618144956902162473030),(1452,9445818464106941358256),(1453,2271904729128305565936462770585606),(1454,7822131125819473125460),(1456,118761684983831),(1457,1148548761762881695),(1458,572025878663061564),(1459,10536615966),(1460,139646432976949),(1461,1135012667535581237),(1462,1035923583149596809),(1463,105565196853300),(1464,963875879145365557),(1465,9482770505089715929152),(1466,8855337974270226407476),(1467,125351036985397),(1468,436896998114246687),(1469,16710795318),(1470,117653516066869),(1471,131948912058421),(1472,4612235510914549817373),(1473,5030594692506652276759762519441468),(1474,702608274738290709),(1475,136902083379264),(1476,14093884496544566927454),(1477,98966583017502),(1479,32038674276312695781498884),(1480,3121509),(1481,309521886043808464727020372004),(1482,1013428677844263110),(1483,1013430327178879174),(1484,14093884498192089227295),(1485,12987079838375413538833),(1486,257522661627167870579594543126),(1488,42540407589477549259031706479166587036),(1489,1144046262788087982),(1490,118761685573767),(1491,38388006967746293204910118),(1492,14093884498192089145375),(1493,7379508363184359145493),(1494,9371756723147742289941),(1495,37782916805580179890470932),(1496,1153061708514517182),(1498,136905372786913),(1499,123151745294389),(1500,572025880273813564),(1501,4464580491881843671062),(1503,9371981942711529709673),(1504,4686035992510107934751),(1505,136349978918976),(1506,103366240018453),(1507,8855473099851636269140),(1508,1035946675980845223),(1509,74959230527719588487643191),(1512,272378244514564324466885181462),(1513,1080950779504418839),(1514,13208364209916567396390),(1515,1035953272043544681),(1516,1148541614534877334),(1517,1035953266741813302),(1518,136354542321728),(1519,1085495069048594558),(1520,4686035992508765560861),(1521,8855473082259047522356),(1523,15385147569556574478404),(1524,1531279404750774345),(1525,13208332683068834390054),(1526,1080956828496298056),(1527,1134992872366907446),(1528,1134993975838171159),(1529,1080990367828877417),(1531,111225344855152483302244369),(1532,15385147566807795408932),(1533,881516073602648979636755275844),(1534,126037194979186909125451844),(1535,123314603042287727034376258),(1536,111225344864159682825822285),(1537,193520556793887),(1538,136347495440437),(1539,69825498669118),(1540,193522570109019),(1541,869299739899117598),(1542,1711437685778686053),(1543,77078171589914098054824056),(1544,14093884489946423025695),(1545,1148536666665377993),(1546,262463237744553761983627837444),(1547,59487983381331663684235822655876169829),(1548,981897982156210240),(1549,193521630584909),(1550,77380661380308374654361709),(1552,572025879535558750),(1553,13208377720165357969481),(1554,14020097521898996146236),(1555,15385147569556574478372),(1556,25502392427),(1557,208915598377019),(1558,208915598368797),(1559,5030631860931160827499673347932220),(1561,999917329072070806),(1563,1711436584655921197),(1564,15385147564608570695757),(1565,77380661380308928101482672),(1566,13208337187768912715823),(1567,122060287959175),(1568,13134568226422474448964),(1569,1157493281471856694),(1570,210015244607582),(1571,1085478024068276390),(1572,631422264937479220554432806964),(1573,1071984270166909129),(1574,1148550411634532553),(1575,1711436585125765173),(1576,108312969494662),(1577,14093884498193834369118),(1578,631425591512805177070622081214),(1579,1040449725718405270),(1580,3088713),(1582,1153061708514443471),(1583,139646433435701),(1584,2271899778577775274351287710793772),(1586,9445818460806795624557),(1587,9445881516150925041883),(1589,1148550411701772486),(1590,123158188204128),(1591,186923084324932),(1593,1279107510351142932),(1594,792729753027379335),(1596,12952797238),(1597,544992186539450462),(1598,1040453574143418569),(1599,13208422760010325221414),(1600,193528073035870),(1601,70126220906306276918108296),(1602,72846304000439192561197192),(1603,9150670547930928717944),(1604,940937193163791767716250689618),(1606,1148554810352263390),(1607,9372080983420290474079),(1608,122408425186410819356295234),(1609,111225787599528250737033264),(1611,139101106806848),(1612,72846340893922941464002696),(1613,7822068058931142991945),(1616,96768164659336),(1618,208915598770267),(1619,972895730905194655),(1620,574473094970082794893887996036),(1621,4868352776762445137906007257776264),(1622,8560262142083443769477),(1623,574473094970082798742581878982),(1624,65289669010057028514799751),(1625,12952256540),(1626,572024230268117086),(1627,1153061708514181295),(1629,1144019866924539957),(1630,128108070903905),(1631,10670751772),(1632,107599010100150317097787465),(1633,1026923530653311108),(1634,8523368653936024666281),(1636,72844274669414608440197254),(1637,140754200363221),(1638,13208337187768711651407),(1639,1080973869852729398),(1640,125352446558273),(1641,1585320400517718047),(1642,208923115102268),(1643,1148538315999994054),(1644,114855037223830736656498795),(1645,1148550411634417862),(1646,23690420328),(1647,66527433597022),(1648,1148554810150944999),(1649,16175145189),(1651,1148545463832207567),(1652,193520556679241),(1653,1585329197751713865),(1654,1121528812863561921),(1655,38388006967749042185756752),(1656,1531279404348022804),(1657,13134590746619634556964),(1658,206716307038281),(1659,1085473624411103304),(1660,194072191795260),(1661,12617996332616766644255),(1662,4169450606599229415441),(1663,8892235963821471334536),(1664,14020088513050138026021),(1665,136904768757953),(1666,123153423269941),(1667,122060287959111),(1668,66527433597008),(1670,15975623494759893843988),(1671,8486529200182671515712),(1672,436900846740586518),(1673,4686035998008270037021),(1674,209463475421264),(1675,1540298698834763798),(1676,309519165813126866773551358005),(1677,968384432145875092),(1678,8412616123098266935360),(1679,4686035998005518393373),(1680,210564866326588),(1681,4686035996356855111709),(1682,563003286044172348),(1683,8486475169636828758150),(1684,1148557009173881022),(1685,206716307120201),(1687,436900846740611094),(1688,1148554810352140457),(1689,1148554809076883615),(1690,15100018716),(1691,1711437685778194461),(1692,1010191111469124477347149619227),(1693,1035937876733272169),(1694,1153061707239252167),(1695,553996086789464086),(1696,4612122919274128310294),(1697,563009333559427132),(1699,25300836446),(1700,72845750530553640209686664),(1701,1711436586065240109),(1702,1585320401457192977),(1703,8486403092796035375156),(1704,8855464081656862548032),(1705,17614360247762339142214889415664353284),(1706,8781695141207252517064),(1707,193522570108959),(1708,1008899235062554720),(1709,9445881516150320775343),(1710,123153423269953),(1711,507587455961990950705516560388),(1712,16175145161),(1714,127008492937417),(1715,436896998114123807),(1716,118761685901462),(1717,140202162692255),(1718,77380144655278989490012314),(1719,119859720708242),(1720,139102583947318),(1721,99135939067026007887781958),(1722,7896071221203576725568),(1723,103366241058949),(1724,4686035998006323879967),(1725,16712081633),(1726,14093884498193632993367),(1727,9187564022331767816328),(1728,5030607094577097779253734966329480),(1730,9408843898519966613556),(1734,1573027),(1738,136905372541121),(1740,864771401797632121),(1741,99135754595081671299113028),(1743,15638257865),(1744,886464203882927368394676707396)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722931 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17cc14f8a6717c5 0x1b0c54f826b04a2 0x173c395872315ae 0x225c29984bd0bae) (w 0x221c2bc848101a2 0x21ec0c88185009a 0x1fbc26d846d0a42 0x672026c4ad0286)) (q (w 0x1472061c19f0426 0x283c67842138a4a 0x1464099888288db 0x30c10f889317c6) (w 0x224a099c505033e 0x220c55a8d0907a6 0x14840998521105a 0x2a3c026805f000a))) (q (q (w 0x1360a787a5058e 0x10aa099ccdd1a99 0x95c54744ad8662 0x136e4e08780898b) (w 0x10a227bc4c510f5 0x17cc3bb8a21076a 0x136e26d843715c2 0x13da28dc06b0115)) (q (w 0x1d7226dc3ed09b6 0x142c36e8559161a 0x53c59d8a8e89ef 0xfb4570881b10fa) (w 0xfb457085f28a4b 0x17fc3768b8e8ad3 0x2a8c5a186110b06 0x1db44ce89a717f2)))) (q (q (q (w 0x224c2ac85690ede 0x2234265885908a6 0x4f4445835b064a 0x2c042f48303112e) (w 0x2b842928883010e 0x1e0400c887b07da 0x4f626d8437111e 0x21f405f804d0ed1)) (q (w 0x206c10680f910b2 0xfb409e84db086e 0x3960728458827b 0x334a1f6c6a30be5) (w 0x269c59f44598782 0x16cc3ae84db933a 0x2b72292c5590a2a 0x283c17885590cf6))) (q (q (w 0x14c46544569933a 0x62a298c071064a 0x62e2208159064a 0x1e3a0f2c4e703c9) (w 0x1784155800500be 0xaae29784510886 0x1cba0cdc19b0115 0xdc4254585802e)) (q (w 0x16ee2408cde8b1b 0x221444a8097110d 0x249c19489388baf 0x180e1fb86c68c03) (w 0x181e22f84650f35 0xd7a30dc44712d1 0xba417385850a52 0x18c61f083628c3b))))) (q (q (q (q (w 0x15dc1a9464985f6 0x2f7c295881286a7 0x212c30a8157107e 0x14a45ef4577806e) (w 0x1aaa01bc0371096 0xcd421545778aee 0x2be41c08d728cbf 0x1ddc374876f134e)) (q (w 0x79c51243818be6 0x7d409c467b931a 0x7d62ed89b28273 0x1ea351ccf70b19) (w 0x6942c6407b8396 0x4d62538134834b 0x15220e5c5351539 0x144c2f945498872))) (q (q (w 0xcae195882a8d53 0x248a244c54d0911 0xda4191437b86f6 0x1b1e17886f88647) (w 0xd8219dc50b0675 0x23aa374c071089a 0x21ec37486ed8bd6 0x95c04580970a0a)) (q (w 0xebe1d783b304b2 0x1c2a1d9c6ed10f5 0xc2c175841513c6 0x243c1ef838b06c6) (w 0x1fc44df88b70936 0x22d40a58bef028a 0xca41d98071089a 0x25c045850507ea)))) (q (q (q (w 0xebc23a825904ae 0x236c1268bda875f 0x1fc45f088b70bd6 0x21ec0a581450f9a) (w 0xebc12c8257116a 0x20021d7c0970652 0x2c8a1d9c8030a12 0x27fc20c4415875e)) (q (w 0xc2c20086fd1346 0x145c1f782a305d6 0x17ac6a888c50b4a 0x25c25b84151136) (w 0xa8e1d7808b07ea 0xebe45085111155 0x2592151c1530545 0xb7a1f7c97b0a1a))) (q (q (w 0xb7e20084031852 0x319a20ac54b19b1 0x2c54512449b8c7a 0x1b3e55586ce8a97) (w 0xa6a376c00b0b09 0x6ec26e429b834e 0x22fc15188c08df3 0x17ac41a472f919e)) (q (w 0x241441687b28f1f 0x20b4186479b925a 0x2e946c0430d8f46 0x1e8c49f81770426) (w 0x84e18685f10ece 0x1ddc51084a30979 0x84c38b89070be6 0x25c3cd80b5017a)))))) (q (q (q (q (q (w 0x3cc078814f02a6 0x18fc2bb8a668427 0x14143c78aaf061b 0x252a109c0f10426) (w 0x27ac0a983291782 0x36c07087668947 0x148e2918a1e8f1f 0x2daa3cdc49f187d)) (q (w 0x1fd652988b502a6 0x54c409c85d11a1 0x1fd4151897e9037 0x20e642e897e9057) (w 0x50c4068bf10a65 0x2344415894b07ea 0x15bc2bb48399072 0x87c31f88271762))) (q (q (w 0xc6c0698b9c9097 0x1efc4148afa90af 0x50c0a787e5101a 0x20ac4a583f50292) (w 0x21dc4b880289053 0x20a641488fa90bb 0x20a44bd864f11f5 0xcfc25d48819072)) (q (w 0x283c4d1872116ae 0x2d5a44ec47f0dfa 0x100419e8341142e 0x217423f83f5113a) (w 0x2b4448a882b1296 0x20a44bd88391102 0x25942858028867b 0x260c2ee881912b2)))) (q (q (q (w 0x22045688915067a 0x25ec41c887712e2 0x294c41c433d9052 0x18fc61d433d867a) (w 0x1b6192806c9053 0x20ae07080db0e51 0x240241cc1531535 0x20e44a5485d8bd6)) (q (w 0x109c23a8cdf1073 0x2d43948327116a 0xcf449d882b0882 0x220605e85ed1252) (w 0x6842dfc5bf1895 0x22762a08945195a 0x23441e9814f0f7d 0x23ee4bd82571a12))) (q (q (w 0x150444e83251289 0x5d44a588fb113b 0x384415881b116a 0xcf449d84411a36) (w 0x240603885ed1252 0x22d42f088fb12fd 0x17844bf88b51072 0xfbe2f0897f07de)) (q (w 0xd7c1df82eb1455 0x1f1c2a0894b06c2 0x294038862b07de 0x1ca4193842708ea) (w 0x2f44158441016a 0x17b4494833d1276 0x2204282802c87df 0x1ca419383ef02ee))))) (q (q (q (q (w 0x1c422080bd016a 0xcf449d85e112fe 0x5521f7c5ed1252 0x331416a89730122) (w 0x6841228325031e 0x14140ba894513f2 0x37c070882b1036 0x25fc1f78d1b1202)) (q (w 0x214c2f0844100e2 0x17b4494833d1276 0x53c04c8d088123 0x246048885d1026) (w 0x2734048881b1295 0x2661e68d088123 0x100c1fb83f90d0d 0x36c5ec43ef8812))) (q (q (w 0x24443b43f9887a 0x33d42398d4c8123 0x15044988939120a 0xbe2239c52b0a7e) (w 0x11fc6a3462b9686 0x204e23f867a8f8f 0x22a40dcbe30be5 0x1b5c115482b8a56)) (q (w 0x69c0c9819e8457 0xc9c17f8183039a 0x13841b08363105e 0x10a20e6c54300e2) (w 0x12bc44c483981ca 0x294418582c91072 0x22342f8852110fa 0x396072842b064a)))) (q (q (q (w 0x297a0e6c5dd0399 0x32942c1827b090a 0x2a8c2e28b4504de 0x2fdc3ae875b134e) (w 0xc9444684cb0a0e 0x29442ac887f111e 0xa9c10284eb1112 0x9be2f8852110fa)) (q (w 0x1fbc13780710715 0x1774445854301ca 0xf8c3d283bf06fa 0x5944a2426f839a) (w 0x2fdc3ae899d19e6 0x1a4270888d0a0e 0x1e94102826f000a 0x13ac44481cd07c6))) (q (q (w 0x150c2f8852110fa 0x29442ee888b0ab2 0x16e41658610839b 0x309c39b875d0f0e) (w 0xefc417816519e6 0x294444685070ab2 0x9be2f8852110fa 0x9bc1b1802f1289)) (q (w 0x17744458543064a 0x2512137c069000a 0x335c005427b89ce 0x223409388470b36) (w 0xd7c181802f04f6 0x2224002806904de 0x17742d2854309d6 0x277444c426f839a))))))) (q (q (q (q (q (q (w 0x9ee52884751b0a 0x122c165c0db0851 0x1fbc13d8425064e 0x222c0e6826f01ca) (w 0x17c4290887d0bba 0x73623a886c81cb 0x17ec15487810852 0x13ac4448d311132)) (q (w 0x17c4290887d14a2 0x1fba137c0e51126 0xefc2128ae7083e 0x22245288cad0716) (w 0x17ec0e6427b89d6 0x17c4290887d0552 0x736275888914a2 0xbc57383bf08a5))) (q (q (w 0x294406f882f0fde 0x10a419284eb1112 0x224c034827b039a 0x736137854301ca) (w 0x2262137c18709e9 0x39444981cd1a62 0x736243886c81cb 0x1fbc43684751371)) (q (w 0x29442fd82a9039a 0x148443e84eb1112 0x2a94509427b8be2 0x29441e684c30e42) (w 0x221220fc4eb1112 0x34c4449841f027a 0x9ec44c80e51106 0x9ee15681cc81cb)))) (q (q (q (w 0x341a072c0e510f5 0x107e18785ef08ea 0x114e2fd82a910d9 0x1f2a072c0e510b1) (w 0x11fc5c0827b1716 0x17c4290887d0bf6 0x2224072888714a2 0x1d2c07c448b89d6)) (q (w 0x2cf4185870089c3 0xfd427080a5005a 0xf4c3d244e18a86 0x4ec47a81411a86) (w 0x156443d8d670fde 0x122c44c8a3b1126 0x29442f8852110fa 0x221c1fa84eb1112))) (q (q (w 0x177c509888501ca 0x216451680028917 0x220c0728887111e 0x172c44944f58916) (w 0x21ec081889909ea 0x221c275888914a2 0x1bfc245888301ca 0x122e13e81b881cb)) (q (w 0x13d639085cf15a9 0x2944441810310f5 0x112444284eb1112 0x13ae0728443110e) (w 0x2214275854f1131 0x3942218449110e 0x1c8467444499106 0x114422444eb9326))))) (q (q (q (q (w 0xdbc54140e581ca 0x886110808a86df 0x53c3f78b9b0f49 0x173c16f44498286) (w 0x94216fcca50c12 0x1e4c3618ac5136a 0xc0442a45218f32 0x68459981930606)) (q (w 0x150410f804d188e 0x1c41ff833913b6 0x73615a81cc8603 0x95c43e81430fde) (w 0x17ec072889510f6 0x21c44b854f9112 0x1ddc51084488b73 0x16e444188890be6))) (q (q (w 0x225443d825710fa 0x2b0444b444981ca 0x39444a84490a9e 0x11f457744498b72) (w 0x3074446454f9112 0xe6c18b85cf1356 0x280c068841b082e 0x226443d821f0c7e)) (q (w 0x104c2bc88970892 0x153c4d1888908fa 0x840af439b90b2 0x2c2420184010632) (w 0x34ac2f4888507ea 0x21ac5078a9f1116 0xd9425c87210e46 0x22542a789a307fa)))) (q (q (q (w 0xf0c23e887b01ca 0x2dbc1cd88891126 0x26b20afc0e5112a 0x1dec2e7888d183a) (w 0x280c06884810a66 0x216443d821f0c7e 0x15e444b84491132 0x222407288950826)) (q (w 0xc66072889516de 0x21f20d8c0e50361 0xc021b2c1b11406 0x26b44428557104e) (w 0x18fc29985cf07ea 0x112444c8859043e 0x220c2098579112e 0x120443d80d10632))) (q (q (w 0x22545b7888906ca 0x6c4130430181ca 0xc662408a0284c3 0x34ac3bb8a210972) (w 0x22240728895079a 0x6c443e83011126 0x21f418c888886cb 0x16c416f43198362)) (q (w 0x269c38f84b90792 0x33ec38589a3141e 0x235c28985e9110a 0x104c2bc889710f6) (w 0x57c44480e5112a 0x1fbc1b283011126 0x222a0afc31904c2 0x17a43b785cf0cd6)))))) (q (q (q (q (q (w 0x57c2eb85f31776 0xc6413087ef01a2 0x104c2bc889710f6 0xc0444980e5112a) (w 0x9866a3888882bf 0xfcc16d829d0325 0x312410f863f0292 0x2264446881b0a12)) (q (w 0x4f42f988850892 0x21f4026815f110e 0x39444a887b04ae 0xc1446b413d90b2) (w 0x6841af8769100e 0x4f40c5832502b2 0x95c282887d009a 0x1c422082610be6))) (q (q (w 0x216443d8817010e 0x57c44384491132 0x2dba043c0e5112a 0x2dd447e8d4f1096) (w 0x226442c80e5112a 0x222466f80870892 0x2dba043c0e5112a 0x4f60728895029e)) (q (w 0x11d40af840b110d 0x14ac4144261810e 0x353c68442df843e 0x4f43d283cf05be) (w 0x216444480e5112a 0x112444c81b110fa 0x353a09ec2611106 0xefc68488fd1096)))) (q (q (q (w 0x226442c8261027a 0x222407288950892 0x332209ec1b110fa 0x4f43c0806502e2) (w 0x13410f86f3034e 0x216440b81b110fa 0x57c44384491132 0x1e92026c08708ea)) (q (w 0x4f644483d3029e 0x22545ba8d6517c5 0x11d40af888701ca 0x4f45b74087810e) (w 0x13444980871a12 0x13607288951112 0x2252043c3251989 0x12dc43d80e5098a))) (q (q (w 0xdcc0fb404d809a 0x4f60ad892c81cb 0x2bc20adc5e11271 0x84a0afc93d1062) (w 0x5bc12280f119fe 0x87c419815f0d56 0x2441638a95053e 0x56c2f689190bce)) (q (w 0x33520adca670286 0x11cc09e85c30f12 0x24f4152859908ea 0xb3c3fe87b31682) (w 0x50c0a9814f152a 0x19bc135821f058e 0x179c048815b1066 0x19dc362825a827b))))) (q (q (q (q (w 0x72413981e7056a 0x291c6108ad710da 0x1ff449e85fb1266 0x5243ec415b9062) (w 0xb1c117814302b6 0x24b42f380910c7e 0x13209ec13d0ca6 0x17ac026415b8cde)) (q (w 0x6c6149804c82bf 0x48e12081230021 0x7fe52f81ff18c1 0x2e22109c4ab181d) (w 0x384256424189a2 0x98616182e084b7 0x2af406885cf0a65 0x1fec3eb84811146))) (q (q (w 0x2bec2e78ad885bf 0x130c3908a0f0506 0x25f46ca891685c3 0x20246ca87f88603) (w 0x50c5d585750633 0x274c4ec84510292 0x22842f085f114f6 0x14fc431436588a2)) (q (w 0xd94488864f0bf2 0xdce411887286cb 0xe6e1b28d950c76 0x67a1b9cd9506e5) (w 0x177c42382d9092e 0x348a1f9c5431b2a 0xc643f08487056a 0x19444a381430292)))) (q (q (q (w 0xc041b9864712f6 0x22c41b28d950736 0x2552180c3651b2a 0x178402643198bba) (w 0x24a2180c30106cb 0x3921b9c93b067a 0x7bc0c9439b894a 0x79c0208c1483df)) (q (w 0x2c4436828104e2 0x2d946108d110156 0x11fc30b8b550bf6 0x9544bc440b87ea) (w 0x129421444498602 0x125e2328a4a88e7 0x14ca262c5ed1249 0x50c1fa880917a6))) (q (q (w 0x131449b8153128e 0x346a262c449009a 0x1614268c0b501b6 0x6840ba8ca9064e) (w 0x2fb422085ed0bd6 0x112402684c51222 0x38420784268a67 0x25f22a7c441064e)) (q (w 0x25ec0f98b410c4e 0xa4c16b866f059e 0x5d4122819704d6 0x13442a78585017a) (w 0x20244a389790b1a 0x14cc2828bed009a 0x54c22483011222 0x10a2299c143098a)))))))) (q (q (q (q (q (q (q (w 0x43c22080e708b6 0x914134811f013e 0x1614478854e813f 0x11042f684d10a62) (w 0x27c0ba8979128e 0xb4416a88490bd6 0xc04488858d0a66 0x13140a98449009a)) (q (w 0x27e45888730286 0x47e29483251959 0x9a63ec82a30fad 0x6b2222c445092d) (w 0x121c4c644498506 0x13166278a5e892f 0x35da299c7c70be5 0x83c16d417b82f6))) (q (q (w 0x29041fa892e841f 0x22a2a7c3cd061e 0x1fd44a5417982f2 0x230456d88c48aaf) (w 0x15d646488cd117a 0x15e62ac85150c15 0x22822dcc4751a65 0xfd42bc85cb88a2)) (q (w 0x22a45bd8443114a 0x175e45888b50bba 0x175a2f5c3f50af1 0x2c4428045d78bb6) (w 0x35f4452832b083e 0x15f4606877f1376 0x22dc45381271146 0x22d431d86510bbe)))) (q (q (q (w 0x22a429785db14e2 0x17be2eb88b10bba 0x49c21286210cad 0x175c29783251046) (w 0x70a305c8a70bde 0x288457d862f01b2 0x13343c28789144e 0x22a42ac85e1009a)) (q (w 0x182c45283f50bba 0x229c44d88b1116a 0x22d20e1c5db0bde 0x22942ed860b883e) (w 0x70c45085150052 0x22c42ee88a9115a 0x70e5bd88a70bae 0x1dfc4dd8b990459))) (q (q (w 0xc9413c88a5184a 0x1bc4423804d116e 0x176c45a85df0bc2 0x22c42ee88a90a5e) (w 0x70c2f7889b0bae 0x194e0a887a6845b 0x30943c387610dba 0x18e402688b704f2)) (q (w 0x17e42ed85e10fea 0x177445488a10a5e 0x17bc44d81c3045a 0x1fc20e1c8b10bae) (w 0x11fc24088b71a66 0x70c045422d88ea 0xa4c5a080908387 0x34cc404429384d6))))) (q (q (q (q (w 0x11d423f848112fa 0x10fc19288468baf 0x17e431085ef8a5a 0x10fc1928127084a) (w 0x107c4c146218a5a 0x177c310466b922e 0x264402086de8cdf 0x19de23f8b571afa)) (q (w 0x15644ce89a71081 0x1e4c562841a8d87 0x229c189885a8d8b 0x2acc36546df8386) (w 0x1bd40a087a68de3 0x35e44f187f10e42 0x228c1b282f104f2 0x2bdc3e646ff8bbe))) (q (q (w 0x110c02688a50292 0x226c3278a710bc2 0x258445185fb0dfe 0x1b7c0e184e70bbe) (w 0x1bfe42d85dd1152 0x243a380cb810f99 0x13f21f0c3d907c2 0x129c65787f1077e)) (q (w 0x1d4a253c32506da 0x12d4215804701c6 0xf84642811f0646 0x12dc29385dd094e) (w 0x1694180889b0dbe 0x10fc40c88b7064a 0x70c37f88a1114a 0x10fc19284250bbe)))) (q (q (q (w 0x38e37f88a1114a 0x26ec3c482c306dd 0x100437e8a8b1346 0x47e23f85fb07ea) (w 0x139c1ac82eb16f6 0x22dc1f085dd1152 0xc0444d80e3191a 0x1b7c37f88a10b4a)) (q (w 0x2dea1b7c1c30a4e 0x22dc1b7830b0cba 0x70c36f80e3191a 0x268c4dd826086df) (w 0x32bc1df868b0e3e 0x197408f830b05ea 0x22a445688a307ea 0x177c08fc47f1142))) (q (q (w 0x172c1b7845506da 0x149c2738c8d116e 0x1bfc180889b0bba 0x38c36f81c30b4a) (w 0x206419184b084c3 0x1b7c25b81c30bba 0x1bfc45083e10b96 0x98407184130386)) (q (w 0x1bfc2e542618bbe 0x206408f88b68647 0x98422a836d0646 0xc0444d80e30bbe) (w 0x16942ee84e70dfe 0x21436f81c30a4e 0x1cb463980a281c7 0x35fc077806501ea)))))) (q (q (q (q (q (w 0x2eb4141823b02ca 0x32ec02681490fce 0x25f438386730d26 0x256c0c885791626) (w 0xcf41fa85dd0556 0x245c02682270652 0x24f42f080e308a2 0x15e41298b7281df)) (q (w 0x38c2ee85f912b6 0x14bc1fa8329067a 0x194453840f5922e 0x38c0e1ccbb023f) (w 0x17741f98cba84c3 0x9844a6882300e2 0x24f4071804d01ea 0x3be43c85e101de))) (q (q (w 0x3bc07ac43b0385 0x1c6a0e1c87901c6 0x110c4a680ef0cd6 0x70e2ed81c301de) (w 0x1d8a08fc43b023d 0x38c65d80ef0886 0x70e1b281c312fa 0x1e84310818b1139)) (q (w 0x14b41ff80710a62 0x3bc0e1843f0bc2 0x70c07a894c8387 0x3bc07185e1009a) (w 0x3be3cf85dd10f2 0x13207ac2530099 0x173430641c39022 0x156428a88d484c3)))) (q (q (q (w 0x1f72155c91d13aa 0xa0c30843238af2 0x1d743eb89a706db 0x247415581490ab2) (w 0x153c2dc88008557 0x1e243088b250ab2 0xa0c57d8d671516 0x177420980e3015e)) (q (w 0xfd440c85e1009a 0xdbc19187d486df 0x18ec2ee88230292 0x177c2f882ab07ea) (w 0x29c42f0804d0bba 0x14bc093857d0c76 0x1dcc0a18bd28557 0x24940a487e1015e))) (q (q (w 0x13440c82ab0bae 0x2332155c5e10bbe 0x13440c832384a6 0xdbe15580e30bc2) (w 0x38c1f0c5e101e9 0x12c62ef8924894f 0xff420080210ced 0x1e144d189bb144e)) (q (w 0x1c3426243fd8efe 0x13162be8126896b 0x29b21f9c07107e5 0x13146be44fd894e) (w 0x13469b877f1376 0x246415580ef0bc2 0x176c49484fd0fae 0x129c45f8d031236))))) (q (q (q (q (w 0x14544e444c58a5e 0x17ec2ac8903079a 0x2474337857d0962 0x17740938763157e) (w 0x246c26284430bf2 0x22fc2ed8d031252 0x12c62ef84a70a5e 0x11fc06a83f507f9)) (q (w 0x27bc6be43fd8206 0xa42d885a70d16 0x17ec1fe8c290c12 0x12c407182ab01de) (w 0x17e42ee83f287fb 0x14bc2f88a7b120a 0x303428a8a7687e7 0x13162bc82f10ab2))) (q (q (w 0x3bc1f985dd125e 0xfce1ff85db06e6 0xbc41e682830a49 0x24bc53d87d90afa) (w 0x29c40a4804d19c2 0xfcc31d85e10bba 0x176c1b985f107fa 0xfce29784b107fe)) (q (w 0xdcc1558819126d 0xfcc25883ff0bb6 0x2bc58c8d368557 0x52449787d905e2) (w 0x40c2f085dd009a 0xfcc18082ab01de 0xffc2ed837301c6 0x340c49642ab8962)))) (q (q (q (w 0x12c425180e287e7 0x8ec26a8bae87fb 0x1e2c3bf86730eca 0x135605782830c1a) (w 0xaac1f983fd01dd 0x198c05943fd8a5e 0x1f6a059c5150ab2 0x149668184fd8292)) (q (w 0x14940598d03128d 0x29c4026874d13b2 0x206431d85e10bba 0xaac1f983f507fa) (w 0x14bc2f885db06e6 0x2332155c4b107fe 0x1340718253176a 0x230a1f9c2ab0bc2))) (q (q (w 0xaac1f983fd894e 0xff615583fc87e7 0x17ec2ac84d51a69 0x13407788c5044e) (w 0x17dc2f086390bba 0xff425388c107ea 0x12c429780e307e6 0x176c2ab43f38556)) (q (w 0x2dc402643f387e6 0xb821fec0e30bc2 0x5043e787a907a6 0x138424087f316ce) (w 0x23142ba855900e2 0x38c32b836f04a6 0x178402685dd096e 0x176c1b9852f0bf2))))))) (q (q (q (q (q (q (w 0x12c415583fd07fe 0x94c45e44e187e6 0x19b41858cc50a4b 0x20642de80ef0206) (w 0x176c1b983fd09c2 0x178409385f9009a 0xffc29780e309ce 0x13861f982ab0962)) (q (w 0x3bc1b78579170d 0xfd425388bd0206 0x138422882ab01c6 0xaac1fe83f30962) (w 0xaac2ed83728557 0x124a155c4b107fe 0xdbe5d188e909f6 0x283c4f182350811))) (q (q (w 0xbc42fd86190f22 0x10a423a8c2087e7 0xfcc15a87f301be 0x21c45e43f38afa) (w 0x231446880ef07e6 0x38c3b188190b7a 0x1342ed85dd0962 0x110c09385f90bc2)) (q (w 0x21e253852f0556 0x27921b7c36f0a01 0x231446688bd083e 0x21c310836f0c76) (w 0x178425883ff024e 0xcac25385dd0bf2 0x21e155852f0886 0x1e441288b61131d)))) (q (q (q (w 0x138a093c2b50d7e 0x49c4ce89a71a02 0x2c0c27f8515030a 0xdbc2ac85fb117a) (w 0x1fcc46680ef0bde 0x230c2508bb50c72 0x177425883ff118a 0x110c19584a70bf2)) (q (w 0x14bc2f0804d044e 0x176c043855701c6 0x29f444840e38556 0x156448382f10a2a) (w 0x18ec3a689470bde 0x155c071811f0ec6 0x17742ed804d010e 0xaac22185e10bf2))) (q (q (w 0x21e29784b107fe 0x22a071c0e10b09 0x177c48d4087810e 0xbc426d40ef9a06) (w 0x38c214411f8ab2 0xaae2f6804c824f 0x132093c2cb024d 0x136436142cb97f6)) (q (w 0xcae4d3855909b6 0x309a1b7c5fb04f5 0xfce2ac89a711e6 0xff600a80110dd9) (w 0x124e45f83291181 0x15a4271826b1789 0x1454178899d023e 0x166c2558624894f))))) (q (q (q (q (w 0x2024262880c8963 0x136e42187ba89b3 0xff2270ca1d0979 0x34f45a844e387be) (w 0x94c53144fb884a 0x13fe45785431142 0x2e82293c49f09f5 0x7dc31283690762)) (q (w 0x11d43b940e581ca 0x149c48280d101ca 0x19045d588a10ff2 0x53404385db0bc2) (w 0x22f42ef89030a7e 0x22bc2a1863909fe 0x39625b85f113b2 0x17744888c0d1211))) (q (q (w 0x17ec5c48791134e 0x21c4858911122e 0x30920a6c47501ca 0x22dc44d88a904fa) (w 0x22dc62988aa8763 0x6a41d8877f1376 0x11d43fa814d0bba 0x1f34458808701ca)) (q (w 0x314c1418d208763 0x13407a88c70f9e 0x1fd42fd81a9010e 0x1fd40a684750bc2) (w 0xf8446940f58762 0x5340d480e501ea 0x233207ac3b10fea 0x6a41d880f507c2)))) (q (q (q (w 0x176c0a587f5029a 0x12dc4eb40f58626 0xb240a988bc829b 0x242c48284250616) (w 0xa42ed87f5010e 0x3d418989110a0e 0x245c043890b121a 0x3d6481814d01ca)) (q (w 0x14e45318d030a49 0x177c07a89091142 0xefc175821081eb 0xc2c03886e906be) (w 0x132c2ac85070592 0x112c2a1899b0afe 0x53607a83e10fea 0x21c108c2531155))) (q (q (w 0x176c0a683650593 0x46409487f2829b 0x26ec6298af3028a 0x18343c5877f0d26) (w 0x231c3e780af0506 0x6a445f85fb010e 0x112c2a185f9139e 0xd9407a814b096e)) (q (w 0x2332094c14d0bbe 0x594417414d8626 0x19cc513804d150e 0x24dc3c587850bc2) (w 0x9f45f082eb15fa 0x131c3f0880906c6 0x150c043814b028a 0x249441180710896)))))) (q (q (q (q (q (w 0x19143fa83130bbe 0x6a4094814d01ea 0x6a427c412981ea 0x132c2838d18829b) (w 0x394094814c8353 0x26ec2a540e581ea 0x1bf464440f59346 0xfd42fd80f50efe)) (q (w 0x231c460847f0052 0x270a094c8c9010e 0x1c841578a5f07ee 0x26bc2c4858b0aca) (w 0x30844d684bd10da 0x232444d85fb0996 0x13404388c71172 0x231446188bf0bc2))) (q (q (w 0x53607288d10bba 0x27243bf83c908f1 0x15fc2ac85071686 0x1fca157c5fb0996) (w 0x53423a84871372 0x177446288d10252 0x176c07288c3117e 0x53604388aa8253)) (q (w 0xabe2fd8b4d055d 0x16d42aa8c3d0969 0x1d8465286b91802 0x1e4c3ca89a70e82) (w 0x178402682af0f22 0x39448d892111b2 0x17ec043891f0a0e 0x121c61043b18ab2)))) (q (q (q (w 0x191c4ac81431002 0x21c4a7857f1416 0x200c4fa88aa8897 0x50c417816519e6) (w 0x1e1439a808700e2 0x150c2fd85590c12 0x24cc157893088f3 0x26ec084808708f2)) (q (w 0xc042ac86090efe 0x16b401444798bf6 0x11fc6be868b188a 0x1e244dd8a2108f2) (w 0x17ec2ac86090efe 0xb640cf40298602 0x22d415a8105030a 0x1c40a18c8f101a))) (q (q (w 0x21c225802912ca 0xc042ee86150a86 0xa60948a0b0c8e 0x26741b182eb0be9) (w 0x314c5278791077e 0x4162ac85fb0a0e 0x6740fd8185174d 0xf60388543007a)) (q (w 0x7ec551896b033d 0x5946798ac90e62 0x141c2ac8071007a 0x25044e7893f0afe) (w 0x41201ec543010e 0x24a403883b108fe 0xa448f8bc7123a 0x33b45058647007a))))) (q (q (q (q (w 0x21c2ee81290602 0x1002014c54301ca 0xc0c599403d87ea 0x4a6148804c820b) (w 0x7da148cacf0c3d 0x314a16ccc13093e 0x26f460643b193e2 0x173c65a42af855e)) (q (w 0xf0c23e84b88897 0x2ee05d846888f3 0x1372234c60314bd 0x13225ac55d1396) (w 0x349457a40b98172 0x13e62fe8ad6898f 0x350a101ca0f0405 0x34da27fc5630796))) (q (q (w 0x16da296cc53137a 0xfc2297c58703be 0x179c02643f18c96 0x1c1c3c58b1a8a73) (w 0x152c349811c8a97 0x5be0b7804c8a9f 0x132144c2890099 0x304026428f851e)) (q (w 0x916122804c8183 0x13205ac0b50099 0x90c02640bd817a 0x5d60ba804c8487) (w 0x1320bbc1770099 0x5fc026417d82fa 0x60e117818282ff 0x13211ec23d0099)))) (q (q (q (w 0x2734026423f847e 0xa36146804c8aab 0x13214ec22f0539 0x2b34026455d945e) (w 0x68e0d1804c8ad3 0x115a2bac7a30099 0x23fc0264457845e 0xa96152804c8af3)) (q (w 0x132083c1070099 0xa64026458792e6 0x9e11780268533 0x10522cdcd810099) (w 0x8bc0614415845e 0x246048804c8187 0x132117cd770099 0x5ec026413d827a))) (q (q (w 0x1346268804c82f7 0x132149c2930099 0x2ff402643f387e6 0x136253804c8b4f) (w 0x129e4938087123d 0x24dc2d8c2550279 0x22922dac867114a 0x176c3fa45b984aa)) (q (w 0x18cc21c82d88b7b 0x175e072808a8b97 0x320a1ebc3d709c5 0x345469b44e38872) (w 0x31045c88a7e8bc3 0x17b62e78b808bcf 0xf5a2f7ccd112ad 0x9621c8025172e))))))))) (q (q (q (q (q (q (q (q (w 0xdee1bd85a507f9 0x177c4b182550555 0xdec4f683d79156 0x11c2c2437b94c2) (w 0xc94012809d06b6 0x11141eb854918ae 0x10e41bd83df05f6 0xc9c658842a804b)) (q (w 0x2dc0ab82e8808f 0x55c1b5409d8d12 0xbec0238689016e 0x94222843907be) (w 0xdee2d189f2808f 0x27a42ef80e90a8d 0x2742c282e70856 0x139c2f484390246))) (q (q (w 0x55c05b8689008e 0x55c173409d804a 0x48c2088303004a 0x9621c8047013a) (w 0x126421480a108b9 0x11c5308025002a 0x17ec59840258872 0x544228b94808f)) (q (w 0x119422f84390026 0x27c466409d804a 0x117c53083fc8143 0x181a05bc02508ca) (w 0xba417383590a82 0x298400881b30016 0x119404e80b707d2 0x9621c802508be)))) (q (q (q (w 0x2e3a04ec1c10df1 0x2fe45f38c2d0046 0x18b2011c559134e 0x32a205bc62505a6) (w 0x129431240e9864e 0x15f401385c28247 0x12045048bd1030a 0x132c01d80d10622)) (q (w 0x34c4077891d0a16 0x87c29f83650bba 0x18fc49385a50602 0x104c01d4027894e) (w 0x3be49589271a62 0x15f45e881430e4d 0x6ce4c2862708ea 0x6cc15e80270ff5))) (q (q (w 0x228c07789190622 0x177448e84cb0a16 0xc0449584a70c7e 0x1092013c5a5124e) (w 0x35c2077c35106ae 0x22d420981b38bca 0xc0e194833c85a7 0x207c4228c991831)) (q (w 0x9a613487e2867b 0xd460d08b6d0331 0xd92107c63f041d 0x132c203435796fa) (w 0xd5c49c43598a1e 0x7d60fa893a86af 0x24e21abc3571525 0xf8449c43d78bba))))) (q (q (q (q (w 0x15644c443df9182 0x59435b43e18a1e 0xf7e1ef88a4880f 0x2a9a222c3e11231) (w 0xf84157445f8e6e 0x24dc0b28d7e88cb 0x1c0c39b89f309be 0x132c178850b19e2)) (q (w 0x2bc07b80871262 0x24dc09e81490fb2 0xf7c01d8a7b07c2 0x24e40438931125e) (w 0x177c2228904827b 0x24bc04389311046 0xf5c09e8a65126e 0x2462222c93907be))) (q (q (w 0x18ec49e84650bbe 0x4f45328937088a 0x237449983d7125e 0xd5c49680871262) (w 0x219c0fa83df1272 0x22942d88866827b 0x7d649b88c1027a 0xd5e3e682831169)) (q (w 0x22a1ebc38d08dd 0x18fc65b43df82ee 0x119610f808a888b 0x22a034c0690115) (w 0x11fc514446f843a 0x15c224cc9bb1346 0x77463f44df890e 0x26ec551857f0a5e)))) (q (q (q (w 0x151e3ba87610eda 0xf1e17683c70685 0x22a2a4cbe10605 0x219449c45718412) (w 0x16d449c45a39226 0x16d60ba82448b63 0x8bc2fac1750115 0x142c22f8702845f)) (q (w 0x10b222fccf105e2 0x384209891314f6 0x141428e808a885b 0x40e08183028a3b) (w 0x18320b9c1730115 0x127c12645f78bfa 0x24ac194893c849b 0x180e06c87b08bfb))) (q (q (w 0x229c45182a31149 0x112e2258a108c0f 0x4b624a80830259 0x18660a78a310f65) (w 0x24bc0fa8513152a 0x187e09e88c102be 0x2d2c07c4621858e 0x241a316c0e10c4b)) (q (w 0x1cf42ba894715be 0x7cc4a08627129a 0x22c0cb8185031e 0xb5416789490122) (w 0xd9413581b102b6 0x2401781c3048a 0xbe49f80bd1236 0x40424a8189046d)))))) (q (q (q (q (q (w 0x46c4c782e501fa 0x1a4c55189bb1282 0x241c3c5877f064a 0x109418585750c1a) (w 0x17ec1be84351292 0x1cc048807f06ca 0xc413581b1051e 0x250c00c8109048a)) (q (w 0x53c0a481430ffe 0x2f445386151122 0xbc48d893f0bea 0xd6c40e890680e7) (w 0x16744a384231282 0xb5c31385990c52 0x56c167807f0722 0x17d41228031051e))) (q (q (w 0x14e404883651292 0x24fc0178073129a 0x53c0a4891b0012 0x22a017c0bd01f2) (w 0x57c01740738342 0xbc6ac808a805f 0xb5c3134007800e 0x8240cb81f3005f)) (q (w 0x22c0ba806500ff 0x24147815b0d56 0x8de2da808a8387 0x8da0e1c0bd0386) (w 0x24fa172c0bd0362 0x2f4122817f0aea 0x19410481a08723 0x24fc045850502fe)))) (q (q (q (w 0x9ac0ad85751772 0x253417280910722 0x27f422189490386 0xaac310891b000e) (w 0x1c52003c1530012 0x24fa0bfc51702be 0x82628b81c382be 0x1e403b822914bd)) (q (w 0x1a5c349812d0236 0xad4306878b0efe 0x229c314894d0bf6 0x4440ed845508b6) (w 0xa240ad82cf05ae 0x3ec4a1883704d6 0x346c2ba890681f7 0x24fc122878f0302))) (q (q (w 0x4b60b7808a8237 0x3ec122815f0236 0x27ac0a788910f6a 0xb1c0848a990286) (w 0x14e404885691236 0xaac0a98767016a 0x2522003c0070c42 0x1e0a9800706ca)) (q (w 0x297a07dc05f0115 0x9cc1428495091a 0x2ee40f18b390a8e 0x14342fd85f307a2) (w 0x30340e1411b8afe 0x11d46298791134e 0x46c4838327084e 0x27ac4a180e10212))))) (q (q (q (q (w 0x2524448814f0f6a 0x644045411b86ca 0x46c25689408387 0x1504654411b81c2) (w 0x241c030808b02be 0x263c3c98a9f19ea 0x142138475114e 0x251c256894113d6)) (q (w 0x3841b289490236 0xa144dd804680c3 0xe043b682b504e6 0x33d428888a71772) (w 0x1841858327120e 0x38408484ad1282 0xd944a4889113d6 0x1863b78cf4808f))) (q (q (w 0x24fc04581770b35 0xcc402480531692 0x46e48383d10616 0x11c0f1c5390121) (w 0xe4c1c7835a808f 0x9ce070842a8453 0x254c2f98c590235 0x252419889410a22)) (q (w 0x7b208dc327120e 0x6b404841ed9ada 0x65a172c26b0362 0x15dc168808b02de) (w 0x29408d82e503da 0x241c4a080f90a22 0xcb4198804900a6 0x11cc6b78273064e)))) (q (q (q (w 0x3c0068047129a 0x1c1b2894901c2 0x1ed4155891b0c42 0x26740304047829e) (w 0x24fc024c2f1154e 0x9140b2891b0aba 0x3b2030c08b059e 0xcc407080550272)) (q (w 0x53c03089410386 0x252410483651292 0x188400382ab06ca 0x11c07b80f313fa) (w 0x594288804880c3 0xf7c49f4049848a 0x357a024c2450092 0x8045f480ad0152))) (q (q (w 0x12ac3498a8b11da 0x1cec39c8da1094a 0x2a9c371873f1ab6 0xbc426586c70a8a) (w 0x6340b2893f033e 0x25340458c7502ee 0xb5404881db1772 0x9ac0d8815b05ae)) (q (w 0x4244a085110092 0x27ac4a18033001e 0x25240a787b51122 0x7e4044404986ca) (w 0x70c02a832f0a06 0x124198814f0286 0x27f407980f700c2 0x246c07080470882))))))) (q (q (q (q (q (q (w 0x54c31080070556 0x1fec4d2892a800f 0x245c41687c0808f 0x1560ab883e8093) (w 0x256a030c28f02f5 0xbdc30e40899772 0x53c64d8d088237 0x55e5a784da8273)) (q (w 0x5ee4ad8d571001 0x20d20c6cd570ff1 0x2a7c2f981ed82be 0x8060ab84c30e46) (w 0x14c421388f1081d 0x16341558a6902be 0x346c05e85848413 0x39c104427389a2))) (q (q (w 0x5bc03082450413 0x11042688577059e 0x822168c14f0402 0x82622084d1017a) (w 0x5d42da807f02b5 0x82468d80e10b0a 0x804268807105a2 0x32a203fc58d029e)) (q (w 0x2a5c0af817514d2 0x110403885410d46 0x2f5a168c33909a2 0x1bcc0ad840f0b2e) (w 0x5840b78177061a 0x586155807f05a2 0x7bc12280f311cd 0x12f423a82a5059e)))) (q (q (q (w 0x58c2f987771442 0x2a5c0cb85050a56 0x188403f821f02c2 0x20b20b0c0070116) (w 0x58e38b876b02fe 0x44419a82b91761 0x3dc41d84731ad2 0x58c06d85690292)) (q (w 0x50c0b0805f00d6 0xaac03f82d10c7e 0x586310808b000e 0x1943798cbd152d) (w 0x584004806102ea 0x1c045862100fe 0x24ac589891680c3 0x2ab403fcab912b6))) (q (q (w 0x9ac28285371772 0x2f40ba85b5152e 0x2ee403f41618556 0x30b41428ace80ff) (w 0x253c1fb82ed09de 0x102414387dd12b6 0x269c50785750806 0x17cc3b68aa30ede)) (q (w 0xb8a0bac1090272 0x30e45a680330d7a 0x1c5c20184090bf6 0x293448b89091216) (w 0x91405280b502ea 0x26ec438807f04d6 0x1dbc3b68a0f134e 0x14ac29b81850be6))))) (q (q (q (q (w 0x181410f8a97032e 0x18431082d102c2 0x1fe003808b0556 0x5ea0b0c18d122d) (w 0x11c45141758aea 0x28840a1816102ea 0x17cc3b687771376 0xaac168807f02ee)) (q (w 0x1c04580610c42 0x50c0e688e2808f 0x5dc46f85fb11d6 0x18402385050342) (w 0xaac31082d1043e 0x78c0a480070116 0xa4c2438ae4808f 0x1fe4416879c80ff))) (q (q (w 0x1fe2fd807f11c6 0x3dc0b182b30ad1 0xaac168814301d6 0x1ac032805f096e) (w 0x1c0458061008e 0x38c68d40478c42 0x87410040658b6a 0x53c03f804880d7)) (q (w 0x1ac0af88350286 0x2442f884b70caa 0x15e404440498a72 0xa3c14484c111e2) (w 0x824050806504d6 0x12419c84d102be 0x18402385390122 0x1c31082c70116)))) (q (q (q (w 0x1264d48b0e808f 0x242404382af1215 0x186489890d122e 0x17ec4d081cd1165) (w 0x11c1b289810aaa 0x1d1c1284065800e 0x29ec534842a80d7 0x23e4070884f1226)) (q (w 0xbc41e78a8880ff 0x36c07088f88113 0x289c39a82ca81c7 0x1aac16b862881ef) (w 0x5861b2828f109e 0x244a0bac0e30851 0xeac611830b0b3e 0x18442e6831f0106))) (q (q (w 0x1c7c4d38aa30c1a 0x4241e98b0f0e42 0x5ec2cc897882f7 0x7cc0fc814f0f7a) (w 0xb5c31381db0afa 0x56c13580e306d6 0x1aac3f181b10122 0x11d44b1884f051e)) (q (w 0x15a41b2880b0426 0xa2409484af0222 0x197a094c161094a 0x2f400280f900ce) (w 0x189c0f98ca080cf 0x3ac16b82d5047e 0x584255812900ce 0x213c14786ab02b6)))))) (q (q (q (q (q (w 0x63c045406786ca 0xa3c355802e81d7 0x213c0ad80670b3a 0x57c4ab402f86ca) (w 0x25e2094c30f00cf 0x58423a8129088a 0xbc21b8a7b124e 0xa3c0ad80910d56)) (q (w 0xd9442780070362 0xbe023862100ca 0x6ac15c8a670301 0x18fc2b4811102be) (w 0x142c28e89628253 0x23e403381618d8e 0x129425d87210252 0xf3c0a1814908ea))) (q (q (w 0x1ef411b824502ca 0xaac49380f3029e 0x4b4379417b86ca 0x213c079824502f6) (w 0x156437b40f386ca 0xbc407b87850aaa 0x3de4bc89570dca 0x3da0bdc55d0115)) (q (w 0xd94155892702be 0x1940178a7b01e6 0x3ce3108007008e 0x15a41228cc30221) (w 0x1fc1938273016a 0x10ac4ab841f1226 0x38c239815f14ea 0x15540a48979045e)))) (q (q (q (w 0xd94155892701e6 0x1c0238065005e 0x11cc09440078c42 0x50c0a480e311f2) (w 0x3de122823706ca 0x3dc05e80b511f1 0x3403f40f786ca 0x1aac6b64111800a)) (q (w 0x258c22f895702fa 0x594088842b0662 0x384239810f0c7e 0x3cc07b800d0292) (w 0x50c01782ab124e 0xd944278007014a 0x43e023862100ca 0xcc4029859b0115))) (q (q (w 0x1fc07083390856 0x3400280f1021e 0x1c01780f301ee 0x11c310806506ca) (w 0x1c07b80e10c4a 0x11c032802f01e6 0x18b409e40078c42 0x12f40b08720805f)) (q (w 0x1574122895702ca 0x19623a80478116 0x9144ab816502c1 0x3c6390808b0aba) (w 0xd1c37a801b00b5 0x1c8422f850b0cf2 0x5844b186a70dc6 0xc2c19884eb05e2))))) (q (q (q (q (w 0x4240af842f12ae 0x9140b2803312da 0x11c242847b01c2 0x3c437a401b8aaa) (w 0x6c40581410f7a 0x252421b892700ca 0x4f40178a7b087a 0xe8c0f384688037)) (q (w 0x1c840e482b1024a 0x2bd45b289af1016 0x291c4368cb51a22 0x23dc4b68143097a) (w 0x260423f85fb07ea 0x79c6a98488805f 0x15640e4825f0746 0x21b465a8af516ca))) (q (q (w 0x11fc2fd83f5148e 0x11e15589268067 0x2492019c0ad0065 0x200202dc91d0af2) (w 0xce46b380a10af2 0x25c590883511b6 0x16e163805b07ea 0x22c032c16f0619)) (q (w 0xb1c2ba80a101e3 0x3cc078892481e7 0x3c4341891c81e3 0x21a2078c091000e) (w 0x196078894700ca 0x1942d2814300b5 0xaac1228153000e 0x3c60af85390122)))) (q (q (q (w 0x3ce1b2837f000d 0xfd44a48bcb1165 0x3cc1b2804681ef 0x12043fd40f181e2) (w 0x3dc02340f39236 0x16a023c00706ca 0x1c0f180470556 0x11e0a1815302f6)) (q (w 0x237c4718bc111d5 0x23bc41e405b812e 0x16c1db88a30ff6 0x249c017895680b7) (w 0x57c02d802f9292 0x50c29c82ab0122 0x16e1b2800701e2 0x229c5e082ab1235))) (q (q (w 0x43e003894d0ffe 0x269415a80d10a41 0x32ca088c7fb1146 0x2aa43fb80950066) (w 0x202c40084f30766 0x1c30b8109100a 0xe8c27484888067 0xbc66f81c904be)) (q (w 0x2d945aa8033056e 0xfd45788a471842 0x87c15581850222 0x16942ae85b5188e) (w 0x43c00384131062 0x11c02d8d950286 0x34ba017c08b01e2 0x22dc1db880f01a2)))))))) (q (q (q (q (q (q (w 0x104c0878831005e 0x78c0788143000e 0x57c48e402f82a6 0x20dc0b1884e8067) (w 0x11e0098009001e 0x57c28288cb1069 0xa3c0d88007012e 0x11c0ad80f7005e)) (q (w 0xbc0a1814f05aa 0x11e1b2800702a6 0x50c07b88f1012d 0xa3c003815f0982) (w 0x16e04583650512 0x171c2e485350af5 0x268c38f84bb077e 0x11d4259880b158e))) (q (q (w 0x1ee42cc8d5b0286 0x213c459815b0d56 0xa3c00384131292 0x16c1b281b10512) (w 0x16640af86ca812b 0xa3c28281b102b6 0xde01b805481e3 0x25c01b87b901e1)) (q (w 0x1c023805b012a 0x18540a9802f0512 0x11e0688d40806f 0x246c45180f30ff6) (w 0x6c4048826b000e 0xdc0a981430556 0x359c4074037805e 0x9ac5b2405b916e)))) (q (q (q (w 0x25600381b10122 0x25445b8047101d 0x9ac00384131062 0x24408781b10122) (w 0x54c0a180370362 0x17a44ab4037805e 0xbc16b8036808f 0x25c4b68002805f)) (q (w 0xde532808a8007 0x268c04acac71341 0x252445989b70dfa 0xce4180802f014a) (w 0x31ea078c00702a6 0x295448d891d01e6 0x57c0a980c1000e 0xce401781430602))) (q (q (w 0xecc5e08bbe81ef 0x3c4001806517b6 0x50c07b83030652 0x2842a08a97047a) (w 0x30400382c70602 0xce40a984e7005e 0x196045815f00e2 0xa078c50d012d)) (q (w 0x255a07bc00706ca 0x3c407b850706ca 0x194045815f000e 0x8c2c188a281e3) (w 0x1db44d38aa30fd2 0xd9452a86a90ede 0x247404885070996 0x3c452189210a72))))) (q (q (q (q (w 0xbc060815f00ca 0x17c121859a8047 0x2a8c5f5808b030a 0x1c27381130eda) (w 0x68c0118a4d14aa 0x3040194065805e 0xce1b28065005e 0x2a5a032c72101b1)) (q (w 0x2f5c69d805f02ee 0x1c5c04b850517e6 0x2d405e80071226 0xcc01184e7005e) (w 0x142c033402386ca 0x19e01183650a22 0x120403380971341 0x26dc37e89a3130e))) (q (q (w 0xcc1fa802f014a 0x19e0118365000e 0x8c03389511291 0x1c0a9803306ca) (w 0x5dc0c8894e8047 0x8c10f8a97033e 0x5fc04581ed00be 0x2d405e83390a2e)) (q (w 0x1eda019c505005e 0x100c10e8a0f00ca 0x57c0c8893f0fa2 0xa8c1fa802f014a) (w 0x253a02fc0070116 0x27c289805f02be 0xbc05a80bd0b0a 0x17e01985050046)))) (q (q (q (w 0x22ac6b381431005 0xa8c1fa80231282 0x6446234065800e 0x17c03280678116) (w 0x359c0a187f880bf 0xfd402f89071142 0x17e00382a30066 0x1d4c6b381430fed)) (q (w 0x2f4151805f0ece 0x1c1fa802f016a 0x252404a88b280bf 0x26dc37e89a302a6) (w 0x1c01780a500be 0x17c001808a80bf 0x57c0314003800e 0xbc060891f0346))) (q (q (w 0x17e226808b0046 0x247410e886b0c05 0x68c045815f1552 0x246c01184a7123e) (w 0x17c01780c10006 0x504079405f8006 0xf3441684b90f62 0x1ddc51085191236)) (q (w 0x17c52681531a56 0xc0118007094e 0x246a003c02f0182 0x293401981530272) (w 0xbc0608023094e 0x1c52e80670006 0x30400181a3123e 0xe1b28023005e)))))) (q (w 0x1bf44d1808710dd 0xc05783f50806 0x2cc2ad808a800f 0x250468185dd129e) (w 0xfd40438003000e 0xf 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15089819494550180372486),(1,1581108),(3,616552474847061216181283790877),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,80273342496881),(13,74960337458485693562667060),(18,123709488275657),(19,72845602920556305897685076),(20,616559429380703370570405314624),(22,574473094970082794893888102536),(27,136905372664001),(28,4685909879624235917343),(29,136903760986196),(30,186922815889476),(31,886453928013460644046087569431),(33,32039153918684608174850087),(34,130868802688602808906743815),(35,136353737015396),(36,1715933586945458193),(37,122607224676495),(38,126035128889805807785943092),(42,1884323),(43,309517654655852341341196681236),(45,9371657627461319581778),(46,136350113136656),(48,42207613750774510619295139038824562754),(52,13490004101),(53,13245041498340280549398),(54,8560329699926614810769),(55,13490069641),(57,127555161325704),(61,1207024624592855044),(63,74961333573656825356271688),(66,16711122998),(67,2040039),(68,3726679198787327655953),(69,168),(71,614066318899104810371988070460),(72,16912449588),(75,66527433515093),(76,544997684298915913),(77,16979525732),(78,13134550210374361554989),(79,131954348261448),(80,131948912115776),(89,309519165702374335941498544157),(90,10000425012),(91,140203706269889),(92,10537312308),(93,972894631259349149),(94,10000310324),(97,574473094121338893473657421877),(100,111225344864159682556985361),(101,14647106643980540108804),(106,38388006967742993730805780),(107,628946386297930151885490462885),(108,193521630584849),(110,34155954870293305093668937),(113,1117010915222388856),(114,136904298537032),(116,4706083593995028985776417889378436),(117,15503581351),(118,14899929286),(119,584376917737195180433704517769),(122,1022576860456655824562393112658),(125,1122439),(129,4685909891720541708343),(130,4706088545755149238312969694134405),(131,77075441242078467832651828),(132,67),(139,782403796863485137507091390469),(141,571993587560353594931449725014),(143,1032479775865302696978226421820),(144,9445872500154771898583),(145,1153061708313092311),(147,1080985970856878212),(150,11611185204),(152,116556353404993),(153,4464580493531580801041),(154,136903896260767),(155,77078356138428975969476770),(158,14362280022),(166,16710942774),(171,1080973871396167761),(172,127008023060627),(174,8892375602350102446216),(175,1876020),(181,1315079681447600132),(182,1315106069726666756),(185,15369347237),(186,9150584978438899138680),(188,15369281669),(193,1026915284114505781),(197,70126220901794977823129734),(201,126455515504774),(202,9408979020801700765858),(205,1044931881714614408),(210,127556302217379),(212,37783101291044111588532277),(214,4612231011162609123348),(215,77380661380308926490812592),(217,16980295734),(218,1148557008301646014),(219,102266259734690),(220,4612194980717128130620),(222,7261909808262209505806627541467208),(223,436899197473169428),(225,15503515783),(229,9445818459157327061168),(235,117655865049153),(238,13577312602188096593959),(239,1720444884831576111),(241,1015860),(242,487305287043602413890328299680920874065986),(245,126455716831366),(247,126456656355462),(248,113260906135695),(250,117655261069376),(251,9445881515601102094542),(254,123616576058105324443631633),(255,148380726276937133354443399985792811409452),(257,1878047779361235017),(262,118211795378312),(263,9408924951217691918511),(264,126450682830901),(265,9408956492909435781240),(267,4686036006804967399511),(269,77078319244940828349309135),(272,16174686353),(273,1585320401457242185),(276,8744729581171271843976),(277,3991987215448883082576913226881419789734461484),(278,9187347796768129212470),(279,12617556020),(280,8412580055267511181376),(288,945894393560867997995703713862),(289,11074183220),(290,103365100077108),(294,1148550411634614487),(295,111225344855152483302383633),(301,127008090284167),(304,208915598696508),(306,117660630065238),(308,9150598488138068492316),(311,108202919603130169624551471),(315,4685909879623765975069),(317,572024229395439647),(325,1139516821281816738),(326,851275997957562420),(328,519972560624336073418192845337930704044076),(331,37783101282017120721797168),(332,139099228053556),(333,1135012671898640540),(334,1135011021691519029),(336,14905446628856175190060),(337,123703179010133),(341,1744948),(351,1148522919883980959),(352,1153061707842969759),(353,115465033918169381509677135),(354,139650795937950),(356,136896043294773),(361,8322211894),(364,633902377990588240362674512073),(366,80273342496835),(367,524934334982823168692584087605),(368,4612122914325856165917),(369,32039670540121858879045636),(371,887298196832829572),(372,896305396087570564),(375,1720444884026351671),(380,11953940561512800755716),(384,136902150586440),(385,8322211925),(388,136352327729205),(393,136905372737705),(396,136905304703076),(398,9445881515601101963359),(401,1080969471201828917),(404,16979255381),(405,15385147569556574478396),(409,77077913371533560258347208),(411,1035945575865442438),(413,115154243088435036375621705),(414,40047699431855784914469329817591414848),(421,881451091072486304541118734409),(422,116561118437460),(424,8560325174884228735140),(425,9445872497405053116589),(426,14647097636781151133702),(427,1134992872098414645),(428,309519165776233371479642120221),(434,2039860),(435,15053020595190753755202),(437,923326993851793540),(438,1711436585125715997),(439,572025878662881311),(440,932334193106534532),(441,138552828133500),(442,13577884560991651110985),(443,986377388634980484),(444,14093884496544365289527),(445,38388006967746293205073982),(449,3800484194429417726025),(451,69521204589664901790875782),(452,3800484190580992712726),(453,8560262140434176327816),(461,9445881515601102069975),(463,4868342865987727022093293100531765),(464,140754200232137),(466,15975389310328653709329),(467,34155954825252360547803204),(468,1585336894332985417),(471,1035937873579024438),(472,38388006967746292936851536),(474,23624147041),(475,17046683732),(476,122060220735686),(477,12885893173),(478,15237573608719084118071),(483,99135754568062822179741766),(490,1878109354898137148),(491,9298167940976811319452),(495,15369281588),(496,4612194981816908292169),(502,4686036011203685056613),(503,102762605759835960454053894),(504,1139543211641413805),(505,126035977494082992298827828),(508,140202833797267),(509,1540300897656692758),(510,131956026753228),(514,9150454321264556695575),(515,6087988541010844491796),(517,314474552821496187610827604021),(519,122603667521633),(522,14020390255875379257397),(526,4685968444013859700798),(527,534855081346283545791690350665),(528,140754200223945),(534,9150584977883774517320),(548,37783396443444093468778516),(549,4685968444013859741716),(553,4686035998008270135351),(555,954848892909838389),(556,1585320400450560031),(559,3800484189480675475476),(561,886432171481282662989499785299),(562,16174817457),(565,1040450275608436895),(566,1878056575655550996),(567,12953460881),(568,1315079681447600149),(569,1148538315999994006),(572,1585329197751656527),(581,37783101282034713646080029),(583,136347495694400),(584,139650929770592),(585,1139528367697559616),(587,14093884498192760291359),(588,15237582622516415488022),(589,1148550411634614491),(592,15101255839),(593,7121015222386960277559),(595,116556286443604),(596,1148548761561579679),(600,1153061707843297487),(602,911231467481445198121057140781),(610,4686036006804833083465),(611,4612122919274128392252),(614,1711436585125814325),(618,2535603290470768190529410703966237),(620,623994321178751676275577397278),(623,1720444883153936415),(624,572017632325910590),(625,70126220946838673564442760),(634,194072191590460),(635,309519165776233364882236907537),(636,563003286044237884),(637,77380661330763833635692744),(638,123158255108124),(639,4612140935321234145297),(640,9372026980913873797318),(653,1187977),(657,1040457422434017446),(658,900825483422654517),(659,77380661330765482903134408),(662,38388006967746292735189021),(663,945897415875457571913156132911),(665,572023680109650007),(668,2072628),(669,15638241481),(676,4685864854623413854237),(677,1945623764205535252),(679,4612068857383009550348),(681,15099723792),(682,8322482228),(683,138555176222816),(691,277331515939669825596911108140),(692,118207835955252),(693,77380587593335931865440432),(694,77380144830940816776732848),(696,12953460911),(698,4612231009513341788212),(699,140200686117036),(705,108203030288100962167349295),(706,131951194325124),(707,783716505988866100),(711,13503521126143398363182),(712,13503584177088541343790),(714,1085495069048692902),(720,3991983132392807325053002493891056829720805420),(721,846825948168123464490605592598),(723,126035128849273411139567668),(724,4685981958111478079561),(725,1148550411634647238),(728,1117010368284983382),(732,117655865049141),(733,544992736026746911),(734,16711950460),(735,72846340961481334457966769),(736,119687567288493311217205314),(738,37783101282017120721797137),(741,77078356133924276428005577),(744,309519165776233357734404456468),(747,16711950408),(748,12618036865013211799574),(752,38388006895683749955411997),(755,2535568626940816239302623504072724),(757,4612194980716457140297),(758,4612122919273859915805),(759,136354743484481),(762,11074052148),(763,208915598630972),(766,1144053407936053374),(768,1139547059529613432),(771,963886876610789430),(773,5111702075201124454477334628081718),(775,7707949547534311202693076325711932),(780,64684652337592797032620118),(781,117111478468741),(783,117653516058676),(789,7708117872316525064977781128470532),(791,193520556761119),(792,72846340893921841952358536),(804,72846340893926240267346056),(809,15099936784),(813,1751936540138848260),(814,572010484829167686),(816,1787965337157812228),(818,1823994134176776196),(819,1842008532686258180),(820,9924825742699498405954),(822,314474552673922235021151223861),(824,1153058409174204585),(825,3547445),(826,3800421139085892173844),(829,1720444885033271343),(830,15089778950056423038980),(831,13503521126143398363185),(832,3547409),(834,139646433435713),(835,262470492295739760873408970758),(836,120960574890117),(837,1585336894333050960),(838,9445854488501685108808),(839,30528513261090074024615941),(840,3514653),(841,3547421),(842,3383583),(843,3547423),(844,3219749),(845,3252517),(847,3350821),(848,3252519),(850,14352044320389790793794),(852,206716307120229),(853,1148524020670759074),(854,1819512527466643500),(855,1842030525603495980),(857,14942340130748496445506),(859,4612068857384620294164),(864,31435871731117794429165575),(866,1724930340168450070),(867,15385052987366054633508),(868,3350845),(871,633901471333153050184327495877),(872,3547457),(873,3252551),(875,279808000370424893023302664236),(877,136904298799297),(878,111225787599526599590420497),(882,9150666049822886010953),(883,3481929),(885,123323420617485105863606303),(887,14610298737421724516418),(888,633901471333153050184327233701),(889,9408924967160811716770),(890,193520556646417),(893,1040453574210543817),(896,47152719200481452363358262),(898,136905372737737),(900,116553870221365),(904,136354542321694),(905,72846340934460285912645768),(906,1026900988382969956),(907,900800198816596040),(908,954843394345042004),(910,864771401797632064),(916,1134987379439861884),(918,1143994578694602878),(919,9150598488138068787264),(921,15385071003414905397316),(922,3449189),(923,3481957),(928,3449191),(929,3481959),(932,963850593599782998),(937,80273342496822),(938,1035908187637710950),(940,15385147574503101579341),(943,116556353404981),(944,3481969),(947,1008886589873487968),(952,3121529),(953,423386199433068564),(956,1121476580557750396),(958,309519165997544756919897989124),(961,1117012568181407864),(966,314470926191642825358326612016),(973,1148541614534877319),(981,69521425955105635424600198),(982,8486475169636828758163),(994,631424382328659081766752018552),(996,1711437685778292765),(1001,125357278396444),(1012,1711436585461194781),(1013,986407080079646870),(1014,9371648620261259255829),(1019,711649014467035166),(1027,9408924972108614082722),(1033,14093884498192760496175),(1034,136352394838044),(1038,37783396483986388941447241),(1040,124826276857169123925016614),(1041,140754200109225),(1042,169881056821328),(1044,77077913376038258994585776),(1045,16175145191),(1046,544992736026632209),(1047,70126184012818126881456264),(1062,981897982155816976),(1064,5172638443557316751253578446143660),(1067,257522661627167870578587910151),(1071,9445872506202152755387),(1072,9445881505702947012766),(1078,572024229395677246),(1082,1080990362527146037),(1096,12952797212),(1103,9371972920119111884869),(1117,139642339319839),(1133,1080989263015518262),(1136,9335034403677772824780),(1138,136349978918942),(1141,1026930674324283446),(1142,47189743978921096183509524786616369169),(1144,1080990369707925609),(1148,1116972980930379896),(1199,138546787590197),(1207,109959283540021),(1210,981897982156275784),(1211,869247510345326613),(1218,1148554809076883646),(1219,12618036868861838114889),(1221,1080990362527146038),(1224,1540282755446382614),(1227,1878056575655624777),(1229,16710926390),(1230,3416421),(1232,136352394838046),(1233,3383639),(1234,14093884498192760234015),(1235,3416445),(1238,563017030879158366),(1240,314473646385412919117069566022),(1243,186922815889428),(1245,3383679),(1248,1122437),(1249,15385134050509878386741),(1250,12617964806318856790047),(1251,3121521),(1256,13208364209916567396422),(1258,119305065365576),(1260,119305065463880),(1262,38388006967745193223577631),(1263,126451958202421),(1264,18135842874291025357209612),(1265,1878069769795043388),(1266,1157565308677881920),(1267,1157562001888608320),(1269,12952797214),(1273,13134644792563942072388),(1275,187473242865744),(1277,16712081641),(1280,9150454321265228111959),(1283,1157494381789249600),(1287,3416405),(1290,197368847515728),(1292,27918082128),(1293,3579060210201847570461),(1296,3514721),(1299,3449173),(1301,3579091735399239286804),(1304,544997684298915857),(1305,436900846740611092),(1306,14093884498192558989367),(1307,9408852905719019782279),(1308,7084252354570109820981),(1310,106113475526684),(1314,86865781104670),(1319,314473646385435442613838397520),(1323,16979525716),(1327,262470492037476332793191841836),(1329,136902620020788),(1330,1121528812863496361),(1332,7933005284632488460420),(1333,307042983687519092713074475045),(1335,3468379745757778124822),(1337,945888953394594153323787960340),(1338,140202229817503),(1340,119310501478486),(1341,119305065381960),(1344,972895730502197383),(1346,4686036006804967432272),(1348,436895898468384788),(1349,3514709),(1352,116554675683392),(1360,38388006882157006946795568),(1361,3383655),(1362,15385147569556373020745),(1363,13134550211474074664996),(1368,2150128559605231334346751075393563),(1371,37782916814587380084842556),(1373,11806425149670295044113),(1374,4612235510914549719069),(1375,9482747966750613733440),(1377,2271904730338006202848682145497134),(1379,12618009843415648755743),(1381,3449161),(1383,314470321470415540720478142508),(1385,389300641935232441916208542080267184160785),(1388,563017030140821564),(1393,136904231616608),(1395,4686035998007330529311),(1396,209465488793694),(1397,138546787131445),(1398,3514711),(1400,572025878663118910),(1402,436900846740586566),(1405,1531270608053510173),(1406,208915733127228),(1409,8412616123095850721344),(1410,119311306784854),(1411,1080989263283986486),(1413,105561236963381),(1417,1531279404348096585),(1419,881501563393400308432514744324),(1421,14021056788617746677780),(1422,1153027620096827559),(1423,9482747976646218530880),(1428,1585320401457225801),(1429,1026930671908069430),(1430,14295203894),(1431,131954348261472),(1434,3837359660480806289416),(1435,4686035991410395021332),(1440,572025878662840351),(1443,1035953266741813313),(1444,99136086627470547662479430),(1449,109955995148341),(1452,9445818464106941358256),(1453,2271904729128305565936462770585606),(1454,7822131125819473125460),(1457,1148548761762881695),(1459,10536615966),(1460,139646432976949),(1467,125351036985397),(1468,436896998114246687),(1471,131948912058421),(1473,5030594692506652276759762519441468),(1474,702608274738290709),(1475,136902083379264),(1476,14093884496544566927454),(1481,309521886043808464727020372004),(1490,118761685573767),(1492,14093884498192089145375),(1495,37782916805580179890470932),(1499,123151745294389),(1505,136349978918976),(1508,1035946675980845223),(1514,13208364209916567396390),(1515,1035953272043544681),(1517,1035953266741813302),(1518,136354542321728),(1525,13208332683068834390054),(1527,1134992872366907446),(1529,1080990367828877417),(1535,123314603042287727034376258),(1537,193520556793887),(1538,136347495440437),(1539,69825498669118),(1540,193522570109019),(1541,869299739899117598),(1542,1711437685778686053),(1544,14093884489946423025695),(1545,1148536666665377993),(1547,59487983381331663684235822655876169829),(1549,193521630584909),(1554,14020097521898996146236),(1557,208915598377019),(1558,208915598368797),(1559,5030631860931160827499673347932220),(1561,999917329072070806),(1563,1711436584655921197),(1566,13208337187768912715823),(1567,122060287959175),(1569,1157493281471856694),(1574,1148550411634532553),(1576,108312969494662),(1577,14093884498193834369118),(1578,631425591512805177070622081214),(1582,1153061708514443471),(1583,139646433435701),(1586,9445818460806795624557),(1589,1148550411701772486),(1590,123158188204128),(1591,186923084324932),(1596,12952797238),(1598,1040453574143418569),(1600,193528073035870),(1602,72846304000439192561197192),(1603,9150670547930928717944),(1607,9372080983420290474079),(1608,122408425186410819356295234),(1609,111225787599528250737033264),(1611,139101106806848),(1616,96768164659336),(1618,208915598770267),(1619,972895730905194655),(1620,574473094970082794893887996036),(1621,4868352776762445137906007257776264),(1625,12952256540),(1631,10670751772),(1632,107599010100150317097787465),(1637,140754200363221),(1638,13208337187768711651407),(1639,1080973869852729398),(1641,1585320400517718047),(1643,1148538315999994054),(1645,1148550411634417862),(1647,66527433597022),(1649,16175145189),(1651,1148545463832207567),(1652,193520556679241),(1653,1585329197751713865),(1655,38388006967749042185756752),(1656,1531279404348022804),(1657,13134590746619634556964),(1658,206716307038281),(1660,194072191795260),(1662,4169450606599229415441),(1665,136904768757953),(1666,123153423269941),(1668,66527433597008),(1670,15975623494759893843988),(1671,8486529200182671515712),(1672,436900846740586518),(1673,4686035998008270037021),(1675,1540298698834763798),(1676,309519165813126866773551358005),(1678,8412616123098266935360),(1679,4686035998005518393373),(1681,4686035996356855111709),(1683,8486475169636828758150),(1684,1148557009173881022),(1685,206716307120201),(1691,1711437685778194461),(1692,1010191111469124477347149619227),(1695,553996086789464086),(1696,4612122919274128310294),(1697,563009333559427132),(1700,72845750530553640209686664),(1701,1711436586065240109),(1704,8855464081656862548032),(1706,8781695141207252517064),(1710,123153423269953),(1712,16175145161),(1715,436896998114123807),(1717,140202162692255),(1720,139102583947318),(1722,7896071221203576725568),(1724,4686035998006323879967),(1725,16712081633),(1726,14093884498193632993367),(1734,1573027),(1740,864771401797632121),(1741,99135754595081671299113028),(1743,15638257865),(1744,886464203882927368394676707396)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722931 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21c00381490fbd 0x1c346808a800f 0xe7a003c63b010e 0x18ec00185dd1046) (w 0x22c011c3010b4a 0x32c116402f87ea 0x1c0c3b083750dde 0xfd408484030cea)) (q (w 0x1a1a019c47d08ee 0xaf460586c1100a 0xcc0558985053e 0x11dc23e82ed05e6) (w 0x3741d384750902 0xc2d2850f079a 0xbc003861507ea 0x14fc68683508067))) (q (q (w 0x22c3838283015e 0x20040a48b130f86 0xaf440485dd0432 0x21c02a82bb0d56) (w 0x89c019802f07ea 0x11d44c240338006 0x100c37e89a3130e 0xbc00383f5015e)) (q (w 0xcc659805f8006 0x18e2ee87d28067 0x3441c18675015e 0x1c00180330902) (w 0x5243e64033805e 0x268c116898680cb 0x19405784030dfa 0x1c1fa80030066)))) (q (q (q (w 0x2fac4004033805e 0x17c12582bd0bba 0x1bf45518c7901a2 0xc05784030cea) (w 0xcc017800707ea 0x3441c4806280bf 0x19e4c282bd147a 0xc4c17889f30fc1)) (q (w 0x13f4045814900c6 0x11d44c3870b133a 0x1c019805f00ce 0x17c032802f07ea) (w 0x22ac2d488b6800f 0x159a017c007010e 0x137c3048d4b1026 0x1fc44d387590f2e))) (q (q (w 0x261c09f870b15da 0xfd445588ad0706 0xbc45b847f0bf6 0x224400380870006) (w 0x1f9a017c7cd1142 0xc040a487df042e 0x21c448802f0672 0x18ac01e402f800e)) (q (w 0x450789a70db2 0xec418d87910792 0xfd42d489b11712 0x354058847f0bf6) (w 0xa0c1fa8b368067 0x22dc001802f015e 0xfd402d402f800e 0xc08480330286))))) (q (q (q (q (w 0x102c4b34033800e 0xc084803312ba 0x1fb2019c007010e 0x203c06886750292) (w 0x21c08189670006 0x1c01983010286 0x2cc4ad4033805e 0x245c189867112fa)) (q (w 0xc1fa86db0116 0xcc4a68651089e 0xd2c4ad405b800e 0xc4c338899d12fa) (w 0x203c4e2808b0e16 0xc4402d87e7027e 0x113c32885050bae 0x21c4a689671a06))) (q (q (w 0x128c019802f000e 0x241a003c02f0066 0x17c430a802900c2 0x1f9a017c0e507fe) (w 0x1e1c30882830292 0x15640b28cf30e6e 0x18ec58f895b105e 0xb1c2a1882300e2)) (q (w 0x17742218003010e 0xce2f88007027a 0x173c3ea84751579 0x18ec011814909f6) (w 0xbc0198907122e 0xb1c04585dd01ca 0x110c04380030212 0xc042f88007027a)))) (q (q (q (w 0xbe24385e08047 0xce2ee82e10fb9 0xf34019811500c5 0x4f42218003083e) (w 0xce01185f1000e 0x4f4221803712f9 0xda02dc5f1000e 0x17c4003813d0886)) (q (w 0x1c84057846c80bf 0x25540a484bb0fc2 0x177427d847500be 0xc1e7805b0c76) (w 0x1c09e8443010e 0xcc01183390be2 0x16c01b87ba80b7 0x1c09e84430066))) (q (q (w 0x253202dc14f0be2 0x1242030c6510c76 0xd644a3406380b6 0x5244a087db127e) (w 0x21c00180630a4e 0x177401183390886 0x1c09e805b00c2 0x4f422180370be2)) (q (w 0x136202dc5f1000e 0x278c3c889a50286 0x1f82030c2f10c0a 0x131403082830292) (w 0x8c02f805b0006 0x21c06d87ac80c3 0x54c3ff40638886 0x17c0308b2e80cf)))))) (q (q (q (q (q (w 0x54c1bd8940812b 0x18403382b5012a 0x50c178805b010e 0x107c63c40618046) (w 0x17c4003813d0886 0x18445880610046 0x17c18c800780be 0x253a019c03300bf)) (q (w 0x2242030c0870bba 0x314c3c889a71a6e 0x18402f805b0006 0x23b2033c0070066) (w 0x1a4c4dd87610a5e 0xf443c5877f0f0e 0x250c3da82831a6e 0x54c0a7889112ee))) (q (q (w 0xc0848067092a 0x8c02f850f0bf6 0x16c003803300c2 0x112a003c03313d6) (w 0x50c3f28c8f015e 0xc30a857f0292 0x176c2ab808712ca 0x11d44fb4023800e)) (q (w 0x150c48a84fb19e2 0x1efc05783d30116 0xc0a4814f0fca 0x279c2fc8557010e) (w 0x260c2ee8959058e 0x4f42ed84430046 0x8e00385f10606 0x176c011803712f5)))) (q (q (q (w 0x1c181813d0886 0x177c49440078be2 0xdca011c5db000e 0x11fc68940338bbe) (w 0xec0a4891b0fae 0xc0138a650626 0x17c400389250046 0x1b145d440278116)) (q (w 0xb1c548403781a2 0x50c16f405b800e 0xc011805b0292 0x33e425f405b800e) (w 0x13ec3eb84750506 0x4f401d80870292 0x208c48183cd00b6 0xc01185590116))) (q (q (w 0x1c2f885dd123a 0x121c527403b804e 0xf3401d892b0bf6 0x50c3fd89030a0e) (w 0x9c2ac808b1046 0x129c2ee891d0046 0xb1c54880070be2 0x50c5ae403b800e)) (q (w 0x141c48183cd149e 0x177448e80270ab2 0x194448d85f1094e 0x1c01d8abf0bf6) (w 0xa2011c023058e 0x2afc011833908a2 0x1c163808b0076 0x8e2f488a8800f))))) (q (q (q (q (w 0x1a013c5430115 0x4cc45040078bbe 0x22cc45387a7075e 0x30fc215847514d2) (w 0x38412d814f02a6 0x8340038753001e 0xee12a80028053 0x65c0b288250475)) (q (w 0x22c0618545043e 0x25244bf8283079e 0xec3f1807f0f7a 0x2e94215847514d2) (w 0x1c2f285e9187e 0xa4113820d0826 0x52412d800f0006 0x3e40528153029e))) (q (q (w 0x674045402981c2 0x17e6b0835e80b7 0x46c02a82e705d2 0x104c10680290b0a) (w 0x56408d40618882 0x3522033c4410826 0x1fe2c282e705d2 0xccc40383ad0b91)) (q (w 0x147c31f85ab0b26 0x2ce10c81d8812b 0x1fe038844100fd 0x1546c6852b0349) (w 0xb9c060c5850116 0x3462f287288187 0x344470807f0115 0x3041b8836b06ee)))) (q (q (q (w 0xdac1bb89750e52 0x1c5203fc0c106e2 0x3b206ac5170bc6 0x34447082e9081e) (w 0xdc41b5872906ee 0x96438e40d18182 0x1fc06a80d081cb 0x54c072407f8e52)) (q (w 0x1e0a03fc07f0ece 0x1ca41bb807f0bb6 0x1fe060837106d6 0x1052060c441194d) (w 0x12ac37d40d18aa2 0x39615d820e81ab 0x3152078c66d0605 0x62442b40f3810e))) (q (q (w 0x43e2a68ac281ef 0xc0a088c515023d 0x7040ff41138816 0x46e10a808a822b) (w 0x22a08fc1710115 0x1c404541258416 0x4a60cc808a80e3 0x3662045c19f0115)) (q (w 0x1de447c807f0006 0xc12b871c80ff 0x1104038835e8267 0x30c38b8d610273) (w 0x4ca0acc2e90b0a 0x17a099c75304aa 0x56e223805f80e2 0x33c20b0c5d309b9))))))) (q (q (q (q (q (q (w 0x283c36389e30472 0x504426416385e2 0x2bf43c48a210dea 0xdbc3fb836504f2) (w 0x17e438b86370e5a 0xba4003871d00be 0x30c1b589fb06e2 0x1d9c043805506ee)) (q (w 0x161409988f91af6 0xf1c0f2405580fe 0x1cfc23e847700bf 0x142c0b183830dc6) (w 0x19742ee871506ca 0x11443a487170622 0x177c38c80550886 0x5c16e8d7b0ece))) (q (q (w 0x21c3aa807f0b0a 0x17e200bc13311f2 0x1fe326805593f6 0x2342061c3e909c5) (w 0x100a099c3010bb6 0x586507899d02c2 0x5be06f8a7b084d 0x5c60438007118d)) (q (w 0x5de3cb87450481 0xbe20bdc3c319a5 0x4120bec55f0ab2 0xd82082c005088e) (w 0x2c1a0bfc0711ac2 0x3ec01441818bd2 0x28e08580a28053 0x462085c63700a9)))) (q (q (q (w 0xe54049418d9562 0x884045836303e2 0x5541f183691ac2 0x6461eb835a831f) (w 0x18c2014c0050051 0x1520cbc2fd0a6a 0x61404540558c86 0x1ae0358bd4830b)) (q (w 0x16a0ccc00715c5 0x1ca0cec07303d6 0xc461411b8236 0x2524453825704aa) (w 0x135c30841998332 0x15940b384dc833f 0xee01d88a68343 0x1bcc0cdc11f0335))) (q (q (w 0x2f5c687846500d2 0x11940cd41a38a0a 0x1a60348d610de6 0x3920cdc1651941) (w 0x50c16240e5853a 0x16520d2c29505b6 0x5a0d8c82b01d6 0x460058011002a)) (q (w 0x217a00ac46708c2 0x13240058861071e 0x54c09384a10242 0x12c400a81b5087a) (w 0x19a403d400b893e 0x46408e8101003a 0x127c3cd87aa802b 0x1c4c628819c80f7))))) (q (q (q (q (w 0x35840bf8071064e 0x4861fc83e90872 0x5a093c3dd0021 0x260098009001e) (w 0x3e07d89c1002d 0x4e0e781d300e5 0x22fa0dac3751219 0x26445841c19aea)) (q (w 0x2664538bf31142 0x72645180971149 0x161a0e6c2550131 0x95c04c41cf825a) (w 0x74e0af88c48133 0x14e404881d98aea 0x73404c88bf117a 0x88428d80728133))) (q (q (w 0x22a43d38ce307be 0x2442ba8d09079e 0x26445082590a72 0x2660988257075e) (w 0x26458541cd992e 0x234445e88bf03b2 0x2666368099039a 0x10f424f863309f5)) (q (w 0xa8c0eb81cd8122 0x22a20f3c3bb0132 0x22c4455881d02be 0x79e0f383bb04ae) (w 0x734026c04d03a5 0x231c67a876f119a 0x2642f881e70e5e 0x95c45041cd8776)))) (q (q (q (w 0x7361a681cd117a 0x13ea0e9c25903c5 0x127c0e6863d087a 0xa8c0eb8099039b) (w 0x79e12b88a30132 0x1cba083c1cf020d 0x79c04c85f1039a 0x73605784488133)) (q (w 0x22a20e7c13b0fe1 0x22d45c285e319e2 0x79e04c81490006 0x2a2c3bb8cf51155) (w 0xc12a88a103ce 0x7343e641e78132 0x22840a480030a22 0x26400182551156))) (q (q (w 0x264001875f03ce 0x32610280c88133 0x1df20f3c235136d 0x17dc0d686110042) (w 0x1e9c0a38bef13c6 0x12f4261839d07a6 0x28843b789a7114e 0x74c19c86050eee)) (q (w 0x5a010c5f30132 0x38406d819d0bea 0x2e45f781ac83d7 0x11040f580f9014a) (w 0x46a0d6c60500e2 0x35840d6411b825a 0xeec04c81d31162 0x29d2010c89b0042)))))) (q (q (q (q (q (w 0x95c01041ad8882 0x74e29c88d08043 0x1004306811705f1 0x118c2e684cb0806) (w 0x1fa461686d7037a 0x1b5436981470f9e 0x1bbc23a87a90d92 0x5ec06c86eb0d4a)) (q (w 0x1fcc60d84bd1806 0x232419c8441035a 0x42404b81d3118e 0x2a8c3b789a7141e) (w 0x17cc3bb8a210eda 0x63c19e41179186 0x6b407c84730172 0x3584038844103d6))) (q (q (w 0x2640108117119a 0x75c0e040218776 0x8604b8021022f 0x18420c7c5cb0131) (w 0x28dc00b41ad97de 0x39e1fc80bd01ce 0x64c0ea82251941 0x8bc1a7829b0062)) (q (w 0x7ac0ac83b90bea 0x54407380f901c2 0xce403883f90296 0x26421c8009093e) (w 0x842d283bb031e 0x95c09088b08063 0x48446640e78132 0x84018809901ce)))) (q (q (q (w 0x2c6a010c097022e 0x343a018ca0f134e 0x57c5a340e782be 0xeec07380210776) (w 0x95c30340218042 0x86010834c81cf 0x67208bc0db002d 0x22d202dc05b00a6)) (q (w 0x1f340e681218bc6 0x27c286814904aa 0x277c04c83390042 0x18d4609831c82b3) (w 0x229c0e688b5097a 0x9543bb8a210f9a 0x11040ac88f10be6 0x63e04c80210292))) (q (q (w 0x25c0c786190331 0xce404f815911e2 0x840a980210132 0x11bc0378072813f) (w 0x8404f800280df 0x27e01080030ebe 0x5cc00884a50de5 0x358423281af032e)) (q (w 0x31940b041598c7e 0x17cc684876f077e 0x5940ac8bdb1152 0x5242208073170a) (w 0x2646b088a700e2 0x8404f863f08ca 0x3bc27241598012 0x1bcc0b9856f00e6))))) (q (q (q (q (w 0x6bc0e58011094a 0x3be31f8d6108ca 0x101a0acc25502b1 0x5240398b8506ae) (w 0xca412a816180e2 0xb1c0ac81f50606 0x119404c8d610b4a 0x840a98021013e)) (q (w 0x8601080030ebe 0x22f4462816311a1 0x27e66781c88133 0x19a005c6330015) (w 0x367c0388139060a 0x19e29181c3064a 0x335c06a838b07f9 0xc946cf80710882))) (q (q (w 0x5245c28a8881ab 0x22c44508b2b079a 0x229c45a85e30776 0x333c0e6806482b3) (w 0x35412a81590776 0xc0c2dc41598042 0x1bc3d3416382b2 0x1adc390816501b2)) (q (w 0x5245c283570062 0x22c40e4809f0a0a 0x18140ac83bb0332 0x4204fc25502c6) (w 0x164c31f812319ce 0x58404a88ea8247 0x169416381f5012e 0x4dc5ac812306e6)))) (q (q (q (w 0x20ac2c9863f0012 0xeec010809f08ca 0x27e1dd815304aa 0x15d4454413783c6) (w 0x23120acc15f1142 0x5620b0c8bd083e 0x8406a8137013e 0x244626815882c7)) (q (w 0x8404f81630a72 0x34ac026876e82b3 0x13406a88bc809b 0x27c0108257119a) (w 0x22f2026c13702b2 0x78c12b8c4d03b2 0x840268159013e 0x4de4158c6a809b))) (q (q (w 0x20ac09280eb0115 0x134181826481d7 0x57c46d81c8824b 0x7040af8d5082b3) (w 0x13404f815904ae 0x57c47581c882b3 0x2de43f84163813e 0x6b409b81070616)) (q (w 0x283c4d3803d09ae 0x2d8a01ec3f50c0a 0x4de31787f1076a 0x6dc09b803d0e41) (w 0x164c038811b01d6 0x22940af88a91056 0x8400481630392 0x4940ac804d013e)))))))) (q (q (q (q (q (q (q (w 0x57c118403d84ae 0x2d8c3f94125917a 0x2bd209bc4750902 0x4dc1fa8cdb0616) (w 0x46c07581b70b26 0x704092882b00e2 0x84004803d1182 0x31b40ac804d013e)) (q (w 0x20ac5ac8122807b 0x136232863f0b26 0xf604f80030079 0x56412681d70e5d) (w 0xf415180210be2 0x1d7c01ec09f0006 0x48e00188be813f 0xf4091803d0261))) (q (q (w 0x1164359403d813e 0x30aa04fcc0319d2 0xc462412384e2 0x1b61f5806c824b) (w 0x4de01e83bb0555 0x56601e85e512bd 0x524583836d0f99 0x4dc12a803d0bd2)) (q (w 0x5642f9876f134e 0x56601e82ab10ea 0x22d458383571a85 0x179463e815704aa) (w 0x5640a781490bd2 0x55e1dd8d05007a 0x55c0acc1530775 0x1e9a0abc03d0556)))) (q (q (q (w 0x954450882d029e 0x1a406d8a6882c7 0x10cc61984251792 0x1bcc01d81a702c6) (w 0x2401e81570776 0x55c02683ba8077 0xf4155803b00d3 0xf42f48bd68077)) (q (w 0x2f240d1811682c7 0x10cc2f48c33187e 0xb1c37981a702c6 0xec0ab803d026e) (w 0xf415580690012 0x93462e807a8077 0xec31e80250862 0x229a01dc03d02ae))) (q (q (w 0x1a601d849f081e 0x1ee12a8339199e 0x13419c83af00d1 0xaac12a83bb00f6) (w 0x2ec48a4069807a 0x1c4324407b8bca 0x108c0c840bb9ac2 0x18408bc61b0d12)) (q (w 0x179448a82fb00e2 0x127c01e843700f6 0xec25584a50022 0x1a44b7406180d2) (w 0x83408b801680d3 0x52403482fb00e2 0x127c01e84370052 0xec25584a50022))))) (q (q (q (q (w 0xee1dd80610c0a 0xaaa030c2791471 0x15b201dc03d0076 0xec62f406999c6) (w 0xeec0a187f080f7 0x12f403d848704aa 0x1ee2f987771442 0x226a08bc03b116d)) (q (w 0xb8209bc2590292 0x289c20481578682 0x2e140908d370f0a 0x45c45088eb0f9a) (w 0x1d7c12a807b026e 0x10e0ee80428243 0x120c1e085890839 0x258c2838046826f))) (q (q (w 0x1ef43ae824e808f 0x1fe21d807e82c7 0x10a0c7c5df0e11 0x20840bb84df096a) (w 0x26ec243857f0996 0x160c2d040438a0e 0xf9c03e809282ef 0x42025c2130096)) (q (w 0x240db407d8fd6 0x646004828c8127 0x161a0cbc0090515 0x2415f41a38012) (w 0x6b600486f2834f 0x2520dbc00914d1 0x2407740958012 0x41e004810681df)))) (q (q (q (w 0x3b2004c0090329 0x2d2418584bb08ea 0x1c0c50786e70e42 0x2bc2f1895719e2) (w 0x244c1e687e314ae 0x2da0cac94912f2 0x16cc25f857d08ea 0x1e243b08a21016f)) (q (w 0x1b942ac836d0f0e 0xbc4c085e912ae 0xf343f181431016 0x25e44a4897f1226) (w 0x6f41708926837b 0x1f8c48983cd119e 0x25e44a4819512fe 0x15fc60888b2832b))) (q (q (w 0x50c405806712c6 0x10a033c71f1376 0x10e4dd857f1822 0x22cc17582b514e5) (w 0x258c1928d9f0272 0x1d8403389570086 0x2884507899d1376 0x12fc390871f0e4a)) (q (w 0x202c2438a5712da 0x53c3de40438286 0x7da0dec3d300cf 0x92c56941c19826) (w 0x34a4476829f04fe 0x13b4278857d0b02 0x53c21587bd0616 0x50c40588f712da)))))) (q (q (q (q (q (w 0x1a5c52b80af0882 0x2a8c2c1872b0d26 0x7cc0cd41cb8e3e 0x65c313823b0ae2) (w 0xd4c309857704d6 0xbfc114835b071a 0x1c422080e30846 0x2bc11381cb0426)) (q (w 0x132c4bc850714ae 0x3544b185e312ae 0x19cc109837d08ea 0xac0c141978e56) (w 0x22cc0cb84be8057 0x281c06a81c108ea 0x2bc0de80431302 0x25244bc87e314ae))) (q (q (w 0x18140ca8441119e 0x121c0b7880a8087 0x2da0b7c41308ea 0x156419587210eba) (w 0x6f42f4804712ae 0x6740bc8174808f 0x1c42208339085a 0x343402d40b78a76)) (q (w 0x84c25f838b0e56 0x22cc11380b708ea 0x6f403884410a76 0x78455840b792f2) (w 0x46464985b302f6 0xbd434987611442 0x59c3c587870f12 0x141c2e8836d0bce)))) (q (q (q (w 0x2bc05b89570ab2 0xbc4c08047124e 0x25b40de81431016 0x25e414188cf11ee) (w 0x202a023c7e312c6 0x6f40a18981005e 0x11c467897901aa 0x1f8c0ca804312fe)) (q (w 0x2f72017cc051292 0xbe459802f04a6 0x1dfc4dd89a51341 0x295c021c97f1a6e) (w 0x22cc4a488cf0fc6 0x1dc2e78290808f 0x2bec08080ff070a 0x26ec08c811d0812))) (q (q (w 0x1c8438f8693141e 0x2bc1e784bb0e56 0x117c04d40b7890e 0x2dc3f180af0466) (w 0x202c15a814f0f7a 0x1f8c46788f70286 0x55c278409b9292 0xfbc2e98189062a)) (q (w 0x289c1d4840915f6 0xc43c287210e7e 0x26c4bf82831a6e 0x25243f180af12da) (w 0x258c4598913008e 0x4ac0418d38808f 0x68439d8697025e 0x61c33286670d5a))))) (q (q (q (q (w 0x132c113806b0312 0x91c50a8bd480d7 0x209411d80a700d6 0x24c2e3825d0afa) (w 0x47c1e7838d072e 0x32843de841102ca 0x2fc025837d060e 0x11d4109800f0032)) (q (w 0x31406d80e30a16 0x349c4ab819309f6 0x119401485e901ca 0x89c48988f712da) (w 0x233c31f88b312c6 0x25fc1418413160a 0x35ac405802f0bca 0x1f8c4a480471302))) (q (q (w 0x84c18580ec8033 0x2cc37383990686 0xfc42b981650e06 0x117c67882f10a16) (w 0x1ef44ab8577079e 0x240a785e305b6 0x64a014c4650c7e 0x12e094807301f6)) (q (w 0x84c5108c8100d1 0x8ec0d686bb08ea 0x338c025816502e6 0x119431f88b3044e) (w 0xc5402c80448097 0x199c0408187019a 0x3f41b38ab1002a 0x158c08c8da10202)))) (q (q (q (w 0x179c3498aa30dce 0x59c38386fd0e06 0x33c4178850b02d2 0x12c4ab845f0996) (w 0xa44bf80e50506 0x23dc4b681431016 0x233c01788b312c6 0x6449387e3015e)) (q (w 0x252448980471302 0x255c2368720802b 0x295c05785e30976 0x202c3de8487079e) (w 0x25243f18143029e 0x233c017804d1302 0x1f8c02689810086 0x544a488cf005e))) (q (q (w 0x233c0a989131166 0xf046cd401584a6 0x5600a88b28033 0x115c35681db0325) (w 0x31c07f80f90cca 0x2b4c08c80c5019a 0x1e403a86950d22 0x278435a86bb00ee)) (q (w 0x7ba014c2270476 0x178c16d8183000a 0x2bc3de802904d6 0x295c0a781a507fe) (w 0xad4691897f0c96 0x22c4b688f71166 0x3584232807302ca 0x260424387e3005e))))))) (q (q (q (q (q (q (w 0x110403881431016 0x2c745e44029802a 0x3a2004c63f0012 0x3940c980050f8a) (w 0x22c01480ef0012 0xbc6b0846500e2 0x252446780150882 0x70c0c54005980a)) (q (w 0x119403880730116 0x110423540098a52 0x1400488ce8053 0x260413b802f002a) (w 0xa440589490fc6 0xc9466d8015000a 0x54c00a802f000a 0x166028bc30612))) (q (q (w 0x1c842c5820314bd 0x9d413681370b9e 0x9ec60384bd09c2 0x262438039055a) (w 0x11041ec832102fd 0x143c28a894e802b 0x23440b088be8053 0x303419d8cee805f)) (q (w 0x231c01cc57f0ab2 0x10e01488c511a6 0x5c2022c6390a4d 0x22c2023c0870422) (w 0x2edc461404b8646 0x22a430588a2809b 0x1c2ee802f04a6 0x177c02584430bb6)))) (q (q (q (w 0x14003804d000e 0x1b7426a8552805f 0x34643ae85d50ba6 0x17ec17881110ab2) (w 0xa44b3891f129e 0x227c0d4406984f2 0x2dda035c95b1256 0x10c034806b0072)) (q (w 0x1c043804b0052 0x176c25b85570bba 0x21c01780450bbe 0x22f2014c0050886) (w 0x14014800716a6 0xbe4f284208053 0x10fc043863905b1 0xce42eb86568087))) (q (q (w 0x1162ed8421000e 0xbac0b2805b0271 0x156403889f319e6 0x7ec0c284f08097) (w 0x2ffc6558c930616 0x1f3c14086af028e 0x48c1b68611194a 0x2a8c3ae87870b06)) (q (w 0x12c398899d0e6e 0x232403881091136 0x156426585071186 0x5c446283390142) (w 0x17740038087005e 0x10fc0138c130086 0x176c575402f808a 0x12c1084043805e))))) (q (q (q (q (w 0x156426687850e6a 0xbc0218b7f16ee 0xa404385dd004e 0x115c07c4029800a) (w 0xbe06f813b070e 0x226c3c889a50fe6 0x234428588bf0132 0x15400788c50bbe)) (q (w 0x22f403184430bba 0x234c0038087118e 0x244064043800e 0x2454494898312e2) (w 0x35e4522400992ca 0xbc0048b69008b 0x21c02a800f0bbe 0x10c03181090886))) (q (q (w 0x1fc46bc88b48013 0x1c6bd804c801f 0x110c0858009005f 0x1fcc540819c8013) (w 0x26ec11d89a502ca 0x34dc3c5877f0ce6 0x89c3e78061015e 0x297c567826e8087)) (q (w 0xc2c0918d4b07ee 0x5fc4d389c30e82 0xf141e587910f26 0x2b9c4d287a9077e) (w 0x4240218b67028e 0x231c2fd88c900e2 0x22fc46284cb1136 0x21c09988c711a6)))) (q (q (q (w 0x177419c80070b4a 0x110c004853d0bbe 0xaa025c2530087 0x3e4008819d01ae) (w 0x11406f81351502 0x542ee8071010e 0x12c04284430a7a 0x12c45b80430012)) (q (w 0xa4221810b005e 0x34fc4d64005800a 0x25fc1818a568013 0x24e200ac0051272) (w 0xa646780051402 0x269c4d18d170c19 0xa467587210e3e 0x24e44bc80151226))) (q (q (w 0x1241b64029800a 0x5240a787e30f7a 0x255c40585590902 0x1449c85e90286) (w 0x1bc29d89568057 0x3641b687bd0ab2 0x2a2c39081650f12 0x2bc57d80310d6e)) (q (w 0x249c002893907ea 0x4fc3f1402f8056 0x544bc8029005e 0x11e43be402f919e) (w 0x278c38f85f70c22 0x2c438589a3134e 0x12044598ac70ee6 0xbc40580051272)))))) (q (q (q (q (q (w 0xa419c802b124e 0xa600a88cf12f2 0x19ec1d18b29021d 0x28842d1841b07f6) (w 0x1e244d189bb0932 0x244c47b8d370efe 0x1449c898108fe 0x25437880728057)) (q (w 0x18fc232882b0b26 0x12ec1e78066805f 0x258c2d189a30e3e 0x183a017c913005e) (w 0x258c2e7882b0b26 0x269c4d185a3082e 0xf3c25d87210e3e 0x18fc017851b0f7a))) (q (q (w 0x11942d286050056 0x50c40584811226 0xae40a80051272 0x5244c08d1f0fc5) (w 0x170a017c1431016 0x11942c988510026 0x103422e40318c7e 0x14c08680f902b6)) (q (w 0x188c0c9800d009e 0x4c0e885c305b6 0xc408281830356 0x111c2f480bb0f06) (w 0x1c4039808b000a 0x18fc6b08465035e 0x249a006c14901ca 0x5243f1800d14de)))) (q (q (q (w 0x50c4058481005e 0x1449c80290056 0x3600a8605119e 0x22cc00284051271) (w 0x372006c00d119e 0x4e1e684b909ea 0x233c00682831029 0x364598253002a)) (q (w 0x258a00ac5ed15e9 0x1b540be40299b3e 0x269c4f1865b099a 0x1c8405580b1019e) (w 0x9e425e8a331a82 0x34247402b8606 0x2b62006c8b304a6 0x176c006402f8506))) (q (q (w 0x116002813c8087 0x234414181b9170d 0x10c0068253000e 0x12400383228093) (w 0x1b5c2db4049801a 0x15842af81150ec2 0xbc6a187250bfe 0x1c44d848b0986)) (q (w 0x143c009847708fa 0x22ac45a8357079a 0x11402488ad1162 0x10c00680870212) (w 0x1c12987ce8027 0x3400987cd005f 0x3400385248027 0x66400988a10026))))) (q (q (q (q (w 0x10e00388c88027 0x2312024c00711a5 0x176c019404b800e 0x14b2019c00d000a) (w 0x1360b8804908fe 0x13e4ea8abf0bf1 0x2ffc00e81c50cf9 0x153c35b83d30792)) (q (w 0xa0c0578a1b037e 0x9c2ef804e803b 0x1c45f404f8672 0x10c00e804e80a7) (w 0x34050804d0c2a 0xe82026c1090672 0x63c006404f88a2 0x7412988ac80ab))) (q (q (w 0x1345bf810900aa 0x4e02280330026 0x763e6802f0019 0x266a009c1990026) (w 0x32017c8a306b2 0x177c00640458b7a 0x186003800c809b 0xd64031c5dd0095)) (q (w 0x18445e804d117e 0x4c022800d02e2 0x19e00388cc80c3 0xba030c00d00c2) (w 0x11416485df04a6 0x175c0308013001a 0x182017c013001a 0xbe01788b104a6)))) (q (q (q (w 0xbc19c85d70019 0x24ea009c01d0026 0xf6c008401d8bb6 0x3444e381b48023) (w 0x11600388bc805f 0x982030c0070fe5 0x1c2c07b89a7046a 0x32c33a841906aa)) (q (w 0x18a034c3f50622 0x4f402280530bd6 0x134019800d000a 0x1ac164800c80d7) (w 0x1e242b084cc80df 0x26dc35b8a8b02da 0x1734115407584f2 0x133430681230ac2))) (q (q (w 0x1c2c38789a70e86 0xe9c176850f04f2 0xfd406e8477079a 0x18342e6803e8103) (w 0x1b8c37089a71546 0x2042ec80350692 0x1a8403480750002 0x11f42e083670d36)) (q (w 0x37417682f308ee 0xbc38483f5074e 0xb1c2878311079a 0x1345a9810904f2) (w 0x4f40cc803300d6 0x1c22000c06f000a 0xbe019804d07c2 0xbc67e81470f5d))))))))) (q (q (q (q (q (q (q (q (w 0x1bc00085590a0e 0x664019806b0026 0x31424080088003 0x2609d80f900c2) (w 0xb402b816500b5 0x15642838009014a 0x1c422885dd0096 0xfd40098087004e)) (q (w 0x4f4026805302e2 0x6640068033000a 0x94c0e740098002 0xaa013c0090026) (w 0x4f402a80270902 0x2408480050332 0x32000c0010672 0x45bf800100ce))) (q (q (w 0x2342000c0130296 0x13e2004c6430c9e 0x11c006401388ee 0x4ec68987ce804f) (w 0x4006864f0012 0x332c002813d08fe 0x44fd80530092 0x190c575402b801a)) (q (w 0x22017c001001a 0x1c665889b006e 0xac030831108fe 0x4f402981710092) (w 0x3400089fb000a 0x11fc00a8cbe800f 0x332c09e802f0622 0x3400089fb04a6)))) (q (q (q (w 0x228c45b8027000a 0x22dc007800704a6 0x94c4518ccb0c86 0x400689fb000e) (w 0x262ef8052800f 0x1c31b89fb1995 0x24384800d0002 0x1c2445f4007801a)) (q (w 0x42d28301009a 0x662003c007001a 0x3400380099af6 0x1b9c02f40078002) (w 0x1c0c23b847d1546 0x142c58983830dfa 0x4240b8804b0622 0x1774129800f87ea))) (q (q (w 0x40c00085a5001a 0x9e0038005027a 0x3a015c0630019 0xac267838308fe) (w 0x42d2800d02e2 0x3e0038005027a 0xae00680270299 0x9e00680271335)) (q (w 0x11f42b1873f03c9 0xe0c55b89e308ee 0xc4432e802705e2 0x169400782790056) (w 0xc0c1fa81090002 0x240038005027a 0x44a004c001001a 0x1409e80070212))))) (q (q (q (q (w 0x42c0898048801f 0x1409e80010212 0x1142288043000e 0x9e0cc800d0012) (w 0x9a007c00f0331 0x2ba4007402b96d2 0x9e4015847f15fa 0x1c1818199004e)) (q (w 0x2d4a002c005027a 0x18dc0138009009e 0x35ec0068001000a 0x954000c001001a) (w 0x1e12c8000800b 0x2532004c1171149 0x49a006c92d0076 0x6cc45a400f87ca))) (q (q (w 0x324411186b2804f 0x42015cce91812 0xf42fe401187c6 0xce01e892a805f) (w 0x201ac5b11181 0x56400040378b72 0x22aa01fc0011a0a 0x1c40614043800a)) (q (w 0x95430340459056 0xc601883b6808f 0x12600380051135 0x23ac684404b8292) (w 0x22dc4148095077e 0xfc209882b08ca 0x6041b6404d8002 0x22c4695876f134e)))) (q (q (q (w 0x1f3402680011142 0x12e00280490096 0x2c1c1b687710d51 0xc43e688b10046) (w 0x1c46cf889b0292 0x141ff804b0bd2 0x22d400085e5000e 0x1400480050bca)) (q (w 0x347c03240318002 0xc401f81430fe2 0x2cb400380051136 0x79c3064007800a) (w 0x12e3bf86fd0063 0x4003803d116d 0x1c451404d800a 0x269c018404f800a))) (q (q (w 0xcfc4504031941e 0x17ec01887210d16 0x3c4003800506e6 0x25c273803f009a) (w 0x13c1948001009e 0x1042d68b5a809f 0x1a2c6be867b0586 0x1c2c39087911322)) (q (w 0x11fc1b985fb0062 0x3c41fa80010392 0x13c19c8d711146 0x1400384e7007e) (w 0xc600288a5009a 0x110406f80c100f9 0x5245c28a2a8083 0x1043f884870092)))))) (q (q (q (q (q (w 0xe2c1b082eb077e 0xc9445180090272 0x48422080711b3e 0x1c00280310826) (w 0x662003c001007e 0x1fc40a980010b76 0x1c2f4800117b6 0x22940248143000a)) (q (w 0x9540134031800a 0xc40108c5e804f 0x10a010c001000e 0x3d4025403f800e) (w 0x1445181c907ea 0xc4000847f007e 0x402380210bf6 0xdc00080270062))) (q (q (w 0x9e000807b0043 0x22d4621857d0ad5 0x1fc42438d1f0896 0x5240a18b850f9a) (w 0x262c01184651146 0x1414284850d17b6 0x22dc02482c7004e 0x22ac00080210076)) (q (w 0x12463c8007000a 0x160af8001800a 0x672003c00106c9 0x22010c0171382) (w 0x430f400984ae 0x95c2fd87008047 0x11fc229402788fe 0xc0c00e40318606)))) (q (q (q (w 0xde0008244803b 0x2f201dc0010169 0x40b5403f8002 0x11e00085388087) (w 0x90a024c0010555 0x42aa404b8002 0x13e0008190809b 0x15d2029c0010ad1)) (q (w 0x40d140558002 0x17e000829880af 0x298a030c001162d 0x404840638002) (w 0x19e00083f280cb 0x2e2034c0010b4d 0x4001406b8002 0x1be00085f48007))) (q (q (w 0x4b200dc0010035 0x411740758002 0x1f6000810680f7 0x11c2040c0010235) (w 0x409240838002 0x18e03189128003 0x258a042c007124d 0x743004091800e)) (q (w 0xcc493401d86e6 0x3600689488067 0x761b9802f0039 0x2bf2017c003117d) (w 0x1f8a04ac25717de 0x125a04ac0950f92 0x4f204cc6151176 0x14a4036409b84ae))))) (q (q (q (q (w 0x22fc098892680db 0x12449340a18092 0x26e04d88a4814b 0x24e2053c049117d) (w 0x192055c8c103ae 0x26ec04c80af808e 0xb204cc5f30eda 0x3e401d803f036e)) (q (w 0x142208d6100e2 0xea46748a6a805b 0x31bc03487330d8e 0x37c0168b2b1142) (w 0x283c51080990fe2 0xffc2f9876f0eee 0x1445888a90212 0x1bc02b81548163))) (q (q (w 0xb465480eb01be 0x1b4192844100e2 0x2c42828bdb11d6 0x2841ff82571162) (w 0x1e9a02bcd5d000a 0x169446d81411462 0x236c04c87f1000a 0x15c2d28257114e)) (q (w 0x1a740304057800a 0x1cc2df8c8480c3 0x36c071806f0042 0x1c40168d6101c2) (w 0x173c4cb40218882 0x26643684bd0e42 0x17c1358aa100c9 0x1ef4037807b040a)))) (q (q (q (w 0x202c0a380e3090e 0x8409d80f912f2 0xaa44898a7b00e2 0x2392058c06b1166) (w 0xffc0588099090e 0x22cc15489570142 0x2c600280571292 0x255c45989dd0099)) (q (w 0x136002802112f2 0x1e34654857f0051 0xfc10283d3036e 0x50407c87bd0076) (w 0xaa4026880b01be 0x25e403889491166 0x322014c0050042 0x258c3de875b0afe))) (q (q (w 0x305c19281411546 0xa4243816f1016 0x844bc894912ae 0x202a014c0051226) (w 0x5bc1c5804d0082 0x14142838963064a 0x1c401089790052 0x255c1ff891314f6)) (q (w 0x1405080571292 0x199426980608053 0x1644ce86c70e66 0x2cd439080ad0152) (w 0xbc41e786f50112 0x19fc0f4808c8083 0xb8c3a880790b1e 0xc2c1a280590cc2))))))) (q (q (q (q (q (q (w 0x2c4c2e78379085e 0x1a0450789bb1596 0x1c8c05680a90a16 0x10439587210e3e) (w 0x1ef41e786f50112 0x255c178896d0282 0x172026c00501be 0x202c02685150082)) (q (w 0x26423a84870906 0x42405887e30052 0x2844ab88b30552 0xa600280571292) (w 0x17c1358b4100c9 0x36c00b806f00f6 0x4ec07c87f301c2 0x1ac461844100e2))) (q (q (w 0x22f402a80ae8083 0x233c00288c50082 0x552020c0290142 0x343c016806d01be) (w 0x6da026c0051aa2 0x3e4213803b007e 0x11d424387f301be 0x1104038804d19be)) (q (w 0x1a7201fc8c307fe 0x7c0e380430056 0x1b1c3998a2119e2 0x17cc3b78777141e) (w 0xfc68e88bd1606 0x1446188c9118a 0xa446781090082 0x1d4049401f8142)))) (q (q (q (w 0xec029803704ce 0x2aa014c07b002e 0x1bc00b401f803e 0x7e001801e8057) (w 0xee14280770a9d 0x7a01fc06f00e5 0x95c249401f800e 0x12400f8413124e)) (q (w 0x10600f80650606 0x7c4678d0f0a65 0x292021c00509ce 0x7c02182570062) (w 0x2bc41248d108087 0x95c45f83f508fe 0xc4253404d803e 0x7c024804d119e))) (q (q (w 0x7a018c0430082 0x73a020c03105a6 0x226c01385fb04f6 0xc400f80411166) (w 0x7e0cc8003000e 0xaa013c25712ad 0xb4193805b01b6 0xfa40bf8d6100e2)) (q (w 0x9a012c43d004a 0x22a40028001000e 0x1140124001800a 0x9e00288eb004b) (w 0xae0018007119d 0x228a016c14b003d 0x9445080550092 0x20a018c06504ae))))) (q (q (q (q (w 0x2740c683670d3e 0x9f42658aa71982 0x1a640dd80828083 0x33043a78b93175e) (w 0x104087867f0ac6 0xde40ef8495091a 0x26ec39a82cd146a 0x1dfc3c286d10d26)) (q (w 0x29417880950f16 0x94156827d00c6 0x25b440587e31166 0x4016801f0062) (w 0x11c03285fb0212 0x22f402a80a68063 0x2bc020c003004a 0x4018802b003e))) (q (q (w 0xd2018c01f0942 0xc401ac93903ae 0x1040324031800e 0x7c013804704ae) (w 0xfa013c0310002 0x7ec23a81751382 0x1b444dd82cd146a 0xab404a878b0efe)) (q (w 0x19413e880b1166 0xac3f1843d0942 0x141400f814b008e 0x7c03f8031004e) (w 0x24c42858904804f 0x9c01a80870e0a 0x600f80010062 0xc46682571161)))) (q (q (q (w 0x1c4bc40278002 0x1c42000c001004e 0x39c49380278a92 0x12dc024814b04d2) (w 0x1c000801f0826 0xa8c024802e8063 0xc4000801f0056 0x104c001872e8003)) (q (w 0x1b4455d8652805f 0x1fc461282ad0f16 0x128400088a917de 0xc60028605003e) (w 0x30943de83a50f15 0x255c3f1827d02a2 0x2bc01882570552 0x1400f80010296))) (q (q (w 0x1402018c0070136 0x367c19286fb093a 0x10e400085a50c2a 0x1c4ab4035803e) (w 0xbbc0bb403f800a 0x1cd43b08ccd096a 0x1e143c38aa31376 0xce46068a850efe)) (q (w 0x132c2bf800712da 0x106000803f0a0e 0x141c02080391225 0xe60038001007e) (w 0xc018804711a1 0x354446283ed0083 0x1400085a50062 0x131404240438006)))))) (q (q (q (q (q (w 0x24401a89130092 0xfc00388b30072 0x8c00080410086 0x12407340018062) (w 0x7c0008413096e 0x7c024802e8047 0x8e01185f10002 0x249c016802704d1)) (q (w 0x8c0008413003e 0xaa000c0070092 0x17ba000c0010046 0x4004401f800a) (w 0x51c03381628013 0x2742011c55900d6 0xa9c18582970b5e 0x446a1880b06b6))) (q (q (w 0x93c17587bd0282 0x2a8c39a876113e6 0x18443bf87850f0e 0x22cc01187e304fa) (w 0x7c057855900e2 0x25e432c839b0a0e 0xb1c53c80490042 0x2bc302801f09ce)) (q (w 0x12dc00489391302 0xcec61b40118002 0x30f410385910aca 0x27c16686b10eae) (w 0x130c0a0880b054e 0x1ef40a387e304fa 0x1c8439f80190dea 0xbc403486cd0dc6)))) (q (q (q (w 0x142c024803307c2 0x2bc08480111226 0x24459896d003e 0x17144bc40118002) (w 0x22cc153827d004a 0x52c3f184a11016 0x25e431e85268033 0x12401982f109ee)) (q (w 0x5443de80191226 0x24e4008800d087a 0x2bc27380091302 0xca004c001003e) (w 0x142404b80118092 0x660008009003e 0x5623e83170029 0xcdc028804b01f1))) (q (q (w 0x35840bf821b00b6 0x30bc002807107d2 0x2604302880b054e 0x514000827d1166) (w 0xef40fe82cc8043 0x152c37e82a10da2 0x199c05489b70076 0x13fc34783670d66)) (q (w 0x4e13e801307ea 0x1c2c4d3819f13c5 0x34c18d80f70832 0x172011c3f50996) (w 0x9f400a80230026 0x359c405813b0fc6 0x7c05784cb0212 0xfd400c88b312da))))) (q (q (q (q (w 0x400480490066 0x52c01087e28027 0xce4009819913b2 0x104c057801f09ce) (w 0x1cfa009c0190012 0xe241258beb132e 0x244c024803307ea 0x22cc004801f0026)) (q (w 0x1a12004c0010032 0x12401e40138002 0x28c04940138026 0x38c00b80750362) (w 0x24e400d807b006e 0x1bd43de401580d6 0x278c07587210a36 0xbc400a826b009e))) (q (q (w 0x244c4ab8049094e 0x664023897f189a 0x258c4c08939049a 0x5600280010012) (w 0x3cc0e182630051 0x3ac040808b0126 0x1ef423a851b0442 0x278c39086f5097a)) (q (w 0x9f402484a705e2 0x11c4bf80150fc6 0x93462681991226 0x258c4ab82c71056) (w 0x449c89810012 0x2a9450c4015800a 0xf344ab804712fe 0x35448984a712f2)))) (q (q (q (w 0x24e40048963002a 0x12400280011302 0x9f42e240178026 0x202c4bf87bd054e) (w 0x128400587e302a2 0x25e400b800d0296 0x22cc4c08957002a 0x4c49c800912c6)) (q (w 0xd72005c0050002 0x12f4185872107aa 0x9f423a8c87098e 0x69c3f180f30952) (w 0x1c4075808100fa 0x359c4058601058e 0x22cc25b8413003a 0x2c02484a707ea))) (q (q (w 0x244b185931056 0x3600080131302 0x283c39086f500b9 0x202c4ab89131626) (w 0x129c1fa88b31ace 0x4c00580090092 0x9f40474015800a 0x1564160807d0fc6)) (q (w 0x5400689790cb2 0x18041fa8d671016 0xb1c02484a7003a 0x2604004896312ae) (w 0x4c25b88b30826 0x3600280010016 0x1b3c6aa807102b9 0x18f424d800f0436)))))))) (q (q (w 0x26044b1882b0b26 0x1804004800d1292 0x4c00584130092 0x2e0a007c001000a) (w 0x52c15387e304fa 0x252445989570e22 0x124253801d001a 0x25e400584130012)) (q (w 0x140008013001e 0xc4694005800e 0x42001c001000a 0xf401540018002) (w 0x14001800107fe 0xe 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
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
  intro h20 h28 h44 h46 h58 h59 h64 h76 h80 h91 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722931 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z3973,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1196,(R (R (R Z2138 u44 44) u46 46) u58 58),(R u57 Z3117 57)⟩,⟨⟨Z308,Z4037,Z308,Z308⟩,Z1518,Z2389,Z3399⟩,⟨⟨Z622,Z4102,Z622,Z622⟩,Z1752,(R (R Z2644 u113 113) u123 123),Z3710⟩,⟨⟨Z932,Z4166,Z932,Z932⟩,(R u37 Z1908 37),Z2812,Z3874⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3989,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1227,Z2203,Z3245⟩,⟨⟨(R u65 Z443 65),(R Z4053 u91 91),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1554,Z2415,Z3501⟩,⟨⟨(R u80 Z700 80),Z4118,(R u80 Z700 80),(R u80 Z700 80)⟩,Z1796,Z2675,Z3759⟩,⟨(R Z1041 u92 92),(R u37 Z1969 37),Z2856,Z3899⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4005,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u122 Z1333 122),(R u76 Z2258 76),Z3300⟩,⟨⟨(R u76 Z501 76),Z4069,(R u76 Z501 76),(R u76 Z501 76)⟩,Z1599,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3578⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4134,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,Z1830,Z2692,Z3787⟩,⟨(R u21 Z1080 21),Z2016,Z2906,Z3917⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z4021 u20 20),(R u76 Z176 76),(R u76 Z176 76)⟩,Z1470,Z2358,Z3321⟩,⟨⟨(R u76 Z547 76),Z4085,(R u76 Z547 76),(R u76 Z547 76)⟩,(R u37 (R u1 Z1672 1) 37),(R Z2566 u58 58),Z3652⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4150,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1869,Z2768,Z3829⟩,⟨(R u21 Z1133 21),Z2049,(R u122 (R u121 Z2976 121) 122),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3977,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1213,(R (R (R Z2143 u44 44) u46 46) u58 58),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨(R Z350 u69 69),Z4041,(R Z350 u69 69),(R Z350 u69 69)⟩,Z1527,Z2394,Z3445⟩,⟨⟨Z648,Z4106,Z648,Z648⟩,Z1763,Z2649,Z3716⟩,⟨Z956,(R Z1931 u46 46),Z2823,Z3878⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3993,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u57 Z1248 57),(R (R Z2219 u105 105) u123 123),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z466,(R Z4057 u91 91),Z466,Z466⟩,Z1560,Z2424,Z3521⟩,⟨⟨Z740,Z4122,Z740,Z740⟩,Z1801,Z2679,Z3763⟩,⟨(R u85 Z1061 85),(R u37 Z1974 37),Z2862,Z3903⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4009,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u28 Z1347 28),(R u76 Z2265 76),Z3304⟩,⟨⟨Z525,Z4073,Z525,Z525⟩,Z1608,Z2482,Z3604⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z4138,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,(R Z1843 u44 44),Z2700,Z3797⟩,⟨(R u21 Z1085 21),Z2025,Z2910,(R Z3943 u20 20)⟩⟩,⟨⟨⟨Z183,(R Z4025 u20 20),Z183,Z183⟩,(R (R Z1496 u89 89) u125 125),Z2373,Z3328⟩,⟨⟨(R u76 Z593 76),Z4089,(R u76 Z593 76),(R u76 Z593 76)⟩,(R u101 (R u65 Z1698 65) 101),Z2600,Z3658⟩,⟨⟨Z903,Z4154,Z903,Z903⟩,(R u101 Z1889 101),Z2777,Z3840⟩,⟨(R u21 Z1145 21),Z2054,(R u122 (R u121 Z2980 121) 122),Z3961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3981 u20 20),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1218,(R Z2165 u105 105),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨(R u80 Z399 80),Z4045,(R u80 Z399 80),(R u80 Z399 80)⟩,Z1538,Z2400,Z3456⟩,⟨⟨(R Z668 u69 69),Z4110,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1773,Z2655,Z3722⟩,⟨Z972,(R u101 Z1935 101),Z2830,Z3882⟩⟩,⟨⟨⟨Z87,Z3997,Z87,Z87⟩,Z1294,Z2250,Z3292⟩,⟨⟨Z479,(R Z4061 u91 91),Z479,Z479⟩,Z1569,Z2429,Z3550⟩,⟨⟨(R u80 Z751 80),Z4126,(R u80 Z751 80),(R u80 Z751 80)⟩,Z1811,Z2683,Z3775⟩,⟨(R u85 Z1068 85),(R u101 Z1987 101),Z2871,Z3907⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4013,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1367 u59 59),(R u76 Z2269 76),Z3309⟩,⟨⟨Z531,Z4077,Z531,Z531⟩,(R u80 Z1640 80),Z2547,Z3619⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4142,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,Z1848,(R u37 (R u21 Z2720 21) 37),Z3821⟩,⟨(R u85 Z1107 85),Z2030,(R u57 Z2925 57),Z3947⟩⟩,⟨⟨⟨(R u76 Z187 76),(R Z4029 u20 20),(R u76 Z187 76),(R u76 Z187 76)⟩,Z1507,Z2380,Z3337⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4094,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,Z1726,(R Z2618 u59 59),Z3666⟩,⟨⟨Z921,Z4158,Z921,Z921⟩,(R u101 Z1894 101),Z2793,Z3860⟩,⟨(R u85 Z1167 85),Z2060,Z3052,(R Z3965 u91 91)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3985 u91 91),Z35,Z35⟩,Z1223,(R (R Z2194 u44 44) u59 59),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u1 Z411 1),Z4049,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1545,Z2409,Z3489⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z4114,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,Z1783,Z2664,Z3739⟩,⟨(R Z1037 u92 92),(R u101 Z1940 101),Z2841,Z3886⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4001,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1305,Z2254,Z3296⟩,⟨⟨(R u76 Z497 76),Z4065,(R u76 Z497 76),(R u76 Z497 76)⟩,Z1583,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3568⟩,⟨⟨Z770,Z4130,Z770,Z770⟩,Z1818,Z2688,Z3782⟩,⟨Z1076,(R u101 Z1999 101),(R Z2885 u64 64),Z3913⟩⟩,⟨⟨⟨Z148,(R Z4017 u20 20),Z148,Z148⟩,(R u28 Z1407 28),(R u101 Z2304 101),Z3316⟩,⟨⟨(R u76 Z539 76),Z4081,(R u76 Z539 76),(R u76 Z539 76)⟩,(R u80 Z1652 80),Z2560,Z3641⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4146,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1865,Z2764,Z3825⟩,⟨Z1128,Z2043,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3951⟩⟩,⟨⟨⟨Z262,(R Z4033 u20 20),Z262,Z262⟩,Z1513,Z2385,Z3352⟩,⟨⟨(R (R u76 Z615 76) u92 92),Z4098,(R (R u76 Z615 76) u92 92),(R (R u76 Z615 76) u92 92)⟩,Z1735,Z2630,Z3680⟩,⟨⟨Z925,Z4162,Z925,Z925⟩,(R u101 Z1901 101),Z2802,Z3864⟩,⟨(R u85 Z1171 85),(R u57 Z2074 57),(R (R Z3103 u92 92) u123 123),Z3969⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3974,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1197,(R (R (R Z2140 u44 44) u46 46) u58 58),(R u57 Z3118 57)⟩,⟨⟨Z309,Z4038,Z309,Z309⟩,Z1519,Z2390,Z3412⟩,⟨⟨(R Z639 u5 5),Z4103,(R Z639 u5 5),(R Z639 u5 5)⟩,Z1753,(R (R Z2646 u113 113) u123 123),Z3712⟩,⟨⟨Z934,Z4167,Z934,Z934⟩,(R u37 Z1911 37),Z2813,Z3875⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3990,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1228,Z2214,Z3257⟩,⟨⟨(R (R Z455 u89 89) u105 105),(R Z4054 u91 91),(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,Z1557,Z2418,Z3505⟩,⟨⟨Z724,Z4119,Z724,Z724⟩,Z1797,Z2676,Z3760⟩,⟨(R u21 Z1049 21),(R u37 Z1970 37),Z2858,(R Z3900 u20 20)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4006,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u122 Z1334 122),(R u76 Z2259 76),Z3301⟩,⟨⟨Z510,Z4070,Z510,Z510⟩,(R Z1600 u91 91),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z3579⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4135,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,(R Z1839 u44 44),Z2693,Z3789⟩,⟨(R u21 Z1081 21),Z2019,Z2907,Z3940⟩⟩,⟨⟨⟨Z177,(R Z4022 u20 20),Z177,Z177⟩,(R u85 Z1475 85),Z2362,Z3322⟩,⟨⟨Z551,Z4086,Z551,Z551⟩,(R u37 (R u1 Z1677 1) 37),(R Z2567 u58 58),Z3653⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4151,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1870,Z2770,Z3830⟩,⟨(R u21 Z1140 21),Z2050,(R u122 (R u121 Z2977 121) 122),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3978,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1215,(R u122 Z2160 122),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R Z352 u69 69),Z4042,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1530,Z2395,Z3446⟩,⟨⟨Z650,Z4107,Z650,Z650⟩,Z1765,Z2650,Z3718⟩,⟨(R Z957 u20 20),(R u101 Z1932 101),Z2824,Z3879⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3994,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u57 Z1251 57),(R (R Z2220 u105 105) u123 123),(R Z3261 u125 125)⟩,⟨⟨Z469,(R Z4058 u91 91),Z469,Z469⟩,Z1562,Z2425,Z3522⟩,⟨⟨(R Z747 u16 16),Z4123,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1808,Z2680,Z3764⟩,⟨(R u85 Z1062 85),Z1983,Z2863,Z3904⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4010,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u28 Z1349 28),Z2266,Z3305⟩,⟨⟨Z528,Z4074,Z528,Z528⟩,(R u28 Z1617 28),(R u57 Z2490 57),Z3613⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4139,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,(R Z1844 u44 44),(R u37 (R u21 Z2710 21) 37),Z3810⟩,⟨(R u21 Z1086 21),Z2026,Z2911,Z3944⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4026 u20 20),(R u76 Z184 76),(R u76 Z184 76)⟩,Z1500,Z2376,Z3331⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4090,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,Z1712,Z2601,Z3661⟩,⟨⟨(R Z904 u20 20),Z4155,(R Z904 u20 20),(R Z904 u20 20)⟩,(R u101 Z1890 101),Z2790,Z3854⟩,⟨(R u85 Z1156 85),Z2056,(R u122 (R u121 Z2981 121) 122),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3982 u20 20),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1219,Z2170,(R Z3208 u125 125)⟩,⟨⟨Z402,Z4046,Z402,Z402⟩,Z1539,Z2401,Z3458⟩,⟨⟨(R Z670 u69 69),Z4111,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1774,Z2658,Z3724⟩,⟨(R Z988 u91 91),(R u101 Z1937 101),Z2837,Z3883⟩⟩,⟨⟨⟨Z88,Z3998,Z88,Z88⟩,(R u28 Z1299 28),Z2251,Z3293⟩,⟨⟨(R Z480 u12 12),(R Z4062 u91 91),(R Z480 u12 12),(R Z480 u12 12)⟩,Z1571,Z2430,Z3560⟩,⟨⟨(R u80 Z753 80),Z4127,(R u80 Z753 80),(R u80 Z753 80)⟩,Z1813,Z2684,Z3776⟩,⟨(R u85 Z1069 85),(R u101 Z1995 101),(R Z2880 u64 64),Z3908⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4014,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u28 Z1395 28),Z2270,Z3310⟩,⟨⟨Z532,Z4078,Z532,Z532⟩,(R u80 Z1642 80),Z2548,Z3620⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4143,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,Z1851,(R u101 (R u85 Z2736 85) 101),Z3822⟩,⟨(R u85 Z1109 85),Z2031,(R u57 Z2926 57),Z3948⟩⟩,⟨⟨⟨Z247,(R Z4030 u20 20),Z247,Z247⟩,Z1510,Z2381,Z3339⟩,⟨⟨(R u80 (R u76 Z604 76) 80),Z4095,(R u80 (R u76 Z604 76) 80),(R u80 (R u76 Z604 76) 80)⟩,Z1727,(R Z2619 u59 59),Z3668⟩,⟨⟨Z922,Z4159,Z922,Z922⟩,(R u101 Z1895 101),Z2794,Z3861⟩,⟨(R u85 Z1168 85),Z2061,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z3966⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z3986 u91 91),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1224,(R (R Z2195 u44 44) u59 59),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u1 Z414 1),(R Z4050 u91 91),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1550,Z2411,Z3491⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z4115,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,Z1785,(R Z2669 u20 20),Z3752⟩,⟨Z1038,(R u37 Z1959 37),Z2849,Z3896⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4002,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1313 u58 58),Z2255,Z3297⟩,⟨⟨(R u76 Z498 76),Z4066,(R u76 Z498 76),(R u76 Z498 76)⟩,Z1588,(R (R (R Z2457 u16 16) u44 44) u46 46),Z3569⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4131,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,Z1819,Z2689,Z3783⟩,⟨(R u21 Z1077 21),(R u101 Z2000 101),Z2891,Z3914⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z4018 u20 20) u91 91),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,(R u28 (R (R Z1415 u12 12) u20 20) 28),(R u101 Z2317 101),Z3317⟩,⟨⟨(R u76 Z542 76),Z4082,(R u76 Z542 76),(R u76 Z542 76)⟩,(R Z1654 u92 92),(R Z2562 u58 58),Z3644⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4147,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1866,Z2765,Z3826⟩,⟨Z1129,Z2044,(R u122 (R u121 Z2973 121) 122),Z3952⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4034 u91 91),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1515,Z2386,Z3372⟩,⟨⟨Z618,Z4099,Z618,Z618⟩,Z1749,Z2639,Z3689⟩,⟨⟨Z926,Z4163,Z926,Z926⟩,(R u101 (R Z1904 u69 69) 101),Z2804,Z3866⟩,⟨Z1182,(R u57 Z2076 57),(R u57 Z3106 57),Z3970⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3975,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1202,(R (R Z2141 u44 44) u58 58),Z3158⟩,⟨⟨(R Z323 u5 5),Z4039,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1520,Z2391,Z3415⟩,⟨⟨(R Z643 u5 5),Z4104,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1754,Z2647,Z3713⟩,⟨Z936,(R u37 Z1912 37),Z2814,Z3876⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3991,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1232,(R (R Z2217 u105 105) u123 123),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z459,(R Z4055 u91 91),Z459,Z459⟩,Z1558,Z2420,Z3517⟩,⟨⟨Z736,Z4120,Z736,Z736⟩,Z1799,Z2677,Z3761⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1971 37),Z2859,Z3901⟩⟩,⟨⟨⟨Z113,Z4007,Z113,Z113⟩,(R (R Z1335 u89 89) u92 92),Z2260,Z3302⟩,⟨⟨Z512,Z4071,Z512,Z512⟩,(R Z1605 u91 91),(R u80 Z2476 80),Z3582⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4136,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,(R Z1840 u44 44),Z2694,Z3791⟩,⟨(R u21 Z1082 21),Z2020,Z2908,Z3941⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4023 u20 20),(R u76 Z181 76),(R u76 Z181 76)⟩,(R u85 Z1481 85),Z2366,Z3325⟩,⟨⟨Z556,Z4087,Z556,Z556⟩,(R u37 (R u1 Z1678 1) 37),(R Z2590 u113 113),Z3654⟩,⟨⟨Z883,Z4152,Z883,Z883⟩,(R u37 Z1873 37),Z2771,Z3833⟩,⟨(R u21 Z1142 21),Z2051,(R u122 (R u121 Z2978 121) 122),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3979,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1216,Z2161,(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨⟨(R Z377 u16 16),Z4043,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1532,Z2398,Z3447⟩,⟨⟨(R Z665 u69 69),Z4108,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1770,Z2652,Z3719⟩,⟨Z968,(R u101 Z1933 101),Z2826,Z3880⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3995,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1256,(R Z2221 u123 123),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z477,(R Z4059 u91 91),Z477,Z477⟩,Z1563,Z2426,Z3524⟩,⟨⟨(R Z748 u16 16),Z4124,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1809,Z2681,Z3769⟩,⟨(R u85 Z1065 85),(R u101 Z1985 101),Z2865,Z3905⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4011,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1353,(R u76 Z2267 76),Z3307⟩,⟨⟨Z529,Z4075,Z529,Z529⟩,(R (R Z1630 u16 16) u64 64),Z2511,Z3615⟩,⟨⟨(R u80 Z819 80),Z4140,(R u80 Z819 80),(R u80 Z819 80)⟩,Z1845,(R u37 (R u21 Z2716 21) 37),Z3816⟩,⟨(R u85 Z1103 85),Z2028,(R u57 Z2923 57),(R Z3945 u91 91)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4027 u20 20),(R u76 Z185 76),(R u76 Z185 76)⟩,Z1501,Z2378,Z3333⟩,⟨⟨(R u80 (R u76 Z598 76) 80),Z4092,(R u80 (R u76 Z598 76) 80),(R u80 (R u76 Z598 76) 80)⟩,Z1723,(R Z2615 u59 59),Z3663⟩,⟨⟨(R Z906 u20 20),Z4156,(R Z906 u20 20),(R Z906 u20 20)⟩,(R u101 Z1891 101),Z2791,Z3858⟩,⟨(R u85 Z1159 85),Z2058,(R u122 (R u121 Z2982 121) 122),(R Z3963 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3983,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1221,(R (R Z2191 u44 44) u59 59),Z3211⟩,⟨⟨Z406,Z4047,Z406,Z406⟩,Z1541,Z2402,Z3460⟩,⟨⟨Z671,Z4112,Z671,Z671⟩,Z1775,Z2659,Z3735⟩,⟨Z1022,(R u101 Z1938 101),Z2839,Z3884⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3999,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u28 Z1300 28),Z2252,Z3294⟩,⟨⟨(R u76 Z488 76),(R Z4063 u91 91),(R u76 Z488 76),(R u76 Z488 76)⟩,Z1572,Z2432,Z3563⟩,⟨⟨Z763,Z4128,Z763,Z763⟩,Z1814,Z2685,Z3778⟩,⟨(R u85 Z1073 85),(R u101 Z1996 101),(R Z2881 u64 64),Z3909⟩⟩,⟨⟨⟨Z139,Z4015,Z139,Z139⟩,(R u28 Z1398 28),Z2276,Z3311⟩,⟨⟨(R Z533 u12 12),Z4079,(R Z533 u12 12),(R Z533 u12 12)⟩,(R u80 Z1646 80),Z2551,Z3632⟩,⟨⟨(R u80 Z827 80),Z4144,(R u80 Z827 80),(R u80 Z827 80)⟩,Z1854,(R u101 (R u85 Z2742 85) 101),Z3823⟩,⟨(R u85 Z1110 85),Z2034,(R u57 Z2927 57),Z3949⟩⟩,⟨⟨⟨Z258,(R Z4031 u20 20),Z258,Z258⟩,Z1511,Z2382,Z3341⟩,⟨⟨(R u76 Z606 76),Z4096,(R u76 Z606 76),(R u76 Z606 76)⟩,Z1729,(R Z2620 u59 59),Z3670⟩,⟨⟨Z923,Z4160,Z923,Z923⟩,(R u101 Z1896 101),Z2795,Z3862⟩,⟨(R u85 Z1169 85),(R u57 Z2067 57),(R u122 Z3089 122),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3987,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1225,(R Z2196 u59 59),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u65 Z434 65),(R Z4051 u91 91),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1551,Z2413,Z3495⟩,⟨⟨(R (R Z697 u16 16) u46 46),Z4116,(R (R Z697 u16 16) u46 46),(R (R Z697 u16 16) u46 46)⟩,Z1787,(R Z2673 u20 20),Z3756⟩,⟨(R Z1039 u92 92),(R u37 Z1960 37),Z2850,Z3897⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4003,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1331,(R u76 Z2256 76),Z3298⟩,⟨⟨(R u76 Z499 76),Z4067,(R u76 Z499 76),(R u76 Z499 76)⟩,Z1589,(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z3570⟩,⟨⟨(R u80 Z805 80),Z4132,(R u80 Z805 80),(R u80 Z805 80)⟩,Z1821,Z2690,Z3784⟩,⟨(R u21 Z1078 21),Z2009,Z2893,Z3915⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4019 u20 20),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,Z1447,(R (R Z2325 u105 105) u125 125),Z3318⟩,⟨⟨(R u76 Z543 76),Z4083,(R u76 Z543 76),(R u76 Z543 76)⟩,Z1659,(R Z2563 u58 58),Z3645⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4148,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1867,Z2766,Z3827⟩,⟨(R u21 Z1130 21),Z2045,(R u122 (R u121 Z2974 121) 122),Z3953⟩⟩,⟨⟨⟨Z286,Z4035,Z286,Z286⟩,Z1516,Z2387,Z3380⟩,⟨⟨Z619,Z4100,Z619,Z619⟩,Z1750,(R (R Z2641 u113 113) u123 123),Z3707⟩,⟨⟨Z927,Z4164,Z927,Z927⟩,Z1905,Z2806,Z3868⟩,⟨Z1190,(R u57 Z2080 57),(R u57 Z3111 57),Z3971⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3976,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1205 u20 20),(R (R Z2142 u46 46) u58 58),Z3167⟩,⟨⟨Z335,Z4040,Z335,Z335⟩,Z1521,Z2392,Z3424⟩,⟨⟨Z647,Z4105,Z647,Z647⟩,Z1756,Z2648,Z3715⟩,⟨Z954,(R u37 Z1915 37),Z2815,Z3877⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3992,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u57 Z1239 57),(R Z2218 u105 105),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z465,(R Z4056 u91 91),Z465,Z465⟩,Z1559,Z2421,Z3519⟩,⟨⟨Z737,Z4121,Z737,Z737⟩,Z1800,Z2678,Z3762⟩,⟨(R u85 Z1060 85),(R u37 Z1972 37),Z2860,(R Z3902 u91 91)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4008,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u28 Z1346 28),(R u76 Z2264 76),Z3303⟩,⟨⟨Z524,Z4072,Z524,Z524⟩,Z1606,(R u80 Z2481 80),Z3589⟩,⟨⟨(R u80 (R u76 Z814 76) 80),Z4137,(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,(R Z1842 u44 44),Z2695,Z3792⟩,⟨(R u21 Z1083 21),Z2022,Z2909,Z3942⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4024 u20 20),(R u76 Z182 76),(R u76 Z182 76)⟩,(R u85 Z1487 85),Z2369,Z3327⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4088,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,(R u101 (R u65 Z1692 65) 101),Z2594,Z3656⟩,⟨⟨Z901,Z4153,Z901,Z901⟩,(R u37 (R Z1888 u5 5) 37),Z2776,Z3835⟩,⟨(R u21 Z1144 21),Z2053,(R u122 (R u121 Z2979 121) 122),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3980,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1217,(R u122 Z2162 122),(R (R Z3183 u46 46) u58 58)⟩,⟨⟨(R Z378 u16 16),Z4044,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1537,Z2399,Z3454⟩,⟨⟨(R Z666 u69 69),Z4109,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1771,Z2653,Z3721⟩,⟨Z969,(R u101 Z1934 101),Z2829,Z3881⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3996,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1288,(R (R Z2222 u105 105) u123 123),Z3291⟩,⟨⟨Z478,(R Z4060 u91 91),Z478,Z478⟩,Z1566,Z2427,Z3525⟩,⟨⟨(R Z749 u16 16),Z4125,(R Z749 u16 16),(R Z749 u16 16)⟩,Z1810,Z2682,Z3774⟩,⟨(R u85 Z1066 85),(R u101 Z1986 101),Z2869,Z3906⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4012,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1358,(R u76 Z2268 76),Z3308⟩,⟨⟨Z530,Z4076,Z530,Z530⟩,(R u80 Z1635 80),Z2541,Z3618⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4141,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,Z1847,(R u37 (R u21 Z2719 21) 37),Z3820⟩,⟨(R u85 Z1106 85),Z2029,(R u57 Z2924 57),Z3946⟩⟩,⟨⟨⟨Z186,(R Z4028 u20 20),Z186,Z186⟩,Z1504,Z2379,Z3335⟩,⟨⟨(R u76 Z600 76),Z4093,(R u76 Z600 76),(R u76 Z600 76)⟩,Z1724,(R Z2616 u59 59),Z3665⟩,⟨⟨Z920,Z4157,Z920,Z920⟩,(R u101 Z1892 101),Z2792,Z3859⟩,⟨(R u85 Z1166 85),Z2059,(R u122 Z2998 122),Z3964⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3984,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1222,(R (R Z2193 u44 44) u59 59),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u1 Z408 1),Z4048,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1543,Z2408,Z3467⟩,⟨⟨Z677,Z4113,Z677,Z677⟩,Z1782,Z2661,Z3737⟩,⟨(R Z1036 u92 92),(R u101 Z1939 101),Z2840,Z3885⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4000,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u28 Z1302 28),(R u76 Z2253 76),Z3295⟩,⟨⟨(R u76 Z489 76),(R Z4064 u91 91),(R u76 Z489 76),(R u76 Z489 76)⟩,Z1573,Z2435,Z3566⟩,⟨⟨Z768,Z4129,Z768,Z768⟩,Z1817,Z2686,Z3780⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1998 101),(R Z2884 u64 64),Z3910⟩⟩,⟨⟨⟨Z141,Z4016,Z141,Z141⟩,(R u28 Z1401 28),(R Z2299 u46 46),Z3314⟩,⟨⟨(R Z536 u12 12),Z4080,(R Z536 u12 12),(R Z536 u12 12)⟩,(R u80 Z1648 80),Z2553,Z3635⟩,⟨⟨Z830,Z4145,Z830,Z830⟩,Z1859,Z2753,Z3824⟩,⟨(R u85 Z1112 85),Z2042,(R u57 Z2928 57),Z3950⟩⟩,⟨⟨⟨Z261,(R Z4032 u20 20),Z261,Z261⟩,Z1512,Z2383,Z3349⟩,⟨⟨(R u80 (R u76 Z609 76) 80),Z4097,(R u80 (R u76 Z609 76) 80),(R u80 (R u76 Z609 76) 80)⟩,Z1732,Z2626,Z3672⟩,⟨⟨Z924,Z4161,Z924,Z924⟩,(R u101 Z1898 101),Z2799,Z3863⟩,⟨(R u85 Z1170 85),(R u57 Z2070 57),(R u122 Z3090 122),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3988,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1226,Z2201,(R Z3237 u59 59)⟩,⟨⟨(R u65 Z437 65),(R Z4052 u91 91),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1553,Z2414,Z3496⟩,⟨⟨(R u80 Z698 80),Z4117,(R u80 Z698 80),(R u80 Z698 80)⟩,Z1788,Z2674,Z3758⟩,⟨(R Z1040 u92 92),(R u37 Z1961 37),Z2855,Z3898⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4004,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u122 Z1332 122),Z2257,Z3299⟩,⟨⟨(R u76 Z500 76),Z4068,(R u76 Z500 76),(R u76 Z500 76)⟩,Z1595,(R (R (R Z2459 u16 16) u46 46) u64 64),Z3574⟩,⟨⟨(R u80 Z806 80),Z4133,(R u80 Z806 80),(R u80 Z806 80)⟩,Z1824,Z2691,Z3786⟩,⟨(R u21 Z1079 21),Z2011,Z2895,Z3916⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z4020 u20 20),(R u76 Z175 76),(R u76 Z175 76)⟩,(R u21 Z1449 21),Z2356,Z3319⟩,⟨⟨(R u76 Z545 76),Z4084,(R u76 Z545 76),(R u76 Z545 76)⟩,(R u37 (R u1 Z1666 1) 37),(R Z2565 u58 58),Z3651⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4149,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1868,Z2767,Z3828⟩,⟨(R u21 Z1131 21),Z2048,(R u122 (R u121 Z2975 121) 122),Z3954⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4036,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1517,Z2388,Z3385⟩,⟨⟨Z621,Z4101,Z621,Z621⟩,Z1751,(R (R Z2642 u113 113) u123 123),Z3708⟩,⟨⟨Z929,Z4165,Z929,Z929⟩,(R u37 Z1906 37),Z2811,Z3873⟩,⟨Z1191,Z2117,(R u57 Z3112 57),Z3972⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
