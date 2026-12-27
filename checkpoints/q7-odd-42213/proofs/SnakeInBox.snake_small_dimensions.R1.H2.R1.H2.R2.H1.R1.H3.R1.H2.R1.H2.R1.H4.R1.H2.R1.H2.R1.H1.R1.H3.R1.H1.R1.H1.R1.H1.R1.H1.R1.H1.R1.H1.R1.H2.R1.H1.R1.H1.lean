import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2728312 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211535) (lf 57349) (lf 57349)) (lf 8191210140627843072142) (lf 7084382990303170461848) (lf 53332689936415)) (node (node (lf 1155085) (lf 3227975) (lf 1155085) (lf 1155085)) (lf 125906229502117) (lf 35738356244535) (lf 1044961022799544484)) (node (node (lf 86321931657349) (lf 100065759117336) (lf 86321931657349) (lf 86321931657349)) (lf 4094009381) (lf 1630279) (lf 16040714415)) (node (node (lf 6789122479188201341064) (lf 117660629778496) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3691405331) (lf 14027448465) (lf 136905708339384))) (node (node (node (lf 2508919334607006007301) (lf 3277083) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 53328528777233) (lf 12685107355) (lf 140202833862863)) (node (node (lf 87420906365063) (lf 3293523) (lf 87420906365063) (lf 87420906365063)) (lf 10847144912193109417990) (lf 96111964126363120197550110) (lf 9076870068535266394310)) (node (node (lf 30238650343447) (lf 117658213859356) (lf 30238650343447) (lf 30238650343447)) (lf 7449485359) (lf 745551) (lf 130857723297968)) (node (node (lf 981886983818403986) (lf 126458199326806) (lf 981886983818403986) (lf 981886983818403986)) (lf 522450545680875540) (lf 1720468) (lf 2072701))) (node (node (node (lf 4764917767) (lf 3260715) (lf 4764917767) (lf 4764917767)) (lf 123708011454623) (lf 68723839311925) (lf 53332690051153)) (node (node (lf 7674638256168252850316) (lf 3244397) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 22542605918217) (lf 105015642808479) (lf 16712016101)) (node (node (lf 100615582834835) (lf 136350046027806) (lf 100615582834835) (lf 100615582834835)) (lf 1450033) (lf 15906513101) (lf 2023651)) (node (lf 103914386186381) (lf 34088551858198) (lf 1108003719927611542) (lf 69827243532351))) (node (node (node (lf 22541666164741) (lf 3277117) (lf 22541666164741) (lf 22541666164741)) (lf 29140078370853) (lf 139100906021045) (lf 15504023779)) (node (node (lf 1220629) (lf 85771570872336) (lf 1220629) (lf 1220629)) (lf 8560081976655523119240) (lf 106115691323553) (lf 139104127590605)) (node (node (lf 7895918115861830975622) (lf 123157382692916) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11879702673) (lf 14966989007) (lf 17114800375)) (node (lf 3468267126628559273998) (lf 106115288719529) (lf 53332555816989) (lf 3252619)))) (node (node (node (node (lf 1106053) (lf 3326223) (lf 1106053) (lf 1106053)) (lf 35736342749213) (lf 9150449853405433495704) (lf 69825364451359)) (node (node (lf 9887797121271134789636) (lf 3195211) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1026919682631049348) (lf 35738356211743) (lf 61029942616135)) (node (node (lf 10268876933) (lf 123155503644696) (lf 10268876933) (lf 10268876933)) (lf 11879686309) (lf 1468229558850871302) (lf 140203773255855)) (node (node (lf 828750302635278472) (lf 136352327729216) (lf 828750302635278472) (lf 828750302635278472)) (lf 12148170899) (lf 15101206673) (lf 8389615707))) (node (node (node (lf 11074117765) (lf 3227941) (lf 11074117765) (lf 11074117765)) (lf 53330676293657) (lf 12550824091) (lf 122610245099679)) (node (node (lf 113810124972175) (lf 3244381) (lf 113810124972175) (lf 113810124972175)) (lf 100616656707719) (lf 106115691405495) (lf 9076870068535266164902)) (node (node (lf 47832447000599) (lf 136349911810076) (lf 47832447000599) (lf 47832447000599)) (lf 4228243471) (lf 1794255) (lf 129757943038128)) (node (node (lf 51131384569883) (lf 125359358771296) (lf 51131384569883) (lf 51131384569883)) (lf 101716973625493) (lf 1761367) (lf 563017031416119388))) (node (node (node (lf 13355786375) (lf 3211569) (lf 13355786375) (lf 13355786375)) (lf 106113677893777) (lf 33538661785629) (lf 53332622934048)) (node (node (lf 1543675923) (lf 3162479) (lf 1543675923) (lf 1543675923)) (lf 468400752277372964) (lf 9371810785588751483038) (lf 1117020816129425576)) (node (node (lf 118208171548823) (lf 100066832859176) (lf 118208171548823) (lf 118208171548823)) (lf 35737416605737) (lf 1695823) (lf 2056403)) (node (lf 846764701413228692) (lf 105015642742935) (lf 6241869907) (lf 69827176415294))) (node (node (node (lf 84122371432583) (lf 3244351) (lf 84122371432583) (lf 84122371432583)) (lf 55528088969221) (lf 139101174472885) (lf 59930162520101)) (node (node (lf 15944596496389) (lf 100065222246416) (lf 15944596496389) (lf 15944596496389)) (lf 385069) (lf 7121298999747529801888) (lf 1957999)) (node (node (lf 18143619768329) (lf 138550545711156) (lf 18143619768329) (lf 18143619768329)) (lf 12953460909) (lf 16040714439) (lf 17114783975)) (node (lf 105014166282391) (lf 136901614297257) (lf 68725987057693) (lf 3318163)))) (node (node (node (node (lf 1089541) (lf 3277077) (lf 1089541) (lf 1089541)) (lf 53328528793625) (lf 4094124083) (lf 105784551419033653416149022)) (node (node (lf 95118293049477) (lf 3342667) (lf 95118293049477) (lf 95118293049477)) (lf 30239321546759) (lf 69823350956063) (lf 61029808136231)) (node (node (lf 12147990677) (lf 138548666662936) (lf 12147990677) (lf 12147990677)) (lf 11611185293) (lf 127007486173319) (lf 16040960177)) (node (node (lf 10404369013426366930962) (lf 1835104) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 1482805) (lf 5839151123) (lf 13946306041455445753914))) (node (node (node (lf 13221798021) (lf 3211559) (lf 13221798021) (lf 13221798021)) (lf 88521357631633) (lf 35738222026805) (lf 140202699579551)) (node (node (lf 113811198828687) (lf 3162463) (lf 113811198828687) (lf 113811198828687)) (lf 127005875364007) (lf 106115691372703) (lf 57731273498665)) (node (node (lf 30238650327047) (lf 98966650126366) (lf 30238650327047) (lf 30238650327047)) (lf 12819243183) (lf 6241787981) (lf 1007715)) (node (node (lf 51129237020685) (lf 126459138850916) (lf 51129237020685) (lf 51129237020685)) (lf 828761849185206420) (lf 52232641372183) (lf 563013732344234044))) (node (node (node (lf 11208417415) (lf 3326257) (lf 11208417415) (lf 11208417415)) (lf 123705863905425) (lf 95507501207548606221221916) (lf 123709957996704)) (node (node (lf 5570224147) (lf 3309935) (lf 5570224147) (lf 5570224147)) (lf 97318121824421) (lf 35738356260897) (lf 1639370194458083372)) (node (node (lf 100615985488019) (lf 123156577386536) (lf 100615985488019) (lf 100615985488019)) (lf 11215908654132681343016) (lf 5436465167) (lf 1728691)) (node (lf 1302559) (lf 9076653869361651925142) (lf 6376087579) (lf 1148555360443547838))) (node (node (node (lf 92918464454789) (lf 3350935) (lf 92918464454789) (lf 92918464454789)) (lf 10773348923201055662084) (lf 103915996946589) (lf 4280113054993776934948)) (node (node (lf 10182728842672787832836) (lf 123154966773776) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 1433773) (lf 869299194036617376) (lf 1648386740300070958)) (node (node (lf 13745371906056) (lf 117659958689846) (lf 13745371906056) (lf 13745371906056)) (lf 11879653521) (lf 16040714383) (lf 16577781943)) (node (lf 122606218076311) (lf 136902151184565) (lf 1826911) (lf 3211529)))) (node (node (node (node (lf 1409392645) (lf 3293463) (lf 1409392645) (lf 1409392645)) (lf 18143888220177) (lf 4228341787) (lf 123710025195679)) (node (node (lf 43432789811215) (lf 3260753) (lf 43432789811215) (lf 43432789811215)) (lf 56628540203047) (lf 34638307647519) (lf 495453140528185382)) (node (node (lf 17044108140563) (lf 98966515908636) (lf 17044108140563) (lf 17044108140563)) (lf 1433647) (lf 126457663250566) (lf 15906709681)) (node (node (lf 120407194837147) (lf 2064508) (lf 120407194837147) (lf 120407194837147)) (lf 270245118056103956) (lf 1728659) (lf 17114816731))) (node (node (node (lf 4764803079) (lf 3326247) (lf 4764803079) (lf 4764803079)) (lf 106113677910169) (lf 68723570860085) (lf 9371954918371161194654)) (node (node (lf 2951695233922430500872) (lf 3318163) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 1035923583082487942) (lf 140200686117023) (lf 128108608659625)) (node (node (lf 84022336846697872777953286) (lf 117658348077086) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12819226767) (lf 7315497029) (lf 811059)) (node (node (lf 3394345040695296950284) (lf 138553901154406) (lf 3394345040695296950284) (lf 3394345040695296950284)) (lf 34638307680279) (lf 51682885550102) (lf 139105000063164))) (node (node (node (lf 1122313) (lf 3277107) (lf 1122313) (lf 1122313)) (lf 8264866511433774596240) (lf 106115557187765) (lf 15101198496)) (node (node (lf 12013707411) (lf 3219847) (lf 12013707411) (lf 12013707411)) (lf 128104447385737) (lf 35738289045536) (lf 15906676909)) (node (node (lf 118208171532423) (lf 100067638165556) (lf 118208171532423) (lf 118208171532423)) (lf 97318524493969) (lf 7449862223) (lf 8121131061)) (node (lf 2287540397372235497486) (lf 106115288719541) (lf 14967070875) (lf 3162371))) (node (node (node (lf 756683911430455428) (lf 3260741) (lf 756683911430455428) (lf 756683911430455428)) (lf 99517145063557) (lf 7084401006900703232156) (lf 128108474179749)) (node (node (lf 10268876947) (lf 85772107743256) (lf 10268876947) (lf 10268876947)) (lf 1417261) (lf 15369609413) (lf 16040911055)) (node (node (lf 88520954929289) (lf 136351656640566) (lf 88520954929289) (lf 88520954929289)) (lf 3691421747) (lf 53331750395921) (lf 136905775456441)) (node (lf 7010483411371519295630) (lf 106115288604825) (lf 53332690001999) (lf 3178765))))) (node (node (node (node (node (lf 155653) (lf 3244303) (lf 155653) (lf 155653)) (lf 1318945) (lf 9150449853405433594024) (lf 69825498701855)) (node (node (lf 42333143965709) (lf 3293511) (lf 42333143965709) (lf 42333143965709)) (lf 125906229436549) (lf 35738356244511) (lf 1062975421309026468)) (node (node (lf 99516339658901) (lf 105563317338136) (lf 99516339658901) (lf 99516339658901)) (lf 7315234853) (lf 56630687948871) (lf 140203773452495)) (node (node (lf 720660063086346376) (lf 123158187999296) (lf 720660063086346376) (lf 720660063086346376)) (lf 11289668611578937106450) (lf 15101206733) (lf 16712007864))) (node (node (node (lf 9463472261) (lf 3326241) (lf 9463472261) (lf 9463472261)) (lf 53330676293661) (lf 16845873339) (lf 123710025097375)) (node (node (lf 96216999387271) (lf 3342675) (lf 96216999387271) (lf 96216999387271)) (lf 100617059377319) (lf 96114251527134608856891438) (lf 9076870068535266394278)) (node (node (lf 47830836387863) (lf 123155772080156) (lf 47830836387863) (lf 47830836387863)) (lf 4228243495) (lf 181425459019852) (lf 1071986469257216176)) (node (node (lf 981886983952621714) (lf 136353804124246) (lf 981886983952621714) (lf 981886983952621714)) (lf 101716973740181) (lf 14094467220) (lf 68727732019293))) (node (node (node (lf 4765048839) (lf 3309867) (lf 4765048839) (lf 4765048839)) (lf 88521223381137) (lf 35738221912093) (lf 53332690051105)) (node (node (lf 7674638256168252850312) (lf 3260781) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 26940786663433) (lf 140200551833775) (lf 15638241449)) (node (node (lf 118207768879251) (lf 138549069316126) (lf 118207768879251) (lf 118207768879251)) (lf 35737416622121) (lf 15906480325) (lf 2023635)) (node (lf 103914654638229) (lf 30239925518358) (lf 1108007568553853078) (lf 69826438225983))) (node (node (node (lf 22541666230281) (lf 3309885) (lf 22541666230281) (lf 22541666230281)) (lf 55528357437477) (lf 139100906021021) (lf 15436906723)) (node (node (lf 15944596496403) (lf 86871082516496) (lf 15944596496403) (lf 15944596496403)) (lf 8560118005452542083208) (lf 106115557171377) (lf 139104127590573)) (node (node (lf 7896026205551422750854) (lf 125356405981236) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 106114751766697) (lf 16040730831) (lf 16712130791)) (node (lf 88521357615255) (lf 106115288719513) (lf 68725718605853) (lf 3260675)))) (node (node (node (node (lf 1204357) (lf 3178773) (lf 1204357) (lf 1204357)) (lf 53328528793629) (lf 9150449853405299277976) (lf 69825364418639)) (node (node (lf 86321394720901) (lf 3244363) (lf 86321394720901) (lf 86321394720901)) (lf 1368103) (lf 69823350956087) (lf 61029808365639)) (node (node (lf 12147957909) (lf 125354526933016) (lf 12147957909) (lf 12147957909)) (lf 12685025453) (lf 1468229559387742214) (lf 1144045712428351662)) (node (node (lf 828750302635262088) (lf 138551351017536) (lf 828750302635262088) (lf 828750302635262088)) (lf 12550856883) (lf 1008921229322190992) (lf 8389615675))) (node (node (node (lf 13221601413) (lf 3309861) (lf 13221601413) (lf 13221601413)) (lf 53330676293649) (lf 16845856923) (lf 140202699612319)) (node (node (lf 113811198713999) (lf 3277149) (lf 113811198713999) (lf 113811198713999)) (lf 127005875314855) (lf 106115691405471) (lf 9076870067985174806694)) (node (node (lf 30238650327059) (lf 138548935098396) (lf 30238650327059) (lf 30238650327059)) (lf 7449600047) (lf 14631420108) (lf 1007733)) (node (node (lf 33537319477269) (lf 126458870415456) (lf 33537319477269) (lf 33537319477269)) (lf 103915996881045) (lf 52232641470535) (lf 563017031416119356))) (node (node (node (lf 10134610055) (lf 3244337) (lf 10134610055) (lf 10134610055)) (lf 123705863938193) (lf 68723570810925) (lf 53332622835744)) (node (node (lf 1812111379) (lf 3211631) (lf 1812111379) (lf 1812111379)) (lf 468396903785332744) (lf 9371806279240076607646) (lf 1941613)) (node (node (lf 100615582834823) (lf 105564391079976) (lf 100615582834823) (lf 100615582834823)) (lf 26941055115281) (lf 5436465223) (lf 2056371)) (node (lf 846764701413228684) (lf 135801968320663) (lf 8255152219) (lf 69826371108926))) (node (node (node (lf 92918464454791) (lf 3277119) (lf 92918464454791) (lf 92918464454791)) (lf 55528894341157) (lf 106115557073053) (lf 59930162274341)) (node (node (lf 29139004497941) (lf 105562780467216) (lf 29139004497941) (lf 29139004497941)) (lf 483373) (lf 869299194305118384) (lf 69826438291535)) (node (node (lf 18143619751945) (lf 139650057355316) (lf 18143619751945) (lf 18143619751945)) (lf 11879686289) (lf 13893165199) (lf 17114783959)) (node (lf 122606352326807) (lf 136901614297241) (lf 68725718491165) (lf 3326211)))) (node (node (node (node (lf 1409359877) (lf 3293461) (lf 1409359877) (lf 1409359877)) (lf 35736342749201) (lf 4094124059) (lf 105785658223678075989245982)) (node (node (lf 112711552966797) (lf 3178833) (lf 112711552966797) (lf 112711552966797)) (lf 56628540153895) (lf 34638576148511) (lf 495453140528414790)) (node (node (lf 12147925125) (lf 139648178307096) (lf 12147925125) (lf 12147925125)) (lf 15906218149) (lf 127008023044231) (lf 16040927409)) (node (node (lf 10404369013426501148690) (lf 1867876) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 33538661834789) (lf 1522266157846519826) (lf 17114833147))) (node (node (node (lf 1105927) (lf 3227943) (lf 1105927) (lf 1105927)) (lf 106113677910173) (lf 35738222026781) (lf 140202699514015)) (node (node (lf 927828394321764486) (lf 3211615) (lf 927828394321764486) (lf 927828394321764486)) (lf 127005338427527) (lf 140200686117047) (lf 66527500754985)) (node (node (lf 47830836371463) (lf 100066161770526) (lf 47830836371463) (lf 47830836371463)) (lf 12819226791) (lf 7315529805) (lf 1007699)) (node (node (lf 51131384569877) (lf 136354743648356) (lf 51131384569877) (lf 51131384569877)) (lf 846776247694688404) (lf 51682885648454) (lf 16980590828))) (node (node (node (lf 13355901063) (lf 3162419) (lf 13355901063) (lf 13355901063)) (lf 123708011454617) (lf 95509714830349899919622172) (lf 15101313184)) (node (node (lf 3025491222364862709779) (lf 3342703) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 92919941079177) (lf 292768064666468384) (lf 1639378441399271468)) (node (node (lf 118208171532435) (lf 125355600674856) (lf 118208171532435) (lf 118208171532435)) (lf 11215841098488869093392) (lf 6375989319) (lf 1126035161941164210)) (node (lf 52229017165847) (lf 9076626847213796245654) (lf 4501428942933745877018) (lf 1148555359906676926))) (node (node (node (lf 92919001325701) (lf 3178821) (lf 92919001325701) (lf 92919001325701)) (lf 10773348927599370608644) (lf 139100905971885) (lf 4280131071041755185188)) (node (node (lf 10182836931262867980292) (lf 125353990062096) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 1532077) (lf 869298094524989600) (lf 1648378493358686254)) (node (node (lf 17593863946248) (lf 123157516910646) (lf 17593863946248) (lf 17593863946248)) (lf 12953460881) (lf 8781650092566125265038) (lf 16577650871)) (node (lf 105014032031887) (lf 101716973658265) (lf 53332690034775) (lf 3227913)))) (node (node (node (node (lf 2483200005) (lf 3326231) (lf 2483200005) (lf 2483200005)) (lf 35736342732825) (lf 4501284810151336230938) (lf 123710025162959)) (node (node (lf 9961448981879765196806) (lf 3293521) (lf 9961448981879765196806) (lf 9961448981879765196806)) (lf 56628540137479) (lf 69823216672815) (lf 131407277777095)) (node (node (lf 30238247673875) (lf 100066027552796) (lf 30238247673875) (lf 30238247673875)) (lf 3288719399) (lf 126458200121478) (lf 15906513073)) (node (node (lf 120409073901723) (lf 2080894) (lf 120409073901723) (lf 120409073901723)) (lf 522450545680990244) (lf 14698602707) (lf 17114816699))) (node (node (node (lf 1543626759) (lf 3162411) (lf 1543626759) (lf 1543626759)) (lf 123705863954585) (lf 68723570860061) (lf 9371954918371161129118)) (node (node (lf 6493974569610265067656) (lf 3195235) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1035927981531652230) (lf 105015911309471) (lf 16712016103)) (node (node (lf 84023517438318590189256710) (lf 123155906297886) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 16040583343) (lf 7315628109) (lf 679987)) (node (node (lf 3394471143134332092428) (lf 139653412798566) (lf 3394471143134332092428) (lf 3394471143134332092428)) (lf 30239992635415) (lf 1108007568553951430) (lf 16980476092))) (node (node (node (lf 13745036271623) (lf 3178813) (lf 13745036271623) (lf 13745036271623)) (lf 8265006124671624773776) (lf 106115557187741) (lf 1859683)) (node (node (lf 10403111059) (lf 3277179) (lf 10403111059) (lf 10403111059)) (lf 128104984289417) (lf 35738154827808) (lf 16980484301)) (node (node (lf 118209782210711) (lf 105565196386356) (lf 118209782210711) (lf 118209782210711)) (lf 11879702697) (lf 7449731087) (lf 8389566565)) (node (lf 3468132018089646800910) (lf 101717107974313) (lf 16846119067) (lf 3187075))) (node (node (node (lf 756688309476966532) (lf 3293509) (lf 756688309476966532) (lf 756688309476966532)) (lf 125906229469349) (lf 9298023808194401632412) (lf 130307497435301)) (node (node (lf 99516339626131) (lf 86871619387416) (lf 99516339626131) (lf 99516339626131)) (lf 3288703013) (lf 13758931077) (lf 16040911023)) (node (node (lf 101715094462601) (lf 138550679928886) (lf 101715094462601) (lf 101715094462601)) (lf 3959857203) (lf 1513254010252525584) (lf 16712122600)) (node (lf 8191075032088930599054) (lf 136902151184553) (lf 69825498701911) (lf 3195149))))) (node (node (node (node (node (lf 155655) (lf 3260687) (lf 155655) (lf 155655)) (lf 18144022470681) (lf 9150449853405433594008) (lf 69825364451415)) (node (node (lf 9887797121270329483268) (lf 3342663) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 810742502202318980) (lf 69823350956091) (lf 1062977070777794724)) (node (node (lf 10537345173) (lf 1245208) (lf 10537345173) (lf 10537345173)) (lf 7315365933) (lf 56630687883271) (lf 140203773452463)) (node (node (lf 828750302635278484) (lf 125357211287616) (lf 828750302635278484) (lf 828750302635278484)) (lf 12282405043) (lf 123709085556881) (lf 2056315))) (node (node (node (lf 11074084997) (lf 3178789) (lf 11074084997) (lf 11074084997)) (lf 35736342700049) (lf 12819325083) (lf 140202833862815)) (node (node (lf 113809185431687) (lf 3178845) (lf 113809185431687) (lf 113809185431687)) (lf 96218610196615) (lf 96114251527134608856825886) (lf 8781695141208057757862)) (node (node (lf 30238247673863) (lf 125354795368476) (lf 30238247673863) (lf 30238247673863)) (lf 3154436111) (lf 1695949) (lf 130857723101360)) (node (node (lf 1286173) (lf 138552827412566) (lf 1286173) (lf 1286173)) (lf 103916265447589) (lf 14094467220) (lf 68727731888189))) (node (node (node (lf 10134560903) (lf 3326251) (lf 10134560903) (lf 10134560903)) (lf 106113677893785) (lf 68723839311917) (lf 53332555735073)) (node (node (lf 7674638256168252833928) (lf 3309933) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 26940786647049) (lf 140200551833759) (lf 136904835899561)) (node (node (lf 87421443301511) (lf 139648580960286) (lf 87421443301511) (lf 87421443301511)) (lf 26941189333009) (lf 13758931085) (lf 2023603)) (node (lf 103914386137229) (lf 34088551759894) (lf 9076798001593970114710) (lf 69827176546398))) (node (node (node (lf 9739988966106397196292) (lf 3326269) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 29139809902597) (lf 106115557138605) (lf 1876069)) (node (node (lf 29138736029715) (lf 92368640737296) (lf 29138736029715) (lf 29138736029715)) (lf 8560118009301034123400) (lf 106115557171361) (lf 130307497500845)) (node (node (lf 1253401) (lf 126455917625396) (lf 1253401) (lf 1253401)) (lf 11879686313) (lf 14027448463) (lf 16712130775)) (node (lf 105014166282395) (lf 136902151184567) (lf 68725987057741) (lf 3285391)))) (node (node (node (node (lf 1204359) (lf 3195157) (lf 1204359) (lf 1204359)) (lf 18144022437905) (lf 1531963) (lf 69825364418591)) (node (node (lf 95118293082253) (lf 3260747) (lf 95118293082253) (lf 95118293082253)) (lf 30239724216359) (lf 35738356146207) (lf 61029808365607)) (node (node (lf 99516339626117) (lf 126454038577176) (lf 99516339626117) (lf 99516339626117)) (lf 15906250925) (lf 127008023109831) (lf 16040960233)) (node (node (lf 32437673631771) (lf 139650862661696) (lf 32437673631771) (lf 32437673631771)) (lf 12282388627) (lf 1728595) (lf 8523833435))) (node (node (node (lf 11074183301) (lf 3326245) (lf 11074183301) (lf 11074183301)) (lf 87046201075363972919820304) (lf 9224227824150620029082) (lf 140202699579599)) (node (node (lf 96217938911367) (lf 3293533) (lf 96217938911367) (lf 96217938911367)) (lf 127004935774343) (lf 140200686117051) (lf 1908841)) (node (node (lf 47830836371475) (lf 139648446742556) (lf 47830836371475) (lf 47830836371475)) (lf 4058562945784431820814) (lf 1679437) (lf 958547)) (node (node (lf 51129505521685) (lf 138553498501216) (lf 51129505521685) (lf 51129505521685)) (lf 846777897163571364) (lf 52232641470487) (lf 563017031415988284))) (node (node (node (lf 11208351879) (lf 3260721) (lf 11208351879) (lf 11208351879)) (lf 123708011454621) (lf 68723570810909) (lf 53332488618016)) (node (node (lf 5570207763) (lf 3244399) (lf 5570207763) (lf 5570207763)) (lf 468400752277372936) (lf 1581121) (lf 68726792429645)) (node (node (lf 118207768879239) (lf 1376296) (lf 118207768879239) (lf 118207768879239)) (lf 35737416605713) (lf 6376005711) (lf 1859795)) (node (lf 846763051944411276) (lf 7010591510958326464662) (lf 6241869851) (lf 1148555360443678942))) (node (node (node (lf 92919001325703) (lf 3309887) (lf 92919001325703) (lf 92919001325703)) (lf 55528894275589) (lf 139101174472877) (lf 4280131071041755430980)) (node (node (lf 29138736029701) (lf 1179664) (lf 29138736029701) (lf 29138736029701)) (lf 483375) (lf 869299194305118368) (lf 69826438291503)) (node (node (lf 144128933447761928) (lf 105565330604086) (lf 144128933447761928) (lf 144128933447761928)) (lf 106114751733905) (lf 16040845519) (lf 17114783927)) (node (lf 122608365609119) (lf 106115288703145) (lf 12839366271999406604316) (lf 3350935)))) (node (node (node (node (lf 2483101701) (lf 3211543) (lf 2483101701) (lf 2483101701)) (lf 53328528793617) (lf 8254890043) (lf 123710025195735)) (node (node (lf 918828891648401540) (lf 3211601) (lf 918828891648401540) (lf 918828891648401540)) (lf 56627600613383) (lf 69823216705591) (lf 495453140528414758)) (node (node (lf 6641530511650192507012) (lf 86871887822876) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 15906349229) (lf 126458200178887) (lf 16040730801)) (node (node (lf 87421711769747) (lf 1884262) (lf 87421711769747) (lf 87421711769747)) (lf 29140480991253) (lf 1761491) (lf 16980599003))) (node (node (node (lf 1543577607) (lf 3260711) (lf 1543577607) (lf 1543577607)) (lf 123705863954589) (lf 68723839311931) (lf 9371954918371161194702)) (node (node (lf 44533509398537) (lf 3244383) (lf 44533509398537) (lf 44533509398537)) (lf 127005875298439) (lf 106115691307167) (lf 66527500738601)) (node (node (lf 47832447049751) (lf 105563719991326) (lf 47832447049751) (lf 47832447049751)) (lf 11745419407) (lf 5436448781) (lf 1007667)) (node (node (lf 51131384569869) (lf 138553766936676) (lf 51131384569869) (lf 51131384569869)) (lf 846777897163456660) (lf 51682885648406) (lf 139105000063164))) (node (node (node (lf 13356032135) (lf 3195187) (lf 13356032135) (lf 13356032135)) (lf 123708011454609) (lf 95509714816837451367415836) (lf 123709957996704)) (node (node (lf 10134659219) (lf 3252619) (lf 10134659219) (lf 10134659219)) (lf 97318121808009) (lf 35738289143856) (lf 16980484325)) (node (node (lf 118209782145171) (lf 126455112319016) (lf 118209782145171) (lf 118209782145171)) (lf 11215908654132681342992) (lf 7449731143) (lf 8389599349)) (node (lf 52231030448159) (lf 9076653869361651826838) (lf 14967070931) (lf 1148553160883421374))) (node (node (node (lf 92919001391241) (lf 3195205) (lf 92919001391241) (lf 92919001391241)) (lf 99517413531813) (lf 139100905971869) (lf 130307766132933)) (node (node (lf 86321931657363) (lf 126453501706256) (lf 86321931657363) (lf 86321931657363)) (lf 1532079) (lf 1613893) (lf 1648386740299874350)) (node (node (lf 17593863929864) (lf 125356540198966) (lf 17593863929864) (lf 17593863929864)) (lf 7084346957107568115856) (lf 1712209) (lf 9372063017957162926262)) (node (lf 122606218043535) (lf 136901614280873) (lf 69825498701915) (lf 3293449)))) (node (node (node (node (lf 4630683653) (lf 3195163) (lf 4630683653) (lf 4630683653)) (lf 53328528777241) (lf 12819341499) (lf 140202833862871)) (node (node (lf 9961593105863934074886) (lf 3162451) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 10846928735012546469894) (lf 69823216672799) (lf 131407277777063)) (node (node (lf 47830433718291) (lf 105563585773596) (lf 47830433718291) (lf 47830433718291)) (lf 4228259887) (lf 647245) (lf 15638077617)) (node (node (lf 837756402579759250) (lf 123159664394326) (lf 837756402579759250) (lf 837756402579759250)) (lf 522450545680990228) (lf 14430134419) (lf 16846119099))) (node (node (node (lf 2617368583) (lf 3195179) (lf 2617368583) (lf 2617368583)) (lf 106113677910161) (lf 35738221977645) (lf 9371954918370892693662)) (node (node (lf 7674566190327676371080) (lf 3178861) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1384489) (lf 140200551866551) (lf 15638257833)) (node (node (lf 84023517546408279781031942) (lf 125354929586206) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 16040452239) (lf 6241755149) (lf 549502932790951986)) (node (node (lf 88521223397525) (lf 139654620758136) (lf 88521223397525) (lf 88521223397525)) (lf 34638307581975) (lf 999917328870719638) (lf 2089087))) (node (node (node (lf 22541666164743) (lf 3195197) (lf 22541666164743) (lf 22541666164743)) (lf 8265006124671490523280) (lf 139101174472891) (lf 6913040483)) (node (node (lf 14161207443) (lf 3309947) (lf 14161207443) (lf 14161207443)) (lf 6789194545579406164104) (lf 106115691421857) (lf 16980484269)) (node (node (lf 118209782145159) (lf 1474612) (lf 118209782145159) (lf 118209782145159)) (lf 106114751783057) (lf 4058707078566841466894) (lf 8389566517)) (node (lf 3468267126628559306774) (lf 101717107974297) (lf 1126021967331868826) (lf 3195139))) (node (node (node (lf 756688309946753158) (lf 3342661) (lf 756688309946753158) (lf 756688309946753158)) (lf 125905424130181) (lf 9298010295745849426076) (lf 1062977070778040516)) (node (node (lf 10537312403) (lf 92369177608216) (lf 10537312403) (lf 10537312403)) (lf 4094042157) (lf 15369543813) (lf 17114718415)) (node (node (lf 88520954912905) (lf 139650191573046) (lf 88520954912905) (lf 88520954912905)) (lf 3557187603) (lf 15101206735) (lf 136905708339384)) (node (lf 8191210140627843104918) (lf 136902151184537) (lf 53332690001951) (lf 3260685))))) (node (node (node (node (node (lf 141838207991812) (lf 3293455) (lf 141838207991812) (lf 141838207991812)) (lf 18144022470673) (lf 9150418326558640242840) (lf 52232909938719)) (node (node (lf 9887797121271134814221) (lf 3162443) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 1026915284316102788) (lf 35738356211759) (lf 1892455)) (node (node (lf 99516071190661) (lf 117657945423896) (lf 99516071190661) (lf 99516071190661)) (lf 3984766962290204639244) (lf 1468220762757849094) (lf 131407143362735)) (node (node (lf 828746454143238280) (lf 126456722931776) (lf 828746454143238280) (lf 828746454143238280)) (lf 12550840499) (lf 14027432081) (lf 8523849851))) (node (node (node (lf 13221568645) (lf 3195173) (lf 13221568645) (lf 13221568645)) (lf 53328528744465) (lf 16845889723) (lf 140202699612375)) (node (node (lf 96217938927759) (lf 3195229) (lf 96217938927759) (lf 96217938927759)) (lf 127005338443943) (lf 96114251522628260181950494) (lf 9076843046387410583718)) (node (node (lf 47830433718279) (lf 126454307012636) (lf 47830433718279) (lf 47830433718279)) (lf 7449468967) (lf 1794253) (lf 130857454665904)) (node (node (lf 33537319477275) (lf 139652339056726) (lf 33537319477275) (lf 33537319477275)) (lf 103916265447573) (lf 1605780) (lf 68726792364093))) (node (node (node (lf 11208302727) (lf 3178801) (lf 11208302727) (lf 11208302727)) (lf 123705863938201) (lf 68723839311901) (lf 53332622934096)) (node (node (lf 1204243) (lf 3342701) (lf 1204243) (lf 1204243)) (lf 216195324652584968) (lf 140200551768223) (lf 16712016041)) (node (node (lf 100615985504407) (lf 98967321215016) (lf 100615985504407) (lf 100615985504407)) (lf 35737416622097) (lf 1062963875027648652) (lf 2056419)) (node (lf 720662262378037388) (lf 101717107859607) (lf 6376104027) (lf 69827176546366))) (node (node (node (lf 9740061023700435124228) (lf 3211583) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 55528894308389) (lf 106115557138589) (lf 59930162520133)) (node (node (lf 29139004465171) (lf 98965710602256) (lf 29139004465171) (lf 29139004465171)) (lf 8560118009301034107016) (lf 106115557105825) (lf 1135037413527748780)) (node (node (lf 18143619768341) (lf 136351522422836) (lf 18143619768341) (lf 18143619768341)) (lf 106114751766673) (lf 14966972615) (lf 16712130743)) (node (lf 88521357582479) (lf 101717107875993) (lf 53332555702301) (lf 3293443)))) (node (node (node (node (lf 9798992004) (lf 3227925) (lf 9798992004) (lf 9798992004)) (lf 35736342749209) (lf 4228358203) (lf 69825364353055)) (node (node (lf 112710479126669) (lf 3293515) (lf 112710479126669) (lf 112710479126669)) (lf 56628003282983) (lf 69823350956079) (lf 56631493189671)) (node (node (lf 10537312389) (lf 136349643374616) (lf 10537312389) (lf 10537312389)) (lf 12684992677) (lf 118211393151111) (lf 16040960209)) (node (node (lf 10404368998033204142098) (lf 1753174) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 837769598330101906) (lf 6107619411) (lf 8523833403))) (node (node (node (lf 13221666949) (lf 3162407) (lf 13221666949) (lf 13221666949)) (lf 88521357631641) (lf 1548349) (lf 122609976598687)) (node (node (lf 113810124955783) (lf 3342685) (lf 113810124955783) (lf 113810124955783)) (lf 100617059360903) (lf 106115691372719) (lf 66527500755045)) (node (node (lf 47832446984211) (lf 92369580261406) (lf 47832446984211) (lf 47832446984211)) (lf 11879702695) (lf 5436448837) (lf 958515)) (node (node (lf 51131384602653) (lf 139653010145376) (lf 51131384602653) (lf 51131384602653)) (lf 846777897163571348) (lf 47834326425623) (lf 563017030879117372))) (node (node (node (lf 13355835527) (lf 3309873) (lf 13355835527) (lf 13355835527)) (lf 106113677861009) (lf 68723570745373) (lf 15101313232)) (node (node (lf 3422740499) (lf 3285391) (lf 3422740499) (lf 3422740499)) (lf 468400752277356552) (lf 35738356260913) (lf 68726792429613)) (node (node (lf 118209782161559) (lf 117659019165736) (lf 118209782161559) (lf 118209782161559)) (lf 35737416572945) (lf 7449747535) (lf 1859763)) (node (lf 846764701413179532) (lf 9076653869361651925158) (lf 6376087635) (lf 1148555360443678910))) (node (node (node (lf 84122371432581) (lf 3326271) (lf 84122371432581) (lf 84122371432581)) (lf 10773132750418941878276) (lf 139101174472861) (lf 4280131071041755430948)) (node (node (lf 29139004465157) (lf 117657408552976) (lf 29139004465157) (lf 29139004465157)) (lf 163831125229612) (lf 869299194305052832) (lf 61029808201775)) (node (node (lf 17593863946260) (lf 1490998) (lf 17593863946260) (lf 17593863946260)) (lf 12953460905) (lf 14966972559) (lf 16577781975)) (node (lf 87421577519247) (lf 106115288703129) (lf 12839492372788972978204) (lf 3178761)))) (node (node (node (node (lf 4630585349) (lf 3277079) (lf 4630585349) (lf 4630585349)) (lf 53330676293663) (lf 4228341811) (lf 140202833862875)) (node (node (lf 918828892453707908) (lf 3244369) (lf 918828892453707908) (lf 918828892453707908)) (lf 30239724199943) (lf 69823216705567) (lf 468430992672604198)) (node (node (lf 1237015) (lf 92369446043676) (lf 1237015) (lf 1237015)) (lf 8707709976289488437388) (lf 117661570228358) (lf 15906709713)) (node (node (lf 102815008792731) (lf 2031736) (lf 102815008792731) (lf 102815008792731)) (lf 33538661720085) (lf 1794259) (lf 16980598971))) (node (node (node (lf 2617319431) (lf 3309863) (lf 2617319431) (lf 2617319431)) (lf 88521357598865) (lf 33539064504349) (lf 8265145767599913156766)) (node (node (lf 2951623176328392572936) (lf 3293535) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 819750800968704134) (lf 140200686117039) (lf 15638257893)) (node (node (lf 47832446984199) (lf 1294366) (lf 47832446984199) (lf 47832446984199)) (lf 16040452263) (lf 6241755205) (lf 811091)) (node (node (lf 2213753419977885646860) (lf 139653278580836) (lf 2213753419977885646860) (lf 2213753419977885646860)) (lf 1499191) (lf 47834259308566) (lf 16980590780))) (node (node (node (lf 7305658333200028598407) (lf 3227955) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7084274890716363292816) (lf 95509714830349899516968988) (lf 123709957996704)) (node (node (lf 10403094675) (lf 3187075) (lf 10403094675) (lf 10403094675)) (lf 101716168319113) (lf 35738289143840) (lf 15906676941)) (node (node (lf 100615985488007) (lf 139649252048936) (lf 100615985488007) (lf 100615985488007)) (lf 106114751783081) (lf 5302181903) (lf 8121131109)) (node (lf 52231030431767) (lf 9076653868811560468630) (lf 16846151899) (lf 9408965512754617893054))) (node (node (node (lf 684626317392527492) (lf 3227973) (lf 684626317392527492) (lf 684626317392527492)) (lf 125905692598437) (lf 139100905906333) (lf 130307766132901)) (node (node (lf 99516071190675) (lf 139647641436176) (lf 99516071190675) (lf 99516071190675)) (lf 12483674284) (lf 178125984538628) (lf 17114718439)) (node (node (lf 88520954929301) (lf 126456051843126) (lf 88520954929301) (lf 88520954929301)) (lf 1466419) (lf 53331750412305) (lf 2039929)) (node (lf 122608365592727) (lf 136901614280857) (lf 53332690034719) (lf 3326217)))) (node (node (node (node (lf 4630814725) (lf 3244315) (lf 4630814725) (lf 4630814725)) (lf 35736342732817) (lf 12685107379) (lf 123710025162911)) (node (node (lf 9961593105864873598982) (lf 3277139) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 10847144907794660253702) (lf 69823216607263) (lf 131407143297191)) (node (node (lf 17044108140551) (lf 1277980) (lf 17044108140551) (lf 17044108140551)) (lf 3288719375) (lf 745549) (lf 130857723298000)) (node (node (lf 981886983952629915) (lf 125358687682646) (lf 981886983952629915) (lf 981886983952629915)) (lf 522446697188851732) (lf 1720516) (lf 1144052860663316666))) (node (node (node (lf 2617434119) (lf 3244331) (lf 2617434119) (lf 2617434119)) (lf 123705863954577) (lf 35738221977629) (lf 1843297)) (node (node (lf 7674638247921714299016) (lf 3195245) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 26940786663461) (lf 140200551866527) (lf 136904835915945)) (node (node (lf 87421443301523) (lf 126454441230366) (lf 87421443301523) (lf 87421443301523)) (lf 8781505959783715618958) (lf 14027432133) (lf 2056439)) (node (node (lf 86322065875085) (lf 139654889193596) (lf 86322065875085) (lf 86322065875085)) (lf 34088551858214) (lf 1108007568553951382) (lf 69827243663423))) (node (node (node (lf 13745036271621) (lf 3244349) (lf 13745036271621) (lf 13745036271621)) (lf 1351717) (lf 103916399665309) (lf 194620404039779)) (node (node (lf 7748434236364146507923) (lf 83572547584016) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8560118009301034123428) (lf 106115691389105) (lf 15906480301)) (node (node (lf 6715326495144419672198) (lf 117659824472116) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12953460911) (lf 14027448519) (lf 7852564533)) (node (lf 3468267126628559306766) (lf 136901614297269) (lf 68725987057755) (lf 3227907))) (node (node (node (lf 756688309946753156) (lf 3211591) (lf 756688309946753156) (lf 756688309946753156)) (lf 99517413499013) (lf 1564735) (lf 1062977070778040484)) (node (node (lf 12147925139) (lf 98966247473176) (lf 12147925139) (lf 12147925139)) (lf 7315267629) (lf 125358017388676) (lf 17114718383)) (node (node (lf 101715631349909) (lf 1572928) (lf 101715631349909) (lf 101715631349909)) (lf 3959873587) (lf 123709085573265) (lf 16712122552)) (node (lf 8191210140627843104910) (lf 136901614182553) (lf 69825498701903) (lf 3162383))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2706104848909ad 0x270e28185f90b65 0xf524e2c06f001d 0xf421e6c3cd0e8a) (w 0x1e1c3e443d5870a 0xbda4e4c49d138f 0x1f22256c4ad096e 0x151404a49cb8e66)) (q (w 0x273e2fe85b8939b 0xf0a4e8c3ef075d 0x27224e9c6970e72 0x15140e649d58c06) (w 0x174030800693af 0x126c14683be93b3 0x209441f827105de 0x1f643ef87db0fc2))) (q (q (w 0x1d3c35149db800e 0x29405f49dd8e8a 0x1f324efc52b012e 0x13fa4f0c7430e92) (w 0x167c2d086d5005e 0x278e2cb87950f66 0x27960de80d70339 0x71c0e784210345)) (q (w 0x27a639a83c093cf 0x186429549eb8f92 0x16d24f7c62313db 0x1d242d049f18e76) (w 0xf024fac7b313e7 0x27e609a89f786f2 0x16fa4fdc7930f65 0x27fe0a489fd8ed6)))) (q (q (q (w 0x3a500c7870f59 0x170a501c13f028a 0xe722dec5bd0e86 0x1cb421f85c381d6) (w 0x48c4e74a058e76 0x20d64678834939f 0x622503c73f0f65 0xfbc4a54a098476)) (q (w 0x12d417b4a0b87e6 0x8e40c444ab8956 0x283e32e8692941b 0x1682508c7930f6d) (w 0x1d844cd4a138216 0x23644444a158efe 0x22ac46788c2942f 0x94c11c893a9187))) (q (q (w 0x284250cc3f90312 0x24444898a1b88d2 0x131c17b4a1d9206 0x254450c8982943f) (w 0x94c11d89349433 0xf3250cc1891432 0x13141e84a21898a 0xf9c4b64a238eda)) (q (w 0xfe44a44a259296 0x240a512ca2507c6 0x289448088fd07c2 0x2634511896c944f) (w 0x28ae39987c49453 0xfb44814a2d8b66 0x1ed2517ca0b11fa 0x122c3e44a318f26))))) (q (q (q (q (w 0x1f963f288049467 0x2452402c8d91039 0x205409c481d848a 0x28de13a82f6946b) (w 0xbda51cc10b1231 0xc941df4a3b86c6 0xdbc27943258652 0x28f61bc839e8653)) (q (w 0x1cd41bd87c5094d 0xe843978398947f 0xe86085895c8733 0x1eea4b3c10b12cd) (w 0x1fa440c4a418daa 0x256c1fc89468fd3 0x22e444748199416 0x282e17785231086))) (q (q (w 0x11b4521c6ff05ed 0x1d943bf4a4588ba 0x29263b3877e948f 0x292e07f8389075d) (w 0x28b2526c0ff001d 0x13aa2abc5570ab6 0x9d41da455b86de 0x293e23f83d0945b)) (q (w 0x13c2528c4690f6d 0x1eda529c2390972 0x6de0db8a55885e 0x211617787ed1089) (w 0xf4252bc5950b41 0xaa41e64a598eda 0x13aa52ec4b114b7 0x297e2348275095a)))) (q (q (q (w 0x1eda530c7390ce1 0x1b7417b4a6388ea 0x299e3cb82f694cb 0x28f24ffc63113fd) (w 0x41451c4a3d8eb2 0x251c1f389589473 0xfcc1ee894894d3 0x1fb440d4a6994d2)) (q (w 0xbda535c1391037 0x1b6c3dd4a6d8612 0x29c63c98a6294df 0xf32539c475075d) (w 0x12f417b4a758546 0x2584129895a94ef 0x91c122898294f3 0x91c117893a94f7))) (q (q (w 0x29fe36587ba94fb 0x247a540c2470305 0x187c2de4a83887e 0x2a1e3c687c8950b) (w 0x2a263a1875107a5 0x1dfa421c84305dd 0xccc2654a8b8ec2 0x15a43854a8d883a)) (q (w 0x2a461b784f0951f 0x2a4e36e83650e51 0xf4a54ac9cb0b69 0xe145394a978ee6) (w 0x52c0a0800e94e7 0x2a6e2fd864a9533 0x2a76122846f09e5 0x1eb254fc43f0739)))))) (q (q (q (q (q (w 0xe72550c5e9089a 0x44c5264aa386f2 0x17a43d64aa592ba 0x42407c800e954f) (w 0xd0410184da9553 0x2ab627e85a29557 0xefa557c34f11c5 0x111c5534ab18916)) (q (w 0x17a43c287ac954f 0x40407a800e9567 0x2ade080818a956b 0x7e42b385d90c69) (w 0x1e743a945d98402 0x1e7639d839c8c6b 0x23ea55cc0d5001d 0x285c4654abb842e))) (q (q (w 0x2afe3798abd8a46 0x1362560c7351465 0x2b1610b8ac38922 0x1f7a563c7930f99) (w 0x1c41f8ac991aa 0x118423982f69597 0x1c564888a959b 0x123c3794ac98a46)) (q (w 0x2b461bc839a959f 0x19ba569c8d51115 0x17ec2d94ad58e62 0x2b660cc85dc95af) (w 0xbda56dc379077d 0x1faa56ec46308ee 0xe2406f47eb8fda 0x1fe446b88868fdb)))) (q (q (q (w 0xbda56fc0890a46 0xec41d784bb061e 0xb22570c38507aa 0xe2c17b4ae384ce) (w 0x2b9e2458ada95cb 0x14aa574c4a909d9 0x1c9c390855f0dbe 0x1c9c186871e95d7)) (q (w 0x2bbe38f86e715db 0xbda578c7630ef5 0x4a42dc4af38f36 0xd0426d4af58bf6) (w 0x11ac2554af78e4e 0x8cc27984f115f3 0x2bf608b817295f7 0x2bfe3f087df000d))) (q (q (w 0x1c8439385410dcd 0x2c0e0cb81fc9603 0x18d2582c06302e5 0x211446946358b36) (w 0x2c2608b816e960f 0xf42585c5390f51 0x2c3e1588b0d95ca 0x1d4a588c3850759)) (q (w 0xbdc587838b084e 0xa9c17b4b138562 0x2c5e23f87c6962b 0xbba58cc1970395) (w 0x20fc1774acb9596 0x2c6e39c83be907f 0x2c764a682ab12dd 0x148a58fc7310cd9))))) (q (q (q (q (w 0x116417b488b9116 0x11c422f82f69643 0x1e643158ad89647 0x2c9e18783ae964b) (w 0x2762594c08d062d 0xf523efc7e10fbe 0x1b8c33f47e187be 0x2cae09083c493b3)) (q (w 0x2cb6114821d1239 0x2ac4597c7350f91 0x1f6c3ec80069663 0x1f6e24e8b2a8fb3) (w 0x1922595c42f09d1 0x4a42db4b33843a 0x2cde08b85b8966b 0x2ce63cc862b0fad))) (q (q (w 0x5ca59dc5f10c91 0x12241e24b3d824a 0x2d063c987ce967f 0x2c1a5a1c1231265) (w 0x1f2419586f3090a 0xde41e14b458f8a 0x16dc39d83c2968f 0x2d2e27e86809693)) (q (w 0x1e025a6c73b0b6d 0x3b40ba4b4f87be 0x2d4e11984e896a3 0x145a5aac1950391) (w 0x2340604b5780aa 0x2d6e39a87ac96b3 0x1d741ce4b5d873a 0x2d860948b4896bf)))) (q (q (q (w 0xf425b1c123126d 0xdac0604b6586ee 0x2da627e85a696cf 0x1d4a5b5c5fb1335) (w 0x37a5b6c599071a 0x2dc607e8b6f832a 0x2f25b9c4bf0fad 0x6640e44b7580de)) (q (w 0x2de62a786f296ef 0x15ea5bdc48915b5 0x19225bec8b91136 0x16542df4b7f8416) (w 0x10ac21487529703 0x2e0e24887c88853 0x22ce2918a171165 0x22c5ba4a178c26))) (q (q (w 0x2dce3cd8b7296eb 0x16ca5c2c34f09b5 0x11945904b878e66 0x2e26187847a9643) (w 0x169a5c5c61f0ca1 0x157c3284b8d89ea 0x2e462ca85a2971f 0x2e4e223821b09b5)) (q (w 0x19ba5c1c60d1705 0x2e5e1cf8b958e72 0x2e6639385410e41 0x2e6e2db87370d25) (w 0x13c4276835d1641 0x1ed433b83ac973b 0x1e0c3bf873f0e8a 0x13cc1b384ac973f))))))) (q (q (q (q (q (q (w 0xc241d64ba189da 0x2e8e18687b50e96 0x13225d2c0a70185 0x5825d3c2f105e6) (w 0x73a5d4c00b0012 0x18542dd4bab811a 0x16742e04bad8b36 0x3a5d7c77302aa)) (q (w 0x1a743944bb182aa 0x18c4764bb38e4a 0x116c23582f6976b 0x21d646c8874976f) (w 0xbcc1c382870759 0x2eee12684f29773 0x2ef6029805507a5 0x2efe37586ed1415))) (q (q (w 0x1a8a5e0c7370d2d 0x941d84bc38cc2 0x27225e2c1070316 0xd7c2784bc78c1a) (w 0x13cc2578bb69793 0x2edc5744bcb89e2 0x2f2c1b4835f05ee 0x2f3636587b495d3)) (q (w 0x13b427983690955 0x2f462be8656979f 0x195e2be861b0cad 0x1aaa5e9c6150ca5) (w 0xf3a5eac6e90a02 0x1a7625987cf0d3a 0x2f5e145811707a5 0x2e225ecc6bb0f05)))) (q (q (q (w 0x2e261d883af083a 0x2c84255832f09e1 0xd9c2554bdb88ca 0xcfa5eec4ed09e6) (w 0x12ac1ae8bdf814e 0x2f742328b2117b6 0x2f863a583ae97b7 0x12a4257836905ed)) (q (w 0xf3a5f1c4ed09e6 0x1d545004be58562 0x2f065e085b697cf 0x10b25f4c4a905ed) (w 0x12cc1e74beb832e 0x65c0e44bed8eda 0x2fc6359899497df 0xccc1e48051056d))) (q (q (w 0x2fd636a87b497e7 0x1a9a536c33114d9 0xe1c5364bf78092 0x2fe627983af076a) (w 0x1f3a5fdc10b0b45 0x2ff63b486ab0e8e 0xec25ffc74f0759 0x1fac0034c018e9e)) (q (w 0x300e1af8b208fd7 0x2c82602c2b507a5 0x301e27984f1095e 0x1322604c0a70401) (w 0x130c53b4c0b883a 0x303617a847a94ef 0xf3a607c2830761 0x130c3e78c11866e))))) (q (q (q (q (w 0xf4a609c76d0f26 0x30561c283d50666 0x305e39f879705ee 0x1a5260cc6cb0e49) (w 0x30546054c1b8cba 0x2c9c1d84c0b87aa 0x307601481ce964f 0x302a60fc65d0d2d)) (q (w 0xe141d78c1515c2 0x12cc3b683d495c3 0xe146098acc9817 0x308657987ce9827) (w 0x308e023804d0175 0x309612084ab09e1 0xbda613c051079d 0x11f2614c46d08ba))) (q (q (w 0x1f3a615c2f105ea 0x19843504c2d8e96 0x168e01385a2985f 0x30c63a181090316) (w 0x1f1a619c4b10799 0x1e1c5c14c358f0e 0x1f4437f8af2986f 0x111c4934c398faa)) (q (w 0x111c48f4c3b9372 0x2b4c43b4c3d9332 0x51c5114ad38a46 0x287c61c4c3f870a) (w 0x31063b486f716e6 0x301e6038c0317c5 0x310e232836909e5 0x1ecc622c7470d05)))) (q (q (q (w 0xbdc25f87d0988f 0x2fe42764c4995e6 0x1cfc3ea4bf988d2 0x4d44bb47d38fa6) (w 0x18344e347d5927e 0x273601589cc9897 0x1dea3f0c7670fc1 0x1d9c5a74c4d8eca)) (q (w 0x302e1ec8c0a969f 0x297261fc3dd187d 0x90c5ba4a5d82ae 0x2cfe09a8b3e96eb) (w 0x2c3a5d1c4731745 0x8f45ee4b0f8ee2 0x155e305855697bb 0x1a725bfc5e916fd))) (q (q (w 0x8f45ed469d8eda 0x2c4e3b88b1297b7 0x1a51fc379147d 0x1f7400347e78fce) (w 0x1e3f180068fbb 0xbba3f1c83b05dd 0x2104177483b907a 0x20f642b838285df)) (q (w 0xe0a420c8590705 0x214c1c1485590aa 0x214e44385228707 0x148a42bc8890a45) (w 0x223c2914859911a 0x148e4488522910f 0x164a444c8a10b25 0x228c2c9488d913e)))))) (q (q (q (q (q (w 0x164e44e8592911f 0x1e4232fc8bb0cbd 0x23743c8489191b6 0x1ffe46b87fe8f23) (w 0x22c2417c8d7105d 0x235c464489d91ae 0x1f8e46b87e2913f 0x214a1c1c8d70705)) (q (w 0x235c2c9485391ae 0x1fee46c87fa8b27 0x209a406c8d91019 0x236442e482791b2) (w 0x228646c88a690bb 0x1f72451c8d9117d 0x236441d47dd91b2 0x215646c88549077))) (q (q (w 0x197a42bc8d910ad 0x23543f9465f91b2 0x203e46a880e8fe7 0x20ca414c8d51051) (w 0x235443b483391aa 0x220646a888090ef 0x21e241ec8d51079 0x233c3fe4879919e)) (q (w 0x2136467884c8ffb 0x1a44cc8cf1131 0x233c1774007919e 0x2166467885885df) (w 0x201a3fac8b90fe9 0x22e440948079172 0x21ee45c887a9027 0x226a441c8b91105)))) (q (q (q (w 0x22e4456489b9172 0x22b645c88b6914f 0x221a3f3c8b90fcd 0x22e444448879172) (w 0x21be438886e9113 0x20b2404c8711011 0x21c441c482d90e2 0x1fde43887f69073)) (q (w 0x208a432c87110c9 0x21c4428482390e2 0x21c61f08a5c90a3 0x278a458cb0f0799) (w 0xfb452f48b78a4e 0x22ee00489de9173 0x14aa45fc267172d 0x27e2464c9e10dfa))) (q (q (w 0x99c33948cf8912 0x99c530839a91ab 0x2366310852a91af 0x27d42cb86db1192) (w 0x110449548c98b42 0x1ad44c948db887e 0xdf41bd8aca91bb 0xe641ce826513bf)) (q (w 0x235e3af88d693c7 0x297624481350781 0xaac52fc7710d4d 0x1b5c2c1871e94c3) (w 0x236630b88d88e3f 0x27e2587c3150f6d 0x11ec1d74b97893a 0x313e3a5879b164e))))) (q (q (q (q (w 0x135a628ca7714b1 0x10fc26d4c538922 0x315e21f8c5298ab 0xbfc62cc5391415) (w 0xec262dc66f0ce2 0x317e1c28c5d84f2 0x31863aa87571369 0x1884631c57d0c9d)) (q (w 0x319e2cc800e98cb 0x31a649b848912dd 0x31ae3ab875912c5 0x2fa2636c4b709e1) (w 0x13cc276835d06ce 0x31be25784f097d3 0x2fa65f48c2906ba 0x1f1a638c4f50b49))) (q (q (w 0x1e143558c738dd2 0xb41d64c758e8e 0x2ee65dc838718ef 0x13b45d1833105ee) (w 0x1ea25d1cbf909e6 0x31e63ad866f0e62 0x299a63dcb950781 0xc363dd87b7061a)) (q (w 0x2e8a533c7930fa1 0xc4c1434ba388d2 0x1d2c1d683af005a 0xeba63ec7bb0f6e) (w 0xbda5dcc3871772 0x2bfa1b3c36706ba 0x17d45434c7f8236 0x32060748174950f)))) (q (q (q (w 0x1922641c2931835 0xe1c5f54c858bee 0xb32644c797190f 0x2b22645c173077a) (w 0x4844f54c8d8236 0x1e143db49eb893a 0x2b62648c7c9191f 0x324e3ca86290b36)) (q (w 0xe242ce815301bd 0x23a264ac0fb032a 0x1c40b4c9786ce 0xf0264dc13d1933) (w 0x327e08d8c9d8702 0xf640ad84b107a1 0x24ca650c773070a 0xf6464b891b1912))) (q (q (w 0x84411384ed09de 0x1922644c203043a 0x2f5c0b74c978bea 0x1dac5334bd78592) (w 0x25f425c89329947 0x12c42598944994b 0x4640b74ca5994a 0x32a61ec8b10994f)) (q (w 0x1eda655c73b0781 0xbbc4304cad8f2e 0x2042658c455195f 0x178464b4cb3800e) (w 0x32d62a28096992f 0x19b4337826909ed 0x3845eb4cb78eae 0xf6458883af04be)))))))) (q (q (q (q (q (q (q (w 0x32da5ebc773070a 0x38c0dc4cb98e62 0x32f601884fe9977 0x165465fc1110b41) (w 0x46c071816e9983 0x322c3ef883e9987 0x110c26c8481090e 0x1a5a3efccc309b6)) (q (w 0x44c2d04cc58526 0x332607187e6998f 0xf0a665c735077d 0x12e42774ccd8522) (w 0x33461ec83d0999f 0x8745968ca11235 0x335624b87c899a7 0x335e02e811f02e5))) (q (q (w 0x336611e8ca111d1 0xf0c63fc12518fd 0xe04079817099b7 0xb2c1348cdb0772) (w 0x4841e043b9901e 0x844669891499bb 0x216c2284cd3843a 0x338620a8cdf8fc6)) (q (w 0xafc41f83b9077d 0x1cc43c5866f058a 0xbbc4354ce38e6a 0x339e2078ce5894a) (w 0x1682674c65d0541 0x33843d44ceb81c2 0x11fc2774ce18f62 0x33be01584fe99db)))) (q (q (q (w 0x4440e785a50a8a 0x165465f891c99e3 0x1eb43c48a1699e7 0x103c3e34cf597ce) (w 0x33de4438a171086 0xb3c339806109ed 0x33ee3c587ac99f3 0x1f1a5d8c15d1761)) (q (w 0x1f2a67ec31d0642 0x31ca67fc31d0642 0x1ba43924c738f0a 0x340e08f8ac89a03) (w 0x28c436e84ad1945 0xecc1c284089a0b 0xfc1654d07876a 0x12b2684c05d02e6))) (q (q (w 0x228c4244d0b8dba 0x14cc686c3550da6 0x22f43694d0f85fe 0xbfc2998d1190a6) (w 0x345603082ca9a27 0x345e36e84ab09dd 0x87468cccc1123d 0x347617f8d109a37)) (q (w 0xc7418d8ccb19f9 0x347e37987c49997 0xd54690c7e3108d 0x349600e86729a47) (w 0x1b743da8c730e49 0x31ce277847f0956 0x349e2bd88531125 0x19cc39c82bf077d))))) (q (q (q (q (w 0xd046394d298cda 0x12546914c738aea 0x14bc3398d2905f6 0x33646658d0f1a4e) (w 0x11a4266875718e6 0x34ae17f86d298e7 0x34b627b87eb10f9 0x9a45644d2f803a)) (q (w 0x4946888d2f0ce6 0xf641d74d118192 0x17d46884d31870a 0x165465f892c9a23) (w 0x2f7e2608bde9a67 0x2b1a69ac7731701 0x25dc4be876f0dee 0x34e62628a669a6f))) (q (q (w 0x34ee0b982c30785 0x19cc69ec01d02e9 0x4943ee826900c2 0x32dc39c8d3b0236) (w 0x225443a88a31a56 0x2e0269fc7570af6 0x328449b4d418ed6 0x153463989369a87)) (q (w 0x25ba639c6030bea 0x15e40ba81731a22 0x350c63980630696 0x31ce2a687570c06) (w 0x11a46398d051335 0x31ce32485f10c9a 0x26543ca850d0a55 0x171432d865d0ea6)))) (q (q (q (w 0x14bc3b983850cda 0x344c2ca815b0a5a 0x1d5c49b8d2712de 0x4f440d85229a0b) (w 0x17c4682481b9a12 0x34162fa86030a9a 0x344c245852f1a51 0x34143ab897f1a4e)) (q (w 0x25fa682c5f50a9a 0x1bdc3314d11869e 0x1dac56383850ea6 0x266c4b785950f26) (w 0x105c41e883e9a87 0x351e19b8acc9a8b 0x344468285f11a85 0x1f4423f8d289a87))) (q (q (w 0x1e4c3b5852f0a66 0x34a63ab899b1a7e 0x1ba437b8c83130d 0x35264c6876b158e) (w 0x34446828d291a85 0x19242a685f118e6 0x1f1a639cd1b0c9a 0x56c5c04d058de6)) (q (w 0x119461c4d118ee6 0x34a61ec84b309d6 0x285a6a1c7390d2d 0x31cc4cc4d039a06) (w 0xd54428852298e7 0x1ea467e82fd0d9a 0x1e1c5f385f50bfe 0x333c4994d4b8eae)))))) (q (q (q (q (q (w 0x119c27483d912fa 0x334c4bf8d4d994a 0x353e10882290406 0x354618e831b0789) (w 0x59c092802115fd 0x21c333866902d2 0x10443fd873d0782 0x348c64f88491096)) (q (w 0x21e17f8ce706aa 0x49400382690595 0x327c1e2886102d2 0xbb418e831b08a2) (w 0x33d43c485cf010e 0x1d5c17f86cd142e 0x354e18e83be8ccf 0xbf439a8ce3057e))) (q (q (w 0x338e3d887a918f2 0x21c6738c9f0b25 0x348c423878b0f5a 0x21e36682ff06aa) (w 0x9a42288aff10bd 0x49439a82cb0f5a 0x327c1e283bf02d2 0x3556176831d0636)) (q (w 0xbfc3338521010e 0x352c6a7875719c6 0x8741148211044e 0x349a333c3410722) (w 0x1b342fa864d0a9a 0x338e3ab87870f52 0x4505843b01e5 0x21644058817027a)))) (q (q (q (w 0x5d40b980c910a6 0x15341c88ce300c6 0x33f42fa86030c9a 0x1ea43668be705fa) (w 0x1f1a671c7570f0e 0x1e1c1a084cf1a02 0x355e32e873c9a03 0x33dc1bf8d598de6)) (q (w 0x223444388d11416 0x5d40b980c910b2 0x338c6808d4b00c6 0x33f417e86cb0d9a) (w 0x2f9c30185f50f52 0x15342ba87570f0e 0xbf43d84ce38c9a 0x33ea680c6cf19ef))) (q (q (w 0x1b342bd4d4b886a 0x213c3c5889b0f52 0x1d5c68083551a46 0x1cf26adc64d0a9a) (w 0x19a42bd889510aa 0x5d40b982cb0192 0x32ec22848558722 0x1fec42e87dd010a)) (q (w 0x18402e857b112a 0x2bfc44b857a810b 0x215408d8269024a 0x1ea404281730596) (w 0x33d43c485cf0ba2 0x15343ab8391142e 0x174611e8cce810b 0x153404285f71a4d))))) (q (q (q (q (w 0x2c7c3d440858c9a 0x2123fdc6cd0a5e 0x34046ad82ed0636 0x1d5c333864d0ff6) (w 0x15345be8842810b 0x1d5c6a5864d0ff6 0x199c68080850686 0x342469740858eae)) (q (w 0x19a439e466b8cd6 0x217665980f290ab 0x2e0244bc233199d 0x35044dd8b7d8ede) (w 0x9a42e78d029967 0x32cc32e86710e7a 0x1ea43d6866b0822 0x45c2f887570f16))) (q (q (w 0x210442a466b8192 0x3a457f81251a12 0x173c67a87a908a2 0x22b442d86130f12) (w 0x210c3f182ef107e 0x3243ab83910cd6 0xb2c67486708cd7 0x221c681883704d2)) (q (w 0x17dc090811f1a5e 0x5d40b980c90cd6 0x214031834f068a 0x19342a68ce30ff6) (w 0x1d5c6398d010cce 0x33fc2078d22810b 0x2632333cbe7138e 0x21a335c9350c62)))) (q (q (q (w 0x213c44d857b0a42 0x21e680835519c2 0x8740438d011aa9 0x1fec11382110452) (w 0x8a411386671a9e 0x340404286490c8e 0x1d5c1a0839118e6 0x21e69b897a810b)) (q (w 0x306a333c0410d2d 0x34ea420c3210636 0x21241bf87dd024a 0x262a427c3551a46) (w 0x197433748ad9a92 0xed265dc75718e7 0x1a4a670c3d91642 0x34f2671c5530ab2))) (q (q (w 0x3243f54ce980c2 0xb14134817502e6 0x11a4233892a99eb 0x340e2348d309a03) (w 0x2452333c03f0ccd 0x12e46994d379982 0x340668084ef1a6e 0xbfc17d84a518f5)) (q (w 0x21a4425835505d6 0x29c44c64c7b9aa2 0x80c680898b165a 0x343c3374d01843a) (w 0x34ec6a882c50e72 0x18c44a14d3d82e6 0x14be29784f69a93 0x28c26a4cd49137d))))))) (q (q (q (q (q (q (w 0x1bdc3934d559a16 0x357632e866c9ab7 0x34920c8c19103bd 0x33d468a4d2584d2) (w 0x33d645e88c70fb2 0x33844c58acd0765 0x21d42974ce1870a 0xf642348b109a2b)) (q (w 0x5d40708ce09abf 0x357c60589be9ac3 0x7842a8809c9ac7 0x212c1aa82eb0946) (w 0x128a0f0c8691006 0x211c435835505d6 0x154404e87ff0fca 0x2bfc06581dd03b6))) (q (q (w 0x5cc0b7806103c2 0x147c2bd41db99ae 0x130c5a041e18a42 0x358c4c5898d0dfe) (w 0x286c4be44a399c2 0x1f964bd896d0a3f 0x3ca401c4b309d5 0x212440688570bce)) (q (w 0x5d418c80c906aa 0xb141348d6102e6 0x20361c8825f05f6 0x338629b853b0ce5) (w 0x22ac6b0c0e30bdd 0x3596445885915fe 0x1bcc17584a10f8d 0x21444688cfd06aa)))) (q (q (q (w 0x148c443873110d6 0x347465d866f10b2 0x190c3ab880d19c2 0x2b7a406c5ff0b8e) (w 0xec05b853d0362 0x214606482691936 0x3244288ce11035 0x18c1a5817302ea)) (q (w 0x171c30185ff101a 0xd2e3ab86430c82 0x20362e480cd0b25 0x1bcc28e85210bdd) (w 0x5c4406873d0cba 0x23417b481b913e 0x43400782af1846 0x23ac23a8c951a0e))) (q (q (w 0xf5c1ec898b126a 0x105c40d811707aa 0x22843e487c508fe 0x2124423840d0f1e) (w 0xbec16283551a46 0xd0415e816504be 0xf5667f83850ee6 0x24d2206c2ff1a19)) (q (w 0xf5c1e7815b07b2 0x1f7240dc3850ee6 0x348c424841901a6 0x21d427b40d386aa) (w 0xbac25088670833 0x1740b5816901a6 0x206c14582cb00c2 0x1cc439b87c908fe))))) (q (q (q (q (w 0x103433786730e72 0x89c66983d519c2 0x33fc101821d0422 0x35142a78d5881a7) (w 0x227c40687c90f8a 0x5d4423878f0192 0xb141aa8d2302e6 0x5ae67f839105f6)) (q (w 0x153c3798d151195 0x19cc3988ce90f8a 0x343c0b58cbb0cde 0x5ae3258cff0eae) (w 0x5d41eac0e114ad 0x1f72428c0631037 0x2124450c1250236 0xb14134835502e6))) (q (q (w 0x323469d48eb85f6 0x19bc339873919d2 0x2b7e6848ce11a3a 0x2dc29e81b10111) (w 0x1f6440087f9013e 0x5d4092811b0fba 0xb1413488eb02e6 0x180c2ff8adf05f6)) (q (w 0x6c632186410b8e 0xafc16283b90789 0x228417d83551096 0xbec13483551092) (w 0x1bcc20c88ca8773 0x22ac43c84f68833 0x349420c85210bde 0x10661e182c302e2)))) (q (q (q (w 0x10640b483bd0595 0x1ce439887c90f8a 0x103465d866f0ce6 0x87411383b919c2) (w 0x2de21dccccb0eae 0x33a457f87c5119a 0x19cc684811b0e62 0x23ac69e8cbb0cde)) (q (w 0x103666587571a1e 0x11a4648847f1911 0xee4069897b12da 0x21432187570722) (w 0xee636e84aa81a7 0x336420ccd170f75 0x25ec4b6893308d2 0x14f630183410696))) (q (q (w 0x34220d8cccb0361 0x34941d98c9b04be 0x38406486cb0e96 0x5cc0ba87bb0f6e) (w 0x25ec4b6806308d2 0x180c0d8834b0a7a 0x10340b541b18eae 0x1d2c3db416b8c96)) (q (w 0x1036234834b8766 0x2140d8885102d5 0x14ec68e40d381a6 0x12144658d0482d7) (w 0x32ec3988a0b10ae 0x6c63ab8ce10cde 0x34ac29ec845118d 0x20062f080f28ff3)))))) (q (q (q (q (q (w 0x153c65b87310f89 0x204443e88011416 0x12143fc82ef108a 0x324683842f09ae) (w 0x9a40b9817501c2 0xe440b2825f058a 0xd241a184cd057a 0x2146114864b0a62)) (q (w 0x1fe40b58485150d 0x32ec3988b4491d7 0x23ae3ab88eb0cde 0x121439887f90cdd) (w 0x23ac2a787cb0f8a 0x206a475c5310eae 0x5ac0d88b79858a 0xd0c11485c70bfe))) (q (q (w 0x1e3c3e44c238692 0x21444754c89890a 0x8a40428c230c96 0x34e06983490686) (w 0x148c6b28ca70fd5 0xf0a428c5c7142e 0xd541bf88491142 0x142c2ae48a19a46)) (q (w 0xd041088d008a17 0xe9c60948eb81a6 0x262c4c687930f6e 0x1f943b984a31ac6) (w 0x148c2f3885c8947 0x1fac00388111002 0x5cc0ba811b024a 0x128e57e84a29003)))) (q (q (q (w 0x35244c5c6f70fa5 0x22b250bc9bf1372 0x1ba4641466b8cd6 0x352425c8a170fa6) (w 0x19ac20689bf1286 0x5cc0ba812101c2 0x128e12f82c50946 0x38c43b88a90bdd)) (q (w 0x5ba335cd2f09ee 0x302c4cd48a987aa 0x22a43f2811712fe 0xe046978670915b) (w 0x342469d816f0e72 0x219422b4c2399c2 0x34ac3fc88c70836 0x3a42e685cb05fe))) (q (q (w 0x33844008adf1a4a 0xeec1de831b02ea 0x115e3ab8c230596 0x23046958d2f0ce5) (w 0x46c6708d0915fe 0x17ba2e6c1751846 0x34940748d2b1186 0x5d422b85210b9a)) (q (w 0x115e3ab8ce10722 0xc7425282eb109d 0x34ac3378739077e 0xb0c0038cf510d6) (w 0x48422b806100c6 0x34246708c230236 0x1d5c47584a3115a 0x199a22bc08501a6))))) (q (q (q (q (w 0x13144a144a38cba 0x24ca2e6c9bf142e 0x25f404388018c62 0x135c20981de909f) (w 0x335c57f883f0906 0x115c1148b7883bf 0x214667088508827 0x228c27b8d2b0ce5)) (q (w 0x21962bd889510ea 0x338468488510c96 0x228e0b980610eae 0x231467a88a71ac1) (w 0x148433586731a56 0x5bc03082c31146 0x1d5c6708d0902e6 0x219667088649147))) (q (q (w 0x34ac456ccbb0541 0x1fac3ee88c71062 0x230e16581750192 0x214642888650c95) (w 0x11fc432c42f09ad 0x1e4c65188eb8f6e 0x307c04385cd1336 0x21e2f886010aa6)) (q (w 0xf5a50bc1df1935 0x135c23f8b411a8e 0x266c3c987b7085e 0x213c3b983850b9a) (w 0x154460f8a170232 0x2144043864b0a96 0x34241a488c30586 0x228c08b875719c2)))) (q (q (q (w 0x21e114834f0686 0x197445e882f0541 0xb2c33986711a56 0x3384043806119d2) (w 0x2143ab84131a12 0x115c1a1822901a6 0x104e240883e810f 0x2bfc1da842f09ae)) (q (w 0x5d408d812501c2 0x97c162826902e6 0x19ca2e6c3490686 0x1fac4638d2b1a5a) (w 0x34fc325482f99c2 0x229c2f785210b8e 0x19cc0748d2b118a 0x20bc0308ce902ea))) (q (q (w 0x342467088a30236 0x21c1db84090b9a 0x2143ab82bd02ca 0xd3c11484cd01a6) (w 0x3440b8408788ae 0x19a439e8593101a 0x348c20b840f0f56 0x190c1aa89c7108e)) (q (w 0x33f42ef8757044e 0x347a069c2fb0f0e 0xd5405b86410aee 0x227c3fe884d0112) (w 0xec251880b1022 0x5d4064885d01e6 0xb1413480d302e6 0x33f42f485e505f6))))))))) (q (q (q (q (q (q (q (q (w 0xf644b740d38f0e 0x11fc679846709d2 0x80c3218cd3138e 0x271a22bc5e90682) (w 0x1fa42ff813d092e 0x20c441b88571076 0x19c417f865d0542 0x32442e8ce91a4a)) (q (w 0x1d5c165817302ea 0x1736684878719fa 0xd5427b86cf0ce5 0x1f12320c84710e6) (w 0x19a62ff864b0a9e 0x203636782fd0f55 0x115c6918495138d 0x1e1c67e82270c86))) (q (q (w 0xa4c1de8d0488af 0x18c16581730b9a 0x215c42388cb06aa 0x34c22b866910a6) (w 0x17a42ef85e50722 0x1d5c3c3880d19fa 0x3cc429880a81a7 0x9a40b981750192)) (q (w 0x121426b4457858a 0x6c450587a70b9b 0x34c114866908ae 0x17a42ef85e50722) (w 0x1d5c3c3880d19fa 0x2214285852281a7 0x210464f81250fd6 0xc74190831f1aa2)))) (q (q (q (w 0x19143218d4f1142 0x177c2f28341044e 0x9a415f82fb01a6 0x2dc2bb88528363) (w 0x1e8e3d1885488af 0x25f2417cb1f0f55 0xe1466848019002 0x13dc3d1882e909f)) (q (w 0xd54176838308a2 0x213442f808908ae 0xec2c988790ffa 0x202c408880f024a) (w 0x5d406480f310ba 0x17941c881b102e6 0xbec2f487570bbe 0x1e8a01dc269058a))) (q (q (w 0x10d426b882f082e 0x21e42f284f70fc6 0x3cc40588110b26 0xd0c0b981750192) (w 0xb14134803b0452 0x1d5c2ef839105f6 0x32442e403b8bd2 0x77c2a8864a8363)) (q (w 0x1fac64d85230c02 0xc400743838452 0x135c3d38672882f 0x219c43984a709ee) (w 0xf5a228c83b0fc6 0xe144dd85751766 0x2004318864b0ee6 0x135c23f8cb30be2))))) (q (q (q (q (w 0x1b2c6ab8d37086a 0x114421a878b0f56 0xe0c06880cf0232 0x1d5c2f485df0bca) (w 0x34608b82291a12 0x20ec3f484830279 0xa8426b8831106e 0x19c4339865d0f4e)) (q (w 0xc0308ce90596 0x8a4684875701a2 0x10d424184d681a3 0x8a406888a88707) (w 0x1ce424083be81a3 0x5d433888430586 0xd0c0d88d2d0fce 0x135a228c11b0692))) (q (q (w 0xb2c33983bd0f4e 0x308c228806119d2 0xd0c1a48d0901a2 0x17941a083910452) (w 0xec2f4875701a6 0x246a068c085010e 0x34dc6508cd91a9a 0xc7418f819088a3)) (q (w 0x148c320860105da 0x1c3f587d91042 0xd0467984510232 0xd54419884a8323) (w 0xc6c32e82ff0542 0x33a416586710ce6 0x2da0c8c19100c2 0x1fa42bb813d0132)))) (q (q (q (w 0xa84418883710ae 0x6467486710cba 0xb2c0ba80c910ba 0xe440c88063068a) (w 0x18040ed864a8133 0x18c030864110a6 0xc7c0ec419182e6 0x11440658191063a)) (q (w 0x1840318cf310ba 0x342404c817302de 0x2661a083911a9e 0xb0c39c8d530c81) (w 0x34b43ec81750ce2 0x63a0c8c11b0362 0xd5420d8849100a 0x1cc417f87a71a46))) (q (q (w 0x19cc18d83bb077a 0x18467482cb0ce2 0x64608d81210322 0x34dc4cd86311965) (w 0x18c0edc2cb0526 0x308c08b81210322 0x177c2f283911a12 0x2b5440641918bd2)) (q (w 0x5a40ed42c38d9e 0x1bc42854169822e 0x227c14882930136 0x211c1e188570ffe) (w 0xd54440837f1092 0x5a46a88c7b1a46 0x89c32286430586 0x34404c81910422)))))) (q (q (q (q (q (w 0x177c2f480d30076 0x1d5c04280870bca 0x21636e82868077 0x264a043c05d1679) (w 0x6c165403b8076 0x26e03087e68133 0x129a068c2ff19ed 0x77a069c5ff03ae)) (q (w 0x9a433484a70232 0x34c325855119f2 0x1f8c41d887310ce 0x136420787571416) (w 0x18c45c040d389b6 0x44468341698ed6 0x97c69b8169125a 0x123c24683230592))) (q (q (w 0xaf40b2811701a6 0x136426d842f099a 0x1e9426d84451152 0x17942ef85e90f4e) (w 0x342445640d389b6 0x20d413183050592 0x5a6433886b1076 0x221c3698cb90cd1)) (q (w 0x22f422a85e10bce 0x1f8c421885b10e6 0x136c2078169094e 0x20e443e416989b2) (w 0x64665d8cf90542 0xc141648ce11a12 0x136c3ab816904c6 0x9a403082ce82d3)))) (q (q (q (w 0x11540718ca683b7 0x1f8c421885b0fce 0xb24670819083bf 0x335c0ef8263060a) (w 0x1364207875702d2 0x192a0b4c1db09b6 0x192a0c8c5c703c2 0x17bc28e85310c26)) (q (w 0x227444c88a70322 0x115442d886110c6 0x266c3c981b683bf 0x6d40d981a91332) (w 0xc8c166806303be 0xe44174848f091a 0x5a426d84d9081e 0xf0a069c39101a6))) (q (q (w 0xe0408d81698582 0x210c43987e719f2 0x1e9c22281db0fc6 0x64433541a98bca) (w 0xef443a816f112a 0xb243398ce119f2 0x21c0ed8263060a 0x6443ef81de8323)) (q (w 0x122c24480630352 0x34c0438c8b090e 0x136420787570722 0x246a069c03b09b6) (w 0x97c1d841919982 0xa2c0b782c901c2 0xe1442783cf022e 0x180c4e341a987b2))))) (q (q (q (q (w 0x11fc2598d371a66 0x6443b981a91942 0x213a0c8c5e919e6 0x1e5445d41a98ee6) (w 0x6a44b741b58dba 0x3840b741b792fe 0x6dc08b88a883bf 0x2f5a174c47f036f)) (q (w 0x25fc0db84af1642 0x24cc25a81b6863f 0x1e5c17b87c90c06 0x1eec3db86dd0f0a) (w 0x25b44bd87e508d2 0xec0c882e9063e 0x17a468c419181a6 0x222c6478668836f))) (q (q (w 0xba64cc8a111336 0x2bfc17484691331 0x179c661897f010e 0x76c0db8d190bc2) (w 0x34e069803b0322 0x16920c8c2330345 0x34a0d1c5950222 0xdcc20c40d39a36)) (q (w 0x6de4cc88ed126e 0xf5a174c47f0f91 0x1542e2431f82b6 0x25bc3b9838507ae) (w 0x136423f800f0fbe 0x44c07f816f022e 0x19242f88a5701c2 0xec68c897f0b2a)))) (q (q (q (w 0x35044be434581a6 0x215c3ee85f50236 0x3840b781170be2 0x18c2bd889514ae) (w 0x1934324854d00ba 0x1d5c3fd881b06ab 0x19ca1ddc64d03b6 0x14b40da441984be)) (q (w 0xd541b987bb0f6e 0x6945da8999001e 0x3fc02c864d0aea 0x5d20daca570226) (w 0xeec0da845199d6 0x6d60ed859517ae 0x45c29a8d3506a9 0x295c070816f0376))) (q (q (w 0x19242f8864d03b6 0x165422881b5085e 0xd14069803b1a32 0x17fc3e4403b9a36) (w 0x6d624684d881a7 0xf0a0ddc78f0f8d 0x1bf456343458242 0xeee36e8a3086ab)) (q (w 0xd8417b445188e6 0x2a42c080c088ab 0x142e3748b1688af 0x160437c850d0ae5) (w 0x264a29ac62f0152 0xda4277403b8076 0x154625c82331872 0x184e44388c50da1))))))) (q (q (q (q (q (q (w 0x234c37946418a66 0x23436e83168c8b 0x263c46e803a8cd7 0x173621a85cc8077) (w 0x19ce1a183491085 0x1a8a378c48f09b1 0x30e23d1c6fb0562 0x1db42598d2906d2)) (q (w 0x1f7e3a885a08f4b 0x1362253c86b094d 0x1d1c3eb47e5890e 0xee01d89968ff7) (w 0xf023ffcc891415 0x12b461c48019582 0xd7c2568c20900b 0x444698480d86d2))) (q (q (w 0x2344379481188ce 0x20861bf83c09037 0x20be1b9823d09dd 0x141a41ac6e90f89) (w 0x1be4295484b910a 0x21464418842909f 0x168242ac3df148d 0x1e5c3da485f81fe)) (q (w 0x21d614983c490c7 0x26fa43cc48b138d 0x1f2244ec9430c06 0x1b743da489f8f0a) (w 0x228e17b8acd1143 0x16fc2dd805302bd 0x1f343a386a09153 0x230e2638c38915b)))) (q (q (q (w 0x222a3f2c3430fc9 0x266a50bc5ff0bea 0x24da560cc690c62 0x1dea56fc99b0c62) (w 0x1aec6264b178d76 0x19746624b1f932a 0x16ec2808b1f0d62 0x25bc2ca89930eca)) (q (w 0x48443a4b3d90aa 0x2b0456f8b1f16f3 0xa4c5984ac192de 0x2b0424585f1163e) (w 0x25fc42a896f167a 0x56c51148558076 0x2e7419d8b209583 0x2c7e11e8bdd17b6))) (q (q (w 0x291a598c5790c99 0xee01d885507e2 0xbda42ac5e90c91 0x12b259ec36906be) (w 0x1d2c1d84bb388a2 0x45c28085c497af 0x24dc58f88ec97b7 0x308e1b080c09843)) (q (w 0xada400c48b1001 0x31ee35386a1066e 0x2f3263bcc77075d 0x16740074bcd885e) (w 0x323e3c387c4991b 0x73a577c6fd15dd 0x1bfc3e74c91811e 0x329e36d89fa9947))))) (q (q (q (q (w 0x32ce1b080a70181 0x32de37f84c70f9d 0xeba5f2c4c117c9 0x263a65cc1111646) (w 0x28405d403b8076 0x33463b0877a9987 0xeb2669c1211271 0x1d143da8c77010a)) (q (w 0xd1c0da40858e7e 0x336642084d899af 0x484674c4890781 0x33ce2a184fe99d7) (w 0x141a671cce30c95 0x1641704cf58086 0x121c14c83be99ef 0x31fc14d83c299f3))) (q (q (w 0x3406421883f0fce 0x34162a7854b0d25 0x1c40074ce399c6 0xd3426d4d0980d6) (w 0x343e15183ce9a1b 0x9ba68ac6270b75 0x1ccc3d6426f8606 0x346622087aa9a2f)) (q (w 0x1a6c68dc5690a31 0x347e45e86d08d37 0x3040618023012d 0x25e24584d68047) (w 0x1f22694c76d1681 0x13241e84d2b8be2 0x34c636a87b29a5b 0x11746148b3d18dd)))) (q (q (q (w 0x1dc46024d3397c6 0x1da437b880c980b 0x34ee02485189a6f 0x34f62df85c10c36) (w 0x1ca25fbc04717ed 0x945a54d3f8dae 0x13ac3888a309a83 0x1c465a086ff1852)) (q (w 0xf326a2c60316fd 0x1bc0c54d47855e 0x3536034800e9a93 0x2a260a78a890b81) (w 0x16fc6a7c5670a31 0x12b42764d578b82 0x19e41434d599886 0x1140c54d618062))) (q (q (w 0x2c9c1434d63830a 0x35a604680c49acf 0x35ae36c82810cfd 0x35b610b85fd0c95) (w 0x1df26b7c6610cfd 0xcec608477d8d82 0x35c60ab800e9823 0x16542e04d7382a2)) (q (w 0x1d9c61387e09aeb 0x2ecc38847e1870a 0x1c146168bec984f 0x14415c4d778562) (w 0x35ee2378a109af3 0x13ca2abc5570ab9 0x167a2aec24906ce 0x2c9c6b04d7d8b2a)))))) (q (q (q (q (q (w 0x2fa612a8be89aff 0x71a6c0c15d1ae9 0x19220f5c1eb03e2 0x136a0f8c5df0be6) (w 0xca2068c44501a2 0xbc2d0432987da 0x8743264d838b3e 0x361e075816e9b0b)) (q (w 0x8a40b74d89843a 0x363637f87d29b17 0x363e3e9833d0401 0x8026c8c5890ca9) (w 0x1bdc3e64d938162 0x1bc0c14d958ed2 0x27fe2ca89fe9b2f 0x1f4a6cbc1011b2d))) (q (q (w 0x366e37e8d998c42 0x1eea6cec76f0b81 0xdbc54e4d9f88de 0x368e23787b69b43) (w 0x364a6d2c67b0b49 0x18943e94d938c46 0x1bf431987d29b4f 0x36ae3c98cb69b53)) (q (w 0x36b62df85670b81 0x33726d7c7650b7d 0x1d40c04db186f2 0x18b46d74db3846e) (w 0x36de1a784d89b6b 0x36c23b1c763162d 0x14c2df4b17893a 0x143c2de4db98b76)))) (q (q (q (w 0x1d942ca8db89b77 0x36fe0ac85c49b7b 0x17026e0c6d50cfd 0x8d43294dc380a2) (w 0x1b5436d84fe9b8b 0x37262fd88789b8f 0x169a5afc37916bd 0xe726e5c39d01c2)) (q (w 0xfe41724dcd81c2 0x143c2e24dcf80da 0x374608285a08a1f 0x12ac2744dd38b2a) (w 0x375e2ba86469bab 0x1eda6ecc2110c91 0x1d246dc4ddb8e92 0x86c26b4ddd8e7e))) (q (q (w 0x378610784d69bbf 0xdbc3944de38912 0x379e2cc85a09bcb 0x37a616f833309e1) (w 0x36ea431c6d510c5 0xdb42794dbb829a 0x37b624584d49bd7 0x37be30b87990bb9)) (q (w 0x37c62b085630fa5 0x3a6f9c5971bdd 0x1d243d94df59b72 0x14fc2a08df78b3e) (w 0x37e624583c08a83 0x166c6dc4dfb86f2 0x161c04780c49bfb 0x380638087209bff))))) (q (q (q (q (w 0x2ab2701c22309ad 0x17f43244aad8212 0x381e28c85ba9c0b 0xf5a704c10b14ad) (w 0x166c2df4e0b88fe 0x383e21f84d69c1b 0x34c2708c77307ad 0xc9c37a4e138f26)) (q (w 0x385e25983cc9c2b 0xec270cc2ab07a5 0x1245444e1b8216 0x18ea544c773008e) (w 0xddc1ce4e1d8a4e 0x38861048c569c3f 0xec2681c10b1a05 0x3dc1d84e23870a))) (q (q (w 0x18841aa4e2584f6 0xa8641982a086ab 0x389e3b684c507ad 0x388a714c3db075d) (w 0x135a715c3db04f6 0x15f45774e2d8882 0x27c41e14aef8a4a 0x2c8c25f8c869c5f)) (q (w 0xd84643c2f715e6 0x144c6464e3186d6 0x32363b785bd0b7e 0x38ce13d83870759) (w 0x1c8251dc3571475 0x1eec56e86fb06b6 0xa9c1ad82e49c6b 0x38e63b883ce9c6f)))) (q (q (q (w 0x145a71dc7690d41 0x38f635186a50ede 0x38fe29d85c70a45 0x390637b87690d51) (w 0x390e24a849b1415 0x2472722c0310509 0xc9c14e4e4788ea 0xec2724c6930d2e)) (q (w 0x392e1c283df0222 0x3936115821711c5 0x68255dc2291575 0x29dc6944425884a) (w 0x4a44f883c09a53 0xc5420e82f69c9f 0xe3a728c7b70f66 0x361a1d1c0d90746))) (q (q (w 0x277c1ce4e53840a 0x1dac2cd8d1493bf 0x7ee21281fa9a2b 0x1eb2212c7871541) (w 0x1b943414aa18896 0x4dc66682708dcb 0x210c41f87e71052 0xe6c18187b09cab)) (q (w 0x10c2db4e578896 0x142272cc1370786 0x17ec54a4e5b8a96 0x124454a4e5d8916) (w 0x12bc6874e5f8c1a 0x31760898c5c9cc3 0x398e223820909ad 0x397a297cad30a5d)))))))) (q (q (q (q (q (q (q (w 0x36c0b04ad38246 0x17c42da41618552 0x2f0e1588bc29ccb 0x23325c0c61d1701) (w 0x28ac2da4e679102 0x39a603181749457 0x13b2735c7510761 0x1da45a04e6d8472)) (q (w 0x13fa738c6f71cdf 0xfdc5234e738012 0x1ba42f887d29ceb 0x1f5c3a485c49cef) (w 0x39ee3a485be9cf3 0x1dfa73ec25309e1 0x17ec3e24e7f87ee 0x1da43e84e818f0e))) (q (q (w 0x1a942af8e3c9d07 0xfb422c8e329d0b 0x3a2610c81749d0f 0x310c59084ad1791) (w 0x12cc5484d599ab2 0x3a2e1088e049523 0x1e02746c38b079d 0x29fa3c0c76707d2)) (q (w 0x10bc2754a7f885e 0x3a463a485a49d1f 0x39b2749c0e11719 0x376c2d04e6d87f2) (w 0x3a562b086589bb7 0x192274bc5310bdd 0x2b5a74cc5fb0452 0x3a6e334854b0e66)))) (q (q (q (w 0x2faa5e1c7711785 0x15d43254e9d8716 0x16e45ea8a2a9d3f 0xf341e781170e9e) (w 0x1eea750c5fb0ee2 0x160c3944ea38dba 0x11fc5334ea58db6 0x3aa61288d909d4f)) (q (w 0x36ba3f0c3df0fc1 0xf6c62f4daf8b2a 0x307e3578c1e98bf 0x128a755c6af1835) (w 0xdcc2e844a38d5e 0x2f963b88be48ba3 0x1f426dac5951b69 0x1dcc6c04ead8ec2))) (q (q (w 0x38de35e8e369b03 0x2352712c3f31c49 0x1e4c62748d58ebe 0x32ee3578cba989f) (w 0x109266bc21319ad 0xf6460344258eba 0x1cb63968d16980f 0x35da68bc3571bd1)) (q (w 0x1d7c45f4d778ee2 0x31d639f8c74917f 0x38d2161c2fb0585 0x2403f4de98d7a) (w 0x14a431e407d80fa 0x1d04354407f8c72 0xe2471246398d4a 0x1a963588c828c7b))))) (q (q (q (q (w 0x2a8a354c59910bd 0x130c6bb485f8eb2 0xb0e3ad82c29907 0x35de35986b51361) (w 0x357a712c2671479 0x1d7c3384e3584ea 0x3322757c65d04ce 0x1d246d24cc981d2)) (q (w 0x36963db87bb0696 0x3ac608889f314c5 0x2412759cbf11299 0x1abc7574eb5976a) (w 0x3ae63ac839c9d6f 0x103c06486671595 0xb241cf839b063a 0xa4c1bc8adb0786))) (q (q (w 0xb2417e839a9d77 0x3aee14983791d76 0xde475d8013073d 0x5c29c84f69d77) (w 0x3aee75d82ca9d7b 0x197414986b10ebe 0x21dc27b4ebf84ce 0x9b41cf4ec19116)) (q (w 0xa5402e82ca9d87 0x3b1e44d88c49d8b 0x2922764c5430f75 0x35fc70d4ecb87be) (w 0x1dfc3a1874517f6 0x16da5fdc3f70216 0x1e026bfc591023a 0x1db469c4ecd8d8e)))) (q (q (q (w 0x103c20883be9a73 0xc7458d86949d9f 0x1b40074b1b8642 0x3b4e09481709da3) (w 0x1d4a76ac7931d05 0x1eea76bc7930eda 0x30e276cc6dd08e6 0x2b1c37f83151ca2)) (q (w 0x1ecc36d852b0c2e 0x3b6e3c983551422 0x16d276ec0370539 0x1ad44ab4edf823a) (w 0x4bc1c083c29dc3 0x35260838d489dc7 0x386a772c1291c5d 0x62a6b3c10b1ace))) (q (q (w 0x1d446c14ee784a6 0x13c2774c3ef18ba 0x17a45f34eeb9476 0x180c2fe89a69ddb) (w 0x24e42fd89449ddf 0x1c143eb4eef9dde 0x183424e8a949de3 0xb7277ac1351de7)) (q (w 0x1f7c1d74ef7854a 0x3ba46e7800e9df3 0x139c16a818a9b9f 0x3bec3548dce9df7) (w 0x3a6e7c10b07de 0x3bdc17b4efb8d52 0xe24007806d1476 0xed41d8846508b2)))))) (q (q (q (q (q (w 0x3bde77483ef0216 0x61c0288ee91df5 0xfbc0858ef705a6 0xfbc0858ef885a7) (w 0x17c43e88eee9dfb 0x263a77fc7490e86 0x284c2c68eff0b6a 0x137411c8991029a)) (q (w 0xb640c381170316 0x3bdc1698efd1b9e 0x3ba477d83ef0216 0x238c110891485a7) (w 0x82c10a88e085b3 0x3a5432942d985b2 0x3a562c186549b9f 0x38a22e7c5cf1119))) (q (q (w 0x894686488d870a 0xefc01f813a9c53 0x54c6464ee98782 0x1f12646c00b0c3e) (w 0x28aa77bc78d0c0a 0x16d277dc1230c1a 0x1f1a303c1230c0e 0x22142844efd93d2)) (q (w 0x18143058a0a9dff 0x16142bf852a9e03 0x3c0e3a685a48b0b 0x3c16091820f02e5) (w 0x3c1e32585310c91 0x15ea6f0c4911bc1 0x215c5058895069a 0x22566e9892690af)))) (q (q (q (w 0x3c263f38837053d 0x3c2e4ba86af12ed 0x3a5c786c8591155 0x124410b84d69e1f) (w 0x32406581dc9e23 0x3c4e783885683bb 0xf4a3c0c6bf0f01 0x1ae43514f1593ba)) (q (w 0xbda78bc6610556 0x1d2c3cb83d30546 0x1f643f74f198e7e 0x20aa78dc0670fdf) (w 0xa7278ec2710fce 0x19ca78fc83f1066 0x3c8626b84db0902 0x2eea791c22310a9))) (q (q (w 0x9242774bbb976e 0xf0c39c86949e4b 0xa6424d8ada9e4f 0x1dcc0aa85be9e53) (w 0x99c1cf4f2b8b3a 0x3cbe5228b409e5b 0x3cc6172802505bd 0x1962799c74b0f65)) (q (w 0x2c5431c4f3584a6 0x30561ee8c149e6f 0x17b269ac14f1a69 0x3c7279cc853114a) (w 0x3c761cd839d0036 0x1cd43c3839d12d5 0x1f7451a4f3b8f5a 0xbc417a8478946b))))) (q (q (q (q (w 0x3cfe1ed8b109e7b 0x3d062fc85f31115 0x2b927a1c3210de5 0x3d161e68c510546) (w 0x41e08383dd181d 0x38627a3ca770fad 0xf6c62e4e198ee2 0xde409483c09e93)) (q (w 0x183409185b49e97 0x3c5e3b88f169e9b 0x28f27a7c0490a2d 0x1adc3514f5181c2) (w 0x36fe2898dbe9ea7 0x62a7aac14f07a5 0x2b6a7abc18901aa 0x8340ba4f598526))) (q (q (w 0x18245df4f5b9d6a 0x5ca7aec7c7138e 0x16547034f5f841a 0xf427b0c7651b7a) (w 0xf126bcc3cf1af2 0x4247734f638f86 0x3d9e084818a9ecb 0x1f3a7b4c2550cb1)) (q (w 0x140431c4f6b8ed2 0x3bfe3f58efe9edb 0x2cda7b7c7870f51 0x1aac59bc3d70a02) (w 0x1cec59a4f718ee2 0x391433e4f738786 0x164439e4e458cfe 0x3dde070885e9eeb)))) (q (q (q (w 0x61a7bcc12f0b69 0x6227bdc14301f2 0x83c5614f7d829e 0xe141ee8d669eff) (w 0x3e0659783be9acf 0x32ae0948cab1669 0xf327c1c5951b05 0xf127c2c3e7028e)) (q (w 0xc143374f878b62 0xa4c5714f898602 0x350c5584f8b8d62 0x45c1eb4f8d8526) (w 0x1fbc0324f8f88fe 0x141409b8bc080cb 0x2f0611484d88fdf 0x60a7c8c7450759))) (q (q (w 0x3e0269dc5c11a76 0xa4c2458f8d1f0e 0x370e02a8dc29f0f 0x1eaa7c9c0550a31) (w 0x177c5df4f958f0e 0x3e6612f83989f2f 0x6127cdc4ff0b3d 0x1a40c44f9d820a)) (q (w 0x99c3af839a9f3f 0x3e8e02785189f43 0x3b47d2c0e51a01 0x3ea663f883e9f4f) (w 0x19b27d5c02d0509 0x2b22137c67104de 0xdec1cd4fad81ca 0x17fc37587c49f5f))))))) (q (q (q (q (q (q (w 0x3ece25187e69f63 0x16641c6815116e1 0xa542828c1e96e3 0x3ed624281ba852b) (w 0x5d27dbc3271089 0xa4457f4fb98136 0x171c3d44fbb907e 0x49c3f54fbd8f12)) (q (w 0x18457f4fbf823a 0x1e2c21c87aa9f83 0x3f1602985169f87 0x2cca7e3c2291c59) (w 0xf842784b338bd2 0xe401b8f729f93 0x20ec4184fcb8252 0x3f3e23f84d69f9b))) (q (q (w 0x210a7e6cfcd053d 0x3f227e8c48f090a 0x10bc7bb4fc98962 0x3f4e14583c49eef) (w 0x31527eac02b039d 0x1cc434a4fd7869e 0x3f6e2a78a0a9fb3 0x17f409a89f114b9)) (q (w 0x3f7e2f98a0a9fbb 0x148a598c5e51661 0x4dc57f4fe18be6 0x1fbe14d87ee9fc7) (w 0x3f96191832b0d29 0xe6a7f3c109030d 0x3fa626a8adb057e 0x282a64ccc991dd1)))) (q (q (q (w 0x3aea774ccd70aee 0x3e7275dc2670cba 0xe345b74f9d848a 0x3fb61158db69fd7) (w 0x3fbe02e812702e1 0x142401c80430599 0x3fce2218fd09fe3 0x1faa7fac6251a71)) (q (w 0x14142db4ff7826e 0x3b6a7fccfbf0fd6 0x155437a4edb8eda 0x172c39e4ffb983e) (w 0x3ffe2aa8c8e9ffb 0x3642800c60b0b66 0x131473850038c4a 0x401e36787aaa00b))) (q (q (w 0x2632723c4691c8d 0x260c4b689351fea 0x402e02182caa013 0x3b52806c46918f9) (w 0x1a3439e4ed58972 0x8cc126893aa01f 0x404e347873ca023 0xf1228fc51f12f5)) (q (w 0x25aa80acefd0d22 0xe62511c9311446 0x114a80bc267087e 0x406617e8caf995e) (w 0x15462a8846b1871 0x406e21e826b0731 0x24da803c445200d 0x29ca61fc96f187e))))) (q (q (q (q (w 0x385a539c10307ba 0xa8441f4e1787c6 0x407620a873c8543 0x407e1f184b307a1) (w 0xf42810c2b50d4d 0x408e39f878505d2 0x409625484af05ed 0x1b2c20c502787a2)) (q (w 0x2621a5c7bb0696 0x6c16740998026 0x10f41cc44198026 0x1e3c66a502984c2) (w 0x40ae3c6852299ab 0x99c1bc826113b5 0x40be0508056a05b 0x40c63c7840f0f91))) (q (q (w 0x1adc37b86611c75 0x407e3b6901ea067 0x25b281ac76d07ad 0x61281bc91b08de) (w 0x11bc4c1503987c6 0x10e47d7503b9246 0x120c246883e9f5f 0x40fe23784eea07b)) (q (w 0x25a2820c7350f51 0x410e4b589631c26 0x29042178f99188d 0x8ec48a50458daa) (w 0x402e01c900aa08f 0x16dc01f80350595 0x12cc533500ba016 0x34e449a50498eda)))) (q (q (q (w 0x11241cc504b92da 0x1bdc7b5504d84c2 0x198437b8f52a09f 0x12cc3e84f538ed2) (w 0xa4c34c50518eda 0x414e0a5800e8d33 0x25ac4ac904912b5 0x415e3a3867ca0ab)) (q (w 0x327282cc6b70cf9 0xa4c2844c9d825e 0x41663309058a0b7 0x256c4b58ed512c9) (w 0xdfc80e4ed59262 0x41760648a34a03b 0x417e12282531245 0x210a830c1570799))) (q (q (w 0x41544b45063890e 0x2f7e37d8bde92d3 0x3f2282ac2b106c2 0x1ba4393506586de) (w 0x119c1268328a0cf 0x41ae12a8d90a0d3 0x3092836c3791cb1 0x12b2837c36f1886)) (q (w 0x90448a507188ca 0x12b2808d0111246 0x41ce27684f306c6 0x3d1283ac6d90cfd) (w 0x13a283bc147098a 0x28ea83cc4ab1476 0xed41d788b9070e 0x117451d48b988d2)))))) (q (q (q (q (q (w 0x8e4529907320f7 0x156a83ec3f91262 0x12b47754bb39766 0x41ce839846d08ba) (w 0x20725d9c4691765 0x11a4194481d8472 0x13b42548a3aa0ff 0x28ec637508189e6)) (q (w 0x31be840845d1852 0x3632841ccb71891 0x421e5669085898e 0x11448418745075e) (w 0x304c44650838f26 0x2bc0fd8200a113 0x290c3eb40af828a 0x5820fdc74b070e))) (q (q (w 0xe2c21683cf03c6 0x5863b68f4505ee 0x1ec20f1c6671c91 0x1cd41cd4a438882) (w 0x10c421e8842a117 0x423e84587aca11b 0x363a848c65d0ce1 0x131c7784d8f898e)) (q (w 0x1ba43e94ef18ed2 0x29f48238922a127 0x8bc11b88e094fb 0x245412188e2a08f) (w 0x421c5085047a08e 0x425621a84d6a10f 0x2ea687ca771a1d 0x73c0f78add06b2)))) (q (q (q (w 0x2ea84bc08b038e 0x16c0b95099814e 0x296e0a58a5aa137 0x42761ad836505ed) (w 0xbda729c1231ca5 0x73c0e4808d032e 0x93449a509f95ba 0x209413850a1846a)) (q (w 0x42961208932a147 0x429e091820502dd 0xbda854c27b1e7d 0x3f2225dc4c10976) (w 0xd8c0b04fc9a0f6 0x58625984eb06ae 0x299c5a0856d0c6d 0x3d1653b8f44a0f7))) (q (q (w 0x42ae31586330a55 0x42be65390ada10e 0x42c621e826b0735 0x2382859c38d1c31) (w 0x1c8285ac24704a2 0x42de35e86f706ca 0x298285cc3851c31 0xa7a85dce190e9e)) (q (w 0x3b8c64e90bd8646 0x4306365866ea17f 0x72483cc19720f1 0x42968528972a187) (w 0xf32862c151001d 0x2b3415184c11ae6 0x418262fcc5f111a 0x3f2484050c78552))))) (q (q (q (q (w 0x11a45f08a509f93 0x35c21682f697c3 0x431c1e6800f0546 0x31dc13a84bb1e32) (w 0x35e62f83851e7e 0x11cc56684bb14e9 0x9047e440d781ae 0x1b40a281809e33)) (q (w 0x43261b184aa9f93 0x3092736ce6d09e6 0x432e236845d1476 0x4336152806d05b9) (w 0xb7417286c30511 0x43463b88c14a19f 0x14aa869c4c114e9 0x1c3c31c50d58c46))) (q (q (w 0x4366181839aa1af 0x436e3e38f4309a9 0x437625d8b0305ed 0x42ea86fccfd09a9) (w 0x1b5482b50bb8d7a 0x247a82bcd310d86 0x36864bf89991b42 0x2eda870cb3d09dd)) (q (w 0x2f2e8408bcb06ae 0x438e0a3823b0309 0xe14593902715c1 0x337e1828cdea1cb) (w 0x398459050e78656 0x3d3c1724e61870a 0x43ae13b89d8a1d3 0x430a7e2c6f91f89)))) (q (q (q (w 0x1a8a516c467145a 0x4a40b750c38df6 0x43be3118bd0a1db 0x14aa878c7010e49) (w 0x17c484250f38c56 0x43de37182f6a1eb 0x38cc5ff89d905ed 0xb8c173832f159a)) (q (w 0x2ffe363878293b3 0xed2719c0731da1 0x2762081c1031646 0x89447649d984f6) (w 0x43e639a87c69da3 0xebc1da8387146d 0x43ee28185b8946f 0x3ab287ec0090511))) (q (q (w 0x11bc4ad4ead8972 0xc9c3e350ff9232 0x1c2638487d6a203 0x3122881c0371e11) (w 0x9345e548c39186 0x1b0c71989d89893 0x4274874463d8c7a 0x42ec1c589dd0ad2)) (q (w 0x437a4ecc2ab1c32 0x1ba431c4e33891e 0x43a630590faa1bf 0x3a882cfbf0a45) (w 0x8ac2bd5107832a 0x442e01b8696a213 0x339a886c32f0575 0x3d2c673c3c30646)))))))))) (q (q (q (q (q (q (w 0x14f629e86d0a21f 0x14aa581c4bf1605 0x2bfc81e51118afa 0x445626083d6a227) (w 0x312288bc5830cb1 0xffc5ff4c4987c2 0x446e107816ea233 0x71a6e2c6251b89)) (q (w 0x2edc279511d8332 0x140c564511f848a 0xa6c5654ac98a0a 0x437e28090dea243) (w 0xe741cf843d04e1 0x44963f38fd0a247 0x1aaa1a3c34709b1 0x120483151278a2e))) (q (q (w 0x1c142638b40a0c7 0x12ac77551298ed2 0x8e4736846d08ba 0x3bae56e8a109cdb) (w 0x3efa895c3570619 0x17c5a8512d80be 0x44c686182f6a25f 0x12ec1eb874f0716)) (q (w 0x160c29551338ee2 0x32ba89bc57d226b 0x44ee20791398602 0xf84637879302c1) (w 0x280c080909682c3 0x48c88d509780ea 0x44f656e87b6a237 0x432c27990c909d9)))) (q (q (q (w 0x99481650c98482 0x432e198830ca05b 0x145a5c7c567171d 0x99c337513f809e) (w 0x15b453351418cba 0x2c128a1c7930f9e 0x89c7344b05844e 0xfc42348084a28b)) (q (w 0x451e82689e2810b 0x29fe1cc8a7f117d 0x45263da83b909d5 0xaac172817913b1) (w 0x45361c58e38a297 0x26da8a7ca3b05c9 0x1c147374ee19dc2 0x38d48128e389cdf))) (q (q (w 0x45461f683850556 0x30a423684ad1cdd 0x3c661f08f189cdf 0x438271ace352049) (w 0x11403b50e18956 0x13ba8aacf3122a7 0x48c852512ba256 0x80c67651578252)) (q (w 0x456e1f084eaa2b3 0x30a28aec319228d 0x218c59e515f8df6 0x1c843ca884e90c7) (w 0xc3c1848ec917ea 0x198433f8e450cfa 0x26144c383098daa 0x1ab415e86b50d66))))) (q (q (q (q (w 0x107c20e8e38909f 0x1b7485b5161a13a 0x1e8c53287baa16f 0x458e3db87470f2e) (w 0x1c828b2c4bf05ed 0x2e928b3c6dd0616 0x55c28b516986c2 0xac487786392266)) (q (w 0x3c528b5cadd046a 0xcbc3904f158ee2 0x45be74e82f6a2db 0x34a28b8c6db0a55) (w 0x2b7423b91738dfe 0x31ce3588c72a2eb 0x34a28b6c33722d9 0xa2c86f51778e1a))) (q (q (w 0x45de36e9176a2f3 0xbda50fc4bf143d 0x45ee3a387970f46 0x2b7423b86fb22d5) (w 0x45f625d8200a2d7 0x35ba8bfc1470305 0xfac3bf4d6f8d6e 0x1c1456e43eb8ece)) (q (w 0x1c1469451819a52 0x460e311864e8e0b 0x192a8c2c4bb1161 0x1f9c84651878aee) (w 0x43de3cb90f6a313 0x1ee437184bb22dd 0x28fe51f839aa2df 0x1eea8c5c05d02e5)))) (q (q (q (w 0x43de56e87b721ee 0x29528c6c41d08f1 0xac488a518f8f0a 0x46461878682a22b) (w 0x151a8c9c2430301 0x9841cd5195811e 0x44563b89114a32f 0x2c4056833d224d)) (q (w 0x32d60158cb4867b 0x41a7a4c3851e91 0xf9c52d4107870a 0x42e61ed90b894b7) (w 0x3aba893c5371a5d 0x1d547b74eaf8d62 0x400e11f90029edf 0x22e25c5c2351715))) (q (q (w 0xfb45d948b987da 0x1e8e3b887a29767 0x2a823fcc2ff0ff1 0x163c3034aa18eba) (w 0x3b0e3af8ec28c0f 0x42c27a3c76d1e8d 0xfb473050b18ebe 0x41de1f390769cc3)) (q (w 0x2ba2840c3e12101 0xf845e55199849a 0x34663ae8d189797 0x39b2521c75d1485) (w 0xf846374e6d87f2 0x18f61f9863c98df 0x7ea72bc75d1cad 0x3405741fb8e8a)))))) (q (q (q (q (q (w 0x41be1f6906e815f 0x28b2844c3db2111 0xcd419e4a2d87da 0x466e3aa87ac867b) (w 0x408a58dc2991635 0x12e42a850238e96 0x41e611990788aa3 0x450285fc005217d)) (q (w 0x1af44ec51418d62 0x425e118909693b3 0x3be623a81111df1 0x1e0c33a8d8309fd) (w 0x1ecc3a1859f0a86 0x2a428cec77f0e7e 0xf6c62f4a9187c2 0x2be29480ae98bf))) (q (q (w 0x28b2837c24120dd 0x1d7c8a04a2d8466 0x45be56e916ea283 0x228a8cfc3df1515) (w 0x1e5c53244bf897e 0x2b748d0c7b70f76 0x46963ca852aa347 0x1d1c3cb90eb05ed)) (q (w 0x1d2c1eb51a7a2de 0x2b741dd51a98e7e 0xeee5818d8f05ee 0x4372581d0852345) (w 0x1bca604c4bb1812 0x18948434d8f9cce 0x44a425f8e709ccf 0x66c21650dd8f26)))) (q (q (q (w 0x46b610d816ea357 0xe7a8d7c19903f9 0xf8c69951b184ca 0x36ac5668a10a367) (w 0x2ee26d5c761126e 0x131c3844bb988c2 0xfbc5d147098c66 0x185c2954ba384a6)) (q (w 0x28de5668a36a36b 0x24f28dbc8dd1299 0x25528dcc92f0d6a 0x35de6bb89530d5e) (w 0x2b5c7c091790f95 0x46f624591bb8bf6 0xf428dfc73f2185 0x29da8e0c7410e9e))) (q (q (w 0x26ea85bce71216e 0x25928e1c9b70d5e 0x3d128e2c9630d5e 0x11fc3e551c787ce) (w 0x18e43a786e907ae 0x16d428081170d4e 0x47262fd877115ae 0x16ca8e5c6d51bd1)) (q (w 0x45d449351cd8d12 0x437449951cf9376 0x2b3465682f6a3a3 0x474e3578994995b) (w 0x3d3c79b51d59326 0x38de17a86fb1c6e 0x3bfa8ebc7470f6d 0x1dec4cb51d98c16))))) (q (q (q (q (w 0x47768b59162a3b7 0x23c449190552345 0x99c53f50559276 0x477e1be839e94ff) (w 0x2dba8f0c11d02dd 0x49c0b74b6f8b32 0xe6413689dea3c7 0x16ca8f2c75f2036)) (q (w 0x220c4438e5b0b92 0x479e09385b49cb7 0x396e4438e5b0b92 0x265a8f4cfd109ad) (w 0x1adc18451eb8ec6 0x15fe2bf86508613 0x3b52328c0fd1bcd 0x379e2f885fb0bfa))) (q (q (w 0x284276ac3e52339 0x1bec39351ed9cde 0x12c41b9903ea3df 0xb601685a6a07f) (w 0x47c6277835d0619 0xb1626d82c50731 0x266c8f9c5fb2045 0xb1421787b70f26)) (q (w 0x25740ba816f022e 0x123c508897ca3eb 0x10c4339908d09b2 0xb1408e87e7085e) (w 0x3fbc0ba816f00c2 0x27ea8fad1f512b2 0x1eca587c793161e 0x255c8f987b7062a)))) (q (q (w 0x24bc08b9185161e 0x47d44a4911b02de 0x47ac3bb84cd0816 0x3294738899aa3eb) (w 0x47c45d28c28a3ef 0x23b42588373047a 0x17ec3258575126e 0x45140ba805923ee)) (w 0x47de8f68944974b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(17,515044718053547161499015979150),(22,13154689157),(29,8412530502476195242009),(50,885524789128048197636),(62,92369178460297),(63,1144037465621446814),(66,76473745681688467896443048),(67,247720521641435143),(75,571992890830938144),(76,468396903785209861),(77,14942047361034562379782),(87,67103020661321796974485639),(104,4612208486566060204064),(105,572024229395554366),(107,76471347316702669368975510),(129,6789217066326187810969),(131,1031424932129742981),(176,631425892489710327135999434904),(180,2029367050631890780169),(181,4575283473772683313201),(200,65893578449967793822720146),(209,118210654806173),(212,7932969250889076744342),(216,1918587497101152796676),(218,292760367212527647),(219,7121289977151084544016),(221,69826370846779),(237,3837377657284981891077),(238,3468267126628559265811),(239,81915763957782),(240,184724061036560),(241,727940178971584252433408524311),(245,8227964015537009361036),(248,563003285842878496),(253,9408839381174900383916),(311,5922750837791199965689772211765252),(330,4464575992130506661895),(336,30829748465705265861550086),(353,563007134804353069),(354,19647258416739891621822473),(361,1008912431551160473),(364,711654512695975969),(372,105011884277854),(375,220455974060076),(388,1139537714687148200),(390,139100838830254),(399,74356870862035935812698271),(402,30239925592079),(404,869298094323605664),(414,74357461319992923332534415),(418,247725469846462489),(419,292768063793922065),(421,626454486070312257876531126340),(426,1148557009711014095),(435,106115355779217),(449,562985691508899871),(460,32988905898004),(464,10268876852),(465,837771247731761301),(476,1139541010806202527),(477,77078356052820995798704278),(486,855785096552431766),(490,1761301),(501,16711606425),(518,1139516820744863892),(521,14610114074992051601452),(523,108312969494662),(524,468400752277233669),(530,572025878662783005),(532,1108009767241474203),(552,140204712566957),(554,102266461061265),(555,7637744768021773295756),(593,544992186538844167),(595,120897230824728158263427102),(597,106115691282591),(598,140200686117036),(605,105015642783903),(607,77078356178938829271842975),(645,131404458352762),(647,74357129229057803783684231),(655,7121262967098327400502),(657,224306412503116),(663,3320778767723590623236),(666,1040449725315408017),(670,4021840609816753848364),(672,16980254925),(680,9408947485158948462749),(683,38387453479846891496267846),(685,869299194305118377),(686,7121289991448763277457),(703,1013431975841890449),(706,123709689569425),(713,1751949738842415122),(721,115458654150789),(734,122060220711062),(737,4279914870218672021529),(742,572025876515348512),(743,1801492083522560018),(744,1148524020469325969),(748,5152286701149998147341654684778638),(771,50033617788953),(777,4021840617514677665836),(794,9076816018191838306482),(796,1071984270166769830),(798,1139536611954204825),(800,4021840617514879008812),(802,1837529677708247086),(808,1286291),(811,123709488226464),(815,216060880781411),(819,468430992672219143),(820,572024229395554336),(821,76471494859125663271723153),(825,1819489987478298665),(844,4058752127206894788649),(845,131407277514886),(846,631424986496493030499767738546),(850,495452590638030889),(852,1482899),(882,8449626711987856973988),(888,571992890025566240),(898,9408979015303471423660),(900,9408965512752537133215),(904,9408979023550479843512),(911,1071984270032773325),(918,68725651431484),(945,2040039),(958,136905708314808),(960,136904701305001),(968,14905536733288342437946),(974,522463190534496276),(977,1044962122311065775),(978,1148539963723669685),(1001,140203706269886),(1002,8486322015906839584791),(1004,213856219611140),(1005,571987391796207641),(1006,216055242866692),(1007,1466516),(1008,1121500773102297223),(1009,213858904293420),(1010,292764215503298592),(1011,222652312633348),(1012,3318039),(1013,224851335888900),(1014,7748447747163028619411),(1015,468430991934283783),(1017,3252489),(1018,3318025),(1019,3350793),(1020,4575283464424686755886),(1021,9408947493957323702462),(1022,3285261),(1023,314465183056012789434441646124),(1024,572008834085085206),(1025,9408708775686396371120),(1026,1148553159809441964),(1027,3318031),(1028,3350799),(1030,1148553160883183793),(1031,3252501),(1032,106115154485405),(1033,3318037),(1036,833250047998459944),(1037,1819515279198765102),(1038,869283249036443676),(1040,34088820334614),(1041,3350817),(1043,3219749),(1044,3252517),(1046,3350821),(1047,869299194304913553),(1049,3252519),(1050,131400163344478),(1052,3350823),(1053,216057927548972),(1054,14646976032994075500562),(1055,217707194990636),(1056,468430992873758767),(1057,222105241501740),(1058,224854020571180),(1061,1837515932202229766),(1062,3285297),(1063,76471642451064060195110953),(1064,179774043832364),(1065,213861052039244),(1066,563003286043754525),(1067,222853690697250030531020988462),(1068,220458121805900),(1070,1918587496001439842308),(1071,544968543952085012),(1073,1139536612759666865),(1074,103908211408928),(1079,3350847),(1080,869295344739147911),(1082,463904850170945558),(1083,3252549),(1084,572025878461554743),(1085,3318085),(1088,3252551),(1089,3318087),(1091,222657145061452),(1092,1824007332880343058),(1093,217709342736460),(1094,846777347407683732),(1095,1837518131762454546),(1096,14757962780698666025018),(1098,1035946122063691804),(1099,9408708775685859303581),(1100,3285329),(1101,3318097),(1102,9372080983420290474079),(1103,137997232881726),(1104,139104999669933),(1105,1139548157161939118),(1107,3318109),(1108,609133602644441514852582883474),(1110,77078097870501145153880262),(1112,8523251547150365327510),(1113,192970331111500),(1115,2072795),(1116,9408978994412616229012),(1117,4422080338314117699579800034803847),(1119,3984965149811403989012),(1121,1148553159809269919),(1124,140204712927380),(1127,391848905400557599),(1130,3984965149812410720297),(1131,3837377668281373466665),(1132,140202833862860),(1133,1134992872366907445),(1134,125352446599209),(1141,1139548157496533024),(1203,1116976830227611700),(1204,67102024384000181699788852),(1221,140203236507838),(1248,292766964819157021),(1249,463924093772251215),(1250,689131017068421254),(1251,69827377741886),(1252,572025878461472799),(1253,69825297276990),(1254,108313439240333),(1255,436896997308620825),(1256,7121289988699581522068),(1257,3837386676579804168214),(1258,572025878662799391),(1259,7564052382712138514580),(1260,8523359633541422194838),(1261,21103522817663573781386730943262277636),(1262,1071984270166614182),(1263,287220224957064504800886964228),(1264,140203706269907),(1265,287220224957064504802296365062),(1266,837758051981418645),(1267,65892360838755939798630540),(1268,67624126308374),(1269,572008833413799961),(1270,1013432525530955935),(1271,123710025072799),(1272,51682885394454),(1273,2056340),(1274,16980476052),(1275,34088551882774),(1276,391847256133115935),(1277,17114833132),(1278,1148539965200285846),(1279,140202162249881),(1280,572025879938170940),(1281,87421443301508),(1282,373834506756661273),(1283,16980566252),(1284,8301863582922177691784),(1285,3320765255823988736044),(1286,7121271962204766388360),(1287,495453140528439366),(1288,17114833084),(1289,14094344345),(1290,16711614590),(1291,1783495277937418316),(1292,455608181404255965171851526174),(1293,140204712665269),(1294,6678405971103772573720),(1295,140200551743647),(1296,9408668240539762811030),(1297,455617249454896900188559278110),(1298,833250047998476328),(1299,833201119059836952),(1300,475424592241045343556480794678),(1301,572017632124526614),(1302,7121258456903845126292),(1303,833265441161150488),(1304,140204713017532),(1305,572024229194113079),(1306,16321605477540953080250372),(1307,9334881263145949929620),(1308,84122639171612),(1309,106115355779241),(1310,544965795038658580),(1311,52839165864339650265800111195896971294),(1312,16980418748),(1313,563009333223759925),(1314,1148557009240989885),(1315,16711868600),(1316,16711614647),(1317,103366442524819),(1318,99515802632324),(1319,9076626847213796114495),(1320,139104999710901),(1321,9408708773486836048025),(1322,16980590653),(1323,1761428),(1324,9408695262688423854230),(1325,855784545856987271),(1326,391848905400533023),(1327,8560329705973257527462),(1328,8560329705973257527465),(1329,139104999612573),(1330,139104127238318),(1331,1148557009710989502),(1332,833250047327371304),(1333,123614657439076978249580550),(1334,105015844151461),(1335,16980222140),(1336,140204712566941),(1337,1139511323186667673),(1338,7010591510958125162646),(1339,140200551833772),(1340,6641553030194527731764),(1341,725165861937872960),(1342,725163659088871452),(1343,9334520931187173957652),(1344,8301741982433502462088),(1345,85766269542453),(1346,1013428126947205270),(1347,69825498669118),(1348,7932928714642126086279),(1349,17114800312),(1350,9371806280889343991966),(1351,1144045712428294318),(1352,1148524020133863584),(1353,1139538263033618601),(1354,572008835561537558),(1355,7932928714643804045462),(1356,100615582834820),(1357,572010484829126688),(1358,9334921797191997825177),(1359,4279937388216808874004),(1360,563017029805056045),(1361,522450545815232532),(1362,10000318516),(1363,4612235521360111607837),(1364,10268876934),(1365,97317584117820),(1366,125908175495301),(1367,5829819681375976235038),(1368,571992890495352870),(1369,9260828538733800685597),(1370,86321931657350),(1371,6789122481387425824901),(1372,83023128215684),(1373,711652310518341665),(1374,201766424133708),(1375,4095636601008770613294),(1376,9408807852679108116639),(1377,571992890025443359),(1378,572010483352469535),(1379,1148557009711120606),(1380,31133160660864922755940356),(1381,2140029502323630850052),(1382,139100905971886),(1383,110621398467688930677891135),(1384,522450545815232548),(1385,572004985794191385),(1386,4538421519069932724260),(1387,572010484829143110),(1388,9224371956382669463709),(1389,34088551882790),(1390,139100905914525),(1391,122609975935006),(1392,628947895979257966596365402260),(1393,3837377660034230853670),(1394,100617327853740),(1395,571992890495377446),(1396,869295895434494109),(1397,8781695134059420057773),(1398,130857454665901),(1399,9408974512256620175567),(1400,16712007911),(1401,140204578291884),(1402,4685909891719534927897),(1403,8781695128552868380704),(1404,869299744127836317),(1405,869295894964723869),(1406,83015275585544),(1407,218254266122244),(1408,9298230997419579277484),(1409,1148557008099860637),(1410,436871705521209361),(1411,201764276387884),(1412,83015275585556),(1413,4612235521359776161861),(1414,74355948497810652302508182),(1415,17114833069),(1416,846777897297813668),(1417,571996610207115187458072174742),(1418,1040433780048076967),(1419,571987392802840601),(1420,6936818032816711508108),(1421,468430989786751023),(1422,127004800630824),(1423,869295895300268177),(1424,106115557138606),(1425,103915996954781),(1426,1148538315596882077),(1427,828761849185280148),(1428,71333560125763489279221905),(1429,7121298997547969544253),(1430,864776896871931929),(1431,69825297104947),(1432,563003284902903825),(1433,563003286043729945),(1434,391858252256043033),(1435,609126650398519927660924878935),(1436,9408947493956786569375),(1437,122602056810528),(1438,12953534641),(1439,391848905400434719),(1440,1148557009711120574),(1441,6715326459403781218327),(1442,38387896237737305700835372),(1443,30240126844950),(1444,391851654179504150),(1445,1044961022799282309),(1446,47833453846550),(1447,136904768413877),(1448,238708374114467845),(1449,58337681405931764137058461),(1450,6936696435076882399379),(1451,117661570228391),(1452,62870636653085369849487502),(1453,563013731270230067),(1454,4612208486565724725268),(1455,562982942461566996),(1456,391851654179504153),(1457,86867257270295),(1458,9076653869361651695667),(1459,7674624745369370738828),(1460,15369142405),(1461,139644487065687),(1462,1126035161940942995),(1463,6567757048903082606739),(1464,100615985537171),(1465,9408947493956987871391),(1466,7674552683927042113669),(1467,8080520668986331078804),(1468,3800308532600386084889),(1469,292764215905927199),(1470,127008492937366),(1471,563003286043746333),(1472,1148553160010948758),(1473,572024228724351007),(1474,292766963879641105),(1475,67626274054214),(1476,623979815286658158755778363540),(1477,1013428127618293917),(1478,1212485),(1479,123708951290016),(1480,14430011540),(1481,562985690770677785),(1482,4280131071041755045924),(1483,572004985123282975),(1484,130857454641328),(1485,4058752127208035762198),(1486,7121298997548305088657),(1487,9335174023510947725493),(1488,9408708775686396182673),(1489,76472970819338938034225305),(1490,2821358720592496093999735959492629015115800596),(1491,1144019871287582878),(1492,963857191877664901),(1493,6936754982421794029713),(1494,1108009218089869510),(1495,118210789040275),(1496,118209782145156),(1497,1148557006153883817),(1498,79167588868105),(1499,106115557081245),(1500,9335079424828760301736),(1501,8301904129064263073949),(1502,9076694401758298259591),(1503,38387490413869084560539692),(1504,436884902143983641),(1505,8781695141208258961583),(1506,6789217068524942598277),(1507,572025877991710751),(1508,869299194036609184),(1509,869295344739156125),(1510,139104999022653),(1511,869298094524858527),(1512,123709957988512),(1513,123709756727456),(1514,9076838540034976899143),(1515,1130504673687797908),(1516,16711999672),(1517,9076798001593969074199),(1518,869298094524850321),(1519,69822218383805565361184913),(1520,1139516820946329748),(1521,869298094525046944),(1522,8523224525002509770911),(1523,572025880273715260),(1524,9335065917328413089937),(1525,75564874335441879278280861),(1526,9408708773487305965734),(1527,6936818032816711508116),(1528,126451958226985),(1529,105014636109975),(1530,139105000005820),(1531,9076843046387410083975),(1532,9334921797192333394068),(1533,1121524412467970201),(1534,9408911461310067622054),(1535,16711614633),(1536,1022418282630906004),(1537,106115557138609),(1538,8523224525002509566087),(1539,106115154485408),(1540,549700692145356836058130727057),(1541,1148524020133961878),(1542,9298023808193663434908),(1543,8449437547608159715461),(1544,9076874545743393079471),(1545,9408978992213794414773),(1546,9076622342514455814294),(1547,76473819184913246393303190),(1548,130855843790957),(1549,495453140528439334),(1550,6936718953624775065733),(1551,544992186539229222),(1552,869295895299211280),(1553,7674633752568625479820),(1554,8301904129064263057567),(1555,9408979023550479794357),(1556,139101174472878),(1557,1135011022027219100),(1558,1148553160883159219),(1559,9076870068535266418886),(1560,1112490273768939653),(1561,7121271975399778410646),(1562,69827377872958),(1563,572025877991792671),(1564,1148553159809417388),(1565,9298194926832661831741),(1566,138548934615101),(1567,1148517421049888798),(1568,1148544913472061599),(1569,869295895300382880),(1570,1130533264211607716),(1571,1139540463466348708),(1572,1013416031312748701),(1573,572025877991768095),(1574,16712007895),(1575,77078282130749907755303060),(1576,9408668240540568223894),(1577,571992890830749727),(1578,292763116058705949),(1579,4685765757837211066397),(1580,32946549349750620708782124),(1581,19275915559573569869821912760382242852),(1582,828761849185247365),(1583,9334876759545986932884),(1584,138553766912117),(1585,15101313231),(1586,17114603727),(1587,14161068164),(1588,100066161860671),(1589,125356406153333),(1590,9408708773486836179104),(1591,1139516820879122592),(1592,14094073925),(1593,4280131070491999150116),(1594,9261305965378909757502),(1595,846777897163571333),(1596,4612172464368527310884),(1597,609136625549358428175966994566),(1598,9335079425378516115624),(1599,1787959290313760772),(1600,144131132672245765),(1601,9408879915221015519407),(1602,436899747496984607),(1603,9408654724793481027741),(1604,69825297129531),(1605,257510570782376071020819980296),(1606,1040455223410417811),(1607,69827377872990),(1608,7564011834922329342097),(1609,1139531116677685405),(1610,968373436358566035),(1611,572010485097168925),(1612,1744440747103489872843257378029572),(1613,25993897505195122300600324),(1614,47832917008403),(1615,34088551653395),(1616,968380035039142047),(1617,1148555360443285679),(1618,869299739899117598),(1619,17114833101),(1620,869298094457921700),(1621,391851654649405465),(1622,139100369043628),(1623,37479061866046405432672284),(1624,37478951172067865758367772),(1625,7674633752569565028492),(1626,108313439338637),(1627,1148555360443162783),(1628,828761849185288349),(1629,544994935452770340),(1630,125358017388709),(1631,14094344349),(1632,14429888669),(1633,53198639737299335484866695),(1634,3837386691973973729321),(1635,14094344325),(1636,1823973793681547270),(1637,69822679752751),(1638,247725470047715335),(1639,9408708775685859311775),(1640,17114800360),(1641,7895918079571503816727),(1642,69825297080351),(1643,35737282273297),(1644,31435871794158843363450912),(1645,14646962519995230396420),(1646,279253416822431769),(1647,32945590042491546430193692),(1648,4280113054993441464356),(1649,3837386691975785865248),(1650,38083524784860919274766366),(1651,2555742085427971411525413065965590),(1652,292764215704543254),(1653,292764215704543257),(1654,869298093987987519),(1655,125358017388685),(1656,8412661156899544367261),(1657,130307430326404),(1658,1468220762757849127),(1659,8560081976655523119113),(1660,463906499438460975),(1661,563013731270230075),(1662,69827176046639),(1663,69825296998447),(1664,2089231806845254059076751080964100),(1665,1139516820879220889),(1666,468430992672694351),(1667,614076294861681134167680811156),(1668,92918531629193),(1669,1148557009106772159),(1670,292766964148076561),(1671,631423775762676315618001911977),(1672,122060220588191),(1673,4575283472122811891761),(1674,140202431144134),(1675,70124818809619494066225312),(1676,563017030878896181),(1677,131407076188294),(1678,4575283472122610548785),(1679,1747456585514975276),(1680,167679415926828),(1681,2361444477154332344336),(1682,35062833733974056664997893),(1683,405368501919383568),(1684,1148557009173799084),(1685,122604070322238),(1686,42207978814358774201044346730741743766),(1687,342311506240749574),(1688,16980590821),(1689,1139516820946346144),(1690,122060220588185),(1691,140203236270257),(1692,1148557008100057247),(1693,4990042279903893563844248003068052),(1694,74357424422001728390611081),(1695,1044961021591658672),(1696,1044961022799061125),(1697,468430990793400358),(1698,572025878662602781),(1699,7010591510958125006983),(1700,6789217058628868120709),(1701,563013731270271035),(1702,689131017068421252),(1703,126458804101254),(1704,30239858483222),(1705,247725470584791078),(1706,1148557006153965756),(1707,9076834030390988685446),(1708,1148524020201070752),(1709,1148545463832150192),(1710,4280131071041889673284),(1711,1139516820879220900),(1712,1049447026616762533),(1713,828750302635262087),(1714,2515249074903823188992562502352900),(1715,8412539555860442194052),(1716,62870636653085369849487496),(1717,1044961022799421613),(1718,436896997979987999),(1719,129757876101284),(1720,824246153117843588),(1721,100615985488004),(1722,135254360244374),(1723,1035953269896061033),(1724,609136019573626447386241253544),(1725,140204712665245),(1726,1761476),(1727,47833453633555),(1728,118210789040263),(1729,1720453),(1730,436899746758762521),(1731,238708374383042582),(1732,436878302859436054),(1733,436884899660742676),(1734,140202632265903),(1735,1472738107891236910),(1736,123709957603473),(1737,68009715161149554038136982),(1738,140204511650014),(1739,5903665252851260727429),(1740,1148548761964372158),(1741,140202833731774),(1742,1040449725517054102),(1743,139104060186781),(1744,6789163011583102156828),(1745,139104999710877),(1746,1139536612424065172),(1747,1148548761964232863),(1748,140201625632927),(1749,1148557009911980062),(1750,1108003719927685270),(1751,136904097587350),(1752,279253417023758361),(1753,55616823417926319323906193),(1754,1148554808607236246),(1755,292768063391268881),(1756,1108007568553951367),(1757,999917328669024391),(1758,136904097587335),(1759,74357461301979076927676551),(1760,1139538264443338916),(1761,1108003719927357575),(1762,140202833338525),(1763,139104127328388),(1764,4686035998007800373303),(1765,882769302665994290),(1766,671100120179580978),(1767,15101190304),(1768,14094147737),(1769,14429692057),(1770,58337607600936672474431647),(1771,114905475432540),(1772,436900847075713049),(1773,16980082836),(1774,138003609215111),(1775,292768064666312729),(1776,571992890830741529),(1777,292766964819157017),(1778,1062977069368484009),(1779,626452065303857769845063417908),(1780,1139540463600345245),(1781,7121289990348245041297),(1782,571992890830938160),(1783,1148541614736162970),(1784,140201759989950),(1785,140202833830042),(1786,9076798001593969688708),(1787,16980476100),(1788,571992890495352854),(1789,571992890495377430),(1790,1108007568822427783),(1791,7563957791726800871560),(1792,1062977069301235887),(1793,436884902144081949),(1794,436899747228549151),(1795,74357424408490929508958342),(1796,14429888665),(1797,9076622340864584368191),(1798,1108007568822427798),(1799,292768064196575261),(1800,7932955736241568268438),(1801,17114833125),(1802,1648386740299874343),(1803,9408708772936409096342),(1804,8523224525002509721750),(1805,828761849185206425),(1806,9371954918370355814558),(1807,806208109000695828),(1808,571992890360979485),(1809,828762948898160788),(1810,4464566959640202780692),(1811,9408663734191356371094),(1812,292766964148019217),(1813,1031424932129874068),(1814,562985691710398496),(1815,423386197419933718),(1816,9408654726441876037777),(1817,572024227247915055),(1818,9334921801040758481065),(1819,574474001590633498625774551209),(1820,8523251547150365376678),(1821,9408911461862038323398),(1822,71939646596776409689276550),(1823,1837528577726980174),(1824,1148545463832068262),(1825,38386715538020300621275180),(1826,71335183677961894102401192),(1827,1139514621720789020),(1828,727940178971584252433408524294),(1829,1121496924677243037),(1830,711647912471830561),(1831,423386197889835033),(1832,139104999694510),(1833,391842306719981593),(1834,16617114660564635238629881849370001412),(1835,563000534513369133),(1836,391858251249369095),(1837,8214628457660128986473914811645977),(1838,4685909891719199383574),(1839,572004985794191382),(1840,9076667382909313130665),(1841,562985691710218269),(1842,122601385639958),(1843,1148557008301367455),(1844,184665178586120209),(1845,950360688592978068),(1846,1139516819939516569),(1847,1148557008704118973),(1848,140204712976574),(1849,125358017388679),(1850,136903627546777),(1851,140200484135007),(1852,631423777755100336306609701014),(1853,1130538761300140182),(1854,8301904132363334844569),(1855,136905707921561),(1856,572025879535558743),(1857,1148555359436914878),(1858,71939646596776409890603142),(1859,1031430430090764457),(1860,130618134431408136),(1861,436899747228540953),(1862,9076653871010986516646),(1863,869299194036617277),(1864,16845930644),(1865,565269),(1866,123709957972128),(1867,12839492372788973019164),(1868,4685909894469454929945),(1869,4685909891720273322016),(1870,75564874335441879613825181),(1871,114905475432480),(1872,571985728915503451014106456151),(1873,16980082861),(1874,1139538264174731440),(1875,1148557009710989375),(1876,123709957546129),(1877,544996034964398118),(1878,9408965514402811355295),(1879,463926291520200745),(1880,16980025501),(1881,126455112474729),(1882,83572547723273),(1883,4464575992129231691817),(1884,544968543817842708),(1885,287233524986002377121798103078),(1886,178128199131145),(1887,463926290647785513),(1888,405366852517666820),(1889,454892702778163205),(1890,3837386660635610390535),(1891,2990417),(1892,139101979844796),(1893,16711606453),(1894,16711606441),(1895,33539064520742),(1896,79169199546393),(1897,391843405828882440),(1898,139104932602039),(1899,9408979012556504359090),(1900,16980025517),(1901,140204712927415),(1902,10846928735012546469897),(1903,423386199231766547),(1904,9371972902526926135401),(1905,47832447107091),(1906,423386197419933721),(1907,8301904129062719357064),(1908,1967616585244835444633674426081297),(1909,140204712509597),(1910,4686036011202610954269),(1911,1144031963700273247),(1912,9408965504507206557855),(1913,572004985123102742),(1914,69824827285535),(1915,69826371084375),(1916,139100570427549),(1917,572017631654305817),(1918,572017629976780822),(1919,3763487110841554223108),(1920,38386900045993434027507756),(1921,15235317908),(1922,391848903789715464),(1923,53332622811168),(1924,30829305680793252013326340),(1925,8486529194685113376822),(1926,191870819483724),(1927,37480131907819716311875612),(1928,572010483352567839),(1929,16118796218248538913178998733745274912),(1930,71939646596753318401589398),(1931,1071983720276615337),(1932,9335065917328345866399),(1933,1475820599486753849348),(1934,2353007120167293719528285115924486),(1935,17531416839961858464342022),(1936,14905261978522136944672),(1937,563003286044024861),(1938,7121298999746992775313),(1939,4058752127205888016406),(1940,572013781216305199),(1941,122060220588179),(1942,4280099517803394310164),(1943,9408979023550479843517),(1944,8560118009301034123397),(1945,16980476083),(1946,123709018349721),(1947,71939646596761015184359593),(1948,3542193746400837730332),(1949,76773430936409219302653972),(1950,864795044384989340),(1951,846777347407683748),(1952,1783478785128718412),(1953,1648378493358686257),(1954,9408668240540165546134),(1955,9408965508355497320620),(1956,100617462030469),(1957,391847256133115929),(1958,572004986935042073),(1959,117661570228361),(1960,671102868623106084),(1961,140203236565158),(1962,74356870835014338048475289),(1963,828750302635253896),(1964,463904850171043881),(1965,45944493992313765820006417),(1966,2576175541549621358743060123844639),(1967,139625333820366856),(1968,1121522765952377038),(1969,4685972946511357853718),(1970,8301904129062719258757),(1971,828750302635163781),(1972,123709018349713),(1973,1148555359906750654),(1974,1071984270166507591),(1975,572025880273846364),(1976,4827785482278566801817606686490711),(1977,3210048751038498021398),(1978,4501528025423814213651),(1979,851262251309916213),(1980,423386199232012307),(1981,968375085223272584),(1982,7932928714642595979400),(1983,571992890025435161),(1984,572008833883758630),(1985,1761413),(1986,7010586999661312336025),(1987,38387232159450402621153321),(1988,4280113054993776877613),(1989,3800484172986658979881),(1990,38387232159441056772317225),(1991,9076622340864583655447),(1992,1112492474403037348),(1993,126457663250599),(1994,572025879938302012),(1995,2576175538225075449395465706487852),(1996,90713736257556),(1997,125358420099204),(1998,869295893689606294),(1999,6789122479188201316487),(2000,454896551270432809),(2001,126457663250575),(2002,17114986961677228093904426061900455940),(2003,2089231806845364757556692634509333),(2004,17531453733450004876681220),(2005,810742502202318997),(2006,222852783928994738480156295172),(2007,563013729055580196),(2008,572024229798355023),(2009,122408203811973330150506500),(2010,69826370871355),(2011,1842033274382549031),(2012,122405252013124181435760646),(2013,143617668984422448746939432964),(2014,563013732344258651),(2015,1842020078028251140),(2016,14646899455855209553926),(2017,563013732343963701),(2018,1076487318897483927),(2019,4612122903329531928601),(2020,55616823422433217687486599),(2021,391843405828792327),(2022,30829748429675369062522886),(2023,105007723020320),(2024,1819524072808636460),(2025,91813382119446),(2026,7268863929742976516229),(2027,2398315442904628437009),(2028,554003234286264358),(2029,33551012273072582468943916),(2030,436896996973273119),(2031,240189082819664412155060797484),(2032,15052980065543490486348),(2033,14647106637931078631428),(2034,468430992672546863),(2035,828746454143139973),(2036,287221736446443472858439368745),(2037,63475357754257671850197139),(2038,436884902143926289),(2039,391835709247488007),(2040,98531291680769657035685929),(2041,14905541204448350019613),(2042,1148557008301383839),(2043,15089828495700107870212),(2044,123616465476733266517180420),(2045,906210194384828244073138995238),(2046,4280086028997496553522),(2047,572025878461669447),(2048,572025877991931983),(2049,140202833338513),(2050,1148557008704037023),(2051,4612235521360380043309),(2052,76471642207855933670211614),(2053,3837314625581896466439),(2054,9335079428127295185064),(2055,36876517642827479434805287),(2056,869283245211238428),(2057,36876517606787136805552167),(2058,4685936904520669257750),(2059,3726535066004918345748),(2060,37479061866046405634015260),(2061,454899300049461268),(2062,4280086022948169146423),(2063,9408708772937214402710),(2064,74357498236005667501957255),(2065,9261094287949012394078),(2066,106115691372716),(2067,74356059178275094828253334),(2068,292763115857453076),(2069,1837538475210555468),(2070,314454301432251563378183651334),(2071,59847953106111429574983815),(2072,69825297096763),(2073,140203236565190),(2074,9408695262138332397718),(2075,9334903781686459678748),(2076,7121267459154894831764),(2077,9335061411523855908892),(2078,1783461190794838047),(2079,76471679358084450597707921),(2080,563013732344234035),(2081,810717210481557556),(2082,1139536612959887380),(2083,725163654659670032),(2084,1148557008100139191),(2085,77078356052838581608562718),(2086,238715522013962260),(2087,140204511649982),(2088,1148555358832697527),(2089,824242854582960260),(2090,626467483609450720466055692304),(2091,139103590449321),(2092,129757876101316),(2093,98530332310453589293457414),(2094,16321605477540953281576964),(2095,869283249036984348),(2096,7010591510957521100935),(2097,1819489987813892140),(2098,869295344739156127),(2099,127557308907631),(2100,1013416031178530973),(2101,123709957873809),(2102,391858251249393671),(2103,1013416031178530975),(2104,1148524020670898357),(2105,9408978994412817555616),(2106,1044961022799356068),(2107,9408663730893022814361),(2108,477901681466855204862700003483),(2109,631425893670441575936614187166),(2110,631425891714888518797667762206),(2111,1139516820744904864),(2112,869298094457823392),(2113,77078356052834191414648980),(2114,140202632143007),(2115,1148557008100040863),(2116,9408978988915058090132),(2117,554006529867948068),(2118,1819489987679658030),(2119,4612208486565724725284),(2120,4280113056093489889316),(2121,140202632265839),(2122,562985691710447648),(2123,76470793806280871812194449),(2124,53199193144132843315757192),(2125,144128933447737351),(2126,12483698857),(2127,76470978278226308315119761),(2128,1013398437381013534),(2129,14315123785353289572356),(2130,7121262956101197283358),(2131,391830211957825556),(2132,1031427681043259561),(2133,140202699489439),(2134,1148557006892081311),(2135,140204712566943),(2136,454899300049502253),(2137,8523224525001905586323),(2138,1013398437112283152),(2139,1148557008704037033),(2140,1040432131384615062),(2141,8523287575947384266902),(2142,10847144917140509089798),(2143,10847144930335655264275),(2144,8744279165676485885988),(2145,9076843046387410395302),(2146,824246153117745284),(2147,7010591510957722427527),(2148,9335065917328412975263),(2149,139101040246961),(2150,55617081744409742328144007),(2151,455616342612931225477283119236),(2152,8523220020303169265814),(2153,6789226074075533926550),(2154,1013432526336262303),(2155,8744801653059497803942),(2156,4280135550448905371693),(2157,906210496653136089734894305340),(2158,1148557008704020639),(2159,1044962118283944007),(2160,7121289991447957995679),(2161,8301863596116719902868),(2162,76775866172376166591283348),(2163,274855634311405921422960656412),(2164,572013783364001814),(2165,9335097462319832473769),(2166,391843406298685460),(2167,123708950970527),(2168,1062963875161702575),(2169,1148540514352070815),(2170,140199477895263),(2171,139103590269085),(2172,69826370846771),(2173,463922444504784918),(2174,1026919682631049351),(2175,9334903780586948034588),(2176,572024227046481959),(2177,30829305680793252013350916),(2178,27204041026120535947534340),(2179,716158662817661060),(2180,101553347880813606199631905),(2181,3837386691973973352455),(2182,1035927981732978822),(2183,171516769580832406488843954350690505269270),(2184,123709689569484),(2185,19647369056666438735020036),(2186,8523220018653901873302),(2187,15101173920),(2188,16711491737),(2189,391848903789715476),(2190,8080394567646874599564),(2191,7121271971552024567961),(2192,255033179546521786635035754500),(2193,5922750836580945777829956307550212),(2194,38385793133245025526792196),(2195,418872699906048006),(2196,1148557008703971487),(2197,9334921800491338113184),(2198,15089828479207433445385),(2199,238708374114541573),(2200,74357498236005666696560806),(2201,70126220757663846895968406),(2202,123709689569486),(2203,15101280465),(2204,37479061866046405432614940),(2205,37479061875055253954797596),(2206,139104999555229),(2207,117661570228367),(2208,486445391383273513),(2209,1148557009710866622),(2210,436871705521192977),(2211,287220224957064503152223617030),(2212,76473782331960244600963231),(2213,4706091021029657959500051830284441),(2214,8523251548799699968166),(2215,70124818818631641123307656),(2216,9335092938926110187689),(2217,684630166153011332),(2218,4705974643180616368518633853419657),(2219,58337386136381010359820311),(2220,869298093987192865),(2221,7121298999747462693033),(2222,433314074812499922628091478022),(2223,1139542112867983549),(2224,69822439780767645679558822),(2225,9335160514364218769591),(2226,1148522920018280607),(2227,1139541563179245741),(2228,7674633752569565028488),(2229,5132024103725869115158448294846621),(2230,129757942767783),(2231,76473782494087081736003741),(2232,139104127500494),(2233,1148557005482746028),(2234,1148557005885464733),(2235,1148557009107099831),(2236,1044962114592628775),(2237,76473819464163364680687788),(2238,67102135271650004401569934),(2239,6752228994339518447752),(2240,77078356093369336974377117),(2241,123709018464415),(2242,8523224525002106986646),(2243,436900846203306001),(2244,19647295310230786880356356),(2245,184665178586136583),(2246,7084410015749225414812),(2247,16979550269),(2248,8707894651363545030829),(2249,55616380669045303128760456),(2250,8707800064226497896593),(2251,4279914870218672152617),(2252,1013416031379972253),(2253,563017031751532604),(2254,16980582584),(2255,140204444147893),(2256,16980082862),(2257,16979968157),(2258,139105066926284),(2259,626467786025373107750727573661),(2260,1130507972356915350),(2261,75565944255605904046964895),(2262,292749920375586836),(2263,67103463518288104782012566),(2264,4279883343371408932869),(2265,1139516820879048857),(2266,1148541615004565708),(2267,125355600846953),(2268,8412471989218493407262),(2269,574473998380409084108373213239),(2270,574473998380409084108373237815),(2271,9261310487124505911462),(2272,1022421581367271574),(2273,9371981942711529709673),(2274,8486529193585601749044),(2275,9408663730893022765206),(2276,574474000446755190729370951762),(2277,1139537714687058077),(2278,4095650118955552137298),(2279,76473044444180145037426716),(2280,77078356093365488548495390),(2281,126451958227045),(2282,126459139006569),(2283,16980402364),(2284,314467601092159989074599395332),(2285,16510681208),(2286,5132058766349421971192027075043485),(2287,522446696249196563),(2288,391830761445163027),(2289,391830761445163015),(2290,30527775292244086690578438),(2291,423386199231766535),(2292,14905541204448148553760),(2293,1892472),(2294,140204712976577),(2295,1044962121103048879),(2296,9334921800491338039441),(2297,75866884406878309532311639),(2298,2821358718432196500881620744501657495880802324),(2299,9335092938924432015390)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2728312,get4 s2728312 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2728312 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25fa8fcc12302dd 0x25348fc91f5174a 0x40dc8ae8c28974b 0x23a45ee91fb885e) (w 0x101c3ac91451fde 0x24cc4b6894912b2 0x1ddc8fa91f9174a 0x3a844c64ba5a3d6)) (q (w 0x43dc15891290982 0x24d45968a7f130a 0x1ddc4ad840b109e 0x2f7a596c2110452) (w 0x13ba5efcc290562 0x47d623791a306be 0x23848f8837317bd 0x227a5efc4b123ea))) (q (q (w 0x11bc8f887b708fe 0x47dc47189150bf6 0x8441018b2d17be 0x245a44fc21d044e) (w 0x252c49788e5207e 0x8441148203113e 0x2f7244fc21d044e 0x101c49988e9206e)) (q (w 0x89c10e889f12da 0x1ddc5d282290422 0x2a4295489fa3d6 0x2e962188672965b) (w 0x288c26b8bc10fce 0x11fc3a591f31452 0x461456e88a09447 0xe7423f8b649453)))) (q (q (q (w 0x3a6c3254b6589ae 0x2f7e1bb83d697bb 0x29da81fc5551dfd 0x47de73891f3961e) (w 0xe7481282b117bd 0x1dc4217846d1852 0x47f615882f697bf 0x2c4a44fc89f1209)) (q (w 0x1d243a583d30dba 0x1dc48eb87b70f76 0x25fc162842f1627 0x1ddc0ba81170816) (w 0x135c7998a4e858b 0x4614751842f062a 0x48c162894b125e 0x1ddc3b8840b022e))) (q (q (w 0x5bc4b7895d23d6 0x22fe35a88be858b 0x11fc26a834313bd 0xe641bb826507a2) (w 0x40a4589842f073a 0x2612527c7590ee2 0x293c4278a7f0612 0x45c7f787770816)) (q (w 0x11dc5894a4fa3d6 0x24c410d91851232 0x45c0918a4f12b6 0xb148f587770816) (w 0x2c4e88d897e949f 0x1d2c3cb8be514c9 0x16da532c7bb0f6e 0x1cec1be89f123b2))))) (q (q (q (q (w 0x266c532842f073a 0x26443ac86871fea 0x102c44f8b13126e 0x293c0b880611fde) (w 0x73a527d1eb0eee 0x3bfa532c08b021e 0x27c42db8b138aa6 0x2572814c73b06fa)) (q (w 0x11dc7514a4f949e 0x2f28ffd18523b3 0x71c0cc81ef0b0a 0x5c4045810f00b2) (w 0x245c8ff81171ae6 0x89410d892f11ca 0x293c4a589512236 0x47ac3bb840b113e))) (q (q (w 0x7be4b782c50406 0x19c2162c0a90401 0x46a22c2c73909ee 0x13bc3db830d0562) (w 0x293e44f8990861b 0x24f2186cbdf0619 0x1eec36586e3117e 0x12bc2548c2905ee)) (q (w 0x45c091830d0962 0x1b8c81251ff8eb2 0x1eec75a91f11326 0xe7c1ce8267085e) (w 0x47fc0b880612052 0x25747f786870eb2 0xc34258892ea3ff 0x360a900c1170246)))) (q (q (q (w 0x3bfa901c7b70e92 0x16dc2a992058072 0xe7439d837d13e2 0x35cc0089203085e) (w 0x480434384b1061a 0x47c623f91f0861b 0x245c2da846f1396 0x834102860d11ca)) (q (w 0x5bc0b8830d125e 0x47b43ac89572402 0x238a186d1ff128e 0x5bc091892f00c6) (w 0x80c120825502ea 0x7bc8f58a4f061a 0x239626691fa861b 0x293e27690cb09e5))) (q (q (w 0x293c101915702dd 0x101c7f7875911ca 0x7bc186894912b2 0x241444f91eb0eee) (w 0x3cc4189828883df 0xbbc253430d85be 0xcc619882f6894f 0x1afe4bc86bf15e1)) (q (w 0x7bc35f8781132d 0x1ed418982de8d7f 0xf343a584e1204a 0x31bc15583e11c32) (w 0x1ed63b891628f03 0x86c8d68f8f09ad 0x5d41a08cf6913f 0x89482a48e589b6)))))) (q (q (q (q (q (w 0x97c44f88e50452 0x1d641ce839906ee 0x44ca578c2ab0ee2 0x192c2ba8a931612) (w 0x25844b582290bf6 0x74485b82ab15e2 0x1d643ce91c89527 0x1e764ad8983131a)) (q (w 0x47e2578d11b15e1 0x2bc44b089310452 0x1ed4217879d1526 0x23923cec2ab216e) (w 0x387c44f48e59f32 0x9f45a54a93887e 0x277459b4af18cc2 0x1f1423f86e90c72))) (q (q (w 0x17ec8e487331396 0x1e7435f4b378ee2 0x10bc3da479d83de 0x3942472c2ab11ca) (w 0x15a47a74cf78e8e 0xb8467b86a314c2 0x445423f84d50682 0x2986155877107ae)) (q (w 0xb8432a87150c71 0x16dc02c85f10a02 0x1c5639d817113e2 0xcec8f28f171279) (w 0x251426484d519fa 0xf5c530847f083a 0x97c38a8117024e 0xe741cc83770e6a)))) (q (q (q (w 0x446c2d487b5085e 0x239410187710556 0xc548c047b58eb2 0x1e4c7fa87b3122a) (w 0x446c54987b51422 0x257415587710eb2 0xf5c28591668f6b 0x1c52285c7712266)) (q (w 0x142c08b816f0406 0xe641bb873504be 0x1dc48b1842f073a 0x18fc0e890090556) (w 0x2c3c382450b8eb2 0x3db42dc47059dd6 0x263477d860d0dd2 0x48c729891d0e0a))) (q (q (w 0x1ed44ad850b126a 0x1e740f782ab0d7e 0x1c56288852a8a17 0x47923ced08d23c9) (w 0x7ba268c48f09a2 0x110c42147b58d7a 0x1ed428548e58866 0x163c3c685d28a17)) (q (w 0x112442145d38c0a 0x14fc27f47b5886e 0x45c5ef878094c3 0x31bc101875902de) (w 0x1e048fc89308f03 0x31bc10183e12192 0x58673781609527 0x1e044b08b3712d5))))) (q (q (q (q (w 0x1af40b08a930556 0x1afc0f785a90a16 0x5e00b867082c3 0x47d20b0c16112dd) (w 0x24120f7cd9f0772 0xdec1ce416182c2 0x1aac3a78e388773 0x272c28086e908fe)) (q (w 0x1dc42da85b91456 0x1ba47b68caa8a17 0x4a47e981291dfa 0x1e062c88f088d7f) (w 0x3f2c180840f1f99 0xf0c769885f0646 0x4a41bc8a3d1e96 0x38bc8bc8a2a9527))) (q (q (w 0x5a45494bdf95ea 0x25740948379147a 0x5860b086871da6 0x1e020b4c0fd16a9) (w 0x393c71785b50936 0x437c51547818252 0xe6417d84da96ab 0x5844cb4cf7887a)) (q (w 0x17ec0948bde82c3 0x5863b1816097bf 0x2cf270cc75f1e59 0x1af48de4e1f88ba) (w 0x122c2fd89cb1cdf 0x5860b089049dd7 0x3c5e2fd89cb2375 0xf0c796c0430b71)))) (q (q (q (w 0x468c48d4f6d826e 0x18e27ccc2ab054e 0x1c6c38782e11e9e 0x1c3e35e865517a2) (w 0x1be4295909d1d49 0x1d1c3cb87950d46 0x145a7e9c6bd0e7e 0x435c5e8870f21fa)) (q (w 0x1eda387c6bd0caa 0x25bc48f893722d6 0x16a435e8f991fa6 0x47727e9c60d01d6) (w 0x25d4492893d0ee2 0x3f4e7e981609feb 0x468c3d1874d0b41 0x25cc49190098d7a))) (q (q (w 0x3ac0708fd32193 0x20d47b84fd382c2 0xba43a3874b0f0a 0x2d542dc42e98f0a) (w 0x1ecc36e9133022e 0x2474569891505d2 0x27b438748359236 0x1edc23b823521de)) (q (w 0x24dc4f987b30db6 0x140479b49ed8b52 0x48c77d85b90dd2 0x1edc23b846313da) (w 0x20d48e586bd13e6 0x3ac07086bd1f32 0x3ac07090c902c2 0x2522231cfd302c2))))))) (q (q (q (q (q (q (w 0x1ad43374835a2d6 0x20d4133839b0e72 0x10bc36587171fea 0x19548d287b70f66) (w 0x1d6411a8e9521de 0x27b61258d90906b 0x99c75a834f059d 0x46e449e893511c6)) (q (w 0x27b41848835125e 0x3ccc38b89dc859f 0xac437d8be50caa 0x25e44a091a3046a) (w 0x17c4306891f059e 0x102c0b080eb0b52 0xac408b850a906b 0x252456e918516ab))) (q (q (w 0x13e42954d9188ee 0x14ac6c88a6e9e6f 0x16942a281ea9b23 0x3dc63a491a52046) (w 0x16944ba84f511ad 0x1ecc21787491ee2 0x237429586db14de 0x24dc31186191b22)) (q (w 0x3ac07085a9059e 0x468a167c30902c2 0x25b42858d918562 0xb3c7b8c12315a6) (w 0x102c41a891f132e 0x4612167c16101d6 0xbc4031822515fa 0x2b4c49d91a320aa)))) (q (q (q (w 0x25cc4a889231306 0x3ac231840b059e 0xaac59b42cf82c2 0x1b541ad830c88c7) (w 0x10146f491a31f32 0x1af423186bd1236 0x1016167816101d6 0x1edc08b84772309)) (q (w 0x135a41ac2e90a16 0x10bc49a89518452 0x3a8441a87b708fe 0x25bc2fd8d9105d2) (w 0x102c2fd891f1ee2 0xb3c0b080eb080a 0x10162378dda859f 0x247a41ac24d149d))) (q (q (w 0x38407582cf080a 0x101449442cf82c2 0x2cde2c685a095fb 0x16e4515805d207d) (w 0xb3c4ae4ea182e6 0x3dc6093918a859f 0x36441744f999992 0x165c56c4d918f6e)) (q (w 0xbc43874ad98f2a 0x42848d18de90be2 0x10c4c185b92396 0xaf435e8f0917be) (w 0xa2c09486870b52 0x29bc87791a49bd3 0x24d44c190a10f6e 0x1ab42aa8ff09fa7))))) (q (q (q (q (w 0x17ec5ef85b91456 0x210c21782fd1fa6 0x1f743f3839b10fe 0x37a44a58291205a) (w 0xf0c24d8495123a 0x1d647a58dfb172e 0x21fe1bc81290d0e 0x26226f4c1291cb9)) (q (w 0x3b4072887f1bf6 0x5844ae812901d6 0x2cdc836487f859e 0xf0c15e8f091fa7) (w 0x3d2c24d83790252 0x39561308e549feb 0xe6c48b903f84ce 0x41561bc842f08de))) (q (q (w 0x38bc3c0804315e9 0x20d2836c5fb0252 0xd7484f483588de 0x3ad483650a189d2) (w 0x80c808837302e6 0x125482a84ed09d6 0x3d2c5cb847f0936 0x1a1c3ac8ff5080e)) (q (w 0xb3c09483b701c2 0x58407280ed01d6 0x3840758afd10fe 0x1e0257ec87f02c2) (w 0x1e060948e2f1e5a 0x2c543d98d310e1d 0x14ac236845d0f2a 0x24c412090ef2256)))) (q (q (q (w 0x1afc77a85f108fe 0xaf434385a90f02 0x1c3e35e836f1d4a 0x101438780e91231) (w 0x38435e8bdf12c2 0x8f423790a0880b 0x3a410e8ea08e1f 0x11fc2c8870f1232)) (q (w 0x2c1472785b511ce 0x133409480e11bce 0x30926f3cef51262 0x293c236845d167a) (w 0x24c46f389610482 0x101420389471dea 0xb3c1db887f15fa 0xb3e3b181610d0e))) (q (q (w 0x19ca202c42f15ed 0x21fe26d84d7090a 0x44f257bc379207d 0x3c8257ec7932252) (w 0x1b6c8da4de7a11a 0x1da44fd8d9506aa 0x24b44918f2d8f26 0x260c1bc8ceaa07f)) (q (w 0x2bf46bd89731276 0x266a382c9af0e0a 0x3ac81f87051e5a 0x29ba382c2cf02c2) (w 0x17e49024f2da2ea 0x5cc59b85b50b6e 0x4a45a1503f8d0e 0x1d2c51183d09687)))))) (q (q (q (q (q (w 0x49c8c282f11452 0x102c114903f022e 0xedc07280ed131a 0x40244ab81d10ee2) (w 0x38438280eb125a 0x288e167900502c2 0x288c652823323e9 0xb3c0e89005125a)) (q (w 0x288e1db816101d6 0xe4514c54b1ac9 0x3a2c0b9864b1e0e 0x48c10889cf0c0e) (w 0x3a2e2d48eef128a 0xb3c3d08a2323ee 0x288e382816101da 0x1c3c4c682291bcd))) (q (q (w 0xaf4582840711ee 0xc8c7e987e71e12 0xde47a583c308fe 0x1a1c496897d0252) (w 0x3b407582cf01c2 0x288c382816101ca 0x3d2c57e891a8e1f 0x3ac3878e7108fe)) (q (w 0x25b2387ca2302c2 0x35ec10887b710ca 0x11fc7a5891b1266 0x1c3c74587931ce2) (w 0x3ac16787a11446 0x1d8c382816101da 0x1494293863682c3 0x39c465b8e50859f)))) (q (q (q (w 0x2572382c7690f26 0x108423c416182c2 0xac01380bc8e1f 0x163c2da4a2389fe) (w 0x24126f3c605196f 0x202c0784e8b82c2 0x6c1cd4fd38fb2 0x16447bc50059fa6)) (q (w 0x4026118909e9ef3 0x3f4c82e85910b69 0xa2c86f8ad6a07f 0x17ec55889cb0f96) (w 0xa3456d50558916 0x2f542d9506d8936 0x9c8bf89e697ab 0x50485949e78056))) (q (q (w 0x2f543e550a187ce 0x82426c4bd59396 0x28405e50b38922 0x3bd4710891a817b) (w 0x432e77a8934a193 0x94c11d896d131a 0x183409a8800a1af 0x333609b8ccc9003)) (q (w 0x19646e788b72269 0x136c2179162a1bf 0x437c101914b0682 0x43f63b886bd07ce) (w 0x44a648b8e21125d 0x1edc53e87851705 0x136a8b3c42f087e 0x44a48b38c53155e))))) (q (q (q (q (w 0x3f5c47b4aaf8406 0x91c557892d12ae 0x437c10182510476 0x2abe74585a921fa) (w 0x437c8b191612295 0x1dc435e82ab07ce 0x13d421788d69faf 0x29fc07085a71bb6)) (q (w 0x252c4c2884f21fb 0x46ca427cfd70612 0x2abc427912984a6 0x435a427ce8b0b52) (w 0x8ec12389332192 0x25a557c97d21be 0x297448a8945087e 0x213c55790d706f2))) (q (q (w 0x437c123823b0406 0x315c494484f9d16 0x213c4de89891282 0x91c11d82530406) (w 0xbda427ce8b21be 0x1d2c3cb86dd222a 0x31c2557c7b70f76 0x315e53f88d701c2)) (q (w 0x3a4e46b8e930731 0x1554322c8450c89 0x1c645f984eaa193 0x1eec17490230d7a) (w 0xba63b887b722c6 0x22c25f9d0251161 0x13742368c2916aa 0x1e5c36e90e096ab)))) (q (q (q (w 0x1f9a86bc7b70f76 0x2642870c0e701de 0x3f5c4a3484f909e 0x20048598959069e) (w 0x24c412888e70b52 0x437c12389190476 0x258486f8a791d16 0x1d8c745884f12d6)) (q (w 0x402c82e9028909f 0x1cec1cc801d1706 0x3e8413388d70e6a 0x43843da49478d6a) (w 0x3f5e1bc8fa092c3 0x1db41f184b30e21 0x30a426e8d46a053 0x2fee5fd8782a0bb))) (q (q (w 0x34ba859c0ef1d85 0x38ba870c39906fa 0x3ac876514b8526 0x459e2b08724a2c3) (w 0x45ae1db8b431b11 0x1b2c65d839702dd 0x10bc5fa8a31124a 0x9ac68051798f26)) (q (w 0x393c1cd8fe50926 0x384c49286af0cba 0x45e40b780ed01ca 0x45ac48a85fd0422) (w 0x2d0c6bd83790eb2 0x12647e6516b876e 0x24fc7298926a2f3 0x45ae4828d7b22d6)))))))) (q (q (q (q (q (q (q (w 0xde48bfc2930785 0x1bfc6148a10a303 0x462c85587d2a317 0x45ae653916b0972) (w 0x1f4c2b790cd0165 0xe6c37f833f04be 0x11fc275842f1852 0xde471789f90516)) (q (w 0x41cc127836f026a 0x342c27540b387f2 0x37c42c54d0b9462 0x1d6405950cd8e4e) (w 0x38bc149894c8167 0x24dc2fe80b3026a 0x2fd470c89b0a317 0x39528d2c42f12c2))) (q (q (w 0x3e8442f839b01de 0x3de41468493234a 0x255471789f9199a 0x1f5449f85fd0166) (w 0xde43ac87932316 0x452c48b47d5876e 0x24542fe81350166 0x2ce6bd87d5124e)) (q (w 0x18ac5088a450fa5 0x12e46d48ca70a56 0x2ce8b580b30fab 0x2c3c3db819b08f1) (w 0x1f4429587430bba 0x42ac842913d1b52 0x25fa0cdc793194e 0x3ac48d40b38166)))) (q (q (q (w 0x3cbc1ce876d1202 0x2d0c4804a45885e 0x1bfc5228d2913e2 0x28442368c29095a) (w 0x29162fe8d7b0eb2 0x1db472acf2f1421 0x1ef45228ca51266 0x1b2c27a8d5c948b)) (q (w 0x27ec2cf89752297 0x360c679516b9c26 0x384c4fd918b8b3e 0x342c26e8f2f0e86) (w 0x342e1b783f920e6 0x12b4797874322d5 0x99c65d516b88da 0x2fd451889750d96))) (q (q (w 0x342c4a486b322d6 0x1d643c98a452052 0x1db42598e54948b 0x1f540598a4512ee) (w 0x360c54c91c68167 0x25fa3eac597161e 0x47b44bf40b38166 0x1c0419f4a458166)) (q (w 0x395611c91b29a17 0xf3a814c23321ad 0x29d28b5c7430ea2 0x45844be83e11612) (w 0x24b425580eb043a 0x4696237846d1852 0x45844be8ca522b5 0x4694814892d043a))))) (q (q (q (q (w 0x744736836f1226 0x3ac0939146a053 0x456e3ac80eb02de 0x4514652882f11ed) (w 0x8740e880eb22c2 0x46960949180994b 0x24b418c821d22b5 0x456e217846f1852)) (q (w 0x167c63591c52295 0x1d0c709904313f6 0x11b44b284ad1e5e 0x28448f687a108d2) (w 0xdbc1f684eaa087 0x46d60948b04a297 0x46e61f682750759 0x452c8a484ab0e96))) (q (q (w 0x4526234836f07da 0x22ea59fc293167d 0xbcc26548bb8092 0x42c5fc44cb85e2) (w 0x3cba5fcc23907de 0x3554797c46d095a 0x2cfc49b4d558ec2 0x46ee7ee893e967f)) (q (w 0x1d4a8deccf30b49 0x2c3c3318479083e 0x39c483d85971c26 0x2c679507b8f26) (w 0xe8c1c785a5238b 0x1b7418587248747 0x1edc89e907aa38f 0x2d063c98b410dfe)))) (q (q (q (w 0x33aa83dc561238d 0x2c144764ceb8702 0x472e370852aa393 0x47763c984c71ca1) (w 0x1eca8f5ccf30b3d 0x3f5c4c9518ba316 0x23f424e8f4aa3f3 0x7ba8fdc957125e)) (q (w 0xf9452441ef8466 0x45045e68fa09493 0x1d0c8c54bcd86f2 0x1e5479b518b8e7e) (w 0x2fea82bcd3120ae 0xfc46134bfb87ee 0x3f746d54c278ec2 0x3342613cc2712fe))) (q (q (w 0x467c4b74dab8d82 0x2e7c0424c27984e 0x21623483f10efe 0x3fbc8a34b9f92fe) (w 0x47fe12990dea33f 0x1b2c2d284f511a9 0x23563db87bb0e92 0x41b451e8ccd12c1)) (q (w 0x43043d9520186f2 0x315c7d087490e72 0x10bc46a4c5784ce 0x29fc0708c5711ab) (w 0xc64075919e98af 0x10bc2378c29124a 0x467e62b8992a183 0x167a901c4e521bd)))))) (q (q (q (q (q (w 0x394c49752058e92 0x11b422e8b3d184a 0x13ac8128948a40f 0x1e5c1208b3d23f6) (w 0x1eec3db8a4f0dba 0x23f441a8917240e 0x315a527d1ff0f7a 0x394c49251fb8d6a)) (q (w 0x30948fd890b127a 0x11b423791ff167a 0x3d2c4ba520788ba 0x11fc81291fb1216) (w 0x1b743cb8b3d09d6 0x31ac90387bb0f6e 0x293e527899723fe 0x41162d280e12089))) (q (q (w 0x15f45e8856d0e49 0x1a0c7d585a4a3f7 0x1c943808c289f57 0x481e22e8b3d0afa) (w 0x11746148b3d21e1 0x482653b8b40a1e3 0x1db4694907b158d 0x185c6ca507b8dfa)) (q (w 0x4836709899aa417 0x357c1ec8c77050d 0x2742907c469070a 0x18cc84249d18216) (w 0x24bc12090eea423 0x14ac4a481291de6 0x1e5480684cd145e 0x2e8c4824a2f94a2)))) (q (q (q (w 0x3bce10181de9747 0x1d242068d610b49 0x18c0db440d94a2 0x4a40b781710406) (w 0x11a4638834a836f 0x6da1a5ca510e92 0x24ca638c7a11dea 0x246c85390a521ae)) (q (w 0x2e8c1a580e118e2 0x28bc75887570d6a 0x483c23487bb0db6 0x42c4644a2f9db2) (w 0x134a5d1c95711fa 0x23dc4a2834f0912 0x8ec21788c9131a 0x437c6ed820304a2))) (q (q (w 0x3fc8de4c718216 0x165c6f7819d0016 0x27ec7338c650a56 0x10244898bb9194e) (w 0xedc7588ba318e2 0x31c60188e1a9747 0x23244be83dd1ace 0x42c50985a70ea2)) (q (w 0x24048b98caca14b 0x45ce76c90a51226 0xf746b38c710b4d 0x14aa638c10b070a) (w 0x399c632819d1be6 0x232407f8ca71d62 0x6760b284091772 0x6725dcc3b71336))))) (q (q (q (q (w 0xec20cec99b1db6 0x169c3a886db197a 0x468265ec5a113ea 0x12e46d44d679852) (w 0x3d2c8ac816e9be7 0x380417b51598252 0x1d1c3cb90eb213a 0x18e2700c6c30daa)) (q (w 0x1d4c3ba86bd054e 0x2432d838f0a2e 0x13d427f866d0016 0x10bc1ce80e10b4a) (w 0x165c3d987b70d96 0xe3e17a85270f2a 0x14ac36d85830e49 0xc321c7c36f071e))) (q (q (w 0x1ecc3a9870d0746 0x3fd2186c7950b2e 0x3d2c07284951a02 0x384136826b120a) (w 0x1eec217839d0736 0x1dd4186852b0db6 0xe3c37d83370cc6 0x47fc1b785a906f2)) (q (w 0x1ef46b3831905ea 0x217a186c3b718d6 0x2494217838f81d6 0x90425a91f521ae) (w 0x3bd4186890b127a 0xc366b391ff12ba 0x29d45d49153219d 0x3c645f490250546)))) (q (q (q (w 0xe8e178836f07c2 0x359c1d1830d12dd 0x24da186c5a923fe 0x27d2058c33f0162) (w 0x266a25ac8b722e2 0x1c3645b852b194e 0xf0a3bac10b0969 0x19b439c865d1e12)) (q (w 0x38c7e585a509ea 0x5bc0b980e101d2 0x2332074c7570252 0x39cc2d24be99066) (w 0x46342b981c30a36 0x1f4c5e88e510672 0x2c3c31087430ed2 0x1e4c50883550dfa))) (q (q (w 0x16a44cd857d0a4a 0x1d4462e84fe86ab 0x284c08583f30b4e 0x15cc45d851a98bb) (w 0x2f4412b83390a37 0x14943108e670fa6 0x32b4380857d0a52 0x1c9c35e899b1db2)) (q (w 0x16a4656835b0e02 0x3ac462e8ed90afa 0x3e6a19cc52506aa 0x33bc0e343559b06) (w 0x1b7423c45738b4a 0x17743d987b70842 0x146a210c7950b2e 0x2ae29485250156))))))) (q (q (q (q (q (q (w 0x2d8228dce0120ad 0x374438748bb8526 0x28442cb8def1426 0x31761298dce8e1f) (w 0x37c44f08a132319 0x373c32782470ac6 0x36c0d049e18c42 0x1aaa06dc20103fe)) (q (w 0x68638382b30a22 0x11bc75c80eb1259 0x3bcc5f04511885e 0x1c1e4b583ed20fe) (w 0x31244a28e531259 0x24b25f0c97d1e32 0x456489580eb049a 0x16347328a6699df))) (q (q (w 0x11fc07085a50e86 0x16360948f4b10be 0x4526f7c7430b49 0x6440e64e0181aa) (w 0x16842178dcc8323 0x1d241aa4dcd8f6e 0x1eec3db86db1ccf 0x4812779d2031ce7)) (q (w 0x44c3dd87b719e6 0x1c2c3924f19874e 0x43ae87e894c9feb 0x2fa895c57d2305) (w 0x193c12b80270ade 0x44ac38c8cf3196a 0x27d42d3857d1b9e 0x1dea25aced9096a)))) (q (q (q (w 0x1b04698856f8e7e 0x1edc33a9204a257 0x472c6fb46758f76 0x19d42b74df79e6e) (w 0xf84401456f8f6e 0x19d63b6836f1e5e 0x3aea401ced91959 0x47b44ca4ebb8526)) (q (w 0x10bc8708fa09e5f 0x454e29c86cb1462 0x99c14a8eaf0cde 0x3cbc4c987590cba) (w 0x410c8f68eb3129a 0x4592797c97f0f7a 0x39da6d4cda92422 0x454c65d4e7788fe))) (q (q (w 0x253413382951d6e 0x29547d051539326 0x24ba8b2c95522b3 0x459473891dd22b2) (w 0x42ac6ca51598f26 0x29748ac89b1127a 0x4566653879306f2 0x1b2c295907b1461)) (q (w 0x1ce476b866f0b2e 0x45944bb826706ee 0x1e4c3318eb312aa 0x25224aac759194e) (w 0x1e4c52a4949a3ee 0x19cc80587e694ab 0x1cec1bd837d003a 0x99c7d088d70732))))) (q (q (q (q (w 0x13544a48ed78d6a 0x2554738847f14aa 0x2526797915322b2 0x25244d891f712e9) (w 0x2526797915322b2 0x12fe3e99085097d 0x1a944ae90ab0dd2 0x329c3c98937129a)) (q (w 0x42b44b249559fba 0x24dc38289b1994e 0x264c7ee895520f7 0xd048338c1a92ab) (w 0x10bc63984db057e 0x15d44fd87b70d96 0x1d5c3c982171ada 0x419e4a689370d5e))) (q (q (w 0x12fe3c990ab097d 0x25bc1c584bd2355 0x1bf44518acd0a56 0x12fe3c984bf0dfe) (w 0x1a1c364906712ba 0x1ddc4c88955194e 0x32b2833cf2f1292 0x1b244b287270dfe)) (q (w 0x136c23f83411ce2 0x2c3c3db842f09ae 0x1ddc10b8d6d0aea 0x2644833907b0f26) (w 0x14aa833cf2f1292 0x114453b88b72286 0x419c4ba89630eda 0x25244c88f2f12aa)))) (q (q (q (w 0x3aec4a64949994e 0x10624aac7590d5e 0x40c47bc8fd32032 0x33342fd906d2402) (w 0x38947d0899b06f2 0x5944a686b504ce 0xe443d089951d16 0x213c4d54f2f86f2)) (q (w 0x3cbe1c889551e5e 0x21cc53f841909ed 0x1924671885302d6 0x367c48f820b192e) (w 0x19743d0893712fe 0x32ec29c86cb0d5e 0x25344cd8eb704ce 0x3292439c5a91dde))) (q (q (w 0x367c489892d22b6 0x32964c6897d1caa 0x192c67191451a4d 0x247c10e80eb192e) (w 0x25fc72a8d9f120a 0x197465285fb12de 0x32ec29c86cb0d5e 0x21cc4a68eb704ce)) (q (w 0x32966928fd290e7 0xf8c8d98b5505d1 0x26544b7897f1d16 0x16a477783911336) (w 0x395474542e990e6 0xe444ca896f12fe 0x3cbc4c882e910e6 0x2352174c9931292)))))) (q (q (q (q (q (w 0x3b847128fa101c2 0x1912439c37912ae 0x1f2c56b8555064e 0x122c5738c891396) (w 0x255485888730bf6 0x338c689487386f2 0x85c6b68ac5150e 0x99c65d89370922)) (q (w 0x235632e86af129a 0x1cec4aad0b11e3d 0x10fc76b8c5492af 0x39481f4b558446) (w 0x2d5453f8d2f003a 0x3adc14a8cbb0a72 0x23540e8894d04ce 0x1e84357899b0bf6))) (q (q (w 0x33fc3fc8ca491ab 0x2b1453f81331e0e 0x2b4c72f8217025a 0x17ec64487a1127e) (w 0x329635a875916aa 0x34964998d911229 0x34946c8d18f1705 0x3a2c0b28947085e)) (q (w 0x2d542fd8391194a 0x2abc217894696ab 0x25bc745814702ca 0x266c4a68b55132a) (w 0xe444a4887311aa 0xba64c9899105d2 0x8e17883610045 0x1eec3a4811323d5)))) (q (q (q (w 0x25fc2348a510696 0x1d5c4a686b512ba 0x2394790434b85d2 0x23562f3864c90e7) (w 0x21ca4a3c34309b1 0x3fcc26d47e58fca 0x325c443867309b2 0x88c783864b1d36)) (q (w 0x3ac42fd8c89123e 0x25244a6895d1336 0xba64c8834b05d2 0x264a1a5c8e509b5) (w 0x17c3f542e985d2 0x47848f185231a4e 0x3c1c64b80eb02ea 0x25fa439c5fb0c96))) (q (q (w 0x2a524a4c3912086 0x1632557c49d026a 0x1db4904458d89ea 0x85c7024b5592b2) (w 0x349615f8eaa994b 0xc9c2aa8d8f0a11 0x2cbc1df8ad70d22 0x122c09b89cb0f96)) (q (w 0x32ea6c7c5fb1cba 0x136c8f287f9072a 0x282c2218e289c0b 0x25d272ace9b1a4e) (w 0x24f45a08fdd0eda 0x24f272ec4cd0b52 0x34a44ba90ad1fba 0x34a622888030dfe))))) (q (q (q (q (w 0x192c7838c971ca9 0x3ee272ac5fb1912 0xd2a72fccc923c2 0x49c7504e9b8ce6) (w 0x397c0028001052a 0x316a72fcc891d36 0x135c24287c31a4a 0x349632e875709b6)) (q (w 0x32ec2d882c1183d 0x3324365816f02ea 0x349421788e50f76 0x397c302860b052a) (w 0x251e2478946852b 0x17c43c98d950165 0x80c06d82d89a4b 0x15942c085610c96))) (q (q (w 0x25fc6cf90f10aea 0x1d2436a90451e6e 0x11fc52087950f2e 0x17ec69887850f92) (w 0x11a44ae40dba41a 0x3a864bf8a411d37 0x11a472240db81b6 0x34c4520874708da)) (q (w 0x36c1744eb78daa 0x15d41a0872481b7 0x80276bc64b09b6 0x160447188df1406) (w 0xf5a2b0c5650ac2 0x238c46f88e91406 0x11e487b832f06c2 0x8ac2b091c70e4a)))) (q (q (q (w 0x1ba476b82030452 0x3c443e28a3308fe 0x3cdc4cd85fb0f92 0x13341c8904509fa) (w 0x1cfc36a8f331c26 0x1e543cb87850e92 0x11e6520842f1a62 0xeae62383ab0b49)) (q (w 0x88c47f8dd11231 0x1f143748ed70452 0x34c43c287490daa 0x48342fd8a41085e) (w 0x3054401447988f2 0x246c48a88f91406 0x1ba476b82290446 0x17ec5c187c51466))) (q (q (w 0x11e475883ab09fa 0x1d243c2842f241a 0x1b546988a410e7e 0x15862fd864888f3) (w 0x2644174847901b5 0x1db453b914281b7 0x11e672390fe85d3 0x25122b2cf791fa5)) (q (w 0x874105890517f2 0x26344b58eb1125a 0x93c1f184f09467 0x23e4812835d17f3) (w 0x82c10882d9206e 0x30a4236846f03a2 0x30ce0a38c32982b 0x1eda623c2b51c71))))))))) (q (q (q (q (q (q (q (q (w 0xa4c7934e47a40a 0x31d623f8c749daf 0x88c26d8ff31781 0x3c8689781e09dc3) (w 0x8a4846889b0fce 0x16d408e8a87091e 0x3c342f74f2f8b1e 0x3e8487088d68bdf)) (q (w 0x1847df4f0d84ce 0x3fce7bc8ff69f73 0x1fac7f989f11ed9 0x1846404ff39ef2) (w 0x3fde0308b509903 0x169280cc7e31149 0x30c511806918ce 0x32cc053808f0116))) (q (q (w 0x23dc082909f06c2 0x14aa511c92d128a 0x40de2c390318b02 0x80c11588f71446) (w 0x15ca822cd6d0c96 0x80c29385970332 0x35b43259045128a 0x8a2b9c92d020a)) (q (w 0x44243234023814e 0x396c40d50458c92 0x419e2fd8bdc9037 0x41ee221834909b5) (w 0x1bce3e2832b0de5 0x3a84fc7331396 0x178432450e18066 0x8a448250f18be6)))) (q (q (q (w 0x43fe31f80daa1ef 0x442626680b31375 0x44be39386fb1acd 0x44ba8a9ce6d127d) (w 0x2ca897c64b0aea 0x456e4cd9159899a 0x25128b2d0431335 0x40a489791838416)) (q (w 0x456c35e91ed125a 0xfe41b78a9d22ca 0x39b449b5165a1fe 0x43fc8b28aaf231f) (w 0x460e8c1892ca2cb 0x80c1fc8e6d20e6 0x6bc0d6885ea0e7 0x468635e912e835f))) (q (q (w 0xdbc54e907322b6 0x1612839d0ff07f2 0x9ac1cc839b01de 0x221c50588770f6a) (w 0x264c6d08c971116 0x359c8c7831919aa 0x13343d08bdd1e0e 0x3f4a2c2c3f918d6)) (q (w 0x6c0208a350416 0xe741cd85b30192 0x11fc59789cb152a 0x80c27984f1085e) (w 0xfe40b290730b0a 0x459431f82d318d6 0xb4c4ae90ff06de 0x1f2a2c2d0ff0c7e))))) (q (q (q (q (w 0x31bc49947b5893e 0x80c2668c151cda 0x21dc6f582d890ef 0x21de10183f91cda) (w 0x24b449387051229 0x28d67ee897e8e0b 0x2b2a60aca451319 0x6c18e82fb0902)) (q (w 0x217c1cd84db09ae 0x24b26d0c3790eb2 0x1d243c98deb9ba2 0x3684217843f0f6e) (w 0x3de41bc8f6d182a 0x329c856895ca0e7 0x28d449b899b215b 0x4792839c58520e6))) (q (q (w 0x1edc18c842f200a 0x24f411189152346 0x46340cd5005926a 0xe6c00d8fd3034a) (w 0x2c3c3db842f10be 0x1e4c1bc87590722 0x15cc2ba8a228337 0x80c4c682230456)) (q (w 0x88c75889148ae7 0x4012511c9351262 0x1d640b287930336 0x3f742b9900586f2) (w 0x41cc7bc8585182a 0x288a2b9c3791eda 0x15cc51a899b215a 0x25fa2b9c58520e6)))) (q (q (q (w 0x15ce2b985851b1e 0x39c45a0876d12ed 0x18fc2d4879311d6 0x24cc3b68b4091d7) (w 0x130c8d14a23928a 0x28d64998a23122a 0x42ac48d90970775 0x2c3c1ddd07711d2)) (q (w 0xba4228895a91d3 0x1f5485b852b0166 0x43fc4c6896d194e 0x18fc72e89b685d3) (w 0x25f4738897688a3 0x4794697866c8fab 0x16cc09681330e6e 0x114442b854b0b72))) (q (q (w 0x1e840e884830ff2 0x3c1c32587590722 0x11fc62a831d21e2 0x15cc174843f09ae) (w 0x9b4297412d8b0a 0x338c68e8cbb0cda 0x41da099c7590cba 0x14be4ba89b7161e)) (q (w 0xaac4dd8b0f1e89 0x1f541f38f85028e 0x4b4511852f0266 0x10fc62a84d708fe) (w 0x18fc2d487a121e2 0x16142b982e921fe 0x4b6783864b0722 0x4ce32e8ce310a5)))))) (q (q (q (q (q (w 0x25d44db91f308a1 0x3a5c09988a488a3 0x29643a18dea8267 0x1fe465d47d587a2) (w 0x135c26c83931082 0x25bc1f387d508fe 0x1cf408b837706f6 0x4cc2c785cb0b6a)) (q (w 0x1d6487f87a10cba 0x4ce3258f070c92 0x2e523eac8eb12f9 0x136c858826b05fe) (w 0x1234241908d0fc6 0x23ae45388a50eb2 0x135c2178a111335 0x192c3d08e9711d6))) (q (q (w 0xe4432481d108a2 0x15cc2c282e9025a 0x26ec8e78a1091d7 0x45c2808a59a176) (w 0x23ac2c785b50b66 0x114409987d507ce 0x15cc17490ff03a2 0x114609683910b0a)) (q (w 0x2512297c52f1279 0x15dc2f747d5946a 0x2c3c382822f0776 0x192c4cd87a1194e) (w 0x29621ddcf070c92 0x45c280896f07ce 0xeec2c785b50b66 0x114429781330faa)))) (q (q (q (w 0x43fc31f85a9025a 0xe442c2857305d2 0x266c65388e8825b 0x85c111822b0faa) (w 0x16a41c8812d0406 0x15cc17490ff0c7e 0x2c3c5aa412d8b0a 0x42244b7413392d6)) (q (w 0x4ca174c10b1336 0x16a4174896b215a 0x30fc4ae41338c7e 0x43fc096813285d3) (w 0x17ba096c5730b0a 0x25fc7108491150e 0x4ce783864917ba 0x315426b831d10ad))) (q (q (w 0x7821ddcc97087e 0x20ec44c908d1a1a 0x78640a88170fd2 0x33dc39e868b1689) (w 0x78409c80c9019e 0x16d42d9848f0082 0x163c3c68a871dee 0x25fc64483bb0bde)) (q (w 0x2f740b287590266 0x33e78386490c96 0x2b145438cff10ad 0xd2a099ccd50922) (w 0x42c51b831910ae 0x2f7464b888712ba 0xaf4534864b1e0e 0x1e84067897f1912))))) (q (q (q (q (w 0x4b487f85850ae6 0x246c08b8a748273 0x3be451b85b508fe 0x17bc4ae858f150e) (w 0x33c53481391472 0x1e845ee86491e0e 0x15cc2c290ff057a 0x4146d940cf825a)) (q (w 0xf9c0a388ed123e 0x88c115893712de 0x33c4bf812d842e 0x33e2c290ff0ae6) (w 0x464a09cca99030d 0x23b448f83e700ea 0x51c6d941e192de 0x25bc476893707ce))) (q (q (w 0x10fc077885e8697 0xdbc54e88768777 0x1b546f2897e88a3 0x15ce2ba852f8d86) (w 0x16167098d8f1335 0x25fa297d0ff0a5e 0x1f5606791650b0a 0x5a483c8091001d)) (q (w 0x11bc7e481cf0392 0xfe449b891f020a 0x10fc7e78a5a8123 0x42407c83a1001e) (w 0x215e710920c902b 0x384c4438fd11335 0x215c1a58577069a 0x257462a843f09ae)))) (q (q (q (w 0x3c1c2f088151c56 0x19243ea896f0ae6 0x205687f80cf0c96 0x384c4cd8bdd0265) (w 0x469a099cf070c96 0x4cc49b814721a6 0x205448f86c30267 0x192c4b783e70ae6)) (q (w 0x33e3ea80cf21fe 0x24dc1a588711551 0x82c110896f12fe 0x23b40458a988417) (w 0x11bc0f081cf12de 0x24410a891f020a 0x4b4101897f0416 0x24687f87d5019e))) (q (q (w 0x3794390856320ad 0x1b0c0f0c36f019f 0xb4c4bf420b8daa 0x38ac4b7434b92ba) (w 0x3f8a2b1c95d0742 0x41f44b54573825e 0x17ec60a47d585a6 0x215e240883a902b)) (q (w 0x17c46ca91592095 0x24d243bc7930bfa 0x249a474c9332092 0x23ae4c38223227a) (w 0x23aa51bc3f31df1 0x23ae3c98d95210a 0x305252cc7470d55 0x296e3c98d9522b6))))))) (q (q (q (q (q (q (w 0x420a534cd250121 0x20644ad89350216 0xaf431f8a690faa 0x17f42fd85f121fe) (w 0x1d0c75347d58122 0x28442178dcd09ae 0x17c41bc87590f26 0x264a40cc7d50122)) (q (w 0x1cf444882ef2162 0x32742db84810d1e 0x40142c8812f1dc6 0x1d642f985fb0f42) (w 0x24dc4758cf90fde 0x17c440c84cd0bfa 0x384c3ea83790122 0xe841f99082825f))) (q (q (w 0x17c487f893712ba 0x4be09780910bfa 0x266a3eaca37123d 0x4be04885fb025e) (w 0x20664748e6d12fd 0x288c51a847f1c1d 0x13342fd863f0b52 0x17f409788190722)) (q (w 0x224687f80910be2 0x17c40978d3912dd 0x4b417488910122 0x17f42f890ff1032) (w 0x17ec4cd812f0122 0x3943f540918122 0x17846b2412f81da 0x192478385b90a96)))) (q (q (q (w 0x15e446a42e98c96 0x1fc403382e91e82 0x4c0718aff0fba 0x22e46bd891885d3) (w 0x2474538895a8bc3 0x3847e582e90bc2 0xaf43d0816f02e6 0x11e450845e18252)) (q (w 0x291448285e1043a 0x2b2a23cc09121fe 0x121c24082fb0fde 0x135c1cd890d01ce) (w 0xeec21f916110be 0xde43ac822318aa 0x3de452a8da08777 0xe44745890d0fde))) (q (q (w 0x2c0a2f0c09108f2 0x23e42f087f18be2 0x3a2c1dd8fdd11f6 0x178604884790722) (w 0x19242da858f1d2d 0x16ac80948198c96 0x17cc3c886f51736 0x232c45288190bf2)) (q (w 0x3c243ee87d90fce 0x39424384811f96 0x3d2c0b983c301da 0x1e842f081291b16) (w 0x1d643de90ff057a 0xe4474583bb06f2 0x66a2f0c09108f2 0x24343f78abb099a))))) (q (q (q (q (w 0xe4474585e10452 0x1fc47bc809108f2 0x17841148abb11f2 0x11e41c88e8b0776) (w 0x42bc47d419b8122 0x24447f84791fba 0x2d426d43bb8336 0x192442e8f1b0366)) (q (w 0x2d60098f790c96 0x43fc15e87a105d1 0x29c448a41b382e6 0x44f448c45e19262) (w 0x17843c99085215e 0x2d42f88fdd0366 0x4a46c581731f96 0xaf423c819b0776))) (q (q (w 0x29c447c40b5a1fe 0x2d4114822311fe 0x2d604884790336 0x3fcc10590b31215) (w 0x2f7487f8c970a46 0x2d448985fb1e0e 0x1cf20cdc3790122 0x172c77b85b30d16)) (q (w 0x24340cd85ef0b1e 0xe443ac83791d16 0x3c1c3248bdd0f42 0x24405a89130bf6) (w 0x66c8a488fe8337 0x240c87f8aaf11f6 0x24405a89130bf6 0x3c1c2c78a288337)))) (q (q (q (w 0x16e42da864b0c92 0x3d2c51d8cec8367 0x8cc0e4896b032e 0xba4496846f145a) (w 0x6cc2fd8eef131a 0x5cc0708fcb0026 0x1e840cd812902de 0x2d487f82bd0b52)) (q (w 0x6ce04889048337 0x43fc1ddd0291319 0x3bfc0768a9288f3 0x1e4602185550d22) (w 0x1e4451583bb1289 0x16e47bc90ff057a 0x2fa414f43bb8252 0x28ac2aa8691213e))) (q (q (w 0x43fc15e83bb1466 0x16e402185b50422 0x44451647918252 0x25144c6892d12d6) (w 0x1fc644188368fdf 0x393c71783230f21 0x6cc0cd8129016a 0x11bc8f88f4a8f23)) (q (w 0x263449688f70fde 0x84411387910bf6 0x66c10181b3043a 0x24320cdc0b521fe) (w 0x1f2c2d986911cde 0x17ec2458f811396 0x66c05a90ff1226 0x37a44cd47918122)))))) (q (q (q (q (q (w 0x2d40cd87911033 0x66e1018d32816b 0xf6c2398d0f1599 0x1a4a3c8c76d070a) (w 0x3be22d5c7370b56 0x3a2c059489187b6 0x16440768f1a8167 0x14142da816f02e6)) (q (w 0x24405948a58b72 0x256433a895a8167 0x2ce05a90ff0166 0x5bc2c780ed1ac9) (w 0x22e678386490b6a 0x181c4e785031e1d 0x226479048d59ca6 0x1284433886b0fba))) (q (q (w 0x49c08e873d06f6 0x16d42d9832b0d16 0x163c2e58a871dee 0x11e45ee88731e1e) (w 0x3c1c46a8759126e 0x2cc3d0864b0c92 0x2ce4ae80b50366 0x2cc0488e8b1329)) (q (w 0x21ae05a896e8167 0x299c8a190f31681 0x2844217895108fe 0x133431f85a9194e) (w 0x22e244cc76d0366 0x5cc2dc85770072 0x2b22452c64b114a 0x43c40ba8d2700be)))) (q (q (q (w 0x3c3a45cc50301d6 0x1cdc2c78a0519c6 0x226644c886a91ab 0x164442e48e98166) (w 0x16e4009803905d2 0xba60b9816f0b6a 0x264c36186d50e45 0x136c39e83411c0a)) (q (w 0x3cbc24786e90d16 0x266c6448a871dee 0x16bc09387590aea 0x47445c8f0f0b96) (w 0x192c78382bd114a 0x172e32487a10a06 0x5e5a8826d002d 0x16cc0d985cb21fd))) (q (q (w 0x192c78387a111aa 0x3b822e5c1b30c92 0x43c472a888719fe 0x2572345d0671e0e) (w 0x172e05988e90b96 0x3c3c5438acf1ded 0x419c72d887311a2 0x172c4b288e91376)) (q (w 0x2cc32586491e0e 0x24474581b30f42 0x172e05a88768167 0x25a42e584791ddd) (w 0x17c405a85a90f42 0x11e644c80b30bf6 0x2ce23c8b6b0165 0x1eda23ccbb312d9))))) (q (q (q (q (w 0x11e63c984790f22 0x19b4671801f2209 0x34a43ab865d1976 0x42bc2f0401fa1e2) (w 0x384c4fd86cb003e 0x2cc23c8391194e 0x6cc09190ff016a 0xe4415e87a105d2)) (q (w 0x6cc87f80b31e0e 0x1b6c055852a803f 0x3b643dd87950676 0x452c1b78a511ace) (w 0x96454d857508d2 0x45241948eb100fe 0x16a44be896d08d2 0x2d404890ff0c7e))) (q (q (w 0x38d48a5407f8166 0x35c49a409188d2 0x2ae1ed81170246 0x2cc06bc09112fd) (w 0x1fe343807f21fe 0x1fa055c0910155 0x29d4566401f803e 0xf6c217895108fe)) (q (w 0x9d460b87b680ff 0x21ac1ed807f1622 0x1e8400f82e9022e 0xe440d990ff057a) (w 0x21c4526401f8166 0x25f44c68f4918be 0x12fa194c4791dde 0x17f449980b3194e)))) (q (q (q (w 0x314225fc01f016a 0x2c4407082751612 0xf6c1c28791111a 0x43fc05984bf0b97) (w 0x12ec86344bf8366 0x2c4407f8275001e 0x3d246b9807f111a 0x12fc777897d07b6)) (q (w 0x16a400f85fb0652 0x2cc0d980b521fe 0xba409191d0803f 0x6cc87f82bd0f42) (w 0x2d44bb80b30722 0xdbc8d0407f803e 0x7c05a897721fe 0x3bdc195881a8653))) (q (q (w 0x1e843458f0f150e 0x19243259067003e 0x25f4194896d1e0e 0x1fe0d980b500fe) (w 0x17ec2fe91d112f9 0x2cc05a897700fe 0x2444c3407f803e 0x4544285898c8653)) (q (w 0x11e405583290556 0xf6c00f81b3016a 0x2842055c0b321fe 0x1a2c4dd40b58f22) (w 0xba408b90b9124e 0xe4415e87a1016a 0x224400f81b30156 0x2ae87f80b300fe)))))))) (q (q (q (q (q (q (w 0x3bbc4dd8d732171 0x3d2405585fb0b96 0x6cc87f85a900fe 0x66a00fc01f0166) (w 0x8a487f897f07c2 0x7e43581b3003e 0x1fe3de91592085 0x456c4b540ab8d0e)) (q (w 0x2abc49b40b38d0e 0x43fc736896f016b 0x25fc05580b3120a 0x2ae05580b28337) (w 0x2ac4ad8a5b1319 0x2ae0cd85f10bf6 0x243203fd1ed00fd 0x2abc4dd419b9d16))) (q (q (w 0x3bbc8978977127e 0x1ab42d4836f1cda 0x1fc87f819b003e 0x38ba055c97f0156) (w 0x3bda0d9c1290776 0x15d42f787270dd2 0x192c3248f0710e6 0x266c4ae85fb17ba)) (q (w 0x1ab487f87a106de 0xba603f80ab003e 0x3d2c0d9849d1319 0x256c4b68815148a) (w 0x4752055c0ab05d2 0x1c9a0d9c01f1c26 0x17c426c83411d3e 0x1bdc7388d9508fe)))) (q (q (q (w 0x2ac00f86ad0366 0x363c78542e98f26 0x25ba194c6872386 0x2dac32585750a5e) (w 0xba400f80ab0652 0x25dc6c789ba8653 0xde482a899a8777 0xeec4b7801f0d5a)) (q (w 0x11e6055832905d2 0x259425fc48b1e2d 0x1ab423c895912d6 0xca417480ab003e) (w 0xba63de89488157 0x43fc8ea863d1209 0x2d2194c01f0d0e 0x266c8a484798bf6))) (q (q (w 0x25bc297d0ff12fe 0x475400f45cb85d2 0x6ce34381b28bc3 0x6cc19488190b95) (w 0x24120d9c96f0156 0x17ec89743298696 0x25b44be897706de 0x1ab487f82e90a5e)) (q (w 0xd2e0d980ab003e 0x24da297c9b12375 0xe4429790dd1fba 0x1ab425f899a8a5f) (w 0x2ac29783bb003e 0x2ae4b7834b0366 0x45640598e6d08f1 0x43fc4ae897f120a))))) (q (q (q (q (w 0x17ec55791528167 0x25944c391090336 0x247a059c0b321fe 0x2cc10e897f1b3e) (w 0x2ac2e585e10daa 0x3bbc05a40b392de 0x16a403f8e6d1336 0x2cc745897f21fe)) (q (w 0x18fc1c8832880ff 0x1fe87f807f016b 0x1fc512845112d9 0x43fc15e80b51d16) (w 0x261203fc0b30156 0x24ca05ac93d2292 0x1fbc5ef896d2292 0x874108839105d2))) (q (q (w 0x2cc03f816502c2 0x2ac00f86ad21fe 0x7c2c291d480ff 0x4b448040b380fe) (w 0x1fc87f80b30452 0x2bf438240b38156 0x24dc1bc90551336 0x88c00f86ad12ba)) (q (w 0x1fc4b78687042e 0x24020b0c0b30156 0x2aec86e89131dd6 0x88c05981610faa) (w 0x2ac87f807f0452 0x25fc36a81e080ff 0x7c35690ff0bc2 0x163c8e68ef68157)))) (q (q (q (w 0x3cc41b7897e8167 0x1ab44ec814b001e 0x5861f390a10556 0x66e401835b23dd) (w 0x16a40b080d71d15 0x43fc03f80ab003e 0x2cc789864a8157 0x10fc26d8cff1912)) (q (w 0x88c83389950ac6 0x4ca06bc99b0bf6 0x1ab406b891f025a 0x266c2fd83e7076e) (w 0x1fc05585e11c26 0x28fa06bc01f21fe 0x21bc39182fb0dd2 0x15d41a08cff1fa2))) (q (q (w 0x136c26b8523110e 0x43c4833864b1e0e 0x1d64111843f1c42 0x2cc4ca412d8bf6) (w 0x19243258f071e1e 0x4b487b85fb20ce 0x257406b8e131336 0x2ac00f86ad0f42)) (q (w 0xb7a055c5e10daa 0x1184566909d0546 0x2ac1ed827b2152 0x7c35690ff0bc2) (w 0x118c4cd40ab80fe 0x2ac85b801f0d5a 0x453200fd0ff00fe 0x261203fd14f0952)))))) (q (q (q (w 0x47fc53c894b18ae 0x315c47f40aba1be 0x31ac05588fd1216 0x2ce8ff897e8157) (w 0x240c4858a2f1439 0x36c3d080ab0166 0x3ad448b40d7803e 0x9540b7817301d6)) (q (w 0x25f2096c1650406 0x13c423f84ad1e96 0x25745a18a4f025a 0xd7c41a82f1184a) (w 0x1ddc20380db1ace 0x35e6bb80d702ca 0x4b64c28c5712b5 0x35dc63580d71296))) (q (q (w 0xd7c7528e6681af 0x4ce401897f14a2 0x253206bc0db01ae 0x35dc635895d233e) (w 0x6ce00f899082c3 0x1c046ed82030809 0x1dd408590df0afa 0x122c6ef892683c3)) (q (w 0xa544ba42e99f0e 0xba44bb891b0436 0x2414217819d129a 0x1ddc0f0840918fa) (w 0x35dc0d98eb1099a 0x584401831902c2 0xd781ae 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,220453289377796),(11,287233524912201888927156740101),(15,139096341880919),(17,62871669679760696973426833),(22,13154689157),(29,8412530502476195242009),(50,885524789128048197636),(62,92369178460297),(63,574474000815771167788012716168),(66,1139547607875887272),(67,247720521641435143),(72,1139516820879220905),(75,571992890830938144),(76,468396903785209861),(77,14942047361034562379782),(85,42041460313215022600394341774495580184),(87,67103020661321796974485639),(88,71938724074897649618436126),(89,139103321661504),(90,76472970621167354853720094),(94,62870046294216368882516103),(103,76473265998789106793316521),(104,4612208486566060204064),(105,572024229395554366),(107,626467786062469262279357440087),(109,1139533862302326871),(116,2341742960457992727862894851436030159323635737),(129,6789217066326187810969),(131,1031424932129742981),(150,626466575734480888977963876393),(151,1842001386330562566),(153,9335097461770009616448),(156,6789226061979496546436),(176,9335088454567734870137),(180,846764701547470995),(181,4575283473772683313201),(200,4422043195277604745055464609431692),(205,9335097463418136207529),(206,5132063716900431783532682330226713),(208,9076838540037728886919),(209,118210654806173),(212,7932969250889076744342),(215,4464530930843183751197),(216,1918587497101152796676),(217,139103254290519),(218,292760367212527647),(219,3914970556439454084048032953999380),(221,69826370846779),(237,3837377657284981891077),(238,3468267126628559265811),(239,81915763957782),(241,727940178971584252433408524311),(245,8227964015537009361036),(247,139101174227101),(248,563003285842878496),(253,9408839381174900383916),(261,139103590424745),(311,5922750837791199965689772211765252),(330,23111410902328956731682953518650158926012814172185),(336,30829748465705265861550086),(353,563007134804353069),(354,67103020796430335752716433),(359,1008928926440464542),(361,1008912431551160473),(364,711654512695975969),(375,220455974060076),(388,1139537714687148200),(390,2821381865609671330480581530666603209793798231),(399,74356870862035935812698271),(402,30239925592079),(408,105015844151468),(412,626466576952087636818537726039),(414,74357461319992923332534415),(418,247725469846462489),(419,292768063793922065),(426,15302541516),(435,106115355779217),(449,562985691508899871),(455,4464382312055480492057),(460,32988905898004),(464,10268876852),(465,5132006767426203655235171515703448),(469,76473265985267862752174261),(476,522450546083667988),(486,855785096552431766),(490,1761301),(501,16711606425),(518,76473155142657889380139156),(521,14610114074992051601452),(523,108312969494662),(524,468400752277233669),(528,9335052420823718985884),(530,572025878662783005),(532,1108009767241474203),(554,102266461061265),(555,7637744768021773295756),(593,544992186538844167),(595,38083487868852574695555102),(597,106115691282591),(598,140200686117036),(602,5132026578699253222124434551406740),(605,105015642783903),(613,1144019320927789214),(616,314467297753792344709077827590),(645,571983915489803958286568579094),(647,74357129229057803783684231),(648,5152358495325046923287497732931609),(653,139105067114665),(655,7121262967098327400502),(657,224306412503116),(666,1040449725315408017),(670,4021840609816753848364),(672,16980254925),(680,9408947485158948462749),(683,38387453479846891496267846),(685,869299194305118377),(686,7121289991448763277457),(688,572010485164728352),(690,232759023551496071958751133700),(695,139104932896956),(697,1787976884513071108),(703,1013431975841890449),(710,5172640883164270448118369360453657),(713,1751949738842415122),(721,115458654150789),(725,4058752127208572772435),(734,122060220711062),(737,4279914870218672021529),(742,572025876515348512),(743,1801492083522560018),(744,1148524020469325969),(745,572007736318550042),(748,5152286701149998147341654684778638),(771,50033617788953),(777,4021840617514677665836),(794,9076816018191838306482),(796,1071984270166769830),(800,4021840617514879008812),(802,4095636594410358423596),(808,1286291),(811,123709488226464),(815,216060880781411),(819,468430992672219143),(820,572024229395554336),(821,76471494859125663271723153),(825,1819489987478298665),(826,1148557006153900201),(844,4058752127206894788649),(845,131407277514886),(846,631424986496493030499767738546),(850,495452590638030889),(852,1482899),(863,70126220505415531538866201),(882,8449626711987856973988),(888,571992890025566240),(889,110621398517228527652814911),(899,628950011636268195005690224662),(900,9408965512752537133215),(902,16980230270),(903,77078356066364232488550553),(904,9408979023550479843512),(906,1040451374381850759),(911,1071984270032773325),(918,68725651431484),(945,2040039),(958,136905708314808),(960,314467601055266492132563820548),(974,122105234316143551899140102),(977,1044962122311065775),(978,1148539963723669685),(986,572017632124198943),(1001,140203706269886),(1004,213856219611140),(1005,571987391796207641),(1006,216055242866692),(1007,1466516),(1008,1121500773102297223),(1009,213858904293420),(1010,14905261975772418277405),(1011,222652312633348),(1012,3318039),(1013,224851335888900),(1014,7748447747163028619411),(1016,2679079),(1017,3252489),(1018,3318025),(1019,3350793),(1020,4575283464424686755886),(1021,9408947493957323702462),(1022,3285261),(1023,314465183056012789434441646124),(1024,572004985794387999),(1025,16980025518),(1026,1148553159809441964),(1027,3318031),(1028,3350799),(1030,1148553160883183793),(1031,3252501),(1032,106115154485405),(1033,3318037),(1038,869283249036443676),(1040,34088820334614),(1041,3350817),(1043,3219749),(1044,3252517),(1046,3350821),(1047,869299194304913553),(1049,3252519),(1050,1139534413736378525),(1052,3350823),(1053,216057927548972),(1054,14646976032994075500562),(1055,217707194990636),(1056,468430992873758767),(1057,222105241501740),(1058,224854020571180),(1061,1837515932202229766),(1062,3285297),(1063,9372085527155850346583),(1064,179774043832364),(1065,213861052039244),(1066,563003286043754525),(1067,14499433610549794291756),(1068,220458121805900),(1070,1918587496001439842308),(1071,544968543952085012),(1073,1139536612759666865),(1074,103908211408928),(1079,3350847),(1082,463904850170945558),(1084,572025878461554743),(1085,3318085),(1087,14905541204448148529184),(1088,3252551),(1089,3318087),(1091,222657145061452),(1092,1824007332880343058),(1093,217709342736460),(1095,1837518131762454546),(1098,1035946122063691804),(1099,9408708775685859303581),(1101,3318097),(1102,9372080983420290474079),(1103,4989925902356012958122069815664660),(1104,139104999669933),(1105,1139548157161939118),(1107,3318109),(1108,609133602644441514852582883474),(1110,77078097870501145153880262),(1112,8523251547150365327510),(1113,192970331111500),(1115,2072795),(1117,3800421130838347161625),(1119,4464598510126361813012),(1121,1148553159809269919),(1124,140204712927380),(1127,391848905400557599),(1131,3837377668281373466665),(1132,140202833862860),(1133,1134992872366907445),(1134,125352446599209),(1138,1819489987679600669),(1187,571992889958408224),(1192,436884902144081945),(1194,16782821947026167265237107175562993670),(1195,16783187047731402508026675650149801990),(1200,2250741493063529701382),(1203,1116976830227611700),(1221,140203236507838),(1248,292766964819157021),(1249,463924093772251215),(1250,689131017068421254),(1251,69827377741886),(1252,572025878461472799),(1254,108313439240333),(1255,436896997308620825),(1256,869298094323679385),(1257,3837386676579804168214),(1258,572025878662799391),(1259,7564052382712138514580),(1260,8523359633541422194838),(1261,21103522817663573781386730943262277636),(1262,1071984270166614182),(1263,287220224957064504800886964228),(1264,77077322967616467852689561),(1265,287220224957064504802296365062),(1266,837758051981418645),(1267,4422053097285802504870946904621189),(1268,67624126308374),(1269,572008833413799961),(1270,123709957578897),(1271,123710025072799),(1272,51682885394454),(1273,2056340),(1274,16980476052),(1275,34088551882774),(1276,391847256133115935),(1277,17114833132),(1278,1148539965200285846),(1279,140202162249881),(1280,572025879938170940),(1281,87421443301508),(1283,16980566252),(1284,8301863582922177691784),(1285,3320765255823988736044),(1286,7121271962204766388360),(1287,495453140528439366),(1288,17114833084),(1289,14094344345),(1290,16711614590),(1291,1783495277937418316),(1292,455608181404255965171851526174),(1293,140204712665269),(1295,140200551743647),(1296,9408668240539762811030),(1299,833201119059836952),(1301,572017632124526614),(1303,344403642885889655514194878990826494230615),(1304,140204713017532),(1308,84122639171612),(1309,106115355779241),(1310,544965795038658580),(1312,16980418748),(1313,563009333223759925),(1315,16711868600),(1316,16711688375),(1317,103366442524819),(1320,139104999710901),(1321,9408708773486836048025),(1323,1761428),(1324,9261373541367915528358),(1326,391848905400533023),(1327,8560329705973257527462),(1328,125358352932996),(1329,139104999612573),(1330,846764701413154949),(1333,123614657439076978249580550),(1334,105015844151461),(1335,16980222140),(1337,1139511323186667673),(1338,7010591510958125162646),(1339,140200551833772),(1341,725165861937872960),(1342,725163659088871452),(1343,9334520931187173957652),(1344,8301741982433502462088),(1345,85766269542453),(1346,1013428126947205270),(1347,69825498669118),(1348,7932928714642126086279),(1349,17114800312),(1350,9371806280889343991966),(1351,1144045712428294318),(1352,1148524020133863584),(1353,299612320325443395514253123604),(1354,572008835561537558),(1355,7932928714643804045462),(1356,100615582834820),(1359,4279937388216808874004),(1360,563017029805056045),(1361,522450545815232532),(1362,10000318516),(1363,4612235521360111607837),(1364,10268876934),(1365,97317584117820),(1366,125908175495301),(1368,571992890495352870),(1369,9260828538733800685597),(1370,86321931657350),(1371,6789122481387425824901),(1372,83023128215684),(1373,711652310518341665),(1374,201766424133708),(1375,4095636601008770613294),(1376,9408807852679108116639),(1377,571992890025443359),(1379,1148557009711120606),(1380,31133160660864922755940356),(1381,2140029502323630850052),(1382,139100905971886),(1384,522450545815232548),(1385,572004985794191385),(1386,4538421519069932724260),(1387,572010484829143110),(1388,1139532766213562525),(1389,34088551882790),(1390,139100905914525),(1391,122609975935006),(1392,628947895979257966596365402260),(1393,3837377660034230853670),(1394,100617327853740),(1395,571992890495377446),(1396,869295895434494109),(1397,8781695134059420057773),(1398,130857454665901),(1399,9408974512256620175567),(1400,1044962122512277637),(1401,140204578291884),(1402,4685909891719534927897),(1403,1764713253186938012756388855562244),(1404,869299744127836317),(1405,869295894964723869),(1407,218254266122244),(1408,9298230997419579277484),(1410,436871705521209361),(1411,201764276387884),(1413,4612235521359776161861),(1414,74355948497810652302508182),(1415,17114833069),(1416,846777897297813668),(1417,3763563672035219521540),(1418,1040433780048076967),(1419,571987392802840601),(1420,6936818032816711508108),(1421,468430989786751023),(1422,127004800630824),(1423,869295895300268177),(1424,106115557138606),(1425,103915996954781),(1426,1148538315596882077),(1427,828761849185280148),(1428,71333560125763489279221905),(1429,7121298997547969544253),(1430,981896879624298639),(1431,69825297104947),(1432,563003284902903825),(1433,563003286043729945),(1434,391858252256043033),(1435,1212499),(1436,9408947493956786569375),(1437,122602056810528),(1438,12953534641),(1439,5829635045886955806761),(1441,819741999438700567),(1443,30240126844950),(1444,391851654179504150),(1445,1044961022799282309),(1446,47833453846550),(1447,136904768413877),(1448,238708374114467845),(1449,58337681405931764137058461),(1451,117661570228391),(1452,62870636653085369849487502),(1453,563013731270230067),(1454,4612208486565724725268),(1455,562982942461566996),(1456,391851654179504153),(1457,86867257270295),(1458,40877493286884628375772194670289092628),(1459,7674624745369370738828),(1460,15369142405),(1462,1126035161940942995),(1463,6567757048903082606739),(1464,100615985537171),(1465,9408947493956987871391),(1466,7674552683927042113669),(1467,8080520668986331078804),(1468,3800308532600386084889),(1469,292764215905927199),(1470,127008492937366),(1471,563003286043746333),(1472,1148553160010948758),(1473,572024228724351007),(1474,292766963879641105),(1475,67626274054214),(1476,623979815286658158755778363540),(1477,1013428127618293917),(1478,1212485),(1479,123708951290016),(1480,14430011540),(1481,562985690770677785),(1483,572004985123282975),(1484,130857454641328),(1486,7121298997548305088657),(1487,1139547607070474304),(1488,9408708775686396182673),(1489,42041865968848337170699733649217478680),(1490,14905261979071758606377),(1491,1144019871287582878),(1492,963857191877664901),(1493,6936754982421794029713),(1494,1108009218089869510),(1495,118210789040275),(1496,118209782145156),(1497,1148557006153883817),(1498,79167588868105),(1499,106115557081245),(1500,42041865968848337170699733649217478681),(1501,8301904129064263073949),(1502,9076694401758298259591),(1503,38387490413869084560539692),(1504,436884902143983641),(1505,8781695141208258961583),(1506,6789217068524942598277),(1507,572025877991710751),(1508,869299194036609184),(1509,869295344739156125),(1510,76473781926588440723759145),(1511,869298094524858527),(1512,123709957988512),(1513,123709756727456),(1514,609136323133165828765366542398),(1515,1130504673687797908),(1516,16711999672),(1517,9076798001593969074199),(1520,42208120872932157422097660680019025945),(1521,869298094525046944),(1522,8523224525002509770911),(1523,572025880273715260),(1525,75564874335441879278280861),(1526,9408708773487305965734),(1527,6936818032816711508116),(1528,126451958226985),(1529,8523265057949247438998),(1530,139105000005820),(1531,9076843046387410083975),(1532,7121298996998213673105),(1533,136901345738905),(1534,9408911461310067622054),(1535,16711614633),(1536,1022418282630906004),(1537,106115557138609),(1538,8523224525002509566087),(1539,106115154485408),(1540,549700692145356836058130727057),(1541,1148524020133961878),(1542,9298023808193663434908),(1543,8449437547608159715461),(1544,9076874545743393079471),(1545,9408978992213794414773),(1547,76473819184913246393303190),(1548,130855843790957),(1549,495453140528439334),(1550,6936718953624775065733),(1551,544992186539229222),(1552,869295895299211280),(1553,7674633752568625479820),(1554,8301904129064263057567),(1555,9408979025198941216855),(1556,139101174472878),(1557,1135011022027219100),(1558,1148553160883159219),(1559,9076870068535266418886),(1560,1112490273768939653),(1561,7121271975399778410649),(1562,69827377872958),(1563,572025877991792671),(1564,1148553159809417388),(1565,9298194926832661831741),(1566,138548934615101),(1568,1148544913472061599),(1569,869295895300382880),(1570,1130533264211607716),(1571,8523251547150365376647),(1572,1013416031312748701),(1573,572025877991768095),(1574,16712007895),(1575,77078282130749907755303060),(1576,9408668240540568223894),(1577,571992890830749727),(1578,292763116058705949),(1580,32946549349750620708782124),(1581,19275915559573569869821912760382242852),(1582,123708951240857),(1584,138553766912117),(1585,15101313231),(1586,17114603727),(1587,14161068164),(1588,100066161860671),(1589,125356406153333),(1590,9408708773486836179104),(1591,1139516820879122592),(1592,1026921332502495385),(1593,4280131070491999150116),(1594,9261305965380587798655),(1595,846777897163571333),(1596,4612172464368527310884),(1597,609136625549358428175966994566),(1598,9335079425378516115624),(1599,1787959290313760772),(1600,184665178854596613),(1601,9408879915221015519407),(1602,436899747496984607),(1603,9408654724793481027741),(1604,69825297129531),(1605,257510570782376071020819980296),(1606,1040455223410417811),(1607,69827377872990),(1608,7564011834922329342097),(1609,1139531116677685405),(1610,968373436358566035),(1611,572010485097168925),(1612,1744440747103489872843257378029572),(1613,25993897505195122300600324),(1614,47832917008403),(1615,34088551653395),(1616,968380035039142047),(1617,1148555360443285679),(1618,436899747228819487),(1619,17114833101),(1620,869298094457921700),(1621,391851654649405465),(1622,139100369043628),(1623,37479061866046405432672284),(1624,37478951172067865758367772),(1625,7674633752569565028492),(1626,108313439338637),(1627,51683154124822),(1628,828761849185288349),(1629,544994935452770340),(1630,1139536062399815828),(1631,14094344349),(1632,14429888669),(1633,53198639737299335484866695),(1634,3837386691973973729321),(1635,14094344325),(1636,1823973793681547270),(1637,69822679752751),(1638,391843407506776071),(1639,9408708775685859311775),(1640,17114800360),(1641,7895918079571503816727),(1642,69825297080351),(1643,35737282273297),(1644,31435871794158843363450912),(1645,14646962519995230396420),(1646,279253416822431769),(1647,32945590042491546430193692),(1648,4280113054993441464356),(1649,3837386691975785865248),(1650,38083524784860919274766366),(1651,2555742085427971411525413065965590),(1652,292764215704543254),(1653,292764214429425683),(1655,23204159843181899658677172547763747564011915747353),(1656,8412661156899544367261),(1657,130307430326404),(1658,1468220762757849127),(1659,292763115857379348),(1660,463906499438460975),(1661,563013731270230075),(1662,69827176046639),(1663,69825296998447),(1664,2089231806845254059076751080964100),(1665,1139516820879220889),(1666,468430992672694351),(1667,614076294861681134167680811156),(1668,92918531629193),(1669,7637807827213723418766),(1670,292766964148076561),(1672,122060220588191),(1673,4575283472122811891761),(1674,140202431144134),(1675,70124818809619494066225312),(1676,563017030878896181),(1677,131407076188294),(1679,1747456585514975276),(1680,167679415926828),(1681,2361444477154332344336),(1683,405368501919383568),(1685,122604070322238),(1686,42207978814358774201044346730741743766),(1688,16980590821),(1689,1139516820946346144),(1690,122060220588185),(1691,140203236270257),(1693,4990042279903893563844248003068052),(1694,74357424422001728390611081),(1695,1044961021591658672),(1696,1044961022799061125),(1697,468430990793400358),(1698,572025878662602781),(1699,7010591510958125006983),(1700,6789217058628868120709),(1701,563013731270271035),(1702,689131017068421252),(1703,126458804101254),(1704,30239858483222),(1705,247725470584791078),(1706,1148557009912078527),(1707,9076834030390988685446),(1708,1148524020201070752),(1709,1148545463832150192),(1710,4280131071041889673284),(1711,1139516820879220900),(1712,1049447026616762533),(1713,828750302635262087),(1715,16980123822),(1716,62870636653085369849487496),(1717,1044961022799421613),(1718,436896997979987999),(1719,129757876101284),(1720,824246153117843588),(1721,100615985488004),(1722,135254360244374),(1724,609136019573626447386241253544),(1726,1761476),(1727,47833453633555),(1728,118210789040263),(1729,1720453),(1730,436899746758762521),(1731,238708374383042582),(1732,436878302859436054),(1733,436884899660742676),(1734,140202632265903),(1736,9334624506282827554847),(1737,68009715161149554038136982),(1738,140204511650014),(1739,5903665252851260727429),(1740,1148548761964372158),(1741,140202833731774),(1742,1040449725517054102),(1743,139104060186781),(1745,139104999710877),(1746,1139536612424065172),(1747,1148548761964232863),(1748,140201625485471),(1749,17114800357),(1750,1108003719927685270),(1751,136904097587350),(1752,279253417023758361),(1754,1148554808607236246),(1755,292768063391268881),(1756,1108007568553951367),(1757,999917328669024391),(1758,136904097587335),(1759,74357461301979076927676551),(1760,1139538264443338916),(1761,1108003719927357575),(1762,140202833338525),(1763,139104127328388),(1764,4686035998007800373303),(1765,882769302665994290),(1767,15101190304),(1768,14094147737),(1769,14429692057),(1770,58337607600936672474431647),(1771,114905475432540),(1772,436900847075713049),(1773,16980082836),(1774,138003609215111),(1775,292768064666312729),(1776,571992890830741529),(1777,292766964819157017),(1779,69825095983126),(1780,4685909891719199383577),(1782,571992890830938160),(1783,16577495188),(1784,140201759989950),(1785,140201625657503),(1786,9076798001593969688708),(1787,139103590629582),(1788,571992890495352854),(1789,571992890495377430),(1790,1108007568822427783),(1791,7563957791726800871560),(1792,6641530511650326749316),(1793,436884902144081949),(1794,11327987024612126935276132092973844360765928374278),(1795,74357424408490929508958342),(1796,14429888665),(1797,9076622340864584368191),(1798,1108007568822427798),(1799,292768064196575261),(1800,7932955736241568268438),(1801,17114833125),(1802,1648386740299874343),(1803,9408708772936409096342),(1804,454892702778335252),(1805,828761849185206425),(1806,9371954918370355814558),(1807,139101174472881),(1808,571992890360979485),(1809,828762948898160788),(1810,4464566959640202780692),(1811,9408663734191356371094),(1812,292766964148019217),(1814,562985691710398496),(1815,423386197419933718),(1816,9408654726441876037777),(1817,572024227247915055),(1819,574474001590633498625774551209),(1820,8523251547150365376678),(1821,9408911461862038323398),(1822,71939646596776409689276550),(1823,1837528577726980174),(1824,1148545463832068262),(1825,38386715538020300621275180),(1826,71335183677961894102401192),(1827,16980148412),(1828,727940178971584252433408524294),(1829,1121496924677243037),(1830,711647912471830561),(1831,423386197889835033),(1832,139104999694510),(1833,391842306719981593),(1835,563000534513369133),(1836,391858251249369095),(1839,172883549018029115284711195503370193575961),(1840,9076667382909313130665),(1841,562985691710218269),(1842,122601385639958),(1844,184665178586120209),(1845,950360688592978068),(1848,140204712976574),(1849,16980410556),(1850,136903627546777),(1851,140195182403647),(1852,631423777755100336306609701014),(1853,1130538761300140182),(1854,8301904132363334844569),(1855,136905707921561),(1856,572025879535558743),(1857,1148555359436914878),(1858,71939646596776409890603142),(1859,1031430430090764457),(1860,130618134431408136),(1861,1139537711398584407),(1862,9076653871010986516646),(1863,869299194036617277),(1864,16845930644),(1865,3837377663882857095204),(1866,123709957972128),(1868,4685909894469454929945),(1869,139101174472756),(1870,75564874335441879613825181),(1872,139103589367860),(1873,16980082861),(1874,1139538264174731440),(1876,123709957546129),(1877,544996034964398118),(1878,9408965514402811355295),(1879,463926291520200745),(1880,16980025501),(1881,126455112474729),(1882,83572547723273),(1883,1139538264443068584),(1884,544968543817842708),(1885,35062686155517868301000745),(1886,178128199131145),(1887,463926290647785513),(1888,405366852517666820),(1889,454892702778163205),(1890,3837386660635610390535),(1891,2990417),(1892,139101979844796),(1893,16711606453),(1894,16711606441),(1895,33539064520742),(1896,79169199546393),(1897,391843405828882440),(1898,139104932602039),(1899,4058752127205888040982),(1900,16980025517),(1901,140204712927415),(1902,10846928735012546469897),(1903,423386199231766547),(1905,47832447107091),(1906,423386197419933721),(1907,8301904129062719357064),(1908,1967616585244835444633674426081297),(1910,4686036011202610954269),(1911,1144031963700273247),(1912,9408965504507206557855),(1913,1139536065151377593),(1914,69824827285535),(1916,139100570427549),(1917,572017631654305817),(1918,572017629976780822),(1919,3763487110841554223108),(1920,38386900045993434027507756),(1921,15235317908),(1922,391848903789715464),(1923,53332622811168),(1924,30829305680793252013326340),(1926,31435797894589808457883654),(1928,572010483352567839),(1930,71939646596753318401589398),(1932,1139536062466924693),(1933,1475820599486753849348),(1934,2353007120167293719528285115924486),(1935,17531416839961858464342022),(1937,563003286044024861),(1938,7121298999746992775313),(1939,4058752127205888016406),(1940,572013781216305199),(1941,122060220588179),(1942,1148557006959206557),(1944,8560118009301034123397),(1945,16980476083),(1946,123709018349721),(1947,125908712800453),(1948,3542193746400837730332),(1949,76773430936409219302653972),(1950,864795044384989340),(1951,846777347407683748),(1952,1783478785128718412),(1953,1648378493358686257),(1955,9408965508355497320620),(1956,100617462030469),(1957,391847256133115929),(1958,572004986935042073),(1959,117661570228361),(1960,671102868623106084),(1961,140203236565158),(1962,74356870835014338048475289),(1963,828750302635253896),(1964,463904850171043881),(1965,45944493992313765820006417),(1966,2576175541549621358743060123844639),(1967,139625333820366856),(1968,1121522765952377038),(1969,4685972946511357853718),(1970,8301904129062719258757),(1971,828750302635163781),(1972,123709018349713),(1973,1148555359906750654),(1974,423386197420032007),(1975,572025880273846364),(1976,391835709717291015),(1977,3210048751038498021398),(1978,4501528025423814213651),(1979,851262251309916213),(1980,51682885427219),(1981,968375085223272584),(1982,7932928714642595979400),(1983,571992890025435161),(1985,1761413),(1987,38387232159450402621153321),(1988,4280113054993776877613),(1989,3800484172986658979881),(1990,38387232159441056772317225),(1991,9076622340864583655447),(1992,1112492474403037348),(1993,126457663250599),(1994,572025879938302012),(1995,2576175538225075449395465706487852),(1996,122406949154115208255578133),(1997,125358420099204),(1998,869295893689606294),(1999,6789122479188201316487),(2000,454896551270432809),(2001,126457663250575),(2002,17114986961677228093904426061900455940),(2003,2089231806845364757556692634509333),(2004,17531453733450004876681220),(2005,584376917884746612275324223656),(2006,222852783928994738480156295172),(2007,563013729055580196),(2008,572024229798355023),(2009,122408203811973330150506500),(2010,69826370871355),(2011,1842033274382549031),(2012,15089828488003660734473),(2013,143617668984422448746939432964),(2014,563013732344258651),(2015,1842020078028251140),(2016,14646899455855209553926),(2017,563013732343963701),(2018,1076487318897483927),(2019,4612122903329531928601),(2021,391843405828792327),(2022,30829748429675369062522886),(2024,1819524072808636460),(2025,1033125766064871882756),(2026,7268863929742976516229),(2027,454896551404675113),(2028,554003234286264358),(2029,33551012273072582468943916),(2030,436896996973273119),(2031,240189082819664412155060797484),(2032,15052980065543490486348),(2034,468430992672546863),(2035,828746454143139973),(2036,287221736446443472858439368745),(2037,63475357754257671850197139),(2038,436884902143926289),(2039,391835709247488007),(2040,98531291680769657035685929),(2042,76775497444674020832575662),(2043,238713322386694149),(2044,123616465476733266517180420),(2045,906210194384828244073138995238),(2046,4280086028997496553522),(2047,572025878461669447),(2048,572025877991931983),(2049,140202833338513),(2051,4612235521360380043309),(2052,9334836215053907296401),(2053,3837314625581896466439),(2054,9335079428127295185064),(2055,36876517642827479434805287),(2056,869283245211238428),(2058,4685936904520669257750),(2059,3726535066004918345748),(2060,191868671737900),(2061,454899300049461268),(2062,4280086022948169146423),(2063,9408708772937214402710),(2064,74357498236005667501957255),(2065,9261094287949012394078),(2066,106115691372716),(2067,74356059178275094828253334),(2069,1837538475210555468),(2070,314454301432251563378183651334),(2071,59847953106111429574983815),(2072,119860794851473),(2073,140203236565190),(2074,9408695262138332397718),(2075,14631444625),(2076,7121267459154894831764),(2077,9335061411523855908892),(2078,1783461190794838047),(2079,1906761920631698171574775615373316),(2080,563013732344234035),(2082,101553347939368098071150657),(2083,725163654659670032),(2086,238715522013962260),(2087,140204511649982),(2088,1148555358832697527),(2089,824242854582960260),(2092,129757876101316),(2093,98530332310453589293457414),(2094,626455997522896847766402809991),(2095,869283249036984348),(2096,7010591510957521100935),(2097,1819489987813892140),(2098,869295344739156127),(2099,572010484829118496),(2100,1013416031178530973),(2101,123709957873809),(2102,571987392802971689),(2103,1013416031178530975),(2104,1148524020670898357),(2106,1044961022799356068),(2109,292758717542432797),(2111,1139516820744904864),(2112,869298094457823392),(2115,1148557008100040863),(2117,554006529867948068),(2118,1819489987679658030),(2119,4612208486565724725284),(2120,4280113056093489889316),(2121,140202632265839),(2122,562985691710447648),(2124,53199193144132843315757192),(2125,144128933447737351),(2126,12483698857),(2128,1040432130579177619),(2129,14315123785353289572356),(2130,626466576951970530033012817974),(2131,391830211957825556),(2133,140202699489439),(2136,454899300049502253),(2137,454892702778236933),(2138,1013398437112283152),(2142,10847144917140509089798),(2143,10847144930335655264275),(2144,42041460233989578250668168489891864601),(2145,9076843046387410395302),(2146,824246153117745284),(2147,7010591510957722427527),(2148,4095636590562067726380),(2149,7084261362870419718199),(2150,631421359682109179315149471888),(2151,455616342612931225477283119236),(2152,8523220020303169265814),(2154,1013432526336262303),(2155,1139516821214593183),(2156,4280135550448905371693),(2157,906210496653136089734894305340),(2159,16980385952),(2160,9798975495),(2161,8301863596116719902868),(2162,76775866172376166591283348),(2163,274855634311405921422960656412),(2164,572013783364001814),(2165,1139503071681617973),(2166,391843406298685460),(2167,123708950970527),(2170,140199477895263),(2172,69826370846771),(2173,463922444504784918),(2174,1139467887107809321),(2176,572024227046481959),(2177,30829305680793252013350916),(2179,716158662817661060),(2181,3837386691973973352455),(2182,1035927981732978822),(2183,171516769580832406488843954350690505269270),(2184,123709689569484),(2185,19647369056666438735020036),(2186,8523220018653901873302),(2187,15101173920),(2188,16711491737),(2189,391848903789715476),(2190,8080394567646874599564),(2191,7121271971552024567961),(2192,255033179546521786635035754500),(2193,5922750836580945777829956307550212),(2194,38385793133245025526792196),(2195,418872699906048006),(2196,1139534413736370329),(2197,16980582629),(2198,15089828479207433445385),(2200,74357498236005666696560806),(2201,70126220757663846895968406),(2202,123709689569486),(2203,15101280465),(2204,37479061866046405432614940),(2205,37479061875055253954797596),(2207,117661570228367),(2208,486445391383273513),(2210,436871705521192977),(2211,287220224957064503152223617030),(2213,869299194305093801),(2218,4705974643180616368518633853419657),(2219,58337386136381010359820311),(2222,433314074812499922628091478022),(2223,1139542112867983549),(2225,9335160514364218769591),(2227,1071986468653228208),(2228,7674633752569565028488),(2229,950363987329343654),(2230,129757942767783),(2231,76473782494087081736003741),(2232,139104127500494),(2233,626466576951970530031200288792),(2234,1148557005885464733),(2235,1148557009107099831),(2236,2068961777548874065597864459100166),(2237,76473819464163364680687788),(2238,67102135271650004401569934),(2239,463901001544704022),(2240,463901001746030614),(2241,9371657643955940237345),(2242,8523224525002106986646),(2243,436900846203306001),(2244,19647295310230786880356356),(2245,16980566244),(2248,8707894651363545030829),(2250,8707800064226497896593),(2251,4279914870218672152617),(2252,1013416031379972253),(2253,563017031751532604),(2254,16980582584),(2257,16979968157),(2258,3800421122591875735577),(2260,1130507972356915350),(2262,292749920375586836),(2263,67103463518288104782012566),(2264,4279883343371408932869),(2266,3579060193706555678737),(2267,125355600846953),(2268,7121289988699581685929),(2271,9261310487124505911462),(2272,1022421581367271574),(2274,130307430326419),(2275,1139541561568633005),(2276,648571675406966806),(2281,126451958227045),(2282,126459139006569),(2283,16980402364),(2284,16979959965),(2285,16510681208),(2287,522446696249196563),(2288,391830761445163027),(2291,423386199231766535),(2292,14905541204448148553760),(2294,140204712976577),(2298,1139516821348810909),(2300,1026853704080728105),(2301,1062973221010538656),(2302,1040433780786299047),(2303,139103321989273),(2307,9335115474518043795645),(2309,1148555359436939483),(2310,16980418686),(2311,76472970675218252400263336)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2728312 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25d44b68a2f0a3d 0x2e8a0f0c01f0f42 0xba62668777012e 0xba48528c531265) (w 0x42c11d8ddb085e 0x35a174c20302ca 0x36a06bc7770d92 0x256a194c9050166)) (q (w 0x3cda1a5c9872302 0x11b41208fab21de 0x4a44a689370696 0x1d1c3dd8ef50652) (w 0x1b543d987490f2a 0xca606d80d7241a 0xd2e9038f371f55 0x1eec194896d08da))) (q (q (w 0x1ecc3a487950e8e 0xca606d80d70daa 0xca41ddc46912fd 0xca606b86d50f76) (w 0x27d4070885f12b9 0x25bc36a87bb085e 0x80c8fd440581ae 0x122c6f684d70682)) (q (w 0x48341d58f3712de 0x1d243ca8329080a 0x36c3dd87b3085e 0x1f9a06bc0d70daa) (w 0x12143398cc923c2 0x36e10d84d709b6 0x1e5c0bf81771a59 0x3ccc4fa8f3d0e7e)))) (q (q (q (w 0x1b545208d311c26 0x437c53d80ab0476 0xd2a0bbc16523fe 0x11b43a387490f2a) (w 0xca636a8a411a62 0xd2e00f80ab1206 0x39cc4ae90fd2181 0xd2c4a68c6b025a)) (q (w 0x6cc00f8eb302ee 0xca44bf412d81ae 0x27d2096c1b3025a 0x386c2d38cbd0cf6) (w 0x5de1c283dd0216 0x3b64194d20f12fd 0x29021a5c0d7025a 0x4b6096834b0776))) (q (q (w 0xd2e47390fd11e5 0x391c36d810909fd 0x136c21787bb1bb6 0x80c4a6834b069e) (w 0x23b21a5d0df04a2 0x8fc26d83bb869e 0x3cdc49b90ef0406 0x34c43ca8a41085e)) (q (w 0x10148c88faa880b 0x1d243c28b83129a 0x2904698920d0e8e 0x4b40d981610daa) (w 0x5840bb890482c3 0xc6414a417781ae 0x264c48f88030436 0x25340bb819d132a))))) (q (q (q (q (w 0x3ac409684cd0eee 0x5de75981b302c2 0x46a4380832f0e49 0x24bc6b988030976) (w 0x3cdc2be84051db2 0x1e541d58b8309fa 0x34c490687490f0a 0x5840bb86d51482)) (q (w 0x35e0d980d7025a 0x1952096cd9118a5 0x4a46fd4161847e 0xa5666488e482ef) (w 0x397a1d5c5971649 0x2cc48244058436 0x16346ae44518366 0x27ec50886cb085e))) (q (q (w 0x144467744618eb2 0xde47a5847f08c2 0x2f8433a896e88c3 0x2c2230c36f08c2) (w 0x359c186828b0e02 0x3d2c77a83c308fe 0xdbc3bb83790252 0xe8c4b740b18722)) (q (w 0xe440b285a91ace 0x11844c940b18162 0x2ecc4ae40b18162 0x80c36580e8861b) (w 0x41fc48a87bb0e92 0x41a4837846914a2 0xaf46b3895d0632 0xc3438340e99dea)))) (q (q (q (w 0x35c058812901d2 0xe8c4ac40e9a3aa 0xc34048896e861b 0x359c0b285a901d2) (w 0x35c22891d50162 0x3bd44db40e98366 0x24450d80b512ea 0x475405880e912c6)) (q (w 0x25fc0d9845101ae 0x20c41be87dc8163 0x3f943e0829d0e7a 0x3a619c870c816b) (w 0x24dc86f82030259 0x4b605890df0476 0x241214ecad90841 0x133406b80e9025a))) (q (q (w 0x32aa096c1b30162 0xc36094848b202a 0x1f14282873512a9 0x123c2428c1b141e) (w 0x16cc25189568673 0x406a210c6910b72 0x141405a8f1f01da 0x1f0c60d8a0f0b56)) (q (w 0x2d624784850cba 0x42c4251811d1595 0x32245978a950dda 0x86c70744518f96) (w 0x11440768ec288c3 0x13340744451965e 0x118e06b80b10366 0x27c42c890b12249)))))) (q (q (q (q (q (w 0x14e470244798b6a 0x9ac0b386711976 0x1cf47e8908d0f3a 0x11e408e85af0fce) (w 0x1efc21086970a0a 0x19743ab830d0672 0x134219cc48f090a 0xce4000801701da)) (q (w 0x19743ab830d016a 0x24544f688e2802f 0x1cf42d6816e816b 0x316c3c28393072e) (w 0x210421784310f6e 0x19743ab84d909ae 0x160c14e852a8673 0x8945e88655016a))) (q (q (w 0x182c30283390406 0x2b4c26684510be2 0x1e8400b84610722 0x431c8628a74802f) (w 0x24dc1ed8f49195a 0x25bc49b84bb12de 0xaf400b895d1db2 0x6cc2318ad3061a)) (q (w 0x264c06b812d0162 0x14142dc4017a3aa 0x164476f40b1824e 0x4b628d8d30816b) (w 0x28444f0870f0a55 0xa764fd86e30dc2 0x5e00b812d01ad 0x188c32a40d7932a)))) (q (q (q (w 0xce61028172861b 0xe4e3508b570d45 0x2aa210c48b0d7d 0x35c7458165003e) (w 0xd2c74540ab8366 0x2ae06b81b30156 0x6cc06b80b31d15 0x6cc3de80e88167)) (q (w 0x35c00f884f01d3 0x2ae05980ab099a 0x284c3a48a5112fd 0xba486f40b38156) (w 0x2cc0d980ab18e2 0x2ac09981b28167 0x4cc206897e8267 0x244a099c0ab1db2))) (q (q (w 0xba60d987771772 0xd2e482821b123d 0xba4206c48b09ae 0x23242048c7d085e) (w 0x3ac40598777076e 0x4cc26680ab0366 0x1ddc0ce917285d3 0x79c32a44518366)) (q (w 0xf5c19f88fb03ea 0x237a230c47f0922 0x82410f88fb0046 0x1c6423084d70406) (w 0x118647c86db0e2e 0x1952231c0b31209 0x15f42b387271556 0x10bc67980090a2e))))) (q (q (q (q (w 0x458c31c87b31e06 0x1dc42d4917b0f46 0xcfa23cc2b10df6 0x245488a84c103ea) (w 0xac418c85f1080a 0x79c49b41f595a6 0x135c23f83d7067e 0x7d44c941e78406)) (q (w 0x10bc4a681e70caa 0x1ecc3db87170e32 0x2b4c15886fb0ee2 0x136c1a0833e83cf) (w 0x24dc10d84c1067a 0x10bc1588771123e 0x1d242d28d611a0e 0x2b4c23c81e70e8e))) (q (q (w 0x16a440186fb08c6 0xe1406b8ed90eee 0xba4266845112de 0x6cc0598eb10266) (w 0x47b44cd41338156 0x6cc06b8777033a 0x28bc0db895283cf 0x6cc00f87a108d2)) (q (w 0x6de0f38ef512fe 0x24140db832903c1 0x6cc0558ed90166 0x1ddc0ce8ba2836f) (w 0x31f4217840d0366 0x2cc3bb83b70812 0x6dc26680ab1d62 0x2ef20cec13301c2)))) (q (q (q (w 0x1dc48b18639074e 0x200c37d82b5070a 0x2ef463a87b283c3 0x10bc1d38461188e) (w 0x1bec15a83850ee2 0x14aa0f0c1e11006 0x475c3ca86db0342 0x200c0f087b70f76)) (q (w 0x24520f0c771001e 0x10bc1d3889f17ca 0xac41c2877101c2 0x1aac38a800e83cf) (w 0x1eec8eb87950db6 0x1bec15881e70f6e 0x78488d87711006 0x13340ce845112de))) (q (q (w 0x38407f8113036e 0x2ac06b8eb10266 0x200a059c1b30166 0xe94170413385ea) (w 0x15f431c8e371e9e 0x200c0cd909d0df6 0x4cc58a86bd0f6e 0x430c656419b9db2)) (q (w 0x1af40cd873f0e8e 0x4ce76c8133162a 0x2ac0d980d70b52 0x2a0c26b40ab8166) (w 0x25fc074899b0922 0x80c123823b126e 0x3a2c4ae91ff21be 0x2ac8db81b301ae))))))) (q (q (q (q (q (q (w 0x6cc06b85a90266 0x3f4a055c0ab236e 0xc2406b40b38192 0x68465640e98156) (w 0x1b84371800f0a56 0x1cfc3ca80ff0226 0x11a45288da50f76 0x2ac33080e912fe)) (q (w 0xa7442740e981ae 0x2ac06b801f1d16 0x1b548b691be803f 0x2b343308d310d6e) (w 0x3a4266801f1482 0x7e0d980ab01ae 0x7e00f812d0155 0x2ae70c89611f41))) (q (q (w 0x25ba06bc01f132d 0x355438840e987d6 0x4ce6908352825b 0x264c4a686b121d5) (w 0x25ba0cdc95d132a 0x309c4cd8de91d96 0x265c5fd8905173e 0x6760cd8991003e)) (q (w 0x3c648c584b50ef5 0x35c8ce8bfb010a 0x2160ce819b1d62 0x216042876301ad) (w 0x66e3c784950f91 0x1e8c3508aeb05ed 0x3dac3a387990f36 0x67625986f71a6e)))) (q (q (q (w 0xf320d0cbb709d5 0x44c60741b39f26 0x304c8bb8a30836f 0x16542dd41e1969e) (w 0x7d62ce8d3c83cf 0x30ba14ecc110e49 0x3f542d342e98df2 0x7540eb816e8613)) (q (w 0xb4616884ea83af 0x686151836f0341 0x3eea194c0150591 0x63420d433d851a) (w 0xe96311857e831b 0x34142a687370b65 0x3b419e8cda874f 0x306a202c37901ca))) (q (q (w 0x1d145f5440d8532 0x300c61244518e7e 0x5ba230cc43179e 0x7c4c044638242) (w 0x12d61f08a7488f3 0x1eea25fc05507ad 0x4142268c6dd08da 0xe8c6b345118c2e)) (q (w 0x19ec72343a38122 0x146e6af84690f76 0x147e00f8ed5132d 0x146e1ec851b2019) (w 0x11b46be8cf30f75 0x2c3b98155204e 0x3ac53f452f871a 0x158e4d189210d6a))))) (q (q (q (q (w 0x253c4cf8ed5106a 0x147c297895f120e 0x4542d0452f8a36 0x267a2bfc5951f06) (w 0x257c483894f0ac6 0x14bc76a88350afe 0x146e779851b0a3e 0x37dc30d8f2b1be9)) (q (w 0x263c3b985951f06 0x146e28f851b116e 0x3b2429543a38746 0x3cac1e8861b09ba) (w 0x31bc2bf838d02aa 0x1dcc6be80911892 0x146c1f088b70746 0x137453a8c288747))) (q (q (w 0x1dc172451b87c2 0x47f4355451f9e62 0x3ad44a6452f8cc2 0x16160318f5e8ac7) (w 0x41021d1d1290745 0x1cac3d8458d8e5e 0x143471d459d8f5e 0x11341c745ab8e06)) (q (w 0x5cc009816e871f 0xa6c2828b608027 0x3446a5883e8b5b 0x23b409f89c48b5f) (w 0x62c0c28d63126e 0x11b623684aa8b97 0x178681980551ea5 0x46622f7cf370b3d)))) (q (q (q (w 0x112c8cb463d87c6 0x1e1469585be8ceb 0x2fc233dc73f0e92 0x2152345c6ad0c72) (w 0x159481f46e18442 0xa0c6008b4a8dc7 0x1c162ef85228e03 0x5cc01b80390d2d)) (q (w 0x354426c44a38946 0xdfc01b8aca8d2f 0xf041e2801302e6 0x1a72383cc9f0d2e) (w 0xc2c17b8af3083e 0x12cc64184f109da 0x1a762208f10883f 0x1c36278838b1679))) (q (q (w 0x4192387c2251709 0x11041cd47118482 0x214428347158eaa 0x31cc17f82c88e2f) (w 0x1b546b7471984c6 0x1cbe29d8f388e57 0x135a3bac8b30c21 0x353c2e04791888e)) (q (w 0x16543b9814f1a6a 0x1dd637587748f3b 0x1dac2b585711cf1 0x157c28c45718402) (w 0x6ee24a81ba8f5f 0x1efe34a8cf50d25 0x19623e0c47f1f8d 0x389a3e1cec90386)))))) (q (q (q (q (q (w 0x89473447d582b6 0x163c30291e68fdf 0x3ac07285ed0fce 0x145a401c8a701da) (w 0x56c6044815971e 0x206e3b285ba9033 0x3cfa41ac1491509 0xe1473083cf05a2)) (q (w 0x187440d42d187da 0x213e39a919a9037 0x21462c78fbd0b65 0x2be311823b015d) (w 0x36e2435c61b1b71 0x94c32948718c2a 0x21de39985b690e7 0x107417884b708f5))) (q (q (w 0x22462c48f68911b 0x3a44cc1211609 0x16fc6dc8143155a 0x2fb23a6c74d0e82) (w 0xe141ec8c0b00a2 0x229608583ae913f 0x134a453c0e50fb9 0x134e32e8fe51082)) (q (w 0x22ce64e8f4b10b9 0x22e632e8fe519b1 0x2e12464cb5b1f41 0x17a449648d18456) (w 0xba628682e891ab 0x1df2016c0310059 0x19f23bec76707ca 0x39478448e78dae)))) (q (q (q (w 0x23ae572902691d3 0xab42e0804505c9 0x17063b786bd0a26 0x23f618282ff09b5) (w 0x192247fc47f13ed 0x198452f490d9dde 0x3ac2268398922f 0x423c71f87aa9233)) (q (w 0x3b42db8ff90aa6 0x1cd439d837d13e2 0x24be3aa839b0732 0x1c9a498cfe10c91) (w 0x7542dc49499d0a 0x3b421c833c83ab 0x28f4568867501ca 0x252e1bc87550786))) (q (q (w 0x253e1a984811a41 0xd4a4a9c3790e29 0x1f9c42481272136 0x135c18e88431076) (w 0x339c1e0495589b6 0x111c10f84da92af 0x256e30a8e0c92b3 0x24b24afc6291e6d)) (q (w 0x4142d34963820a 0xbf417d839892cb 0x25e223809692d3 0x62c2d0802718cd) (w 0x25ae12389651ac6 0x1ca24bac2131b6d 0x169a4d8c6d70d86 0x2408a49c589f2))))) (q (q (q (q (w 0x272e1a782cc822b 0x194c32c8615226d 0x377434d881a93c3 0x144c6c0469b8e92) (w 0x28165db84ee9037 0x154250dc37f0679 0x31b488f45518c62 0x1b043bd4a1d848a)) (q (w 0x11ac37d8b009447 0x161c2954a25976e 0x2f3c1af8bb69453 0x271a516cafb0466) (w 0x176c3cf4a2f8bf6 0x218a3cfc4290ea6 0x1d4a431c35f1852 0x35406c85bf0bae))) (q (q (w 0x19843b785950b42 0xba63b782e881b3 0x175e79b86d720b1 0x28c668a8dfd0a31) (w 0x28ce0ad87730b89 0x28d681985e10a2d 0x1f1a51bc76d1009 0x640ba4a3f8916)) (q (w 0x1f2a00cc05f016e 0x192a05bc6030922 0x28fa522c6030422 0x180c4f549e993d2) (w 0x29362928e1c93d7 0x3c92527c76b158d 0x18b45274a5586e6 0x1adc1744a4f8dfa)))) (q (q (q (w 0x1bce37987c885d3 0x323a40cc2311031 0x2f9c20787a921ce 0x367252dc787138e) (w 0x5541e94a678a26 0x168a534c773071a 0x41454045a38212 0x36f455c8dae94e3)) (q (w 0x29e63018dd894eb 0x254208ac00d0229 0x146c2754a7f8916 0x29fc17e84d88a37) (w 0x2a06114848b0e0e 0x2c62541c7551f29 0xd761ae8367176e 0x2e421b3c76b0aa1))) (q (q (w 0x1b5c2a3455189fa 0xcec5634a859e6e 0x2a563c987d11ca2 0x16546c18a7514ad) (w 0x2a6e24584d894eb 0x197442084a31595 0x229e07688a69083 0xe9a506c1491419)) (q (w 0xc2c19843a78a96 0x5451e430b883a 0x5c2198cb5101da 0x3ac49045638ac6) (w 0x1cdc0f14a9d920e 0x26620f1c5b90b66 0x47c8894aab803e 0x47c57f4aad8232)))))))) (q (q (q (q (q (q (q (w 0x120c3f14aaf8232 0xf1c3f64ab9891a 0xf5a1e3c385075e 0x1dc41588bc30676) (w 0x15a40aa85168677 0x3452f86a307ae 0xe142cc8753084e 0xf1a3f6c7710cc2)) (q (w 0x10a421187ed01fe 0x19843b885990ea6 0x35ac17b43c7870a 0x108e1e386610562) (w 0xf4c17b83a920e9 0xf1c1c280d50676 0xcee3b886610846 0xa0433f83150765))) (q (q (w 0xf1c211833b2262 0xc561c286610ee2 0x165c79b88e70a55 0x14c1eb84270ea6) (w 0xbdc1c2869f0a2e 0x1dc433087a31ad6 0x2d2c007433b8df2 0xf1c141800e878f)) (q (w 0x1a9c211c2b5078f 0x1dc433083150676 0x198421186a28677 0xcee19d8771062a) (w 0xc563308315078d 0xf1e3b885132041 0x1adc330833b062a 0xcee10d8790862b)))) (q (q (q (w 0x108e14084730765 0x263a213c2810dc9 0x5746024429803e 0x2c9c6288ae08d4f) (w 0x84c49d46e5870a 0x3cdc33e47a391e2 0x15642e38abe8fdb 0x13543e487c70642)) (q (w 0x28043c38d190a76 0x29b2473c7550882 0xd3c4ac4a6d8716 0xc742998a0a92b3) (w 0x352c26d84d70f62 0x103c66f4ac581a2 0xdc5a44ac78f5a 0x1fc485e4acf8072))) (q (q (w 0x3ac74447f18a12 0x32047b88afe95b3 0x436c29d8abc95c3 0x1e1c3aa8be70f56) (w 0x1d543c387ad0b8e 0x2af661a89c70ab2 0x2b9660f8e15141d 0xf1400980431165)) (q (w 0x22ce0948cab21da 0x2e0257dc16709ad 0x42f41e14afd8ed6 0x332c5834b038782) (w 0xbfc3d54b079e86 0x323a584c44509aa 0x2bc258ac9c70656 0x1a1c00b4af18d72))))) (q (q (q (q (w 0x2c6630f8d10802f 0x46e225ac4af0969 0x44c3804b2588ca 0x14463cc85108e03) (w 0x21c25a0c75d1f85 0x1dcc18f459b8b36 0x6763b6819c863f 0x14ba2b8c6330ae1)) (q (w 0x1d7433a452f8ee2 0x1fc602187f08ceb 0x476a438c2311811 0x1ac438c4b458eee) (w 0x2d263ae908e8e33 0x477a1aec24906b9 0x121c34b4b4b81ca 0x6861f081a08d2f))) (q (q (w 0x23225a8c5fd1c9d 0x5942b148c98eb6 0x2d566d68d3a8ac7 0x3aea017c02f13cd) (w 0x1abc25149e78d62 0x210635788408947 0x2d5e1b783e105bd 0x1c1a5adc7992415)) (q (w 0x29dc61c4b61888a 0x2e0653b8e8c96d7 0x2daa5c1c4451c51 0xcbc3514b6b8eda) (w 0x2e163b4874715e6 0x25bc18ac31512b9 0x148c30286f2971f 0x2b425cad02b11a6)))) (q (q (q (w 0x1d542258a830606 0x2e7e1788c0c9737 0x2e8e3c485c70f59 0x2ece04986df0a8d) (w 0xf3a5dcc2fb0cdd 0xb225e1c3d9204a 0x153c3224bdd9aa6 0x323c3238bbf0656)) (q (w 0x11342e14bdf938e 0x103c1e045c38eba 0x99c568440f8822 0x1dfc3a18a128823) (w 0x36e21fbc95d07ee 0x31323bfc76b0c3a 0x187c3294be18d82 0x2fa62c48c2297cb))) (q (q (w 0x186c29585410f85 0x22dc6be8a7514ae 0x1f0e2a98ffe8a83 0x6ae0d581ad17cd) (w 0x153e2a7854d191d 0x136a5f5c15d1c21 0x2b743dc4c098882 0x1ab436a80ce95bb)) (q (w 0x33e759836f23aa 0x46ba00bc0171255 0x194a605c62b045e 0x18c1664c0d8c32) (w 0x1acc14989d2981f 0x3a1c51d82de93a7 0x28aa609c3ed04f6 0x1b0c6094c158d22)))))) (q (q (q (q (q (w 0xdbc1fc84f09827 0x308e28b8c7a9837 0x309e3cc862b0fa1 0xacc31c804f067d) (w 0x1d445e242b38d6e 0xd45674bc58b46 0x2b444b08a3c959f 0x165c50949618eb2)) (q (w 0x168c0128e6a985f 0xe1454b410b8216 0x30e62448974952f 0x1f9c664811b02dd) (w 0x30fe10d8c810fca 0x311e0ba805f06a5 0x1f8c3f38cc9108e 0x46c54d8ccb11ca))) (q (q (w 0x2a042198443024a 0x4622221c22914fe 0x30fc2214c578662 0x3d0a221ca81024a) (w 0x30fe14f883911a6 0x10547678fb501a6 0x34c58344159962 0x122c3c38c35086a)) (q (w 0x315c17e841505fa 0x2a6c6658a81024a 0x8a453f848b193e 0x1abc6ae44158886) (w 0x127466e4a7f8eae 0x1fe155807e9503 0x2c1e0b78fb902e9 0x315e1a4844509b5)))) (q (q (q (w 0x317e3678f891505 0x19245f381a714b5 0x69e2fd85df0ba6 0x234a2e9c5fb1629) (w 0x2d341e04a5b9f6e 0x31ae27d85a6969b 0x1152608cc111af1 0x1d6c803436b86d6)) (q (w 0x31b62458e0288ab 0x3dba638c8fd1505 0x2b1e3c38755158e 0x36125b3c08d16cd) (w 0x1a7c3eb4c758bd2 0x2b14326469f8b8a 0x31ee0098ac8958b 0x179432385330f51))) (q (q (w 0x48c05a8c7a9907 0x31ee2fe8211139e 0x3a3a644c1230b71 0x1e143cd87ad1476) (w 0x1f8a51dc4b320a2 0xa4c38c4cad890e 0x2d8238cce43157e 0x2d866f18121041e)) (q (w 0x3b9215dc0470575 0x3e8a65ec1291ec6 0x300c2784cd98ad6 0x290463e4c0389da) (w 0x192c17e8fda98fb 0x33fc5438cd51e0e 0x85c26c8c53016e 0xa345ee40b78922))))) (q (q (q (q (w 0x2f463108bd097bb 0x336e4ae83ef1ab1 0x217a66fc4931f49 0x185c4394ce7889a) (w 0x33be590895c99db 0x2c2a67ace911b45 0x15ac89f45378a6e 0x33fe08d8d009617)) (q (w 0x21ae2cd886b0a55 0x3b02683c09910b9 0x1adc6b5401d803a 0x7046594d0f8cc2) (w 0x706053823103fe 0x7fe3a183dd0dc9 0x3c464e84870825 0x9c441588291026))) (q (q (w 0x3db437144138036 0x2edc1ae90988dc7 0x20ae11484da86bb 0x302633cc670b41) (w 0x10a44cb40c19bae 0x344624c9102993b 0x257268ac14d14cd 0x5e45e24c4f989e)) (q (w 0x286e1c08a1a82f3 0x2f161c283dd1c35 0x17244e38f8f0b69 0x11fc56d45c78b8e) (w 0xd04208842f09d6 0x25341498f8b0ebe 0x34745fd895c9a3b 0x264c3638bd9132a)))) (q (q (q (w 0x25bc1fe87830d82 0x220c28343fd87d6 0x1b1c5bc894c97f7 0x25bc4ca89370f06) (w 0x12ac23f8bd9120a 0x2de61f88c431806 0x2de2601c69115e9 0x2de61fe895d1492)) (q (w 0x3aba68ec0631a45 0x3b3c68e4d2189ea 0x104416582ff20da 0x99c35891411f16) (w 0x18c475644118526 0x34962598d789a3b 0x263a694c5fb1dc9 0x138c5124d2b989a))) (q (q (w 0x34b62e1891e944b 0x34be04286c11d6d 0x1d7c2084d399a56 0x1aec36089951326) (w 0x45c6da8f608823 0xd141e1899b15be 0x25341bc82930822 0x1d8c363896f132a)) (q (w 0x13344c78c4d1492 0xe5c163475f96f2 0xfee1fd8bfe858f 0x4a43b1917f1329) (w 0x24141fd894d06f2 0x24143af8b7907fa 0x99c48c475f87fa 0x29244b74b79929a))))))) (q (q (q (q (q (q (w 0x10444b7475f8ebe 0x25342668a49142a 0x39ea524c78307f6 0x4a44c78d1d15be) (w 0xd141e18937022e 0x10444ca899b0526 0x253426687790d76 0xf944b7837907f6)) (q (w 0xde41268d2c8d77 0x3476668899a8ef3 0x34aa696c3790b85 0x247c12488ed236a) (w 0x1aec3bc89911a5a 0x253452483e512de 0x266a3bcc75f07f6 0x34e420886bb025a))) (q (q (w 0x1334697898f0eca 0x1de44cc83fb129a 0x291c042898e825b 0x4b44b783e50efa) (w 0x24141fd87791332 0x1ba4580408587fa 0x9046948990825b 0x253414987db126e)) (q (w 0x3b2c3c1896f0d8e 0xfc45ec8995120a 0x2144ae83f1142a 0x263a1f2c3fd0ebe) (w 0x25741f283f1148e 0x320c7214085810a 0x1e1c5cd8759138e 0xa6458d832c87cb)))) (q (q (q (w 0xfc624d83250dda 0xcb21fdc33118fd 0xc9437682991996 0x10e45af43258936) (w 0x31ec43680ed094a 0x140c64188871592 0x2d42dc87330b1e 0xa647a587590b6a)) (q (w 0xcb61bc81290786 0x194a208c2671295 0x1f0c2dc46bb849a 0x103c19191388ebf) (w 0x1f5a207c3c30782 0xc8c890477994b2 0x1df61bc89f70786 0x21b63b586271c19))) (q (q (w 0xbdc2568af30859 0x213a0dec1bd085b 0x213e2e1844d0bd2 0x3bfa4a5c0151e35) (w 0x3c1c2a5803918f6 0x17f40f889cf0c96 0x273e108801302e6 0x99c3ec853b1a3d)) (q (w 0x3fbc79d904d1506 0x2574075844d1232 0xdf47ba4a158eaa 0x29662268a829493) (w 0x14462888d9b0a55 0x25742e1837d1429 0x3fd22e1c91904ca 0x40942578b3d0dbe))))) (q (q (q (q (w 0x2572254c5250952 0x3ad40b94a158f4a 0x282a58dc905129a 0x178c24b8bd998be) (w 0x18348748be7138e 0x2c843b683191336 0x40948a582d1085e 0x394c4ae8385164a)) (q (w 0x26c44c991d50cba 0x247c0918b1b06de 0x94c1268255120a 0xe8c4cc87550406) (w 0x445c4ca85830a5a 0x45524d8c937131e 0x276403fc07f0556 0x2c6c1f0836f0d7a))) (q (q (w 0x94c12a89050246 0x24dc4d891170406 0x90488b49b1931e 0xf844ec49b19362) (w 0x48c12a82031636 0x94c4828241126e 0x40948a549d9931e 0x25741c28b251642)) (q (w 0x2f6263dc4b51ca6 0x43a424b85eb0bc6 0x475432e89c717ce 0x266c3068c131326) (w 0x2c843b683cb0632 0x409427582d1085e 0x26543aa8385164a 0x2572168c36f07c2)))) (q (q (q (w 0x2c6c63d82d11b0e 0x241409183a31332 0xdbc35e807e85a3 0xb4458d89d907c2) (w 0x241448f89370246 0x94c126824104aa 0x409203fc98f0406 0xaac2788b57061e)) (q (w 0xf841b786bd2102 0x12c4729893685a3 0xf2c3868e388797 0x301c4ae9199123e) (w 0x3845f789368797 0x45c48f81710b0a 0x3ad41c583d715b2 0x137c59e84e311da))) (q (q (w 0x301c4ae890506e6 0x137e168894d0ee2 0x171c2f68faf2031 0x2f9c1338c5f19c2) (w 0x14bc32d899b1326 0x2054355868b17fa 0x1d5431f83d70096 0x2052025c771131e)) (q (w 0x12c3a786ab009e 0x116c18c86fb067e 0x266448f8bb708d6 0x1dc4603895d0746) (w 0x13bc21782d1129a 0x263c48283cb09be 0x10bc1bb8eb88097 0x116e5bc8992809f)))))) (q (q (q (q (q (w 0x1adc3518fc514bd 0x13c1eb845b0cc2 0x2664277804b01d6 0x1dc4603895d0746) (w 0x24141e584df05a2 0x312c4cd404b931e 0x11fc25884b3126e 0x19d43e18644809f)) (q (w 0x3bec58a89f10b72 0xf2e091860d19aa 0x3c59e810f17dd 0x116e5db8b7109de) (w 0x24dc22d85c3123d 0x2534343899b0796 0x12c15a82b105a2 0x301c4ae8905009e))) (q (q (w 0x1fc1d18999131e 0x169401581c68097 0x55c2b1800f01c2 0x2dc40cc81fd022e) (w 0x23b475a8ad9123e 0x18644a686550b12 0x2414603895d0e22 0x3f0416642d18b2e)) (q (w 0x161433a8d23107e 0x1a243488c49129a 0x27c405885b9123e 0x335477d8b15016a) (w 0x1334091860d1ca6 0x14aa1e5c3a31332 0xf2c49b82d121de 0x14444cd804b132a)))) (q (q (q (w 0xe8c4cc8905009e 0x1fc603895d131e 0x39147cd404b9362 0x2662168c7411862) (w 0x2a62027c3a3009e 0x165c16888eb1b06 0x1964295871d0e36 0x18f45f18c2b18ba)) (q (w 0xda460d8c070746 0x12c02783e309e2 0x12e4c789b100fe 0x18547958d83001d) (w 0x16543b9886b0a56 0x15f430d864e809f 0x2962027c04f00ff 0x30ac4ae870b1832))) (q (q (w 0x149425484eb1cc2 0x147a168c36f07c2 0xb442e086bd0556 0xb463b983e106de) (w 0x25746638bb10351 0xb444e3847f16f2 0x264c2f8861d1336 0x149c2c185ef0c9e)) (q (w 0x241448f804f0a4a 0x2784129824d04aa 0xe8c4cc804b0b2a 0x24147ad88ec8097) (w 0x50407c9038809f 0x67620f819c8353 0x674168cbe71335 0x2f8c48f842f0bd2))))) (q (q (q (q (w 0x2644699899915d2 0x26620cec3e30096 0x11fc26e89c71142 0xad460283cd0e96) (w 0xf8c54c800f17e6 0xf2e11c89370c06 0x16540a785a3030d 0x266220fc109193a)) (q (w 0x107e20f845b9a8a 0x8e449b83e30796 0x1b821e5c245123e 0x39c44c589990be2) (w 0x247c1e5899b0966 0xf2e12788ed048a 0x327477789c71331 0xf447bd899b08fe))) (q (q (w 0x5048508079203e 0xf2c005800d071a 0x1dc40ce8239049e 0xf8c0258991010a) (w 0x271c6b38998801b 0x12cc257899b0c06 0x8e449b899108fe 0x266482e88a0833b)) (q (w 0x3c15788eb084a 0xf441e6874b071a 0x24dc1f1841f1532 0xf2e122891f0472) (w 0xf2c3b98c9d08b5 0x91448f8239126e 0x263c2fe8b7e8797 0x1e746e18e16883f)))) (q (q (q (w 0x116e3b68595029e 0x116c64e841f1331 0x26440ce83cb1336 0x91448f8239126e) (w 0x41c3648b00833b 0xe141e88c111532 0x1dcc3b6890c820f 0x137427385e9020e)) (q (w 0x340c4e88b271332 0x25741d0838505a6 0x8e4122891f033a 0x41e1f189910406) (w 0x266c48f842f1dd9 0xe146ac881113a2 0x34cc4cc899112ba 0x1db4692419d87c6))) (q (q (w 0x6942128c2b1336 0x2b22169c3911332 0x3bbc2dc85b50b22 0x53c0a38011131e) (w 0x184a1e5c1171532 0xb3416582fb04ce 0x6041e680590516 0x2f9c2f285df0796)) (q (w 0x1e1c7d88a83129a 0x266c4ca8eb3033a 0x340838d331332 0x12c4c883e3010a) (w 0xb4c574891e8597 0x2140838d33033a 0x34025899107c6 0x271c301893685a7))))))))) (q (q (q (q (q (q (q (q (w 0x2f8a20fc47f0962 0x21408383e305a6 0xb2a169c04b001a 0x247c082841f1656) (w 0x26640ce899b084a 0xf8c04281071a66 0x2cf4006804b1322 0x13c20cec2d30716)) (q (w 0xe2c59e819d0966 0x3408383e305a6 0x2eda0cec0850096 0x177c48f83cb096a) (w 0x266c5f385e50bd2 0xdbc4ca84e9085e 0xf8c69989991522 0x24dc30187c88597))) (q (q (w 0x1e1c165847f0962 0x26640ce8a911336 0xf8c00681071a66 0x360258991010a) (w 0x266a083c81112b9 0x25720cec4b3083e 0x13444cc42cb9146 0x20ba0ced025033a)) (q (w 0x247c49b88ed08de 0xb4e10e8211044e 0x1eec4c986cb117d 0x247a1e5c94d1482) (w 0x10bc2378c2922ba 0xf2e3ac894d0796 0xf841b7851b18dd 0x5d408b80350796)))) (q (q (q (w 0xb4e0ce82d302de 0xf64048846918f9 0xac00581908123 0x1e5c3ca86d519e6) (w 0x367c2378cf523ea 0x384075891f1b46 0x674048895d05a6 0x642048c991120a)) (q (w 0x176c21585a5238a 0x156a0c8c1cd0e92 0x18048c342d387c2 0x5cc1e5caaf1116) (w 0x92449b88ed1d6a 0x179448282030466 0x25342f4891f0bbe 0xda44e685a687b3))) (q (q (w 0xf6427781cf06e6 0x17a448f80e101da 0x67416980911332 0x253220fc991120a) (w 0x4514476404f809e 0xb4c4a6841f14aa 0x17a448f8905033a 0xb4e4c880911332)) (q (w 0x168220fceb502e9 0x6840e1842ba2d6 0x107c4a683e11796 0x26642f4891f033a) (w 0x264447682270122 0x684215441f920a 0x46dc46b41a187c2 0x4382215c94d1326))))) (q (q (q (q (w 0xedc49b8c9b16e2 0x10ac27e81730796 0x16a45c8822709ea 0x17a448f85df0bca) (w 0x39407680e111da 0xf2e4a68eb5120a 0x13e40cc85490a55 0x10ac0e389370a46)) (q (w 0x13d44e681231f7e 0xf2c4c785a702e6 0x6844a683d91d6a 0x89c20f80e101da) (w 0x1794482819d11da 0xb4c235842f0bbe 0x2444cc85e9123e 0x29468541a19322))) (q (q (w 0x3c79b80a5855e 0x13f42d086510b2e 0xabc051833e8797 0x13d41e5842a87b3) (w 0x2edc1af842f033a 0x6841248bcb05a6 0x2444cc85e9123e 0x169c0258991001a)) (q (w 0x9840198aca8797 0x3c1be837b04ca 0x3f4087839d0732 0x2f2c4a683cb01c2) (w 0x2edc18c81a10492 0x247c3aa82d3085e 0x3404889990bd2 0xe6207ec04b1322)))) (q (q (q (w 0x112c54181a18606 0x23b48a2894c8493 0x28a2169c37306de 0x2edc659911d08ae) (w 0xf2e1b98a650116 0xbdc64d808d2391 0x112c42183190ba6 0x266c3c3919b0872)) (q (w 0x73c0e48897032e 0x107e3f389370466 0x2b419f86ff05a1 0x107c2178bb7055e) (w 0x24dc4a6819d076e 0x2edc5f742d18066 0x107e119835f167a 0x19244cd85f1146d))) (q (q (w 0x10bc2358be70857 0xf2c47682270612 0x3945b882d1001e 0x2444cc8991120a) (w 0xb4649b841f0466 0x1bfc1e583d9001d 0x2dc48a2899b11da 0x6742178bb717ce)) (q (w 0xf2e20f8233129a 0x23c17b80a50a55 0xc24476800f011a 0x65c0cc8195228a) (w 0xb441e581cf0392 0x67449b8233083e 0x12c4c880911332 0x253407e800d120a)))))) (q (q (q (q (q (w 0xbc453c842a814b 0x17dc29141998422 0x1fac2bb85790c92 0x3940b9811f0c9a) (w 0x2954476804f1d6a 0x2414108894d033a 0x26440528199176e 0x3f400689050096)) (q (w 0x13c5db8a54814b 0x13e482819d0332 0x73c0408b8d0041 0x13c49b82330796) (w 0x294076806104ca 0x12c4c880911332 0x253407e800d120a 0x6fc2f880c08043))) (q (q (w 0x2840ab81f90402 0x2dc408788ed001e 0x24dc11982d3228a 0x26440ce80e1009e) (w 0x3f400689050096 0x2cea010c021129a 0xf845488a3b0406 0x24dc2178b52809f)) (q (w 0x266c3c38a792336 0x841f0836f009e 0x67407e884f123e 0x2444cc8755120a) (w 0x860258991001a 0x263a027cb3b0f49 0x24dc6508b330bf6 0x13c4cd85e914f2)))) (q (q (q (w 0x204448f821d0bd2 0x2444cc802112ba 0x12c4c8800d120a 0x15ec76386d0801b) (w 0x320c5ef40218a66 0x2f9c227843b034e 0x13e2f487870eaa 0x267a048c01f1341)) (q (w 0x3af484840a5803e 0x17947cb40c19976 0x20ec43384a081fb 0x6760768fac8333) (w 0x69e4a3908d10fd 0x7e61ce80e51e39 0x2112168c7351a31 0xb441ce42d3888a))) (q (q (w 0xf2e1338e928613 0x418201dc03b12b9 0x3a2c4c743d98962 0x143431c442b9332) (w 0x3fc1d9445b8df2 0xde470c44698712 0x60c6cb8d4c8953 0x13762f98cb6896b)) (q (w 0x73226fcc6b0a55 0x24e04981cf03ca 0x42520e6c44116bd 0x42fc07845118902) (w 0xf0450d83c48a37 0x14be3818d988a3f 0x11042adc3791fd1 0x2aa2d1c75d0ac7))))) (q (q (q (q (w 0x99c1bc8bdd199a 0x2e848388b9c8157 0x170e042897e8b83 0x168a2cbc5970b41) (w 0x2b5468c45a38916 0x4a466945c78eb6 0x17de6e489988bb7 0x331c089802d1cd5)) (q (w 0x245788c228c73 0x2c4c2da463d8cc2 0x196e63f89f68cab 0x38b2344c28b1c81) (w 0x3940b7468b8912 0x112c86c87aa8d57 0x101441f46f98eba 0x1c361bc867516be))) (q (q (w 0x1d843e8869b0fa5 0x1b1c668469b8c3a 0x1c6e1fa895c8e23 0x1c7649e861f133d) (w 0xfd40948dfb12b9 0x3b345ff898f12de 0x1c444cd86c7189a 0x2144bf9119120a)) (q (w 0x1c462408cac87eb 0x25723cac7651759 0x1b34445446788ce 0x3bc72c8aff1e3a) (w 0x1674399878901ce 0x113472b919b10be 0x191a3c4c75506f2 0x152c5c347a58bf2)))) (q (q (q (w 0x152e22687892336 0x1f2605a8123139d 0x225a408cc7712b9 0x18cc1624815967a) (w 0x18ce6648842858b 0x15f429586170ca5 0x13b2417d1170cb2 0x252276c4f11c3e)) (q (w 0x8cc5bb911d08d6 0x1243d740958a4e 0x33640468b590176 0x29940b4800e8a4f) (w 0x2de30180b690d7 0x14aa43fcc711fa1 0x22c5c884fb223a 0x17f43e448a18462))) (q (q (w 0x228e24589e88f93 0x2d8245fccc112b9 0x4444ae48d78912 0x24362c1864e8223) (w 0x2d72461c6311185 0x309c29549a18eba 0x14a43138a309363 0xe261c4895c939b)) (q (w 0x1be24e7c5df0c91 0xfbc4ae49d98e76 0x86c0758cf687df 0x346417d908a93d3) (w 0x10f43ac88fd09b6 0x11c6238895c91fb 0x257213fc27f12b9 0xeb44ae427584ea))))))) (q (q (q (q (q (q (w 0xec61d8895c875b 0x25721d7c3af12b9 0x11644ae43df87be 0x1196232895c88b3) (w 0x25721d9c3b312b9 0x4344ae43b5876a 0x3ee07d895c821b 0x257207bc0f712b9)) (q (w 0x44c4ae40ff81fe 0xea61d4895c8227 0x25721f6c3ed12b9 0x9e44ae43f387e6) (w 0xf6e1ed895c84f3 0x25721eec3dd12b9 0xe4423e4385870a 0xe1e1c3895c88fb))) (q (q (w 0x257222fc45f12b9 0xa044ae427b84f6 0xa0e141895c8503 0x101a205c3910815) (w 0xe4420044078722 0x100e1c884028803 0xa22142c3910509 0x11d44ae42898722)) (q (w 0x11ce239895c88eb 0x2572509ca1312b9 0x2c8c4ae4a1b9622 0x28c65a7895c9453) (w 0x257251bcc4312b9 0x2e244ae4a3b964e 0x2a46566895c94bf 0x2572565cb9d12b9)))) (q (q (q (w 0x32544ae4acd9802 0x68e0d1895c95ab 0x257256ccca912b9 0x1aa44ae4af199e2) (w 0x2c4665c895c8d53 0x2572589cb1f12b9 0x30844ae47e18fc2 0x2c7e6ac895c9637)) (q (w 0x2572528ca5112b9 0x38244ae4b219cea 0x2c9670d895c9647 0x2572593ce2312b9) (w 0x38c44ae4b2b9c96 0x2d3e6a4895c9677 0x3cf25a9cf9112b9 0x305c4ae4b578722))) (q (q (w 0x29ce539895c96b3 0x2572531ca6312b9 0x7ec4ae4b5da1ca 0x2d86843895c83f7) (w 0x433a5bcd0d112b9 0x321c4ae4b7f8722 0x40e081895c970f 0x25725c4cef912b9)) (q (w 0x1c044ae49d193a2 0x1186230895c8e03 0x25720f0c1e112b9 0xe447004b8d9d96) (w 0x15fe1c8857e973b 0x2572452c8a512b9 0x227c4ae4a4b9496 0x1b96372895c913f))))) (q (q (q (q (w 0x2572213c42712b9 0x108c4ae4ba19ad6 0x4561c881148847 0x25720dbc1b712b9) (w 0x2f0c4ae4bad985e 0x2a5e54b895c9787 0x25725e5cbd712b9 0x2f144ae410b8216)) (q (w 0x7fe0ff895c978b 0x2572234c46912b9 0xe44215417982f2 0x10ae687895c8723) (w 0x25725ebce7f12b9 0x18e44ae45c18b82 0x257665f895c8c73 0x210a5eccc7f02e1))) (q (q (w 0x205c09d84930932 0x5ca09dc0070fce 0x41b47d441ab8356 0x46c240bc3790786) (w 0x125440b4bdf81da 0x205e132826115b6 0x191a3c4c5e90f11 0x17a43c485f90a96)) (q (w 0x1e6c1c387528a97 0x28a45d58b868ea7 0xe1c22f83b28f13 0x2eae2ca85ee88bf) (w 0x3e0c2d080d51be9 0x2bf430e876b0b2a 0xb4e21a82d281ab 0x2da230bc61713d9)))) (q (q (q (w 0x1d7418449ed8212 0x217c22689148613 0x1e1c7ae4b699392 0x178c3ba4be386fe) (w 0x178e5f38c35138e 0x111c2f185eb17cd 0x1dd611a8e948bc7 0x33125f7ccbd1e4d)) (q (w 0x2ee21dfc3bf0e72 0x93c66d4bb985fe 0x1e6431387cc97e7 0x371c6be47998ed6) (w 0x222a5fec7bb1f06 0x3b40b38aff1e0e 0x269458c897a97ff 0x3cda600c9ad1286))) (q (q (w 0x16546be8dad12b6 0x301618a803a92b7 0x2cc2603c7450761 0xa4c1df42218442) (w 0x11fc8498698877f 0x4c41e143bf877e 0x15e400c41318522 0x1b4200cc353013e)) (q (w 0x1eb468c809f8a76 0x2b9a148c4410eba 0x19a450545798526 0x1eb61af84ea8d33) (w 0x11b6276846d179d 0x428a276c3770761 0xcac56d4bcf8e22 0xe245b74c11864e)))))) (q (q (q (q (q (w 0x2d04133809e96df 0x3ea204fc2eb1f5e 0x1182175c4370892 0x17a48cd44498482) (w 0x304e39a87aa88c3 0x25c260bc5e91341 0x12fa2edcb430bb6 0xa04342405380a6)) (q (w 0x30543c044bf8db2 0x17ec0948ee515ea 0xa4c5f7478181da 0x1fea5f7c1290d66) (w 0x3dc409747418e82 0x17ec51547fb960e 0x7861ef81e09457 0x3a62027c5fb009d))) (q (q (w 0x21fc26b4b0781fa 0x305688b852a90ff 0x21bc2da81290941 0x128655f8b950b1e) (w 0x9fe238827f0765 0x115a437c2810765 0xd4a22bcb3b0116 0xc744238a0b0aee)) (q (w 0x3c1c4e783831572 0x35b447e8c0909ae 0xbfc2e68698972b 0x38cc26d85e50bbe) (w 0x11045008d190452 0x273a17fc7550f0e 0x180c66a46998bea 0x2a7e3ac8a9e9813)))) (q (q (q (w 0x3c7a60cc7611529 0x10c41dc4c1b8086 0x5862c481609843 0x308e045810d039d) (w 0x1462613c2fb15a1 0x14663b287950b36 0x166e67e831b1fb1 0x14663b185290a31)) (q (w 0xa5e24d829715b5 0x1e5656d803f13ed 0x67a614c7351cad 0x5ba0cfc0df08ba) (w 0xedc2ed8c2b8406 0x30be6e7861b0482 0x318a618cb9d0b79 0x24a2617c0e1185e))) (q (q (w 0x30ac0758a9d003e 0x1edc2ed84e5233a 0x30bc2d087490b2a 0xedc6e7824d0482) (w 0x13942b745db98ba 0x15be8ce8ef31b9e 0x193c2d0855f1861 0x186c7c185950d76)) (q (w 0x15bc487801f120e 0x25322b7cc5d0bb6 0x2144cb43f987f2 0x1c948af86c88bb7) (w 0x160c32c84e71d4a 0x305235dc6db0f76 0xcdc5bf46c997a6 0x33cc17b80770e4a))))) (q (q (q (q (w 0x4541aa86bb14c2 0x117423784e509ce 0x168445b8df71122 0x3e0c2ca8bfd0d92) (w 0x13448ff898f1afa 0x15bc2ed8777003e 0x134619889da88bb 0x1eec36d8a4106a9)) (q (w 0x117452887491d36 0x20c4243885688bb 0x140648b0313ee 0x2a640ff400586f2) (w 0x2f141d08a13005a 0x32624989f8805b 0x139624d910115b5 0x139e7fb87e7034d))) (q (q (w 0x22822b7cd091299 0x182c2ab45db821e 0x38422abc54f0dd6 0x1aee0ae82af0982) (w 0x2a7a364c48b11cd 0x1f623ddc37901d6 0x25323ecc11b024a 0x1840ba43f587ea)) (q (w 0x228676284e690af 0x290622e83a312e1 0x294609e800300cd 0x21fc1698cfd0de1) (w 0x2cc434c88870a46 0x263a34cc7870456 0xb9c4a646f19646 0x21fe23383b485cf)))) (q (q (q (w 0x253254ecbcb0f9d 0xd7c279427b84f6 0x2c0e4ea893686bf 0x3de07b83890761) (w 0x3e7a5bfc00d12dd 0x35a45c34c2b849e 0xeba617d1691676 0x1d445094c318e96)) (q (w 0x3bd44b949d193a2 0x310e37889af1276 0x16a40b180dd0b41 0xfbc0c28d630de2) (w 0x7dc27840dd84a6 0x61406e906b06e6 0x1e206ec25307de 0xfbc773810b1ac6))) (q (q (w 0x58a06ec0dd04a6 0xb54612810b8d52 0x33ba0b1c4650b52 0x16a408541f79a2e) (w 0xb6c27884ab0de2 0x62c0c2816303ee 0x11941f786f11ac6 0x3764e880dd04a6)) (q (w 0x2fcc37f8b992199 0x27442328cef095a 0x274422c8b3d01ba 0x18dc2ea8a128217) (w 0x301c54e41639be2 0x58c39286e70cee 0x12b437f8d8d059e 0x119437885a919de)))))))) (q (q (q (q (q (q (q (w 0x42c06e89d11d36 0x116459e83ef14a6 0x81c478410b93a2 0x58e16c893b1246) (w 0x271c496918310a9 0x2b2c621847f1dde 0x1bc42d483ef1626 0x274474d899908ce)) (q (w 0x7de127810b01ba 0x8e467784ab1791 0x81e4e8846507de 0x28bc127c8d50c91) (w 0x1bc44c885a91dde 0x58c0858e9b1332 0x119c06e81f7040e 0x2cf4278847f13a2))) (q (q (w 0xb3e4e8845907de 0x17a440e8ef51235 0x3a6c4cc84670ac2 0x16a4777824f0de2) (w 0x3a6c4cc84670de2 0x58c08582cf1886 0x119c06e81f7040e 0x42e00680dd93a2)) (q (w 0x265a06ecb8d01b9 0x3761d080dd0216 0x3cd2036c06d1299 0x4144b5410b8b06) (w 0x11342f4859c82c7 0x370c70b896e83ef 0x81e007814d0ed6 0x138454786d90e49)))) (q (q (q (w 0x25bc1e69025095e 0x162c2cf84ff0312 0x370c6ba8dad149a 0x94c61582071b72) (w 0x3dec007814d0312 0x1dcc4b74207941a 0x3dec0078d15040e 0x26645b4899a840f)) (q (w 0x217c226891e849f 0x2532167c0dd1332 0xff44cb42d585c6 0xbd46b3824e85b3) (w 0x150c29585dd13ca 0x93c3d980dd01c2 0x1eca16dc0dd01c2 0x180c40e42e39b8e))) (q (q (w 0x227442f899b089a 0x37407082db05c6 0xb8c67389ac85b7 0x38412982db20be) (w 0x27f46ee8dbb01ba 0x6240c38f9d141a 0x167c10382d9029a 0x3d64105894c85b7)) (q (w 0x24dc4cd80dd093a 0x293412784ff132a 0x82e2f880dd1a2a 0x14ac2a189fb059d) (w 0x2834105886d0c5a 0x6241298f9d040e 0xb640a6818701c2 0x1c9a103c2db0b3e))))) (q (q (q (q (w 0x1bdc51a8d370abe 0x3652105c6b72066 0x14ac31685ab0e8e 0xb3e6ff852a849f) (w 0x1a8c280828b1ee5 0x1a2216cc1290d42 0x32ac1e282db8a02 0x4a416c874108fe)) (q (w 0x14aa16cc7690dee 0xb8e5278627194e 0xeca17ac2670b8d 0x28488343ef954a) (w 0x13ba22cc20103fa 0x156432244af895a 0x2cbc2afca3f09c3 0xc744ef45618e6a))) (q (q (w 0x136c01a84d713d2 0x10fc3ac817502de 0x6c05945c781d6 0x27dc2eac7950167) (w 0x18de1ef8a8a8bbb 0x26c233bc1791531 0x13143128d9b0eea 0x83c48446898eda)) (q (w 0x2452373cabb1276 0x238a378c223042e 0x2454007821f00de 0x3c03788e08e4f) (w 0x50439382090426 0x80c0c28d630316 0x438a109c3dd0742 0x84e1ee82130742)))) (q (q (q (w 0xf74393c2030309 0xf7433b8213020a 0x84c08282030316 0x39343d1421387ba) (w 0x52c0a0800f169e 0x84c1ee8203028e 0x84e10989908cef 0x84c39382231471)) (q (w 0x2414109c3dd0cee 0x2f602380bc8cef 0x1c9e46f822911e1 0x1dd6112822b1211) (w 0x19da3d1c20f126d 0x7c490486d9da2 0x84e109834a913b 0x116443884711845))) (q (q (w 0x308c05e800e8697 0x27bc0478cb31452 0x16241c283d70696 0x2d9c0f981ca817b) (w 0x130425d8a29011a 0x32cc17b408d8b12 0x27bc5b38451011e 0x35cc22c80a1017a)) (q (w 0x2342c48c23001e 0x2fa404789ee8143 0x162451481c1014e 0x65407d81c8817b) (w 0x84c04680bd0142 0x8a44c8886d0406 0x1e8c33b408d8cee 0xa2c708408d811a)))))) (q (q (q (q (q (w 0x7c4b840a1822e 0x33b460684ca817b 0x31143dc40fb84a6 0x72e757803a8383) (w 0x382a0f9cba3139d 0x37448242138ee6 0x11463ba87268697 0x7fa0a8c1511fd5)) (q (w 0x43c26f41ff81ba 0x5e60bd817888b3 0x175a0bdc75d1f5d 0x1dac4e644df8a4a) (w 0xe9611f83a48a4b 0x328a2ebc4b70f59 0xe145e144b7896e 0x19ae23b866a8cef))) (q (q (w 0x230a159c6fb0565 0x1bb420647278ed6 0x1dd63ab8c5e881b 0xc222cdc3210b35) (w 0x37401643098882 0x7ae08781ea805b 0x2b92005c00b005d 0x1da434f402f8d5e)) (q (w 0x1e8e3c38e328d3f 0x12d21aec23d06b9 0x8c43c444b58486 0x155e28185568f13) (w 0x2bda0e5c6650395 0x197425147ad84ca 0x6460c881ce8947 0x25321ffc3ff1299)))) (q (q (q (w 0xd8c4a646c78d8e 0xd961b2894c86c7 0x253213ac2751299 0xdb44a6435786ae) (w 0xdbe1b7894c86db 0x2532362c6c51299 0x1ae44a646c38d86 0x1af635e894c8d73)) (q (w 0x25321f4c3e91299 0xfb44a643e187c2 0xdc61b8894c87db 0x25321adc35b1299) (w 0x1d44a6435986b2 0x1ce039894c80eb 0x2532038c0711299 0x9e44a6406b80d6))) (q (q (w 0xf9e1f3894c84f3 0x25321edc3db1299 0xa944a642a38546 0xa9e153894c854b) (w 0x2532156c2ad1299 0x9dc4a642ab8556 0x9f613e894c84ef 0x253216bc2d71299)) (q (w 0xfcc4a642a98552 0x1c6e38d894c87e7 0x253216fc2df1299 0xb944a642dd85ba) (w 0xb86170894c85cb 0xae215bc2bd056d 0xaf414342b9857a 0xa1615e8284850f))))) (q (q (q (q (w 0xdd203ec2bd00f9 0xaf42044375857a 0x1e615e80788813 0x102a03dc2bd00f5) (w 0xaf4203440b857a 0x100615e8400880f 0x1aaa15ec2bd0805 0xbf438344038236)) (q (w 0x3212355c4d909ae 0x9ec340486d8bbe 0x19f4189828490e3 0xdbc17243138d02) (w 0x230e3b6899a8d03 0x5f60be817f05cd 0xf3a0bfc2d10e29 0x2872168c76d185a))) (q (q (w 0x17a47e948d587f2 0x11f2066c0cd0e5a 0xccc15b472d883a 0xe141ee88a4856f) (w 0x21c636188708667 0xffe1ff86c70f05 0xf32452c76117ad 0x237e25882ab07c2)) (q (w 0xe6439c87a70cdd 0x2eda3d3c75d073e 0x12c41e684e90546 0x13c2470c3e102b6) (w 0x2e0c8f444f187c2 0xdbc44b48e3844a 0x3c3439d900a912f 0x9240cc48f18736)))) (q (q (q (w 0x25ae7b884e6929b 0x2bfc339809f0b5d 0x231c4f180e50fce 0x1d743fd8f711fee) (w 0x7a40af47fb8882 0x4ce67e813282bf 0xf141bf83270ac1 0x2e8c56241e98782)) (q (w 0x12822b0c64d0a9a 0x2bd4641819b0aaa 0x372451785d31d02 0x26c677a87870bf6) (w 0x122c51f845503d1 0x541cf41e98f0e 0xb820b8c0ed02e2 0x27361b882ab0d7a))) (q (q (w 0x273e1b2827705c1 0xb5c4e8ca69001d 0x1cc4e84025804a 0xf8434049d187ce) (w 0x1dcc1f38f548d03 0x5d400a839893cb 0x86c075843f0b8e 0x1d2c086827e8b8f)) (q (w 0x27be1f684ea84ff 0x28361b2835b05ed 0x284e1f382a905a1 0x165427d810f0b49) (w 0xaac1f08bec89f7 0x1b5c27c86848b4b 0xc4401482849517 0x21fa341c6830a8e))))))) (q (q (q (q (q (q (w 0x1a3c5a3487f8222 0x1a3e39b8129166a 0x622547c0731ec9 0x241254ecf5720a6) (w 0x7c4884abb96c6 0x11fc3a78bd49223 0x142c08b83cd07a6 0x3a285c7710556)) (q (w 0x9c2565ca9d00da 0xdec0bd839d0036 0x209e413883b0872 0xf32572c06d040d) (w 0x6ca57bc2a902ba 0x1dcc2ca8d751b5a 0x2c4e03a81888367 0x13c25a7c11713ed))) (q (q (w 0x11041e544f18966 0xf8c5744b638d6a 0x2da624489f695d3 0x2f120d9c14f0365) (w 0x1d412d4ba384f2 0x3f9a5e1c187030a 0x43e466e4bc980e6 0x2a241034bd5893a)) (q (w 0x81e2ca83e30012 0x16f62de8cd90401 0x2a262ca8a071b71 0x2a2431d856d22cd) (w 0x2b922b6c6d510c6 0x218e004859507f2 0x2794172838b1419 0x80c43249e587ce)))) (q (q (q (w 0x2a26095918890cb 0x3e4a54ecf671539 0x10043634ae58ace 0x1aea5ebcc4d148e) (w 0x45431d91a31e66 0x16846d684ff0a86 0x240ae8dbd0b3e 0x313436085950eca)) (q (w 0x43c0074009916e 0x355a5f4ca570ca2 0x1246ba4bed8b2a 0xaac4e84bf3808a) (w 0x2d761ee8b5c9847 0x3096173910d05a9 0xf341e98a6d05c9 0xf3415182f694db))) (q (q (w 0x30ae6288a770716 0x2c9a616c36505cd 0x1e7c06f4b2784f6 0x99c47840df8b32) (w 0x1e7e03a81808b33 0x23c615586bd05c9 0x1eb2571c6b515c5 0x310e51e8b5f0872)) (q (w 0x16d21dcc4390771 0xe6a622c5b70aa6 0x1db45c04c499a86 0x1c4e38987ce9703) (w 0x245a628c53b0a79 0x1eaa48bc2ab0d72 0x1ac6614c5d8e62 0xb5653682d498bf))))) (q (q (q (q (w 0x29b624786ed1869 0x1d74367826b0cdd 0x1d762fd80b08cdf 0x80c00980870fb9) (w 0x203437a84ef1196 0x1554195838108fe 0x3b5c1e183c50dd2 0xae21c0c29313a6)) (q (w 0xda45c088eb00a2 0x13ac2eb836f167a 0xa8c33b43698966 0xda22aac46519de) (w 0x9d4256436987c2 0xbdc13a82e68baf 0xa2233bc2a5008e 0x3cdc5c8430f861e))) (q (q (w 0x203613a82de8deb 0xb4637f82a305a1 0xfb44f785d70769 0x23ae3ac8ad08baf) (w 0x3c5d78ae51e55 0x2746036807313a2 0xae679802b0321 0xb2c1528bf305b9)) (q (w 0x44c3a58387001e 0x11a45a983b5075a 0x6461b78e9b07da 0xb2e35e82a72185) (w 0x1c92231c21108c5 0xdd638591c706ea 0xe8e22e83a312dd 0xa12234cea316d5)))) (q (q (q (w 0xd9439442858062 0x1a12394c6c30db2 0x381a342c6c304f6 0x274e3b5861d0efe) (w 0x1a1679b86d70d09 0x307c5078a5b005d 0x1c7e35b871e805f 0x1bdc6ad8aed1709)) (q (w 0x170612a85c0941f 0x296e1fc825309e5 0x14aa572c3f91cf9 0x11f407d8b3d97a2) (w 0x296c5729117083a 0x3741fc8253143a 0x93450240fb86de 0x11f61528076883b))) (q (q (w 0x14aa33bc67705bd 0x2816129911719da 0xdbc6ad8b992221 0x287637b8b5b0d7a) (w 0x2d4e2c186df0e49 0x250c5c0c49d1eb1 0x2e164df89b912f6 0x2b2a5d7c24117c9)) (q (w 0x94c0d483e3151e 0x2b6413a90248353 0xf8e1b7855513de 0x14aa565cc0d21a9) (w 0x94c32b8bd30216 0xb7c5468ae48217 0xdbc1fc8a5b0352 0x21cc88b8acb0d7a)))))) (q (q (q (q (q (w 0xacc4a4465784a6 0x198435e86fb054e 0x9dc36c8d6e8567 0xdbc159841c9293) (w 0x28163108a048567 0x3a546c2770cfd 0x2f4e0368ad980e6 0x9d450d4be5871a)) (q (w 0x31ae13c83b0983f 0x31be154806b05b9 0xf6c154815d152d 0xf6c2398c1e82bb) (w 0x2a5e6718a0a88e7 0x287a60fc2750205 0x4843554c718a4e 0x346c2dd4c778912))) (q (q (w 0x1f443e987491bba 0x20a446045bb8ed6 0x33dc67f47d384e2 0x1b0c25f87269183) (w 0x1c9e2e48ffc897f 0xd6c33b8ad905cd 0x1b0c082810308be 0x3de13d83f301ee)) (q (w 0x418c5e78fb30ef9 0x110447e84d70902 0xf9c7be410392a6 0x1df61078c768cef) (w 0x2e1a3e9c7d30521 0x2eda56cc3f3183e 0x23e4259836905a2 0xb462668a271202)))) (q (q (q (w 0x45d4295862708d1 0xb721b4ca4f1e5a 0xfec0b744698516 0x5408f806687f7) (w 0x2f3e0ba839902de 0x9c476e80391891 0x1f9c557884102e6 0x20cc5e780e501da)) (q (w 0x40f442187f31052 0xe618e87590906 0xc261dc853d0611 0x14f4414827102fd) (w 0x5fe47e8383207a 0x129c3c587d302f5 0x2cc418480ed02fe 0xc74413884906a6))) (q (q (w 0x23f43ac882b09ae 0x14aa0bfc4410452 0x8de11b8c0b058a 0x1f4e47e86431cad) (w 0xd4a413c6cd1485 0x1f4c3714841908e 0x254c00d83790826 0x141c7244413839a)) (q (w 0x30b2371c65d0946 0x2fec01747d384ea 0x2544714848120c6 0x290c5dc894e9487) (w 0x290e056833e929f 0x3c37f835b054a 0x9d413c8b87143e 0x20ac4a784d6943f))))) (w 0x197467184a31172 0x94f8452 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,252559415088166876883751968787),(3,220453289377796),(4,5152358512251300070831924188340277),(5,65893726010409034861191301),(6,12953510009),(9,17593863946245),(11,5755942663878540451868),(12,227504470769102659421339790593436498524647688377516037),(14,405366852517666837),(15,16979533911),(16,4021840612566875078672),(17,62871669679760696973426833),(18,64986515060305552884154408),(21,621517536988675677631599059092),(22,12282175540),(23,2555883222985489329609869976092716),(28,741805673227416453661795021565277857101050132338682568720),(29,8412152194057900466201),(37,123708011634809),(39,314474553374898509820704751645),(41,9076694405056833142919),(50,885524789128048197636),(53,79723788034088),(54,84121834545192),(56,79723788017704),(57,84121834528808),(58,84122371432488),(60,648593671881523241),(61,684622468900487209),(62,83572548509737),(63,15101255887),(66,2040001),(67,247720521641435143),(70,100609676443681),(72,1139537163924217958),(73,61964495758257750625460372),(74,66195809783272061550067844),(75,4686035980413466574877),(76,468396903785209861),(77,14942047361034562379782),(79,110016861793418370311692329),(80,7932955736241567227927),(82,1139536064412590180),(85,31435797944126655579889693),(87,8301967165713808564359),(88,463922444504342535),(89,1365185175439756402694),(90,51682885181459),(91,69825498456095),(94,1139528365683712054),(96,802221719743082816760656986121),(100,391845606865674271),(102,309514329334900468891244347396),(103,1139537162514931817),(104,4612208486566060204064),(105,572024229395554366),(106,17114603735),(107,16980574295),(108,1040457422702567571),(109,2576081440877856162699231914672132),(110,12953264180),(111,628949711360424896934249136275),(116,16711360566),(123,1031410636598706216),(125,77078319172861790747041832),(126,314474553005990655443782287404),(127,10000425012),(129,20771641860736647532980918168276058116),(131,106115154288692),(133,123709488111769),(134,86321663090740),(136,10537312308),(137,10000310324),(138,702645114753835061),(150,9298203973619302105199),(151,1842001386330562566),(152,247725470047789063),(153,38387896039554180803002384),(156,6789226061979496546436),(157,1744443222983347055652775141621764),(168,7748456757111532191891),(174,968374534258720808),(175,57732923226604486394003590),(176,123709957595281),(177,123707407442073),(180,846764701547470995),(181,4575283473772683313201),(184,4279883343370335207429),(187,4685864843627626668057),(188,689133765310586932),(189,68723436593188),(190,70124191530241297738801192),(191,20937876534424597688551460826585038873),(198,36874525164759746403885085),(200,9335020881330796134440),(204,19345137664825822487609374),(205,69825297080375),(206,27203708975707365537128454),(207,344401981046658782732799406614358105686163),(208,490925348289355796),(209,118210654609460),(211,14905541204447678767136),(212,1013416031312617512),(213,314474553374592230958364270600),(215,4464530930843183751197),(216,1918587497101152796676),(217,8486470652292232568985),(218,292760367212527647),(219,1031425481684066356),(221,69826370822199),(222,5172492350612421461391375919718549),(224,9335115476716328812708),(229,31133566534276037996781593),(230,562985691240636436),(234,3210048755436209037334),(235,427876601297051668),(237,3837377657284981891077),(238,3468267126628559265811),(239,81915763957782),(240,1148557009911996468),(241,727940178971566247381821734952),(243,135254830145734),(244,38388006918205595376345110),(245,8227964015537009295493),(247,139101174227101),(248,563003285842878496),(249,4612208489316584226848),(250,74357424422001724364054665),(251,563009333559205917),(252,2353007120167293719528285115981830),(253,9408839381174766108724),(255,7785350241959946649652),(259,968380035038912647),(261,1148544913942167745),(265,7932924208294592167999),(272,563003284902879249),(283,631411082262823192958776557713),(292,4686036011199658041364),(295,9408884439713645781196),(311,5922750837791199965689772211765252),(314,95118829191208),(315,125905692565544),(316,90718635196456),(317,125905154768936),(318,125905155432488),(319,1130498624762978356),(320,125905692565556),(321,125905155432500),(322,887303695665373225),(323,1026915284114505769),(324,1026915284114505781),(328,110016861820443816769265708),(330,19647295278696244109811718),(331,571987392802971655),(334,609137833626438655983547187375),(336,30829748465705265861550086),(337,100617059360808),(338,96218475716648),(339,127005338427432),(340,100616522227752),(341,127005875298344),(342,127004801294376),(345,69823915704946625596334120),(347,860287595594170409),(348,1035923583015108649),(349,1035927981531652233),(350,9150449853405432553513),(353,563007134804353069),(354,77076658808251026444042385),(355,18438074320190232779202568),(357,1108012517094187048),(359,65894058020277164241461384),(360,5172623584950860120832261738430488),(361,1842040971433844782),(362,609136623815170812868958421032),(363,101715899654184),(364,77077581330136376671658009),(365,1148545463831027751),(366,6789194543930004275240),(367,8560118009300832780328),(368,8560081975006121230376),(369,140204712911063),(370,8560118009300832550952),(371,8560118009300698333224),(372,127008962699471),(373,151045309478398148029513392132),(375,220455974060076),(378,37782916828106973918961705),(383,38388007003771789273112601),(388,2535588432771522699445232151658516),(389,12819341489),(390,1013424279260496031),(391,1026924629963341877),(393,70126147164355527891656745),(394,127008962437172),(399,7932955736241568268447),(402,572013781216280623),(404,3837138962656239099909),(406,171523084570013731905919339154145211228185),(408,4464359792956422692869),(409,103366375186484),(412,139627533044989960),(413,562985691710201881),(414,17531453724441157293981700),(418,247725469846462489),(419,292768063793922065),(421,12952436760),(426,15302541516),(427,106114751782952),(428,97318524297256),(429,11879702568),(430,58337644381824382036705416),(431,869298094524981408),(433,106114751766568),(434,11879686184),(435,1148536115432775837),(436,1148557007630295197),(437,12483698833),(438,106114751537192),(439,12953460776),(440,11879456808),(442,345768926414258358594878222341092171448361),(448,2843679882733143457307897731566266504079155222),(449,562985691508899871),(450,12282388532),(451,12550823988),(452,12013690932),(455,4612230984222426505241),(456,1040449171868319797),(457,74357719601440902302318798),(460,32988905898004),(464,10268876852),(465,16980385985),(466,123708950962321),(467,468430991934496847),(468,101715899752500),(469,140202430685341),(470,846777896962129972),(471,846777896961998900),(472,828760198978109492),(473,846774597487591476),(474,846777896022474804),(476,563013729055580180),(477,79169199677481),(479,77077211823232327721869353),(483,8560329705974398378119),(485,468429890610700329),(486,855785096552431766),(490,1761301),(492,7121271975399778410631),(493,101717106917416),(494,101717107744820),(495,136901614297140),(496,106115288719400),(497,1107991623486570536),(498,2576175541247168623990706113273909),(499,101717107744808),(500,136901614297128),(501,16711606425),(502,106115287646248),(503,846774597487476788),(504,4685941425712012869679),(505,101715093651496),(506,2039848),(507,16711360564),(508,106115288473640),(509,119990351956544902012280852),(510,16711688345),(511,16711360552),(512,7084382990301290471465),(513,247727118711201811),(514,982941922646356913473246666773),(515,9150418326556760252457),(516,9150449853405433364521),(517,9150449853403419287593),(518,4685941425715099918383),(519,307028474806638644704122732566),(520,309521583553878441265960525846),(521,1393961288191071237026515198284697143901126680),(522,314473343748102608295335100441),(523,108312969494662),(524,468400752277233669),(526,8301904132362797957277),(527,869292045533159572),(528,70126220505415531740192793),(529,9335083923479846879284),(530,572025878662783005),(531,8449626711987856973876),(532,16980295801),(533,127008962355252),(534,77076142290419659933319322),(545,4685909879623900176409),(548,1013416031379775540),(552,1008889889078911009),(554,563017030409134125),(555,631411987850383259507547480116),(556,119860593139845),(557,1044962121573064870),(558,139103321989175),(559,842263300809064500),(560,4612235524108890636317),(561,436879402505281556),(562,106115557072948),(563,106115556941876),(564,6789194542828612812839),(566,1139516820946157727),(568,103915459944500),(569,1139511322648936488),(570,139100905775156),(572,1139528366354800704),(574,52896666505286962776145960),(592,11601907076523386260282246582388973902051986882585),(593,4464575992126815543303),(595,38083487868852574695555102),(596,454893802491289620),(597,106115691282591),(598,140200686117036),(599,9408708775685859410080),(602,5792966772361092284561),(603,1148555360443310255),(605,105015642783903),(607,77077470577600051557072936),(613,1144019320927789214),(616,11602018577521137802950402254271736206653722345478),(617,31435871794158843229233184),(622,53332421566486),(623,127008962724045),(624,4095636603756207259692),(626,572024226576769071),(627,314456416978594864540265103366),(630,828752501322186803),(632,9408708772937080242216),(637,118211258589317),(645,69822255308792517060386856),(647,74357129229057803783684231),(648,562985691509088288),(652,136904298946775),(653,48854727042712330370368120658547875844),(655,2287643987311497232388),(657,224306412503116),(658,140203169374423),(659,69520577224711166858862737),(663,1148544913673674942),(666,1040449725315408017),(667,563017031415865413),(670,4021840609816753848364),(672,1139547610023649437),(677,309521583406448604964677025821),(679,69827377635407),(680,125908510998661),(682,9076667382909312073768),(683,572025879065714767),(685,35061247124809994245414953),(686,7121289991448763277457),(687,2576168107864461350941290377101356),(688,309520072249210135816998191136),(689,37783211800350326656507945),(690,232759023551496071958751133700),(694,5152358506206670986287172134617223),(695,80274080735272),(696,77076954032733892203765910),(697,1787976884513071108),(700,4685936901221664596009),(703,968359691993366581),(706,184664628830322705),(710,68726725247027),(713,1751949738842415122),(715,1794196),(716,287233524912152361977518661673),(717,572014334193311791),(718,68726725247036),(721,4686035980413466746921),(722,9408879915220948369448),(725,9408884439714182652111),(726,463918594066161671),(727,119688268350334854356123680),(733,1148544363716599998),(734,69521425950588288814538902),(736,9408852893623250985012),(737,2039872),(739,544971292596740121),(741,6789122479188066156560),(742,572025876515348512),(743,1801492083522560018),(744,1148524020469325969),(745,572025878663061551),(746,153521189556928375632842383381),(747,77076142290418558675877928),(748,5152286701149998147341654684778638),(749,7933027780640057204869),(750,18740379584585983353618453),(752,140203236565127),(753,21104030033898618830230241173674639389),(759,125908712833230),(763,9297731023634443018295),(771,50033617788953),(777,4021840617514677665836),(779,1148541614735728785),(793,17531121683041232512786438),(794,9076816018191838306482),(795,140204444147764),(796,12349120564),(798,609136625549371947772552855685),(800,4021840617514879008812),(802,4095636594410358423596),(808,1286291),(810,252566065176379990021716885508),(811,76775312954707036444237864),(813,14646994047942407692292),(815,216060880781411),(819,468430992672219143),(820,572024229395554336),(821,9334845229950213267601),(823,4612154448320548741165),(825,1819489987478298665),(826,562979093835259945),(827,7932924198398114988072),(829,1130521714037350462),(832,8560158545545769582632),(833,584376917884737610024944574505),(834,8449590683741196812328),(836,1148541612319826077),(837,4611978782643293782047),(839,3800475183379724541977),(843,292764215503224854),(844,38388007003771790145626129),(845,9408961002007292469438),(846,4686035998006323879967),(847,5172633488774476053746941877870742),(850,495452590638030889),(851,8523364137141049639047),(852,1204276),(853,2398355982997856133142),(860,128108608659496),(861,7932924208295196221575),(862,15638257704),(863,70126220505415531538866201),(865,15638241320),(866,136904835899432),(867,16712015912),(868,38388007003774538052198453),(880,563003286043729937),(881,3635421659530673657595164001299092140122701849),(882,74356022284786945529905204),(883,1008893188150665249),(888,711654509541597217),(889,13503588686185123004494),(890,1031444175865364628),(892,563017027187785773),(896,1044961019980455988),(898,15053106167432971141196),(899,19647332212725034982252566),(900,9408965512752537133215),(902,309503145848709327832360493081),(903,292766963879583761),(904,1751935993403334700),(905,9408965512754282086577),(906,4612230989719984816164),(907,25994783133577488414113798),(908,172882718453373177816531445364251940995113),(909,136901613223976),(910,8412728730129971986462),(911,1071983720276959437),(915,522471439086608434),(916,125908041441320),(917,139103724937380),(918,9298019304593834606645),(919,4021822604766240948252),(928,1148548762098712766),(934,1031449124137525401),(937,9408947487359112798260),(942,4685936918815997894663),(943,4686035996358533046294),(945,2040039),(954,38388007003775639980097581),(956,631423777755140872551546732710),(958,35737819144217),(959,1148541614467727495),(960,314466089639593440526574231573),(964,77075441183528923159470132),(968,562985691710226461),(970,34088551882759),(972,140203706245335),(974,1035946124077375622),(975,55616491349509745386070056),(977,572025876515356719),(978,436899747228942415),(979,37782769240639186508480532),(982,215419098289421144135301373970),(983,126457864577158),(986,572017632124198943),(989,4464404830053617344537),(991,98531513050719486512644174),(992,7047219239441146486809),(993,69827377619015),(996,563003285573984281),(1001,8560118007649551155240),(1002,9408807852129016660127),(1004,1751930493294796804),(1005,571987391796207641),(1006,216055242866692),(1007,1466516),(1008,1121500773101920308),(1009,213858904293420),(1010,14905261975772418277405),(1011,222652312633348),(1012,3318039),(1013,224851335888900),(1014,8707908163813708087502),(1015,292756517445337105),(1016,3763487110844574400551),(1017,3252489),(1018,3318025),(1019,3350793),(1020,4575283464424686755886),(1021,20770952164723053391646307299595911193),(1022,3285261),(1023,314465183056012789434441646124),(1024,572004985794387999),(1025,8214690355266556165292223898001429),(1026,1148553159809441964),(1027,3318031),(1028,3350799),(1030,70124486732196270561460264),(1031,3252501),(1032,846777896961876020),(1033,3318037),(1034,9408708775686530392221),(1035,38385424153325907137044505),(1036,67103315912816914783772817),(1037,127008022913159),(1038,869283249036443676),(1040,34088820334614),(1041,3350817),(1043,4612140932572455116853),(1044,3252517),(1045,436884902009765913),(1046,3350821),(1047,17114603680),(1049,3252519),(1050,1013428126947205273),(1052,3350823),(1053,216057927548972),(1054,14646976032994075500562),(1055,217707194990636),(1056,14314894102872073764880),(1057,222105241501740),(1058,224854020571180),(1061,1837515932202229766),(1062,3285297),(1063,4612231007312170688537),(1064,4612208495363898400838),(1065,213861052039244),(1066,563003286043754525),(1067,184665178586120197),(1068,220458121805900),(1070,1918587496001439842308),(1071,544968543952085012),(1073,968380033025499176),(1074,103914653884478),(1077,6936696435076882374790),(1078,563003285842427935),(1079,8449455560357066211380),(1080,1031448572635545640),(1081,123709957873817),(1082,463904850170945558),(1083,67625804152854),(1084,572025878461554743),(1085,3318085),(1087,869295894159401012),(1088,3252551),(1089,3318087),(1091,222657145061452),(1092,1824007332880343058),(1093,217709342736460),(1094,9408974489714014150812),(1095,1837518131762454546),(1096,15101075601),(1098,1035946122063691804),(1099,9408708775684718436392),(1100,3578916070821227339793),(1101,3318097),(1102,1139528363938881564),(1103,1148524020133584948),(1104,21103604058719614348968641140684431378),(1105,572017630178107414),(1106,140204443902004),(1107,1769943792292634630),(1108,609133602644441514852582883474),(1110,77078097870501145153880262),(1112,8523251547150365327510),(1113,3210012722241076428825),(1115,2072795),(1116,3837386693622905561120),(1117,3800421130838347161625),(1119,14429691956),(1120,1148576860777745168995188323105316881930813444),(1121,16577388670),(1124,4612140932571314167849),(1127,391848905400557599),(1128,436884902009708561),(1130,9408708769087514419240),(1131,562985691240456217),(1132,140202833862860),(1133,1134992872366907445),(1134,125352446599209),(1135,8523265057397880832040),(1136,532372554315810976548017905704),(1137,122106193817057960447385617),(1138,1819489987679600669),(1139,38388007003774538052255797),(1140,2068937015120757474300021983723524),(1141,544968543952085028),(1144,8523224525002375233576),(1150,4612230989719984775200),(1151,105007051874326),(1158,15101313229),(1160,684615321202122776),(1163,1040457421293019176),(1164,562979092895604761),(1175,2535600813079015723810575825969174),(1176,123314012683421475182051360),(1187,571992889958408224),(1188,127008962355240),(1189,1475906168979655303174),(1190,172884214037600916159510796999939458318356),(1191,11510674746973671888153014305631750230282529472537),(1192,436884902144081945),(1193,4612230989720119058468),(1194,14456672959355533238530143528209760260),(1195,311980234963780165804189007894),(1196,562985690300915729),(1197,1108011417515778198),(1198,14094147636),(1199,8449613206687204286623),(1200,36572035423906712019771398),(1201,1143998427991883804),(1202,13154623641),(1203,1116976830227611700),(1204,29140346839060),(1205,314463066513378650913555816466),(1210,292768063391260689),(1221,140203236507838),(1232,563000534983155732),(1240,314474553190453592580847755289),(1248,292766964819157021),(1249,463924093772251215),(1250,15369609364),(1251,69827377741886),(1252,572025878461472799),(1253,3837215523849904463880),(1254,8523220010955307024424),(1255,8560320669634796781608),(1256,8486470648441861120040),(1257,9408875429215654789326),(1258,572025878662799391),(1259,7564052382712138514580),(1260,563017029201076269),(1261,21103522817663573781386730943262277636),(1262,1071984270166614182),(1263,287220224957064504800886964228),(1264,15101255840),(1265,287220224957064504802296365062),(1266,70125630461850188782829608),(1267,4280108551391263760425),(1268,292763115857354777),(1269,572010482681241625),(1270,15369183365),(1271,7121298999746991915048),(1272,51682885394454),(1273,2056340),(1274,16980476052),(1275,34088551882774),(1276,391847256133115935),(1277,17114833132),(1278,1148539965200285846),(1279,140202162249881),(1280,572025879938170940),(1281,87421443301508),(1282,1148541615004459161),(1283,16980566252),(1284,8301863582922177691784),(1285,3320765255823988736044),(1286,12483698728),(1287,1148555909259911376),(1288,17114833084),(1289,77077802506396240417185832),(1290,1148539963723669556),(1291,1783495277937418316),(1292,455608181404255965171851526174),(1293,846777897297674292),(1294,1148544913673560104),(1295,77075109142135596252561448),(1296,9408668240539762811030),(1297,16712122597),(1298,623991906020791995925702058141),(1299,833201119059836952),(1300,103915527053364),(1301,572017632325853206),(1302,106115221414045),(1303,572025878663061566),(1304,136904768413748),(1305,8191322758108935544991),(1306,1148544913942167758),(1307,869295894763405364),(1308,84122639171612),(1309,828760199582089268),(1310,544965795038658580),(1311,572024230267854903),(1312,1139534415145738326),(1313,71938096822548198350643335),(1314,572010484358963225),(1315,16711868600),(1316,4501528025423814238227),(1317,103366442246196),(1318,1144037465621373086),(1319,140204712845519),(1320,46196027622603199355924068726632161286),(1321,9408708773486836048025),(1322,869299194304897169),(1323,1761428),(1324,4686036011203349094429),(1325,8301904131263286157352),(1326,391848905400533023),(1327,623979815286658157105034461236),(1328,125358352932996),(1329,139104999415860),(1330,846764701413154949),(1331,1040449725516660871),(1332,968375087236694163),(1333,123614657439076978249580550),(1334,572025879065534511),(1335,16980222140),(1336,1013396238090027144),(1337,1139511321576022068),(1338,16711925975),(1339,140200551833772),(1340,572010485164269593),(1341,725165861937872960),(1342,725163659088871452),(1343,544994935452770372),(1344,571987392601514009),(1345,572025880273846332),(1346,8449590684840776802444),(1347,69825498669118),(1348,1318507669546836975705700224253956),(1349,127558718431396),(1350,8707908163813707718696),(1351,8301904129062719234088),(1352,139100905914420),(1353,299612320325443395514253123604),(1354,140204713099486),(1355,17282053276058649941619585716565934112),(1356,100615582834820),(1357,571992890495336480),(1358,828762947488784520),(1359,4464404828953904390164),(1360,563017029805056045),(1361,522450545815232532),(1362,10000318516),(1363,4612235521360111607837),(1364,10268876934),(1365,8322490455),(1366,19647369056666439204921348),(1367,1787946096174227460),(1368,571992890495352870),(1369,9260828538733800685597),(1370,86321931657350),(1371,6789122481387425824901),(1372,1751935993403244575),(1373,86871619854359),(1374,38388007003774538052255804),(1375,4095636601008770613294),(1376,9408807852679108116639),(1377,571992890025443359),(1378,2535588431865418743148354831089696),(1379,2576175541246984021427135044763676),(1380,31133160660864922755940356),(1381,1013432525396377759),(1382,1022418281489924148),(1383,47832446869511),(1384,522450545815232548),(1385,572004985794191385),(1386,968361341596360756),(1387,572010484829143110),(1388,77075441183528923494252584),(1389,34088551882790),(1390,1139548160517324957),(1391,122609975935006),(1392,119989097514885949906165778),(1393,4464566958540355608614),(1394,8301904132362797785128),(1395,571992890495377446),(1396,869295344135151769),(1397,8781695134059420057773),(1398,130857454665901),(1399,9408974512256620175567),(1400,8412661156898135056436),(1401,140204578291884),(1402,4685909891719534927897),(1403,7932955736791659372584),(1404,869299744127836317),(1405,2398355985746165424149),(1406,140202833797270),(1407,218254266122244),(1408,9298230997419579277484),(1409,711638568502304823),(1410,436871705521209361),(1411,21104030009139818081420627422470307865),(1412,4612235521357964099629),(1413,14362927247),(1414,74355948497810652302508182),(1415,17114833069),(1416,828760199649271860),(1417,6789122479188201316392),(1418,69827377741871),(1419,571987392802840601),(1420,123709488029855),(1421,869295886642167824),(1422,127004800630824),(1423,1148524020200898612),(1424,136903627317300),(1425,14429659188),(1426,828760198978150452),(1427,8449437548705657290792),(1428,71333560125763489279221905),(1429,1121496923536334900),(1430,981896879624298639),(1431,69825297104947),(1432,563003284902903825),(1433,563003286043729945),(1434,391858252256043033),(1435,1212499),(1436,9408947493956786569375),(1437,9408636702147627589684),(1438,1148541614669004960),(1439,5829635045886955806761),(1440,68726724976693),(1441,819741999438700567),(1442,16712122600),(1443,30240126844950),(1444,563000534983155748),(1445,522446696249237523),(1446,391851654649405462),(1447,83017289097269),(1448,3579060197555785949209),(1449,1071980420131061933),(1450,609136020496080732015968829588),(1451,864795044049289269),(1452,76473819184913245789143092),(1453,140203236532443),(1454,76775866167856072209104948),(1455,562982942461566996),(1456,1148557008099860532),(1457,4612231009511999447081),(1458,40877493286884628375772194670289092628),(1459,7674624745370176069774),(1460,292764215905869846),(1461,140202632208556),(1462,1126035161940942995),(1463,5866771763054439981108),(1464,100615985537171),(1465,9408947493956987871391),(1466,7674552683927042113669),(1467,8080520668986331078804),(1468,8523220017003157962804),(1469,292764215905927199),(1470,127008492937366),(1471,12953002038),(1472,4685936895723972141087),(1473,562985690569318417),(1474,628949710769930917195077296169),(1475,9408623198495705374772),(1476,139100570230836),(1477,1013428127618293917),(1478,16711606324),(1479,127008961380404),(1480,14430011540),(1481,562985690770677785),(1482,170161290001531969162397580005119432589343),(1483,572004985123282975),(1484,130857454641328),(1485,4686036011199792324653),(1486,5756068781163868618805),(1487,1135012671898640540),(1488,1044961022799355956),(1489,824242853374230568),(1490,14905261979071758606377),(1491,1144019871287582878),(1492,963857191877664901),(1493,125908712874190),(1494,14698094644),(1495,123709488111775),(1496,118209782145156),(1497,936861435589664925),(1498,79167588868105),(1499,106115557081245),(1500,4280113054993776779309),(1501,8301904129064263073949),(1502,9076694401758298259591),(1503,38387490413869084560539692),(1504,436884902143983641),(1505,4543735175809477337035644383428648),(1506,100616321048628),(1507,572025877991710751),(1508,828746454143115304),(1509,1130504672546816052),(1510,76473781926588440723759145),(1512,140202833731744),(1513,84122438541352),(1514,572017629506822169),(1515,9187446928192572686389),(1516,14646962506250126950404),(1517,9076798001593969074199),(1518,3837170492802037260324),(1519,4279883343371408973829),(1520,16711983319),(1521,2576175535806227528339347684556831),(1522,824257148368265256),(1523,572025880273715260),(1524,14429692038),(1525,7932955736241568268423),(1526,1108011966599970950),(1527,38387859348748908074704921),(1528,126451958226985),(1529,135254359744647),(1530,139105000005820),(1531,9076843046387410083975),(1532,7121298996998213673105),(1534,16980304060),(1535,16118796218247631296296920847959080966),(1536,9297717512285737893918),(1537,314470321470447071964445335577),(1538,69822218027972258880102425),(1539,1112490274037334068),(1540,69825498406943),(1542,123709756276895),(1543,3837138962656239230993),(1544,61026586763311),(1545,563013732343971891),(1546,123709689544864),(1547,4612122900580148682772),(1548,140204713124062),(1549,21460573363691889757585447),(1550,6936718953624775065733),(1552,522453294862737428),(1553,69823399006939383589814312),(1554,574473698252265853157117050920),(1555,4279914871318385139757),(1556,563017579560869933),(1557,9408668240540165390376),(1559,631412290081838163164841181236),(1560,1130506872912248884),(1561,7121271975399778410649),(1562,69827377872958),(1563,572025877991792671),(1564,292764215100563473),(1565,9298194926832661831741),(1566,138548934615101),(1567,274853519207667371243443904518),(1568,1148544913472061599),(1569,2535600808242131822202296369053714),(1570,47834259382294),(1571,6165973851538228195355205413535749),(1573,572025877991768095),(1574,16712007895),(1575,77078282130749906077515828),(1576,4021840619162602684460),(1577,571992890830749727),(1578,292763116058705949),(1579,562985690569449504),(1580,32946549349750620708782124),(1581,19275915559573569869821912760382242852),(1582,563013732344291388),(1583,53198639737299335484858408),(1584,138553766912117),(1585,15101313231),(1586,17114603727),(1587,9933209732),(1588,100066161860671),(1589,6789203541231573303336),(1590,4685909879624235933725),(1591,55617340003327623834951720),(1592,5172583961500354207818467184451729),(1593,4280131070491999150116),(1594,563003285104205849),(1595,292764214496583705),(1596,4612172464368527310884),(1599,1787959290313760772),(1600,184665178854596613),(1601,4612235521360111845453),(1604,423386198426509337),(1605,257510570782376071020819980296),(1606,1040455223410417811),(1607,69827377872990),(1608,7564011834922329342097),(1609,1139531116677685405),(1611,572010485097168925),(1612,1744440747103489872843257378029572),(1613,25993897505195122300600324),(1615,34088551653395),(1618,436899747228819487),(1619,17114833101),(1621,391851654649405465),(1623,37479061866046405432672284),(1624,37478951172067865758367772),(1626,108313439338637),(1629,544994935452770340),(1630,4685972942113311342617),(1636,1823973793681547270),(1637,69822679752751),(1638,391843407506776071),(1639,9408708775685859311775),(1640,17114800360),(1642,69825297080351),(1643,35737282273297),(1644,15436669071),(1646,279253416822431769),(1647,140206803957557218117685623181800013733892),(1648,4280113054993441464356),(1649,3837386691975785865248),(1650,38083524784860919274766366),(1651,4612230984222426505236),(1652,292764215704543254),(1653,292764214429425683),(1655,106115557081140),(1657,130307430326404),(1658,1139518470817554580),(1659,292763115857379348),(1660,463906499438460975),(1661,563013731270230075),(1662,69827176046639),(1663,2089231806845254059076751081005060),(1664,2089231806845254059076751080964100),(1666,468430992672694351),(1667,257507245719818253582884552710),(1670,292766964148076561),(1672,2068961776641626276041733942878212),(1673,4575283472122811891761),(1674,1040449725516685447),(1676,563017030878896181),(1678,16712007806),(1680,887265758219247657),(1681,2361444477154332344336),(1683,405368501919383568),(1688,16980590821),(1690,122060220588185),(1691,140203236270257),(1695,1044961021591658672),(1696,1044961022799061125),(1698,572025878662602781),(1699,7010591510958125006983),(1710,4280131071041889673284),(1713,828750302635262087),(1718,436896997979987999),(1720,824246153117843588),(1721,100615985488004),(1722,135254360244374),(1726,1761476),(1727,47833453633555),(1729,1720453),(1731,238708374383042582),(1732,436878302859436054),(1733,436884899660742676),(1734,140202632265903),(1737,68009715161149554038136982),(1738,140204511650014),(1741,140202833731774),(1743,139104060186781),(1745,139104999710877),(1747,1148548761964232863),(1748,140201625485471),(1749,17114800357),(1750,1108003719927685270),(1752,279253417023758361),(1756,1108007568553951367),(1759,74357461301979076927676551),(1760,1139538264443338916),(1762,140202833338525),(1764,4686035998007800373303),(1765,882769302665994290),(1768,14094147737),(1769,14429692057),(1770,58337607600936672474431647),(1775,292768064666312729),(1776,571992890830741529),(1779,69825095983126),(1780,4685909891719199383577),(1782,571992890830938160),(1783,16577495188),(1785,140201625657503),(1788,571992890495352854),(1789,571992890495377430),(1791,7563957791726800871560),(1793,436884902144081949),(1800,7932955736241568268438),(1804,454892702778335252),(1808,571992890360979485),(1810,4464566959640202780692),(1812,292766964148019217),(1815,423386197419933718),(1820,8523251547150365376678),(1822,71939646596776409689276550),(1825,38386715538020300621275180),(1828,727940178971584252433408524294),(1830,711647912471830561),(1833,391842306719981593),(1835,563000534513369133),(1836,391858251249369095),(1841,562985691710218269),(1842,122601385639958),(1849,16980410556),(1851,140195182403647),(1856,572025879535558743),(1857,1148555359436914878),(1864,16845930644),(1868,4685909894469454929945),(1869,139101174472756),(1870,75564874335441879613825181),(1872,139103589367860),(1874,1139538264174731440),(1876,123709957546129),(1877,544996034964398118),(1879,463926291520200745),(1882,83572547723273),(1887,463926290647785513),(1889,454892702778163205),(1890,3837386660635610390535),(1895,33539064520742),(1897,391843405828882440),(1899,4058752127205888040982),(1901,140204712927415),(1905,47832447107091),(1906,423386197419933721),(1908,1967616585244835444633674426081297),(1911,1144031963700273247),(1912,9408965504507206557855),(1914,69824827285535),(1917,572017631654305817),(1918,572017629976780822),(1920,38386900045993434027507756),(1921,15235317908),(1922,391848903789715464),(1924,30829305680793252013326340),(1930,71939646596753318401589398),(1933,1475820599486753849348),(1937,563003286044024861),(1940,572013781216305199),(1947,125908712800453),(1948,3542193746400837730332),(1952,1783478785128718412),(1955,9408965508355497320620),(1957,391847256133115929),(1958,572004986935042073),(1960,671102868623106084),(1961,140203236565158),(1964,463904850171043881),(1973,1148555359906750654),(1974,423386197420032007),(1975,572025880273846364),(1976,391835709717291015),(1979,851262251309916213),(1980,51682885427219),(1983,571992890025435161),(1985,1761413),(1987,38387232159450402621153321),(1990,38387232159441056772317225),(1993,126457663250599),(1996,122406949154115208255578133),(2000,454896551270432809),(2003,2089231806845364757556692634509333),(2008,572024229798355023),(2015,1842020078028251140),(2019,4612122903329531928601),(2021,391843405828792327),(2022,30829748429675369062522886),(2024,1819524072808636460),(2027,454896551404675113),(2028,554003234286264358),(2030,436896996973273119),(2031,240189082819664412155060797484),(2038,436884902143926289),(2039,391835709247488007),(2040,98531291680769657035685929),(2043,238713322386694149),(2044,123616465476733266517180420),(2045,906210194384828244073138995238),(2048,572025877991931983),(2049,140202833338513),(2052,9334836215053907296401),(2055,36876517642827479434805287),(2056,869283245211238428),(2059,3726535066004918345748),(2061,454899300049461268),(2062,4280086022948169146423),(2065,9261094287949012394078),(2070,314454301432251563378183651334),(2071,59847953106111429574983815),(2072,119860794851473),(2073,140203236565190),(2074,9408695262138332397718),(2075,14631444625),(2077,9335061411523855908892),(2078,1783461190794838047),(2082,101553347939368098071150657),(2083,725163654659670032),(2087,140204511649982),(2088,1148555358832697527),(2093,98530332310453589293457414),(2096,7010591510957521100935),(2097,1819489987813892140),(2099,572010484829118496),(2102,571987392802971689),(2109,292758717542432797),(2120,4280113056093489889316),(2124,53199193144132843315757192),(2125,144128933447737351),(2131,391830211957825556),(2133,140202699489439),(2136,454899300049502253),(2137,454892702778236933),(2138,1013398437112283152),(2148,4095636590562067726380),(2149,7084261362870419718199),(2155,1139516821214593183),(2161,8301863596116719902868),(2166,391843406298685460),(2170,140199477895263),(2173,463922444504784918),(2179,716158662817661060),(2181,3837386691973973352455),(2183,171516769580832406488843954350690505269270),(2187,15101173920),(2189,391848903789715476),(2193,5922750836580945777829956307550212),(2195,418872699906048006),(2197,16980582629),(2198,15089828479207433445385),(2201,70126220757663846895968406),(2202,123709689569486),(2204,37479061866046405432614940),(2205,37479061875055253954797596),(2210,436871705521192977),(2211,287220224957064503152223617030),(2219,58337386136381010359820311),(2231,76473782494087081736003741),(2232,139104127500494),(2234,1148557005885464733),(2236,2068961777548874065597864459100166),(2238,67102135271650004401569934),(2240,463901001746030614),(2242,8523224525002106986646),(2243,436900846203306001),(2244,19647295310230786880356356),(2250,8707800064226497896593),(2253,563017031751532604),(2257,16979968157),(2258,3800421122591875735577),(2260,1130507972356915350),(2262,292749920375586836),(2266,3579060193706555678737),(2272,1022421581367271574),(2281,126451958227045),(2282,126459139006569),(2284,16979959965),(2300,1026853704080728105),(2303,139103321989273)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2728312 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10d4169884b005d 0x2b12425c94f088a 0xc2c16e4ac58bca 0x44b40ba430b8792) (w 0x337c23143c982de 0xb525e7c37919ba 0xaac0a783e71846 0x2fee35c8661078e)) (q (w 0x12f45e98a0d11e1 0xf9c78a8e390282 0x1bdc35e82ab13ba 0x283c2d591349817) (w 0x2d6c30e8d950e8e 0x62c09f8bd2983f 0x1bdc3cc824e9847 0x1e663b488ac849f))) (q (q (w 0x1da416587471de1 0xd6c15382e4915b 0x2e6412742a78d7a 0x93e1b786f70d7a) (w 0xab40358159205d 0x1c4440542ad8a26 0x1400d80f10bba 0x3442078c26b000b)) (q (w 0xd14009817301ca 0x8442318db10242 0x2834575426b86f2 0x18945b98c410f32) (w 0x2d6c35e86f70ed2 0x29dc506880c85cb 0xf6c1558e39097a 0x217225ec6bd070a)))) (q (q (q (w 0x2e9426b4711816a 0x82462a479989b2 0x203619a82b88413 0x1a7a575c2c11479) (w 0x156a34fca210ea2 0x122414689f71512 0x28861bc813116f6 0x1f9c67b903d0f31)) (q (w 0x46408f806115fe 0x466108816f02ea 0x2b040ad874b0d3d 0x1e663a982f68d3f) (w 0x4360868c1d0765 0x147c2498499107d 0x2a2661e89c08927 0x18d2238c47110dd))) (q (q (w 0x17457f4635870e 0xde45ee896090df 0x99404c8a3c9583 0x4604149812b0276) (w 0x4ee1bc81311eb2 0x2032032c0650599 0x12cc5fc404d809a 0x15cc19482cc901b)) (q (w 0x18c64542cd877a 0x3744804329844a 0x178415b490192da 0xde433a42b79ea6) (w 0x466c18287a88bc3 0x1ea606e890a860b 0x24925bdc43919f5 0x26121b4c9b506d2))))) (q (q (q (q (w 0x2f6441f47a98f52 0x40f44378172974b 0x184556486f955a 0x2faa5ecc17502de) (w 0x31c164800f0516 0xecc07982730506 0xe1426d842f0832 0x338a139c0e10cca)) (q (w 0xa0e505853d18ba 0x133c141851d1589 0x202c4128bd904e6 0x16a401d86651572) (w 0x1234114886d0906 0x5bc0308aae84e7 0x180404e428382ea 0x2abc0ee80cb03b2))) (q (q (w 0x284009409d81e6 0x97c762809d0132 0xe1414180e10766 0x3fdc072886e813b) (w 0x11fc1398bd90143 0x32e3aa821718ae 0x121c24084410e19 0x7661a187fa81e7)) (q (w 0xb3a0eec147046d 0x461a037c45700de 0xb3426e88870bf2 0x10d42439063107e) (w 0xd3c4688fed1662 0x2ab211bc22b18ae 0x25d43f785850832 0x23f40ec4273869e)))) (q (q (q (w 0x14aa0ecc2291056 0xa0e37b8b5b0e3e 0x16ec2df811711fd 0x254a166c5950ed6) (w 0x23046c542cf8bba 0x133e114837919f2 0x732287c1590a1d 0xf9c0d942cf859e)) (q (w 0x177655286e48367 0x250a300c76b1529 0x135a38fc97b16d2 0x39323fdc44118d2) (w 0x1c7c3fd86f116ea 0x1ebc08b8143001e 0x79c2df8db919b2 0x79e2ca876b13fe))) (q (q (w 0x1ac0389107038d 0x71e1b88dff011e 0x79e30081e71209 0x111c79185e90ac1) (w 0x3c0478c5e8ac3 0x241238fc5db0a56 0x26440f387fb9646 0x10c426741e792fe)) (q (w 0x133e114833110be 0xcc407281031329 0x8a44cc896f039a 0x1f5c5b38af29017) (w 0x1bf42c080a9067e 0x2d1c295847f0516 0x59c1b881c713ee 0xeac081820308a2)))))) (q (q (q (q (q (w 0x248c07080e501da 0x1df43dd81cd1276 0x202c4d58973135a 0x79c0b2876b0c02) (w 0xcfe27e84be8207 0x1712228c6011331 0xb82028cf9300a2 0x24da170c27b0d86)) (q (w 0x1c7a25fc96f0efa 0x7940fd471f8462 0x2bc44eb83170766 0x15142a18a0d085e) (w 0x68c3a9894f143e 0x1a1433191d51326 0x1dac2d487bd0a56 0x2b541d581110b2a))) (q (q (w 0x22e4251884a83cb 0x3c19f91d51326 0x2b540f285490a1e 0x1dac2d487bd123e) (w 0x158425f896f0b2a 0x11444ca82290eaa 0x40e4c8810303ce 0x15820f2c5cf201d)) (q (w 0xa2c3bc41e78446 0x45c4fb8b4708fe 0x1dac381850d0b8a 0x235c4cc41fb8b2a) (w 0x25fa18bc96f126e 0x1d640f341038206 0xcc424c8bce867f 0x24dc48282111b62)))) (q (q (q (w 0xb344b744bf932a 0x11862268460859b 0x11fc14587411c79 0x16fc08b83c1168e) (w 0xde42ca876b1a2a 0x9ac482450d83f6 0x1a1c4b7850d126e 0xb344c886bd0dee)) (q (w 0xcfc00281cc84d7 0x2472002c90312a6 0x14361d58b390f82 0x38423f8e911d05) (w 0x1c8c0e68fc70a7e 0x143429586df12fe 0x25bc0fd8005109e 0x93c35e868708a2))) (q (q (w 0xbdc17c8a0d13fe 0x22b437b876b16e6 0x2d1a002c2cd04d6 0x144c841fb98fe) (w 0x1bf402882dc800b 0x1d2c00787cd00d6 0x21fc1d682590226 0x9d451b8a4b0bae)) (q (w 0xdbc40283ed08ca 0x2c8c2ca876b0206 0x11942754051800a 0xdbc40283ed0972) (w 0x143b580510206 0x1ae2cb852a80a3 0x24dc1088c7712fd 0x144127896f0ff6))))) (q (q (q (q (w 0x14aa081c991000a 0x1d3c74185ab0126 0x28a400783b304fe 0x16546df8ad50756) (w 0x79c552891f0ed6 0x10ac63085951b7e 0x1dac5b982f704ea 0x180435e88ad0dee)) (q (w 0x93c081899912fe 0x2644300800500a2 0x247c5db8b28800b 0x1d342c58905109e) (w 0x1c8433f8a8b0dfa 0x475436c82770e52 0x264430089990d5a 0x1dac40282f106de))) (q (q (w 0x40e087855080a3 0x1ef4332817f1209 0x19745988a9684b3 0x24144c980390706) (w 0x7cc12c8995126e 0x136c26b831d11fa 0x1d641db86e70882 0xe600284511a6a)) (q (w 0xb44828844d1565 0x9663ac83b71206 0x12cc1f0846b09d5 0x25fc48f836f100a) (w 0x114401c8259109e 0x26440028d350ed6 0x96636c8a8c8073 0xe42ca815b13f9)))) (q (q (q (w 0x3f1c4bf4039800a 0x11fc4cc89051322 0x93c15586a30e82 0xe437b86bd04d7) (w 0x1469a86010ed6 0x24140bf897e8073 0x26644c891d300a2 0xedc69a86010f7a)) (q (w 0x9aa028c039000a 0xe435680510dee 0x1469a86010ed6 0x3c0708c6a8073) (w 0xe1408b815502de 0x31aa028c15d07b6 0x17740aa800f0226 0x28541c283db02ba))) (q (q (w 0x163b580050072 0x274a01cc6bd183d 0x1654002803918ca 0xe60798562800b) (w 0x279c4ca88ff1315 0x3c08485511326 0x16fc6dc81170286 0x16543b5896f120a)) (q (w 0x25fa079c0050eb2 0x1d64002896f0072 0x157444c88ec82ab 0x247c1b3846b126e) (w 0x55440282f312de 0x3cc0b2884f080e 0x143b5877708a2 0x8c42938a3281e7))))))) (q (q (q (q (q (q (w 0x32c47689371032 0x20ac4a88341069e 0x24142ca8bf1132a 0x2820aac91f1a6a) (w 0x20ac4a881190692 0x1a7c49b40a18452 0x5544a880a108fe 0x24144bf884f0882)) (q (w 0x3cc69a87770816 0x16ea08cc451000a 0x3cc08c84b31316 0x109c3cc40f39322) (w 0x29c79b852b0cc2 0x1714100857119b2 0x176a053c5950ed6 0x147a08cc23108ae))) (q (q (w 0x50c007801118ae 0x36e42448217022e 0x37449b897f0b7e 0x142ca876b13fe) (w 0xd3c1948fec8023 0x171463880a68287 0x4640078dbf02b2 0x16543b58b3b0462)) (q (w 0x3a0a053c3ab15aa 0x10bc23f8bf11862 0x23b44688fed0286 0x79c48f8111014e) (w 0x1ddc204897f062e 0x241401d87550f42 0x114407980110b52 0xefa053c00512de)))) (q (q (q (w 0x2fc44ca838117b6 0x29c40284650856 0x25bc00889050076 0x16543b587bd0b52) (w 0x4622880f3000a 0x20fc40388130139 0x10bc5e083430ce6 0xe0c13981550196)) (q (w 0x23462b8bf103ce 0x241460289950eaa 0x23b204ec5a91a6a 0xa2c75a80a79396) (w 0x27449b87d51032 0x247c088847114ee 0xec1c2875503ce 0x24142d48c0517e2))) (q (q (w 0x25fa002cd35000a 0x11440088005142a 0x48419c400581e6 0x35400289908023) (w 0x2761218dfe800b 0x5cc072811f17fd 0x2662065c21102ea 0x189c29580d5994e)) (q (w 0x2102079c0050c5a 0x136c26b848d1572 0x11041c188fd1dd2 0x305c48f411990da) (w 0x237208fc5a101c2 0x47a0a1cbf109be 0x16546e8891f089a 0x47e3fd890501e6))))) (q (q (q (q (w 0x17c4325811901a9 0x18b4313852b0a5a 0x25fc00287bd15be 0x28422080d48233) (w 0x14ac3de8adf12fe 0x1408f862d0c4e 0x1b0c69f40a18232 0x20dc44086e28233)) (q (w 0x19bc443888b097e 0x4644c9865d19c6 0x93c4cc899510da 0x192c2ba8ca706de) (w 0x14b431885f10b52 0x59431686270a56 0x1ef456f80a1023e 0x6f47814119800a))) (q (q (w 0x1fb413b84af0e9e 0x1b5c545891f176e 0x475442786ff1e6e 0xdbc12789991732) (w 0x14ac08c86ad194e 0x47c002862d0c4e 0x12dc21641198142 0x1d1c3a781c5037e)) (q (w 0x1bd45d986830a8e 0x14ac3b58f370dae 0x556002862d0c4e 0x5660e584a3224d) (w 0x1b7c74884ad1ed5 0x1bdc69b87250a86 0x2d2c0ac80e1132a 0x5544c982670f4e)))) (q (q (q (w 0x15d4079884f123e 0x17c42d486490c96 0x1431686270a56 0x464050811f0eb2) (w 0x18b4313852b0286 0x2b7a050c119000a 0x1772079c7bd0422 0xc5c1ed815d00a2)) (q (w 0x284318876b12fe 0x14ac653811f01e6 0x146002862d0c4e 0x38448f84670bad) (w 0x25bc32484630bd2 0x2664028836f001a 0x189c29585f1194e 0x47c07980a10c5a))) (q (q (w 0x14600287bd15be 0x68c48f8b3301a9 0xec79b852b0be2 0x3cc05085a900a2) (w 0x143168627023e 0x16002861d1322 0xaac4f28a6917a5 0x1b0c14440518d7a)) (q (w 0x28f489c885e8143 0x173434c813281ab 0x37fc59680c281e7 0x11bc52a40c38462) (w 0x37fc81880c28233 0x30443e540c386e2 0x19ac255411f8936 0x11b408c80c305ae)))))) (q (q (q (q (q (w 0x266a061c36d1926 0x84c5974119800a 0x18bc8be415586ee 0x56c2c080a916ce) (w 0x15451940a98462 0xf4c2f884c10572 0x1d243a5902307a2 0x1ed450540558ee6)) (q (w 0x1e548c44159977e 0x41b43ac848b0ab6 0x19d47d0853c837b 0xe7489d839e837f) (w 0x72e333813c838b 0x2a52109c74b0f71 0x1c7a127c76b05c6 0x2a65b883710152))) (q (q (w 0x1dea135c3210c89 0x265c139c7650d8e 0x3064313917084ff 0x2fb2144ca4f13f6) (w 0x31b208acb9d022a 0x1ae433f42cd887e 0xb5e1f4878285a3 0x2c32171caa312dd)) (q (w 0x3abc4c942f38976 0x266c292862d1e6e 0x13d43b1869d132a 0xc8653a8d7d126e) (w 0x26544c986b10795 0x35f431786291e6e 0xc843b1844114ea 0x2492190c27f132e)))) (q (q (q (w 0x244a194c90b020a 0x18bc4af433992c6 0xdb63b1899486cf 0xda44db4381932e) (w 0x41436084011d5e 0x295c6268a4709ea 0x19f21b4c1a51afa 0x34c43a38dc1050a)) (q (w 0x2fa40048bd6850b 0xda43de863f1332 0x9fc19089970702 0x452004cdd3099a) (w 0x1d8c2ca8a571b06 0x15e44db41158eca 0x31341f586c112de 0x2f844da43698512))) (q (q (w 0x35f21b4c11506d2 0x241b483bf9a42 0xe044cb832104fe 0x1b0436a82848013) (w 0x27840e18bfc850b 0xefc4d481c394ae 0x9cc8d182f1050a 0xa160048763132a)) (q (w 0x26a46f083671275 0x242a190c4411212 0xc845f0871d1bc2 0x26a2190c4410b52) (w 0x26da1b4c9af1b56 0xc841b48be10c3a 0xc8475789948643 0x1d8c53a8d7d09ea))))) (q (q (q (q (w 0xda628c91348643 0xc866e9832104e5 0x26621f4ceaf136d 0xa1600482850642) (w 0xbdc385836b16a5 0x1ecc5ab83750f2e 0x14ac36d858314de 0x22dc144876300fe)) (q (w 0x193c63183688513 0xa1408a43218c3a 0xa262668288822b 0x122c24883eb1265) (w 0x196430f820309ae 0x146429585830c9e 0x264414488db00fe 0x13d479b83e88513))) (q (q (w 0x29d46be861b0c2a 0xc843b182891376 0xa1408a83ff1322 0x1e2004c9970012) (w 0x1fc295407997ee 0x2c4a08ac90d116e 0x242e1428584a2 0xa261ac90988013)) (q (w 0x7f2004c009132d 0x54c0ca816915f2 0x1c41ae41538466 0x1c61198a650116) (w 0x36fa0b4c23311c1 0x186c5d541958ede 0xd8c45841fd8c2a 0xf840b484b102b6)))) (q (q (q (w 0xd761fe897e8643 0x56c1b1835705e5 0x5a61f0877302d2 0xbce21c844b107d) (w 0x3842054cc930151 0x33645198751009a 0x7f60fe8114809b 0x2f4a100c04d0401)) (q (w 0x4242a840f981f2 0x39c0778c9886d3 0xf9c028436b86f2 0xcde19b82dc80a3) (w 0x6240c280f517a5 0x8060ad820081eb 0x265a1bacaf31e8d 0xaec17343e98b86))) (q (q (w 0xde488742bb85be 0x198416843fd8252 0xaac35c86a285a3 0x292468044018cc2) (w 0x10b6113909a884f 0x364a228d1751421 0x1cbc3d544638982 0x44ca235c7871402)) (q (w 0x17c3f3446d8556 0x20fc7e88346895b 0xd1e02f8aff0fce 0x12be26b8e291fa1) (w 0x17621a3c05b068d 0xd8c17b44b79616 0x12fe1b788d486c7 0x602286c3731019)))))))) (q (q (q (q (q (q (q (w 0x37bc31e451997a6 0x25479b451f89fa 0x256330851f0626 0x282c3eb831915e5) (w 0x147e3b485490e06 0x142a292c41f199d 0x2f9416a452787ce 0x1dc435e82ab07a6)) (q (w 0x2dc428c454387ce 0x4141f38147045e 0xad615a902e8a8f 0x156e505878b154d) (w 0x8ec87180f91539 0x5045e9455d87ce 0x2a6432884b48283 0x259412385290016))) (q (q (w 0x1d454e44b5820a 0xaa41ec452984a2 0x2dea2b0cb71001e 0x137456445718bbe) (w 0xde40948af502e2 0x16e22c1c5fb016a 0xd74482458b82ce 0x26004898e86bb)) (q (w 0x179432180b51591 0x31e41cb859c8b57 0x28ac6018e2e8b77 0x5dc1f445bf8bf6) (w 0x1b1c68e45c58012 0xb5c4b785c5132e 0x25ba16bc9970d8e 0x46944b745c59bd2)))) (q (q (q (w 0x261c082d70012 0xf2a2ebc7a313c5 0x1b044c98e73085e 0x1d9c16b8b450d5a) (w 0x264a2ecc9970012 0xf2c16b45db9446 0x243b385db0882 0x26642ed86b1132e)) (q (w 0xb5c1c083e90bb2 0x264cb80090ece 0x29da16bca850a55 0xfa66cd86fd15da) (w 0xd764cb800906b9 0x265c00483ff1209 0x2600489048bb3 0x176e4b787931799))) (q (q (w 0x122c2ec8f590701 0x24074899b06ba 0x176c4cc40e9932e 0xfac1ff8dab1326) (w 0x265c074836d0012 0x36ac8fc896e8703 0x3a400483eb07fe 0xd741c08441132e)) (q (w 0x243c08a928013 0xbb414f8ece81d3 0x216c3ee84531062 0xc0420787d90236) (w 0x20fc7e681fa86bb 0xe063ca8fcc83f7 0x243ac8afb0739 0x63c63f881e87d7))))) (q (q (q (q (w 0x125420d85f513ee 0x6c4f5878f0336 0xe7407280eb15a2 0x63e004875906f2) (w 0x237a1ffc7710801 0x63c386440182b6 0x24604889b8881f 0x196a20dc89d1255)) (q (w 0x2dec72b883f19ca 0x17661bc80090eb2 0x6f22edca411301 0x6f60048dfb0236) (w 0x177648d8b191229 0x249c48d84011229 0x1d641dc8ba48803 0x306c34a46018012))) (q (q (w 0xa8c1e746158d26 0x176e2ed89a48c37 0x13a41c5835706c5 0xd8e1f084b1079e) (w 0xe7230ec4b91b4d 0x189e00487591826 0x30d22e3c5c70011 0x18b60cc89c709c2)) (q (w 0x27c29d88031189 0x27e00487591682 0x1dcc7c18bb112b5 0x11bc0158da28c63) (w 0xae3958d9f19ea 0x941e3874f0d4d 0xdbc1f0868105be 0x46a2012c2ab0d7a)))) (q (q (q (w 0x11dc56e852b0126 0x24e178815b1926 0x2692237c4df0a55 0x3a26fc9bf000a) (w 0xcac55f415382a6 0x323c4e385df0a9e 0x180c53c8a451906 0x18f600487590f0e)) (q (w 0x2422586cf1505 0x233450b86f28c9f 0xd9c0ca81528cb3 0x198435b81030626) (w 0x40444f0465b8b2a 0x2dea333c63f12fe 0x243ac8b410e5e 0x24e400289448cd7))) (q (q (w 0x263400289808cdf 0x267400289ae8ceb 0x243ac80388cfb 0xace1598a248073) (w 0x63a2b7c56f1399 0xde47d3467f8872 0x1bb424f8c348d03 0x166c2478bc08d07)) (q (w 0x17740e18c008d0b 0x1e548c483ea8bbb 0xde41f8848b1bf2 0x33fa1f5c0e501da) (w 0x25ea34ac37919f2 0x68431340bd817a 0xc0451e41a18896 0x3a180c00910be)))))) (q (q (q (q (q (w 0x2b740878747078e 0x24e1788b710126 0x43e00487591841 0x243ac8c271bd9) (w 0x17541e043c7887a 0x17561bc849502f6 0x1a763c389d915ad 0x2b8c19383231869)) (q (w 0x1a7e3c3800919fa 0x45bc00784c11a8d 0xada351cb710206 0x1adc2be852f07d2) (w 0x222480e42b7946a 0xa7c41888370cbe 0x17d464f8adb0f2a 0x1d640cd8495031e))) (q (q (w 0xbac42f418f8012 0x240758d892166 0x1e541ae429f86f2 0x28f442f8ec3038a) (w 0x7161bc80090eb2 0xbae56d87951e11 0x1d641bd84370739 0xd40ba437b8012)) (q (w 0x14be0758d8707d3 0x26721f4c3e902dd 0x295c4d345db8bb6 0x5d41988f1a8cbf) (w 0xfa452846a78012 0x2b9a363c16f02ea 0x267a1c0c48b0702 0x6d236cc9b7000a)))) (q (q (q (w 0x323449b41b5841e 0x100c4ed457f8afe 0xa7c1bd852f0662 0x2451e8379043a) (w 0x7140c780d48807 0x6e206ac0090806 0x285c0c985e70106 0x8741fd86a7103e)) (q (w 0x23ca041c009162e 0x24f44cf89250186 0x9b41018227130a 0x327c041835d0662) (w 0x47c24d82970f1a 0x1cac06a82ed09ca 0xde451e885f04be 0x247a041c009162e))) (q (q (w 0x23ac12f897f0056 0xbac24a8caf0057 0x3ac07680e10012 0x30e4ca808301ca) (w 0x1c43084530055 0x39406182ed052e 0x20c07080ed01d6 0x25ba003c9950012)) (q (w 0x25c2012c97f004a 0x1c0128981001a 0x1e4cc89950012 0x217c015c42f17f9) (w 0x2ff2041c00901d6 0x2c5c04186672076 0x344bb40839332 0x176c0418025130e))))) (q (q (q (q (w 0x263a003c009000e 0x2400380258232 0x11b436e8092800f 0x247c49b845b02b6) (w 0x1af44cc896f163a 0x105405b8995131e 0x247a041c0090b8e 0x171c4cc89910386)) (q (w 0x1e0038083131e 0x263c041c1190011 0x15fa003c0070127 0x2ff40e1842f1bc2) (w 0xdc412b40c39322 0x70c4f08ea50c3e 0x16543568355022a 0x47e1c8809081ab))) (q (q (w 0x1e00480070b52 0x2c5c4bf81ef126d 0xc04075891f078e 0x63e00480051336) (w 0x25bc0c9c00d12fd 0x3a0e1c0090373 0x3844295838d09f6 0x56c25d8c930c5e)) (q (w 0x23b449b82ad1032 0x171c7148de1123e 0x266c17c81c3087a 0x2c744b78009000a) (w 0x1e0038995031e 0xc7a0c7c4011239 0x1c4cc41c38976 0x1caa003c009023e)))) (q (q (q (w 0x389451e899304be 0x7bc48f41c58012 0x27ac49b81c501d6 0x266c4bf845d1322) (w 0x1c4ca8009000a 0x1d645ef81bc838b 0x266c0e283790012 0x6f60038009000a)) (q (w 0x6f44b7800d0011 0x3c28982b4838b 0x8c48c2847714ca 0x24dc08b805916e2) (w 0x8a405b816f02ea 0x1fbc47685c7123e 0xd3c01f82c6852f 0x2ed4476817311a2))) (q (q (w 0x384072900909ce 0x56c8c282f1052e 0x30c11480b7126e 0x25fc2e3891f12de) (w 0x1c3bb81c50816 0x266c4ca8009037a 0x1e4cc8009000a 0x4a45a38aeb1da5)) (q (w 0x2d44b5403f8012 0x47a061c5fb0452 0x1342003c009000e 0xdec4b083010236) (w 0xa7c6c4821d0a5e 0x24dc0f7891f01d6 0x33c1bc8b1707e2 0x2dfc004868712fe))))))) (q (q (q (q (q (q (w 0x263c4bf80051336 0x2400f80070012 0x135c2188694819f 0x46e2458dfb078e) (w 0x46c26780e10cbd 0x142d482290662 0x338c371411b8012 0x17c1be91230cba)) (q (w 0x20a441986c7027a 0x20fc3fa87e91106 0x5bc0ba83e91086 0x243ac810f19ee) (w 0x143c007411f8452 0x165479b855106ce 0x1f9c1cb84ae837b 0x6f44c984a32122))) (q (q (w 0x324c5c888ed09ea 0x24dc3b981510152 0x16543ac896f123e 0x3b407080090b8e) (w 0x8a4342811f01ca 0x47e05b811b0b52 0x70c1ce842f0425 0xaa464d89cf06fa)) (q (w 0x40c476800f00be 0x47540548b710daa 0x1d644b7891f126e 0x16435685a90012) (w 0xd60b78175006a 0xd407081bd1721 0x47543b98c9316e2 0x47c4b7891f126e)))) (q (q (q (w 0x2434385c7016e 0x1c067811b0452 0xd600480051336 0xd4054c4290011) (w 0x10f42188680806b 0x1a02081c37919f2 0x135c56882fb0902 0x1d64267810309b6)) (q (w 0x241bc8cf90452 0x106c22889a68207 0x171c08180bd003e 0x1d645a588a08237) (w 0x1a8a08fc0090d66 0x264c49b815b00aa 0x99c343896f123e 0x102c2e380b7023e))) (q (q (w 0x15e41148777099a 0x2401a80cf000e 0x154061898e80ab 0x46a01ac035019e) (w 0x33c01a80090106 0xe8c4c84035800e 0x7c2ed405592fe 0xd1c0e5816c819f)) (q (w 0xdf47e881330fd2 0x315426b87350e72 0x27a454f8e2106f6 0x3ac21f821b0f76) (w 0x19ec3db411b8012 0x217c08b842f023f 0x1542458dfb07d6 0x1bac28341338012))))) (q (q (q (q (w 0x47a0a8c6151c92 0x5b408b813d0922 0xe7c1ce8015085e 0xc2d480090eb2) (w 0x220c0a840038002 0x47e41d88311086 0x1ce4001820f0bb9 0x210c3f48001023e)) (q (w 0xe02a85a9021e 0xc138802b0731 0x15408787e3104a 0x25a47bf85dc8007) (w 0x46c09989910006 0xe1ea80550b52 0x14b427b86d314fd 0x264445b807f0a56))) (q (q (w 0x47c43d88c70002 0x43c80d8843108a 0x197400480550b52 0xd4099800307aa) (w 0x220445a4001800e 0x1a4c2a987bf0c22 0x1f2c7bf87310f1a 0x1bb42cd848f0f8e)) (q (w 0xd402a85a90002 0x4742564001800e 0xe0b7817507d2 0x352000c0010151) (w 0x154266899103fa 0x242148001006a 0x25bc31889928003 0x15e44c883bf0057)))) (q (q (q (w 0x4004842900aa 0x10a2000c007006a 0x600080090232 0x1bb41478fd90f89) (w 0xd61f08560800f 0x21aa000c0011331 0xfec11388ed055a 0x217c179842f0466)) (q (w 0x247c190896f09ca 0x243c3897f109e 0x1fe4c78995126e 0x2054c18f1241) (w 0x18a40a9407f80fe 0x71c29a852b00e2 0xcc092842d11da 0x247c49b81fb0466))) (q (q (w 0x213c4c7899512fe 0x1e1c272867f1736 0x3b407080010012 0x5a44b7407180fe) (w 0x1fe4c7897f126e 0x2442780710152 0x1c6000863d0002 0x243ac83b91299)) (q (w 0x1f0c2c590668153 0x15c425040d58bf6 0x320c05480d5157e 0x17ec2e98e81138e) (w 0x1d6403887c901d2 0xbfc00480010f0e 0x2482038c0090002 0x7ea074c92d000a)))))) (q (q (q (q (q (w 0x24a08ccce50f2a 0x190c2ec411b80e2 0x3f2c7b681730bfa 0x3945a383231e12) (w 0x2a4c7a5812901da 0x2eda08fc00906f2 0x11641b1874b0e12 0x1da42d283ab0466)) (q (w 0x24dc58e896f006a 0x26544bf899b123e 0x46c004884f023e 0x43e4800100e2) (w 0x3944aa40358236 0x110454983310902 0x2411488fd1f8e 0x1c8c29f90aa823f))) (q (q (w 0x27cc74186f70d7a 0x26544cd89370b4e 0xee45a080e10d96 0x1f241a0811f094e) (w 0x20ac47e847f063a 0xd422082291f8e 0x43ac80710236 0x8cc27740358012)) (q (w 0x79456d407186de 0x11fc61a89c7193e 0xbbc5af842f00e2 0x25fc48f89370d02) (w 0x27543c3884f0eb2 0x19fc5cd8379064a 0x1c600480250012 0x349c124805b025d)))) (q (q (q (w 0x17940ac80cb0a46 0x180c5228c0910da 0x247c03f821114f2 0x247d88071109e) (w 0x9400080350f0e 0xbfc004405b8012 0x24000805b004a 0xbcc2ef8be680b7)) (q (w 0x3b40978aff0a46 0x271c64185830152 0x17ec17f87c9016a 0x1e1c3ae8fb10ba6) (w 0x43b2038c0090eb2 0x17e432185e5033a 0x5c426e832d0bb2 0xa6414d83790eb2))) (q (q (w 0x1f240048129168e 0x1794382407f80e2 0x190c2d585b88237 0xe9c325411f89ba) (w 0x1ce472441338bf2 0x54325839f0b62 0xf247df88930af6 0x177c08d88531072)) (q (w 0x5bc09381750bca 0x4f600481330eb2 0x54010858d073d 0x56004875900be) (w 0x3efc78d8b310a45 0x16c40178015802a 0x4f4324864d0be6 0x5d41dc80710266))))) (q (q (q (q (w 0x1d640b7811d024e 0x225c49b413d8012 0x10bc0a8c97f123e 0x213c0a9c6130c4e) (w 0x5a62ef85e50012 0x1cec2bb894b073d 0x1d642fc89c30c96 0x17cc00a416d8012)) (q (w 0x266c0b486490c9a 0x1fc038813d0d5e 0x5bc093811d02da 0x5c200ac00902ea) (w 0x4f6004875913e2 0x1e9a0a9c1531335 0x46c3f5815304da 0x20ea0b4c5df0bca))) (q (q (w 0x1cdc41886930dde 0x5a428189c303c6 0x213c32180b1016a 0x1d641dc807f00e2) (w 0x5600481a1002a 0x1e9203fc1511335 0x10bc03f41519a0a 0x213c00a89a102d3)) (q (w 0x54a00ac00900e2 0x1cec2f285df1386 0x1fc217839d1342 0x1d640d080150d5e) (w 0x560048071109e 0x3b40978fbf0859 0x54c08d893082a7 0x442c0b941539662)))) (q (q (q (w 0x4bc7fc8fbf0e6e 0x17942ef811b1592 0x5b609980e501da 0x349c29981690b39) (w 0x5b4324864d0be6 0x1c4427813302a6 0x9c2099c0150012 0x21dc39d892f0df2)) (q (w 0x2b244168ff91f7e 0x63e00485e50236 0x2d242ce83030041 0x10bc0f9818f0c9a) (w 0x213c3ac815300fe 0x5407280ed00e2 0x54e00481330d5e 0x1ccc37c816903f1))) (q (q (w 0x17e44e180b10e76 0x1d6409986af02a6 0x4ce0048071109e 0xe5443b850503f1) (w 0x1fc217892f2336 0x2b2203fc0090eb2 0x1fc01785bb0d9a 0x1d645bd80e501da)) (q (w 0x30a4550402f8012 0x19740a8802e82a7 0x47c0a9807f0d5e 0x3b4099816709ba) (w 0x24038884f002a 0x1f2401a805b0002 0x5fa00ac00100b6 0x40c114816d0d5e))))))))) (q (q (q (q (q (q (q (q (w 0x129c1dc8b7b0012 0x23f43e48103063a 0x11041148fc71056 0xd402d8071002a) (w 0x5600080090eb2 0x24da017c36f09dd 0x263c01ac97f175e 0x25ba02dc0151322)) (q (w 0x264403fc97f0096 0x47e0048a930207 0x1af401782b31459 0x26544bf8937123e) (w 0xdc0b982031322 0x126c23f8b471f9a 0x3d2c0948b9b092a 0x47c07580090f42))) (q (q (w 0xd4405c822c805f 0x1ff442688230112 0x15342f688ab115e 0x4643d5866b0a76) (w 0x1ccc2dc86f907fa 0x396402181730b92 0x3c2401b803d0bb2 0x4a40178b470646)) (q (w 0x39408183791e96 0x1d6408f80ed01d6 0x2402d80150002 0x12540b88426805f) (w 0x4a43478f291736 0x243ac83791e96 0x1b346ae40378f0e 0x40c004403d8a6e)))) (q (q (q (w 0x217a01bc0370113 0x2e600481a107fa 0x12942f6851d0cd5 0x229c0978867115e) (w 0xa642ec87270172 0xe3c0b88b470536 0xde47a581290d1e 0xdc04480090eb2)) (q (w 0x54000805b005e 0x2458b807e805f 0xbc00a8991006f 0x1bca02dc009004a) (w 0x1f0c46987e70a0a 0x4f437c88451086 0x164424b849f1912 0x3d34625860d0e76))) (q (q (w 0x5ca05cc1230f0e 0x48c7e5804303aa 0x244748a928087 0x83405a8f1a8233) (w 0x47e8768ed303ae 0x10743998e651b19 0x247c340836f0df2 0x11fc1bc897f1336)) (q (w 0x46408f89911e96 0xd140b884990086 0x2241bc8f4b0192 0x16c0918e530172) (w 0x40048759005e 0x49c284402f802a 0x18142c78de70b66 0x9f46b840438a42))))) (q (q (q (q (w 0x193c2b7846d1326 0x238c7e888ed05f2 0x1af4473880316e2 0x265449b891f12de) (w 0x2a0c29d8177186e 0x16e004844117ce 0x221445780430bd9 0x16c08781a1108a)) (q (w 0x2f9c541853b0f46 0x16e2e380090882 0x83c1c188fd12a9 0x39407680090882) (w 0x266c17289368173 0x3b605c80e5932a 0x2644076911b01c9 0x400a802f00b6))) (q (q (w 0x59c47e8fd080b7 0x200c3028de7138e 0x155c3ac80eb08d6 0x11045f38a830a76) (w 0x2c44ef40ed8012 0x282c00487590c0a 0x6841cc853d04da 0x14ec2ab8a6d021e)) (q (w 0x242208be71506 0x371448f40b181da 0x3ac05c899b126e 0x247c344896e8173) (w 0x446c2e3899b126e 0x2c44c880b9039a 0x4017801500b6 0x2c62208de080b7)))) (q (q (q (w 0x16c0708a57131d 0x24dc58c82e28173 0x243ac80b1131e 0x2c644b740ed8882) (w 0x2e4076410f926e 0x2644000802f00b6 0x2402d8025002a 0x2c640588936802b)) (q (w 0xbe4c7803912de 0xbc4c780370069 0xbca017c001002a 0xb0440b4037880a) (w 0x19fc01b40398c02 0xe451e4037881e 0xde45ef8b9b20da 0x32a01cc0090eb2))) (q (q (w 0x316202dcd2700c6 0x3ec47578c73150e 0x193c0bd862d0332 0x1e1c3ac82670d3e) (w 0x153c02d40638012 0x180c52285e50bbe 0x384054405b94f2 0x18a44e380070dea)) (q (w 0x2fc410085f10c5e 0x18c4c9865b132a 0x25bc25882330012 0x247c4c7893712fe) (w 0x244c882ff109e 0x2e6c01b8038800f 0x1a01bc00920da 0xbc4c8803700b6)))))) (q (q (q (q (q (w 0x175a003c0150002 0xbe00487590882 0x243ac81a10611 0x3fbc0d0802e8073) (w 0x379c800846a805f 0x69c0df81670e76 0xfc017807e80c7 0x200c031402f8012)) (q (w 0x34643d1809f0a76 0x1e1c3ac84411402 0x28b201fc0eb0012 0xfc4bf804b080e) (w 0x1ddc01780eb123e 0x5400380090c7e 0x40a017c9370002 0x18fc0178ad31dea))) (q (q (w 0x10a017c009000e 0x320c32c8abf1102 0x3a042fd807101aa 0x243c387590ba6) (w 0xdc02d89c70152 0x26442e985fb0186 0x540008007005e 0xbe0048025000f)) (q (w 0xbd4464853b0b31 0x104403f8441006f 0x246448f8dc51576 0x243ac82670d6a) (w 0x54003802f1336 0x23c16b403f8002 0x92c30b8bd10a56 0x171c476891f0b12)))) (q (q (q (w 0x469403f84410e1e 0xfc4c982b7132a 0x16a400a80011336 0xfe0048007005e) (w 0x243ac86b5006d 0x33842cc40378882 0x1ad413387591192 0x1e6c74e40438012)) (q (w 0x11040ec405b902a 0xabc52140638012 0x2edc271800f0dfe 0x1164203805b16e2) (w 0x25fc6f984b9145a 0x247c49b83ab00c6 0x266c4c8884f0f92 0x5400080090eee))) (q (q (w 0x2414003802f007e 0x243ac8dca8003 0x150c0a58516800f 0xffc48b8bfb0ad2) (w 0x2a0a00ac0010ee2 0xe6c12f82d10d96 0xde400487590882 0x2b943968a5a805f)) (q (w 0x41fc836f02c6 0x16e5078d94807f 0x2a3c52d830f0cad 0x25ba031c3f906de) (w 0xdac54f405180a2 0xde400081651c42 0x1c6004848b0f2a 0x3454047caa914ad))))) (q (q (q (q (w 0x2a6000809f8b2a 0x2ada058c995131e 0xf9c07a8a9900e6 0x188402d40b98002) (w 0x30dc49b405b8afa 0x44b7855d0187 0x2644004801f1332 0x22044c0890162)) (q (w 0x2400f89990d92 0x2b2c43940cb8162 0x206ac253222e 0x2644065897f00c6) (w 0x266a031c0890f7a 0x25bc044c0011816 0x3ae172899a8197 0x2d6c57782031829))) (q (q (w 0x266449b899b0d16 0x1af4004801f01d6 0x2c44c880630196 0x41446d885e81d7) (w 0x3b6000800901c2 0x2244b680fb12f9 0x24031801f0002 0x22607580b11322)) (q (w 0x25fc07ac0fb1335 0x241db801f0002 0x264403180eb0112 0xbc4cc40638162) (w 0x2c400f801512de 0x25fa00ac00900c6 0x2400f8949007e 0x54058899100c6)))) (q (q (q (w 0x266c02d8282802b 0x544c880630d72 0x61407c8188802b 0x544ca402f8002) (w 0x4028898e802b 0x17ec293896e807f 0x1a1c00a80010196 0x17f45ca403f807e)) (q (w 0x152c2094051842e 0x247ee800102ca 0x254c2a581cd01e2 0x2400a800102ca) (w 0x1a1c00f899900b7 0x24012803f0012 0xe6c059839c80c7 0x40b280090eb2))) (q (q (w 0x23bc08290088113 0x3bbc00080090836 0x8ac2f88b7d134a 0xc6c19384d90f96) (w 0x22421883810632 0xb341e38ab10f2a 0x1a1c00a89f7022e 0xfc24587bd06f2)) (q (w 0x3ae08b8b7c8163 0x1a1c47380b100c5 0xfc031848b0012 0x2c400f85f68163) (w 0x24343801500c6 0x2aac049403f807e 0x20cc28d40638012 0x4dc04440b1901e))))))) (q (q (q (q (q (q (w 0x3db42b2408986f2 0xe6c00d800102ca 0x243ac8379073a 0x12942f28b7a81e3) (w 0xc8c07885fd1e82 0x21a404489f7168e 0xe6c1ce801b0162 0xde400081650eb2)) (q (w 0x6e00a80090a96 0x4d44fc9179168d 0x3e601f897e8163 0x2c207dc36f09e5) (w 0x541bc85fd1eda 0x2c440e80fa8163 0x112c21780150a96 0x24c004801b0872))) (q (q (w 0xfe40318687007e 0x6e065800101f2 0x11fc217836f09d1 0x152c4e380f1103a) (w 0xfe40048ef50bf6 0x25fc4cc80638002 0x1a1c00a801b007e 0x25bc00ac009003e)) (q (w 0x150c0a088f08037 0x54513836f0036 0x3e40008165007e 0x9c01882e6802b) (w 0x218c5548b9118ce 0x5435e836f131e 0x5600080f907f2 0x6e00a805b130d)))) (q (q (q (w 0x2114443811b104d 0x120483185f90be6 0x42c422082cf01e2 0x40b28cf90826) (w 0x25fc004854b06f2 0x29744bf401b8036 0x7c4cc83790036 0x8ec329401b8012)) (q (w 0x233c49b86250002 0x16e88b8b3c807f 0x266a049c23b181a 0x6c4c8897f007e) (w 0xfe00a89948037 0x152c4cd84bf123d 0x7c4cc80090002 0x2058c01b0012))) (q (q (w 0x6c058899101ea 0x9400483b7003e 0x504017401b8012 0x24da058c001153a) (w 0x25bc48f854700a2 0x11040048001067e 0x27ca028c01b12fe 0x1db43e78a131552)) (q (w 0x1cc432e82908197 0x22f406586e90c2a 0x136c23f834d1572 0x80c66b838309ae) (w 0x157405888ed126e 0x25bc4cd83e70a52 0x962065c0010882 0x27b454c8c2b2382))))) (q (q (q (q (w 0x15f403540f587ce 0xd943948a8b02fa 0x2c407a8a7704ee 0x47544b7899b07ce) (w 0x1444c880cb0d5a 0x54000897f007e 0x7c4cc801b0012 0x6c4b7403f8012)) (q (w 0x24dc2fe88548037 0x13c4101891f00a3 0x41fc84bf14a6 0x6a44c8899b06de) (w 0x2664000803f0036 0x240128009003e 0x25fc6e4896e8037 0x6bc79c403f8036))) (q (q (w 0x135c29d860b0c0a 0x245418be7138e 0x25bc4bf848b0882 0x7c4cc801b007e) (w 0x18c4b7403f8012 0x1ae5e3893680c7 0x2a3c0178a0312de 0x6c031899104a6)) (q (w 0x2664000803f07f2 0x247a01fc009003e 0x2dc0f389370a8e 0x4004875912fe) (w 0x1574061897e80c7 0x6c03189910002 0x9140584063807e 0x1e7c47640b1923e)))) (q (q (q (w 0x247c15486e11552 0x51c2a38c330472 0x2c2061c00107ce 0x17ec06189371a8a) (w 0x6a44c8800107ce 0x401f801b00c6 0x263c004801f1332 0x1c46e9891e807f)) (q (w 0x400d897f0b52 0x23a00dc96f007e 0x18e000803f10c6 0x19e4637401b8036) (w 0x132427f825b06b2 0xe2c526859f020a 0x2ef40f6813905aa 0x35d45e489d10552))) (q (q (w 0xbc3ce81b31a6a 0x1400a863f0b2a 0x53c3b983e70012 0xbe01f80010036) (w 0xb7416a8ba70141 0x2ad41a082a915ee 0x29ec0c38ac30202 0x1405c820313a2)) (q (w 0x1dcc1f38009002a 0xfc000801b029e 0x247a047c1d1005e 0xbc08140a19c42) (w 0x2c6004801b076e 0x1dcc00a81f517a5 0xfc000801b029e 0x23c05080b0802b)))))) (q (q (q (q (q (w 0x80c0708b64811f 0xf9c3ac8677030e 0x400d814f0ee6 0x2642058c009007e) (w 0x10fc05840c3805e 0x5433b8a1914fa 0x6c0a783e70186 0x23c017803f0002)) (q (w 0x19f412380b8802b 0x16a40008009005e 0x2c2017c01b007e 0x6c000838d17a6) (w 0xa1447b408f887e 0x135c701821f0cfa 0x10fc04783d108fe 0x5433a802f01d2))) (q (q (w 0xf9c00480050b52 0x400d814f0ee6 0x451a00ac063007e 0x543ac8947087e) (w 0x1c444a401b8012 0x16a400a80010af2 0x94054897f12de 0x165a017c0090b52)) (q (w 0x6c48f403f820a 0xfc37885a101c2 0x2400280010c76 0x14a00dc0330b2a) (w 0x34d45aa87df03da 0x53c2ca8bed1aea 0xd9c2cf40338ee6 0x38470c8a9f0652)))) (q (q (q (w 0x3e4c0aa801b0066 0x35d400a816517da 0x1dcc0a785951b5a 0x240008d350be2) (w 0xce55485a08037 0x42ca801b1036 0x20c4c8897f005e 0xbe6e980008037)) (q (w 0x42d41328f510309 0x124448d89751442 0x543ac80011c42 0x1c4499403f8012) (w 0x2d3c48d4063922a 0x18c7108491007e 0x2400a8777057a 0x18e01780a0807f))) (q (q (w 0x38480b86311279 0xfc031891514ae 0xbc00d85a9002a 0x124554402f8106) (w 0x1ddc15e8a09030a 0xbc11d8149106a 0x2400a80010036 0x25fc00d802f1632)) (q (w 0x1e3c21b818c8037 0xf04560812b205a 0x541bc849d0262 0x299c5f8402f8012) (w 0x53400a80090b2a 0x2e0449d403f8002 0x2433e89ab12e6 0xbc4934049802a))))) (q (q (q (q (w 0x3afc24e893c805f 0x2fd2031c0151eb2 0x3c39f8745033e 0x15b41b48aa917da) (w 0x548c08063022e 0x37448ff8009000a 0x6c45b80010b2a 0x18c017893e80c7)) (q (w 0x2e1400085951ba2 0xbe0048015000a 0x242d08f7721ad 0x16544cc80010472) (w 0xbe01780638036 0x4ec24c826112c1 0x3a4031866f0262 0xbc4dd8f591ba6))) (q (q (w 0x142d4800102ca 0xbe1bc8009002a 0x4581810b0091 0x126017801b0b52) (w 0x14ac7b7852d0a79 0x211431786290236 0x3ec423f84950b7a 0x242f08f591d7e)) (q (w 0x5243c3801520da 0x265400d80010472 0x18a42f789a880c7 0x11fc2de861f0c5e) (w 0x52400a8f591d7e 0x165400d80010472 0x2ebc4d5407180c6 0x12400d806300e2)))) (q (q (q (w 0x113419c4049805e 0x18a479b80071722 0x140b285bd0c5e 0x6c00082390012) (w 0x19bc08b847f0db2 0x4ec8c08f591d7e 0xbc2f080491376 0x142d4800102ca)) (q (w 0x25bc1bc8009002a 0xca003c001013e 0x6c0008595040e 0x36479b4007800e) (w 0xfc1b4800f0626 0xba433086ad0002 0x240038bf111ba 0x7c4a14007802a))) (q (q (w 0xbe21489988037 0x2662019c009000e 0x1c4c7403f819e 0xafc7f885b68093) (w 0x17e48c08b47019a 0x3c405982651106 0x73438a833f20c6 0x40b285630882)) (q (w 0x1d641bc8ccd0bc2 0x1244bf8009002a 0x29ac08d40638066 0x27c456b90010082) (w 0x12140df873b06fa 0x17ec5f38a831906 0x2dc2e98787145e 0x5400081650eb2)))))))) (q (q (q (q (q (w 0x25ba020c4410012 0x9c2d3406380c6 0x29f46b1818b001e 0x2b443d680c701ce) (w 0x73407684870902 0x1d642b18a5d0882 0x43d08009002a 0xaf4024897f06f2)) (q (w 0x2401980150eee 0xee2013c96f00c6 0x40b287590baa 0x1f0c1f240638012) (w 0x2641de84dd0b72 0x3de441f8c4315fe 0x109451785fb00c6 0xde466685e120da))) (q (q (w 0x461a038c009002a 0x320c6918a0b042a 0xcf43998c430832 0x2d1c26e85b51ef2) (w 0x4d406485fd0932 0x543ac85e113f2 0x10bc04440838012 0x265408285252302)) (q (w 0x541058937123e 0x264c000881d000e 0x333c4cd408f9336 0x15cc20c8341126e) (w 0x2f7421782f312ae 0x23c1338fd70952 0x17841bc8001103a 0x1240418071002a)))) (q (q (q (w 0x8840324071899a 0x231c56d86d1063a 0x2dec3d687eb067a 0x7dc56080e701de) (w 0x1c40558ce70bd2 0x33342f0800102ca 0x543ac83790092 0x35449b40658012)) (q (w 0x1944c8800100e3 0x266a041c049172e 0x26440008873140a 0xcc013808300ca) (w 0x94488b402792de 0x14aa032cea911b2 0x4652041cb771922 0x7742c386d709f2))) (q (q (w 0x2662cb8f36811f 0xcc22088d111d9 0x265204fc0151322 0x349c2a483a7146a) (w 0x85c652853103e2 0x110446880071ada 0x9c1db80411336 0x23a050c0150092)) (q (w 0x266c0508937098a 0x12401383b70082 0x2d9c1ba40418002 0x160415885670ad6) (w 0x1bdc51a8f532066 0x26440208032811f 0xdc4c94041813e 0xcc0208049002a))))) (q (q (q (q (w 0xeec26a4037923e 0x29c402383d708fe 0x3c25a87430ea2 0x13f479b85a11532) (w 0x4144b286510b2e 0xcc2208015004e 0x264c48f8001006e 0xcc00a800916c6)) (q (w 0x25fc1228ae8806f 0x247c01b8001004e 0x1d640f38998806f 0x240248037003e) (w 0x23d41d380208083 0x413c2f886e10c8e 0x1db4259850d0fa2 0x54c4cd878512fe))) (q (q (w 0x7dc21284610086 0x4019844d0bd2 0x12401b8015004e 0x864c880410012) (w 0x6b483d85cd0a79 0x2f9c3d185eb0072 0x1134004801514b2 0x1ba47ec89948073)) (q (w 0xe6c82787cf057e 0x22f414887350f0a 0x11fc24683490fc6 0x24dc73182090906) (w 0xe44cd876d0126 0x841e5804b12fe 0x1d6401b8033089a 0x9c0008009002a)))) (q (q (q (w 0x2400384288043 0x152434e8644804f 0x1dc435083930a02 0x1c4ea8cd512de) (w 0x2fc433086b30d5a 0x3a0437485d30bf6 0x8401389990092 0x252019c0150012)) (q (w 0x191421785490106 0x178403180f112fe 0x1ab4003896f0d92 0x174c7408bf10d66) (w 0x24dc11781050bf6 0x124212891f0066 0x5401080271332 0x1a8201bc0010012))) (q (w 0xdc3b88147096e 0x11fc0198937045e 0x10944e386e9123e 0x1c3de85fb1d02) (w 0x2664024863f0d5a 0x45f88661004e 0xce01080150012 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1245237),(1,14942254530466181971985),(2,17114521721),(3,1761333),(4,983093),(5,65893726010409034861191301),(6,12953510009),(8,247715023881969672),(9,17593863946245),(10,434216),(11,5755942663878540451868),(12,227504470769102659421339790593436498524647688377516037),(13,711636918966345758),(14,405366852517666837),(15,16979533911),(16,852021),(17,62871669679760696973426833),(18,8456708182),(19,2072629),(21,123709487349814),(22,12282175540),(23,14362312825),(25,125902605000757),(26,123709487054878),(29,8412152194057900466201),(30,37783433390985885132824653),(31,963838498099167296),(36,704565),(37,123708011634809),(38,4665503919204100297630403827720233),(39,314474553374898509820704751645),(40,5829734130577792303133),(41,9076694405056833142919),(42,16979329088),(45,140202833821856),(50,140202833289361),(53,711638568502222903),(54,84121834545192),(55,42373564366741046240971477182202290228),(56,123708011388958),(57,84121834528808),(58,84122371432488),(60,609136625549358398486132850729),(61,684622468900487209),(62,83572548509737),(63,123703178821686),(65,62266616406588479379767441),(66,2040001),(67,247720521641435143),(68,3210003715043230973975),(70,100609676443681),(71,631419243951199341728677208209),(72,1035945570361876582),(73,140202833338521),(75,4686035980413466574877),(76,125907907420308),(77,14942047361034562379782),(78,7563957790077264994440),(82,1139536064412590180),(83,5313130703326477074440),(87,8301967165713808564359),(90,51682885181459),(91,69825498456095),(94,963870384137904182),(96,802221719743082816760656986121),(104,4612208486566060204064),(105,572024229395554366),(107,16980574295),(109,2576081440877856162699231914672132),(110,12953264180),(111,628949711360424896934249136275),(114,1013379192236343326),(117,127008492937239),(121,172884214058024461204248386799918320517152),(123,1031410636598706216),(126,314474553005990655443782287404),(127,10000425012),(129,66526896455734),(131,106115154288692),(134,6936777500419930759220),(135,123709486972958),(136,10537312308),(137,10000310324),(138,139103322226903),(141,1837537373954220110),(150,9298203973619302105199),(161,981897426829647913),(172,2576121063724932458377539727228959),(174,968374534258720808),(175,57732923226604486394003590),(176,123709957595281),(177,123707407442073),(181,4575283473772683313201),(188,689133765310586932),(200,9335020881330796134440),(201,12281913408),(202,8523395679382683246727),(205,69825297080375),(209,118210654609460),(213,314474553374592230958364270600),(216,1918587497101152796676),(218,292760367212519449),(219,1031425481684066356),(220,8120696886),(221,69826370822199),(224,9335115476716328812708),(225,7932924208294994952351),(237,3837377657284981891077),(239,81915763957782),(240,1148557009911996468),(243,563013731605815325),(244,38388006918205595376345110),(245,8227964015537009295493),(248,563003285842878496),(254,139103590686935),(255,7785350241959946649652),(256,569519521387219274613153587241),(261,1148544913942167745),(283,309516445471715248288376889361),(295,17114833111),(309,4095636594410358448172),(311,5922750837791199965689772211765252),(313,16711868456),(314,95118829191208),(316,90718635196456),(317,125905154768936),(319,14429388840),(320,125905692565556),(323,1026915284114505769),(324,52896408282395678191190056),(330,19647295278696244109811718),(334,609137833626438655983547187375),(336,30829748465705265861550086),(337,100617059360808),(338,96218475716648),(339,1040432680737505320),(340,100616522227752),(341,127005875298344),(347,9408879935014976536617),(348,1035923583015108649),(349,574473698252265859756737200168),(353,563007134804353069),(354,77076658808251026444042385),(357,1108012517094187048),(361,1842040971433844782),(364,77077581330136376671658009),(365,1148545463831027751),(367,8560118009300832780328),(368,8449401510561984184360),(371,8560118009300698333224),(372,127008962699471),(386,4612235524110165966893),(389,472950223541218124266982146088),(390,1013424279260496031),(393,70126147164355527891656745),(394,127008962437172),(395,1135007172259225625),(409,103366375186484),(411,72240106916522970995294248),(413,562985691710201881),(415,4612231007312976191517),(421,12952436760),(426,15302541516),(427,106114751782952),(429,11879702568),(431,869298094524981408),(435,1031446924644360351),(438,2039910),(439,12953460776),(449,562985691508899871),(450,12282388532),(451,12550823988),(452,12013690932),(464,10268876852),(466,123708950962321),(468,101715899752500),(469,140202430685341),(470,846777896962129972),(471,846777896961998900),(472,828760198978109492),(473,846774597487591476),(474,846777896022474804),(486,855785096552431766),(492,7121271975399778410631),(493,101717106917416),(494,101717107744820),(495,136901614297140),(497,1107991623486570536),(502,106115287646248),(503,846774597487476788),(505,101715093651496),(506,2039848),(507,16711360564),(516,9150449853405433364521),(518,4685941425715099918383),(522,314473343748102608295335100441),(523,108312969494662),(524,468400752277233669),(527,869292045533159572),(528,70126220505415531740192793),(529,9335083923479846879284),(532,16980295801),(533,127008962355252),(545,4685909879623900176409),(548,1013416031379775540),(554,563017030409134125),(555,631411987850383259507547480116),(556,119860593139845),(558,139103321989175),(559,842263300809064500),(561,68009715129624356646543510),(562,106115557072948),(563,106115556941876),(564,6789194542828612812839),(567,127008962724046),(568,8449410521610939695156),(569,1139511322648936488),(570,139100905775156),(572,1139528366354800704),(574,52896666505286962776145960),(585,119685685481877322019815428),(593,4464575992126815543303),(597,106115691282591),(605,105015642783903),(606,1148544910853832744),(613,1144019320927789214),(617,31435871794158843229233184),(623,1134976383652405334),(624,4095636603756207259692),(630,828752501322186803),(645,69822255308792517060386856),(648,562985691509088288),(652,55616491349509745386078248),(655,42373828151970583349088097605146591276),(658,77076142290409763321913492),(670,4021840609816753848364),(672,1139547610023649437),(682,9076667382909312073768),(683,572025879065714767),(685,20771540433840905438230650492476031005),(687,2576168107864461350941290377101356),(706,184664628830322705),(713,1751949738842415122),(715,1794196),(721,4686035980413466746921),(726,463918594066161671),(727,119688268350334854356123680),(735,38387195238940656766492694),(736,9408852893623250985012),(737,2039872),(738,6715186853315105792025),(741,6789122479188066156560),(742,572025876515348512),(743,1801492083522560018),(744,1148524020469325969),(745,572025878663061551),(753,21104030033898618830230241173674639389),(771,50033617788953),(781,74355948497810652570968104),(782,1148548761964257439),(793,17531121683041232512786438),(794,9076816018191838306356),(795,140204444147764),(796,12349120564),(800,4021840617514879008812),(802,4095636594410358423596),(810,252566065176379990021716885508),(820,572024229395554336),(825,1819489987478298665),(833,572025879065387039),(836,1148541612319826077),(843,292764215503224854),(844,38388007003771790145626129),(845,9408961002007292469438),(850,495452590638030889),(852,1204276),(853,2398355982997856133142),(861,7932924208295196221575),(862,15638257704),(863,70126220505415531538866201),(865,15638241320),(866,136904835899432),(882,74356022284786945529905204),(896,1044961019980455988),(899,19647332212725034982252566),(900,9408965512752537133215),(904,232759023440815608066249637892),(905,9408965512754282086577),(907,25994783133577488414113798),(908,172882718453373177816531445364251940995113),(909,136901613223976),(943,4686035996358533046294),(945,2040039),(954,38388007003775639980097581),(959,1148541614467727495),(964,77075441183528923159470132),(968,562985691710226461),(980,1026875694917255192),(983,126457864577158),(993,69827377619015),(996,563003285573984281),(1001,8560118007649551155240),(1005,571987391796207641),(1007,1466516),(1008,1121500773101920308),(1009,213858904293420),(1010,14905261975772418277405),(1011,222652312633348),(1013,224851335888900),(1016,3763487110844574400551),(1017,3252489),(1019,3350793),(1020,4575283464424686755886),(1021,14428831768),(1023,314465183056012789434441646124),(1024,572004985794387999),(1028,3350799),(1032,846777896961876020),(1040,34088820334614),(1044,3252517),(1047,17114603680),(1053,216057927548972),(1054,14646976032994075500562),(1055,217707194990636),(1057,222105241501740),(1058,224854020571180),(1064,4612208495363898400838),(1067,184665178586120197),(1068,220458121805900),(1070,1918587496001439842308),(1074,103914653884478),(1080,1031448572635545640),(1082,463904850170945558),(1084,572025878461554743),(1085,3318085),(1087,869295894159401012),(1088,3252551),(1093,217709342736460),(1094,9408974489714014150812),(1095,1837518131762454546),(1096,15101075601),(1101,3318097),(1103,1148524020133584948),(1105,572017630178107414),(1106,140204443902004),(1108,609133602644441514852582883474),(1113,3210012722241076428825),(1115,2072795),(1116,3837386693622905561120),(1117,3800421130838347161625),(1119,14429691956),(1121,16577388670),(1128,436884902009708561),(1134,125352446599209),(1138,1819489987679600669),(1144,8523224525002375233576),(1152,819690320177823768),(1160,684615321202122776),(1187,571992889958408224),(1196,562985690300915729),(1198,14094147636),(1202,13154623641),(1203,1116976830227611700),(1221,140203236507838),(1240,314474553190453592580847755289),(1248,292766964819157021),(1250,15369609364),(1251,69827377741886),(1252,572025878461472799),(1258,572025878662799391),(1262,1071984270166614182),(1264,15101255840),(1269,572010482681241625),(1271,7121298999746991915048),(1273,2056340),(1274,16980476052),(1281,87421443301508),(1283,16980566252),(1285,3320765255823988736044),(1286,12483698728),(1293,846777897297674292),(1294,1148544913673560104),(1304,136904768413748),(1305,8191322758108935544991),(1306,1148544913942167758),(1308,84122639171612),(1309,828760199582089268),(1311,572024230267854903),(1317,103366442246196),(1323,1761428),(1327,623979815286658157105034461236),(1328,125358352932996),(1329,139104999415860),(1334,572025879065534511),(1336,1013396238090027144),(1337,1139511321576022068),(1339,140200551833772),(1344,571987392601514009),(1345,572025880273846332),(1347,69825498669118),(1348,9297861610429302956061),(1349,127558718431396),(1352,139100905914420),(1356,100615582834820),(1357,571992890495336480),(1362,10000318516),(1364,10268876934),(1365,8322490455),(1368,571992890495352870),(1373,86871619854359),(1374,38388007003774538052255804),(1377,571992890025443359),(1379,2576175541246984021427135044763676),(1382,1022418281489924148),(1383,47832446869511),(1385,572004985794191385),(1386,968361341596360756),(1388,77075441183528923494252584),(1392,119989097514885949906165778),(1400,8412661156898135056436),(1406,140202833797270),(1407,218254266122244),(1408,9298230997419579277484),(1410,436871705521209361),(1411,21104030009139818081420627422470307865),(1412,4612235521357964099629),(1415,17114833069),(1416,828760199649271860),(1418,69827377741871),(1420,123709488029855),(1421,869295886642167824),(1423,1148524020200898612),(1424,136903627317300),(1425,14429659188),(1426,828760198978150452),(1427,8449437548705657290792),(1429,1121496923536334900),(1432,563003284902903825),(1433,563003286043729945),(1434,391858252256043033),(1435,1212499),(1437,9408636702147627589684),(1439,5829635045886955806761),(1441,819741999438700567),(1443,30240126844950),(1446,391851654649405462),(1448,3579060197555785949209),(1452,76473819184913245789143092),(1454,76775866167856072209104948),(1456,1148557008099860532),(1461,140202632208556),(1462,1126035161940942995),(1463,5866771763054439981108),(1464,100615985537171),(1468,8523220017003157962804),(1473,562985690569318417),(1475,9408623198495705374772),(1476,139100570230836),(1477,1013428127618293917),(1478,16711606324),(1479,127008961380404),(1480,14430011540),(1481,562985690770677785),(1487,1135012671898640540),(1488,1044961022799355956),(1489,824242853374230568),(1492,963857191877664901),(1494,14698094644),(1496,118209782145156),(1498,79167588868105),(1500,4280113054993776779309),(1501,8301904129064263073949),(1504,436884902143983641),(1505,4543735175809477337035644383428648),(1506,100616321048628),(1507,572025877991710751),(1509,1130504672546816052),(1514,572017629506822169),(1520,16711983319),(1521,2576175535806227528339347684556831),(1523,572025880273715260),(1527,38387859348748908074704921),(1528,126451958226985),(1529,135254359744647),(1531,9076843046387410083975),(1534,16980304060),(1536,9297717512285737893918),(1539,1112490274037334068),(1542,123709756276895),(1543,3837138962656239230993),(1553,55616491376532992619085864),(1554,574473698252265853157117050920),(1559,631412290081838163164841181236),(1562,69827377872958),(1563,572025877991792671),(1564,292764215100563473),(1565,9298194926832661831741),(1566,138548934615101),(1567,274853519207667371243443904518),(1570,47834259382294),(1571,6165973851538228195355205413535749),(1575,77078282130749906077515828),(1576,4021840619162602684460),(1577,571992890830749727),(1579,562985690569449504),(1581,19275915559573569869821912760382242852),(1584,138553766912117),(1587,9933209732),(1588,100066161860671),(1594,563003285104205849),(1599,1787959290313760772),(1600,184665178854596613),(1601,4612235521360111845453),(1604,423386198426509337),(1607,69827377872990),(1611,572010485097168925),(1615,34088551653395),(1619,17114833101),(1621,391851654649405465),(1624,37478951172067865758367772),(1626,108313439338637),(1629,544994935452770340),(1630,4685972942113311342617),(1636,1823973793681547270),(1637,69822679752751),(1640,17114800360),(1642,69825297080351),(1649,3837386691975785865248),(1652,292764215704543254),(1653,292764214429425683),(1655,106115557081140),(1657,130307430326404),(1662,69827176046639),(1667,257507245719818253582884552710),(1670,292766964148076561),(1673,4575283472122811891761),(1683,405368501919383568),(1696,1044961022799061125),(1713,828750302635262087),(1720,824246153117843588),(1721,100615985488004),(1726,1761476),(1727,47833453633555),(1733,436884899660742676),(1734,140202632265903),(1748,140201625485471),(1749,17114800357),(1756,1108007568553951367),(1760,1139538264443338916),(1762,140202833338525),(1764,4686035998007800373303),(1770,58337607600936672474431647),(1775,292768064666312729),(1776,571992890830741529),(1779,69825095983126),(1791,7563957791726800871560),(1820,8523251547150365376678),(1825,38386715538020300621275180),(1851,140195182403647),(1856,572025879535558743),(1868,4685909894469454929945),(1869,139101174472756),(1872,139103589367860),(1877,544996034964398118),(1895,33539064520742),(1897,391843405828882440),(1899,4058752127205888040982),(1901,140204712927415),(1905,47832447107091),(1906,423386197419933721),(1914,69824827285535),(1917,572017631654305817),(1918,572017629976780822),(1920,38386900045993434027507756),(1922,391848903789715464),(1924,30829305680793252013326340),(1933,1475820599486753849348),(1937,563003286044024861),(1947,125908712800453),(1958,572004986935042073),(1961,140203236565158),(1975,572025880273846364),(1976,391835709717291015),(1985,1761413),(1987,38387232159450402621153321),(1990,38387232159441056772317225),(1996,122406949154115208255578133),(2008,572024229798355023),(2021,391843405828792327),(2024,1819524072808636460),(2030,436896996973273119),(2031,240189082819664412155060797484),(2038,436884902143926289),(2045,906210194384828244073138995238),(2048,572025877991931983),(2049,140202833338513),(2062,4280086022948169146423),(2072,119860794851473),(2073,140203236565190),(2074,9408695262138332397718),(2075,14631444625),(2082,101553347939368098071150657),(2083,725163654659670032),(2087,140204511649982),(2093,98530332310453589293457414),(2096,7010591510957521100935),(2131,391830211957825556),(2133,140202699489439),(2148,4095636590562067726380),(2149,7084261362870419718199),(2166,391843406298685460),(2170,140199477895263),(2173,463922444504784918),(2189,391848903789715476),(2197,16980582629),(2210,436871705521192977),(2219,58337386136381010359820311),(2262,292749920375586836),(2266,3579060193706555678737),(2282,126459139006569),(2284,16979959965)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2728312 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x23c4b78089168d 0x234448f88ed0486 0x25fc1458441067e 0xcc4cd820b1ea6) (w 0x2664024800717e2 0x540048021004e 0x411c2e540338002 0x8401988dc806f)) (q (w 0x25fa019c0150012 0x266c2d18bc700e2 0x9c4cc8bf1056e 0x12400a80090042) (w 0x400380331322 0x54004802111ba 0x25fc61b80488073 0x266401c896f0096))) (q (q (w 0x2fc415b899b004e 0x8400380331322 0x1e2020c009002a 0x165c04c800b074a) (w 0x1ab4082896514e2 0x51c5f887710cc2 0x24dc11d803912de 0x5400480210082)) (q (w 0x2e00080331322 0x3504007838d01bd 0x9c356818317ee 0x2fc43b88661056e) (w 0x8ec01c896f028e 0x240108041126e 0x1c0198991002a 0x303479b40078002)))) (q (q (q (w 0x4245548313015e 0x24dc11d800b000e 0x1ab45f886610082 0x8400080331322) (w 0x8446e80150012 0x2c8c000c0150012 0x260a78b5c800f 0x1ee2005c0011641)) (q (w 0xba00ac00108ea 0xfdc4cb4021800e 0x8601080278002 0x3cdc17b80010c69) (w 0x10ac17482cb10e2 0xbe000876f0cc2 0x4233841f09dd 0xe601089048067))) (q (q (w 0x247c221819112fd 0x37044c88747002a 0x9ec0fe86d50d86 0x266400f80250072) (w 0x3fc00740158002 0xf6c0ae8b27036e 0x25bc020c001070a 0x564cc8429002a)) (q (w 0x110c2048b89123d 0x41db8777099a 0x7f44cd89911d42 0x8401c8001000a) (w 0x972021c0151332 0x2b541978cb5017e 0x1ebc007807b0572 0x28cc100804d00a6))))) (q (q (q (q (w 0x1dcc2ca84fd06ce 0xe140e184bb02b6 0xe142118b910002 0xd9c6dc40478002) (w 0x3fc089800f0b2a 0xea45ac40498002 0x1240e087b90502 0x44c00786bb1522)) (q (w 0x24dc0ad804701fe 0x1b540dc800d016e 0x1dcc4c8801f004a 0x1994015896f070a) (w 0x540218021171e 0x266421480011332 0x860008190802b 0x264200ac015132d))) (q (q (w 0x44ac00a402b8b8a 0x36ac4cd40159332 0x263c00087fa8087 0xb9c12a847c808f) (w 0x278438082df0576 0x9ec01786c306de 0x12600083ed000e 0x1b0c07b8ba108f5)) (q (w 0x37244bf404d8002 0x13a031c01500a7 0x1c4c7404f8002 0x1e60008b6e80e3) (w 0xb241bb825f0765 0x9ac322828d1562 0x2af4584842f086a 0x122c3c38c351f0e)))) (q (q (q (w 0xc3203dc0010eaa 0x15f461b89370476 0xe844e28bad0a56 0x18c4c88001002a) (w 0x18e482807112fe 0xd2a038c001117d 0x44401940898002 0x186423740338002)) (q (w 0x224031408f8c46 0x2c941c3804c80c7 0xfcc13d83b5159a 0x5406e87a10742) (w 0x274818404d8002 0x1e40078069185e 0xe8459d806f1406 0x1a600083ab045e))) (q (q (w 0x14f428f850110a1 0x28d421590332156 0x10d423f84871662 0x8ac5f88143088a) (w 0x23b411b88d11fda 0x247c1d585a900d2 0x3f7449b875503ce 0x199400a80dd12fe)) (q (w 0x134012899b0002 0x30e4476406f80c6 0x25fc0498065126e 0x26444cd800101ba) (w 0x265c026806300de 0x8f4011404d920a 0xa9463a80770aea 0xb7c15d82e7123e)))))) (q (q (q (q (q (w 0xfb41b7887f0e02 0x1b0c5458165002a 0x3ca011c00104f6 0x122c5e082291612) (w 0x24dc7d8802312fe 0xbc3c389d5132a 0xedc4c780251322 0xec2017c0150eaa)) (q (w 0x21fa031c38901fe 0x3cc5e0406587da 0x122c1148b0901a6 0x192037c7870eaa) (w 0xbc02640658002 0x1d542df89b0805f 0x544c880778252 0x247c22f8a0c812b))) (q (q (w 0xa2c000827b05c2 0x1647e5885d1dc6 0x362c0b9801301c2 0x543aa822903ce) (w 0x4026802f0252 0x8c49b409992fe 0x2644cd820b0f92 0x2542d48015076e)) (q (w 0x13b2011c04d005e 0xa2c76983c301c2 0xdbc17382df00b2 0xfb4094827b0d86) (w 0x8c4c8402f8002 0x247c61e8dde8047 0x263c01288bf0916 0x25600080150f42)))) (q (q (q (w 0x2544c7804912fd 0x126011804d076e 0x2d341e286911329 0x1e1c2458a3f0842) (w 0x2e0c78d40958252 0x38c7e587e71086 0x5cc00985110d2e 0x371448f821b235a)) (q (w 0x25fc18b80951336 0xedc3d086c3005e 0x22ca017c0150252 0x12204cc20f0912) (w 0x8e011804d005e 0x22343e78357066d 0xed45e58c0719de 0x43b40b980e100b2))) (q (q (w 0x170448f88ed0432 0x266c4bf83ed00ca 0x18a017c0010252 0x8c4cb40498002) (w 0x17343e187168047 0x944ca8f8d128e 0x18e0438c5717e2 0x251c2e6855f10f1)) (q (w 0x1a1c62b80250f0e 0x2e2a031c01500c6 0x23b44c8891f0b12 0x8a4112898f062e) (w 0x541db87a10436 0x22fc4c7406380c6 0x8a04ec001123e 0x416a031c04d00c6))))) (q (q (q (q (w 0x16447718d7f188a 0x27e094888115fe 0x4c7b88c57107e 0x4a4050c6970a22) (w 0x1adc4ca40a9802a 0x37144cd8bef012a 0x544c88937123e 0x2a410d820f0452)) (q (w 0x18e011804d00c6 0x325c7b783050c81 0x1d5433485e918ea 0x224447640958f0e) (w 0x264401a81210b0a 0x25fc332809d012a 0x25600a898f004a 0x87410280351321))) (q (q (w 0x1344c78095013a 0x3b4a04ac0630046 0x2ae09480a98356 0x247c05481611769) (w 0x12ac120808f0066 0x24dc4d8842b1322 0x4a43aa897f132a 0x477a8bef002a)) (q (w 0x2a62f58f6e811f 0x254031808f0045 0x39dc772408f809a 0x265414988751dae) (w 0x266c4bf820b17e2 0x18c01181290b52 0x8e047804d012a 0x265a026c0011a0d)))) (q (q (q (w 0xe8400440238046 0x25ba004c0010ee6 0x401640638046 0x23e0318905005b) (w 0xf344bf847f0675 0x429c49b815707b2 0x444070898f123e 0x5402082a9164e)) (q (w 0xf6c0db8049001e 0x106000827b070a 0x24da024c1a50139 0x23461e8b1918a6) (w 0x1e84081898f004a 0x79c4c88001002a 0x1d54006891f12fe 0x8c0318049002a))) (q (q (w 0x3a042e68b068047 0x2e1c4f987088093 0x14ac024899b0eda 0x1f244e28597126e) (w 0xe142388315132a 0x540468c570222 0x23c03180410046 0x55c81a40498002)) (q (w 0x2560008385055e 0x1454041807d00ad 0xbdc23182af015a 0x8d408881c9032e) (w 0x2a0a02bc00102ae 0x3a03ecbe718a2 0x1f4217810d00ae 0x173449b8b71046a))))))) (q (q (q (q (q (q (w 0x594332894715a6 0xe1423885a9062a 0x540468c570222 0x4c38840578002) (w 0x24dc55d85f12236 0x15c4cd868916d6 0x11c40d281651322 0x2347b88111070a)) (q (w 0x18c02080490002 0x41c4bf8023011e 0x247a024c00100c6 0x5402bc75503ce) (w 0x446c1c1863280fb 0x266c80189370107 0x32041a188ed01b6 0x30f44c88b9312b2))) (q (q (w 0x315c7b887a1123e 0x104046801500fa 0x18c02481930002 0x564cb8023011e) (w 0x1b143c1402397c2 0x10600080150e36 0x2572011c023131d 0xfdc48240498002)) (q (w 0x4a443a40638002 0x8c031807d932a 0x5424580410ec6 0x33ac02e809a8047) (w 0x24dc26c81730ce6 0x106114812918d2 0x25bc00a80230085 0x8c2e180148047)))) (q (q (q (w 0x8c3608a308047 0x309200ac001002a 0x1e42011c00f00e6 0x8c461740438446) (w 0x41d6408f8002 0x2b600083b08137 0x1192057c001075d 0x41d940b18002)) (q (w 0x2e600083b48167 0x3fa061c0010221 0x408940c78002 0x32e00083848193) (w 0x3a6a066c001070d 0x423a40cf8002 0x3660008a3881ab 0x286a06dc00112cd))) (q (q (w 0x467740df8002 0x3a60008a3a81cf 0x2a42076c00114bd 0x456a40ef8002) (w 0x3ce0008c4e81e3 0x2bc207ac0011079 0x435440f78002 0x3ee0008cb081f3)) (q (w 0x6c207fc00110b9 0x401d41018002 0x4260008b108077 0x2c6a085c0010fc1) (w 0x458f41118002 0x46600088108227 0x2cea08fc0011655 0x453941218002))))) (q (q (q (q (w 0x49e0008a628247 0x2de2095c00116c1 0x40f0412f8002 0x4ce0008b8c8263) (w 0x227a09bc0011495 0x437241398002 0x4f6000826e8277 0x2f2a0a0c0011549)) (q (w 0x456341438002 0x52600081a2828f 0x7fa0a5c0011789 0x40bc414d8002) (w 0x41e000810682a3 0xf720a9c0011759 0x41ef41558002 0x59e00083a082c3))) (q (q (w 0x119a0b4c0010c71 0x4224416d8002 0x5de000845682e3 0x301a0bcc0010f11) (w 0x406e417b8002 0x5f600083f281bb 0xfba0bfc00107d9 0x413c41838002)) (q (w 0x236000808c830f 0xf6a0c4c0010c6d 0x413a418d8002 0x64600088a4831f) (w 0x27ba0c9c0010665 0x456c41978002 0x67600084728333 0xf8a0cfc0010fa5)))) (q (q (q (w 0x40ae41a18002 0x68e000855482bb 0x1ea20d3c0011745 0x448041a98002) (w 0x436000810c8357 0x1382000c0010979 0x271c61a8435088a 0x5fc0b841ad957a)) (q (w 0x6c60b680ae835f 0x2412066c0cd05ed 0x1544cc4027804e 0x2fe81b80be80ab) (w 0x23ea0d9cb9f0571 0x263c0038903016e 0x2dc49b40079322 0x25b44f58934816f))) (q (q (w 0x1e4c88007016e 0x5401d806f1331 0x6e600a8992836f 0x19b40b58d130c99) (w 0x105434681b90eae 0x105c0c1416b8452 0x1ab48ea89dd032a 0xa2c2f886e902d6)) (q (w 0x3b3c0cd81bb01a6 0x2a1c17e80fb0f1e 0xec54d84d71996 0x13d424585950452) (w 0x3c406a8149002a 0x311a069c7a1034a 0x49463f8847052a 0x10cc383883f0fc6)))))) (q (q (q (q (q (w 0x2a6c26b8ccb05fa 0x34c48f80f18916 0x54114803b036e 0x1c023899712de) (w 0x1fac00c885881a7 0x223c2e788471012 0x54114803b0b26 0x407432e8c3e8033)) (q (w 0x6ec0cd86690032 0xbf407d878f1d9e 0x327c6658a87024a 0x2f0407886ab09ae) (w 0x267c245875700de 0x8a406989711346 0x1c02381d10076 0x1e4c8897f002a))) (q (q (w 0x6609b8119001d 0x6340ae81410275 0x1ef4004890480df 0x34c01d806e81a7) (w 0x2dc00a815b0ee6 0x3240c380ac80df 0x3c063813a816f 0x6340ae80b71762)) (q (w 0x1be0378006818f 0xa8c15480ef0031 0x32c0ce84bb079a 0x1bc4c740d3831a) (w 0x1dcc06580c680df 0x1be0378990818f 0x24063803b1205 0x1c03789831302)))) (q (q (q (w 0x2f0a003c0150f7a 0x8cc6ea400982fa 0xdbc0cb406f82da 0x63c25540cf819e) (w 0x2e2010c021019e 0x68c00c40b9830e 0x5fc065877302ba 0x25bc4f58936819f)) (q (w 0xdbc03740f1819e 0x32405c406f831e 0x844cc40b9801e 0x86003808901e2) (w 0x247c0bf806f00c9 0x1af44ca406581e2 0x1f1c37486ed0e46 0x14cc7218a0b06de))) (q (q (w 0x10ec3658c750aea 0x3dbc2fa85ff089e 0x8743c3864917ce 0x33c032896f0bd2) (w 0x8600380890042 0x2e2032c0c30361 0x844c8406f826e 0x1c01d80888043)) (q (w 0x263c4c880150042 0x263c1398007932e 0x2e615481408043 0x1c01d800b1209) (w 0x263c4c880150042 0x2e4cc80d7000f 0xa9c0cf80cd0211 0x14c00340218d7a))))) (q (q (q (q (w 0x34c00440538016 0x25e409181a71532 0x2664555890f01b6 0x4112004c053000e) (w 0x320c7e880fd1136 0x323c24286eb0eea 0x17ec357865d138e 0x3260dc87550f0e)) (q (w 0x42454c812f1329 0x5f44b780cb034e 0xaac0768e38819b 0x33448d89270196) (w 0x17ec79187a102ce 0x25fc064890502fa 0x59c0a685a08193 0x25e448781a71532))) (q (q (w 0x14c00380090192 0xa8c26083cc8013 0xaa483040c9831a 0x3bc03740cd831a) (w 0x33e0c682a30552 0x192c34c85df1a4d 0x8a464186691d32 0x1d543c380070bf6)) (q (w 0x26005800912fe 0x1d0c6798a610539 0x4241ad85a10b4e 0x63406580b70186) (w 0x25e47918929002a 0x14c00580091312 0x261fa80070bf6 0x19a432485df0ffd)))) (q (q (q (w 0x1e1c64185d318ae 0x25ba029c5fb0eaa 0x1c6e48053011a 0xa1c01885a681a7) (w 0x32c0aa814b01d2 0x243c06d8dc912f2 0x25fc00a800701a6 0x1a018c00b0012)) (q (w 0x25fc114899700a6 0x2600580090062 0x22018c0e9050d 0xedc015405380c6) (w 0x4cc4b7402b800e 0x24029802b01a7 0x17ec599400992fe 0x30c3ef80648057))) (q (q (w 0x1dc015892900a7 0x5fc00580070112 0x340d540658012 0x36e06e84cd121e) (w 0x22029c17f00a5 0x24a2078c96f001a 0x36c02980f10056 0x2c003800900ca)) (q (w 0x14e18880b28057 0x4002032c32b0e31 0x320c2ef8065166e 0xcac47c80c3028e) (w 0x1d544e3804f191e 0x13342fd890f0352 0x1e1c003800901ba 0xae00a802b0016)))))))) (q (q (q (q (q (q (q (w 0x1c0158077132d 0x41c4b7402b8016 0x36c2fd8b33123e 0x1c004800b0056) (w 0x26d2003c009010a 0x2600a89b3014a 0x316a003c0071321 0x9a40ed873d0b1e)) (q (w 0x1422005c7e701ea 0x4742c88d7f188a 0x4c04f402b9ee2 0x612027c129010e) (w 0x35c406440659846 0x32c05b810916e2 0x2ff443289e080ef 0x1d5c01e4087931e))) (q (q (w 0x5f40b1403d8d5e 0x32601e8a0a814b 0x33f42ac8609035a 0x12445618c35138e) (w 0x6e43c384550b9a 0xf0401e8be281b7 0x115406d81d303d2 0x6e443c848b0f0e)) (q (w 0x3ee06e897e81e3 0x2c605884cb032d 0x3f62ca80f91151 0x2662083c04b0355) (w 0x21e2458007010e 0x47608a861f126d 0x3c431f85e30139 0x30ea04ec0070916)))) (q (q (q (w 0x27455e81e901d6 0x6e44e385f100e2 0x1c604387a10916 0x21e499861f0229) (w 0x37842178bfd1331 0x2c6449b409d808e 0x27431f8c01010e 0x36a043c071000e)) (q (w 0x43c003409d841e 0x21c0388047013a 0x21e31f805480e3 0x191204ec071000e) (w 0x1ce41bf87750192 0x2a043078609064e 0x6e45ea89c90fb6 0x1c400380350f0e))) (q (q (w 0x24da01ac09d008e 0x30d204ec97f035e 0x1ba40438937093a 0x6bc1b780b11602) (w 0x1c3de897f08ba 0x1ad400a86ad076e 0xd603881b9006a 0x1c403fc07f000d)) (q (w 0xd7c5dd4035806a 0xdbc0bf824d02da 0x12ac3a8805280e3 0x5b401981cf01ee) (w 0xce00a82410186 0x3a01ac035131d 0x14e23f80f9019a 0x136402c834111e1))))) (q (q (q (q (w 0xf4c08b808d02e6 0x1dc415583cf08fe 0x26a043c0cb031a 0x1d2c2048119050e) (w 0x3548ec81270a82 0x26e00a845d076e 0x2fcc0518361017d 0x15140a08257140e)) (q (w 0x27841aa80ef19e6 0x2ff47c18d7d14ae 0x74400a88b70b2a 0x266413f809b08ba) (w 0x11c08e800702ca 0x26e00380351332 0xd404d80d3132d 0xd44cb409b931e))) (q (q (w 0x17c443c85c2806b 0x26c023816501fa 0x11e01a8765076e 0x8d42e18097123d) (w 0x11c30f86530406 0x34c04d8007006a 0x241201ac98f006a 0x58c003404782fa)) (q (w 0x87c2e54097808e 0x59c22384d70406 0x200400f89151286 0x2f204dc0350916) (w 0x28e2d48933186e 0x26e01a809b005a 0x19611d816700c9 0x11c04b809b000e)))) (q (q (q (w 0x2a640a64097920a 0x2f1c0d581a70b42 0x26640b38065126a 0x16a400380dd08f2) (w 0x23ec5e38106817f 0x2fc4888903035e 0x11c01a8007012e 0x25e61b8998808f)) (q (w 0x169c4fa816919e5 0x25c00a816702fa 0x5f400380651282 0x11c48780dd1312) (w 0x1a446554047806a 0x228c2458cbd03d2 0x2d0c0dc80a3012f 0x432c4b640a3806a))) (q (q (w 0x2b4c051801a817f 0x108200dc035017e 0x32ac34880910d7a 0x4a42458efd078a) (w 0x25a051c5a9017a 0x25e0dc80350252 0xd405180bd92de 0x11c0bf897f031a)) (q (w 0x32612f80c0817f 0xa5406f887b02ea 0x2343ab842f11ca 0xc1a940cd8d5e) (w 0x20ec42188491992 0x135c26d84851772 0x3340dc8757006a 0x23445c84a30cba)))))) (q (q (q (q (q (w 0x5a001c1b90d5e 0x24dc048800300ee 0x2b4c2d480a3010e 0x3d439e4003806a) (w 0x3c0441f858f016a 0xf453685571416 0x173449f80178cba 0x133400d808d010e)) (q (w 0x1e1c22a809715a6 0x2460dc8757006a 0x1e1c22a8097002d 0x6e43ab80350b9a) (w 0x30ec0298abc802f 0x21c03b80b7002e 0x1e8405e80cb011a 0xfa001c0030122))) (q (q (w 0x208200bc5a90c7e 0x6e42068a0b1c86 0x1a0c66a8a0a807f 0x1dd401f89330c1a) (w 0x1e1c32e803d0aae 0xfe01a81b91bce 0xa9c029c0e709d5 0x1af435f805908fe)) (q (w 0x3bd448a893f0156 0x1c61b7800700e2 0x25dc77d86bd0259 0x1e8401f80711266) (w 0xdbc05880351686 0x1c600a87bd0036 0x24fc23f86fb00a5 0x2c043748efb186a)))) (q (q (q (w 0x2c403886ad0d5e 0xd43de801b06de 0x6e00a87a10372 0x18343038cd502b1) (w 0x14c025893480a7 0x155c3ba8035000e 0x6e43c3865d007a 0x2c548644053806a)) (q (w 0x183477d8c8919aa 0x1dc40d04071806a 0x1dd203bc935127e 0x1c67a680710e6e) (w 0x6e401a805300ee 0x1834285898680a7 0x14c35780770096 0x6e401a80070036))) (q (q (w 0x5c44bf401b8006 0x5c00180070036 0xd400380bf0006 0xd2001c997008e) (w 0x182c03d401b9556 0xd40dc86b510f2 0x1334204816712de 0x11c0aa8904808f)) (q (w 0x26a023c0030036 0x12e00388fb02c6 0x358c0c2815118cd 0x14e0b3823b0316) (w 0x1c023804b120a 0x11e01a801b186e 0x155c78080b50015 0x1d5c35a865d007a))))) (q (q (q (q (w 0x20fc01a87870372 0x2b84026400b9086 0xa8457f806102ea 0x20fc442800b0056) (w 0x6e435a8f71108a 0x13442b400b806a 0xa84442802b15fe 0xae7b88845107e)) (q (w 0x2344a385cd0015 0x25c0dc878708aa 0x6c023809712de 0x5c003400b8006) (w 0x25fa00bc00b006a 0x3ec482401b8066 0x11e36680a8807b 0xa1a01ec00b0079))) (q (q (w 0x12e08680b30622 0xfc03580711265 0xd40dc86b51686 0x1c00d891c807f) (w 0xcc48f401b807e 0x6e01f80070036 0x27c445860b0ebd 0x2ac023805d00c2)) (q (w 0x6e40948de70036 0x1c31f8103006a 0x1c1db807e800f 0x30c02581ce800f) (w 0x1c01e401b802a 0xe001800b002e 0x1e00a80310159 0xfd4001c003132d)))) (q (q (q (w 0x5e03180028017 0x25bc245876300f9 0x5c0058003006a 0x2c2e180028017) (w 0x62001c0030266 0x1d8c08583cf0366 0x2e3b381610196 0x93400d87510091)) (q (w 0x68c037401782da 0x241c00289128033 0xc7fd8eaa8037 0xce00180248063) (w 0xc4c7824f1379 0xd64cc80d70066 0x4aa00dc0030035 0x2c3c6d4852b0c56))) (q (q (w 0x12245a8403d994e 0x11e0198996807f 0x46c50582d31a19 0x3447ef40498bbe) (w 0x338c59880490c92 0x1d6c32e85111172 0x280a024c22b0d5e 0x1d414481810116)) (q (w 0x8bc0cc804911da 0x58c4c88fdd126e 0xd4482899b02fa 0xc02381b90186) (w 0x36402480368097 0x3f740f388f902fa 0x19449b40378eb6 0x30f448f817d1382))))))) (q (q (q (q (q (q (w 0x14a026c7a1120a 0x14e482893702fa 0x12c01b804d1321 0x25bc0dc8047006a) (w 0x1fcc08d85ae806f 0x4c02480670fee 0x8a467188b902e6 0x16b4094875b0cba)) (q (w 0x37144c840498d5e 0x26402489371336 0x18ca024c003034a 0x46b426985111772) (w 0x1974223821b1726 0x12448f86af0eb6 0xdc4b781290b5a 0xd602381b9006a))) (q (q (w 0x8bc08280790a31 0x11e2fc90fa806f 0x1263ad86cd0f61 0x1d6c2ad86cf0f61) (w 0x265a025c5e9088e 0x3cc5b64035806a 0x4ea007c141001e 0x24140b38a991186)) (q (w 0xc0c680cb016e 0x17601a84cd009b 0x33c3b68a77079d 0x32c26f89a7033a) (w 0x4ea030c003031a 0x63406583d30172 0x18e00189bf0eda 0x136c29c84830ff1)))) (q (q (q (w 0x10bc65d867109ae 0x38405680af04be 0x45c6b9816f126e 0x22e4030801f00c6) (w 0x2432e86af0eae 0x1334063805d011a 0xd4065818d016e 0x32c261861a8013)) (q (w 0x266a030c76d031a 0x1db400740638006 0x45c0ef80ec801f 0x3c15483d3079e) (w 0x18c3b680610212 0x133405b80090f42 0x63406586870cc6 0x5402e8035011a))) (q (q (w 0x63c18580de8013 0xf4c1e7804514ee 0x2dc084800f0552 0x1843b6818d0196) (w 0xd400489bd001f 0xc26686870cc6 0x11a41e14009802a 0x50c0bd83770e26)) (q (w 0x1cc0c380b70046 0x51409f84c7022e 0x24fc0cc80371406 0x319a011c16702fa) (w 0x5f4010807300da 0x3f74004802302ce 0x8648f80630066 0x844c880a5123d))))) (q (q (q (q (w 0x413a010c96f120a 0x4d4674837701da 0x3cc00f899500a6 0x5f40d284cd02ce) (w 0x240f38991120a 0x7c4cc802118c2 0x25bc00a80630066 0x3b8c62287f08043)) (q (w 0x2b3c07f85911afe 0x362c0b980131166 0x2cd2011c1290452 0x3c241e1873b0caa) (w 0x1a5c00980e3159e 0xd610d91ad02e6 0x17c477282db0b71 0xde09486bd05b2))) (q (q (w 0x264404c800301c9 0x8401980090046 0xcc0048129006a 0x864cb896f0042) (w 0xc331800f1375 0x240268087002a 0x261fa8021099a 0x222c00e88290279)) (q (w 0x2cc402390ed0026 0x7632e8129044e 0x2652010c00912fd 0xdc08891d5003a) (w 0x264c4b787c903e2 0x44c4cc82030112 0x7c630802102fe 0x540318005131e)))) (q (q (q (w 0x21f4064401d932e 0x2b3c07187eb005e 0x247c47690a700be 0x2740b991d5132a) (w 0x80c126825522ae 0x26444c9896f143a 0x840bf81130112 0x263c00f8c61003a)) (q (w 0xc0048063000a 0x62004c997002a 0x4331800f0272 0x18c004818d0eda) (w 0x60108085002a 0x264c78005132d 0x3e000823712fd 0x23b47ee8069126d))) (q (q (w 0x435a800f12fe 0x24140dc8009132e 0x3e00d890e8013 0x10a00cc05712fd) (w 0x644cb401b890e 0x18c01c80091322 0x8cc29240099322 0x2200ec16d0186)) (q (w 0x2412004c96f0112 0x18c00480218322 0x4ec0a7898e8013 0x1db406e816702aa) (w 0x90c05d400f801e 0x64084833511da 0x23426d8341069e 0xa40c9842f01ba)))))) (q (q (q (q (q (w 0x32c0b38155000e 0x26644bf80010296 0x5440078991003e 0xf3c06e813b000e) (w 0x1db40b380e914ee 0x240aa80cb00c6 0x8448289970002 0x91c02d400980c6)) (q (w 0x2a2449b400f82a6 0x10a44b7891f0126 0x2400780dd12fe 0x9c0168063000a) (w 0x8a40504009920a 0x54000803b0252 0x41a78c0e801f 0xb0c0408306803f))) (q (q (w 0x3143678263089e 0xd3c20c81008043 0x8e0009145160a 0x9e3f28f992359) (w 0x435a88b90061 0xb416080c0805b 0x232c43e80010d6a 0x1d5c45c883b108a)) (q (w 0xac1a181b4805b 0x315c7828383005a 0x2cca015c0010012 0x174448f80e721ea) (w 0x46d44bf88ed003a 0x943e48937001e 0x319a007c0030002 0x131422c8179012a)))) (q (q (q (w 0x319a00ec0c30b2e 0x740bb82c502ae 0x3dc401188ed0462 0x6404681e70186) (w 0x25bc00684c512fe 0x26643e48937001e 0x10a401288dd0eae 0x264c0318009000a)) (q (w 0xc00080151322 0xf401f8936801b 0x3e00a80010076 0x4840478dff2061) (w 0x8a40b940198462 0x54000803b0252 0x661d58018803b 0x17a400d80490095))) (q (q (w 0x16400c891f187a 0x14440f88041003a 0x140c476800f1332 0x25bc14988bb003e) (w 0xec11489930d62 0xdb44c880090b86 0x4031800d132e 0x7ac5d4400f802a)) (q (w 0x4ec2618d8d0052 0x47c0618109000e 0x40b080cb0ec2 0x247c2628050800f) (w 0x4c44cc80070016 0x8a401d85a9001e 0x344cb80850b86 0x18c00481651322))))) (q (q (q (q (w 0xaa003c0150002 0x2494005c0010d6a 0xd0c041400d802a 0x315c7b8800d1726) (w 0x2a006c0010012 0x9a005c00d034a 0x4a46e2891f0436 0x142148025062e)) (q (w 0x16001800112de 0x278434d877f02bd 0x3e4668859515fa 0x45da80a6801b) (w 0x459f896e801f 0x6411f800e8033 0xa4c006898f105e 0x144cb836d0d62))) (q (q (w 0x18c4c9800902ca 0x54000896f000e 0x16241b98020800b 0x4c47680590926) (w 0x8142c28011009e 0x5400081291326 0x1ba43528994801b 0x189430e84b91316)) (q (w 0x3e00a80011326 0x1614006825511d9 0x247c094800f126e 0x265c00b802511ba) (w 0x142e1897f00aa 0x18fc031800912de 0xc00a8001000e 0x256480188ec800b)))) (q (w 0x2c49b8689123e 0x26640128103011a 0xedc0c48edb132e 0x1c31f8993000a) (w 0xc00a800100c6 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h36 h42 h44 h56 h59 h64 h100 h108 h110 h122 h128 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u106 := (R (R (R Z4103 u36 36) u42 42) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u120 := (R (R (R Z4110 u36 36) u56 56) u100 100)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2728312 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3384,(R u1 Z3 1),(R u1 Z3 1)⟩,Z775,Z1441,Z2391⟩,⟨⟨Z247,Z3645,Z247,Z247⟩,Z927,Z1554,(R Z2591 u122 122)⟩,⟨⟨Z496,Z3924,Z496,Z496⟩,(R u21 Z1081 21),Z1765,(R u120 Z2842 120)⟩,⟨⟨Z612,Z4069,Z612,Z612⟩,(R u57 Z1251 57),(R u120 Z2047 120),(R (R Z3102 u108 108) u122 122)⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3446,(R Z61 u130 130),(R Z61 u130 130)⟩,Z792,(R u85 Z1481 85),Z2416⟩,⟨⟨Z331,Z3704,Z331,Z331⟩,(R Z962 u17 17),Z1574,Z2641⟩,⟨⟨Z518,Z3951,Z518,Z518⟩,(R u21 Z1133 21),(R u37 Z1879 37),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R Z669 u69 69),Z4126,(R Z669 u69 69),(R Z669 u69 69)⟩,(R (R Z1314 u28 28) u154 154),(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122),Z3158⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3522,(R u1 Z103 1),(R u1 Z103 1)⟩,Z813,Z1513,Z2437⟩,⟨⟨Z403,Z3813,Z403,Z403⟩,Z992,Z1596,(R u120 Z2684 120)⟩,⟨⟨Z541,Z3978,Z541,Z541⟩,Z1182,(R u101 Z1934 101),(R u121 Z2936 121)⟩,⟨Z705,(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2220 u108 108),Z3227⟩⟩,⟨⟨⟨Z155,Z3602,Z155,Z155⟩,Z894,Z1533,(R u121 Z2516 121)⟩,⟨⟨Z459,Z3896,Z459,Z459⟩,Z1038,Z1640,Z2796⟩,⟨⟨Z560,Z4041,Z560,Z560⟩,(R u120 Z1218 120),(R u101 Z1986 101),(R u121 Z3026 121)⟩,⟨(R Z749 u143 143),Z1425,Z2333,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3390,(R u65 Z19 65),(R u65 Z19 65)⟩,Z780,Z1445,Z2398⟩,⟨⟨(R Z272 u5 5),Z3663,(R Z272 u5 5),(R Z272 u5 5)⟩,(R Z934 u81 81),Z1559,Z2600⟩,⟨⟨(R u106 Z500 106),Z3931,(R u106 Z500 106),(R u106 Z500 106)⟩,(R u85 Z1103 85),(R (R Z1788 u33 33) u36 36),Z2852⟩,⟨⟨(R Z616 u108 108),Z4076,(R Z616 u108 108),(R Z616 u108 108)⟩,(R u121 Z1271 121),(R u120 Z2057 120),(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3491,(R u65 Z67 65),(R u65 Z67 65)⟩,Z796,(R u85 Z1490 85),Z2421⟩,⟨⟨Z335,Z3745,Z335,Z335⟩,Z970,Z1580,Z2645⟩,⟨⟨Z522,Z3958,Z522,Z522⟩,(R u21 Z1143 21),(R u101 Z1895 101),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z681,Z4133,Z681,Z681⟩,Z1328,Z2170,(R (R Z3179 u64 64) u190 190)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3546,(R u65 Z118 65),(R u65 Z118 65)⟩,Z817,Z1517,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R u1 Z408 1),Z3818,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1011 u28 28) u148 148),Z1603,(R Z2697 u100 100)⟩,⟨⟨Z545,Z4018,Z545,Z545⟩,Z1193,Z1958,(R u121 Z2940 121)⟩,⟨(R Z720 u110 110),Z1384,(R u37 Z2281 37),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨Z172,Z3609,Z172,Z172⟩,Z899,Z1539,Z2548⟩,⟨⟨Z470,Z3902,Z470,Z470⟩,(R u21 Z1044 21),Z1653,Z2806⟩,⟨⟨Z570,Z4048,Z570,Z570⟩,(R u120 Z1223 120),(R u101 Z1996 101),(R u121 Z3036 121)⟩,⟨Z756,Z1429,Z2345,Z3326⟩⟩⟩,⟨⟨⟨⟨Z35,Z3417,Z35,Z35⟩,Z784,(R u21 Z1452 21),Z2404⟩,⟨⟨Z290,Z3670,Z290,Z290⟩,Z944,Z1563,Z2613⟩,⟨⟨(R u106 Z504 106),Z3938,(R u106 Z504 106),(R u106 Z504 106)⟩,(R u85 Z1108 85),Z1810,(R u120 Z2889 120)⟩,⟨⟨(R Z643 u5 5),(R (R Z4105 u36 36) u100 100),(R Z643 u5 5),(R Z643 u5 5)⟩,Z1288,(R u57 Z2080 57),(R Z3129 u53 53)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3500,(R u65 Z71 65),(R u65 Z71 65)⟩,Z805,Z1501,Z2427⟩,⟨⟨Z346,Z3750,Z346,Z346⟩,Z980,Z1585,Z2651⟩,⟨⟨Z529,Z3964,Z529,Z529⟩,(R u85 Z1157 85),(R u37 Z1907 37),(R u57 Z2923 57)⟩,⟨⟨Z689,Z4141,Z689,Z689⟩,(R Z1338 u122 122),Z2188,(R (R Z3184 u64 64) u190 190)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3551,(R u65 Z128 65),(R u65 Z128 65)⟩,Z821,Z1521,(R (R Z2483 u108 108) u110 110)⟩,⟨⟨(R u1 Z421 1),Z3824,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1016,Z1609,(R (R Z2776 u53 53) u56 56)⟩,⟨⟨Z550,Z4025,Z550,Z550⟩,(R Z1204 u56 56),(R u37 Z1962 37),(R u121 Z2944 121)⟩,⟨Z724,Z1390,(R u37 Z2291 37),(R Z3260 u128 128)⟩⟩,⟨⟨⟨Z179,Z3613,Z179,Z179⟩,(R Z906 u17 17),Z1543,(R Z2565 u178 178)⟩,⟨⟨(R Z481 u42 42),Z3909,(R Z481 u42 42),(R Z481 u42 42)⟩,(R u85 Z1060 85),(R Z1657 u128 128),(R (R Z2828 u53 53) u56 56)⟩,⟨⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z4055,(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,(R u120 Z1227 120),(R u101 Z2000 101),(R u121 Z3040 121)⟩,⟨Z763,Z1433,Z2382,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3428,(R u1 Z40 1),(R u1 Z40 1)⟩,Z788,(R u21 Z1461 21),Z2412⟩,⟨⟨Z309,Z3692,Z309,Z309⟩,Z954,Z1570,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z513,Z3944,Z513,Z513⟩,Z1129,(R (R Z1814 u97 97) u100 100),(R u120 Z2898 120)⟩,⟨⟨Z648,(R (R Z4112 u36 36) u100 100),Z648,Z648⟩,(R (R Z1309 u28 28) u154 154),(R u121 (R u106 Z2100 106) 121),(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3506,(R u1 Z92 1),(R u1 Z92 1)⟩,Z809,Z1507,Z2431⟩,⟨⟨(R Z376 u136 136),Z3756,(R Z376 u136 136),(R Z376 u136 136)⟩,(R Z985 u81 81),Z1589,Z2677⟩,⟨⟨Z533,Z3971,Z533,Z533⟩,(R u85 Z1169 85),(R u37 Z1911 37),(R u57 Z2927 57)⟩,⟨⟨(R Z693 u142 142),Z4152,(R Z693 u142 142),(R Z693 u142 142)⟩,Z1353,(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z3209 u110 110) u122 122)⟩⟩,⟨⟨⟨Z141,Z3559,Z141,Z141⟩,Z825,Z1527,(R (R (R Z2487 u108 108) u110 110) u128 128)⟩,⟨⟨(R u65 Z440 65),Z3868,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1031,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u120 Z2792 120)⟩,⟨⟨Z556,Z4034,Z556,Z556⟩,Z1214,(R u37 Z1972 37),(R u57 Z2950 57)⟩,⟨(R Z745 u143 143),Z1421,(R u101 Z2317 101),Z3317⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3637,(R Z190 u100 100),(R Z190 u100 100)⟩,Z923,Z1547,Z2583⟩,⟨⟨(R u106 Z489 106),Z3918,(R u106 Z489 106),(R u106 Z489 106)⟩,Z1076,(R u106 Z1755 106),(R u120 Z2838 120)⟩,⟨⟨Z596,Z4062,Z596,Z596⟩,(R u57 Z1239 57),Z2026,Z3087⟩,⟨Z771,Z1437,Z2387,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3385,(R u1 Z5 1),(R u1 Z5 1)⟩,Z777,Z1442,Z2392⟩,⟨⟨Z262,Z3649,Z262,Z262⟩,Z929,Z1556,(R Z2592 u122 122)⟩,⟨⟨Z497,Z3925,Z497,Z497⟩,(R u21 Z1083 21),Z1782,Z2849⟩,⟨⟨(R Z613 u108 108),Z4070,(R Z613 u108 108),(R Z613 u108 108)⟩,(R Z1256 u17 17),(R u120 Z2051 120),(R (R (R Z3104 u108 108) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3475,(R u65 Z62 65),(R u65 Z62 65)⟩,Z793,(R u85 Z1482 85),Z2417⟩,⟨⟨Z332,Z3706,Z332,Z332⟩,Z967,Z1575,Z2642⟩,⟨⟨Z519,Z3952,Z519,Z519⟩,(R u21 Z1140 21),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u120 Z2908 120)⟩,⟨⟨(R Z670 u69 69),Z4130,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1317,(R (R (R u106 Z2167 106) u108 108) u122 122),Z3166⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3524,(R u1 Z104 1),(R u1 Z104 1)⟩,Z814,Z1514,Z2439⟩,⟨⟨Z404,Z3814,Z404,Z404⟩,Z995,Z1597,(R u120 Z2686 120)⟩,⟨⟨Z542,Z3979,Z542,Z542⟩,Z1187,(R u101 Z1937 101),(R u121 Z2937 121)⟩,⟨Z709,(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2221 u108 108),Z3231⟩⟩,⟨⟨⟨Z158,Z3603,Z158,Z158⟩,Z896,Z1536,(R (R (R Z2537 u81 81) u97 97) u117 117)⟩,⟨⟨Z460,Z3897,Z460,Z460⟩,Z1039,Z1643,Z2797⟩,⟨⟨Z564,Z4042,Z564,Z564⟩,Z1219,(R u101 Z1987 101),(R u121 Z3027 121)⟩,⟨Z751,Z1426,Z2339,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3412,(R u65 Z21 65),(R u65 Z21 65)⟩,Z781,Z1446,Z2399⟩,⟨⟨Z284,Z3665,Z284,Z284⟩,Z936,Z1560,Z2606⟩,⟨⟨(R u106 Z501 106),Z3932,(R u106 Z501 106),(R u106 Z501 106)⟩,(R u85 Z1104 85),(R (R Z1789 u33 33) u36 36),(R Z2858 u117 117)⟩,⟨⟨(R Z617 u108 108),Z4077,(R Z617 u108 108),(R Z617 u108 108)⟩,(R u121 Z1274 121),(R Z2059 u100 100),(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3495,(R u65 Z68 65),(R u65 Z68 65)⟩,Z797,(R u85 Z1493 85),Z2424⟩,⟨⟨Z336,Z3746,Z336,Z336⟩,Z971,Z1582,Z2646⟩,⟨⟨Z524,Z3959,Z524,Z524⟩,(R u21 Z1144 21),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z2915 57)⟩,⟨⟨Z683,Z4134,Z683,Z683⟩,Z1331,Z2181,(R (R Z3180 u64 64) u190 190)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3547,(R u65 Z125 65),(R u65 Z125 65)⟩,Z818,Z1518,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R u1 Z411 1),Z3820,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1013 u28 28) u148 148),Z1605,Z2753⟩,⟨⟨Z546,Z4019,Z546,Z546⟩,Z1194,(R u37 Z1959 37),(R u121 Z2941 121)⟩,⟨(R Z721 u110 110),Z1387,(R u37 Z2284 37),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨Z173,Z3610,Z173,Z173⟩,Z901,Z1540,Z2560⟩,⟨⟨Z471,Z3903,Z471,Z471⟩,(R u21 Z1046 21),(R Z1654 u128 128),Z2823⟩,⟨⟨Z576,Z4049,Z576,Z576⟩,(R u120 Z1224 120),(R u101 Z1997 101),(R u121 Z3037 121)⟩,⟨Z757,Z1430,Z2349,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3418,(R u1 Z37 1),(R u1 Z37 1)⟩,Z785,(R u21 Z1455 21),Z2408⟩,⟨⟨Z293,Z3689,Z293,Z293⟩,Z945,Z1565,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u106 Z505 106),Z3939,(R u106 Z505 106),(R u106 Z505 106)⟩,(R u85 Z1109 85),Z1811,(R u120 Z2892 120)⟩,⟨⟨(R Z644 u5 5),(R (R Z4106 u36 36) u100 100),(R Z644 u5 5),(R Z644 u5 5)⟩,Z1293,(R (R Z2086 u33 33) u42 42),(R u121 Z3132 121)⟩⟩,⟨⟨⟨Z88,Z3501,Z88,Z88⟩,Z806,Z1503,Z2428⟩,⟨⟨(R Z348 u69 69),Z3752,(R Z348 u69 69),(R Z348 u69 69)⟩,Z981,Z1586,Z2656⟩,⟨⟨Z530,Z3965,Z530,Z530⟩,(R u85 Z1166 85),(R u37 Z1908 37),(R u57 Z2924 57)⟩,⟨⟨Z690,Z4145,Z690,Z690⟩,(R Z1339 u122 122),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3205 u110 110) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3553,(R u65 Z129 65),(R u65 Z129 65)⟩,Z822,Z1524,(R (R (R Z2484 u108 108) u110 110) u128 128)⟩,⟨⟨(R Z429 u137 137),Z3825,(R Z429 u137 137),(R Z429 u137 137)⟩,Z1018,(R (R Z1627 u28 28) u160 160),(R (R Z2777 u53 53) u56 56)⟩,⟨⟨Z551,Z4026,Z551,Z551⟩,(R Z1205 u56 56),(R u37 Z1969 37),(R (R u121 Z2945 121) u122 122)⟩,⟨Z731,Z1391,(R Z2299 u173 173),(R Z3261 u128 128)⟩⟩,⟨⟨⟨Z181,Z3632,Z181,Z181⟩,(R Z908 u17 17),Z1544,(R Z2567 u178 178)⟩,⟨⟨(R Z484 u42 42),Z3910,(R Z484 u42 42),(R Z484 u42 42)⟩,(R u85 Z1062 85),(R Z1658 u128 128),(R (R Z2829 u53 53) u56 56)⟩,⟨⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z4056,(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,(R u120 Z1228 120),Z2009,(R u121 Z3041 121)⟩,⟨Z764,Z1434,Z2383,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3430,(R u1 Z43 1),(R u1 Z43 1)⟩,Z789,(R Z1470 u157 157),Z2413⟩,⟨⟨(R Z321 u5 5),Z3694,(R Z321 u5 5),(R Z321 u5 5)⟩,Z956,Z1571,Z2626⟩,⟨⟨Z515,Z3945,Z515,Z515⟩,(R u21 Z1130 21),(R (R Z1815 u97 97) u100 100),(R u120 Z2901 120)⟩,⟨⟨Z660,(R (R Z4113 u36 36) u100 100),Z660,Z660⟩,(R (R Z1310 u28 28) u154 154),(R u121 Z2102 121),(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3517,(R u1 Z99 1),(R u1 Z99 1)⟩,Z810,Z1510,Z2432⟩,⟨⟨Z400,Z3767,Z400,Z400⟩,(R Z988 u81 81),Z1591,(R u120 Z2678 120)⟩,⟨⟨Z534,Z3972,Z534,Z534⟩,(R u85 Z1170 85),(R u37 Z1913 37),(R u57 Z2928 57)⟩,⟨⟨(R Z697 u142 142),Z4153,(R Z697 u142 142),(R Z697 u142 142)⟩,Z1355,(R Z2217 u108 108),(R (R (R Z3210 u110 110) u122 122) u128 128)⟩⟩,⟨⟨⟨Z146,Z3598,Z146,Z146⟩,Z827,Z1529,Z2488⟩,⟨⟨(R u65 Z443 65),Z3870,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1034,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u120 Z2793 120)⟩,⟨⟨Z557,Z4035,Z557,Z557⟩,(R u120 Z1215 120),(R u37 Z1974 37),(R u57 Z2951 57)⟩,⟨(R Z746 u143 143),Z1422,(R u101 Z2322 101),Z3318⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3639,(R Z191 u100 100),(R Z191 u100 100)⟩,Z924,Z1550,Z2586⟩,⟨⟨Z491,Z3919,Z491,Z491⟩,(R u21 Z1077 21),(R u106 Z1756 106),(R u120 Z2839 120)⟩,⟨⟨Z599,Z4063,Z599,Z599⟩,(R u57 Z1242 57),(R (R Z2034 u36 36) u56 56),(R (R (R Z3099 u108 108) u122 122) u128 128)⟩,⟨Z772,Z1438,Z2388,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3386,(R u1 Z9 1),(R u1 Z9 1)⟩,Z778,Z1443,Z2394⟩,⟨⟨(R Z270 u5 5),Z3651,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z930 u81 81),Z1557,(R Z2593 u122 122)⟩,⟨⟨(R u106 Z498 106),(R (R Z3928 u36 36) u100 100),(R u106 Z498 106),(R u106 Z498 106)⟩,(R u21 Z1085 21),Z1785,Z2850⟩,⟨⟨(R Z614 u108 108),Z4071,(R Z614 u108 108),(R Z614 u108 108)⟩,(R u121 Z1265 121),Z2052,Z3105⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3488,(R u65 Z64 65),(R u65 Z64 65)⟩,Z794,(R u85 Z1487 85),Z2418⟩,⟨⟨Z333,Z3742,Z333,Z333⟩,Z968,Z1577,Z2643⟩,⟨⟨Z520,Z3953,Z520,Z520⟩,(R u21 Z1141 21),(R u101 Z1889 101),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z671,Z4131,Z671,Z671⟩,Z1325,(R (R (R u106 Z2168 106) u110 110) u122 122),Z3168⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3525,(R u65 Z116 65),(R u65 Z116 65)⟩,Z815,Z1515,Z2450⟩,⟨⟨Z405,Z3816,Z405,Z405⟩,Z1001,Z1598,Z2688⟩,⟨⟨Z543,Z3980,Z543,Z543⟩,Z1188,(R u101 Z1938 101),(R u121 Z2938 121)⟩,⟨Z714,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2222,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3604,(R Z163 u36 36),(R Z163 u36 36)⟩,Z897,Z1537,Z2541⟩,⟨⟨Z462,Z3900,Z462,Z462⟩,Z1040,Z1644,Z2798⟩,⟨⟨Z565,Z4043,Z565,Z565⟩,(R u120 Z1221 120),(R u101 Z1988 101),(R u121 Z3028 121)⟩,⟨Z753,Z1427,Z2343,Z3324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3413,(R u65 Z25 65),(R u65 Z25 65)⟩,Z782,Z1447,Z2401⟩,⟨⟨Z287,Z3666,Z287,Z287⟩,Z941,Z1561,Z2607⟩,⟨⟨Z502,Z3933,Z502,Z502⟩,(R u85 Z1106 85),Z1808,(R u120 Z2886 120)⟩,⟨⟨Z621,Z4078,Z621,Z621⟩,(R u121 Z1277 121),Z2064,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3496,(R u65 Z69 65),(R u65 Z69 65)⟩,Z801,Z1496,Z2425⟩,⟨⟨Z343,Z3747,Z343,Z343⟩,Z972,Z1583,Z2647⟩,⟨⟨Z525,Z3960,Z525,Z525⟩,(R Z1154 u151 151),Z1905,(R u57 Z2917 57)⟩,⟨⟨Z684,Z4139,Z684,Z684⟩,(R Z1336 u122 122),Z2183,(R (R Z3181 u64 64) u190 190)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3548,(R u65 Z126 65),(R u65 Z126 65)⟩,Z819,Z1519,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R u1 Z415 1),Z3821,(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R Z1014 u28 28) u148 148),Z1606,Z2770⟩,⟨⟨Z547,(R (R Z4022 u36 36) u100 100),Z547,Z547⟩,Z1196,(R u37 Z1960 37),(R u121 Z2942 121)⟩,⟨(R Z722 u110 110),Z1388,(R u37 Z2285 37),(R Z3258 u128 128)⟩⟩,⟨⟨⟨Z175,Z3611,Z175,Z175⟩,Z903,Z1541,(R Z2562 u178 178)⟩,⟨⟨Z473,(R (R Z3906 u36 36) u100 100),Z473,Z473⟩,(R u21 Z1050 21),(R Z1655 u128 128),Z2824⟩,⟨⟨(R (R Z586 u28 28) u140 140),Z4050,(R (R Z586 u28 28) u140 140),(R (R Z586 u28 28) u140 140)⟩,Z1225,(R u101 Z1998 101),(R u121 Z3038 121)⟩,⟨Z760,Z1431,(R Z2351 u42 42),Z3328⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3424,(R u1 Z38 1),(R u1 Z38 1)⟩,Z786,(R u21 Z1456 21),Z2409⟩,⟨⟨(R Z296 u69 69),Z3690,(R Z296 u69 69),(R Z296 u69 69)⟩,Z946,Z1566,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z506,Z3940,Z506,Z506⟩,(R u85 Z1111 85),(R (R Z1812 u97 97) u100 100),(R u120 Z2895 120)⟩,⟨⟨Z645,(R (R Z4107 u36 36) u100 100),Z645,Z645⟩,Z1296,(R u121 (R u106 Z2093 106) 121),(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3503,(R u1 Z90 1),(R u1 Z90 1)⟩,Z807,Z1504,Z2429⟩,⟨⟨Z372,Z3753,Z372,Z372⟩,Z982,Z1587,Z2662⟩,⟨⟨Z531,Z3966,Z531,Z531⟩,(R u85 Z1167 85),(R u37 Z1909 37),(R u57 Z2925 57)⟩,⟨⟨Z691,Z4146,Z691,Z691⟩,(R Z1340 u122 122),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3555,(R u65 Z130 65),(R u65 Z130 65)⟩,Z823,Z1525,(R (R Z2485 u110 110) u128 128)⟩,⟨⟨(R u65 Z434 65),Z3854,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1027,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u120 Z2790 120)⟩,⟨⟨Z554,Z4027,Z554,Z554⟩,(R Z1206 u56 56),(R u37 Z1970 37),(R u57 Z2947 57)⟩,⟨Z734,Z1392,(R u101 Z2313 101),(R Z3262 u128 128)⟩⟩,⟨⟨⟨Z184,Z3633,Z184,Z184⟩,Z920,Z1545,Z2579⟩,⟨⟨Z486,Z3911,Z486,Z486⟩,(R u85 Z1066 85),Z1712,(R (R Z2830 u53 53) u56 56)⟩,⟨⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z4057,(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,Z1229,Z2011,Z3050⟩,⟨Z768,Z1435,Z2385,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3443,(R u1 Z44 1),(R u1 Z44 1)⟩,Z790,(R u85 Z1475 85),Z2414⟩,⟨⟨(R Z323 u5 5),Z3697,(R Z323 u5 5),(R Z323 u5 5)⟩,(R Z957 u17 17),Z1572,Z2627⟩,⟨⟨Z516,Z3946,Z516,Z516⟩,(R u21 Z1131 21),(R u37 Z1873 37),(R u120 Z2904 120)⟩,⟨⟨(R Z665 u69 69),Z4124,(R Z665 u69 69),(R Z665 u69 69)⟩,(R (R Z1311 u28 28) u154 154),(R u121 Z2106 121),(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3519,(R u1 Z100 1),(R u1 Z100 1)⟩,Z811,Z1511,Z2433⟩,⟨⟨Z401,Z3810,Z401,Z401⟩,Z989,Z1592,(R u120 Z2680 120)⟩,⟨⟨Z538,Z3973,Z538,Z538⟩,(R u85 Z1171 85),(R u37 Z1914 37),(R (R (R u57 Z2929 57) u59 59) u185 185)⟩,⟨⟨Z698,Z4166,Z698,Z698⟩,Z1358,(R Z2218 u108 108),Z3211⟩⟩,⟨⟨⟨Z149,Z3599,Z149,Z149⟩,Z829,Z1530,(R u57 Z2490 57)⟩,⟨⟨(R u65 Z447 65),Z3871,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1036,Z1635,(R u120 Z2794 120)⟩,⟨⟨Z558,(R (R Z4038 u36 36) u100 100),Z558,Z558⟩,Z1216,(R Z1983 u167 167),(R u57 Z2953 57)⟩,⟨(R Z747 u143 143),Z1423,(R Z2325 u110 110),Z3319⟩⟩,⟨⟨⟨(R Z192 u100 100),Z3641,(R Z192 u100 100),(R Z192 u100 100)⟩,Z925,Z1551,(R Z2588 u122 122)⟩,⟨⟨(R u106 Z492 106),Z3922,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u21 Z1078 21),(R u106 Z1758 106),(R u120 Z2840 120)⟩,⟨⟨Z602,Z4064,Z602,Z602⟩,(R u57 Z1245 57),(R u120 Z2045 120),(R (R Z3100 u122 122) u128 128)⟩,⟨Z773,Z1439,Z2389,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3388,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z779,Z1444,Z2395⟩,⟨⟨(R Z271 u5 5),Z3661,(R Z271 u5 5),(R Z271 u5 5)⟩,(R Z932 u81 81),Z1558,Z2594⟩,⟨⟨Z499,Z3930,Z499,Z499⟩,(R Z1102 u150 150),(R (R Z1787 u33 33) u36 36),Z2851⟩,⟨⟨(R Z615 u108 108),Z4072,(R Z615 u108 108),(R Z615 u108 108)⟩,(R u121 Z1268 121),(R u120 Z2053 120),(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3489,(R u65 Z65 65),(R u65 Z65 65)⟩,Z795,(R u85 Z1488 85),Z2420⟩,⟨⟨Z334,Z3743,Z334,Z334⟩,Z969,Z1579,Z2644⟩,⟨⟨Z521,Z3954,Z521,Z521⟩,(R u21 Z1142 21),(R u101 Z1891 101),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z674,Z4132,Z674,Z674⟩,Z1326,(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122),Z3178⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3545,(R u65 Z117 65),(R u65 Z117 65)⟩,Z816,Z1516,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z406,Z3817,Z406,Z406⟩,(R (R Z1010 u28 28) u148 148),Z1599,(R u120 Z2691 120)⟩,⟨⟨Z544,Z4017,Z544,Z544⟩,Z1190,(R Z1957 u110 110),(R u121 Z2939 121)⟩,⟨(R Z719 u110 110),Z1375,(R u37 Z2278 37),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3608,(R Z164 u36 36),(R Z164 u36 36)⟩,Z898,Z1538,Z2547⟩,⟨⟨Z465,Z3901,Z465,Z465⟩,Z1041,Z1646,(R Z2804 u117 117)⟩,⟨⟨Z566,Z4047,Z566,Z566⟩,Z1222,(R u101 Z1995 101),(R u121 Z3029 121)⟩,⟨Z755,Z1428,Z2344,Z3325⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3415,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z783,(R u21 Z1449 21),Z2402⟩,⟨⟨Z288,Z3668,Z288,Z288⟩,Z943,Z1562,Z2610⟩,⟨⟨(R u106 Z503 106),Z3937,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u85 Z1107 85),Z1809,(R u120 Z2888 120)⟩,⟨⟨(R Z640 u5 5),(R (R Z4104 u36 36) u100 100),(R Z640 u5 5),(R Z640 u5 5)⟩,(R Z1282 u81 81),(R u57 Z2076 57),(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3498,(R u65 Z70 65),(R u65 Z70 65)⟩,Z804,Z1500,Z2426⟩,⟨⟨Z344,Z3749,Z344,Z344⟩,Z979,Z1584,Z2649⟩,⟨⟨Z528,Z3963,Z528,Z528⟩,(R u85 Z1156 85),(R u37 Z1906 37),(R u57 Z2918 57)⟩,⟨⟨Z687,Z4140,Z687,Z687⟩,(R Z1337 u122 122),Z2185,(R (R Z3182 u64 64) u190 190)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3550,(R u65 Z127 65),(R u65 Z127 65)⟩,Z820,Z1520,(R (R (R Z2482 u108 108) u110 110) u128 128)⟩,⟨⟨(R u1 Z420 1),Z3823,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1015 u28 28) u148 148),Z1608,Z2771⟩,⟨⟨Z548,Z4024,Z548,Z548⟩,Z1199,(R u37 Z1961 37),(R u121 Z2943 121)⟩,⟨(R Z723 u110 110),Z1389,(R u37 Z2287 37),(R Z3259 u128 128)⟩⟩,⟨⟨⟨Z178,Z3612,Z178,Z178⟩,(R Z904 u17 17),Z1542,(R Z2563 u178 178)⟩,⟨⟨Z476,Z3908,Z476,Z476⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z1656 u128 128),Z2825⟩,⟨⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R (R Z4053 u36 36) u100 100),(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,(R u120 Z1226 120),(R u101 Z1999 101),(R u121 Z3039 121)⟩,⟨Z761,Z1432,(R Z2354 u42 42),Z3351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3427,(R u1 Z39 1),(R u1 Z39 1)⟩,Z787,(R u21 Z1458 21),Z2411⟩,⟨⟨(R Z298 u69 69),Z3691,(R Z298 u69 69),(R Z298 u69 69)⟩,Z953,Z1569,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z512,Z3943,Z512,Z512⟩,Z1128,(R (R Z1813 u97 97) u100 100),(R u120 Z2897 120)⟩,⟨⟨Z647,(R (R Z4111 u36 36) u100 100),Z647,Z647⟩,Z1305,(R u121 (R u106 Z2096 106) 121),(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3505,(R u1 Z91 1),(R u1 Z91 1)⟩,Z808,Z1506,Z2430⟩,⟨⟨(R Z375 u136 136),Z3755,(R Z375 u136 136),(R Z375 u136 136)⟩,(R Z983 u81 81),Z1588,(R u120 Z2674 120)⟩,⟨⟨Z532,(R (R Z3969 u36 36) u100 100),Z532,Z532⟩,(R u85 Z1168 85),(R u37 Z1910 37),(R u57 Z2926 57)⟩,⟨⟨(R Z692 u142 142),Z4147,(R Z692 u142 142),(R Z692 u142 142)⟩,Z1341,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3207 u110 110) u122 122) u128 128)⟩⟩,⟨⟨⟨Z139,Z3557,Z139,Z139⟩,Z824,Z1526,(R (R Z2486 u108 108) u128 128)⟩,⟨⟨(R u65 Z437 65),Z3866,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1029,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u120 Z2791 120)⟩,⟨⟨Z555,Z4033,Z555,Z555⟩,Z1213,(R u37 Z1971 37),(R u57 Z2948 57)⟩,⟨Z743,Z1393,(R u101 Z2316 101),Z3263⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3635,(R Z189 u100 100),(R Z189 u100 100)⟩,Z922,Z1546,Z2580⟩,⟨⟨Z488,Z3917,Z488,Z488⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R (R Z1734 u33 33) u36 36) u42 42),(R u120 Z2837 120)⟩,⟨⟨Z592,Z4058,Z592,Z592⟩,Z1235,Z2020,Z3052⟩,⟨Z769,Z1436,Z2386,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3445,(R u1 Z45 1),(R u1 Z45 1)⟩,Z791,(R u85 Z1478 85),Z2415⟩,⟨⟨(R Z326 u5 5),Z3703,(R Z326 u5 5),(R Z326 u5 5)⟩,(R Z959 u17 17),Z1573,Z2639⟩,⟨⟨Z517,(R (R Z3949 u36 36) u100 100),Z517,Z517⟩,(R u21 Z1132 21),(R u37 Z1875 37),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R Z668 u69 69),Z4125,(R Z668 u69 69),(R Z668 u69 69)⟩,(R (R Z1312 u28 28) u154 154),(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),(R Z3155 u117 117)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3521,(R u1 Z102 1),(R u1 Z102 1)⟩,Z812,Z1512,Z2435⟩,⟨⟨Z402,Z3811,Z402,Z402⟩,Z990,Z1595,Z2682⟩,⟨⟨Z539,Z3974,Z539,Z539⟩,Z1180,(R u101 Z1932 101),(R u121 Z2935 121)⟩,⟨⟨Z702,Z4167,Z702,Z702⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2219 u108 108),Z3226⟩⟩,⟨⟨⟨Z152,Z3601,Z152,Z152⟩,Z883,Z1532,(R (R (R Z2511 u17 17) u33 33) u53 53)⟩,⟨⟨Z455,Z3895,Z455,Z455⟩,Z1037,Z1637,(R u120 Z2795 120)⟩,⟨⟨Z559,Z4040,Z559,Z559⟩,(R u120 Z1217 120),(R u101 Z1985 101),(R u57 Z2955 57)⟩,⟨(R Z748 u143 143),Z1424,Z2332,Z3321⟩⟩,⟨⟨⟨(R Z193 u100 100),Z3644,(R Z193 u100 100),(R Z193 u100 100)⟩,Z926,Z1553,(R Z2589 u122 122)⟩,⟨⟨(R u106 Z495 106),Z3923,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u21 Z1080 21),(R (R Z1761 u97 97) u100 100),(R u120 Z2841 120)⟩,⟨⟨Z603,(R (R Z4067 u36 36) u100 100),Z603,Z603⟩,(R u57 Z1248 57),Z2046,(R (R (R Z3101 u108 108) u122 122) u128 128)⟩,⟨Z774,Z1440,Z2390,Z3382⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
