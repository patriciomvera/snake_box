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
private def s2728312 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117657945423896) (lf 57349) (lf 57349)) (lf 123708011454617) (lf 9298010295745849426076) (lf 9076870068535266394310)) (node (node (lf 95118293082253) (lf 1753174) (lf 95118293082253) (lf 95118293082253)) (lf 128105521160329) (lf 125358017388676) (lf 1007667)) (node (lf 17044108140563) (lf 11879686313) (lf 1008921229322190992) (lf 69827176546398)) (node (lf 981886983952629915) (lf 101716973658265) (lf 69825364451359) (lf 3244351))) (node (node (node (lf 11074084997) (lf 126454307012636) (lf 11074084997) (lf 11074084997)) (lf 99517413531813) (lf 69823216672799) (lf 16712016101)) (node (node (lf 927837191354310790) (lf 126459138850916) (lf 927837191354310790) (lf 927837191354310790)) (lf 7315267629) (lf 1695949) (lf 8389599349)) (node (lf 84023517546408279781031942) (lf 12550840499) (lf 52232641372183) (lf 3293443)) (node (lf 88521357615255) (lf 4501284810151336230938) (lf 140202699612319) (lf 3293515))) (node (node (node (lf 11208351879) (lf 100066832859176) (lf 11208351879) (lf 11208351879)) (lf 30239724199943) (lf 105015911309471) (lf 130307497500845)) (node (lf 12013707411) (lf 7449485359) (lf 1695823) (lf 2039929)) (node (lf 118209782145159) (lf 846777897163571348) (lf 2056411) (lf 3227927)) (node (lf 35736342749209) (lf 68723570860061) (lf 1859683) (lf 3178861))) (node (node (node (lf 84122371432583) (lf 1490998) (lf 84122371432583) (lf 84122371432583)) (lf 1035927981531652230) (lf 35738289045536) (lf 140203773255855)) (node (lf 99516071190675) (lf 1450033) (lf 13893165199) (lf 16980598971)) (node (lf 101715094462601) (lf 9076626847213796245654) (lf 2072781) (lf 3309867)) (node (lf 88521357631633) (lf 139101174472891) (lf 1062977070778040516) (lf 86871082516496)))) (node (node (node (node (lf 1204357) (lf 136349643374616) (lf 1204357) (lf 1204357)) (lf 8265006124671624773776) (lf 69823350956091) (lf 9076870068535266164902)) (node (node (lf 918828892453707908) (lf 2031736) (lf 918828892453707908) (lf 918828892453707908)) (lf 8560118005452542083208) (lf 1468220762757849094) (lf 549502932790951986)) (node (lf 30238650343447) (lf 106114751733905) (lf 1522266157846519826) (lf 1148555360443678942)) (node (lf 33537319477275) (lf 136902151184553) (lf 105785658223678075989245982) (lf 3195205))) (node (node (node (lf 11074183301) (lf 98966650126366) (lf 11074183301) (lf 11074183301)) (lf 125905424130181) (lf 96114251527134608856825886) (lf 1117020816129425576)) (node (node (lf 7674566190327676371080) (lf 136354877866086) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3984766962290204639244) (lf 1679437) (lf 8389566517)) (node (lf 87421443301511) (lf 12550824083) (lf 51682885550102) (lf 3211529)) (node (lf 7010483411371519295630) (lf 16845873339) (lf 140202699514015) (lf 3244369))) (node (node (node (lf 13356032135) (lf 125355600674856) (lf 13356032135) (lf 13356032135)) (lf 10847144907794660253702) (lf 140200551833775) (lf 69826438291503)) (node (lf 7748434236364146507923) (lf 4228243471) (lf 6375989319) (lf 16712122552)) (node (lf 1253401) (lf 1499191) (lf 16846119067) (lf 3178789)) (node (lf 53330676293663) (lf 35738221912093) (lf 15436906723) (lf 3162479))) (node (node (node (lf 92918464454789) (lf 126456051843126) (lf 92918464454789) (lf 92918464454789)) (lf 26940786663433) (lf 106115557171377) (lf 15906709681)) (node (lf 12147925139) (lf 26941055115281) (lf 8781650092566125265038) (lf 1144052860663316666)) (node (lf 828750302635278484) (lf 101717107974313) (lf 1826911) (lf 3244337)) (node (lf 106113677910169) (lf 106115557138605) (lf 1062977070777794724) (lf 123154966773776)))) (node (node (node (node (lf 1409359877) (lf 92369446043676) (lf 1409359877) (lf 1409359877)) (lf 29139809902597) (lf 35738356146207) (lf 57731273498665)) (node (node (lf 87420906365063) (lf 125358687682646) (lf 87420906365063) (lf 87420906365063)) (lf 163831125229612) (lf 127008023044231) (lf 2023603)) (node (lf 47832447000599) (lf 1466419) (lf 14698602707) (lf 1148553160883421374)) (node (lf 10537361549) (lf 9150449853405433594024) (lf 123710025162959) (lf 3162439))) (node (node (node (lf 2617319431) (lf 117658348077086) (lf 2617319431) (lf 2617319431)) (lf 1026915284316102788) (lf 106115691405471) (lf 1639370194458083372)) (node (node (lf 7674638256168252833928) (lf 139654889193596) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12684992677) (lf 7315497029) (lf 16712130775)) (node (lf 118207768879239) (lf 33538661720085) (lf 1108003719927611542) (lf 3162383)) (node (lf 8191210140627843072142) (lf 16845856923) (lf 1843297) (lf 3162451))) (node (node (node (lf 22541129293831) (lf 105565196386356) (lf 22541129293831) (lf 22541129293831)) (lf 127005338443943) (lf 9371810785588751483038) (lf 17114718439)) (node (lf 29139004465171) (lf 12819243183) (lf 7449731087) (lf 8523849851)) (node (lf 144128933447761928) (lf 34088551858198) (lf 2072795) (lf 3162407)) (node (lf 35736342732817) (lf 68723570810925) (lf 59930162520101) (lf 3309935))) (node (node (node (lf 756683911430455428) (lf 1572928) (lf 756683911430455428) (lf 756683911430455428)) (lf 468400752277372936) (lf 869299194305118368) (lf 130857723101360)) (node (lf 99516071190661) (lf 11215908654132681342992) (lf 1513254010252525584) (lf 68727664967740)) (node (lf 32437673631771) (lf 106115288719513) (lf 53332690001999) (lf 3227955)) (node (lf 123708011454623) (lf 139101174472877) (lf 61029808136231) (lf 139647641436176)))) (node (node (node (node (lf 4630683653) (lf 1277980) (lf 4630683653) (lf 4630683653)) (lf 55528894275589) (lf 69823216705591) (lf 128108608659625)) (node (node (lf 113810124955783) (lf 125359358771296) (lf 113810124955783) (lf 113810124955783)) (lf 12483674284) (lf 647245) (lf 1859795)) (node (lf 47832447049751) (lf 3959873587) (lf 1613973) (lf 3195139)) (node (lf 52231030448159) (lf 1531963) (lf 123710025097375) (lf 3162443))) (node (node (node (lf 4765048839) (lf 136350046027806) (lf 4765048839) (lf 4765048839)) (lf 56628003282983) (lf 140200686117047) (lf 15906676909)) (node (lf 3422724115) (lf 8707709976289488437388) (lf 1679557) (lf 17114783927)) (node (lf 118209782145171) (lf 522446697188851732) (lf 8255168603) (lf 3227925)) (node (lf 18144022470673) (lf 35738222026781) (lf 53332622835744) (lf 3211615))) (node (node (node (lf 22541666164741) (lf 126455917625396) (lf 22541666164741) (lf 22541666164741)) (lf 127005338427527) (lf 35738221944865) (lf 17114718383)) (node (lf 29139004465157) (lf 16040452263) (lf 16040730831) (lf 8523833403)) (node (lf 17593863929864) (lf 105015642742935) (lf 2072801) (lf 3162411)) (node (lf 53328528744465) (lf 95509714830349899919622172) (lf 4280113054993776934948) (lf 3219847))) (node (node (node (lf 9887797121270329483268) (lf 126456722931776) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 97318121808009) (lf 1613893) (lf 958547)) (node (lf 12147990677) (lf 106114751783057) (lf 15101206733) (lf 139105000063164)) (node (lf 102815008792731) (lf 136901614297241) (lf 53332689936415) (lf 3244349)) (node (lf 106113677893777) (lf 139100905971869) (lf 495453140528185382) (lf 98966247473176))))) (node (node (node (node (node (lf 155655) (lf 123155503644696) (lf 155655) (lf 155655)) (lf 123708011454609) (lf 1564735) (lf 9076870068535266394278)) (node (node (lf 112710479126669) (lf 1835104) (lf 112710479126669) (lf 112710479126669)) (lf 6789194545579406164104) (lf 1630279) (lf 811091)) (node (lf 30238247673875) (lf 106114751766673) (lf 1728595) (lf 69827176546366)) (node (lf 981886983818403986) (lf 136901614280873) (lf 69825364418639) (lf 3277119))) (node (node (node (lf 13221568645) (lf 138548935098396) (lf 13221568645) (lf 13221568645)) (lf 125905692598437) (lf 69823216607263) (lf 15638241449)) (node (node (lf 44533509398537) (lf 136354743648356) (lf 44533509398537) (lf 44533509398537)) (lf 4094009381) (lf 1794253) (lf 8121131109)) (node (lf 87421443301523) (lf 12148170899) (lf 51682885648454) (lf 3326211)) (node (lf 105014166282391) (lf 12819341499) (lf 140202699579599) (lf 3342667))) (node (node (node (lf 13355835527) (lf 105564391079976) (lf 13355835527) (lf 13355835527)) (lf 56628540203047) (lf 140200551866551) (lf 1135037413527748780)) (node (lf 10403111059) (lf 4228243495) (lf 5436465223) (lf 136905775456441)) (node (lf 6715326495144419672198) (lf 828761849185206420) (lf 1794203) (lf 3277079)) (node (lf 53328528793625) (lf 35738221977645) (lf 6913040483) (lf 3195245))) (node (node (node (lf 92918464454791) (lf 117659958689846) (lf 92918464454791) (lf 92918464454791)) (lf 1384489) (lf 35738154827808) (lf 16040960233)) (node (lf 10268876947) (lf 35737416622121) (lf 16040845519) (lf 17114816731)) (node (lf 101715631349909) (lf 9076653869361651826838) (lf 1679517) (lf 3326251)) (node (lf 106113677910173) (lf 103916399665309) (lf 1062977070778040484) (lf 100065222246416)))) (node (node (node (node (lf 1204359) (lf 138548666662936) (lf 1204359) (lf 1204359)) (lf 1351717) (lf 35738356211759) (lf 9076870067985174806694)) (node (node (lf 9961593097067841052678) (lf 2064508) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 8560118009301034123400) (lf 1468229558850871302) (lf 2056439)) (node (lf 47830836387863) (lf 12953460905) (lf 1761491) (lf 1148555360443678910)) (node (lf 33537319477269) (lf 136902151184537) (lf 123710025195735) (lf 3227973))) (node (node (node (lf 13221666949) (lf 100066161770526) (lf 13221666949) (lf 13221666949)) (lf 125906229502117) (lf 96114251527134608588390430) (lf 1941613)) (node (node (lf 7674638247921714299016) (lf 138553901154406) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11879686309) (lf 5436448837) (lf 7852564533)) (node (lf 100615985504407) (lf 1482805) (lf 1108007568553951430) (lf 3227913)) (node (lf 8191075032088930599054) (lf 12819325083) (lf 9371954918371161194702) (lf 3260753))) (node (node (node (lf 7305658333200028598407) (lf 126455112319016) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 10847144912193109417990) (lf 140200551833759) (lf 1648386740300070990)) (node (lf 1220629) (lf 7449600047) (lf 7449731143) (lf 136905708339384)) (node (lf 18143619768341) (lf 34638307680279) (lf 1843419) (lf 3195173)) (node (lf 18143888220177) (lf 68723839311917) (lf 1876069) (lf 3211631))) (node (node (node (lf 92919001325701) (lf 136351656640566) (lf 92919001325701) (lf 92919001325701)) (lf 26940786647049) (lf 106115557105825) (lf 130857723298000)) (node (lf 86321931657349) (lf 35737416605713) (lf 1712209) (lf 2072701)) (node (lf 828746454143238280) (lf 101717107974297) (lf 53332690034775) (lf 3309873)) (node (lf 123705863954585) (lf 106115557138589) (lf 1892455) (lf 125353990062096)))) (node (node (node (node (lf 2483101701) (lf 98966515908636) (lf 2483101701) (lf 2483101701)) (lf 55528894308389) (lf 69823350956079) (lf 66527500754985)) (node (node (lf 96217938927759) (lf 126458199326806) (lf 96217938927759) (lf 96217938927759)) (lf 1433773) (lf 117661570228358) (lf 2056419)) (node (lf 30238650327059) (lf 3691421747) (lf 14430134419) (lf 9408965512754617893054)) (node (lf 12684894365) (lf 9150418326558640242840) (lf 140202833862871) (lf 3227975))) (node (node (node (lf 4764803079) (lf 123155906297886) (lf 4764803079) (lf 4764803079)) (lf 1026919682631049348) (lf 140200686117051) (lf 1639378441399271468)) (node (lf 1204243) (lf 15906218149) (lf 14027432133) (lf 16712130743)) (node (lf 118209782161559) (lf 270245118056103956) (lf 1108007568553853078) (lf 3211535)) (node (lf 8191210140077751713934) (lf 9224227824150620029082) (lf 6510329936) (lf 3277139))) (node (node (node (lf 22541666164743) (lf 1474612) (lf 22541666164743) (lf 22541666164743)) (lf 100616656707719) (lf 9371806279240076607646) (lf 16040911055)) (node (lf 15944596496389) (lf 16040468655) (lf 4058707078566841466894) (lf 8389615707)) (node (lf 17593863946260) (lf 30239925518358) (lf 1794205) (lf 3211559)) (node (lf 53328528777233) (lf 68723570810909) (lf 59930162274341) (lf 3342703))) (node (node (node (lf 756688309476966532) (lf 117660629778496) (lf 756688309476966532) (lf 756688309476966532)) (lf 468400752277356552) (lf 869299194305052832) (lf 130857454665904)) (node (lf 10268876933) (lf 106114751783081) (lf 15101206735) (lf 68727664902204)) (node (lf 10404368998033204142098) (lf 136902151184567) (lf 69825498701911) (lf 3277107)) (node (lf 88521223381137) (lf 139101174472861) (lf 495453140528414790) (lf 85772107743256)))) (node (node (node (node (lf 2508919334607006007301) (lf 117658213859356) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 10773132750418941878276) (lf 69823216705567) (lf 16712016103)) (node (node (lf 113811198828687) (lf 126458870415456) (lf 113811198828687) (lf 113811198828687)) (lf 1417261) (lf 745549) (lf 1859763)) (node (lf 47832446984199) (lf 3691405331) (lf 14094467220) (lf 3227907)) (node (lf 52231030431767) (lf 4228358203) (lf 140202833862815) (lf 3195211))) (node (node (node (lf 10134560903) (lf 138549069316126) (lf 10134560903) (lf 10134560903)) (lf 30239321546759) (lf 106115691307167) (lf 16980484269)) (node (lf 5570207763) (lf 1433647) (lf 13758931085) (lf 16577781975)) (node (lf 100615985488007) (lf 522450545680875540) (lf 6376087579) (lf 3277077)) (node (lf 35736342749213) (lf 68723839311931) (lf 53332622835744) (lf 3293535))) (node (node (node (lf 22541666230281) (lf 138550545711156) (lf 22541666230281) (lf 22541666230281)) (lf 127005875298439) (lf 292768064666468384) (lf 16040714415)) (node (lf 10182728842672787832836) (lf 12819226767) (lf 14027448463) (lf 13946306041455445753914)) (node (lf 88520954929301) (lf 7010591510958326464662) (lf 1843357) (lf 3195179)) (node (lf 53330676293657) (lf 95509714816837451367415836) (lf 4280131071041755185188) (lf 3309947))) (node (node (node (lf 9887797121271134814221) (lf 136352327729216) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 101716168319113) (lf 178125984538628) (lf 958515)) (node (lf 12147925125) (lf 12953460911) (lf 123709085556881) (lf 2089087)) (node (lf 120407194837147) (lf 106115288703145) (lf 69825498701855) (lf 3277117)) (node (lf 123708011454621) (lf 139100905906333) (lf 131407277777095) (lf 100065759117336))))) (node (node (node (node (node (lf 141838207991812) (lf 125354526933016) (lf 141838207991812) (lf 141838207991812)) (lf 7084274890716363292816) (lf 35738356244535) (lf 8781695141208057757862)) (node (node (lf 112711552868493) (lf 1867876) (lf 112711552868493) (lf 112711552868493)) (lf 8560118009301034123428) (lf 56630687948871) (lf 811059)) (node (lf 47830433718291) (lf 12953460909) (lf 6107619411) (lf 69827176415294)) (node (lf 981886983952621714) (lf 136901614280857) (lf 69825364418591) (lf 3326271))) (node (node (node (lf 11074117765) (lf 139648446742556) (lf 11074117765) (lf 11074117765)) (lf 99517145063557) (lf 96111964126363120197550110) (lf 136904835899561)) (node (node (lf 1771031555610981269512) (lf 138553766936676) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 7315234853) (lf 1794255) (lf 8121131061)) (node (lf 100615582834835) (lf 12550856883) (lf 51682885648406) (lf 3350935)) (node (lf 122608365609119) (lf 12685107379) (lf 122609976598687) (lf 3178833))) (node (node (node (lf 11208417415) (lf 1376296) (lf 11208417415) (lf 11208417415)) (lf 56628540137479) (lf 140200551866527) (lf 1957999)) (node (lf 12013723795) (lf 3154436111) (lf 6376005711) (lf 16712122600)) (node (lf 7895918115861830975622) (lf 846776247694688404) (lf 16846151899) (lf 3244315)) (node (lf 35736342749201) (lf 35738221977629) (lf 194620404039779) (lf 3309933))) (node (node (node (lf 92919001325703) (lf 123157516910646) (lf 92919001325703) (lf 92919001325703)) (lf 26940786663461) (lf 106115691421857) (lf 16040960177)) (node (lf 99516339626131) (lf 26941189333009) (lf 14966972559) (lf 17114816699)) (node (lf 6789122479188201341064) (lf 9076653868811560468630) (lf 2072733) (lf 3178801)) (node (lf 123705863954589) (lf 139100906021045) (lf 1044961022799544484) (lf 105562780467216)))) (node (node (node (node (lf 9798992004) (lf 139648178307096) (lf 9798992004) (lf 9798992004)) (lf 29140078370853) (lf 35738356211743) (lf 1908841)) (node (node (lf 9961593105863934074886) (lf 2080894) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 8560118009301034107016) (lf 127008023109831) (lf 2023651)) (node (lf 30238247673863) (lf 11879653521) (lf 1794259) (lf 1148555360443547838)) (node (lf 33537050976269) (lf 136901614182553) (lf 140202833862875) (lf 3293509))) (node (node (node (lf 13221798021) (lf 105563719991326) (lf 13221798021) (lf 13221798021)) (lf 125906229436549) (lf 96114251522628260181950494) (lf 68726792429645)) (node (node (lf 7674638256168252850316) (lf 139653412798566) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12685025453) (lf 7315529805) (lf 17114800375)) (node (lf 118208171548823) (lf 33538661834773) (lf 999917328870719638) (lf 3195149)) (node (lf 8191210140627843104918) (lf 16845889723) (lf 8265145767599913156766) (lf 3293521))) (node (node (node (lf 1122313) (lf 139649252048936) (lf 1122313) (lf 1122313)) (lf 100617059377319) (lf 140200551768223) (lf 1648378493358686254)) (node (lf 15944596496403) (lf 4058562945784431820814) (lf 5302181903) (lf 16712007864)) (node (lf 13745439023113) (lf 34638307581975) (lf 16980386011) (lf 3227941)) (node (lf 35736342732825) (lf 68723839311901) (lf 59930430972003) (lf 3244399))) (node (node (node (lf 92919001391241) (lf 138550679928886) (lf 92919001391241) (lf 92919001391241)) (lf 468400752277372964) (lf 7121298999747529801888) (lf 130857723297968)) (node (lf 99516339658901) (lf 35737416572945) (lf 53331750412305) (lf 68727664967788)) (node (lf 828750302635278472) (lf 136901614297269) (lf 69825498701915) (lf 3326257)) (node (lf 106113677910161) (lf 139101174472885) (lf 61029808365607) (lf 126453501706256)))) (node (node (node (node (lf 4630585349) (lf 100066027552796) (lf 4630585349) (lf 4630585349)) (lf 55528088969221) (lf 69823350956063) (lf 66527500738601)) (node (node (lf 113810124972175) (lf 138552827412566) (lf 113810124972175) (lf 113810124972175)) (lf 1532077) (lf 126457663250566) (lf 2056403)) (node (lf 47832446984211) (lf 3959857203) (lf 14698569875) (lf 3162371)) (node (lf 6936696433977169445004) (lf 9150449853405433495704) (lf 123710025162911) (lf 3293511))) (node (node (node (lf 2617434119) (lf 125354929586206) (lf 2617434119) (lf 2617434119)) (lf 1368103) (lf 106115691372719) (lf 16980484325)) (node (lf 1543675923) (lf 12684992653) (lf 1712333) (lf 17114783975)) (node (lf 100615985488019) (lf 522450545680990244) (lf 9076798001593970114710) (lf 3293455)) (node (lf 1318945) (lf 1548349) (lf 53332622835744) (lf 3293523))) (node (node (node (lf 13745036271621) (lf 123157382692916) (lf 13745036271621) (lf 13745036271621)) (lf 127005875314855) (lf 1581121) (lf 16040911023)) (node (lf 29139004497941) (lf 12819226791) (lf 14027448519) (lf 8389615675)) (node (lf 13745371906056) (lf 34088551759894) (lf 16980336797) (lf 3227943)) (node (lf 53330676293661) (lf 68723570745373) (lf 4280131071041755430980) (lf 3252619))) (node (node (node (lf 1155085) (lf 123158187999296) (lf 1155085) (lf 1155085)) (lf 97318121824421) (lf 869299194036617376) (lf 129757943038128)) (node (lf 12147957909) (lf 97318524493969) (lf 123709085573265) (lf 68727262249020)) (node (lf 10404369013426501148690) (lf 101717107875993) (lf 53332690001951) (lf 3178813)) (node (lf 106113677893785) (lf 103915996946589) (lf 495453140528414758) (lf 86871619387416)))) (node (node (node (node (lf 9463472261) (lf 123155772080156) (lf 9463472261) (lf 9463472261)) (lf 10773348923201055662084) (lf 34638307647519) (lf 15638257833)) (node (node (lf 783713206245908614) (lf 138553498501216) (lf 783713206245908614) (lf 783713206245908614)) (lf 3288703013) (lf 745551) (lf 1728691)) (node (lf 84022336846697872777953286) (lf 11289668611578937106450) (lf 1761367) (lf 3252619)) (node (lf 2287540397372235497486) (lf 4094124083) (lf 140202699612375) (lf 3244363))) (node (node (node (lf 11208302727) (lf 139648580960286) (lf 11208302727) (lf 11208302727)) (lf 56628540153895) (lf 140200686117039) (lf 15906480301)) (node (lf 1812127763) (lf 3288719399) (lf 1941709) (lf 16577781943)) (node (lf 118208171532423) (lf 101716973625493) (lf 549490837693284378) (lf 3293461)) (node (lf 53328528793629) (lf 33539064504349) (lf 6510215200) (lf 3318163))) (node (node (node (lf 9739988966106397196292) (lf 139650057355316) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 819750800968704134) (lf 35738289143856) (lf 140203773452495)) (node (lf 10182836931262867980292) (lf 16040583343) (lf 14966972615) (lf 17114833147)) (node (lf 88520954929289) (lf 9076653869361651925158) (lf 16980385997) (lf 3244331)) (node (lf 53330676293649) (lf 106115557187765) (lf 130307766132901) (lf 83572547584016))) (node (node (node (lf 86321394720901) (lf 138551351017536) (lf 86321394720901) (lf 86321394720901)) (lf 128104447385737) (lf 15369609413) (lf 1007715)) (node (lf 6641530511650192507012) (lf 11879702673) (lf 14027432081) (lf 69827243663423)) (node (lf 120409073901723) (lf 106115288703129) (lf 69825364451415) (lf 3162431)) (node (lf 106113677861009) (lf 7084401006900703232156) (lf 131407277777063) (lf 105563317338136))))) (node (node (node (node (node (lf 1106053) (lf 126454038577176) (lf 1106053) (lf 1106053)) (lf 8264866511433774596240) (lf 35738356244511) (lf 9076843046387410583718)) (node (node (lf 918828891648401540) (lf 1884262) (lf 918828891648401540) (lf 918828891648401540)) (lf 8560081976655523119240) (lf 56630687883271) (lf 679987)) (node (lf 17044108140551) (lf 11879686289) (lf 5839151123) (lf 69826371108926)) (node (lf 1286173) (lf 106115288604825) (lf 69825364353055) (lf 3350935))) (node (node (node (lf 13221601413) (lf 92369580261406) (lf 13221601413) (lf 13221601413)) (lf 125906229469349) (lf 96114251527134608856891422) (lf 16712016041)) (node (node (lf 6493974569610265067656) (lf 139653278580836) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7315365933) (lf 14631420108) (lf 8389566565)) (node (lf 118207768879251) (lf 12282388627) (lf 47834259308566) (lf 3178761)) (node (lf 122608365592727) (lf 12685107355) (lf 140202699579551) (lf 3211601))) (node (node (node (lf 13355901063) (lf 123156577386536) (lf 13355901063) (lf 13355901063)) (lf 10846928735012546469894) (lf 105015642808479) (lf 69826438291535)) (node (lf 14161207443) (lf 7449468967) (lf 7449747535) (lf 136905708339384)) (node (lf 7896026205551422750854) (lf 846777897163456660) (lf 14967070875) (lf 3277083)) (node (lf 53328528793617) (lf 68723839311925) (lf 15504023779) (lf 3342701))) (node (node (node (lf 84122371432581) (lf 125356540198966) (lf 84122371432581) (lf 84122371432581)) (lf 22542605918217) (lf 106115691323553) (lf 16040927409)) (node (lf 10537312403) (lf 35737416605737) (lf 16040714383) (lf 16846119099)) (node (lf 720660063086346376) (lf 106115288719541) (lf 1135030266031079580) (lf 3211569)) (node (lf 88521357598865) (lf 139100906021021) (lf 1062975421309026468) (lf 1179664)))) (node (node (node (node (lf 1089541) (lf 86871887822876) (lf 1089541) (lf 1089541)) (lf 55528357437477) (lf 69823350956087) (lf 66527500755045)) (node (node (lf 9961593105864873598982) (lf 123159664394326) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 483375) (lf 118211393151111) (lf 2023635)) (node (lf 47830433718279) (lf 12953460881) (lf 1728659) (lf 1148555359906676926)) (node (lf 144131132739452940) (lf 7084382990303170461848) (lf 123710025195679) (lf 3342661))) (node (node (node (lf 1543577607) (lf 1294366) (lf 1543577607) (lf 1543577607)) (lf 810742502202318980) (lf 106115691405495) (lf 68726792429613)) (node (node (lf 7674638256168252850312) (lf 139654620758136) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 15906250925) (lf 5436448781) (lf 16712130791)) (node (lf 100615582834823) (lf 29140480991253) (lf 1108007568553951382) (lf 3326221)) (node (lf 8191210140627843104910) (lf 12550824091) (lf 9371954918371161129118) (lf 3342673))) (node (node (node (lf 13745036271623) (lf 100067638165556) (lf 13745036271623) (lf 13745036271623)) (lf 96218610196615) (lf 7084410014100092207262) (lf 1648386740299874350)) (node (lf 29138736029715) (lf 11879702695) (lf 7449862223) (lf 2056315)) (node (lf 18143619768329) (lf 34088551858214) (lf 15101288605) (lf 3309861)) (node (lf 53328528777241) (lf 33538661785629) (lf 59930162520133) (lf 3285391))) (node (node (node (lf 684626317392527492) (lf 139650191573046) (lf 684626317392527492) (lf 684626317392527492)) (lf 468396903785332744) (lf 869299194305118384) (lf 1071986469257216176)) (node (lf 10537345173) (lf 11215841098488869093392) (lf 53331750395921) (lf 563017031416119356)) (node (lf 828750302635262088) (lf 106115288719529) (lf 53332690034719) (lf 3195187)) (node (lf 123705863954577) (lf 106115557073053) (lf 56631493189671) (lf 138548129792016)))) (node (node (node (node (lf 2483200005) (lf 105563585773596) (lf 2483200005) (lf 2483200005)) (lf 55528894341157) (lf 34638576148511) (lf 15638257893)) (node (node (lf 96217938911367) (lf 139652339056726) (lf 96217938911367) (lf 96217938911367)) (lf 1532079) (lf 126458200121478) (lf 2056371)) (node (lf 30238650327047) (lf 3557187603) (lf 1728661) (lf 3187075)) (node (lf 1302559) (lf 9150449853405299277976) (lf 140202833862863) (lf 3342663))) (node (node (node (lf 4764917767) (lf 126454441230366) (lf 4764917767) (lf 4764917767)) (lf 30239724216359) (lf 106115691372703) (lf 15906676941)) (node (lf 1812111379) (lf 15906349229) (lf 15906513101) (lf 17114783959)) (node (lf 118208171532435) (lf 522450545680990228) (lf 6376087635) (lf 3178773)) (node (lf 18144022470681) (lf 35738222026805) (lf 6510329888) (lf 3162463))) (node (node (node (lf 22541129293829) (lf 125356405981236) (lf 22541129293829) (lf 22541129293829)) (lf 127005875364007) (lf 35738356260913) (lf 17114718415)) (node (lf 29138736029701) (lf 11745419407) (lf 14966989007) (lf 8523833435)) (node (lf 17593863946248) (lf 101717107859607) (lf 1843405) (lf 3309863)) (node (lf 35736342700049) (lf 95507501207548606221221916) (lf 4280131071041755430948) (lf 3187075))) (node (node (node (lf 42333143965709) (lf 125357211287616) (lf 42333143965709) (lf 42333143965709)) (lf 92919941079177) (lf 869298094524989600) (lf 1007733)) (node (lf 99516339626117) (lf 11879702697) (lf 14027448465) (lf 16980484285)) (node (lf 87421711769747) (lf 136901614297257) (lf 69825498701903) (lf 3195197)) (node (lf 123705863938201) (lf 139100905971885) (lf 468430992672604198) (lf 92369177608216)))) (node (node (node (node (lf 10000343173) (lf 125354795368476) (lf 10000343173) (lf 10000343173)) (lf 10773348927599370608644) (lf 69823216672815) (lf 136904835915945)) (node (node (lf 927828394321764486) (lf 139653010145376) (lf 927828394321764486) (lf 927828394321764486)) (lf 4094042157) (lf 181425459019852) (lf 1126035161941164210)) (node (lf 84023517438318590189256710) (lf 12282405043) (lf 52232641470535) (lf 3260675)) (node (lf 3468267126628559306774) (lf 8254890043) (lf 122610245099679) (lf 3260747))) (node (node (node (lf 13355786375) (lf 98967321215016) (lf 13355786375) (lf 13355786375)) (lf 56627600613383) (lf 140200686117023) (lf 139104127590573)) (node (lf 10134659219) (lf 4228259887) (lf 1679501) (lf 16577650871)) (node (lf 118209782210711) (lf 846777897163571364) (lf 1827035) (lf 3211543)) (node (lf 18144022437905) (lf 68723570860085) (lf 123709957996704) (lf 3195235))) (node (node (node (lf 9740061023700435124228) (lf 105565330604086) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1035923583082487942) (lf 35738289143840) (lf 140203773452463)) (node (lf 86321931657363) (lf 8781505959783715618958) (lf 16040714439) (lf 16980599003)) (node (lf 101715631349911) (lf 9076653869361651925142) (lf 15101173917) (lf 3260715)) (node (lf 88521357631641) (lf 106115557187741) (lf 128108474179749) (lf 85771570872336))) (node (node (node (lf 95117487743109) (lf 139650862661696) (lf 95117487743109) (lf 95117487743109)) (lf 128104984289417) (lf 15369543813) (lf 1007699)) (node (lf 1237015) (lf 106114751766697) (lf 15101206673) (lf 69826438225983)) (node (lf 981871590655615122) (lf 136902151184565) (lf 52232909938719) (lf 3211583)) (node (lf 123705863905425) (lf 9298023808194401632412) (lf 131407143297191) (lf 1245208))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22ce0dd840d08bd 0x22d624285710a45 0xd8a45bc0670019 0xd7a1adc35b0d22) (w 0x8941a34363863e 0x1b4438240f781ee 0xa6245dc4211173 0x1c12219c433087a)) (q (w 0xdf41a048bd8cfe 0x1adc2d1852a917f 0x17dc34283529183 0x23162bd88ba9187) (w 0x231e02980590009 0xa4420f8237069d 0x1c743a4875d043a 0x1438a871b0e2e))) (q (q (w 0x1a4434d86029193 0x1a3c34a87089197 0x233e3408350919b 0x163c25348d18e0a) (w 0x1a1c292458f8b32 0x2356189835091a7 0x1adc29748d78232 0x1bc246dc12d11b3)) (q (w 0x4a400648dd8da2 0x1a3c29948df8246 0x35419b452d8a5a 0x23860f5816c8a67) (w 0x238e1c0837d1085 0x10ee218843b0531 0x17ca472c1e902d9 0x1ab444648e78b86)))) (q (q (q (w 0x1f643cd48e98d92 0x8040f4883291d7 0xa62476c38702da 0x23b443a48ef889a) (w 0x7ac41648ed908e 0x23b60b688ed0402 0xd7a478c44b06b5 0x217a479c6b90896)) (q (w 0x2102421c84306ea 0x210e4218371070e 0x1fec3fb836f0ff9 0x1afc1af48f59086) (w 0x23e62ca852e91ef 0x148c47dc67f0e01 0x23fe36e86f891fb 0x203a480c40f0e09))) (q (q (w 0x1cfc08e490383ea 0x241607a8812823b 0xa62483c6910681 0xb141a7490985fe) (w 0xc4c19c42c58592 0xcec33d83328593 0xcee07a88528667 0x238c4288387107d)) (q (w 0x1d843de87a08cf7 0xa62471c291093e 0x242e1f083f10cb2 0x1b22486c6b10d91) (w 0xc8c1a0490f8d66 0x3a4006491181d2 0x133426888fc9227 0x1346185846e899b))))) (q (q (q (q (w 0x11d247ec221068d 0x1d8a48ac1e9087e 0xd7a3b1c2910e4a 0x94c1ad49178d72) (w 0x10cc2374919886e 0x176248dc3ed0442 0x18ec14c491d8d0a 0x236a48fc4430892)) (q (w 0x77c0b348db8b4e 0x1d063ea87409243 0x2412164c6a50591 0x158c253490581de) (w 0xa62492c5531247 0x9341ad49278556 0x24ae22182989253 0x24b60fb81f510e9))) (q (q (w 0x24be0fb81df1065 0x1c12498c5950a59 0x1a741b049338dae 0x1d8414849358d1e) (w 0x24de35686c88ec3 0x24e61d182d508a5 0x11d249dc4b9094d 0x22f4292493d8616)) (q (w 0x4c4093800c927f 0x7d4076816e9283 0x250446f88309287 0x251e35f8360928b) (w 0x252609781250019 0x252e0fa83f308ed 0x1bc24a6c3c5066d 0xc4c19b494f87a6)))) (q (q (q (w 0x214c07d891292a3 0x3cc071800c92a7 0x255e23f851a92ab 0x1bc24acc40f069d) (w 0x1b3c378495b879a 0x3ac06f800c92bb 0x2586075816e92bf 0x6a426e85470b55)) (q (w 0x1b9c34f45478362 0x1b9e0e487f48b57 0x193424f88eb0f95 0x2406340890092c7) (w 0x1c224b2c41508c1 0x1f5438d49678dba 0x25ae002875d12d3 0x25b61f283f70531))) (q (q (w 0x127c00289690f39 0x25be189833492d3 0x148a4b8c67d0bad 0xc4c1a749738ae6) (w 0xf9c1fd829892eb 0x1c8e392872287cf 0xa62392c3230191 0xd0c1a084410562)) (q (w 0x9b24bbc31f06c6 0xc9414c49798426 0x25f6207897492f7 0x129a4bfc42f08e1) (w 0x19cc33684d50c7a 0x19cc157866a8c7b 0x260e33586431303 0xa624c2c6af0d89)))))) (q (q (q (q (q (w 0x44429449878dca 0xfbc21d49898ae6 0x262e0f1847708ea 0x124c6c4eb0b79) (w 0x11ba4c7c71d0e36 0x190a4c8c2d5059e 0x264e3368673096e 0x55a4cac1790359)) (q (w 0x14442d5499780b6 0x266e07f81529333 0xd7a4cec4b10dd9 0x268612b899f92f6) (w 0xa424d1c31f067d 0x1d74148496b92d6 0x2696342834e8ebb 0x269e422825510c1))) (q (q (w 0x127a4d4c67d0ba9 0xf7414c479d8f3a 0xfd41f182989357 0x26be1588340935b) (w 0x231a4d8c0810571 0xd8a38dc71d0e36 0x18fc2f1471d86da 0x231e08483548c7f)) (q (w 0x26ce0ed81cf102d 0x25644dac6810e09 0x1c5c38a8004936f 0x1c5e21088c68e2b) (w 0x16da463c3b508d9 0x44429349b9839e 0x26f607f85289377 0x26fe37185a10e25)))) (q (q (q (w 0x55a4e0c5690b6d 0x10341aa49c3821a 0x271e36e870a938b 0xd4a4e4c10b1055) (w 0x154425349cb8626 0x149c3438352939b 0x274623f85e4939f 0x5624e9c36d0d95)) (q (w 0x78c23649d581ae 0x2766024849293af 0x1bc24edc0810159 0x277e19b89dd8d02) (w 0x273a4f0c6a9066d 0xc441af49e38222 0x279e18380ac93cb 0x1a7a4f4c5731119))) (q (q (w 0x3224f5c50f064e 0x39e07389ed82ee 0x2a24f7c4450e25 0x3fc0b240a980ce) (w 0x27ce1bc86ca93e3 0x1b324fac9671119 0x10344ba49f7871a 0x1ef43d684f093f3)) (q (w 0x27f60de85b693f7 0x1a7a4ffc50b0a5d 0x1c121d7c3b1075e 0x23ac3dc43b1882a) (w 0x2a2475c589093e 0x1b944f740a980fa 0x2806176846293df 0x148a501c3d3102d))))) (q (q (q (q (w 0xfa44d54a058cfe 0x281e15883fe9357 0x118a504c50b0a35 0xec2505c3cd039a) (w 0x12dc33643b18b0a 0xb5c05044b78ce6 0x149c34185f28143 0x11c417c89aa941b)) (q (w 0x177419f4a0f88ea 0x1b2434586910df2 0xc0c2194a118d9a 0xcfa509c47108ee) (w 0xabc37c86970556 0x285604980ae855f 0x285e149829508a1 0x286600480070289))) (q (q (w 0x14aa50dc5910a55 0x14c250ec5110b16 0x287e35f81390a26 0xd1a510c1390019) (w 0x1f9a155c4770556 0xfbc14c4a2380b6 0x1f643c443df87be 0xcfa512c7a70f13)) (q (w 0x289e14a83210462 0x238a514c1fb08ed 0x17da515c6470c92 0x171c3014a2d8d06) (w 0x5bc0108342945f 0x161445d4a3181e2 0x28d617d84749467 0x11d423b843507bd)))) (q (q (q (w 0xa641ef897e946f 0x25fe51b830505f6 0x10ea51bc62b0df1 0x28e62388477060a) (w 0x16fa51dc4f30b7d 0x16442df4a3d8b2a 0x120c3054a3f89e6 0x17f41ae4a418c8a)) (q (w 0xd822fec4390e16 0x5a2521c23501fe 0x1b32522c16d003e 0xe8c5034a478c36) (w 0x11d2503c3430682 0xfa44d5843b059e 0x11dc181843a9493 0x24c16f4a4b88e2))) (q (q (w 0x292421d82f9149b 0x292652583e91356 0x10bc21a83050531 0x2372527c47108ee) (w 0x28b42934a518d42 0x294e0bc83b2945b 0x295635c843906b9 0x1be252bc613110d)) (q (w 0xb444934a598c6a 0x296e01f8606924f 0xd041a38321124d 0x3d428d4a5d88ee) (w 0x298634d833e94bf 0x297a531c69b0685 0xb4c3854a658a16 0x1c8e391800485a7))))))) (q (q (q (q (q (q (w 0xd82533c2fb1355 0x10d44d54a6984b6 0x6c2535c47708ea 0xe8c2284a6d8126) (w 0x24ae224892a88a3 0xd0a537c29707fd 0xb641ae4a71845a 0x1ae436e84490e16)) (q (w 0xd8c16a836094e7 0x170c2fa4a75863e 0xd8c53a845094ef 0x26be4d7834288a3) (w 0x51a53cc59311b1 0x17da53dc009000e 0x25dc2284a7d8b86 0x114618f834114ea))) (q (q (w 0xd8e21c86b906c5 0x25de18f8a7312d9 0x11d2539c9870e15 0xd7253ac1f10876) (w 0xf8414c4a7f808a 0xa5c2004a8187e2 0x1a5c38542978526 0x2a162e386009507)) (q (w 0x5bc543c0230a35 0xd6a544c68f01e6 0x1b443814a8b886e 0xec636883b0951b) (w 0x2a3e43683cd1029 0x1c443868659130d 0x22ac1e688209523 0x222c1e688189527)))) (q (q (q (w 0x27bc4778a90952b 0x293a54bc6b50ca2 0x11da535ca6b14ce 0x1c3254cc3e9060a) (w 0x2a6e4c38299088a 0x29761f68a5d08e1 0x1c3e387868b0e21 0x1c4641b811910d1)) (q (w 0x2a7618f8323028d 0x28254fc5851171 0x1acc38e40a18082 0x2a8635886c48e3b) (w 0xd8a4e9c6b313a5 0x4ec48c436386ce 0x250e1be89429233 0x2712054c1f30151))) (q (q (w 0xfdc15749c58232 0x268635e89a0855f 0x1332525c1ed1495 0x1ae42fe44cd8b06) (w 0x29260f68a488bfb 0x12390c7210009 0x1c7c00247198e32 0x1c7e3ac8290800b)) (q (w 0xa423acc75b0521 0x1dc418e42918ebe 0x1d7e3b9831c8eb7 0x127a18ec76f0639) (w 0x1e6c24f476f8f32 0x1dce3cf849e8ee3 0x127a3ccc7a1093d 0x1ed4284449f8f46))))) (q (q (q (q (w 0x1e7e3d985088f37 0x1712284c7b10a11 0x1f6c36d45c58f7e 0x1df63eb877c8db7) (w 0x1d42398c7d70e61 0x1f5c3c847518fae 0x1e863eb87b68f23 0x1c7a3d1c7d70f91)) (q (w 0x1f5c3b7471f8fae 0x14263eb85088edf 0x1d2a396c7d90e59 0x1f643bb474b8fb2) (w 0x1ec63ec87c28eef 0x1d6238cc7d90e31 0x1f6418e47598fb2 0x1dc63ec8770863b))) (q (q (w 0x1caa2e2c7d90b89 0x1f5439c472b8faa 0x1d363ea874c8e73 0x1e2a3aac7d50ea9) (w 0x1f543c9478b8faa 0x1d6e3ea875a8f27 0x123d5c7cf0f55 0x1f3c14840058f9e)) (q (w 0x1dce3e787728523 0x1cf239ac7bd0e69 0x1ef43c6473d8f7a 0x1e563de87948f1b) (w 0x1eea3d6c7bd0f59 0x1ef439047b38f7a 0x1e663de87988e43 0x1e123cdc7bd0f35)))) (q (q (q (w 0x1e1c39747858f0e 0x1db63c3876c8e5f 0xd6a3c3c36f1231 0xdec48d47b59342) (w 0x1bd431585e68f6f 0xcd23ddc51b0d32 0x208a3dec213123a 0x22123dfc3c5078e)) (q (w 0xc544b547c38c2a 0xcdc10887c9862e 0x1aac3de47cf8666 0x103408c83508f7b) (w 0x1f5e35e86068fab 0x13e433547d984aa 0x108446b47db8c6e 0x26bc1ff83409233))) (q (q (w 0xd0a48dc6970dca 0x245a48ec2270646 0x105422f49179256 0x2a8e1e284629343) (w 0x238a552c3c51341 0x17641508aa78962 0x10344374aa98bae 0x8941a14aab882a)) (q (w 0x2292557c31f155b 0x32558c6a10d46 0x10344304ab38a1e 0x1a9442b4ab5905e) (w 0xf3445948578d46 0x2ae621e8474956f 0x1c0a55dc43508e9 0xa419f4abd8c8a)))))) (q (q (q (q (q (w 0xa6451383210053 0x11dc23882af05a2 0x19f437642af94ba 0x25aa513c6a70bae) (w 0x1c3211cc239047e 0xfb41574abf8dba 0xc0c17c8298855f 0x2b0e081898e9583)) (q (w 0x1064136820f0ec1 0x24ca562c41f069a 0x34c0ac49338ada 0x2b2611e8a76958f) (w 0x294a565c56f0b6d 0xd341384acd8642 0x4244684acf82ae 0x4dc06448d18842))) (q (q (w 0x5dc1918ad18a26 0x2b043f140e581ca 0x40c3908ac495a7 0x2b3c0a9805900a6) (w 0x2b560028742958b 0x7e440a4ad78242 0xc6c1a84ad98fc6 0xd7a56ec10315b7)) (q (w 0xc7c1b3813f086e 0x8dc3ae4adf8d7e 0x2b8e2b685b695c3 0x290e1368a4302a5) (w 0x10aa572c6b7157d 0x20aa213c427051e 0x20f2215c86f087e 0x10ae21584370872)))) (q (q (q (w 0xd42573c3671345 0xa443bd4ae98d0e 0x1cea576c3db15d7 0x12ec044473b800a) (w 0x175c10a847a8977 0x290a577c6a30baa 0x268c1a0820b0196 0x290e35f831f06ce)) (q (w 0x54a578c0cd031d 0x1d72579c103019a 0x10142058acf0e36 0x2bcc23183c908c2) (w 0x2bd61538aec8e37 0x1c1a57bc23d0bed 0x129a57cc4210af6 0x1c8257dc5a50b3e))) (q (q (w 0x1a041a74afd819a 0x2c0611d835295ff 0x2052581c43f08e5 0x2c160e789b315be) (w 0x1c12583cadf10c1 0x41c0ab4b098836 0x2b7c3f14b0b80a6 0x4345614b0d83da)) (q (w 0x552587c3531587 0x2c3c1a5831b01ba 0xd2e39c826f042a 0x203a588c10906a1) (w 0x2c160e781c3160a 0x2c4e38f877507ad 0xd2c1a74b15873e 0x175c13582650eba))))) (q (q (q (q (w 0xd2e340867d0daa 0x2c5e21482910f05 0x170c1254b198736 0x1bd458a86ec9637) (w 0x1bc436988ea962b 0xe6c3814b1d94a2 0x2c7e3cc88eb0ec2 0x1bc2590c5a50a59)) (q (w 0x2c961e08b238daa 0x1c0a510c1411441 0x1c1a593c2bf0582 0x2af2594c2bf0582) (w 0x19143384abd8d9e 0x2cb608389689657 0x23fc31d843315c9 0xd1418f8394965f))) (q (q (w 0xd41374b31868e 0x10ca599c05302ae 0x1ec43b34b358c76 0xa8425682f10c66) (w 0x1dbc3e08632966f 0x2ce615084ad0f83 0x73c59dc5651031 0xaf457f8b26967b)) (q (w 0x1c7c3b24aff857e 0x176a5a0c2f1167f 0x2cf44454b438032 0x1be455e8670968b) (w 0x11cc201843b0c76 0x13c43b787a4957b 0x1a14132834e968f 0x2af25a4c5d50bb6)))) (q (q (q (w 0x2d025a5c4eb05c2 0x176c5a4829d0832 0x2bfc59b8b470956 0x11543518b4b161a) (w 0xa843194b3787da 0x11ec391878e8c67 0x8544b44b4b8032 0x4343e08b4b0bb6)) (q (w 0xd9c1a047c1816a 0x15b43e04b4d863e 0x29362238a4c8f83 0x259a5a7c6bf13fd) (w 0x21a443786bb0ca2 0x2d4e2258abe96a3 0x9a60ab826906a5 0x1642ed801902b1))) (q (q (w 0x40c0868719042a 0x18cc577868504d2 0x13c43d387890f62 0x1ee42c442698d46) (w 0x1adc4ff47898e32 0x20ac5868abc8f63 0x2b7c41747b987da 0x131459b882e957b)) (q (w 0x2182577c57b0ada 0x13bc0ac81570f82 0x2af4577805b05d2 0x1f0626286a30af6) (w 0x223255ecb2f10dd 0x16f41f687c1165e 0x129a3e0c5b70ad2 0x1a7c44386df091a)))))))) (q (q (q (q (q (q (q (w 0x175429a85c10b86 0x12a425586bf063e 0x218459c850b027e 0x15a4351882f168e) (w 0x17062b6857b098a 0x2ce420784ab1691 0x17043518871168e 0x21c22e0c56d098a)) (q (w 0x19442e446df85da 0x1adc4b3831f0d3e 0x2184577c50b0dba 0x2bbc43f4b0d911a) (w 0x15a45864aef90be 0x2d22586c6df0b82 0x12ac256870d0806 0x223413486dd0d6e))) (q (q (w 0x2b2443c42698d46 0x1adc4b386450ca2 0x9a45864b2f90fe 0x15a43e086df0b82) (w 0x2d142de85b7098a 0x1afc09f89fe84d3 0x11bc1f48a908b83 0x17da36fc3670872)) (q (w 0x2cb447547c18d0a 0x9a6134888a961b 0x18b4178876d093d 0x15dc3768b27053e) (w 0x1a8c3688a510ada 0x21bc581882a8edb 0x10ac1f5846d06ce 0x6d45828871165b)))) (q (q (q (w 0xd52582c1c303b6 0x263a59bc2bf057a 0x53c0a5810d0036 0xd4403d85cf0ba2) (w 0x1da41ce872d0d12 0xbc45a08add0ece 0x9ba00dc2a11632 0x53c0868005042a)) (q (w 0xf5c56e83550ef6 0x6c14782bf057a 0x23ac58e86d30a6e 0x1ee35182a10c5a) (w 0x9942e7c2bf069d 0x289c14f86810696 0x14221a5c6f50dda 0x1bc400d8b1915ba))) (q (q (w 0xbc45a087650daa 0x1de200dc62d0542 0x1bc410a83d7131e 0x53c086868104de) (w 0xaf456e8355069e 0x6c0a7c28f057e 0xd2c150807b093a 0x7643b68b050d46)) (q (w 0xcac0e781db0386 0x13145a3407b85c2 0x1bb4316856d0b7a 0x3721a5c6a30da2) (w 0x48400088e30782 0x1dbc3b987370e86 0x16c0ac8157016a 0x16f4262832b0696))))) (q (q (q (q (w 0xa7c593856d0af6 0x1b44376862d14a2 0x2cac38140018d46 0xd2e36882e108ae) (w 0xc6432685c30d11 0x1e643e888e3163e 0x55c05a87730f3e 0xd2c3b6805b02b2)) (q (w 0xa7c315862d0002 0x15ec2b686ed164e 0x13ac35186d114a2 0x1bd2000c5bd098a) (w 0x1426317834b853e 0x13c23b6c3bb1645 0x1b543d686ed0c5a 0x14241788b410ed6))) (q (q (w 0x1de62de84c50d46 0x13c43d3831d0d11 0x55c13780b50ba2 0xf5a18ec32b02b2) (w 0x1ddc38c807915e2 0x14c27887a70e5a 0x1ea4278472d80b2 0x40c10a810d131e)) (q (w 0x1cb40ab826f063a 0x1b4c29b853b0dda 0x1a8c19588eb163a 0x7b4581431d898a) (w 0x23ae2b78b468fa3 0xc762de84c5063a 0x18b425589a90dd9 0xa3c15e831c9353)))) (q (q (q (w 0x16f44d485090ef2 0x1d8218ec6a300f6 0x16f44d484c513f6 0x13c23bcc6a30eda) (w 0xb8c3bc49fb944a 0x1a8c03d8509063a 0x174c5998b4a863b 0x17462e886888ba7)) (q (w 0x2c0a39dc73b01b9 0x1aec4ff477983c6 0x2bc63d888ad144b 0x1a2410a85371619) (w 0xe7457885c30bb2 0x1b5437686f10ba6 0x2d407f85690d46 0x2ccc3af85d08ba7))) (q (q (w 0xf5c069898f021a 0x1b4c29b8b1d0dda 0x1d743d987750b12 0x174c3b0871f0522) (w 0x174605a86a30656 0x8541378b1b0bb1 0x2d2c3cc8b0d0eae 0x17442b78109020e)) (q (w 0xb940ac8157016a 0x26a418e805b05da 0x1ec2de84c50002 0x635182690a12) (w 0x22e4594839b1681 0x82c598407b94a2 0x13c424e801a85cb 0xbc458a876b0f5a)))))) (q (q (q (q (q (w 0x14240a7401b8a12 0x70c0ed81cf0036 0x1ec58289a903b2 0x16dc2d981db03b2) (w 0xcac13485090002 0x21b2000c6a305c2 0xdc2fb401b96a2 0xb0415e8a7680f7)) (q (w 0x9a62e185d6829f 0x133c2f942f18d46 0x2bbc43e431d8992 0x1ee01a807a8a13) (w 0x20ea2e8c98f0ed1 0x12ac23d45d38b4e 0x174e2e988b08ebf 0x19ca3b4cb3511fd))) (q (q (w 0x170c2ea476b8ca2 0x2bbe10a8b428f67 0x2bc61b383ed1345 0x2c0e57883631161) (w 0x2c1624e849b09e1 0x14fc25e85a3094d 0x21bc1f688ff157a 0x11ba58ac86d10be)) (q (w 0x18ec21d4b198872 0x2c7e3b187c69637 0x1b6438246338c66 0x2cae328870e9653) (w 0x174e45888ab0ba6 0x1d72599c5c300f5 0x131c3804b39880a 0x1bba5a1c5770b76)))) (q (q (q (w 0x117a5a2c62f053e 0x2d439d4b498812 0x2d56016800c96a3 0x2d5e1dd840708bd) (w 0x25c631789711689 0x270a5a2c63b0461 0x444249c380a6 0x2d6600b826e8003)) (q (w 0xd2a5adc0590e41 0x3e4598434b8542 0x1641394b5d904a 0x99c1a94b5f842a) (w 0x56401a8b5096c3 0x22e25b1c27102ae 0x32c0a94b658af6 0x2da61f6888a96cf))) (q (q (w 0x56413980cb05c9 0x2dae09f836485cb 0xb925b6c5690a59 0x21ba172c2630292) (w 0x1c642b681030f62 0x2dbe07f85690ee2 0x2c7413883d515c1 0x1e74278856f00b6)) (q (w 0x270c579898f0f52 0x2c942de85b7098a 0x3fc2418b6c8f53 0x23e04780a495c3) (w 0x20ba052c3070ce1 0x15dc3824af3960e 0x2db618787f0960f 0x3fc0a980cb1661))))) (q (q (q (q (w 0x9b41058b5d0f62 0xf2c3ac84130586 0x118c230876d076a 0x16dc2b482630292) (w 0x1e9c00088710d46 0x131435189a909e2 0x118a3d8c5bd0b6e 0x14ec3964b5d879a)) (q (w 0x2d7458e877107aa 0x419587b1164a 0x26a402d84f10f4e 0x16f42db84c50d46) (w 0x1ec620884608e5b 0x131402d88eb0e59 0x1a8c2de89a90b6e 0x2c741da82e48e5b))) (q (q (w 0x15ec2b78b0c91d7 0x55c0ac80b511d6 0x26a42db84c516be 0x439686a30b7a) (w 0x1d7c25589fa8e5b 0x176c1618af48957 0x2bb23afc39b04da 0x1eac58285890826)) (q (w 0xf6c3ba877b0f42 0xe6c262875f041e 0x1d5438d824a87b7 0x1764161875d0b86) (w 0x1eba38dc46104da 0x12bc03c84f10e5e 0x5d4002874680f3 0x1e40c780bd0a76)))) (q (q (q (w 0x82c59880cb02a6 0x12ac1ed83c90e36 0xe6c172805300b6 0x5242318461076a) (w 0x2d7c35182630656 0x21c42de85b7098a 0x1d7c153871a80f3 0x12ac598820b0bb6)) (q (w 0xb940a9805b0196 0x118420383b50336 0x98c195814908c6 0x2c2c2628b5f0d46) (w 0x21f45978508817b 0x403c857b017a 0x1cb42db85690b7a 0x1bc4369858880f3))) (q (q (w 0x2b7412540bd94a2 0xf5c38c828f0736 0x289c2ec862f0b86 0xb963bb8b5f04da) (w 0x20545698ad91659 0x1dc45b7856d06aa 0x99c1eb83990736 0x2d7c19582e5041e)) (q (w 0x16c02986a308aa 0x8dc57942e58eee 0x2b8c3b8439984da 0x16f426287a9084e) (w 0x2b8c3b743d78b6e 0x29f41eb82cd0c96 0xf543ac839904ce 0xed452182e5164a))))))) (q (q (q (q (q (q (w 0x1e8c0458489017a 0x1cc43a887910f42 0x13c43d387a50efa 0x2d7c029805b0956) (w 0x26a422a85b7098a 0x2d8a045c6a30b7a 0x8dc04740bd8656 0x1cfc3d3812109e2)) (q (w 0x2c740c687190e66 0x9c401a80b5017a 0x2d7c045815702b2 0x16f44d485b7098a) (w 0x16c5a3408b8d46 0x55c0808b0c811f 0x22c2bd856f011e 0x13145af86a31352))) (q (q (w 0x174a045c5bd0b6e 0x100c2e1888d15ca 0x2e458a83510d12 0x15b429b853902a6) (w 0x1a8c38c877116de 0x131427887a70ad2 0x40c56287888173 0x99c1a9834f029a)) (q (w 0x12b42ea85db0d0a 0x14c35180b90936 0x2d7c262805b0956 0x2af418787b88173) (w 0x13ac05c886d0fc6 0x290c02d84550ad2 0x1a444ff40b996d2 0x32c0ab80ff068a)))) (q (q (q (w 0x2da4139820b02b2 0xd4a05cc5690172 0x2bc444540bd8212 0x82c13380bd0036) (w 0x17542ed86850b86 0x16c255808f095a 0x2c0c58a401b8d46 0x9cc07f81090416)) (q (w 0x15ec2b7801b02ae 0x15a45af808b0172 0x11542de85b7098a 0x203a000c00100f2) (w 0x12e42b3401b8aca 0x195c4b340798a36 0xfdc31d88fe8117 0x2e60ed8870811f))) (q (q (w 0xa62052c6450149 0x2e4000412185fa 0x6ac0c880ac8173 0x24425385a509ee) (w 0x13dc056414d827a 0x1f4253818d812a 0x154c187814d001a 0x20bc3f380e50ac6)) (q (w 0x70c0e781b51032 0x1234274414d83b2 0x169404a84f70ca6 0x1f7c2b287ee85cb) (w 0x40a680b88733 0xc142394001910a 0x2e621f81e31522 0x5363cc87c50c61))))) (q (q (q (q (w 0x1f4c32643d7895a 0x20431d82b887b7 0x22043e180008573 0x109e1dd8b488003) (w 0x126e17182e70ec1 0x180a255c41308c1 0x2a42257c65504ae 0x1ae421c86df060a)) (q (w 0x10b63c1842c8a13 0x1c4a29cc40b08c1 0x4444453b8d26 0x162648083508003) (w 0x29ca2e9c4331521 0x176e18282fb0866 0x192e1f580f91699 0x11ca36fc31906a1))) (q (q (w 0x122238dc30f03da 0x120c296472d8f2e 0x194c253472f81fe 0x1cce3ca87608e63) (w 0x120239fc36d1219 0x1d4628d87478972 0x22323afc00901d2 0x1b8437c476f91ba)) (q (w 0x1dc611e83548dc3 0x22c23bbc40f1171 0x1c123bdc83b0af6 0x18ec37c477d8d9e) (w 0x50a3c1c29912da 0x1e26297852b008e 0x18023c8c93b0a35 0x2a423d0c7090d26)))) (q (q (q (w 0xb8c29c47a3889a 0x15dc2b6879c8a73 0x2ad42d3888c8f4b 0x22342d3882e8f4f) (w 0x1eae30d86c48f53 0x1ebe443861b1541 0x2bda3dcc6450e0d 0x120c3d786110b86)) (q (w 0x142c44286b10a56 0x1dc23f7c73f10c2 0x1ea43d788eb8212 0x26da3d3c8610f4e) (w 0x103c2b487af047a 0x1cfc43087ef0f4e 0x23ca39fc00110e2 0xb744d547a7827e))) (q (q (w 0x7b45258a49141e 0x1fbe27785bc8f5f 0x439f837f1219 0xc1417d82988003) (w 0x23ce04784328e7f 0x14d2480c6970685 0x181a49dc0ff0906 0x1f9a4d4c5350d32)) (q (w 0x16224dbc82f0f5e 0xa41a04589881e 0x27ee25e88fe8053 0x3251bc3b5146d) (w 0x1b443804a438a26 0x260e32b89829493 0x29ce32c844d0e15 0x2af607c89ad0681)))))) (q (q (q (q (q (w 0x1b12000c0011101 0x14641a24ac58d5a 0xa45a2833e8a33 0x2b4e34586910df2) (w 0xd4256cc14f08c1 0x2bb60848ae5881a 0xd3a18ec31d0b75 0xd4a579c40b0486)) (q (w 0x1c845618af5848a 0x17ca581c7610eba 0xc742f9c4c70986 0x2bc00e80ac863b) (w 0xbae1758462960b 0x14aa585c24d06b9 0xa9410d4b0d8b3a 0x2c5633f86f08437))) (q (q (w 0x125258ec3c70ddd 0x17ee2fd8b2d89be 0x155c597c54b094d 0x2bc00e80889663) (w 0x103c22f401d815a 0x10cc1f482aa8113 0x2d1635c89c68557 0xf84540873f1575)) (q (w 0x1af45344b49949e 0x1ad432885da94d3 0x2d761da86f0969b 0x16445b1c03f0929) (w 0x23e25b4c52f0a62 0xf452d48f9825a 0x2dbe01089d094b7 0x2dc61b0803d02d5)))) (q (q (q (w 0x2a04237866511fd 0x27f2332c9c70cb2 0x19c0b74b738af6 0x4cc49a853096eb) (w 0x2dde26e8494926b 0x11c25bcc5310a5e 0x8c25bdca990866 0x5ba5bec02d0bbe)) (q (w 0x2c25bfc1690076 0x8ac2f14b818102 0x171c2f14b838c72 0x2e1e31086c6970b) (w 0x4d45c4c13b0019 0x2e3628585309717 0xc7c3598a7f0e39 0x29fe47986648e3b))) (q (q (w 0x29525c7c4eb0ce1 0x2e4612b865f1506 0x11ba5c9c04504bd 0x13342694b958cd2) (w 0x7e45608476899b 0x2df64d78b7c89a7 0x6cc0d881e30305 0x2e5e0a08b8c8367)) (q (w 0x118a5ccc56b0b6d 0x16f21a5c3cb0696 0xc8c5aa4b9b839e 0x54a5cec3470682) (w 0x2e860e78b9f81aa 0x1c3a5d1c1db02a5 0x19443844ba58cb2 0x142c46d4ba78d6a))))) (q (q (q (q (w 0x2ea62cb870e91b7 0x1a7452f4bab8cae 0x2ebe1a08b9d175b 0x14c25d8c1e902d1) (w 0x166c3874bb38d76 0x195c2d4870e976b 0x2ee636e8a72976f 0x2eee29784dd0a61)) (q (w 0x2c425dec6b10a5d 0x1b40b24bbf8626 0x12e428d4bc183ce 0x2f1624688c09787) (w 0x11825e3c5a31779 0x1abc3d54bc985da 0x2f2e2108bbe8f57 0x2f3629580470a5d))) (q (q (w 0x4f45e7c48f0a59 0x10340e4846097a3 0x1ac42858bcc97a7 0x2f5e09e853497ab) (w 0x14c25ecc6350bc5 0x15cc3bb4bdb808a 0x278618989e097bb 0xcdc10580cb0f75)) (q (w 0xe1c1454bdf866a 0x123c29a4be180ca 0x2f9621d846c97c7 0x16ca5f3c1b50b6d) (w 0x70c2db4be989d6 0x1a2c34a8bcc97d7 0x2fbe0e6845e97db 0x10345f8c1c108bd)))) (q (q (q (w 0x2fd6185867497e7 0x38419185130191 0xb5423a4bf7824e 0x18d43704bf9850a) (w 0x2f3e0988bce8dc3 0x11725fdc30908ed 0x13643874bfd881e 0x8042df4bff89ae)) (q (w 0xc4c20783509803 0x30162888bcc9807 0x20e27e80830161 0x117a27ec2630c51) (w 0x195c3394c0783aa 0x255e07989569813 0x14aa605c5750b6d 0x129429f8c0d892a))) (q (q (w 0x19c2607cbc30ace 0x100c1b24c1197fe 0x3056288852e9827 0xd925b8c12f16e1) (w 0xb1c3274c178d7e 0x306e21c835a9833 0xd0a60ec25506c1 0xac0b54c1f81ea)) (q (w 0xfc49a402b8046 0x16ba49ac6bf007a 0x1acc4f94c218946 0x2a960dd8aa493e7) (w 0xd0a611c31f0685 0x22a612c22701c2 0x1d54125408b8b2e 0x1ae422583648497))))))))) (q (q (q (q (q (q (q (q (w 0x30a61b48340984f 0x260a615c3c708bd 0xd4a4c1c4a109e6 0x11145664c2d91a6) (w 0x2b3614c8987135a 0x290a617c30705fa 0x1aec296852f0922 0x89c190833e9487)) (q (w 0x242617989089863 0x1802619c6bd06b9 0x1aec2494c358d6a 0x182261bc6030c0a) (w 0x238a61cc6510d6a 0x8ba61dc419083e 0xfe440b4c3d805a 0x7740e487e087f3))) (q (q (w 0x1b9e0ed86e6987f 0x2d121d5c3ab0305 0x234c1a84b459256 0x6dc5cf4c418222) (w 0x1f263e483369887 0x2c3635b85111619 0x6aa490c1291241 0x38c28d43ab8756)) (q (w 0x1b444a74c458d1e 0x311e1e886f0929f 0x872320c6410bcd 0x1c843a6811b1602) (w 0x1bd2624c7610eba 0x312e1e88335054a 0x46c1a980390a4d 0x103c2b9893e989b)))) (q (q (q (w 0x161420a893e989f 0x314e21a8b0a98a3 0x117a556c0fb1559 0x314262ac3cd0376) (w 0x30c0a24c518216 0x15a429240c384a6 0x28be12b8a2e828b 0x1f324ffc59313fd)) (q (w 0x23ec2924c578f26 0x316602d815891f7 0xd0a49ac93502d9 0x7a42384c5b8d3a) (w 0x317e35a89c698bb 0x1dcc3cf4c618ca2 0x318e1c2890c8ee7 0x319632285690e1d))) (q (q (w 0x319e38986950a69 0x11d2634c6950a5d 0xe143644c6b8402 0x1b442b9870098db) (w 0x31c635a870c98df 0x31ce30284d5186d 0x2a644d584331469 0x10e449e4b7b96f6)) (q (w 0x31d60e18c0a927b 0x1b2a63bc32506b9 0x11ba63cc6b306ee 0xe1c62e4c7b876a) (w 0x15cc0ed85b698bb 0x130c33f897298fb 0x1af45174c7f9686 0x320627585ba945f))))) (q (q (q (q (w 0x16fa641c38b0d91 0x321e0ff8c8589fe 0x2ef238ec36d0e39 0xda45574bbd8a16) (w 0x29f63078a7c955f 0x2cca644c60f14ed 0xc3c3e84b338c1e 0x2f1e2858bc68fa3)) (q (w 0x2e5a645c6ad0e19 0xe046124b978d7e 0x246e36e891a984b 0x253a178c60f05e1) (w 0xd9c535494f8d52 0x19e633c8b1494d7 0x2e4258ac2f317f1 0xa744b84b918d7a))) (q (q (w 0x1814346860892e3 0x18261918c248c0b 0x1d7a564c6111591 0x1a944a8475f8a1e) (w 0x2e462248b9097f3 0x22824b8c6a712e1 0xb22612c6130c2a 0x8845784c8d8426)) (q (w 0x84c35585d895e3 0x34c57e4c8f8b86 0x2bf652b884481a7 0x323a648ca230ffd) (w 0x1a9419b4c938c1e 0x2d403d896a992b 0xce419a82bf0736 0xc4c4ba835304da)))) (q (q (q (w 0xa7c19a407b847a 0x8f4189807b04da 0x1ec008833880f7 0x12c423d407b8626) (w 0x1ec1374015802a 0x8f430886ab00f7 0x11ea64bc2130b86 0xce223dc79d0f16)) (q (w 0x14c137478b8432 0x1eb43e24c99847e 0x1f161b6890e8f5b 0x1a4452f8b7d183d) (w 0xe1407a86c90d1e 0x141c082852696fb 0x32763138c789937 0xbba5a9c6b916a5))) (q (q (w 0xe741a745d18ba2 0x26942fa4c9f8736 0x12024d2c2c1057e 0x2f0c2efc02d0bbe) (w 0x32650c0f514be 0x4440aa4ca380ca 0x1b7435c869e994b 0x15342ae84a6994f)) (q (w 0x91a045c08b0a9b 0x41429242478062 0x45418d83529953 0x2dd60788b749957) (w 0x5ba656c1111859 0x9446074caf8402 0x11ac53d82831356 0x1c0b7816b03d2)))))) (q (q (q (q (q (w 0xfb418f869100d6 0x3d4112834707d6 0x29ee1be8aad0d3a 0x225a607c90908e9) (w 0x20f2658c57b0aea 0x32c665888310ae6 0x24fa659c65f0e25 0x32d608c85850842)) (q (w 0x1d4265bc24f0505 0x3265cc3410d3a 0x5ba5f0ca7b17c2 0x2f82235c46b04f2) (w 0xdf423582270ebe 0x1d7c006446b81ea 0x242465b829897c3 0xf74191800d00ca))) (q (q (w 0x3d41a3834307d2 0x2f8265bca7b06fa 0x5ac022822714f6 0xdf407a8cb704ee) (w 0xdf407a8cb884ef 0x32e665b822714f6 0x1a3c2b4870d1961 0x14944404cbb8d2a)) (q (w 0x4c465085031976 0x5bc23281e91106 0x11ac13e816b01fe 0x3d465b82771972) (w 0x32dc1138be106fa 0x74c407427794f6 0x71c3ef427d8fc2 0xd6a13ec27d037a)))) (q (q (q (w 0x1e7a235c43706de 0xc7c61445038a6e 0xbae0eb82ea8f3f 0xd441a78035023d) (w 0x3a448e875e94f7 0xec01f852c923b 0x165409b8a4297c3 0x161447d4c298012)) (q (w 0x15fc2924ca18216 0x233c381457f8216 0x32e63cb848a996f 0x32ee2be858311c5) (w 0x13ee27d84f5094d 0x32f608581c102ad 0x19d265fc53f0b59 0x2fc2660c2e109d6))) (q (q (w 0x15944104bf1882a 0x1c843ab82489987 0x10540e4845e998b 0x331e29f85ae882b) (w 0x67e05a80b7033d 0xd8263cc61f18f1 0x1c543934cc99196 0x1d3a665c05f0e4f)) (q (w 0x259a666c21d0e42 0x1abc4564ccf8d5a 0x101424d4cd18d5a 0x16da669c45f08c6) (w 0xf7c5144cd583aa 0x335e0fc84729453 0x33661a986850be9 0x336e121841f12e9))))) (q (q (q (q (w 0x144c35f81390a5d 0x337e109833899bb 0xa12485c90b138d 0x59a670c28b0042) (w 0x2d3a671c13117c2 0x5c6664b4f8266 0x2172666c335066e 0x1bc434086d1066e)) (q (w 0x47638c811c99cb 0x1e72673c3691345 0x25ea674c5710ad6 0x33ae1ad8917049a) (w 0x33b6078836b14e1 0x3072677c92b0e25 0xda45564c1d8d7a 0xc4c088835099e3))) (q (q (w 0x1614085852499e7 0x33de01f849299eb 0x2eba67cc6170c05 0x2f5a5d7c0f516fe) (w 0x4cc1b04bd78922 0x5b405f816e99f7 0x33fe11e897499fb 0x340664881bf02b1)) (q (w 0x3032681c1bf02ad 0x1ac45ea8d058a16 0x341e11e8cac97ab 0x2e4e1ae8b9306bd) (w 0x32ba37fc6ff06a9 0x3cc0b74d0981e6 0x343635a870a9a17 0x32e2687c4830c09)))) (q (q (q (w 0x1b443764cb98e46 0xd9424189bc9a23 0xd4c34389ba937b 0x178c61e85e09a27) (w 0x34562838688987b 0x5aa68bc1150a49 0x5b268cc12701c6 0x26d41a74d1b8266)) (q (w 0x44457489ba9a3b 0x347e290835495d3 0x348615182a70bad 0x348e308823d12f1) (w 0x349611e87c112b1 0x349e20180ff06c9 0x28b202ec72700b9 0x1182393c4870236))) (q (q (w 0x1a4419f4a2d83b6 0x14c45b181669a53 0x349468f8d1c96c7 0x2f6a68fc23d081e) (w 0x12424a4bdb8092 0x34b636886ee9a57 0x290a697c0ef02d1 0x34c60f5812d148a)) (q (w 0x34ce10986ab0669 0x2c0a69ac0430929 0x1d7269bc0d7019e 0x86c2ea4d399586) (w 0xc5419a421b8bb2 0x15dc32387008bab 0x34f659987209a77 0x143c193813501cd))))))) (q (q (q (q (q (q (w 0x8fc2438a7c81cf 0x8fe1638762826b 0x34fe3ae823b131d 0x1c8a6a0c6d30dd9) (w 0x30aa6a1c105021e 0xc46894c2b83b6 0x1d4a6a2c1110066 0x100c22f4d478eb2)) (q (w 0x351e6a382489a93 0x352e20984090ec1 0x17d26a6c23506a9 0x234c3ea4d4f8cfa) (w 0x238a6a8c5750232 0x15ac24f4d538ad6 0x355e08d898e9aab 0x17d2393c2450e4d))) (q (q (w 0x5aa2fac2c30596 0x99419a4d5981e6 0x29ea6adc45d12ea 0x170c03d4a7b95aa) (w 0x7d4697407b8426 0x35760ee8bc895ab 0x357e029810f02a9 0x122c019803904e1)) (q (w 0x22e35c808a9ac3 0x358e53e84cb0c9d 0x31826b2c4cb1491 0x18bc3774d678896) (w 0xfe61f683f89ad3 0x1a226b5c03904dd 0x2d4c43f45ed8bda 0x1a226b6c85f105a)))) (q (q (q (w 0x2bac1ec4d6f8bde 0x2a426b8c29f15d7 0x35a205cc0b907de 0x1ee43024a918796) (w 0x306e1b88c1a8f73 0x1a22125c24b0eb9 0x96c303439f873e 0x10bc21a82989ad3)) (q (w 0x2d626b9c35f086b 0x5c1394b598022 0xf0c1994d758022 0x1b645844d77841a) (w 0x35e636b849e9613 0x84c189820d1191 0x1b641cd87049af7 0x19442e38c349afb))) (q (q (w 0xfcc42f4d7f8c2e 0xdc40b44d81902a 0x17561df85d49b07 0x361620384110eb9) (w 0x203a6c3c37d068d 0xcc6b54d8983d6 0xd4017826e9ad7 0x2afa6b5cd6b0a4e)) (q (w 0x20b26c5c6b90872 0xcca6c6c85f16a6 0x34326c7c20d079e 0x194467c4d918ca2) (w 0x1c3267cc6b50b8e 0x17e26c9c6b90872 0xa9413945f9847a 0x3656097800c84e7))))) (q (q (q (q (w 0x21744278d8b10a1 0x366630b85e09b2f 0x11c256dc11515b5 0xaae1be82010556) (w 0x36626cdc23d0915 0xc641cf4d998b8e 0xd9c1be87fa873f 0x7d4100881c9b3b)) (q (w 0x368609d835a9b3f 0x216a6d1c40b0ec1 0x1954526485b9b2e 0x32161018c84949b) (w 0x10ca6cbc3e90865 0x3696238847705fe 0x11b26d3c6390bc5 0x24226d4c43b1212))) (q (q (w 0xd1c1a087b70642 0xf8448447b787da 0x20a40f489151b4a 0x23cc2684dab870e) (w 0xf842198c0e89a3 0x13426d2cda507e2 0x7a448144d187da 0x11c421789089207)) (q (w 0x242455d442f88ee 0x10be21783e11502 0x2e92539ca731535 0xd044b68abb889a) (w 0x1b740478a730d22 0x2641d581b09b5b 0x68406140998252 0xa6419283b306ba)))) (q (q (q (w 0x1bd2061c6b919d6 0x1a0419a41a1878e 0x333414e845c8757 0xf0c3b04ceb866a) (w 0xeac3784daf876e 0x36ce2e185d89b63 0x32ce35a844d1965 0x20726dac6450e1d)) (q (w 0x1f7a497c92f1b12 0x1f826c4c1df03ce 0x36de6c4880f03e6 0x2c2a6dcc3bb08bd) (w 0x24c0534b0b9256 0x13e02781569b77 0x36f617b83010531 0x872621c10b1885))) (q (q (w 0x7c44154dbf8e92 0x42c0db81529b83 0x37161138ce69b87 0x110622384410531) (w 0x11bc17982ff0185 0x138c2d640c38872 0x129a6e3cabf138e 0xcd26e4c5a10b52)) (q (w 0x30726e5c3c3042e 0xc043364dcd864e 0x30726e7c61d0ca2 0x1a6c3ec4dd1863e) (w 0xb0c12447d9983a 0x37566558adb1ba7 0x21a6d4c1791b51 0x65423684bf0612)))))) (q (q (q (q (q (w 0x2192043cda90876 0x2e2c1ad44bf9b82 0x1e7c4b6824d088e 0x94c6d04aaf955e) (w 0x370617f843a9b53 0x29d262ecc5d08ee 0x375e1f883e11212 0x376612780650505)) (q (w 0xa626edc2a50669 0x11724cac441132a 0x18743ec4ddd964e 0x4ac0f581688fb3) (w 0x26bc6b984509bbf 0xa9c5894de1863e 0x26aa6f1c2cb1627 0xa2a629c31f18a6))) (q (q (w 0x23f40434cf799ee 0x180a043c3eb01ee 0x4440a940f78caa 0x379632d867091fb) (w 0x379e4b686f705ee 0x178a6f4c5691575 0xa626f5c6350c46 0x25b46188a610c7e)) (q (w 0x18fe144828d059e 0x328a530c6270d99 0x26b41a34c3180d6 0x263c67440ed81da) (w 0x18fe113863e9947 0x1c0a6f6c1d70fcd 0x12142944def8d02 0x153c2af84a69be3)))) (q (q (q (w 0x322e21f8c8a8a9f 0x37ce40983f310a1 0x1c4a6fac2c70e05 0xc466246618cc2) (w 0x1e8e3d18a9a9bef 0x18243118c310c7d 0x137c6de8cf68c13 0x30743ec83251196)) (q (w 0x104c6ee463f84aa 0x2a6e32286048fb3 0x18c2618c2cf04c1 0x13cc2534b1f963e) (w 0x36f64c78d8499ef 0x54a6eec38d14c1 0xf7c23b4df98382 0x12144b44dfb83ea))) (q (q (w 0x9144b54969890e 0x2a6e2418a9a9bfb 0x271a6d1c4051b45 0x271e35a865f089a) (w 0xfc41f0843b181d 0xa62607c1e918ba 0x13e42534c5d81ee 0x2bae1518aea89f3)) (q (w 0x1b740614dff8736 0x37e2061c36f085e 0x37042384df98216 0x37060f88dd708ee) (w 0x124a6bdc2111af5 0x84c2eb4dd78086 0x138c55f4e018b86 0x265a55fc6dd0e16))))) (q (q (q (q (w 0x76462c499783b2 0xdfc1f68ad29c07 0xd744c88b929c0b 0x363e6c787ce9323) (w 0x2c6e37c8b1b08dd 0x317a703c76918c1 0x2a041f884330cbe 0x2bc657884348cbf)) (q (w 0x12fe088810b097d 0x363a62fc36f08dd 0x1b8439f4e098576 0x373e31d8dce9c17) (w 0x2852706c4450531 0x1af46644a1585fa 0xfec32c8b449993 0x184413443e787ce))) (q (q (w 0x383e32d866a84d3 0x178a331c6631689 0x1a3452c8c3d0562 0x384631086350d16) (w 0x198a54dc2351535 0x111447746638c76 0x384e22081b091df 0x1b225c2c6171709)) (q (w 0x385e3598e1586f2 0x5b270cc4ed0b75 0xcd270dc3790256 0x14c0ab4e1d9af6) (w 0x38861d183fc9c3f 0x12ea711c20d0669 0xc7c67844bb804e 0x33b618f8cec99e3)))) (q (q (q (w 0x323a6e8c3691ba1 0x1a846884c8f8c22 0x1ede1bd87b69a23 0x12ba268c37b09a1) (w 0xa8431944af8d7a 0x311e3548c468c67 0x1e2a2bfc5050afd 0x1ae4677478b8d56)) (q (w 0x26a635d89a899df 0x314a6e5c6ab1b95 0x1aa458e4c5386f6 0x68635481a0963b) (w 0x10ba607c387181d 0xe04304442f86de 0x312e3548c4a8c13 0x262698c5951a61))) (q (q (w 0xdec04340998016 0x389635086f0810f 0x2e24d2c2431349 0xc6ea40b9887e) (w 0x38063088e009bab 0x24f231fc61d0c7d 0xda4557493d86de 0x2662528098955f)) (q (w 0x3802043c1e3010d 0xdb449b4e018d56 0x38a622287829c4f 0x37aa715c65b0ce5) (w 0x100c67f4deb844e 0x110453689949c5b 0x29b662b864c932b 0x1b744e38e2918c1)))))))) (q (q (q (q (q (q (q (w 0x5f60be83b2938f 0x6b262bc1cd02a5 0x84419c4e2f82f6 0x38ce1b88b489c63) (w 0x29cc4b689fb1b91 0x1ab436e882f1772 0x113433049fb811e 0x183c42546618b52)) (q (w 0x1c1a424cc251092 0x15cc4b98d1d1536 0x30f25dcc40f14e7 0x30962e38b850562) (w 0x30f66308dcf1255 0x373e453860f1159 0x19141b284030e0d 0x3fc30386050d36))) (q (q (w 0x1af44b985250906 0x271c4154e358ae6 0x38e630788869c6f 0x1b144044e3b910a) (w 0x38fe2b2881c9c7b 0x352a720c3170671 0x390451687211aee 0x54a6bbc05900a6)) (q (w 0x143c4f64e43820a 0x39166a5845e93db 0x2cea723c7ab1111 0x15842534e49878a) (w 0x35b2726c5511c97 0x27d26b6c5690ae6 0x15a42a885610e62 0x27d635e8c7d0b6e)))) (q (q (q (w 0x9ae231826b0665 0x9ac1e285651029 0x9ae4fa884f02b2 0x16dc426856916a5) (w 0x21046fc882718fa 0x35b42db426b84d6 0x22324fac1530216 0x16dc2b485731b16)) (q (w 0x42c0a949f593ea 0x27d613589f49adb 0xed46c08e091501 0x380c6af87e31496) (w 0x210442783930d4a 0x35b44fa882b10be 0x9ae72386c104d6 0x29324fac5651365))) (q (q (w 0xc3c2398a8104ae 0x6c21b86eb0732 0x7640e181b513ea 0x360452549f5839e) (w 0x217c1c9882b0fc6 0x70c0ec81cf13ea 0x391c360826b03b6 0x1f8e04a84a684d7)) (q (w 0x27924fac3b70935 0x279622f83370806 0xd92525cc7f0b75 0x27045d34a4d8622) (w 0x95c5264c7f8dba 0xfc45408337086a 0x1ffa526c6bd076a 0x1564441426b84d6))))) (q (q (q (q (w 0x32e2135c26b1b17 0x2540d84e098992 0x10b2727c5991c8f 0xb4414c442d8522) (w 0x21ac30f89849ca3 0x187c63c88888c3f 0xacc142461f84d6 0x1a5c23384350df2)) (q (w 0x9541b78c1d06b6 0x31f44124467885e 0xf144c2c565103a 0x15cc2db4c1d987a) (w 0x215463e885c98f3 0x315c693845e9ca7 0xcdc1888985039a 0x1af472986a5183a))) (q (q (w 0x16da4c2cc3d04aa 0x21fc2b985651366 0x261661e898510ea 0x191430288cb1379) (w 0x19fc45e87010806 0x26f635e85731c6a 0x156413589850c3d 0xee41e48760930b)) (q (w 0x141436b853c983b 0xf3c3b0453d8afa 0x29342334d27877a 0x6d4352815301fe) (w 0x35b44144467885e 0x6d41b78dc108ce 0x197c0614a4d885e 0x21544de885c8187)))) (q (q (q (w 0x30c526825508ce 0x9ac28e89850c3a 0x15846e440c38c3e 0x1ffc061886084d7) (w 0x119e18a83368187 0x100c305869b1865 0x23ec45e84830c8a 0x187e35e85250a52)) (q (w 0x32dc3228d0f15d1 0x21560888d4d0222 0x351a4c2c5071989 0xb0c6a282a30736) (w 0x33cc1a98ca517f2 0x293608883130592 0x26246168a9b11f5 0xb245b08a4c9537))) (q (q (w 0x329442981110626 0x2612061c0c30bd6 0x31046168525083e 0xa7423149858222) (w 0x22225b0c3c30666 0x44454d40c38186 0x1eac0614a9b8ae6 0x337e3558cde8187)) (q (w 0x2ee2687c3e10e7d 0x30c3ff4bb98c3a 0x15cc45e8a728187 0x353601c852894e7) (w 0x129a6b6c11b06a6 0x9544de4dc188fa 0x38d60ed845e937b 0x30c729c0d51675)))))) (q (q (q (q (q (w 0x43c70f40c390a6 0x205a72ac0d31c3f 0x4446274e578aca 0x31261068c489cb3) (w 0x35344c24e5b8426 0x126a4c2c111185a 0x3536231845f0812 0x272272dc3131cb5)) (q (w 0x159441249c98222 0x397e2d48cce9cbb 0x128e25084a30b59 0x398636e826b174d) (w 0x15f4731c5050a49 0x399e06187fe9ccb 0x39a638a873701b5 0x25d268bc5071a2d))) (q (q (w 0x148a735c41f046e 0x4946e64a419482 0x3443904dcd86ea 0x22f452087069cdb) (w 0x39be65a882c9483 0x16262c281190b11 0xf6a580c11b1601 0x39c626583db8ec6)) (q (w 0x349c06880d90e41 0x39ce1898d329a4f 0x1ae41b884390cc9 0x2df65be86cc9ceb) (w 0x2d2a73bc0d90f15 0x30b25a5c333062e 0x35447e4e79847a 0x197e32f8e069cf7)))) (q (q (q (w 0x2e82703c4d70ce1 0x54a73ec3491392 0x207c31582f10662 0x1b741da8a5911fe) (w 0x393432b866c9cff 0x2c0a740c6350c46 0xcd42fa8417042e 0x207c30785c31882)) (q (w 0x54c06b80cf1d02 0x203c2ba81c31cfe 0x159418986a51cfa 0x39fe18583491392) (w 0x2082741c41d1a8d 0x2042742c8371886 0x15947428e7d1cfe 0x8f405e880e9cff))) (q (q (w 0x39fc74283131cfa 0xd4a73ec7ff0aca 0x3a161898e7f847a 0x1c3a743c6571399) (w 0x39f421f8e871b92 0x376404f4e7d8ac2 0xb7c105870f09ca 0xed454083350cb2)) (q (w 0x235c11a840308de 0xc2c08c8313185a 0x27e1c38da503fa 0x2cd647f8b3508dd) (w 0x37663398bff0a01 0x211204fc6a5013d 0x27c08c8c2d047a 0x2282743c82f0aea))))) (q (q (q (q (w 0xed46938a5919be 0xcd406c8c489d13 0x105c7448d3317f2 0x235c5808d17046e) (w 0x15d404f884b185a 0x1b747438711106e 0x31261a483130d4a 0x46404f8e791021)) (q (w 0x3124410880f0aea 0x2edc726409f8aca 0x27c743c43f1893 0x205204fc8711cfa) (w 0xcdc35c87fb01aa 0x205273ec3b51216 0x27243fd4e899886 0x196473e8b4511a6))) (q (q (w 0x39f61f88a810866 0x371c35c8e890ff5 0x23fc2a8863b0866 0x1594352851d1cfa) (w 0x371a73ec5b10aea 0x20ac35c8e898aa2 0x16c428e8e7d0856 0x2e3c2da4e7d8df6)) (q (w 0x30442d645b58dee 0x196438785510dee 0x2cd42328a810b5b 0x119618583871b4a) (w 0x2a0439f86590b69 0x84c17845b587c2 0x296447f88670c56 0x6f423288410b6a)))) (q (q (q (w 0x39d441588150aea 0x1b742d8851d1cfa 0x10e474445b58aca 0x14742da88690d72) (w 0x21c4743809f0b62 0x27c32f8870813f 0x2e3e0888ba08b6b 0x30926d2c1e91c65)) (q (w 0x39e2612c6350c2e 0x266c4944e758232 0x73c73d886f06de 0x2a04412843b01aa) (w 0x317a73cc3f307e2 0x73c73d886f0856 0x203473c8565104a 0x317e0cb8c0f0616))) (q (q (w 0x54c06a810f1b1d 0x1fc26c7c6a501aa 0x39ec701842b0e36 0x73c215c19701aa) (w 0x29f470588a69cf3 0xd4c201852108e6 0x21bc189823d19fe 0x10ac40681e91b4a)) (q (w 0x2cd2215c84d115a 0x44474245218616 0xaec0e78d8e966b 0xed41f98a81104a) (w 0xd1410582f09cfb 0x1a44427886910ce 0xa6421985ac90cf 0x16b61f883e10e7e))))))) (q (q (q (q (q (q (w 0x2ac06584bb0a35 0x19cc103828102a6 0xc2c29087ff08e6 0x139473a883f08ca) (w 0x6f432b8bff0e1e 0x20a440984a70232 0x371c34785610aca 0x154447f863b0866)) (q (w 0x119628e85b10b5a 0x209c1a281c316cd 0x27241788d070416 0xdf43ff88850692) (w 0x1a4423284d115a6 0x1b7452c84331b8e 0x23fc31d862b0aa2 0x119628e85b10b5a))) (q (q (w 0x14a468b8aef1971 0xdf440389c302a6 0x212c4248dc715a6 0x23cc0de86a30982) (w 0x1c4445084a709a2 0x119442c88371042 0x296432f85610aca 0x23fc31585510dba)) (q (w 0xd2428e85b10b5a 0x1c3c3228ac888cb 0x20d426888f3104e 0x15a42ba8829106e) (w 0x16b452c865f08ca 0x119636e851d0b62 0x6f46ce89c902a5 0x20542688ad30196)))) (q (q (q (w 0x1ae442788671056 0x18ac36e8a590cbe 0x10cc6e344bb91fe 0x154431d84650976) (w 0x16c428e85ad11fe 0xdec23744658aca 0x4444cb44bb8616 0xdec110833e8a43)) (q (w 0x146628c85e68b5b 0x1a5c2d647118456 0xdec25d8b1b0876 0x2eda41fc3ed0616) (w 0x11163c184a7088a 0x114a433c23d1389 0x2972479c293052a 0x27160f4837d01ea))) (q (q (w 0x242e1f884331215 0x20ba3b4c6ad0ed2 0x354441b486790ce 0x19c2569c87914bb) (w 0x2112577c63b055a 0x189c5698b1b99fe 0xb4433988610c36 0xff41f38403089e)) (q (w 0x1ab455f83a315de 0x393432b8ccf09ae 0x217c1e2881487cf 0x2b4e26b8aee957f) (w 0x1fda576c31b15d9 0x113a3fbc811171e 0x397a577c293052a 0x15842a884a70cae))))) (q (q (q (q (w 0x334448c8836999f 0x2e565ca86f899a3 0x2114683ce731109 0xe2c5ca83b510c2) (w 0x2c6c6684d9d8d16 0x1eac6ce840310c2 0xe2c64186cd1c2e 0x1be433484769637)) (q (w 0x2a0404b81a88cd3 0x60c46f800d0876 0x311433483f107c2 0x2c6c0f48a890902) (w 0x38442a885650ac2 0xe2c64186cd0d16 0x20bc62188188307 0x1b12334c5650ffe))) (q (q (w 0x19a2544c6211c22 0x15c4c746698306 0xa8420c875d1682 0x9bc6558b011cd6) (w 0x348c3088e0112ea 0x15e1098313047a 0x201c30d86af1c79 0x1b04406880500ae)) (q (w 0x35466f46af88aa 0x2e8440f48059032 0x1fdc3578111100a 0x243a357c5650626) (w 0x20163fd87f786e6 0xcca487c6b310c1 0x264258dc0d5076a 0x10dc3638b950d2e)))) (q (q (q (w 0x17ac58d886106e6 0x211448788190426 0x1b1e3578805110a 0x21841b98a47110d) (w 0x19a42b286af0d8e 0x34ca0c1ca890306 0x19a61898e01146e 0x2df2357c0d502b1)) (q (w 0xdfc53f46c7870a 0x35444fd48058d5a 0x2b12402c80510e2 0x389c430490f8c42) (w 0x28447024805900a 0x21c41f6837f0d92 0xb245808d2693f7 0x19c2508c3131cd6))) (q (q (w 0x1cfc6f24a3789c6 0x259a544c3e11502 0x195c35c8b4515a6 0x2c6e2c68ba695a7) (w 0x2aea45fc0f5117d 0x10fc5db4b7d8b52 0x31163aa87cc972b 0x3f2668c23d13c5)) (q (w 0x7343574d9d817e 0x242c1b78b188d5f 0x1ea58cc6b90616 0x197c443407b847a) (w 0xed45a58d329b8f 0x2d2e258862b11fe 0x84c09a8c8f0bae 0x371c44286a50b86)))))) (q (q (q (q (q (w 0x371e32f8afd108a 0x220c232ce8708c9 0x37964388dc79b8e 0x38165db8b7d1c19) (w 0xbc2632c40318c9 0x84c09a8c931696 0x330a09ac885108a 0x2d2e4258d33078a)) (q (w 0x209c69983c50035 0x1b745a58ba704d6 0x20d46e48ba684d7 0xc4c3ea826b1142) (w 0x23fa135c5610dba 0x143431584a715a6 0xc443428ca70bae 0x212c5a588690426))) (q (q (w 0x1a942b085c915fa 0x209c0e48c7e9097 0x2d1455f4847908e 0xed447f863b0aca) (w 0x126c6b58720957f 0x1a1c18a83170032 0x84c69987bd0666 0x359c42347bd8c2a)) (q (w 0x2afc22e87bd1082 0x212c63086510806 0x379409a826b1b8e 0x15940ea881e84d7) (w 0x9ac44c88a118fe 0x38a209acde5026a 0x1914135c70f1576 0x211456488531b92)))) (q (q (q (w 0x35442b086dd105e 0x2aec2a884449083 0x158436e88591b92 0x21044178e61088b) (w 0x16da420c8851aa2 0x212e2ba88478392 0x37241354abb905e 0x110c0be426b8dba)) (q (w 0x25b42538861064a 0x9ac32c86570f06 0x2aec429817d8dba 0x4d444188410ac2) (w 0x1ec42241359bca 0x35d2135c6a50c1e 0x35f468b8e691ae2 0x2c042b98e6b1422))) (q (q (w 0x3234699888d0626 0x52442286150426 0xcac37588871cce 0x9ae1358d8b0626) (w 0x20bc2b289fd1031 0x39e2420c51d1962 0x159440688251cfa 0x284643f886f1b4a)) (q (w 0x16ec18e8e03168d 0x20640e780d515c6 0x21c46d285650ffe 0x170c508857310c2) (w 0x84c17884b10c1e 0x210642088451926 0x21c47338be71c65 0x32c4195888710c2))))) (q (q (q (q (w 0x399a55fc8410a3a 0x221c43088711b4a 0x220c55f88410656 0x9ae442813504d6) (w 0x7541e287bd1545 0x220c13588451676 0x2f9c157426b910a 0xbf400e42af86fa)) (q (w 0x26e43ff47bd8526 0x21c42b282af1032 0x9ac446857310a6 0x334a135c883026a) (w 0xb8c23042af983a 0xabe29c82ae9083 0x15942b98cd51031 0x9ac09a8539911a))) (q (q (w 0x119443841359106 0x46449f426b8656 0x2d4c40a4abf8842 0x393441285a9104a) (w 0x2df47144b458aca 0x122a5a5c6dd176e 0x17c416384cb14da 0x1c1c4da834f12e6)) (q (w 0x313c207811b117a 0x104c4204a6d8ae6 0x1b745d3809e9083 0x10ac4124b7d8ad2) (w 0x2a2470586750c2e 0x2df443f84a71962 0x15442b286350a3a 0x3a1c414442b8ac2)))) (q (q (q (w 0x13ac215885110ba 0x10ae2db85bd0aea 0x18d447f8c25013d 0x11cc71688ac97cf) (w 0x19c45088a890e62 0x1fc45b6883d09ee 0x209425381d3037a 0x159431a8be710fe)) (q (w 0x10ac0da85610aa2 0x2144232885c8857 0x9ac446442b8856 0x106470e442b8856) (w 0x1cc61898b011a2e 0x35ea508c3ed10a5 0x1cc419a8b011652 0x3932398c3131a2e))) (q (q (w 0x382c3384b299512 0x296436787010c8a 0x15cc594c6351652 0x2b415a801c96db) (w 0xad61d381a8803b 0x7418383fd1c42 0xed4398885f0256 0x2943804be78656)) (q (w 0x296437086cf0532 0x2543de8be7014b 0x6f43fe87e5105a 0x205c25389b303a6) (w 0x15cc31a86a516da 0x6d42b085510aca 0x1a5c38882989367 0x25b452c86e10d26)))))))))) (q (q (q (q (q (q (w 0x1f9441680950f7a 0x205c25381d3037a 0x13ac4d98b2910a2 0x15842db85b3036a) (w 0x15cc31a85650aa2 0x10ae09a88450856 0x209c0ea8d49176d 0x15944268e4d1022)) (q (w 0x363c0f3880c8e23 0x209441e87f1003a 0x19c4253865709ce 0xb8417182ed09d6) (w 0xed442584630b7a 0x2d147168bb68fcb 0x2094726880f1042 0x7543f248278aca))) (q (q (w 0xed46128711104e 0x15842a885650c6a 0x2232388c84b0656 0x18d438887e591fe) (w 0x388409582b48e23 0x1cc4183881507fa 0x29419583b5003a 0x1fcc1cc80950f7a)) (q (w 0x7744088e4d101e 0x16dc27581b503aa 0x1c442b98c7d0b66 0x18d437586a51096) (w 0x2962b0856508aa 0x117c17084031821 0x2174253865708c6 0x25b215ac3b50c6a)))) (q (q (q (w 0x263433843fd8cb6 0x129c1fe846305c2 0x15842a88635056a 0x203a15ac0a5076a) (w 0x20944098e4d1696 0xff62b281c903aa 0x18d41fe82b50fc9 0xbf400e42b5814a)) (q (w 0xe644b6809b09ee 0x7744098e4d101e 0x31e40da81c903aa 0x26e2b085650dd6) (w 0x25411587bd0531 0x203c1cc851909ee 0x7540ee88131c9a 0x1a5c63c81b50392))) (q (q (w 0x26c52c86e10d26 0x15942b080a5056a 0x4d431a86eb0856 0xfe46f9409b9106) (w 0x4d668b8e68814b 0x6f43ff89c51079 0x21742b28825039e 0xdc423a42b590fe)) (q (w 0x10d417c82fd83fa 0x70c13e8d810fe6 0xfc41f98197037a 0x4ac54542f99502) (w 0x10ae5d688be87f3 0x2eba28cc23d19b1 0x16456346e186fa 0x1cc602c89d48e23))))) (q (q (q (q (w 0x1ef23f2c4f7094d 0x15cc52547bd8126 0x1c04165864c9023 0x1c0633f88bd0c9b) (w 0x22b204dc5b10135 0x20da413c455013e 0x115404f484d981e 0x22324c6c88d013f)) (q (w 0x6f441e49b388ca 0x209462f85b7138b 0x252c4d9898d0cbe 0x26ce04d83870616) (w 0x26cc55f8c0f105d 0x27144124a4b8136 0x4740de8e68938b 0x148c05a8017006e))) (q (q (w 0x22f449f8337066a 0x11d41da8403136a 0x26cc2db81b508ee 0x9dc42b83870292) (w 0x26c1858a4b0b62 0x26c2d8827710a6 0x215e2118706823b 0xbe4607842f1055)) (q (w 0x9f217cc1b508aa 0xe1c60782f917f6 0x16d443f42f9836a 0x24fe1358850885f) (w 0x10bc4d9c1d51675 0x24fa545c5b7023a 0x16dc545888d07fa 0x29b443843fd823a)))) (q (q (q (w 0x2f021fec3fd023a 0x4ac3f3881901de 0x774417886106ea 0x21c449fc1c903aa) (w 0x47404d83fd0b6e 0xdd40958bc0823b 0xff643087e7105e 0x2a2e1e280d917f1)) (q (w 0xbe6185894b05f1 0x188c31a8bf510e1 0x75408e809b17d2 0xc34740494b8b6e) (w 0x774536888d0732 0x26c3758a4b10e2 0x47608e894b0b6e 0x20bc1fe878712a9))) (q (q (w 0x6f40e9886110e2 0x4742db893f1676 0x1364726411d8136 0x21c21cccbf50cda) (w 0x355a1fec85304ee 0x36ac42e4115822a 0x15cc217427784ee 0x16f46608462927f)) (q (w 0x18d436e8a59076a 0x292e20287589297 0x15a45d3809f1b19 0x182a563c6dd0aea) (w 0x26342174b298d26 0x472217c6dd174e 0x3d46d64b6d96fa 0x9dc33d8851105a)))))) (q (q (q (w 0x26c13185b116da 0x4742ba85730ad2 0x4742ba882e84ef 0x100c5db84a68cf7) (w 0x1544724856108be 0x9dc4d9867b04ee 0xcec1c08dac84ef 0x15a404d882f10a6)) (q (w 0x223413b811d0aea 0x6a08ec11d0ae6 0x1c8a13bc7f5039e 0x33a233dc0d7019e) (w 0x1ca402f85b70fde 0x44066898f0e32 0x1edc2b288128e53 0x32c6a287291cae))) (q (q (w 0x444131815302ae 0x11cc18487de8f6f 0x9dc72b843f0aca 0x73c0e181d9014a) (w 0x16d43ff87b7036a 0x25aa052c11d0136 0x102c202829d0e4e 0x117c19a880701a2)) (w 0x2a2c1e28e7b17f2 0xc4c35281d51546 0x4ef 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8412530502476195242009),(2,220453289377796),(10,178128199131145),(13,139098824359964),(14,515044718533180521813973803150),(20,846777897163571333),(21,887310291930628229),(39,144128933447737351),(43,314467903544975817770600407081),(46,885524789128048197636),(60,9298167939327006572692),(61,35062686155517868301000745),(65,7563957791726800871560),(67,7121258456903845126292),(68,571992890830938144),(69,140204712927415),(71,140204712566957),(76,67103020661321796974485639),(77,1139503072822435927),(79,631425893080006100655293521973),(80,113260906135695),(82,77078355597922793985409079),(84,7674552683927042113669),(92,9408947485158948462749),(94,247725469846462489),(97,9335092931777203462169),(105,1823973793681547270),(114,968373436358566035),(115,100615985537171),(118,6789217066326187810969),(123,9076843046387410395302),(138,1787976884513071108),(142,1139494826485227607),(144,102266461061265),(154,232759023551496071958751133700),(162,122601385639958),(166,4021840617514677665836),(167,468430992873758767),(190,9408979000459930099766),(193,5152358512250156215065117209583669),(198,7637744768021773295756),(207,3468267126628559265811),(208,68726725025845),(217,4503234732205480656826965045690510),(269,5922750837791199965689772211765252),(284,31131979875570177766735876),(287,1842033274382549031),(291,10846928735012546469897),(293,30829748465705265861550086),(308,4280131070491999150116),(309,77078355868151966438449216),(313,4021858608821228085256),(315,38218388104689011557321099054439374877),(318,711654512695975969),(328,220455974060076),(331,1135011022027219100),(341,77077322904563873509220500),(343,14905261975772418277405),(346,76776124165537133284982817),(348,76471494859125663271723153),(354,30239925592079),(356,544965795038658580),(361,9408965512751396298927),(370,1040449725315408017),(373,292766964148019217),(376,544994935452770340),(380,626455997338361836537926565921),(382,7121298996998213673105),(398,3837386691975785865248),(409,32988905898004),(413,10268876852),(421,563013729458167840),(429,855785096552431766),(433,1148524020133961878),(460,9335115478365394829481),(463,4280086022948169146423),(469,554006529867948068),(471,1108009767241474203),(472,572025877991792671),(491,4021840617514879008812),(493,4095636594410358423596),(495,106115557081245),(499,42374274431826092298566982464227172405),(508,7121271975399778410649),(510,1008899235531718708),(522,572010483352567839),(531,572025876515348512),(533,882811642454646937),(534,38083487868852574695555102),(535,5172640913691086473633029102764085),(537,140200686117036),(538,106115691372716),(541,106115691282591),(544,105015642783903),(546,9408979014752104398900),(552,628947895979257966596365402260),(562,77078355922195161966895156),(563,522450546083667988),(565,7121267464103569645718),(573,405366852517666820),(589,1819489987478298665),(591,224306412503116),(593,1008928926440464542),(597,571992890025566240),(599,1044962122311065775),(603,130857454641328),(605,869299194305093801),(607,58337386136381010359820311),(614,38387453479846891496267846),(616,1148557006153883817),(617,7121289991448763277457),(636,123709689569486),(637,123709689569425),(638,1117020816129425449),(641,1801492083522560018),(644,1148539963723669685),(652,4058752127205888040982),(656,3579060193706555678737),(662,122060220711062),(665,4279914870218672021529),(668,1144053400083292225),(669,9408947493957323702462),(670,69825095983130),(675,5152286701149998147341654684778638),(678,16980385998),(679,15101182109),(703,50033617788953),(708,572004985794387999),(711,123710025072799),(725,9076816018191502762162),(726,7121289988699581685929),(730,77078355597922793985409077),(736,122060220588191),(738,216060880781411),(743,247725470584791078),(744,121332028120386467543837097988),(745,1148553159809441964),(746,563013729055580196),(749,1148553160883183793),(751,128106796458149),(758,36876517642827479434805287),(761,468430992672694351),(762,468430992672546863),(764,4058752127206894788649),(765,131407277514886),(766,631424986496493030499767738546),(770,1071984270166769830),(772,1139536611954204825),(783,571983915489803958286568579094),(793,4575283464424686755886),(798,8781695134059420057773),(799,8523359633541422194838),(800,8449626711987856973988),(805,106115154485405),(806,110621398517228527652814911),(815,140204712976577),(816,9408965512752537133215),(817,1148557009107099831),(818,9408979023550479843512),(820,76473781926588440723759145),(828,8389287996),(829,1842001386330562566),(855,292763114783580168),(867,136901345738905),(877,14905536733288342437946),(879,34088820334614),(880,869298094323531929),(883,711652310518341665),(895,4685972946511357853718),(896,13503588675189469765710),(903,140203706269886),(904,184665178854596613),(906,213856219611140),(907,571987391796207641),(908,216055242866692),(909,869299194304913553),(910,1121500773102297223),(911,213858904293420),(912,222652312633348),(913,224851335888900),(914,7748447747163028619411),(916,1967609145211486605675859479175174),(917,3252489),(918,1837515932202229766),(919,122060219670551),(920,238713322386694149),(921,179774043832364),(922,3318031),(924,3252501),(925,1918587496001439842308),(926,3318037),(927,12953534641),(928,3252503),(931,15302434948),(933,3219749),(934,3252517),(936,125358419640452),(938,3252519),(940,216057927548972),(941,14646976032994075500562),(942,217707194990636),(943,15302303891),(944,222105241501740),(945,224854020571180),(948,1148557009912078527),(949,1148545463832150192),(950,68727261896763),(951,139646366285884),(952,463904850170945558),(953,3320801288470640820242),(955,572025878461554743),(956,9408708775685859303581),(957,9372080983420290474079),(958,137997232881726),(961,1139548157161939118),(962,3350847),(963,869295344739147911),(964,609133602644441514852582883474),(965,454892702778163205),(966,3318085),(968,119860861976724),(969,3252551),(970,3318087),(972,222657145061452),(973,1824007332880343058),(974,217709342736460),(975,846777347407683732),(976,77078097870501145153880262),(977,1148553159809269919),(978,1783495277937418316),(979,9408807852679108116639),(980,122609975935006),(981,2040039),(982,2990417),(983,869295895300268177),(984,292760367212527647),(985,4280131071041889673284),(986,8523251547150365327510),(988,70126220825214540153864254),(989,69218235035286125534937148),(990,62871669679760696973426833),(991,1134992872366907445),(992,468430990793400358),(993,125352446599209),(994,16711606453),(996,287220224957064504800886964228),(999,287220224957064504802296365062),(1000,1148524020469325969),(1002,391848905400533023),(1003,8560329705973257527462),(1004,572024227247915055),(1005,1071984270032773325),(1009,981896879624298639),(1010,119860794851473),(1015,53331481591825),(1019,16711688375),(1026,9408979025198941216855),(1032,572010484829118496),(1043,5132019140477263813089177174204469),(1055,1139516820744904863),(1056,571992889958408224),(1057,833250047998476328),(1059,53332622712863),(1060,1035953269896061033),(1061,53332152950815),(1062,76473044462186848777453598),(1066,70126220505415531538866201),(1067,572017632124198943),(1069,67102024384000181699788852),(1075,5829635045886955806761),(1113,292766964819157021),(1114,463924093772251215),(1115,689131017068421254),(1116,69827377741886),(1117,572025878461472799),(1118,69825297276990),(1119,869298094323679385),(1120,1148536116574019782),(1121,3837386676579804168214),(1122,572025878662799391),(1123,7121298997547969544253),(1124,21103522817663573781386730943262277636),(1125,1071984270166614182),(1126,140203706269907),(1127,67624126308374),(1128,572008833413799961),(1129,51682885394454),(1130,34088551882774),(1131,391847256133115935),(1132,1148539965200285846),(1133,140202162249881),(1134,69827377922108),(1135,87421443301508),(1136,8301863582922177691784),(1137,3320765255823988736044),(1138,7121271962204766388360),(1139,495453140528439366),(1140,16711614590),(1141,3800308532600386084889),(1142,455608181404255965171851526174),(1143,140200551743647),(1144,9408668240539762811030),(1145,1144019320927789214),(1146,833201119059836952),(1147,7932955736791659724950),(1148,9076811512392851906713),(1149,572017632124526614),(1150,391843406298685460),(1151,140204713017532),(1152,1130504673687797908),(1153,869283249036443676),(1154,84122639171612),(1155,1112492474403037332),(1156,106115355779241),(1157,1148557009710751933),(1158,16711868600),(1159,17114800357),(1160,103366442524819),(1161,99515802632324),(1162,9408708773486836048025),(1163,9408668240540568223894),(1164,572004985123282975),(1165,77078282130749907755303060),(1166,101167217844371),(1167,1148557009106755767),(1168,5866771764703707332743),(1169,14631420061),(1170,1687709),(1171,105015844151461),(1172,7010591510958125162646),(1173,140200551833772),(1174,725165861937872960),(1175,725163659088871452),(1176,1013428126947205270),(1177,69825498669118),(1178,64986552030352146263359623),(1179,17114800312),(1180,9371806280889343991966),(1181,9076798001593969074199),(1182,1148524020133863584),(1183,626455692782292888533550497845),(1184,118207768879236),(1185,869294244422164616),(1186,689133764974657566),(1187,7932928714643804045462),(1188,100615582834820),(1189,77078356097894921062064160),(1190,4279937388216808874004),(1191,69827377405981),(1192,522450545815232532),(1193,10000318516),(1194,10268876934),(1195,125908175495301),(1196,571992890495352870),(1197,563017031415767069),(1198,137997098844220),(1199,86321931657350),(1200,6789122481387425824901),(1201,4095636601008770613294),(1202,571992890025443359),(1203,1148557009711120606),(1204,31133160660864922755940356),(1205,2140029502323630850052),(1206,139100905971886),(1207,522450545815232548),(1208,563007134804353069),(1209,572010484829143110),(1210,34088551882790),(1211,9408978992213794414773),(1212,3837377660034230853670),(1213,100617327853740),(1214,571992890495377446),(1215,869295895434494109),(1216,130857454665901),(1217,9408974512256620175567),(1218,314467601055266492132563820548),(1219,140204578291884),(1220,4685909891719534927897),(1221,869295894964723869),(1222,626467180234040992808401821749),(1223,218254266122244),(1224,4990042273254063605149242020479144),(1225,9298230997419579277484),(1226,549700692145356836058130727057),(1227,436871705521209361),(1228,9076816018191838306482),(1229,83015275585556),(1230,563017031415865413),(1231,74355948497810652302508182),(1232,571992890830749727),(1233,846777897297813668),(1234,468430989786751023),(1235,127004800630824),(1236,70126220933327874010955926),(1237,106115557138606),(1238,103915996954781),(1239,828761849185280148),(1240,71333560125763489279221905),(1241,139094731005985),(1242,69825297104947),(1243,869295895299211280),(1244,53332622417945),(1245,391858252256043033),(1246,70126220757662195010773079),(1247,9408947493956786569375),(1248,14966071328),(1249,247720521641435143),(1250,9371657643955940237345),(1251,1148557008704020639),(1252,819741999438700567),(1253,30240126844950),(1254,16980230348),(1255,391851654179504150),(1256,1044961022799282309),(1257,136904768413877),(1258,238708374114467845),(1259,58337681405931764137058461),(1260,117661570228391),(1261,62870636653085369849487502),(1262,68727261855795),(1263,563013729122689044),(1264,562982942461566996),(1265,391851654179504153),(1266,40877493286884628375772194670289092628),(1267,7674624745369370738828),(1268,139644487065687),(1269,1126035161940942995),(1270,6567757048903082606739),(1271,9408947493956987871391),(1272,6789122479188067024919),(1273,136904768413849),(1274,14905261979071758606377),(1275,136904768299161),(1276,292764215905927199),(1277,1139547607070474304),(1278,53332622434333),(1279,1148553160010948758),(1280,292766963879641105),(1281,7084252354570109820981),(1282,67626274054214),(1283,623979815286658158755778363540),(1284,14430011540),(1285,562985690770677785),(1286,4058752127208035762198),(1287,7121298997548305088657),(1288,139101174472756),(1289,9408708775686396182673),(1290,7674633752569565028488),(1291,1144019871287582878),(1292,963857191877664901),(1293,9076811512392852299974),(1294,1108009218089869510),(1295,118210789040275),(1296,118209782145156),(1297,79167588868105),(1298,127008492937366),(1299,563009334029361188),(1300,8301904129064263073949),(1301,38387490413869084560539692),(1302,436884902143983641),(1303,8781695141208258961583),(1304,6789217068524942598277),(1305,572025877991710751),(1306,869299194036609184),(1307,1062972121566273712),(1308,869298094524858527),(1309,123709957988512),(1310,1013428127618302111),(1311,123709488226464),(1312,609136323133165828765366542398),(1313,1040453574142902404),(1314,828750302635278469),(1315,16711999672),(1316,69827377872990),(1317,14499433610549794291756),(1318,299612320325443395514253123604),(1319,869298094525046944),(1320,69827377963068),(1321,75564874335441879278280861),(1322,9408708773487305965734),(1323,126451958226985),(1324,139105000005820),(1325,9076843046387410083975),(1326,69519064258388963908657207),(1327,115461875736729),(1328,16711614633),(1329,1022418282630906004),(1330,118210654806169),(1331,106115557138609),(1332,8523224525002509566087),(1333,106115154485408),(1334,572010484829003831),(1335,9298023808193663434908),(1336,8449437547608159715461),(1337,70126220505421030774784055),(1338,8301904129064263057567),(1339,495453140528439334),(1340,1148541614467727510),(1341,1744440747103489872843257378029572),(1342,544992186539229222),(1343,9408979023550479794357),(1344,139101174472878),(1345,1148553160883159219),(1346,9076870068535266418886),(1347,115458654150789),(1348,9335115465172194959549),(1350,69827377872958),(1351,9297978754048064987190),(1352,4612235521360380043309),(1353,9298194926832661831741),(1354,138548934615101),(1355,1148544913472061599),(1356,869295895300382880),(1357,70126220505421030774726681),(1358,7896021713497137275014),(1359,572025877991768095),(1360,16712007895),(1361,292763116058705949),(1362,571992890360979485),(1363,32946549349750620708782124),(1364,19275915559573569869821912760382242852),(1365,1144014365272825887),(1366,828761849185247365),(1367,9334876759545986932884),(1368,138553766912117),(1369,14161068164),(1370,100066161860671),(1371,562985691240456221),(1372,9408708773486836179104),(1373,86867928866881),(1374,828761849185288349),(1375,572008835561480223),(1376,106115355779217),(1377,1787959290313760772),(1378,17114800360),(1379,5172640883164639500108277874081845),(1380,495452590638030889),(1381,53332421115935),(1382,9408654724793481027741),(1383,257510570782376071020819980296),(1384,7932901679850289528979),(1385,1148557007093473463),(1386,869295893689606294),(1387,25993897505195122300600324),(1388,31435871794158843363450912),(1389,47832917008403),(1390,34088551653395),(1391,968380035039142047),(1392,118203875909655),(1393,69825498669088),(1394,292764215704543254),(1395,869298094457921700),(1396,391851654649405465),(1397,37479061866046405432614940),(1398,292764214429425683),(1399,864796144030818462),(1400,9334921801040758481065),(1401,463906499438460975),(1402,463901001544548359),(1403,3837386691973973729321),(1404,572017632325591071),(1405,122609976574111),(1406,126455112474729),(1407,69822679752751),(1408,391843407506776071),(1409,2089231806845254059076751080964100),(1410,7674638256168252850309),(1411,572024229395554366),(1412,69825297080351),(1413,631423775762676315618001911977),(1414,140202431144134),(1415,14646962519995230396420),(1416,279253416822431769),(1417,32945590042491546430193692),(1418,70124818809619494066225312),(1419,38083524784860919274766366),(1420,1148557006153900201),(1421,1148555359436939483),(1422,563017030878896181),(1423,4021840609816753848364),(1424,968387732626989206),(1425,68727261855803),(1426,68727261847581),(1427,69827176046639),(1428,9261373541367915528358),(1429,140203236507838),(1430,131407076188294),(1431,15101182156),(1432,1843406),(1433,544992186538844167),(1434,3800421122591875735577),(1435,30239858483222),(1436,14610114074992051601452),(1437,2072604),(1438,139094730743833),(1439,167679415926828),(1440,2361444477154332344336),(1441,572024229395554336),(1442,1139498125355302940),(1443,405368501919383568),(1444,1139516820946346144),(1445,1148557007093407903),(1446,140203236270257),(1447,122060220588185),(1448,1918587497101152796676),(1449,1148557008100057247),(1450,108312969494662),(1451,562985691508899871),(1452,468396903785209861),(1453,14942047361034562379782),(1454,103912238432372),(1455,3837377657284981891077),(1456,292763115857379348),(1457,4990042279903893563844248003068052),(1458,572025878662856735),(1459,81915763957782),(1460,74357424422001728390611081),(1461,74356870862035935812698271),(1463,1044961022799061125),(1464,74355727132375417971966087),(1465,69825498177565),(1466,6789217058628868120709),(1467,126458804101254),(1468,9076834030390988685446),(1469,1148524020201070752),(1471,828750302635262087),(1472,62870636653085369849487496),(1473,1044961022799421613),(1474,129757876101284),(1475,136905708314808),(1476,824246153117843588),(1477,100615985488004),(1478,135254360244374),(1479,3579060193707361017881),(1480,9408879915221015519407),(1481,609136019573626447386241253544),(1482,140201625657503),(1483,118210789040263),(1484,53332421566496),(1485,53331682893849),(1486,7268863942938726662278),(1487,238708374383042582),(1488,436878302859436054),(1489,436884899660742676),(1490,140202632265903),(1491,140204511650014),(1492,1148548761964372158),(1493,140202833731774),(1496,7121271962204766388372),(1497,1040449725517054102),(1498,1148548761964232863),(1499,140201625632927),(1500,571979379951634296806367043639),(1501,1108003719927685270),(1502,136904097587350),(1503,279253417023758361),(1505,14094540948),(1506,1148544913002610895),(1507,1148554808607236246),(1508,292768063391268881),(1509,571987392802840601),(1510,1108007568553951367),(1511,999917328669024391),(1512,999917328669073543),(1513,436884901674221599),(1514,1121522765952377038),(1515,74357461301979076927676551),(1516,1139538264443338916),(1517,1108003719927357575),(1518,4686035998007800373303),(1519,69218234859628143518851122),(1520,122060220211335),(1521,74357129229057803783684231),(1522,58337607600936672474431647),(1525,53332622434329),(1526,138003609215111),(1527,292768064666312729),(1528,571992890830741529),(1529,292766964819157017),(1531,968373436022988947),(1532,544968543952085012),(1534,571992890830938160),(1535,140201759989950),(1536,1013431975909269657),(1537,571992890495377430),(1538,1108007568822427783),(1539,436884902144081949),(1540,1148545462288638128),(1541,53332152680479),(1542,74357424408490929508958342),(1543,1139516819939516569),(1545,9076622340864584368191),(1546,1108007568822427798),(1547,7932955736241568268438),(1548,1648386740299874343),(1549,9408708772936409096342),(1550,1819489987679600669),(1551,828761849185206425),(1552,9371954918370355814558),(1553,828762948898160788),(1555,9408663734191356371094),(1556,1040455223410417811),(1557,4612122903329531928601),(1558,423386197419933718),(1559,9408654726441876037777),(1560,1035927981732978822),(1561,8523251547150365376678),(1562,9408911461862038323398),(1563,71939646596776409689276550),(1564,1148545463832068262),(1565,38386715538020300621275180),(1566,1148557008704037033),(1567,711647912471830561),(1568,423386197889835033),(1569,391842306719981593),(1570,3006759),(1571,68727664451629),(1572,140204712640671),(1573,68723033915437),(1574,391858251249369095),(1576,572004985794191385),(1577,9076667382909313130665),(1578,562985691710218269),(1579,292749920375586836),(1580,184665178586120209),(1581,950360688592978068),(1582,74357498236005666696560806),(1583,5152358495324309202146088786255925),(1584,140204712976574),(1585,136903627546777),(1586,140195182403647),(1587,631423777755100336306609701014),(1588,1130538761300140182),(1589,8301904132363334844569),(1590,136905707921561),(1591,572025879535558743),(1592,1148555359436914878),(1593,71939646596776409890603142),(1594,53332152672281),(1595,9076653871010986516646),(1596,69825498636320),(1597,869299194036617277),(1598,572010484829003801),(1600,114905475432480),(1601,136905708019865),(1602,123709957873809),(1603,123709957546129),(1604,544996034964398118),(1605,9408965514402811355295),(1606,4464566959640202780692),(1607,463926291520200745),(1608,83572547723273),(1610,544968543817842708),(1611,463926290647785513),(1612,3837386660635610390535),(1613,47833453633555),(1614,16711606441),(1615,33539064520742),(1616,572017631654305817),(1617,29319956398883712532529156),(1618,391843405828882440),(1619,9408979012556504359090),(1620,423386199231766547),(1621,47832447107091),(1622,423386197419933721),(1623,8301904129062719357064),(1624,1144031963700273247),(1625,9408965504507206557855),(1626,69824827285535),(1627,572017629976780822),(1628,3763487110841554223108),(1629,38386900045993434027507756),(1630,391848903789715464),(1631,1008928926440472734),(1633,139103656787996),(1634,30829305680793252013326340),(1635,1144037465621381278),(1636,71939646596753318401589398),(1637,1475820599486753849348),(1638,2353007120167293719528285115924486),(1639,140204713123999),(1640,3800421130838347161625),(1642,53332622712861),(1643,7121298999746992775313),(1644,4058752127205888016406),(1645,572013781216305199),(1646,122060220588179),(1647,454892702778335252),(1648,8560118009301034123397),(1649,8191322730618124664967),(1650,9371756706104640765972),(1651,846777347407683748),(1653,19275834340792590995299066704159719430),(1654,1031424932129742981),(1655,9408965508355497320620),(1656,100617462030469),(1657,391847256133115929),(1658,572004986935042073),(1659,123709689569484),(1660,140203236565158),(1661,74356870835014338048475289),(1662,828750302635253896),(1663,463904850171043881),(1664,45944493992313765820006417),(1665,139625333820366856),(1666,9076834034239615385734),(1667,1026853704080728105),(1668,8301904129062719258757),(1669,828750302635163781),(1670,1148555359906750654),(1671,139101174472881),(1672,69827377963116),(1673,3210048751038498021398),(1674,4501528025423814213651),(1675,51682885427219),(1676,968375085223272584),(1677,7932928714642595979400),(1678,572008833883758630),(1679,38387232159450402621153321),(1680,4280113054993776877613),(1681,3800484172986658979881),(1682,38387232159441056772317225),(1683,2250741493063529701382),(1684,1112492474403037348),(1685,126457663250599),(1686,572025879938302012),(1687,828750302903738518),(1688,8523409190179820527769),(1689,454896551270432809),(1690,126457663250575),(1691,2089231806845364757556692634509333),(1692,17531453733450004876681220),(1693,572024229798355023),(1694,122408203811973330150506500),(1695,143617668984422448746939432964),(1696,68727262249051),(1697,1842020078028251140),(1698,391843405828792327),(1699,30829748429675369062522886),(1701,1819524072808636460),(1702,14905541204448148529184),(1703,554003234286264358),(1704,436896996973273119),(1705,240189082819664412155060797484),(1706,15052980065543490486348),(1708,828746454143139973),(1709,287221736446443472858439368745),(1710,436884902143926289),(1711,391835709247488007),(1712,98531291680769657035685929),(1713,906210194384828244073138995238),(1714,572025878461669447),(1716,74357498236005667501957255),(1718,423386197420032007),(1719,36876517606787136805552167),(1721,74356059178275094828253334),(1722,468400752277233669),(1723,172882718169330300498908718328622868496393),(1724,1837538475210555468),(1725,314454301432251563378183651334),(1727,140203236565190),(1729,7121267459154894831764),(1730,1783461190794838047),(1731,7121289988698641997972),(1732,725166961448943632),(1733,2072672),(1736,140204511649982),(1737,1148555358832697527),(1738,824242854582960260),(1739,1148524020670898357),(1740,129757876101316),(1741,98530332310453589293457414),(1742,6641530511650326749316),(1743,869283249036984348),(1744,7010591510957521100935),(1745,1819489987813892140),(1747,1044961022799356068),(1748,7010591510957722427527),(1751,1819489987679658030),(1752,563013729122689060),(1753,4280113056093489889316),(1754,140202632265839),(1755,725163654659670032),(1756,562985691710447648),(1757,53199193144132843315757192),(1758,19647369056666438735020036),(1759,14315123785353289572356),(1760,125908712800453),(1761,391830211957825556),(1762,1031427681043259561),(1764,140202699489439),(1765,454899300049502253),(1766,1040432130579177619),(1767,9371981942711529709673),(1768,1040432131384615062),(1769,10847144917140509089798),(1770,10847144930335655264275),(1771,117661570228367),(1772,631421359682109179315149471888),(1773,4280135550448905371693),(1774,16711491737),(1775,8301863596116719902868),(1776,76775866172376166591283348),(1777,274855634311405921422960656412),(1779,9334989363831664713897),(1780,140199477895263),(1781,1139536614974202025),(1782,79169199546393),(1783,69826370846771),(1784,463922444504784918),(1786,572024227046481959),(1787,30829305680793252013350916),(1788,391848903789715476),(1789,7121271971552024567961),(1790,255033179546521786635035754500),(1791,37479061875055253954797596),(1792,486445391383273513),(1793,436871705521192977),(1794,140201625485471),(1795,1071986468653228208),(1796,3763563672035219521540),(1797,1139536612759666865),(1799,1062977069368598703),(1801,67102135271650004401569934),(1802,136905707937945),(1803,16711606425),(1804,436900846203306001),(1805,9187302795410767290504),(1807,391835709717291015),(1809,4279914870218672152617),(1810,68727665008700),(1813,1044949476652220591),(1815,67103463518288104782012566),(1816,4279883343371408932869),(1818,436884902144081945),(1819,77078356093365488548495390),(1820,126451958227045),(1821,126459139006569),(1823,139103254085660),(1824,522446696249196563),(1825,391830761445163027),(1826,14905541204448148553760),(1827,67103020796430335752716433),(1829,16980328654),(1830,2072782),(1831,68009715161141307633746065),(1832,105015844151468),(1833,139091777888277),(1834,122406949154115208255578133),(1835,139101106339868),(1836,4685909891719199383577),(1837,1764713253186938012756388855562244),(1838,139654956302364),(1841,51683154124822),(1842,69825095983126),(1843,1139537711398584407),(1844,1033125766064871882756),(1845,571987392802971689),(1846,14942101406429315383300),(1847,7084261362870419718199),(1848,4095636590562067726380),(1849,454896551404675113),(1851,454892702778236933),(1855,463901001544704022),(1857,2068961777548874065597864459100166),(1858,463901001746030614),(1860,77078356160942574918942878)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2728312,get4 s2728312 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2728312 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9dc393c5650fe5 0x474052832b1cce 0x283428f8d6e8f6f 0x15c42b586db0c9e) (w 0x1c6439087cb0b6e 0x102c2028d45198a 0x55c1a980d7019e 0x1edc0888ba319e6)) (q (w 0x1bec04d82630dd6 0x147e05283130d4a 0x9dc28f81db0e4d 0x474052832b1cce) (w 0x15845a589cc84ef 0x2946a887f50ff2 0x1ca228fc277023a 0x1b6e0ab809b04c6))) (q (q (w 0x2b742018c490035 0x446a886db0e76 0x4445d181571a8a 0x9de05282770a3e) (w 0x9dc0ed81d50e4d 0x2032052c11d014a 0x9de08e80a518f2 0x16dc2b987291cb9)) (q (w 0x4440a981571a8a 0x29404d826304ee 0x147e08e87fe84ef 0x26c36dcc5f10fd) (w 0x32e406b8a4c8e4f 0x1ca601c84cb0be2 0x1ca447d86db1079 0x14a468b809b04c6)))) (q (q (q (w 0x311412446db8222 0x23ec26585f10e02 0x26c13186db056a 0x14a401c85250386) (w 0x3e404342b58222 0x20f443f882510ba 0x1c063ca8756810f 0x310461682c30569)) (q (w 0x147c13b8111014a 0xad42b98e5c856b 0x29413b851f039e 0x17c45dc880684ef) (w 0x347445e87070a46 0x26c4068573081e 0x47608e8277014a 0x47415ace591119))) (q (q (w 0x2d22052c0a504ee 0x2c2c4b6411d836a 0x1ae418f836907ee 0x1ca6052886084ef) (w 0x32c23dbc0a5158d 0x1bac42d87b70e4e 0x15cc2b480a50a3a 0x4c2e847278b6e)) (q (w 0xafc18b810f0146 0x32540a9815916c2 0xf1406a8e350666 0x2945a240a39546) (w 0x28c00d85b70ae6 0x15d404d82630b7a 0x6e28f87270b6e 0x20a2051c9e90b6d))))) (q (q (q (q (w 0x6c427885d16a6 0x15d42b98569014a 0x134442f401b8b6e 0x145c2e48ca689a3) (w 0xc7c13b83411b8a 0x12ea268c4d106d2 0xfb643883ed15e2 0x38d4201892912d9)) (q (w 0x244a28bc369076a 0x21fc6788aaf0f0e 0x13462688cb110de 0x20ac00d856102f9) (w 0x5f62db80a50aea 0x32c110899b122d 0xc7c13b879f1346 0x6c0be827786d2))) (q (q (w 0x36a20bec51f0136 0x3a4110800d0882 0x2e2c28b879f1346 0x32c4437836919e2) (w 0x16dc2b984d102fa 0x147c052809b0a3a 0x21ba0bec5eb0036 0x16dc2b985751c6e)) (q (w 0x5f400d80a510d2 0x22b45c58dd0814b 0x16dc2b982771962 0x26c28e80a519e2) (w 0x6e0be801b0a3e 0x26c438836f0239 0x1ca428f801b03b6 0x29604f84648037)))) (q (q (q (w 0x263442e411d8bd6 0x2afc417417d8bd6 0x26c607886104ef 0x21c408e817d0ffe) (w 0x47608e817c88cb 0x474428842f10fd 0x47623285690ae6 0x201a052c65f0149)) (q (w 0x32c42db442f9cce 0x10bc28e8c0f08cb 0x21c408e80a50136 0x44436d8c2c823b) (w 0x145e05280a289a3 0x33cc268842110fd 0x214442f893f0b6a 0x38ea08ec11d0a2e))) (q (q (w 0x47400d860d1296 0xb84640867289a3 0x2e9c201856908c2 0x1834268865118c2) (w 0x28c36e811d0036 0x21a453688ac8147 0x13462078a72823b 0x26c71d86090ffd)) (q (w 0x9da28bc01b0bd6 0x223441f851f8ae6 0x21842dac09b10e2 0x38ec00d45d184d6) (w 0x195c26b89668c13 0x2964726868d1bce 0x26c30486dd1bd6 0xad42e8465f8bd6)))))) (q (q (q (q (q (w 0x2184051865f0a2e 0xff61fe87fe856b 0x9ac2da8c7910dd 0x111452e45178146) (w 0x271c6a8882e888b 0x2232222c32b088a 0x47400d860d09a2 0x145c15a80a3088a)) (q (w 0x183c43b40a390c2 0x303c28f411d90f2 0x21c43ff809f02fa 0x213204fc09b10a6) (w 0x209c2178573157e 0x27c04d885910f2 0x218405185d1167a 0x22346588276813f))) (q (q (w 0x26c28e80a5181e 0x5f604f8e6710e2 0x9de2d8832b07f9 0x217a0bec09b02fa) (w 0x399c0be884305f2 0x28c04d826304ee 0x20fc415417d813e 0x9ac0438a9b10be)) (q (w 0x30c0e781c30656 0x26c04f817d0292 0x21e051801b0c1a 0x21e04389b30145) (w 0x2d246e781b518f1 0x26c08e836f014a 0x129a04fc0870036 0xc2c1cc40a389b2)))) (q (q (q (w 0x27c30688710c6a 0x21c204fc01b0136 0x4bc0068ce10616 0x373412a860d0c7e) (w 0xfb473340a586ea 0x27c00d851d014a 0x393204fc09b010e 0x14e431a88ff15a6)) (q (w 0x27e043809f0c12 0x6c30689bd1119 0x26c043809f187a 0x390c390401b9106) (w 0x118c204849b01a6 0x6a043c1cd08be 0x444601401b8ab2 0x27e0698c1c8137))) (q (q (w 0x1d74390811515e9 0x14a2052c4051b46 0x32a2061c10f090e 0x6dc0ab417d8a0e) (w 0x18044ec860284d7 0xad6207885484ef 0xbe63ff81cd1031 0x179a1f6c0b51cd1)) (q (w 0x34ca1fec22d08fe 0x2222217ccdf1a4e 0x19a442944458036 0x13464438885108a) (w 0x145e22286c50d16 0x145c22289f310c1 0x1ab464188708a2f 0x211402b888c8a3f))))) (q (q (q (q (w 0x18a428f8887110a 0x218202bc8530a2e 0x18a402b851f9c2e 0x1b7426840578a2e) (w 0x103c2b9877c8a73 0x14e4441888d09a2 0x18a470b886100ae 0x2e3c59d40578a2e)) (q (w 0x214c02b88830ffe 0x145e3b4866489a3 0x21841b986b30306 0x6c444888310e2) (w 0x23fa0c1c85309a2 0x333c1f38e89123e 0xbba1f3c6ad0a3a 0x1abc59d4539967e))) (q (q (w 0x1c846d78e448b6b 0x35dc72082e305ce 0x84c2da80591ca6 0x22343ff81db0d56) (w 0x11541f38e1f1106 0x1ffc0ed801b1112 0x211426888611106 0x214c0c18057110a)) (q (w 0x1f1443040578ab2 0x27ec402888d1cb2 0x6c44486c70ffe 0x15e2ac80571106) (w 0x15e02b87ab0889 0x60e36c84190e09 0x8643ac83b70669 0x1aac1248cc50ea6)))) (q (q (q (w 0x2b6c1a8811b1b96 0xa621f3c31312ea 0x1b9425786010c7a 0x2d3468686930dc6) (w 0xd6a268c4390ca2 0x3ec53845b59a56 0x25dc33188fe8ba3 0x142c295460993a6)) (q (w 0x18fe2898b688c53 0x54a32fc6531509 0x11ba0cdc1990336 0xecc39f427584ea) (w 0x4c13643b388de 0x199611b8d3e8cc7 0x148a0b8c1710741 0x1b6e2f984c50d06))) (q (q (w 0x14bc29885a50929 0x35c3328b0e8e4f 0x29da394c313019e 0x299c53a47698486) (w 0x54a3beca991472 0x6c439479f8212 0x1fe602483648f6f 0x19c22c6c58d1b25)) (q (w 0x8e4138480589be 0x56464888448473 0x204e02d8d02900f 0x1aec29586990c15) (w 0x20a626a84a6904f 0x1bd241fc0070285 0x30d233bc6f30cee 0x54a379c65d091a))))))) (q (q (q (q (q (q (w 0x278a008c1570022 0x1d72122c245090e 0x2ba421c34b0eda 0x48c45b484d8406) (w 0x5a45bf882f0fce 0xfc421d484f82de 0x214621b88f687e3 0x1266bf804919f1)) (q (w 0x2f0a42cc3d11c45 0x74c2db485b8d3a 0x8b453189d090bb 0xc401985f6916f) (w 0x11822fbcb3302ae 0xc44b548bd966e 0xd5400881570632 0x23de56e88bd06a2))) (q (q (w 0xed41e689050681 0xf1420a49138656 0x261c1d285fc923f 0x11d423882ad0532) (w 0x10521d2c4391722 0xc9439f4415878e 0x24a61e383348bfb 0x1ccc244493f8d42)) (q (w 0x252e31a8b848e67 0x14c24bbc3cd08bd 0x1afc0998b4f16ee 0x2f0c240498d8a16) (w 0x13842738c669337 0x1252273c1b10d6e 0x100c61549b389aa 0x26cc0f88a3c937b)))) (q (q (q (w 0x271e297852b0286 0x2766252858b1a09 0x31624f1c13f184d 0x10e438749e983ae) (w 0x1adc24a89c709be 0x4fc4ca49c78b26 0x27ee358852a93e7 0x339a498c12d1261)) (q (w 0xc7c629835d04ea 0x249c23b427586f6 0x164c4fd4a0d88e2 0x29763408e2493f7) (w 0x2662cc81eb0131 0x2f322ccc5911799 0x19fc2934a6d8b16 0xa4c21e83fe94e3))) (q (q (w 0x9cc3774a738746 0x265a139c3d505d2 0x255c00642e98212 0x1a342978bcd024e) (w 0x11452a46998d32 0xd8e18f836706c6 0x116a4abc0f50681 0x116e2e185f5029e)) (q (w 0x29de56d8cf30e75 0x17d62e185f515b1 0x177e5e185df0a35 0x28024eec9dd1a65) (w 0x266c52f4a0183ba 0x197e246865e9337 0x136e05884db014d 0x2a163598373170d))))) (q (q (q (q (w 0x3052545c6370bc1 0x1aa44944a9b8b3e 0x2afe0678cc4955f 0x20a24bdc97b1ae5) (w 0x2b1e2df854b0aae 0x14c429f84dd1b81 0x290e35d850b1486 0x286e35d848d1435)) (q (w 0x2b4e15382a108c5 0x1f5a56cc40311a9 0xf4c1994af18b8e 0x1a846d84af581aa) (w 0x2c3e6aa85b69617 0x14a2599cc730ce5 0x101459f41998332 0xc4c49f4b3785de))) (q (q (w 0x43c02782ee967b 0x1d843ac87210ece 0x2cfe231845f057e 0x305249ac3711269) (w 0x3bc4124b458b16 0x2d4e1e680889697 0x14c25b4c1c51791 0x13cc5974531824e)) (q (w 0x2cbe2ab858f0b7e 0x14b24fbc62513ed 0xe8c2294b6d9366 0x4de09b800c88a7) (w 0x9c25bbcd9d0ea1 0x17ec4fd4b7d85da 0x2cc22fdc69517da 0x12445cb49fb947e)))) (q (q (q (w 0x2e3e1ef8472970f 0x2e25c8c3190cc9 0x17f42374b978b4e 0x7d455c8dfa8bfb) (w 0x2eb631086c49573 0xf7c1f786551325 0x28e417d83de975f 0x22e24c5c98b03c6)) (q (w 0x15243744bb98ae6 0x382a2a4c3af0d3e 0x1a7a374c2fb1502 0x2fc060852f0a8a) (w 0x290c062869e8183 0x142c060851b0a82 0x197a060c5c70d76 0x18dc6cc40c58d76))) (q (q (w 0x2406045419b82 0x2c3460284948183 0x4fc35f85348a8b 0x290e1da8e248cbf) (w 0x2c366bf80490925 0x18a25e0c6b90ba5 0x23344604bc98d76 0x1c0a26cc4d909aa)) (q (w 0x4b460a48c1881e 0x1ac431448cd8d62 0x233e46788c097cf 0x3082468c57b11a1) (w 0x1adc4b34be98942 0x2fd61878cd692cf 0x259e32b85a312cd 0x1c12062c6170189)))))) (q (q (q (q (q (w 0x7844f9464d8c9a 0x1bb46f18a4893e7 0x1b4445c8a510736 0x14dc05d877297f7) (w 0x14de35b85d28177 0xd823b9c4911765 0x2ece35f83270272 0x129a543c0f3150d)) (q (w 0x15ec5f54c0f8aae 0x30462078e3497d7 0x125425284e10365 0x214412a8325064e) (w 0x6ce23584370f0e 0x23dc608829f08c1 0x6ca235c1db081e 0x1a8469641b386de))) (q (q (w 0x2e5e35b8b968f0f 0x118260ac40f1ab9 0x17dc4b54c21881e 0x23920a7c5c3029e) (w 0x130c36d496b825a 0xe8c1568e508db7 0x35c00982c8984b 0x6c44549d593aa)) (q (w 0x4040838dbc984f 0x404083898e986b 0x1044203871e987b 0x145628a85aa988b) (w 0xc7c1a083570e49 0x28bc16e836486af 0x124a16ec6bd04ae 0x180c1b284df0272)))) (q (q (q (w 0x1a7c1d6800b0fae 0x1af42e3831f0a1e 0x16ac07483568b57 0x143c34f83af0752) (w 0xd5e18f85c70d7a 0x171c12b8b830531 0xcf46d343a986ae 0x2fc16e83610532)) (q (w 0x171c1d48357063e 0xadc1a240bf8d7a 0x2fc62e822b0bc6 0x171c35e83570752) (w 0x2a2c25340bf863e 0xeb434f850d1b82 0x17fc249804706ca 0x12bc5c18299063e))) (q (q (w 0xb7632986bd0b8e 0x3219ec9d10019 0x96c19ec33d045a 0x2fc16e860704b7) (w 0x180a16ec6bd0b8e 0x1af405f85c704b6 0x2fc19e425b85ba 0x12446b440bf8b8e)) (q (w 0x96c05f82dd8d7a 0x25da05fc6170b8e 0xfdc1a2425b839a 0x8ac320433d8456) (w 0xd9600d888086af 0x11421d4c14114d1 0xeb618f89af122e 0xebe3f481c51065))))) (q (q (q (q (w 0x2372228cdc10bc1 0x12be3508491878e 0x238a286c325124d 0x117c37a82bf095a) (w 0x16ae1a5876d08c6 0x181e378839b1625 0x19060198031139d 0x1c0624587011ba5)) (q (w 0x1c963888e1f131d 0x1f5e53e8c1911cd 0xd54008803914ed 0x249e0888ae911fa) (w 0xd4a4e7c6b713fd 0x1bba4ffc3511ba6 0x28be1e5845d0542 0x29a645c82cb1491))) (q (q (w 0x17020bcc179035d 0x167c46641af8b2a 0x16b61f485ac8b83 0x22da466c1ef1c9d) (w 0x1b8c2c648b781f6 0x214609f88508b1b 0x14c2536c51114d9 0x168c26c45318a26)) (q (w 0x29de35f8b6a89b3 0x139a268c6b909a1 0x1aa442c44e78b52 0x24d6097893490b3) (w 0x2652380c0390e01 0x3d44cd499583c2 0x2a2e3548db09337 0x310245ec40b1179)))) (q (q (q (w 0x1a9c4ee4b138aea 0x2d8e5dd8b6293bb 0x125a03dc61100f5 0x5244034497938e) (w 0x17de30785f6900f 0x2c6a0a7c60f029d 0xf2c47b49c78dc6 0x2dae4958c769637)) (q (w 0x180a60cc3cb05d5 0x1ad43498987059e 0x13a627984e89883 0x218405fc0bf10a5) (w 0x127c2be864c9893 0x25ba627cd790fa6 0x1a841e88787054a 0x29be1498a6e98a7))) (q (q (w 0x175a62cc6d30de1 0x10d41ae45d7853a 0x173c1364c5d86ce 0xb2c26383da8b9f) (w 0x22e452485b31456 0x1aa41e9853298bf 0xe741cd83508a67 0xe76109896e8737)) (q (w 0x1a3c4fb8aad1335 0x214c1c286c90d22 0x2f321c2c8530d8e 0x2a82347c6b70b26) (w 0x12d451e499b8c42 0x27de2648d64896b 0x29220c5c18b14a1 0x305a263c4c7098a)))))))) (q (q (q (q (q (q (q (w 0x18d41cc4a3d8282 0x2bf41858e3b0c1a 0x2ab600d88228733 0x319e2d081df1c5d) (w 0x9c2639c4d90b7d 0x11fc5044c7780b6 0x230e11e88c298ff 0x108441d4c818c26)) (q (w 0x324e2f888fa9907 0x1c32052caf30149 0xb7a2d0c6e30b42 0x185c12c86050086) (w 0x2a1c34e8a308087 0x1816017864084b3 0x1a944b78d270591 0x2a1c0108c5a8c83))) (q (q (w 0xc7c4a340f581ea 0x49c2898a78928f 0x28c62068b688a27 0x1c84069810302a5) (w 0x29e60e68711055e 0x32560ac805505dd 0x1c7c39080d30eca 0x40c6108aff183a)) (q (w 0x11ac1dc83c9021a 0x43453c81db1822 0x108458843c988d6 0xb9c1e5846288d7) (w 0x18bc690878694f3 0x29440c48bfa9823 0x6262b9853d0b6e 0x1f4a29ec57314d1)))) (q (q (q (w 0xc1c090423f847e 0x2a463538a908243 0x1e1a5fdc40f180d 0x181c6884ca795a6) (w 0x279a303c6d10d42 0x17fc38949e78102 0x16ac2de45ff8a6a 0x16cc25686ec8b57)) (q (w 0x32e608585289953 0x1b94378890918f5 0x242621c8d930d9e 0xd5263dc40b0e3d) (w 0x8f43098d250e5e 0x70458d472f881e 0x98258dcbf30212 0x1bfc6564261807a))) (q (q (w 0x138469a46ff8222 0x11c4533847497e7 0x173e11b85ce94cf 0x1be251dc5971475) (w 0xdf45bd4a899512 0xf4c5fc4cc190a6 0x26ae4d58852999f 0x2c0a669c4e11bad)) (q (w 0x16642534cd78206 0x2d6439d459994da 0x6600c847a99c3 0x11ee2e386171705) (w 0x2ce2673c23d14f9 0x1cf406d8adb0816 0x5c10e874f0e9a 0x2ce60ed84628e9f))))) (q (q (q (q (w 0x37da559cab30ea1 0x4c43b94ce9883a 0x246e48d88529a07 0x2e420aec15d04b1) (w 0xdac60f42598636 0x100c4ba4b91863e 0xe741da846f1a0b 0x8f469186ab05c2)) (q (w 0x1b1c4294d0d908a 0x189c52388871a1a 0xe2c3668621110a 0x12221c5ce1710c2) (w 0x23ac42244898f2a 0x221c41786cd0c4e 0x100c52387ff10c2 0xdfc54c8a670876))) (q (q (w 0x23ae2f889888d8f 0xe2c42987f70d8d 0x327c02d8b408d8f 0xe7413782a11cd6) (w 0x84c3088e011a46 0x169c645439d847a 0x2e4e21c8b9294cf 0x2202645c5731959)) (q (w 0x11a45d74d0d9542 0x2ebe299881888d3 0x158433680a30ce9 0x188437486350aa2) (w 0x348668680a380ae 0x221c44286ab0739 0x2f521cec61b0c42 0x22343d480ff178e)))) (q (q (q (w 0x8f41ce80bd06a6 0x218444388450626 0x2a843fb87ab0c4e 0x2f1e36384551102) (w 0x221a1c4c38914c1 0xc4c08887ab1cfe 0xe2c3ff8389108a 0xe2c3ff8bc70d8e)) (q (w 0x1b1c3fb88608d8f 0x23a41ce88608d8f 0xe2442284550fee 0x1ea463447f78d9a) (w 0x3fc088888114ce 0x8f405e8353105e 0x186c1ce8887111a 0xe2442284550d86))) (q (q (w 0x186e1b988610626 0x1b0e18981fb175d 0x14ca533cac51119 0x14846864baf8626) (w 0x2ebc40c81f90fce 0x218430d86c31106 0xe2442287f706e6 0x145c44641f98d8e)) (q (w 0x1ac4690839d0c36 0x211422a80a31102 0x28e0fc888b0712 0x2a1448680571101) (w 0x222c051886106e6 0xe2c3ff838903f2 0x28e322899280af 0x20bc0f88c8b1105)))))) (q (q (q (q (q (w 0x189c422823d0e2e 0x1ffc3e286cd10c2 0x23a41bf8a47110e 0x1b1c02b885306fe) (w 0x243444041f98716 0x15c42981f906fe 0x22e46548c3a80af 0x7e63688c530d4a)) (q (w 0x192412189a50599 0x2b0a1b9c41f058a 0x2bfc166438993aa 0x107c16286490486) (w 0xb364fb8528858b 0xd441cd82c315d5 0x2ca4389439b86a6 0xd4c1618dfc873b))) (q (q (w 0x282228bc31311aa 0xf4c52e461b973a 0x13940d445338a66 0x2d465141a9835a) (w 0x1fbc7018e1f0b6e 0x33920d6c1d9132e 0x1a8442980d507a6 0xc5e18b8d148d87)) (q (w 0x190a2fec5fd1321 0xf4c3c344bd897a 0x16345d584a68d8f 0xf401d835a8b1b) (w 0x23a628488528fef 0x55a426c30f1099 0x26463ff88451922 0x1ae44d2ca511119)))) (q (q (q (w 0x10d425d8275076a 0x214a13ac31f0b5a 0x222c4c88275173e 0x20bc3ff810b0ab2) (w 0x7ec0f882031032 0x9d644081b50402 0x223225dc55b1031 0x10dc21c882f153e)) (q (w 0x1b0c40c45ad8806 0x1ffc2d6858d0ab6 0x29ac44085591116 0x222a361c55704ea) (w 0x1dba2d6c5590b5a 0x293c1da85ad0b1a 0x155c13a86c306e2 0x156444586a11102))) (q (q (w 0xb84066823884eb 0x19c40a88273164a 0x2bf46488d110c56 0x1f9c3ff86a1108a) (w 0x1b1a0a8c6d1110e 0x33c433888530c56 0x3c44681510616 0x3fc006849709be)) (q (w 0x2eec50d8cdd0c52 0x166459884f30b22 0x142c35f85591116 0x20641008203036a) (w 0x9d42ab89fb03f6 0x8e63688a4282a3 0x9ce3ff8d010fcd 0x9d609280e31b05))))) (q (q (q (q (w 0xed44d283a509a1 0xdc45a4888b149e 0x7a45b9882e874b 0x2172268c1f51032) (w 0x223421c8b2b0ad2 0x1f9c0fa881909a2 0x54444183a503fa 0x16362ba89fc874b)) (q (w 0x2f6c60d45999102 0x1ae42858133131a 0x220c268888d0b32 0x7d440c81e9105e) (w 0x166611c888c89a3 0x214c18f8b7b117e 0x16b61b88b491116 0xa5c44686b91725))) (q (q (w 0xcac4458187129e 0x2d244d2888a8d87 0x5441b883a509a2 0x1b0c4bf88188d8f) (w 0xdc42688b490b5a 0x20ba2d6c3a502a2 0x100c21b88b90af6 0xdc42d68a4e8d87)) (q (w 0x16b60a883a509a2 0x223436188c70d8d 0xdc42688b491116 0x1cfc1d281511106) (w 0x11d2361c5ad064a 0xc9439f86c30872 0xe9426883710b5a 0x166423645ad82a2)))) (q (q (q (w 0x2d24445893d0616 0x15ec382459986e2 0x16642018437105e 0x16b449e888d0da2) (w 0xe942688b491116 0xe960a8888306e2 0x214a268c64b10a5 0x2fac44645998f06)) (q (w 0x16b621b8439105e 0x20bc3f383f30e35 0x73c0e181d91032 0x6ce09f81b28d87) (w 0x7b438d8a151501 0x56402681b3100e 0x142c40c865f01aa 0x2b7c42987ff0aca))) (q (q (w 0x15a42b984eb1102 0x2fac2db85bd105e 0x220c3ff85ad0d86 0xbc431588fe8367) (w 0xd9c44288530426 0x221c2fe884514b2 0x31844858b190dba 0x16b40d9888d0d72)) (q (w 0x21120d9c7ff1106 0xa94199427384e6 0x17f61e8878706cf 0xc2c3f38e031089) (w 0x15a45e046c3861e 0xa4c5f585b7111a 0x15bc24f46c78386 0x1c8c27684ef0b6e))))))) (q (q (q (q (q (q (w 0x33c0ab81070b7a 0x2fd43f382731922 0x1ffc0e188450b5a 0x9cc1ef8bf489db) (w 0x9ce3ff85ad0d8e 0x644039813b0351 0x2540c680af160a 0x158c253807389ee)) (q (w 0x1b0c70187e70aa6 0x6460f188450ffe 0x1a240a685cd04dd 0x2b5c05d856d006a) (w 0x265c0d687ef0b6e 0x1ffc3f38c9103b2 0xc3c03940bb8da2 0x158c25384c10176))) (q (q (w 0x33c198832d0aa6 0xf44688819101ae 0x16b41a486d11c4a 0x220c0d9888b0d42) (w 0x21141d287ff02a2 0x3722039c82f03c6 0x1ae405c80bb8ac6 0x1ce4178073111a)) (q (w 0x9cc1ef80d709d9 0x54444180730d8e 0x2702039c3a50ffe 0xdbc49e8909036a) (w 0x20bc1da89d68173 0x22343688beb1c4a 0x1cc1b7830b0172 0x1ffc2d685331032)))) (q (q (q (w 0xe940d9888b0d42 0x1422039c1511106 0x15cc44040b99382 0x2fac4178adf1372) (w 0x20640e780b9111a 0x1ffc03988530c96 0x1ce0a88883074a 0x12b427887ad0c61)) (q (w 0x6246548c5e8173 0x1a8452883d50782 0x6c449414d8da2 0x64600d888e8313) (w 0x36ca0d4c01b1121 0x109200ac2f1002a 0x35320d6c7590efe 0x129a0d9c8411b5e))) (q (q (w 0x33c66642738a2a 0x1a0458e432d866e 0x13b61e58762874b 0x214a278c3a5066d) (w 0x247c40c40018002 0x145621b8da08a13 0x15be4458e671101 0x16b619180e90689)) (q (w 0x1e422e6c56b1cc5 0x2782325c54b1436 0x10146dc46c3878e 0x1c6e6ea80da8d8f) (w 0x26a21f3c2bd07cd 0x300c4be80ff046a 0xd4412c83548eff 0x1e0e32e8ba884b3))))) (q (q (q (q (w 0xf1c3d6c3131ab5 0x10ba449c6a9100f 0x84c18985cf1602 0x186e30d8852885f) (w 0x283a463c12d1641 0x21c247fca131b2e 0x103c449490980ae 0xc4c1098aae9127)) (q (w 0x24f65ee888a9217 0x9ca4c8c3b71a8d 0x382429242738652 0x26a656188d48653) (w 0x54a4ebc2351871 0x376c37749fd819e 0x1d72509c6a907a2 0xc4c42c89e10e52))) (q (q (w 0x1c342fd870e9487 0x2b122fdc5930d5a 0xe0c4294a478c4e 0xf3435488dc949f) (w 0x444601885294bb 0x298444088610706 0x22343138aa1193a 0x21c46ee87ff148e)) (q (w 0x101463d438380ae 0x28763588a1c948f 0x214a530c1211609 0xdfc4294a6b87d6) (w 0x2a065638be686ff 0xfac190843114a5 0x3334316879c87d7 0x34406c8c4d131e)))) (q (q (q (w 0x2fe433b867f0da6 0xc4c1e98c4b1c4a 0x15c42d944318d42 0x38942618a048da7) (w 0x2ec2261c3d30862 0xa44294a05825a 0x16a62d48e468053 0x16fc529c5971661)) (q (w 0x2a1606987608b7f 0x16fc557c4f31661 0x2b1e21088d48b7f 0x11c623a8d0f08e1) (w 0x276c053803f1365 0x211a4edcbf30102 0x329c6a548478af6 0x233e20788ce95af))) (q (q (w 0x214a56fc40d1635 0x37046cc40f981f2 0x169c3d14afd8c6a 0x1e8e35489de8b4f) (w 0x15124efc5a1094d 0x214a2a2c4a50b3a 0x1a1c50943238646 0x168622585a0960b)) (q (w 0x2d821bec37d10a5 0xeaa58cc1cd01aa 0x2b4c2318b1d053a 0x214a1d5c3c30d4a) (w 0xfd442946e18dc2 0x886110885287eb 0x214a19fc33f10a5 0xd0442943438686)))))) (q (q (q (q (q (w 0xdb61b688528683 0x214a1eec3dd10a5 0xd1442943e987d2 0xd1e1a38852868b) (w 0x214a07ec32b01f9 0x3a442940e181c2 0x3c6078885281d3 0x214a07dc0fb10a5)) (q (w 0xe04429437b86f6 0x89611288528703 0x214a1b4c36910a5 0xc7c429436b86d6) (w 0x10061958400863f 0x214a190c32110a5 0xf9442943e387c6 0x89e113885287cb))) (q (q (w 0x214a115c22b10a5 0xcac1cb422d845a 0xe4e1958392872f 0xe421c7c32b071d) (w 0xcac11743918656 0x8ce1958232845f 0x214a1fbc3f710a5 0x268c42949439286)) (q (w 0x26b64d688529347 0x214a4e9c9d310a5 0x297c4294a999532 0x2996532885294bf) (w 0x214a4d7c9af10a5 0x25b44294a07940e 0x283e507885292db 0xa5a531ca6310a5)))) (q (q (q (w 0x39442942978656 0x2a7654e885281cb 0x214a047c08f10a5 0x1d7c4294ad395ce) (w 0x2af655e88528ebf 0x214a53fca7f10a5 0x1c7442947af8f5e 0x26de4db88528e3b)) (q (w 0x214a573cb7b10a5 0x2fdc4294b1b973a 0x2c866318852963b 0x214a592cc1f10a5) (w 0x30bc4294b299846 0x2dd65ba88529693 0x214a48ec91d10a5 0x33b44294b7b9a52))) (q (q (w 0xaae15588529727 0x214a5cecde110a5 0x241c4294acd959a 0x3b60768852920f) (w 0x214a45fc8bf10a5 0xff4429442b8856 0x244e489885287fb 0x214a45bc8b710a5)) (q (w 0x1824429477d8efa 0x1f163e288528c13 0x214a5d4cd8710a5 0x2444429495792ae) (w 0x2dde1958b769223 0x214a1b1c36310a5 0xd5c42943ad875a 0x2e0e5c1885286af))))) (q (q (q (q (w 0x214a19ec33d10a5 0x317442945d18ba2 0x251e4a38852975f 0x214a480c90110a5) (w 0x3d44294bb198b6 0x2e465c8885281eb 0x214a2d6c5ad10a5 0xcac2b7415d82ba)) (q (w 0x11ee23d88528657 0x214a2b7cc6d10a5 0xfac42948ff91fe 0x214e561815487d7) (w 0x47c20b841d0ec1 0x1600287210e86 0x34e20c5c18b02ad 0x1d0e18983531cd6))) (q (q (w 0x18dc33a84b30bd1 0x2f0606b8e308967 0x8344ba84190e85 0x130c2d947438422) (w 0x1a7a218c4310ae2 0xd12261c6e50642 0x6021f1c32107c6 0xeec276469f8a86)) (q (w 0x13c635484f089db 0x2fe45e3c3d3101d 0xf345284bd59176 0x2fde37f8cd897cf) (w 0x2bde1a7868515ed 0x3302150c2a10bad 0x167438445d783fa 0x2371c6b70dc6)))) (q (q (q (w 0x7fc5ba4c1f817e 0x30be34883429847 0x1fba61cc59318e5 0x8f457b41d383a6) (w 0x100c6da85f895ef 0x45c1a945f995ee 0x1aa437841178476 0x25f2378c3c70477)) (q (w 0xbec2374c4d847a 0x11c41f88a3898b7 0x11c6188834287e3 0x25d251cca471b7d) (w 0x27b262ec2c70596 0xc6c08f49ed8646 0x2bdc4ac8355006e 0xf6c3a0823d0c26))) (q (q (w 0x34e201bc40f0eba 0x1df208fc3bd079e 0x156c44e474183e2 0x1bba3bec3c70f7e) (w 0xf4c3d14c5f8d02 0x6462ac819098c3 0x1fe2631c3cd11b9 0x8ac2f44047808e)) (q (w 0x324c4c247f98c72 0x15cc0888cad1312 0x8f45fb498581ae 0x14ea5fbc1110c26) (w 0x1a84376453b8d1a 0x31a6707896c8d1b 0x182247dc57311f5 0x15cc0a6460986da))))))))) (q (q (q (q (q (q (q (q (w 0x2b5e56b845e829b 0x1e1429281110849 0x10964b18c4f0a0a 0x6323c2c22b0689) (w 0x2532627cb4900fa 0xa744b7494d8d4a 0x2874536849498db 0x161c24f44958d62)) (q (w 0x129424a4a1d8b02 0x9044ba44958f56 0xd446a4241883e 0x1a04625403592ea) (w 0x3241f08180894b 0x26004883e8303 0x23221c3c3871089 0x102c52543e193aa))) (q (q (w 0x2d44ff88d50ea6 0x235a05ac3130006 0x37d44ba483f882e 0x1c840d949ff883e) (w 0x160c26641b38e62 0x2822263c4c70c8e 0x5dc568401f803e 0xc4c06a894c82ef)) (q (w 0x40c0868714899b 0xe0e1c188448c8f 0x12aa38ac05902b1 0x127c56b84ed164e) (w 0x7743f78ae30f32 0x32bc441449f8da2 0xcec1be8751150e 0x2c72255c8810a16)))) (q (q (q (w 0x3453583dd0d3e 0xdf45028a651636 0x28442b34a4b8676 0x2f845c6853f120e) (w 0x5ac56a8201007e 0xcec1be813116fe 0x12aa536ca650972 0x29945368a4b08fe)) (q (w 0xa3442244ab9102 0x2a1e5358346851b 0x2112568c9010e15 0xbec23b4227844e) (w 0x292e07a8a4a85f7 0x292a56bc8c5105d 0x292e440837d14da 0x38607083230685))) (q (q (w 0x1dba58dc07310c1 0xfa403c853f0a6e 0x29b430d8943076a 0x1bac2d8837d0a16) (w 0x2204525833b0d42 0x29b430d44ab8956 0x222c508837d0676 0x2c8444488810956)) (q (w 0x2e0456644ab9102 0x1b823b7ca151692 0x1a5c1a0494383d2 0xa64169846e942b) (w 0xdf449b42d38866 0x194456488a89497 0x135c65f4a6d8c8a 0x211453687090ce2))))) (q (q (q (q (w 0x8ac15982211146 0x250c435873f05a6 0x285448384ab0a3a 0xc845d482ab06fa) (w 0x14024a1c8bf063e 0x1c2433884a309ae 0x250e525894294db 0x16dc2ba8db3106d)) (q (w 0x2b2444d4a4b8d42 0x20d2525ca4b10ca 0x163644c881f0b1a 0x82c52584790855) (w 0x19444248645036a 0x8ac11088450b1a 0x7a450a832105a6 0x22fc18f8cc103ea))) (q (q (w 0x222c4a184ab0556 0x2ea41be890714fe 0x7a416982b314da 0x147466085d70e7e) (w 0xdf450a89070956 0x22fc1908ba90556 0x20cc65a88648557 0x6d428e846505a7)) (q (w 0xc7c25586e103d2 0xdf44ab82ab111a 0x12ac169889e8557 0x283419088be85a7) (w 0xdf45d482ab0402 0x370427a801c8557 0x2c94118851b1786 0x283c16d8c230a96)))) (q (q (q (w 0x2a7406389ab1582 0x29ac255851d028e 0x2dfc15583dd07d2 0x76100837d02d2) (w 0x321418781a708e9 0x8041be8169003a 0x3d45bf8070803b 0x74100837d195e)) (q (w 0x31e48e8146803b 0xfa428e827914ea 0x69e58a89aa828f 0x12ac28e837d018d) (w 0x69c13f84750876 0x2dfc0b78169028e 0x8041f4837d0956 0x376200ec2ab003a))) (q (q (w 0x10cc2eb8659096e 0x7415583e91356 0x31e15583dd0e7e 0x2b420a3cbff197d) (w 0x19c432185dd185e 0x19645d284a3028e 0x12ac28e89ab0866 0x741558a1107d2)) (q (w 0x1cfc1be8915018e 0x1fa2063c2ab07ba 0x9f4419881d0372 0x22e44e285b6828f) (w 0x283c16984031962 0x12ac28e837d0f5e 0xaac508888b14d6 0x69e0fe80c7003a)))))) (q (q (q (q (q (w 0x7a44d5843b1469 0x6e615583e906fa 0x12ac441851d08c9 0x69c0dc8147018e) (w 0x761558a6b003a 0x1f1400e40c780e6 0x740638888803b 0x194422401d8676)) (q (w 0x31e1e9867680cb 0x1adc5ed8c1b10c1 0x331a0a3c00d0262 0x51c5e681a79776) (w 0x34098816d0402 0x21820a3c96b1a32 0x22320a3c1470d7e 0x20620dcc88b17aa))) (q (q (w 0x7f64458bf907a6 0x222213cc2891089 0x333c44e427d8716 0x1bdc68283b284ff) (w 0x1a4402582351512 0x123c27284d70d16 0x2fa466385671776 0x5fc00e816d0402)) (q (w 0x4c456a896b0a7e 0x15840fe404b9a32 0x14fc02585a3094e 0x4c40b580cb15aa) (w 0x12e00e814704fa 0x22345fc857b178d 0x367a0bfc1b90ef6 0x2f3c726817f04fe)))) (q (q (q (w 0x7413e804b11b2 0x80456a814712d6 0x4c40b580cb02da 0x2d3426a86728097) (w 0x185c6bf8651161a 0x1bcc3498ba6828f 0x33120bfc4a70b46 0x20c25341b9857a)) (q (w 0x120c11a8d1283fb 0x9f608886010c06 0xd5413fc48313ad 0x9f429d840315d2) (w 0x9f635a86510222 0xf6a144c3e712e9 0xb4e46082ab899e 0x1f2216dc681136a))) (q (q (w 0xbc22f8b19057e 0x1a940ac815308c6 0xfb21bec0d5078a 0xf7601a83b3802e) (w 0xdb449b43e791aa 0x10ae0ae894887db 0x112c5d5855f13bd 0x70440144658d72)) (q (w 0x203a23cc6e71066 0x1f82247c1d50392 0x203c00681d100ce 0x3403387de8947) (w 0x49425181bb038a 0x6d40b48b7f02de 0x377a0e2c36b0676 0x7161b581c50676))))) (q (q (q (q (w 0xdac251c1b502d1 0xdac21581c501de 0x71407781b502de 0x30fc1d741c586d6) (w 0x4940068b75075f 0xdac0da812b025e 0x714441442b838a 0x128c0ea8904838b)) (q (w 0x7161b5842b038a 0x76c3f4442b8ffe 0x77440144a38fba 0x70441744ab83ae) (w 0x16366f6842a89eb 0xbe22ebc01b1035 0x6342a741c5838a 0x2062208081060e))) (q (q (w 0x2545c5817914c1 0x157c2a7858f119a 0x6d40e2808109fe 0x10ac0ed88830b1a) (w 0x20427a842a8103 0x3fc11a8c168103 0x63600d886282f3 0x3f20e2c6bf1825)) (q (w 0x1ffa07ec51b0aca 0x16945e842f9803a 0x13d635c85a08857 0x2132251c4ab0945) (w 0x5840ae44ab89fe 0x58635485d482bb 0x151228dc4a10a81 0x10f462d45418d6e)))) (q (q (q (w 0x151618f8bae887b 0x10a15cc3fb0571 0x1adc2d340438caa 0x157e1e3891287f7) (w 0x30422c6c6490ed1 0xf1c27845a18d46 0x169e30787d689e3 0x1f622eac6b50bfd)) (q (w 0x1bdc63445dd8da2 0x131e24284c68bff 0x17da321c2111cb5 0xe3442245f78b86) (w 0x189e3138844871b 0x211217fc2ff1089 0x88442243018602 0xbce17988448443))) (q (q (w 0x2112184c3091089 0x1894422430b8616 0x188e31188448c4b 0x211230cc6191089) (w 0xddc422461d8c3a 0xdbe1b7884486ef 0x21121bdc37b1089 0xbdc422430d861a)) (q (w 0xbd617a884485ef 0x2112036c06d1089 0x1a4422406b80d6 0x18e031884480d3) (w 0x2112112c2251089 0xda4422437586ea 0xa06140884486d3 0x2112126c24d1089))))))) (q (q (q (q (q (q (w 0x944422424f849e 0x95612a884484a3 0x2112111c2231089 0x9ec42242298452) (w 0x94e129884484f7 0x21121c0c3811089 0xa1442246e1949e 0xa0e1418844850b)) (q (w 0x2112145c28b1089 0x98c12e4287850e 0x97e131825e84bb 0x8ba118c2630461) (w 0x98c1ca422f84c6 0x1c61318070872b 0xe4a1cbc263072d 0x98c1c7439384c6))) (q (q (w 0x98e1318390871f 0x23da1c8c10313f9 0x1b9e230845f053e 0x179201bc319006d) (w 0xacc1174769844e 0xa2a117c5e50bc2 0x1ae444642b38616 0xe961d2893e8bc3)) (q (w 0x179635c8a8306b9 0x10023bdc3871571 0x18ac33b43a38746 0x1006545820b0bce) (w 0x255a12ec2d504b9 0x1da22f3c31f06d6 0x189c36647698c46 0x1ab42b747af871a)))) (q (q (q (w 0x9541b7835a8adf 0x9341ef47c9886e 0x4fc21b835b08da 0x125c31447d786de) (w 0x125e28586b70b26 0x1de223ac36f08e9 0x17f40d647798616 0x6ce70f81b28bfb)) (q (w 0x1f3c067898f1085 0xf1c3548e1f0e62 0x50e0d181428fb3 0xb6a29ccb270a71) (w 0xd441aa8319058e 0x131462c85aa85b7 0x132c21244c58b7a 0x31bc4c48ca90306))) (q (q (w 0x15cc5ee8bb90a7a 0xb6a3efccb50da2 0x1b4420788c11522 0x554009833885b7) (w 0x2ecc006415581ae 0x86010827b0fc3 0x1f861ba806b0fc1 0x33ea159c36f0565)) (q (w 0xcca3f4c6bf06ea 0xf141be81590026 0x11ba1bec1cd01aa 0xbdc14c480386f6) (w 0xdbc52a48458602 0x11f42f4484984aa 0x3e4543447d8c6e 0x26ec2f789ca8bd3))))) (q (q (q (q (w 0x34222f7c6830222 0x36540b6463780d6 0x1fdc006484d99fa 0x6c40547f7909a) (w 0x100c34d8a409017 0x187c07f835b06c2 0x3230fc6bd04aa 0x87244cc84d00ca)) (q (w 0xc540b08337002e 0x1d2e3a58759077e 0xd6a025c0650095 0x16d245fc2530282) (w 0x1afc2858b8d1776 0x2306036816c8b6b 0x3fc0998ac710c9 0x11d621c8474919b))) (q (q (w 0x25fa483c3c713b9 0x103446a491386e2 0x24de3568e14923b 0xd722dac1330b69) (w 0x2dc45038a6f04be 0x1ae41b5831f0bce 0x35624a1c33b003a 0xc34146495780d6)) (q (w 0x171c11489d092d7 0x2d741a042298c32 0x10846f78b1092ff 0x23364668832938b) (w 0x27462968bf30361 0x381a4ebcbcf1c99 0x1ba44eb85af09c6 0xe1c02544e38c6a)))) (q (q (q (w 0x2112025c0070a16 0xdd43f4828b064a 0x1fa623f8a648b5f 0x59c0b6826301e1) (w 0x1cbc2b48d1c93af 0x342c42649df847a 0x27f626e8d2a909b 0x3c60788225068d)) (q (w 0x2a84486838f0c4d 0x1c3a380fc871f 0x2a84310850b0016 0x3f62858b788017) (w 0x1c9c3a3c03f1719 0x1c9e35887ab0a16 0x1d1a00fc023003d 0x9543f047478076))) (q (q (w 0x28361b58b9c921b 0x1d7c19182270685 0xb5412f4a0f8702 0xc9c09c8bb306be) (w 0xa34618827885ab 0xd84286828a946b 0xc04146450d86b6 0x292e1138b289483)) (q (w 0x143e28785490191 0x33aa2a4c06d02c9 0x117456d8af30512 0x102c18987ad006a) (w 0x95430e828a8513 0x295630a8978949f 0xb244f083bf0c85 0x119e1df846694c3)))))) (q (q (q (q (q (w 0x132629384c90a49 0x2daa3e0c7c10669 0x199c3854a6d8d72 0x95430c8af08ccf) (w 0x19f633e86ee94eb 0x25aa13cc50d04f1 0x1924546450d80d2 0x15cc06144138826)) (q (w 0x135626a88048ddf 0x2d02402ca370a69 0x19944bc826f00a2 0xf3c1de864101a2) (w 0x39cc1098cdf0b9e 0x1c62028c3131cee 0x1f2c0da80111386 0x100c2ed864f08e6))) (q (q (w 0x191426582cb0636 0x320428c835306aa 0x11412f426f847a 0x1cfc1828a6d12f6) (w 0x10e4237843d0616 0x26ac1268544860b 0xdbc182431b87d2 0xf3e1108432860b)) (q (w 0xf414c82210519 0xac4119403d849e 0x195c26c86728563 0x10f611082848867) (w 0x1a5c1f48221067d 0x195c2d187090a6e 0x1792265c37b0d6e 0xd1a26cc659049a)))) (q (q (q (w 0xf3e1bd8803079e 0x3450f89fd19b9 0x14de032806b0fc2 0x166412787470505) (w 0x3ec34b8321001a 0x16b45bd8347067e 0x15161858a1106f6 0x3da2edc4d51009)) (q (w 0x1be207bc61d04a2 0x70c3cf45e59422 0x209c16b809c8c9f 0x13a46438bcf1262) (w 0x211204ec591091a 0x13a6335867109fa 0x188c31c83010ce9 0x164c3478c0c8603))) (q (q (w 0x12f426a45918d6e 0x113c50482d108fe 0x2d3c0ad800d15de 0x68c285868f0a26) (w 0x1b9461c89cf1756 0x1adc31484df0e12 0x8fc2d3415b8b26 0x1f6a11fca7d11ce)) (q (w 0x260462042d18c2e 0x23fa227c6510ed6 0x137c2c845138406 0x164c28586290e1e) (w 0xe1c10084768b4f 0x19ce1c38c6a8cb3 0x16fa33aca3b094d 0x7ec5c746f98402))))) (q (q (q (q (w 0x1e7e127806e8e7f 0x33da01ec03d0509 0x1874185876b096e 0x33fa3b5c651138e) (w 0x21b441d87db8842 0x30023f0c8b11156 0x28fc2534805955e 0x7c60f884b50a96)) (q (w 0x9d41b886371131 0x88421a42758402 0xc2c18d880315a6 0x80451f854e886b) (w 0xa1449c8672896b 0xc2c1c3865904ea 0x20142ab858f0c3a 0x9440218b328a9f))) (q (q (w 0x10e2e3861d0caa 0x209e11186391709 0x10e18580430e7d 0x19444cc06b0019) (w 0x268a47fc32711cf 0x8941a149398442 0x94c0a0894692d7 0xfdc49c414186d2)) (q (w 0xc7447143f786d2 0x251e11080ec9273 0x1b9a477c9db11dd 0x14aa373c40d0212) (w 0x1c3c34a8bed165a 0x335a295c6b70e1a 0x1fe41fd469596c2 0x226414643fb8c46)))) (q (q (q (w 0x3b41f182f7007a 0xe04070862301de 0x34f428b403d844e 0x117c2028da31472) (w 0x3b659e83c70756 0x1b9a28bc3751a35 0x13cc604470f8382 0x188c11384b3094e)) (q (w 0xe044a38acc8967 0xc1426c83de8ff3 0x23d43fd87f30872 0x8d4141430588aa) (w 0xe261c4815289b3 0x54c009810700bd 0x1f02009c1590666 0x55c10e82470066))) (q (q (w 0x35c3908c3d029e 0x1d343aa8013019e 0x101c6c287610e56 0x13c2009c2bf0d4a) (w 0xe92019c467163e 0x361458f874d043a 0x1bc20a7c3ab16ae 0x35c0a7842d0daa)) (q (w 0x1d9c17787ef0066 0x2ce422f82bf0e96 0xf1c0ed83ab0d4a 0x319c2d484a68067) (w 0x18b40d0414f83ce 0xc4c625874e8343 0x29020f3c6c3167a 0x122411f421d8442)))))))) (q (q (q (q (q (q (q (w 0x38d417584051b46 0x91c1508b36848f 0x17dc2fa8b3908be 0x91e0ed85c3063a) (w 0xeec276872d047d 0xa0a123c2470796 0x2642199c359184a 0xaf422f8035053e)) (q (w 0x27e40e4840d17a6 0xdd44868278857b 0x171c16e82550266 0x211452743598c32) (w 0x30cc092844311ce 0x95446583751992 0x13e21d2c6510c3a 0x2e9c349844f0de6))) (q (q (w 0x239a244c9c70b26 0x5fa278c16f0246 0x1e820bfc6510dc6 0x1a4c65944f98d6a) (w 0xa2a371c6b501ee 0x94630e82f704a2 0x194430e84b702fd 0x291c39b417f8616)) (q (w 0x2d400b80db07ce 0x27c210bc21701b7 0xbde11a89cb01de 0x440ab80cf19d1) (w 0x193c5df8109017a 0x18f225bc3130386 0x27bc54b84f9108a 0x187432886b50b36)))) (q (q (q (w 0x211421e44f9938e 0x95461984431256 0x10f630e831f06d2 0x18f623089f508bd) (w 0x97a0ddc1bb1545 0x99c164464f85ae 0x23c434e85d48e5b 0x2d846c2863c8bab)) (q (w 0x41c02c898f0e42 0x70c0a981590202 0x4fc34b85d48203 0x130c14c41078f4e) (w 0x105c20e875c8987 0x2a54459441784b2 0xfd61fa87848bab 0x263a31ec3211331))) (q (q (w 0x173c320474b80a6 0x2d6416445cf8626 0x8f408980050422 0xc4c08b8cff1d0a) (w 0x84652287f6800b 0x193a02ec05d04e1 0x10e417e40418082 0x454331827085fb)) (q (w 0x16c5674115869a 0x743fd405b83ae 0x12412e41d790be 0xc4c42c404999f2) (w 0x389415386ec84bb 0xa9e1df8b2284e3 0x55a327c8530eb9 0x198e61a8d850e96))))) (q (q (q (q (w 0x5640a980591869 0x3411a8a3c8ddb 0x87c11680b304da 0xed46ba834501ba) (w 0x32c2e5831f08c6 0x2c7c33e831c843f 0x12642d5467d91c6 0x1bb410f84570cfa)) (q (w 0x172c62287370e92 0x2b2c203851d0002 0x30f210fc41103b6 0x10460ac815300b2) (w 0x2dc0ce85790119 0x23606e8c3d033e 0x2345ac81790021 0x32c1a2820b1932))) (q (q (w 0x198a046c31f0822 0x1bb405bc731019e 0x72453c8403043e 0xf1c52140dd8d42) (w 0x1f620bcc40b080a 0x4ac0a7419d85c6 0x313c03381fc829f 0x1e642b88e1880cf)) (q (w 0x368c3ae81150b9a 0x35743f783bb0816 0x77453c82ed1402 0x204c6ba8c34822b) (w 0x67e1768b6913d2 0x76c59c83ab0339 0x271c16884a6833b 0x3fc56c41fd8ca2)))) (q (q (q (w 0x142c35b852b0a5e 0xb461f38b3c843f 0xc4c57986951745 0x4f45f143e783b6) (w 0xb4616886c28823 0xeb222bc3750b69 0x259c4e6449992a6 0x247441d45798ac2)) (q (w 0x2ad422f45ab90da 0x2a461f4663878e 0x342d58663091e 0x2fcc4d980ff024e) (w 0x236c314852f179a 0x15e43ff850b0d6e 0x64c00f816e8b57 0x12e42b3861b001a))) (q (q (w 0xe042a08bcd141e 0x142c35b8a650676 0xf342628cd48973 0x16ac25c87fe898b) (w 0x159e43888830af2 0x27545fc83b707cd 0x3b444343e783b6 0x218436189d5019e)) (q (w 0x261a2d5c1db1116 0x25416f871313ce 0x100c11a865709ee 0x158c46a89cb094e) (w 0x6d4251814b061a 0x33c06b855301da 0x13343618833103a 0x226c432889d0e1e)))))) (q (q (q (q (q (w 0x52435b85790b56 0x11fc1fd40ed8ace 0xfee2bc888a85bf 0x128e69580450a69) (w 0xa1e1138623050d 0x16ae430870f105d 0x22142fa85f7048d 0x104400682df1c76)) (q (w 0x206407289250982 0x142c35b851d0df6 0x1a8426285ab10c2 0x159c1fd888703b6) (w 0x136a076c88301da 0x17b2123c06900fa 0x133440c42df8a06 0x75426244cd90e2))) (q (q (w 0x100c11a839c898b 0x14d407f88d51396 0x142c35b865d091a 0x20bc56f888a873b) (w 0x3b443844db90c2 0x140e35284c481db 0x20ec41187bf1165 0x21822b3c86d10fa)) (q (w 0xf4c712421f843e 0x8d429d8c368b57 0x3fc1a889cb0806 0x142c35b8d030a5e) (w 0x1ffa2f6c39d0626 0x21842f6882f096e 0x220c30e86510bd6 0x36c36144b7843e)))) (q (q (q (w 0x36e3fe8b3d0a06 0x154c4df89bd102d 0x129c2b184cc8bdb 0xe7406d85330bda) (w 0x5fc2f583fb10c2 0x27bc14c829b11b6 0x12dc37186510d6e 0x2b0c4e540db843e)) (q (w 0x36e06d8882843f 0x18c32b84a30505 0x3ec34b800d0e12 0xf3c2f4833f040e) (w 0xfa41108a991222 0x3b418585d306f6 0x15e425c850b0d6e 0xfa4237420781b6))) (q (q (w 0xc2c2e9837b087e 0x36c35b820701da 0x1434104816e81db 0x345aa855300d6) (w 0x2f145e18a0f094e 0x340c532833b0702 0x1ffc0bf861d0a16 0x70c3738870840f)) (q (w 0x5fc4308207105e 0x81e44180db01da 0xd1434d86f31245 0x254c40c8553135a) (w 0x2ac42858bd7098a 0x27bc14c822108f6 0x187437186510d6e 0x81c44588710af2))))) (q (q (q (q (w 0x15e406d80ed02fe 0xf7c4d840db9106 0x14043ff85331032 0x178c23e86570d32) (w 0x18e411183010cda 0x15e4445860d1c76 0x1adc2e982930616 0x172c01987fe81db)) (q (w 0x1fbc49c42078df6 0x22140098b570b86 0x81c443882f0ffe 0x117c15f83ab18b2) (w 0xd2423c83c708c6 0x36c1fd8b4f0d4a 0x364c1e9895c8027 0x1a941a487fd060a))) (q (q (w 0xdbc1f7846e840f 0x206418585d30872 0x4c103853310e2 0x36c5a786b707f6) (w 0x4fc46c40139106 0x4e06d80130a16 0x1ffc4418c2b10e1 0x180c29d84031116)) (q (w 0x18740bfc17f04aa 0x15e435b80130ca2 0x21c2009c0db169e 0x38e407687ff0066) (w 0x15e437d888b1106 0x4c06d8349169e 0xcc328817e8067 0x15e435b80130c1a)))) (q (q (q (w 0x25aa009c0db169e 0x126409c800d01f6 0x23a418f83690282 0x4e35b80db0026) (w 0x2bbc32c800916ed 0x135431184bd056e 0x156c37288450866 0x169c32b81a30e12)) (q (w 0x273c2bc850b0b22 0x264fd86b70c52 0x2aa019c61d0911 0x8145bb807f00d2) (w 0x10e45a788450602 0x24221892b0896 0x2fcc2d389fb139e 0x1adc314868f1366))) (q (q (w 0x2628580330ab6 0xa0424080270155 0x282410284b30866 0x254c0ad88451236) (w 0x2426581a30dca 0x128432b87090ab6 0x27642d38bf31366 0x18a44fd80330b22)) (q (w 0x15e400989cf0d1e 0x201a004c50b0d6e 0x2b64595401382f2 0x31fc442807b110e) (w 0x3fc093800d01e6 0x21843ff852f179a 0x24352850b0d6e 0x218400988708067))))))) (q (q (q (q (q (q (w 0x1f9a034c6a50012 0xfbc41784d305d2 0xa544308819172e 0x14cc1c980690ba6) (w 0x1b041fd80330292 0x197a019c0090d6e 0x27cc0f0806993b6 0xbb406e87e7105e)) (q (w 0x221c59c8e3505c2 0x2d3c3ff850b14ae 0xb9c05b407b9032 0x76c59c8e350202) (w 0x100c083882e80ff 0xf1c03d8e3500fe 0xe5c3ff88710a66 0x240198b4f0d82))) (q (q (w 0x2cac295407f87f6 0x220c019807f0872 0x171c1ab84c28067 0x2fcc0498dc1094e) (w 0x1adc29a81b109ce 0x313c492407f8a16 0x29e412c409383c2 0x3fc093800d001e)) (q (w 0x14bc5e6840d0392 0x236c00e882f10e2 0x3e004850b0d6e 0x16e176805b1ab9) (w 0x4f429a88ef00fd 0x784049800d17ae 0x39428586b71692 0x2854638407f8aa6)))) (q (q (q (w 0x16c1da840314ae 0x1fc3f38a011aba 0x136c262881901f2 0x1bac360839510e2) (w 0x14743ff80010d42 0x21841fd8033001e 0x24ec2fc405b8012 0x11ec52b888704de)) (q (w 0x402d85d307d2 0x1474430800f0ffe 0x2428586b70df6 0x232007c3fb0066) (w 0x126c3ae87350e7a 0x3741da8a2d05c6 0x13145ab819f00f6 0x1a840408a7914ae))) (q (q (w 0x2d3c3ff8c1f110e 0x2df43f3405b8a3a 0x27cc11a8c9100f7 0x24ac02d882f13c6) (w 0x131440c80f907ea 0x295c000831f0d42 0x243ff851d183e 0x23a4438405b969e)) (q (w 0xcc1fd800f00b6 0xce084826a801f 0x295a007c00f1105 0x3c004860d0912) (w 0x286c461888680b7 0x142c00488611662 0x18a424189cf01fe 0x16e02d800f0d6e))))) (q (q (q (q (w 0x142c03fca1b1661 0x11fc29d8400811b 0x241c22f88850806 0x704046859109be) (w 0x1adc3148009078e 0x1a3c4e78139001a 0x20bc5a787ff0a16 0x1564445805b035e)) (q (w 0x1e0c598408d801e 0x273c09c8439092e 0x260a049c50b0d1e 0x31fc598864b09fa) (w 0x24c438808d12a6 0x16c5a78139001a 0x3c4e7868f0ab2 0x2628586c10012))) (q (q (w 0x2f0a007c1f30105 0x21f202dc50b0676 0x2360e481bd1cae 0x167425385611115) (w 0x2f0a049c0090b46 0x38fc44e40ab81de 0x1e8a05bc3c7078a 0x1f0a06dcbc30196)) (q (w 0x280a06eca570a36 0xf4c06d40ed878e 0x129c28580ab1032 0x24c00485a30b3a) (w 0x6f441640938ffe 0x1ffa055c48f102e 0x1674253809300b6 0x22049c0090b46)))) (q (q (q (w 0x70c3d440db9382 0x2404980db0df6 0x2600485931106 0x9542d78bb311cd) (w 0x188c11940938c3a 0xb245758bf881b7 0x109c24f85388203 0x20c3f180ae820f)) (q (w 0xfcc5fa40af83c2 0x20c3f280ae8213 0x317438340af861a 0xae421d415b883e) (w 0xfc408480af04f6 0x2232084c3090aaa 0x7144da41798012 0x1694709417f8622))) (q (q (w 0x4fc27b809513ce 0x215c471419f83c2 0x37fc19c41a39456 0x78405741bd866e) (w 0x70e16083da815f 0x71635886270d89 0x178a0e4c3c517f5 0xddc36642058c32)) (q (w 0x88e4a88860840f 0x2032119c441133d 0x1eac44342599696 0x27ca137c88904d7) (w 0x784288859f00d2 0x7fe0ff88c080d3 0x1f5a13dc2f51b75 0xbfc3da428183c6)))))) (q (q (q (q (q (w 0xdbc1408437027e 0xa561c588708527 0x4fc17f82f30465 0x8ce1b786bf0502) (w 0xa061df83d10eb9 0x197c34e8041182d 0x239a020c1b117e6 0x239450280e381c6)) (q (w 0x3cc63f42b7825a 0x34406c8a7a8573 0xdd404942c18626 0x276329809c8127) (w 0x239a16cc2d90505 0x37e0b6816901be 0x16e2173c23d13f1 0x4fc02042e98af6))) (q (q (w 0xbd64c38cee8083 0x2eea180c509105d 0x2222182c00d0262 0x98414643099212) (w 0x259c7254261850a 0x1a418389948673 0x4fc18040698b3e 0xe3c005856501fa)) (q (w 0x222422a86b10f56 0x1aac248400b8612 0x266c00588851116 0x2e44683091112) (w 0x1aac2ac84911115 0x22244cd8883110a 0x2e446800b0612 0x222a180cbbb0f21)))) (q (q (q (w 0x189c19c8885120e 0x1eac550890f0a82 0x2e44483090016 0xde470d81a50b69) (w 0x142c0d38b4e860f 0xcfe09986b1034f 0x1ac41c686270d95 0x21b40e4882286af)) (q (w 0xc1c3df87a31162 0x2f0c06580ef1c9a 0x2ef43938bbb094e 0xa5435887ab0a16) (w 0x22aa183c5c1025a 0x247c41043779126 0x247c40a4379906e 0xde61bc8c4d1056))) (q (q (w 0x22b443782e71079 0x159470b83790717 0xddc43443798f56 0x20ac20a886c86ef) (w 0xcfc1c58377189a 0xa542d887ab06f2 0xc02183c30706ae 0x27ec364815f02c6)) (q (w 0x220c28586b1092a 0x242c4504163860e 0x20ea183c8691156 0x24a219fc23d13f2) (w 0x1aa417388350426 0xc1c4308313067e 0x2a8419c8627052a 0x150448788db126e))))) (q (q (q (w 0x222400587ab02c6 0x58e2e382048017 0x171c12a86190c05 0xb9e18b8b02840b) (w 0x1c82027c1d9009d 0x334c2a3430780aa 0xbfe17f8298862f 0xbf219cc30b0ef5)) (q (w 0x239c0b242fd861e 0x1c4c15d8986867f 0x1ad4260865d11c6 0xdde5ca892486af) (w 0x9e21bcc3750c3d 0x187412a836111fe 0xcfa1c5c3750d7a 0xdd409581df01ce))) (q (q (w 0x1b544ad438d81de 0x38c426438f91c6 0xe5e1ba81eb1bbe 0x25a2092c12511cd) (w 0x4444c481550b9a 0xe762b9817d0626 0x1ffa1e7c14b0a51 0x2c4404295852a)) (q (w 0x289c19886768017 0x23ec4758c2c8663 0x26c18443ef8ae6 0x189c533409b8016) (w 0x81c430809b1112 0x218204dc8890c4e 0x2079cb2 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8412152194057900466201),(2,20106683061887274378684786537658572824),(4,17114521721),(5,8053768245),(7,7563957790077264994440),(8,17593863946245),(9,37783211800346478231494681),(10,802221719743082816760656986121),(12,405366852517666837),(13,16979533911),(14,12953264180),(15,14429528197),(16,64986515060305552884154408),(20,846777896961876020),(21,887310291930628229),(25,247715023881969672),(26,34088551882759),(27,11602018592498214711982074808562220610060055461912),(30,1031410636598706216),(32,569519521387219274613153587241),(33,69823915704946625596334120),(35,9076694405056833142919),(36,9408879935012694573097),(37,968380033025499176),(39,436862909226819591),(40,299612925304902570389738430493),(43,2040001),(45,118211258556468),(46,2109489453416436832292743151665156),(49,79723788034088),(50,84121834545192),(51,42373564366741046240971477182202290228),(52,569518614692823025249540030609),(53,84121834528808),(54,84122371432488),(56,648593671881523241),(57,12953510009),(60,9298167939327006572692),(61,5313130703326477074440),(63,127008694264018),(64,100609676443681),(65,7563957791726800871560),(67,2576081440877856162699231914672132),(68,571992890830938144),(69,140204712927415),(70,864759304685887519),(71,140204712501300),(73,1040449723704746024),(76,8301967165713808564359),(77,65974254764057),(78,1040455223410811033),(79,19647295278696244109811718),(80,113260906135695),(81,9298203973619302105199),(82,2089303610390326816050881071562756),(84,7674552683927042113669),(85,864778000343506977),(87,8043496574799511093288),(90,252559415088166876883751968787),(91,1008859097451700277),(92,4021840612566875078672),(93,140202699120797),(94,247725469846462489),(95,127008962437172),(96,1040457422702567571),(97,463922444504342535),(98,127008962699471),(99,68726724927517),(105,1823973793681547270),(109,8596957448203126874152),(110,981897426829647913),(111,6789122481387425939496),(112,828752501658509364),(113,84122639867944),(114,968361341596360756),(115,100615985537171),(116,10000425012),(118,864776898751209525),(120,6936804518167793008680),(122,828746453270700084),(123,1108012517094187048),(124,10537312308),(125,10000310324),(126,1108011966599970950),(128,2515318391687267378469721501564948),(131,172884214058024461204248386799918320517152),(132,76471679254501109278056488),(138,309516445471715248288376889361),(139,247725470047789063),(142,8486529200182671515712),(143,151045309478398148029513392132),(144,12483698833),(146,824242854582886440),(154,232759023551496071958751133700),(155,968361341193601156),(160,968374534258720808),(161,57732923226604486394003590),(162,122601385639958),(163,1148544913942167745),(166,314474553374898509820704751645),(167,631411082262931280449613537425),(168,123708011634809),(170,4279883343370335207429),(173,572008833413980207),(174,689133765310586932),(176,68723436593188),(177,1062976521021718568),(184,36874525164759746403885085),(187,7932901679850490855571),(188,14429438073),(190,51682885181459),(191,64986515060297305875529779),(192,344401981046658782732799406614358105686163),(193,69825297080375),(196,1139537163924217958),(197,314474553374592230958364270600),(198,1139528365683712054),(200,139102583201888),(204,3210048755436209037334),(205,427876601297051668),(206,2535600811265627016910479632441369),(207,7933032297433958424721),(208,563005483926429749),(209,2576121063724932458377539727228959),(211,628947897159989198900681711766),(212,1139536064412590180),(214,19345137664825822487609374),(215,123709488029855),(217,314463066513378650913555816466),(220,30829416361257694270636036),(221,292763116058697757),(222,2515306012287058983098861083656212),(225,4095636594410358448172),(226,16711868456),(228,4685909879623900373021),(233,53331481567249),(235,819690320177823768),(243,20771641853315656758220412800150503448),(248,123709488111775),(252,2576175541247168623990706113273909),(254,1148544913942257870),(255,8301863579623441440808),(258,9076870067985376010280),(259,6715186853315105792025),(264,57430765657760713921446034),(267,16949705630576475990890531720144289813),(269,5922750837791199965689772211765252),(270,8560118007649551155240),(271,14646962521644497838084),(272,95118829191208),(273,819718907882807316),(274,90718635196456),(275,125905154768936),(276,127008962027560),(277,125905692565556),(278,125905155432500),(279,70126147164355527891656745),(280,1026915284114505769),(281,7932969247039175237672),(284,103912372674681),(285,68727664508981),(287,2555883222985489329609869976092716),(288,571987392802971655),(290,463918594066161671),(291,62568405139633267327148072),(293,30829748465705265861550086),(294,100617059360808),(295,96218475716648),(296,1040432680737505320),(297,100616522227752),(298,127005875298344),(300,1143996227424321560),(301,562985691710201881),(302,562980193548214313),(303,1035923583015108649),(304,574473698252265859756737200168),(305,9150449853405432553513),(308,4280131070491999150116),(309,2039910),(311,983142),(312,563017031751729197),(313,9076816011044274528403),(314,1013416031312617512),(315,74357719601440902302318798),(316,609136623815170812868958421032),(317,52896408282395678191190056),(318,77077581330136376671658009),(319,1148545463831027751),(320,1783494176009527342),(321,6789194543930004275240),(322,8560118009300832780328),(323,8449401510561984184360),(324,35062058795060036347797551),(325,8560118009300832550952),(326,8560118009300698333224),(328,220455974060076),(329,69823399051991874014519336),(330,16710631448),(331,1135011021691519029),(336,4280113054993776779309),(339,68727261847605),(341,4095636603756207259692),(343,14905261975772418277405),(344,1026924629963341877),(345,8560158545545769582632),(346,70126220505415531740192793),(347,7932969247588931018792),(348,125908511039621),(350,30831187361287559513964575),(352,1744440747103600553310448817184774),(354,572013781216280623),(356,544965795038658580),(358,4686035996358533046294),(360,309521582225744394256581361688),(361,2576168107864461350941290377101356),(362,609136020495963651069638131753),(364,72240106916522970995294248),(365,38388006918205595376345110),(366,8560329705974398378119),(367,66463874530453079755141772745992626194),(370,1040449725315408017),(371,11145243568082269506533571274412912301757383778308),(372,572010484358971423),(373,292766964148019217),(376,544994935452770340),(377,106114751782952),(378,9408911456361258533036),(379,455612413013654104781242163253),(380,12952436760),(381,869298094524981408),(382,1148524020133732497),(383,869296994543583272),(384,9076779987195460239508),(386,74356870952121120821756036),(387,14941975299592166645766),(388,983104),(389,12953460776),(390,11879456808),(395,628941247698974383220416831638),(397,9076667382909312073768),(398,3837386691975785865248),(399,12282388532),(400,12550823988),(401,12013690932),(404,252566065176379990021716885508),(405,1040449171868319797),(406,2353007120167293719528285115981830),(408,4612172464368526991381),(409,472950223541218124266982146088),(412,1148524018388901928),(413,10268876852),(414,9335083923479846879284),(415,55616491349509745386078248),(416,846777896961998900),(417,828760198978109492),(418,846774597487591476),(419,846777896022474804),(421,563013729458167840),(427,42373828151970583349088097605146591276),(428,74357461333504272507281448),(429,855785096552431766),(433,1148524020133584948),(434,16980295801),(435,490925348289355796),(436,101717106917416),(437,101717107744820),(438,136901614297140),(439,106115288719400),(441,4685941425712012869679),(442,101717107744808),(443,140200685854877),(444,69822218280196380820168744),(445,106115287646248),(446,544971292596740121),(447,136902151184436),(448,101715093651496),(449,2039848),(450,16711360564),(451,106115288473640),(452,119990351956544902012280852),(453,1040432129505411112),(454,824246153520554024),(455,2535588429749281986931147023941661),(456,247727118711201811),(457,9150418326556760252457),(458,9150449853405433364521),(459,1013410532143865896),(460,1139537162514931817),(461,307028474806638644704122732566),(462,2576153252886295267347031126351897),(463,4280086022948169146423),(465,9298019304593834606645),(466,1148544910854660136),(468,8523364137141049639047),(469,4612230989719984775200),(470,74356022284786945529905204),(471,1008893187613794337),(472,572025877991792671),(473,1365185175439756402694),(484,4685909879623900176409),(487,3468379737510098706453),(491,4021840617514879008812),(493,4095636594410358423596),(494,153521189556928375632842383381),(495,106115557081245),(496,11602018577521137802950402254271736206653722345478),(497,842263300809064500),(498,139100906020916),(499,299612622925878217742395580436),(500,106115557072948),(501,9224241334397867106356),(502,140204444147764),(503,38387195238940656766492694),(506,8449410521610939695156),(507,1139511322648936488),(508,7121271975399778410649),(510,1062975421308510260),(520,74357129229057803783757959),(521,572025879065534511),(523,119685685481877322019815428),(530,11601907076523386260282246582388973902051986882585),(531,572025876515348512),(533,118211392823431),(534,38083487868852574695555102),(535,31435797944126655579889693),(536,309521583406448604964677025821),(538,1107991623486570536),(541,106115691282591),(542,1148544910853832744),(544,105015642783903),(546,16980574295),(551,1148555909259911376),(552,8707908163813708087502),(553,9371806280889344049310),(555,8486470652292165214248),(557,31435871794158843229233184),(562,1148541612319826077),(563,563013729055580180),(564,623991906020791995925702058141),(565,571987392601514009),(568,828752501322186803),(570,9408708772937080242216),(573,127008962355252),(574,127558718431396),(584,572025879937949749),(589,1819489987478298665),(591,38388007003771790145626129),(594,68727731560493),(597,1013416028762390664),(599,572025880273494069),(602,1013428126611644569),(605,1843228),(607,58337386136381010359820311),(610,563013731605815325),(611,572025879065714767),(612,47834259382294),(616,106115154288692),(618,129756265242800),(620,6789194542828612812839),(625,42208120882845048719664514126784438407),(628,74962182529262065777508538),(630,1842040971433844782),(632,55616491376532992619085864),(634,140202430881951),(636,1148544913673281576),(637,123709689569425),(638,1117020816129425449),(641,4612231007312976191517),(647,628949711360424896934249136275),(649,9408852893623250985012),(650,7121271975399778410631),(651,7932924198398114988072),(652,4058752127205888040982),(655,16711360566),(656,3579060193706555678737),(662,122060220711062),(664,1108003719121936531),(665,563016477431799833),(667,8486470648441861120040),(670,572025878663061551),(674,9335020881330796134440),(676,55616491349509745386070056),(678,16980385998),(679,76775312954707036444237864),(687,6789203543979815608381),(691,76169411005187946544332853),(695,140204443902004),(700,17114833111),(703,50033617788953),(708,572004985794387999),(710,4685941425715099918383),(711,123710025072799),(716,1139548157161881652),(720,38388007003775639980097581),(724,77076658808251026444042385),(725,563017031751213085),(726,103365100068916),(735,17114603680),(738,216060880781411),(742,53332421566486),(743,299612923607752568314836262918),(744,1031425481684066356),(746,9297861610429302956061),(747,1139528363938881564),(749,609137833884810180351634047126),(750,572025876515356719),(751,128107198849172),(752,16577388670),(754,1139548160517480500),(755,103366375186484),(756,869295894159401012),(759,3800475183379724541977),(761,468430992672694351),(762,3837386693622905561120),(763,4464575992126815543303),(765,9408961002007292469438),(766,172884214037600916159510796999939458318356),(767,9335097450773685444660),(770,47832446869511),(771,314474553374749877838056636444),(772,1148557009911996468),(780,128108608659496),(781,7932946729590055813172),(782,15638257704),(783,69822255308792517060386856),(785,15638241320),(786,136904835899432),(788,135254830145734),(793,4575283464424686755886),(795,8301904129062719234088),(798,9076816018191838306356),(799,74357424422001724364054665),(800,36572035423906712019771398),(801,215419098289421144135301373970),(803,1751930493294796804),(805,1040455223410835604),(806,13503588686185123004494),(807,143617668984422439949571260420),(812,8301904131263286157352),(816,9408965512752537133215),(818,17531453724441157293981700),(819,9408965512754282086577),(820,76473781926588440723759145),(825,8301904132362797785128),(826,1148541614669004960),(827,8389492796),(828,8389287996),(829,1842001386330562566),(838,68727665008748),(839,1148541614467727495),(847,102265185861787),(855,292763114783580168),(865,562985691240636436),(867,562985691509088288),(873,53332153073743),(877,468430991934496847),(879,34088820334614),(880,136901613223976),(884,139103590424753),(887,4685936918815997894663),(888,68727664549941),(892,140202833617049),(895,4685972942113311342617),(896,3763487110844574400551),(904,184665178854596613),(906,184665178586120197),(907,571987391796207641),(908,216055242866692),(909,48854727042712330370368120658547875844),(910,1121500773101920308),(911,213858904293420),(912,222652312633348),(913,224851335888900),(914,119989097514885949906165778),(916,982941922646356913473246666773),(917,3252489),(918,36572035423903963441954825),(919,549710361891531115279700910121),(921,25994783133577488414113798),(924,3252501),(925,1918587496001439842308),(927,8301904132362797957277),(928,1013416031379775540),(929,38385424153325907137044505),(931,135254359744647),(934,3252517),(936,125358419640452),(938,3252519),(940,216057927548972),(941,14646976032994075500562),(942,217707194990636),(943,15302025268),(944,222105241501740),(945,224854020571180),(948,1031448572635545640),(949,1148544913673560104),(950,68727261896763),(951,631412290081838163164841181236),(952,463904850170945558),(953,1040449725516660871),(955,572025878461554743),(956,9408708775684718436392),(958,1134959887018074165),(959,4706091023448653364388929567383605),(961,1148544913673674942),(963,572025880273846332),(964,609133602644441514852582883474),(965,454892702778163205),(966,3318085),(968,119860861976724),(969,3252551),(970,3318087),(972,222657145061452),(973,1824007332880343058),(974,217709342736460),(975,52896666505286962776145960),(977,68723503702036),(978,1783495277937418316),(981,2040039),(982,35061247124809994245414953),(983,16711360552),(984,292760367212527647),(985,4280131071041889673284),(987,1139528366354800704),(988,70126220825214540153864254),(989,69218235035286125534937148),(990,62871669679760696973426833),(991,1134992872366907445),(993,125352446599209),(994,16711606324),(996,8523265057397880832040),(999,287220224957064504802296365062),(1000,1148524020469325969),(1002,391848905400533023),(1005,4685936895723972141087),(1007,314474553190453592580847755289),(1008,628949710769930917195077296169),(1010,119860794851473),(1012,1031442522436575284),(1015,53331481591825),(1020,77075441183528923494252584),(1025,7121298999746991915048),(1026,123709957873817),(1027,37783211800350326656507945),(1029,684615321202122776),(1032,572010484829118496),(1033,184664628830322705),(1043,127008962355240),(1044,119860794851527),(1055,391845606865674271),(1056,571992889958408224),(1057,14610384320107423055904),(1058,12483698728),(1059,69825498456095),(1060,9408879915220948369448),(1061,53332152950815),(1062,828762947488784520),(1063,6789122479188066156560),(1064,7932969247590541836447),(1066,70126220505415531538866201),(1069,13758783636),(1070,53332622417937),(1075,5829635045886955806761),(1097,4686035980413466746921),(1113,292766964819157021),(1114,463924093772251215),(1115,1044961019980455988),(1116,69827377741886),(1117,572025878461472799),(1118,292764215503224854),(1119,7932955736791659372584),(1122,572025878662799391),(1123,968387732626989209),(1124,21103522817663573781386730943262277636),(1126,554662123192514910529805615157),(1127,572017630178107414),(1128,572010482681241625),(1129,51682885394454),(1130,34088551882774),(1131,391847256133115935),(1134,69827377922108),(1135,87421443301508),(1136,8301863582922177691784),(1137,3320765255823988736044),(1139,84122438541352),(1142,455608181404255965171851526174),(1145,1144019320927789214),(1146,833201119059836952),(1147,19647332212725034982252566),(1148,9076811512392851906713),(1150,391843406298685460),(1152,1130504672546816052),(1153,869283249036443676),(1154,84122639171612),(1155,563005483121025065),(1156,2039872),(1158,69823399006939383589814312),(1159,17114800357),(1160,103366442246196),(1161,869295344135151769),(1162,9408708773486836048025),(1163,9408668240540568223894),(1164,572004985123282975),(1165,77078282130749906077515828),(1168,5866771764703707332743),(1169,14631420061),(1170,1687709),(1171,3210012722241076428825),(1173,140200551833772),(1174,725165861937872960),(1175,725163659088871452),(1176,1013428126947205273),(1177,69825498669118),(1178,7932969247039242313863),(1182,9297731023634443018295),(1183,4612230989719984816164),(1184,118207768879236),(1185,631425590848506180246937436201),(1186,689133764974657566),(1188,100615582834820),(1189,139103724937380),(1190,4464404828953904390164),(1191,69827377405981),(1193,10000318516),(1194,10268876934),(1195,828746454143115304),(1196,571992890495352870),(1197,563017031415767069),(1199,86321931657350),(1200,6789122481387425824901),(1201,4095636601008770613294),(1202,571992890025443359),(1204,31133160660864922755940356),(1206,139100905914420),(1207,522450545815232548),(1208,563007134804353069),(1209,572010484829143110),(1210,34088551882790),(1211,562985691710226461),(1214,571992890495377446),(1215,55617155409764655152660532),(1216,130857454665901),(1217,9408974512256620175567),(1218,314466089639593440526574231573),(1221,106115221414045),(1222,1035946124077375622),(1223,218254266122244),(1225,9298230997419579277484),(1227,436871705521209361),(1229,16711983319),(1230,563017031415865413),(1232,571992890830749727),(1233,846777897297674292),(1234,139646366326844),(1235,127004800630824),(1236,14646994047942407692292),(1237,106115557081140),(1239,828760199582089268),(1243,869295886642167824),(1244,53332622417945),(1245,391858252256043033),(1249,247720521641435143),(1250,572017629506822169),(1251,140203236532443),(1252,819741999438700567),(1253,30240126844950),(1255,140202833797270),(1256,69521425950588288814538902),(1257,136904768413748),(1258,4464359792956422692869),(1259,5030513005692728290866909575946281),(1262,563005482785480745),(1263,532352604752062255020540092457),(1264,562982942461566996),(1266,40877493286884628375772194670289092628),(1267,7674624745370176069774),(1269,1126035161940942995),(1270,5866771763054439981108),(1273,67103315912816914783772817),(1275,69827377619015),(1276,292764215905927199),(1277,15101255840),(1279,572024226576769071),(1280,436884902009708561),(1283,623979815286658157105034461236),(1284,14430011540),(1285,562985690770677785),(1286,76775866167856072209104948),(1287,689132116713570344),(1288,139101174472756),(1289,563017027187785773),(1291,1144019871287582878),(1292,963857191877664901),(1294,1837538473331490847),(1295,118210789040275),(1296,118209782145156),(1297,79167588868105),(1298,127008492937366),(1300,8301904129064263073949),(1301,38387490413869084560539692),(1302,436884902143983641),(1303,4612235521357964099629),(1304,292764215100563473),(1305,572025877991710751),(1306,574473698252265853157117050920),(1313,309503145848709327832360493081),(1314,828750302635278469),(1316,69827377872990),(1317,8449437548705657290792),(1318,299612320325443395514253123604),(1319,8523224525002375233576),(1320,69827377963068),(1321,17114603743),(1322,4464566958540355608614),(1323,126451958226985),(1324,139105000005820),(1325,9076843046387410083975),(1326,572025876515299357),(1327,115461875507252),(1328,2535600808242131822202296369053714),(1329,1022418281489924148),(1330,118210654576692),(1332,69827377741871),(1333,106115556941876),(1335,1135012671898640540),(1336,67625804152854),(1337,9408974489714014150812),(1338,1040457421293019176),(1339,7932955736241568268447),(1340,562985690569449504),(1344,1121520017173307552),(1346,17531121683041232512786438),(1348,9335178530960208158913),(1349,68723503702052),(1350,69827377872958),(1351,9297978754048064987190),(1352,563017030409134125),(1353,9298194926832661831741),(1354,138548934615101),(1357,1108005919286091926),(1359,572025877991768095),(1362,571992890360979485),(1363,32946549349750620708782124),(1364,19275915559573569869821912760382242852),(1365,1144014365272825887),(1366,702629719711604764),(1368,138553766912117),(1369,125354258776196),(1370,100066161860671),(1371,562985691240456221),(1373,86867928866881),(1374,828760199649271860),(1375,2068937015120757474300021983723524),(1377,1787959290313760772),(1378,17114800360),(1380,495452590638030889),(1382,9408623198495705374772),(1386,869295893689606294),(1387,711638568502304823),(1390,34088551653395),(1392,118203875909655),(1393,69825498669088),(1394,292764215704543254),(1395,1148524020200898612),(1396,391851654649405465),(1398,292764214429425683),(1401,463906499438460975),(1402,562979092895604761),(1403,3837386676580274069545),(1404,572017632325591071),(1405,122609976574111),(1406,1139537714687459534),(1407,69822679752751),(1408,391843407506776071),(1410,563017029201076269),(1411,572024229395554366),(1412,69825297080351),(1413,563016477901758500),(1414,1148544913942167758),(1415,15052980061144839979040),(1417,3579060197555785949209),(1419,38083524784860919274766366),(1421,12953002038),(1423,4021840609816753848364),(1424,136903627317300),(1426,828760198978150452),(1427,69827176046639),(1429,140203236507838),(1431,15100805279),(1432,1843406),(1434,3800421122591875735577),(1436,436884902009765913),(1437,2072604),(1438,4612230989720119058468),(1439,14456672959355533238530143528209760260),(1440,2361444477154332344336),(1441,572024229395554336),(1442,1108009218089869462),(1443,405368501919383568),(1444,9408636702147627589684),(1447,122060220588185),(1448,1918587497101152796676),(1449,4686035980413466574877),(1450,108312969494662),(1451,562985691508899871),(1452,468396903785209861),(1453,14942047361034562379782),(1455,3837377657284981891077),(1457,609136020496080732015968829588),(1458,572025878662856735),(1459,81915763957782),(1462,8486502191235196960902),(1463,1044961022799061125),(1465,69825498177565),(1471,828750302635262087),(1473,1044961022799355956),(1475,127008022913159),(1476,824246153117843588),(1477,100615985488004),(1478,135254360244374),(1480,100616321048628),(1481,1031424930250530868),(1484,53332421566496),(1485,53331682893849),(1487,238708374383042582),(1488,436878302859436054),(1489,436884899660742676),(1490,140202632265903),(1491,140204511650014),(1493,140202833731774),(1494,16712122597),(1496,950360687451996212),(1497,968375087236694163),(1498,1148548761964232863),(1499,140201625632927),(1500,572025878663061566),(1501,1108003719927685270),(1504,4279883343371408973829),(1508,127008492937414),(1509,571987392802840601),(1513,436884901674221599),(1516,1139538264443338916),(1518,4686035998007800373303),(1519,69218234859628143518851122),(1522,58337607600936672474431647),(1523,572025880273494045),(1525,69825498177561),(1527,292768064666312729),(1528,571992890830741529),(1531,38387859348748908074704921),(1532,544968543952085012),(1534,571992890830938160),(1537,571992890495377430),(1538,1108007568822427783),(1539,436884902144081949),(1541,53332152680479),(1543,15101280462),(1546,4685909879623900274705),(1548,562985690569318417),(1550,1819489987679600669),(1552,571992890495336480),(1555,8322490455),(1556,1040455223410417811),(1557,4612122903329531928601),(1559,1112490274037334068),(1565,38386715538020300621275180),(1569,391842306719981593),(1571,68727664451629),(1572,127008961380404),(1573,68723033915437),(1574,4685936901221664596009),(1575,631411987850383259507547480116),(1576,572004985794191385),(1577,4686036011199792324653),(1578,562985691710218269),(1579,292749920375586836),(1583,563013732343971891),(1584,68723033743380),(1585,572025879937949725),(1586,140195182403647),(1590,4279914871318385139757),(1591,572025879535558743),(1594,53332152672281),(1595,3837138962656239230993),(1596,69825498636320),(1598,572010484829003801),(1601,9297870651718048931895),(1603,123709957546129),(1604,544996034964398118),(1606,4464566959640202780692),(1607,463926291520200745),(1610,6165973851538228195355205413535749),(1611,463926290647785513),(1613,47833453633555),(1615,33539064520742),(1616,572017631654305817),(1618,391843405828882440),(1620,4612235521360111845453),(1621,47832447107091),(1622,423386197419933721),(1626,69824827285535),(1627,572017629976780822),(1628,423386198426509337),(1629,38386900045993434027507756),(1630,391848903789715464),(1633,139103656787996),(1634,30829305680793252013326340),(1635,1144037465621381278),(1637,1475820599486753849348),(1639,4612230984222426505236),(1640,3800421130838347161625),(1645,572013781216305199),(1648,257507245719818253582884552710),(1649,8191322730618124664967),(1651,4464575992129365925929),(1657,391847256133115929),(1658,572004986935042073),(1660,140203236565158),(1663,463904850171043881),(1665,1040449725516685447),(1667,1026853704080728105),(1672,69827377963116),(1675,51682885427219),(1678,572008833883758630),(1679,38387232159450402621153321),(1682,38387232159441056772317225),(1685,126457663250599),(1687,828750302903738518),(1688,8523409190179820527769),(1691,2089231806845364757556692634509333),(1693,572024229798355023),(1696,68727262249051),(1697,1842020078028251140),(1698,391843405828792327),(1699,30829748429675369062522886),(1703,554003234286264358),(1704,436896996973273119),(1705,240189082819664412155060797484),(1710,436884902143926289),(1711,391835709247488007),(1712,98531291680769657035685929),(1713,906210194384828244073138995238),(1718,423386197420032007),(1721,74356059178275094828253334),(1722,468400752277233669),(1725,314454301432251563378183651334),(1727,140203236565190),(1732,725166961448943632),(1733,2072672),(1736,140204511649982),(1741,98530332310453589293457414),(1745,1819489987813892140),(1755,725163654659670032),(1760,125908712800453),(1761,391830211957825556),(1764,140202699489439),(1765,454899300049502253),(1780,140199477895263),(1784,463922444504784918),(1788,391848903789715476),(1793,436871705521192977),(1794,140201625485471),(1803,16711606425),(1804,436900846203306001),(1807,391835709717291015),(1810,68727665008700),(1813,1044949476652220591),(1821,126459139006569),(1829,16980328654),(1830,2072782),(1833,139091777888277),(1834,122406949154115208255578133),(1842,69825095983126),(1845,571987392802971689),(1846,14942101406429315383300),(1847,7084261362870419718199),(1848,4095636590562067726380),(1851,454892702778236933),(1857,2068961777548874065597864459100166),(1858,463901001746030614)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2728312 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26c0058b3510c1 0x17743e743f184de 0xc2463e800a87e7 0x2eb444243fb9b16) (w 0xf1c4ee809a8803 0x22241f886b30802 0xfee18483fb1116 0x2eac32b89811255)) (q (w 0xfee1fd888c8803 0x206220ac0d518c1 0x222c20a8433924a 0x13d45db84a70ac2) (w 0xfc61f883fb0896 0xfc41fdcc0b105d 0xfc618481db0016 0x7bc40c8a230d5d))) (q (q (w 0xc2404d8b2f0ab6 0x20bc62184ba8137 0xfc400588830136 0x26e44482950017) (w 0x222400587af0ffd 0x2e00587fe852b 0xc2643086dd0cd1 0x103c14a8cff04dd)) (q (w 0x2c28f888d0136 0xc24445426f9112 0x385c3d7890f110a 0x2224137826b0016) (w 0x243c6838860852b 0x9bc0058e170f5e 0x26c14a83c71112 0x2c4c28a4c8017)))) (q (q (q (w 0xa3c1248c9e8137 0x1dd438c83d90ea6 0xa8c1cd86470206 0x1d746a3821e84df) (w 0xa5601a8d46843f 0x23540b98ac30e89 0x60c20c83a10ada 0x25bc00b88d10db2)) (q (w 0xc4c19b80cf01aa 0x8120b9c00b0d4a 0x4fc3e442058d7a 0xe6e0b98a428613) (w 0x208a0c4c1891155 0x2c5c4d443a18bae 0x1a941538c4b0eba 0x203a1ecc3130016))) (q (q (w 0xc2641088150612 0x2c35284670c9d 0x1056126835c87e3 0xbfa221c5591129) (w 0xd74236832505e6 0x2ed217fc36f086e 0x317c19b4325887e 0x2a23cc00b0d4a)) (q (w 0xaac546437d86fa 0x21ba244c1ad1172 0xea2247c8630012 0xa1401082dd0d36) (w 0x1874185836f0566 0x2444a402184aa 0x18bc3c342b39162 0x193216ec00b07a2))))) (q (q (q (q (w 0x24921b7c7cd0f4a 0x2441e43a9818a 0x2443944959062 0x2444f449790fe) (w 0x1a940094499911e 0x10c23440138016 0x11a61df81728087 0x2a32250c3131a6d)) (q (w 0x21b2251c6490846 0xd9c23c418d831a 0xa8c164436787a2 0x1142151c00b17f2) (w 0x3142e386350aa2 0x31b45fe44518c3a 0x11e61e1800b0d4a 0x10640b083dd06a1))) (q (q (w 0xf744b744b38626 0x103c6018a5d0d86 0xf761e3800b0d4a 0x1afc09c83271ae5) (w 0x1b4458289728273 0x12e60628afc896f 0x295416382c31519 0x12f6368800b164e)) (q (w 0x13cc3c184010091 0xe7a024cb0d0c2e 0x1d4c3ab85c50f36 0x2b744ba80350492) (w 0x60c20c81730ada 0x2fe20b9c00b0d4a 0x3545d08e77023e 0x9ba08fc3130016)))) (q (q (q (w 0x2fe43c581bd006a 0xc4c00586a50592 0xc541de83368307 0x5620dec00b0d4a) (w 0x3545cf802f805e 0xbe01781528493 0x227a18ac443111d 0xacc18a80090ab2)) (q (w 0x5644ea8cca873f 0xa544be44018016 0x244484295881e 0x7043d84443914e) (w 0x27541c888c88987 0x73c08f81bd0492 0xe4600582c90626 0xe440c181730201))) (q (q (w 0x1dc0c741018016 0x10043a287a502ea 0x2c5e581cf0712 0x207c08487ea80ef) (w 0x6d40ec8877106a 0x1dc13789d50432 0x107c12086d715ba 0x40414789ff02b6)) (q (w 0xb245fc820b1296 0x394c0058bcb0626 0x844304077910e 0x1cc431402190e2) (w 0x2c03b802110e6 0x222a010c88b110e 0x8601080779b16 0x84080c1791101)))))) (q (q (q (q (q (w 0x2cec44540218016 0x2a010c02106fa 0x56e440810982f2 0x1dfc11a85690f71) (w 0x6220b9c40f12fa 0x8428e81758656 0x394c15140218016 0x60e039887082f3)) (q (w 0x906005818f90c2 0x27cc2aa85a51c95 0x2fc440c87e7105e 0x9041e1837d05d6) (w 0x2c004888d0536 0x86010817910c2 0x29da0bcc309102d 0x8444542418882))) (q (q (w 0x252a010c00b02ea 0x323416488850416 0x844438e530016 0x2184039800a8043) (w 0xdf459d40218042 0x222c010887102eb 0x272c3968ca48043 0x6ca137c00b0222)) (q (w 0x6ce2b981db02fa 0x1904151810307c1 0x2e840e78249037a 0x159440c80d5023e) (w 0x21c41cc831306e6 0x223458d800b0bd6 0x2c44088710012 0x5d4005801b0042)))) (q (q (q (w 0xf0c1db84a08043 0x1282081c31315e6 0x117c4b7829d080a 0x1a941f3810308c6) (w 0x2c1898af303b6 0x47e2b283a08207 0x362a0bac01b0629 0x41418340218042)) (q (w 0xbe0a98159005e 0x2492010c0211115 0x7640dec7e705ca 0x27fc5fc82810712) (w 0x14cc40c829310c2 0x20bc00586d110e2 0x206a124c881110e 0x924010417982f2))) (q (q (w 0x43402781bc8493 0x221c40c882f043e 0x11a462985331102 0x8400586d113fe) (w 0x21820dec24901ae 0x2204438882f0466 0x14cc0de8179043f 0x5e65f580210016)) (q (w 0x2c35284670bf9 0x27dc1e78810837b 0xa9c21242338ae6 0x22e465481bd0466) (w 0x26c2b9853d18de 0x1b44352817918ea 0x84257800b0042 0x2440d409b8016))))) (q (q (q (q (w 0x26c0ad4179904a 0x35b42ba83d88493 0x33c4e582c3198a 0x2934679811101ae) (w 0xf7a147c00b0626 0x249417f86970cc2 0x218435a884903c6 0x223440c882f134e)) (q (w 0x14cc147888710e2 0x8404d82490016 0x2cfa147c24918ea 0x29344ea8405019e) (w 0x76c1d58c2b078e 0xa9c21642938016 0xafc63a82930537 0x76c6158b390756))) (q (q (w 0x26c124828f078e 0x26e00580210d4a 0x92618581e308e5 0x22e456e82df12e9) (w 0xed41248403151a 0x20bc250829113c2 0x14cc35288711032 0xc4c16288c50da2)) (q (w 0x404005846918a6 0x2fac10f42498016 0x2c12485331032 0x2c08080210136) (w 0x926257800a843f 0x2c010821f0202 0x263c1408a50843f 0x32a41ce81bd01ae)))) (q (q (q (w 0x12bc63a817d1172 0x1b44377853d0ae6 0x16ea147c00b0d4a 0x20ba148c5710db6) (w 0xa4e43888190ef2 0x2c35288d302a9 0xa4e149888c853b 0xa4a151c5f30da5)) (q (w 0x14cc3d182df876a 0x13a172c00b051e 0x2c3c06b867b1a86 0xb7c33b404f8fde) (w 0x16f42b58b47095a 0x14cc148804f0b6e 0xa46172800b051e 0x2a2c33b82a50171))) (q (q (w 0x13c14983b50b7a 0x183c172828f0a66 0xcb2027c00b0522 0x1a1c33f8a1305be) (w 0x13c2b888b50186 0x14cc35282910c1e 0xcb2027c00b051e 0x38941978a71090e)) (q (w 0x1a9414983b51616 0x18b44b440c38016 0x35c061823f0662 0x2c35282a7019e) (w 0x8fe2528c46819f 0x183c2e182a3019d 0x52c2e6823f0186 0xa3c29982e5009e))))))) (q (q (q (q (q (q (w 0x26c10f80210016 0xa6a027c21f18ea 0xeac63a8103057e 0xf1c0ed8c2b1672) (w 0x26c10f828f009e 0x13e010800b0d4a 0x20ba04dc30b08e5 0x2204061c87103e2)) (q (w 0x2182067c04f1106 0x220c081c87102a2 0x7c60058a4d0297 0x187404d80431315) (w 0x221c438882f1032 0xc40ab81b51106 0x107c20189cb1a8e 0x33cc0888c530832))) (q (q (w 0x7c406a800b0dd6 0x272c16183d88063 0x52c67981110062 0x13c01081f101ae) (w 0xb9a018c00b019e 0x336c629841902aa 0xc4c67981110bde 0x10e368800b0d4a)) (q (w 0x26e4ce862d0f65 0x10c06bc14b0015 0x272c12183d88087 0x1a94189811102aa) (w 0xc402180d70016 0xc60278021019e 0x10e0058bcb0205 0x404018804f1106)))) (q (q (q (w 0x121c32640cf8016 0x1d844fb87d30e42 0x32e414e8a130ec6 0x1a1c283841b0846) (w 0x1b4467a8a9f0b0a 0x6640ab41f18216 0xe60858d450072 0x6660058abf1499)) (q (w 0x66c0df817d1995 0x2e920cdc8fd194a 0x284c39f867f028a 0x223440c84a10616) (w 0x33cc201831310e2 0xe40cc819b1106 0x20fc05e8155083a 0x7c406b831319e6))) (q (q (w 0xc4067810b1886 0x13c010800b0d4a 0x148c087848a8063 0x12742be85051cca) (w 0x223427c882e8073 0x35425d40bd910e 0x20642328860819f 0x37e41be888d105e)) (q (w 0x92444180cf0d86 0x35e0108031009e 0x220a085c3c717e1 0x88a067c04f019e) (w 0x42c440882f035e 0x33c1e3800b0d4a 0x220c010803101ae 0x2c06b8101009e))))) (q (q (q (q (w 0x6bc085882e8063 0x4e440801310c2 0x4c44080430185 0xa02009c0210062) (w 0x99c3a140438e52 0x11a4021404f87e2 0x13c16440438736 0xc4c5e08c531cd6)) (q (w 0x2a9a027c00b0d4a 0x34ec64782691266 0xb740b08489035a 0x1b443528213097a) (w 0x169449240cf8016 0x33c44283a90082 0x21c4430843703c6 0x14cc40c8881105e))) (q (q (w 0x1060058883095e 0x39ac6298043009d 0x2fac02040438016 0x8400988830086) (w 0xf1c1f940138062 0x357c1b3800b0d4a 0x106005826f0206 0x21c40a883931315)) (q (w 0x10406a88190492 0xc4009800b0d82 0x52a020c82f0042 0x16c40208c51196a) (w 0xe2020c00b0026 0x32a41b789630f26 0x31bc2b9828f0466 0x2c36886a50a7a)))) (q (q (q (w 0x10c5f588b9037a 0x220c29e85730366 0xc401080130082 0xe600581010027) (w 0xc41098af50975 0xdf425d40418042 0x1244438b350206 0xc44468041110a)) (q (w 0x2c00980390a3a 0x2c1e3819c8083 0x10c1bb88708087 0x14cc63a8819105e) (w 0x84005888d1106 0x4c01c80410062 0x1a945ef40138ffe 0x4bc24940218016))) (q (q (w 0x29d41ac84df0716 0xc600986bd040a 0x82c0b1862b0f0d 0x2c35283c7066a) (w 0xe8c32c40398626 0x4c185855b0ce6 0x10e2278ba68083 0x340c006855704e5)) (q (w 0x8a4413850b0532 0x1aec2e380f7018a 0x19cc2298658809f 0x59a067cd310616) (w 0x4b40f58c2911ce 0xe1c06740d58026 0x35e10089fa819f 0x18dc32c82b10a9d)))))) (q (q (q (q (q (w 0x2182085c3870616 0x4be009810f8126 0x52455282c11299 0x103c01a83130026) (w 0x157444541458016 0x3fc2468b45094e 0x9240978c0302e6 0x1172097c61d0d76)) (q (w 0x2aac4fc80350372 0x2d410c80d5107a 0xf1c361896f0196 0xc4c6e580090d4a) (w 0x2742a640b58016 0x110c24780b50566 0x2c0098093025e 0x33c14b8658813b))) (q (q (w 0x2c00484b50616 0x1bac43880130126 0x8042ac8566816b 0x142c4fd88f9125a) (w 0x4c04986bb0026 0x221c440809d016a 0x1ac4b0409d9106 0x4c1ba80df1292)) (q (w 0x4c09688cc816b 0x13cc2cb8042819f 0x220402788868087 0x13e441809d0026) (w 0x222a04ec3b1105d 0x13c005801b0492 0x155c2c7880481ab 0x21c4085801281bf)))) (q (q (q (w 0x35637d888301aa 0x218400983a51119 0x271c4c18c0e8217 0x1874005801b111a) (w 0x356027888301aa 0x32c07787bf17f1 0x2232097c0130016 0xe444541558df2)) (q (w 0x13c00d803110c2 0x21c2018c00b01aa 0x2c00d88270082 0xc4027888301aa) (w 0x223402181fc8063 0xc444180d50c32 0x5a4071816c8063 0xc444340398026))) (q (q (w 0x4cc486816a8063 0x1064aa886106ea 0x10e009810f1101 0x42c2b9837910c1) (w 0x10c2f580310026 0x52421881e68087 0x1b0c10b800b0026 0x4c0a48b3d0862)) (q (w 0x6c445800b0062 0x13e021800b0bd6 0x40206ac2bd0061 0xcda027c00b009e) (w 0x2c35283350766 0x2a071c0130292 0x15a45128895023e 0xedc14a82c70e0e))))) (q (q (q (q (w 0x11e44ac803501c6 0xc446a80ff0392 0x10c20783130bd6 0x13c00584af009e) (w 0x43c00d893c821f 0x2c2f58031009e 0x309c0ad40438086 0x1d5438d404f8016)) (q (w 0x46c071410f8e72 0x35b409a411b8626 0xcd400b80130292 0x2c3528313066e) (w 0x15d41538428823f 0x23544e582c3023e 0x5c08787810236 0x5243528335066e))) (q (q (w 0x2c21883130026 0x3a0c4e5410f8062 0x21c209ac11911ae 0xc2c23b41618086) (w 0x15d46b6813482c7 0x58a09ac0310626 0xc421881351206 0x43c1df83d1076a)) (q (w 0x17ac021815b0016 0x4c0b08387009e 0xc2c236404f8216 0x47c4818403076a) (w 0x32d42b984311172 0x42e00983870016 0x13c02188711116 0x2c00d85eb0062)))) (q (q (q (w 0x293a09ac861021f 0xc2c09a838b024a 0x524021810f11ea 0x34ba087c1610026) (w 0xe1c087806b128a 0xbdc14541358026 0x18740098387026a 0x203a09ac1610616)) (q (w 0x240c09a881b056e 0x13c2f58031118a 0x4c0b08387021e 0x2202027c04f129e) (w 0xb41464135821e 0x11445048ab30046 0x220402589551116 0x13c087861d0616))) (q (q (w 0x13e0098161070e 0x24e439809310bd 0x24c09a804b0081 0x4c021810f009e) (w 0x15ac0d087988083 0xb4408f8da30ae2 0x5240f38dcb078e 0x2c21883130026)) (q (w 0x2c00d888b10e2 0x206473687608087 0x5c144855b0eda 0xf1c5fc86a512de) (w 0x13e005801b1116 0x13c00180a50069 0x1a944b780170626 0x6c44583c717f2)))))))) (q (q (q (q (q (q (q (w 0x222c1898c4b0016 0x19d2001c00b0036 0x7ac2df40178aae 0x220c0018870809f) (w 0x2062001c0430062 0x4c218888d0672 0x2c00d888b0016 0x55400940318006)) (q (w 0xc01880439106 0xe2001c00b0202 0xc6009884d024a 0x218440c838d1575) (w 0x21c400580130a06 0x2eac59840938006 0x6d422f8403014b 0x218444683750062))) (q (q (w 0x24c4418013078e 0x6c445800310e2 0xc43040938016 0x11d40da83fa8007) (w 0xc2c0098387122a 0xc13a8883111a 0x2c08080130126 0xc12488708007)) (q (w 0x24e005801b1116 0x20ba085c10b10c1 0xe446f88611466 0x42c44182010c6e) (w 0x4c04983870006 0x24e005801b1116 0x1314417838d1031 0x2c3528871108e)))) (q (q (q (w 0x274438410b8026 0x42c4418013072e 0xc204ec0930006 0x1f9a018c81903ea) (w 0x94c42e89550a92 0xe341fc81e91032 0x42e00983750256 0x42c4178b730061)) (q (w 0x220c00983750ae6 0x24c001809d04ea 0x2c00d888b0026 0x1a440bb40319102) (w 0x77c0b38b6311ce 0x4c097883b1046 0x3fc28e81450a16 0xc02080311806))) (q (q (w 0x156c07640939676 0x218204ec6d10476 0x3b6009814907ba 0x38c05b85590ef9) (w 0x103c0a28c03006a 0x42e018851d0626 0x3b600180ed10e1 0x21c428e81450126)) (q (w 0x16e2049c0310006 0x1d643b382ef09de 0x15ec57c82c51456 0x24c04680d517a6) (w 0xd449980e3076e 0x103c0a284791806 0x147400188710626 0xd643080ed0062))))) (q (q (q (q (w 0xc085855910d9 0x1a9424880351106 0x21f2046c0030016 0x220c046809d0ab2) (w 0x22aa01ac003006a 0x296403c408d9986 0x32434f8543074e 0x3f400686910ea2)) (q (w 0x3fc367895715aa 0x10842bd83510e0a 0x142c2d883130082 0x12c4aa8387056e) (w 0xadc41780130062 0x4c01a83870062 0x35c44140038006 0xd400180130062))) (q (q (w 0x694663400390c2 0xe422b8b4f1776 0x2402085b10a16 0x4cc35f83750016) (w 0xd601880130006 0xa0c13c8a1701b5 0x257c1708253117e 0x24b40b5896501d6)) (q (w 0x2405a81b50a6e 0x1afc1ba800b0082 0xc400980030266 0x206201cc197006a) (w 0xd40a54093954a 0x27600580030692 0x1afc020863f11cd 0xc400980030266)))) (q (q (q (w 0xe4049809c8193 0x6d406589e48073 0xdd4352851702d6 0x4c00181330d7e) (w 0x220a049c00b0062 0xf14049409d806a 0x32428b88ed125e 0xc0998375013a)) (q (w 0xe401a80310026 0x12640fb80b48073 0x1474009800b006a 0x24a01ac0030062) (w 0xc009832711ce 0x7fc3f84093878a 0x117c60381d10932 0xf14049835f0806))) (q (q (w 0xe424b803502f2 0xdd400580090a3a 0x4c00181330d7e 0x12c4c640358062) (w 0xc01880410026 0x300c4304003806a 0xf740a2808c8063 0xc0098149189a)) (q (w 0xd643888610a3a 0x30540a28d89198d 0x147400180130012 0x2eec0b488610016) (w 0x340c4aa86bb144a 0xc201cc0130a16 0x98c438803901fe 0xd400580030d82)))))) (q (q (q (q (q (w 0xc6005851d0202 0x21d420780b70f59 0x1a9428e88650932 0xc6018800b0006) (w 0xd60058009198d 0x11a01cc0ef1241 0x2d3c5b1885b034a 0x2a6c25380fd171a)) (q (w 0x1afc099850b1776 0xcdc72687be8083 0xd401c80410196 0x3f4695874702fe) (w 0x142c5dd8b8d0d4a 0x2d3c2b486bf0266 0x1e4201ac00b0026 0x2e1c4aa8cc71536))) (q (q (w 0x2d3c0058009006a 0x4c099850b1776 0x42443880310d7e 0x208a01ac55b0063) (w 0x20ea01ccaa50492 0xd43df803914a2 0x42401885590016 0x5a401f8954806b)) (q (w 0x24c4360826311c2 0xc401a81eb025a 0x6bc00580030026 0xc64388031006a) (w 0x35ec36c83bd02e1 0x45c1a885cf0226 0x2c00183130842 0x142c3b98a56806b)))) (q (q (q (w 0x4c09880030016 0x21943ed88328073 0xc00584991136 0xd601a8820807f) (w 0x33fc64b84211069 0x60452c40418006 0x3f4006868b0d22 0x3fc27182b912aa)) (q (w 0x240018e850082 0x142c2b285590016 0x10601885510026 0x15940208035106d) (w 0x2c00180090fc2 0x10ec31d8a88806b 0x2eec41489d10d16 0x158472688c70b4a))) (q (q (w 0x4b4285888b0aa2 0x106018801303d2 0x8343204035806a 0x125408b8005083a) (w 0x33fc2b281790082 0x52401a88ad0566 0xc004851d0026 0xfa01ac3130016)) (q (w 0x14740098ad701ae 0x2c7a01fc0350062 0x167c2538d110952 0x100c20c89d10b4a) (w 0x2c12e8cff192e 0x7a409680031cd6 0x10644380310026 0xfa023cb1f1a21))))) (q (q (q (q (w 0x96201fc0350082 0x37040108a0907a6 0x5244e885a50b3e 0x4c0f4800b0012) (w 0x3fc20184430062 0x3a1467f8c97092a 0x97401f88ad000a 0x14740098149006a)) (q (w 0xc4c00580030012 0x331c512400590c2 0x8628586bb1776 0x20d42b28051101d) (w 0x3421082b91076 0x115407f812711aa 0x4c00580030062 0x2c0048020806b))) (q (q (w 0x340c01a8021800a 0x16c400980050a16 0x4b454d8300806b 0x255435d8035007f) (w 0x4c002850b1a06 0xd60058009111a 0x2401a8ad71119 0x255435d803f0016)) (q (w 0x4c002850b1a06 0x842c58c0e806b 0x142c35d8bbb144a 0x15646414021800a) (w 0x8407f80cf11aa 0xd4005851d073e 0x20cc5a28c0e8043 0x2eec51285691176)))) (q (q (q (w 0xd428580050d76 0x1fc06740218042 0xd4002850b0042 0x8403f84988043) (w 0x142c002800b0a3a 0x340c4aa803f006a 0x1435d80130a16 0x8624688c6800b)) (q (w 0x69a002c00510c1 0x4c2d881330d7e 0x220c002800b0012 0x129c04280ac806b) (w 0x2ecc24683030142 0x13ec50f82d50272 0x5b449a8071001a 0xd41008b45148a))) (q (q (w 0x1afc01883710006 0xd600980050266 0xdc442883270421 0xc421b813303d2) (w 0x160028013006a 0x3411780c11b81 0x183400980390572 0x295c3e180c50b8e)) (q (w 0x16001800b000a 0x222a018c01b1075 0x2c002803586ca 0xfe0ba888a8073) (w 0x149a020c0051101 0x272c33c82651ac2 0xecc3ca85711d0a 0x24fc2818da3023e))))))) (q (q (q (q (q (q (w 0x52440383c70d86 0xc4c580825d0026 0x21c400580030d4a 0x12e43080390082) (w 0x8c2ad87bb103d 0x24bc5bf816f001a 0x82c32180b301a2 0x241c205840512de)) (q (w 0x1f541e386c3025e 0x2c00186a5100e 0xc4c00988830dd6 0x1b04131804110e2) (w 0x12c00580390006 0x12cc233402390c2 0x2c00981490d4a 0x14a44fb81f88097))) (q (q (w 0x263c5ac834d0b9a 0x12c68b875d14c2 0x39ac4a78bb90ae6 0xc1898b0104ba) (w 0x71c70c40518016 0x35d46548b4111c6 0x345c332867f14c2 0x10744e585cd0a4a)) (q (w 0x235c08c883f0aea 0x2c00186a504ba 0x20bc1bb881880e3 0x1040388051111a) (w 0x74c02e405188aa 0x1f1c4ba8631057e 0xa9c32187230cca 0x31c2e780d101b2)))) (q (q (q (w 0x524028842f199e 0x104580825d0026 0x2c00186a50626 0x17606f882e80a3) (w 0x246402888830026 0x14402140718082 0x218401c802300e2 0x10e5298c868047)) (q (w 0x1f9a028c563029d 0x220c01c83c71402 0x212c02040718006 0x20bc225805080ff) (w 0x8c124888d00fe 0x279c17a40518026 0x13dc12b84dd09c2 0x19445868cf91afe))) (q (q (w 0x220c028803880ff 0x20642ad881900e2 0x21c40fa891280a3 0x206402880130046) (w 0x1a94262888a80a3 0x2c02080510036 0x1fb436d80b880e3 0x36442b4885d0b66)) (q (w 0x1ae421c82fd0e1a 0x8fc44686cf10e2 0x31c4a785ab13ba 0x8c009803907a6) (w 0x2c02080510006 0x221a038c88300e2 0x1c2c13286451a9e 0x1a0436783351b22))))) (q (q (q (q (w 0x31540dd84030de2 0x223435c804f105e 0x1c40a88871129e 0x1a94028803907a6) (w 0x8c009800b0006 0x2c00283648047 0x130425b83da8073 0x1af430082770906)) (q (w 0x144628b0910c2 0x295c2e386130c1a 0x31bc322853d0ae6 0x8c01c888b0082) (w 0x11a028c0030016 0x14f4430825d0096 0x1b4435285731952 0xe44458041129e))) (q (q (w 0x2c00180230c2a 0x4ac18b8600808f 0x20bc0ef80470d7a 0x191440c840300a2) (w 0x15cc637894f1172 0x16c430680050df6 0x171c01c888b0082 0xc005801314ae)) (q (w 0x46c4e540478046 0x1f9c0f9807f10c2 0xf1c2818a011032 0x51c67c8871046a) (w 0x1452b8047111a 0x8c01c888b0082 0x11e00980030016 0x1f0a025cdb7109d)))) (q (q (q (w 0xc0058023008e 0x28cc02e8870808f 0x295c024888d1126 0x2c01180391116) (w 0x11c44180410006 0x8c3e18013000a 0x102028c0030016 0x21840a888710762)) (q (w 0x223401c888b00a2 0x11c4418a570092 0x2c0018023000a 0x1762ad88828083) (w 0xc9c2874071808e 0x59c52d8b6f001a 0x171c02480390c1a 0x21840958a570d7a))) (q (q (w 0x10441781eb00a2 0x220c001800b0046 0x160098005008e 0x8bc04c854b1b81) (w 0x1c400280f312aa 0x295c2e38041105e 0x4c02388830c1a 0x1f0c001800b0046)) (q (w 0xe001800b0046 0x188c1c08a6317b1 0x1cba002c003044e 0x15ec68e400b8ad2) (w 0x349424188c7105e 0x2184443840f047a 0x4e52b888b1c9a 0x144388009111a)))))) (q (q (q (q (q (w 0x154400e833b0972 0xc12002c0031116 0x89c1c08a0f185e 0xc3f4850b0676) (w 0x156400288828047 0x14c400640059116 0xe635d8d03091a 0x1afc020c1331419)) (q (w 0xc19d8009000a 0x11e0018b20800b 0x1601a80051112 0xd600183851111) (w 0xc31e4005800a 0x3dc3b48dc10532 0x1aec2e3847b018a 0x1a449140498006))) (q (q (w 0xc09f80bf033e 0x1600287fe80a3 0x20641e4854510e1 0x89c2ac88830aca) (w 0x222c00d8101000a 0x3a400640698006 0xda40a08a4b0ba2 0x2184038c003063e)) (q (w 0x1a6445836500d2 0x14d203fc3c91675 0x13542d28411026e 0x1a2c3498e4d07fa) (w 0x1fc43886e90bca 0x223444188d1105e 0x2428585590c6a 0x1fe44580050006)))) (q (q (q (w 0x13ac12f82cf0bb5 0x39342de85a50822 0x1afc285833d0482 0xc09f8635063e) (w 0x342158e4c810b 0x21400180e901f6 0x63c0408847105e 0x2184441801b0202)) (q (w 0x1a403f8c490ab2 0x222c1b280031116 0x1fe001854480d3 0x266c034c0691111) (w 0x2361038882810b 0x1b344e9837f10e2 0x1400185590c42 0x222c03480851102))) (q (q (w 0x216487888c800b 0x3012002c069000a 0x384253800d0a7e 0x8c034c7e9185e) (w 0x1a2049c33b0702 0xcec1c0802300b6 0x8e00182270ffe 0x16c00182270125)) (q (w 0x8c44040698006 0xa34101879e8047 0x27ec45b828504c2 0x89c02486230616) (w 0x1a6001837b00d2 0x188c01e8b8307fd 0x2f74438403d8006 0x2660118093800a))))) (q (q (q (q (w 0x194141804502d5 0xffc23f82ad001a 0x156c0708a5f0642 0xe041a38bb10686) (w 0x89c00286eb0676 0x26444187ff0006 0x266001814c808b 0x743a08cb50fe9)) (q (w 0x1fcc04c88830006 0x741bd85e91012 0x89c011804508aa 0x32011c003000a) (w 0xed46db8ce30b5a 0x29446ae85690af6 0x1a844ad833b1172 0x2db2022c0030da2))) (q (q (w 0x338c4a0866b144a 0x19143158db70bbe 0x357402285690af6 0x256c45c8a8d1a22) (w 0x1fa419d86d10d42 0x222400180050a16 0x21c40118881081e 0x226c2ad8a92808b)) (q (w 0x22e452885690e5e 0x370204ec40f0dd6 0x340c00680c10072 0xc3f48a650a16) (w 0x28404e88888143 0x1140118881000a 0xc4f6402390e2 0xc441058344808b)))) (q (q (q (w 0xf6c11b895904da 0x28bc1da83bb0386 0x1b445468d1f14a2 0x27600186a1081e) (w 0x1bac2ad8a9511b9 0x220c00280a18d42 0x8c43888890126 0x25c14c40238ffe)) (q (w 0x8b41f581b1001a 0xfd41a2868b0876 0x120c07f83110a6a 0x2bdc1aa834f0ad2) (w 0x3e4002850b1172 0x8f407281e314d6 0x107c30340938006 0x25e0018187000a))) (q (q (w 0x8c056c00305f1 0x2c94190803c8047 0xe04113834714c6 0x1400e86eb0676) (w 0x3c3f2403d8006 0x11400680610ede 0xcec5a4806711be 0x3e001855303be)) (q (w 0x372458f8d4106ad 0x102c3f78b0d08f6 0x3741e583bb0806 0x28046ae81dd14ae) (w 0x147400787e7022a 0x1a8426288190aa6 0x744388d51105e 0x223400185cb000a))))))))) (q (q (q (q (q (q (q (q (w 0x186011803d0202 0x10c4178a310fcd 0xc00e8871009e 0x8c0308883111a) (w 0x8e3ff8889007a 0x1bc27581ed0f79 0xa3440c824f1736 0x17a445b828504c2)) (q (w 0x11f40a4837b0616 0xf600182270c46 0x28b40ed8a2f020d 0x34ec01e8871081e) (w 0x1b444628887105e 0x220408088830092 0x10e00286a10692 0x12619180e90685))) (q (q (w 0x28b2030c37b0bd1 0x76c5178b07020e 0x19e36886a1081e 0x8a030c00300c1) (w 0xfbc3ef40438086 0x220c037c1110d42 0xf8c42240b3800a 0xc11382871032)) (q (w 0x351439d8cab046a 0x55c00880cb009a 0x1a840ed84c51746 0x8c0218111000a) (w 0x20ba05ac8710006 0x22340a38c75007a 0x2cc28e8349016a 0x11c201ec0230086)))) (q (q (q (w 0x8d465283530196 0xc2c1468285009a 0xdec08882270c46 0xf444140438006) (w 0x206454a8bee807b 0x1bac080855b081e 0x1a443840b3800a 0x8c1a480b31102)) (q (w 0x30646654069807a 0x3346a287210ec2 0x55c00886c7117a 0x156c40c81cd18ae) (w 0x14088804310e2 0x70420689268087 0x8c02180688167 0xbcc16c403d807a))) (q (q (w 0x30bc4d58a730e16 0x32c02683471202 0x1f9c0e588fd02ae 0xdec03085131032) (w 0xc088888d10e2 0x12600180488087 0x1cca01ec03d1111 0x3494420842713ee)) (q (w 0x29e452b8101110e 0xb4c3bb40699386 0x2d63688841084e 0x1a42f58a790202) (w 0x12ec4414069800a 0x2e60e681db016f 0x1a6011803d00d2 0x32ac64d84c91b35))))) (q (q (q (q (w 0x4443c9898f0a0e 0x387c53c875d0183 0x31e45e86c70022 0x1a405c80050222) (w 0x24a034c03d0046 0x9c41eb4093812e 0x25e5cd8ae31a22 0x220c5a180931032)) (q (w 0x8f438b80c3105e 0x1a842e58a57110e 0x2e600286d110e2 0x1b443508b43012d) (w 0x25c5988882812f 0x172c05c80c50866 0x25e00288810202 0x220c04981cf1031))) (q (q (w 0x8f438b80c3105e 0x24e4388a57110e 0x73c0db80c31105 0x25c04980c50866) (w 0xf401188810202 0x62c652409380d2 0x2cc205cc111012f 0x13451184ab012a)) (q (w 0x220c2ad8819012e 0x1a84438882f0fbe 0x32d45fb80050222 0x8c0498069007a) (w 0x14646328cac812b 0x295c443823d0ee2 0x14744468871028e 0x24c034803d0222)))) (q (q (q (w 0x3382011c0950046 0x8c444403d8006 0x123c5478a508047 0x1a600186eb03ae) (w 0xc35f833b0081 0x24e01188608083 0x8ac1da89171349 0x2e4c4a485e706d6)) (q (w 0xc18f80051722 0x96a04ac0930ffe 0x14541ad88710806 0x20646e1882f0276) (w 0x292c07c80cb1102 0x34002807104a6 0xc7c1b485d10092 0x1f9a024c003044e))) (q (q (w 0x20bc0288d3b093e 0x2dc43886d1108e 0x1444088870202 0xc2688187017e) (w 0x268441740518126 0x4040408a95035e 0x14375814b1102 0x21c426288830006)) (q (w 0x1435080731032 0x8e011809300a2 0x16f434684ad163d 0xaec33086cf0eda) (w 0x31f444686b9159a 0x158c2a9882f094e 0xc7c1fa85cb18ea 0x1a840408a7901f2)))))) (q (q (q (q (q (w 0x24c0248023000a 0x21c402e8003012a 0x146001809309a2 0x1c635084c51031) (w 0x2d5c5424097800a 0x29444640bf9bf2 0x96c3888403010e 0x1bac40c8a951106)) (q (w 0x20400280971c3e 0x1440c180030092 0x222401180950126 0x1b32011c99b000b) (w 0xc00286e10c4a 0x8e01188808093 0x14600183850ffd 0x21e44381110ee1))) (q (q (w 0x1243d5802300a2 0x2d6a011c005081e 0x55c24d8aed00a6 0x44455a882f08c2) (w 0x8c042404983b6 0x12011c861000a 0x274a011c0231212 0xc00280230c42)) (q (w 0x340358a34800b 0x103c00588b88047 0x21620789de8017 0xd3a049c1d512ed) (w 0x2563408d4f0dfa 0x25e00181e10edd 0xd02062c0030685 0xc1f440c98006)))) (q (q (q (w 0x3460018344819f 0x3e206ac003068d 0xc07440d78006 0x36e00180fa81b3) (w 0xc8206ec003063d 0xc1f240df8006 0x38e0018a1081c3 0x268a074c0031209)) (q (w 0xc4d540eb8006 0x3ce0018a6481db 0x281a07bc003135d 0xc4b640f98006) (w 0x39600180e481f7 0x1d6a083c0031235 0xc04741098006 0x42e0018598811f))) (q (q (w 0x1cea087c0030ebd 0xc5a841138006 0x60018000822f 0x1c7208dc0031579) (w 0xc4db411f8006 0x49e0018ae6824b 0x2d22014c0030051 0xc304412b8006)) (q (w 0x4d600187c4825f 0xd8a09bc0031221 0xc1d641398006 0x51e001821a828b) (w 0x24020a6c00312a5 0xc303414f8006 0x3d600180f482ab 0x186a0adc0031721))))) (q (q (q (q (w 0xc0ae41618006 0x58e00184d082bb 0xdb20b3c00306d5 0xc19d416b8006) (w 0x5c60018a6a82db 0x313a0b9c0030e81 0xc1f141758006 0x5e600185fe82ef)) (q (w 0x720bfc003185d 0xc1c0401d8006 0x60e001837a8303 0x2020c5c0030449) (w 0xc1f640818006 0x6660018368831f 0x15ba0cdc0030441 0xc2f3419d8006))) (q (q (w 0x3c600180f0833f 0x1fe20d0c0031005 0xc1fb41a58006 0x6b6001821c834f) (w 0x250a0d7c00312fd 0xc21a41b18006 0x50600181408367 0x75a0dcc0030635)) (q (w 0xc02d41bb8006 0xe001843c80b7 0x2a341dd83cb0555 0x5ca0deca511172) (w 0x2b8457b41bf8306 0x8f404a870506aa 0x70606f8298812b 0x97a0e1c0350ffd)))) (q (q (q (w 0x13dc0bc41c794de 0x275c348820901a2 0xb400384fd01fa 0x39343a8801f01e6) (w 0x1e002816d0a16 0x118207ec4eb05d1 0x38ac08541c985c2 0x34434b80df0392)) (q (w 0x1bec55580fd02f2 0x37e00285eb09fa 0x37c41580851071 0x6047268751005a) (w 0x142c055816d01e6 0x13dc274402d800a 0x38437b82090cb6 0x3d4078816f01f6))) (q (q (w 0x39340b6850b0ea2 0x13dc1044085800a 0x58407a817902de 0x1c098875109fa) (w 0x142c0b68e4d010a 0x34744304007800a 0x15a4329860b046a 0x39342468bc90d76)) (q (w 0x3441da89a0810b 0x2d540b680850d36 0x1aec07985311a06 0x2aac726848d0a16) (w 0x2aac5b240858df6 0x2c41c40df8df6 0x252005c0df1056 0x21ec416811d0842))))))) (q (q (q (q (q (q (w 0x2c04ac0050376 0x21a446288368017 0x224435400b8016 0x20b2044c3af14a2) (w 0xed404481bb1176 0x5dc0548185032a 0x57c2b484e509ae 0x14c43148b55004e)) (q (w 0x340c01c848d1776 0x2494445800b0d76 0x5b428585650aa6 0x252013c18101e6) (w 0xb60c085eb005a 0x2ac4438085105d 0x2682016c02d10e2 0xb6c4154085952a))) (q (q (w 0x21c40028085106a 0x14fc2f58a2501fe 0xb444580790016 0x5b40c080270156) (w 0x211c3fa40278a16 0x9e013802d8ffa 0x3c403cc19302dd 0x5b4285875101ea)) (q (w 0x1a8c6314089800a 0x21441a8839101e 0x1e2042c0ab000a 0x340c01c816101ea) (w 0x142c49280890016 0x214438400b82da 0x822005c88b0016 0x5bc26b86710242)))) (q (q (q (w 0x3d45e480e10dee 0xe4329848d02c2 0x159472680071a06 0xb4285816d0016) (w 0x1e4418881004e 0x20b2005c847105d 0x1c005885f11a2 0x5ec05740079106)) (q (w 0x4f404880630356 0x91c492402783c2 0xc340f08027001a 0x2c1c2b4849f0fba) (w 0x6043f980e50eee 0x1b44558840f12b6 0x275a013c0051116 0x12046ae801f1b6e))) (q (q (w 0xe54079805b025a 0x2ac4368895b004e 0x1420781971116 0x39340108012803f) (w 0x7c3ff86eb0302 0x4b401587508027 0x14285816d01e6 0x218400987ff003f)) (q (w 0x120c3088af68027 0x604512852d1152 0x16c096801f15f6 0x21ac4518809081e) (w 0x4e44080050026 0x28942418ce710f1 0x7c57d852d0302 0x21cc3fe805b025a))))) (q (q (q (q (w 0x4c43b81bb10f6 0x19c4454013800a 0x2212010c0050002 0x27c64a4027800a) (w 0x1c7c0868ac30eca 0xa7c1dc88f70eba 0x103c610845f15fe 0x401085651032)) (q (w 0x2224430800503b6 0x220c43880070026 0x4dc014800c800f 0x5040a681448027) (w 0x1043ff40218332 0x401040298df6 0x1409f86bf0052 0x62c062400b8016))) (q (q (w 0x3640a2402181b6 0x5040108a21001a 0x2c003402b8332 0x374015400b9102) (w 0x2c441402b8d7e 0xac00087fc8017 0x2c43a88730082 0x1e00286fb000e)) (q (w 0x2e0b881e317c9 0xb6071830b0341 0x1fc016819b0875 0xe60c580d4805b) (w 0x1afc0a081b90025 0x20ba020c18301ba 0x16e020886111a2 0x2e0cd830b0015)))) (q (q (q (w 0xe600680db0071 0x2b402d802d1115 0x2c030402d800e 0x2e02d88190306) (w 0x1924337861d110d 0x238c18587030c8a 0x2e6c27584ad1876 0x15dc1ea83c10c56)) (q (w 0x16dc5288d110ada 0x2c43081cf0da2 0x1c056802d0082 0xb609b80388017) (w 0x2b2005c00b1105 0x1400580070002 0x1e44488811106 0x532005c881038a))) (q (q (w 0x11c3ff403984a6 0x1400580070002 0x1114003c8811106 0x70408d400b9116) (w 0x10630e8251035a 0x664126844706b5 0x94c07d802c808f 0x218202dc199049a)) (q (w 0x1c5ee8c790102 0x8c2030c00b10e2 0x144030406381ee 0x1c1a4808c80cf) (w 0x1fe09a886080f3 0x21c4030806700f2 0x19e405880880c3 0x115440480730375)))))) (q (q (q (q (q (w 0xb2c0aa4079803a 0x202445c80991492 0x18400e84550ae6 0x2222042c00b000e) (w 0x2c003808500de 0x20640b188608017 0x2c03c85731372 0x18402b800700c2)) (q (w 0x228c0d488a4800f 0x1c441400b800a 0x1a242828aa8800f 0x1c84084821516be) (w 0x326c264848a80c3 0x1be70f81050a0e 0x4444e180110181 0x142c0b6864a80f3))) (q (q (w 0x2262788168810b 0x46c0738b89008d 0x26a023c0dd0042 0x2372046c60f0d46) (w 0x24645c8a1d09da 0x7a04ac55b101d 0x156c40d87f30302 0x2340488be7012a)) (q (w 0x1a8c003860f0b1a 0x206a04ac6d1081e 0x2adc04cc821010a 0x1c2ad80950ffe) (w 0x26604c87f28137 0x220400f8085106d 0x26c3ff80070302 0x9c2ac888b012a)))) (q (q (q (w 0x24401b401f800e 0x8f42c6808d12b2 0x103c45c8a8d099e 0x1b4435186151522) (w 0xc440684037804e 0x2644ac820b01ae 0xed41e6823704da 0x2d452881bd08b2)) (q (w 0x7c30a8a91006e 0x103c2ac888b0da2 0x222a00fc027000e 0x156c03440378ab2) (w 0x59c2af8a5080d3 0x1a406e80291002 0x7e003801f006e 0x70a014c08d11c5))) (q (q (w 0x74438401f803e 0x68200fc01f00d3 0x1e22042c0cf11e6 0x246002850b021e) (w 0x6ea00fc01f0ffd 0xdc003409582a2 0x26405080068133 0x168401483da8137)) (q (w 0x160416386850632 0x22ec38b846b0b0e 0x30c3688027138a 0x26400f809b000e) (w 0x21c40df882e8053 0x20bc2108a8c8143 0x2144c98645006e 0x21c42ac81bf0616))))) (q (q (q (q (w 0x18341a480070df6 0x9c0148615000a 0x40c00340298136 0x28a2014c0290136) (w 0x60c0fd817105f6 0xa444040378616 0x1341708a4e8053 0x3fc040815708c2)) (q (w 0x9541ae840306c2 0x26e06e81990d7a 0x2422014c0291111 0x52404885690eee) (w 0x1ac41a48099003e 0x2d4c40c401f8052 0x2a040da81e51212 0x1c014801f0b2a))) (q (q (w 0x2204014807f0132 0xa60c087fe803f 0x213a03fc55b000d 0xf3422f81b503a2) (w 0x6c407883b02da 0x24600f840f0b12 0x147441583b10319 0x67c11c888a8133)) (q (w 0x7c04880990036 0x7ac0b680888123 0x1fc04880070113 0x6ba03fc7ff0052) (w 0x20b451981bb01ba 0x222c0b680890da2 0x1474003801d0f6e 0x1fd451980948153)))) (q (q (q (w 0x2a440587fd037e 0x1c01386a300fe 0x222a014c029003e 0x22441c85590762) (w 0x7443d8181000e 0xa600f80291012 0x1bfc16d85f115d1 0x26403fc8cf081e)) (q (w 0x25600f89c9004e 0xc204cce6f10bd 0x7c04c8c51012a 0x62430e82b48063) (w 0x32dc1aa8ae90be2 0x14740c68111081e 0x7c088807e812b 0x266430807f804e))) (q (q (w 0x21c40cc801f012a 0x52054c0290306 0x1e340ac80ab8416 0xed460e809f01d6) (w 0x27e30780810d46 0x1d9c069802f05dd 0x102415087590ec2 0x1a8c00f845f08c6)) (q (w 0x17dc2e1809f004e 0x9c30780810bea 0xbc0238aac805f 0x25404d882f0312) (w 0xbe00f8c510a3a 0x14140be81090d11 0x131c4718cbb0eba 0x2562e1808d0826)))))))) (q (q (q (q (q (q (w 0x20404d8427106e 0x1fc62884550062 0x1a8c00f86d11522 0x1fc04a409f804e) (w 0x7c21386d11522 0x294204ac0270d46 0x26c02380951526 0x27c37580990102)) (q (w 0x16c401f402f805e 0x30ec36f403f8a3a 0x11e013858d11c6 0x16142518b0911c5) (w 0x131c2d080471056 0x399436885c3011a 0x11ba023c01f004e 0x100c128809581da))) (q (q (w 0x2e430e8855009a 0xdc65a880f106e 0x28a01bc30b000e 0x20ac4348ca10c3a) (w 0x27243758047006e 0xc41858085003e 0x25201bc0050df6 0x2a3441b84030caa)) (q (w 0x183c4c986451942 0xc2c04280370c1a 0x9c00f86fb0062 0x68a018c0050dd6) (w 0xde2c2857f1612 0x1c01b81511059 0x23426385a1003e 0x7c01386d10b86)))) (q (q (q (w 0x2c245348e70806f 0x7c2c28ca11972 0x20dc35e81b2808f 0x1a0c2d04085905a) (w 0xdc0428cf5008e 0x21e201bc027003e 0x2140a885850c3e 0x1c01880370c1e)) (q (w 0xc60178027003e 0x1c018817310e1 0x1c054803f005e 0xa64448029003e) (w 0x272017cc27003d 0x9c30a87770b06 0xe540b68861003e 0x59c3ff403188aa))) (q (q (w 0xc6014802f0062 0x1c3fa855b0121 0x5a40ae8ab2806f 0x5b40f5816f16fe) (w 0xdc3ff803f800a 0xbc1d880070062 0x5f40304031803e 0x170c04684c71976)) (q (w 0x1b4401386a30c2a 0xde3b0875d003e 0x1640ac87250079 0xdc037824b131e) (w 0x387c3b1875d0f2e 0xde00f80270c2a 0x1bc4c7803d0e29 0x1d8c3ae824b0f2e))))) (q (q (q (q (w 0x109c01b403d9c3e 0x1b4454880811082 0x1fc430807f004e 0xc6014802f0062) (w 0x344201bc0690ffd 0xc401b40478c5a 0x18625d8006806f 0x3043ce85830599)) (q (w 0x2e4023805300b2 0x9c0888e6500c2 0x1c2d8814b003e 0xa4018802f006e) (w 0x1403180c4800f 0x1e00388888053 0x144003402f8706 0x103c3d580868063))) (q (q (w 0xbc003801f10c2 0x2424003401f8062 0x1e0038135003e 0x47c1ae81c70025) (w 0x1acc0b580dd0f56 0x7e0dc802c8027 0xb640080091019 0xbe0038d631911)) (q (w 0x22ba018c0070201 0xde00388810af2 0x11e44584450062 0x3932016c0070059) (w 0x2c4a029c08f1c0a 0xc44444059881a 0x16dc1a58d5280c3 0x1b1c2fa831d0fde)))) (q (q (q (w 0x77430786a70b86 0x59403e88de80c7 0x18c3f3806d04f6 0x354441781df034a) (w 0x22340c0855b1106 0x9c06b80470ffe 0x12a034c00700c2 0x1fcc0c080e900c6)) (q (w 0x12e3538d51098a 0x6044598089105d 0x1bac3ff8a951032 0x20bc0c0803e80db) (w 0x1b4441403f8ffe 0x18402380690096 0x210a025c861004e 0x44031805f0e56))) (q (q (w 0x1a9c0ed85f502ae 0x17430782450222 0x1b1c1508a8480bb 0x7345058c5708b6) (w 0x183c35385c3079a 0x444122805d1032 0x9c023804b10c2 0x11419f404780c2)) (q (w 0x37c2022c1df01de 0x18b437a404b8ae2 0x18bc37a405d8d4e 0x17e1e686a7071e) (w 0x27aa023c0471111 0x360a6800d020e 0x5b44a485e10289 0x66406e80210ffe)))))) (q (q (w 0x11c22a8061800e 0x1ae4495835c80c7 0xacc44b81a700b6 0x16e003819901ba) (w 0x3741b080390289 0x1c45886b90332 0x12c420386328073 0xbc42ec845f08c6)) (q (w 0x314064820b076a 0x2e2c0a9882f0196 0x16c00d803901fe 0x170c30786a30bea) (w 0xac03180810016 0x3740cc802108aa 0xb808e 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1026874047126118425),(1,140203236188200),(2,229),(3,127),(4,17114521721),(5,9150143573441097769000),(6,5172623583741897551915599505965188),(7,1148505326691229841),(8,17593863946245),(9,76171513979065939705167913),(10,802221719743082816760656986121),(11,140202833821856),(12,405366852517666837),(13,16979533911),(14,1581209),(15,9076667380160533676072),(16,101167016222760),(17,4706088536082561869072449536049192),(19,100),(20,828760197904236585),(22,83571004588056),(23,13503561654141930815526),(24,991318),(25,247715023881969672),(26,1253496),(27,139104864895062),(30,141574414060769911362591654660134188318745),(31,123697742725144),(32,1040432679529545768),(33,5111724342708506943513138544574489),(34,6789117977787798569000),(35,1116992770058756136),(36,3691789766236679349214716113526809),(37,463924093772226582),(39,140202833338521),(40,2039832),(41,17114833055),(43,2040001),(44,3579060199205053390873),(46,68726255362108),(47,309515538519055593935900885021),(48,105565397516312),(49,1116949336799117336),(50,84121834545192),(51,1116976278793805848),(53,84121834528808),(56,702630269467500609),(57,12953510009),(59,1015904),(60,14647106637932286705689),(61,5313130703326477074440),(64,12281454625),(65,7563957791726800871560),(69,140204712927415),(73,563003284097843229),(75,9408776313736076075144),(77,1040432123598929945),(80,123699353419806),(82,17114603710),(85,802235018111620062164093280265),(86,1581080),(89,3210026233039891431449),(91,786460),(93,140202699120797),(94,1013379192236343326),(95,20770952164720937586931483419030528006),(99,309511306356246137013214060566),(107,1286293),(110,1499315),(117,103366442541220),(118,12953559214),(123,101167016550548),(124,76169411045734638318485652),(128,8456708182),(131,9408969986663806894228),(135,1867923),(137,126112335646474244),(138,309516445471715248288376889361),(139,126113435359428612),(141,101167016558749),(146,106115220357136),(147,140200686059680),(149,1148515222430130321),(151,140204713124023),(156,140200686051463),(161,57732923226604486394003590),(162,9076662876560906436756),(163,722992045628808589561739673604),(165,66526896455734),(167,138001058660500),(173,12282265753),(174,84122774085765),(179,12416639129),(181,16711622839),(182,1253525),(186,77076658673142487732854917),(191,135802035404948),(192,12416393256),(193,12953526312),(197,11074052136),(199,17114800311),(200,139102583201888),(204,12416639016),(205,11611185192),(206,17114800281),(207,12617965721),(210,9408623191348745543720),(216,77078319195374289580924969),(225,983064),(297,100616522227752),(309,2039910),(318,77077581330136376671658009),(319,1148545463831027751),(343,14905261975772418277405),(402,1148548761964257439),(404,252566065176379990021716885508),(409,472950223541218124266982146088),(434,16980295801),(443,140200685854877),(449,2039848),(509,86867928866848),(522,74355948497810652570968104),(523,119685685481877322019815428),(607,58337386136381010359820311),(609,292760367212519449),(610,563013731605815325),(612,47834259382294),(620,6789194542828612812839),(656,3579060193706555678737),(724,77076658808251026444042385),(735,17114603680),(746,9297861610429302956061),(762,3837386693622905561120),(765,9408961002007292469438),(770,47832446869511),(782,15638257704),(819,9408965512754282086577),(839,1148541614467727495),(867,562985691509088288),(896,3763487110844574400551),(913,224851335888900),(934,3252517),(940,216057927548972),(945,224854020571180),(949,1148544913673560104),(961,1148544913673674942),(974,217709342736460),(993,125352446599209),(1000,1148524020469325969),(1010,119860794851473),(1015,53331481591825),(1033,184664628830322705),(1075,5829635045886955806761),(1118,292764215503224854),(1135,87421443301508),(1150,391843406298685460),(1156,2039872),(1170,1687709),(1171,3210012722241076428825),(1173,140200551833772),(1208,563007134804353069),(1227,436871705521209361),(1244,53332622417945),(1245,391858252256043033),(1255,140202833797270),(1277,15101255840),(1285,562985690770677785),(1292,963857191877664901),(1297,79167588868105),(1340,562985690569449504),(1354,138548934615101),(1368,138553766912117),(1369,125354258776196),(1378,17114800360),(1380,495452590638030889),(1394,292764215704543254),(1429,140203236507838),(1432,1843406),(1451,562985691508899871),(1459,81915763957782),(1484,53332421566496),(1489,436884899660742676),(1490,140202632265903),(1579,292749920375586836),(1594,53332152672281),(1595,3837138962656239230993),(1613,47833453633555),(1621,47832447107091),(1622,423386197419933721),(1630,391848903789715464),(1634,30829305680793252013326340),(1640,3800421130838347161625),(1704,436896996973273119),(1722,468400752277233669),(1736,140204511649982),(1761,391830211957825556),(1780,140199477895263),(1793,436871705521192977),(1807,391835709717291015),(1821,126459139006569),(1834,122406949154115208255578133)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2728312 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x66406e84490829 0x1c446402b8d72 0x3635c800c8073 0xd7407f8b6701f1) (w 0x46c006825306c2 0x1bac01c86b90056 0x172422a80210016 0x2040cc80dd0bd6)) (q (w 0x2e0028063008e 0x24ac0cd833301d5 0x94c1b0835d0076 0x374010811b001a) (w 0x3601586b90332 0x1724023800b115e 0x1400384550bd6 0x199c26c83528017))) (q (q (w 0x8c0a7817f0622 0x3fc035818b0042 0x237c0948123089a 0x60441b81a5008a) (w 0x194559402182da 0x5b40c0804100d6 0x35440058021000a 0x2dc40c80390062)) (q (w 0x3642010c8610ffe 0x464572831101f2 0x41c00d8887007e 0x6040c3845502da) (w 0x2c26288830ffe 0x6c44580211562 0x218400280390062 0x32ac26487008043)))) (q (q (q (w 0x181408985071936 0x2e8c0ab8011124e 0x26ea011c11103b6 0x33141a986870652) (w 0x22f400880cd0c0a 0xae0e68c5702ae 0x15a4656827f0a51 0xee088861d04fa)) (q (w 0x220c05980070179 0x84018800b0046 0xc400581110056 0x8644488610042) (w 0x1c2e4800d1159 0x2c030809b000a 0x2e1c1802108aa 0x1e7400c874d028d))) (q (q (w 0x1fbc02588fd0022 0x662e1811103b2 0x221a010c00b10e1 0xec0928e3b0032) (w 0x22144308c751732 0x60c09381b5015a 0x220400d8ab10042 0x222400280390012)) (q (w 0x10c3c780aa8033 0x15430280cd0e46 0x221c40c87e71b86 0x12fc05081571c76) (w 0x1dac0da81fb0406 0x2b4441888510c2 0x640108183024e 0x24440801b1562))))) (q (q (q (q (w 0x14003800b0072 0x4e400f400b9112 0x1ae400185c9001a 0x1401c800b0332) (w 0xda001c02100ae 0x19a005c51d0012 0x2c440801b006a 0x2e02880391116)) (q (w 0x3644080091111 0x66001811510e1 0x1f9c6a8800f105d 0xc30a801910e2) (w 0x1ffc013800d1112 0x3e0168808801b 0x24a00cc07110e1 0x64444401f8816))) (q (q (w 0xe4005800d1106 0x2e43080ad1106 0x2c006c19d0ffd 0x4cc440400b8072) (w 0x740b68167028a 0x29a007c00f0d72 0x46c16b87e703e6 0x118c17082ed0032)) (q (w 0x67c1da801d0102 0x5b40b38029004a 0x21c4001815b01ba 0x3c441801b1116) (w 0x740a2802902ba 0x5b407b892b06ba 0x59c06e80390d72 0x1ffc44480030016)))) (q (q (q (w 0x5a005c039001a 0x20ba006c54b03ee 0x218440c804f0baa 0x3400e887106ca) (w 0x3e01c80090016 0x2cc449587830361 0x3740b380f70322 0x340b68009001e)) (q (w 0xc00580390b62 0x31a005c7ff0386 0xc000811103b6 0xbb463b400d800a) (w 0x1d4154400f8006 0x18bc10783d512e2 0x35d408b40178162 0xc701899705da))) (q (q (w 0xabc72a8c568037 0x18542fa802e803b 0x99c00a40218006 0x1e3c00186150042) (w 0x17d43ac87630f96 0xb8c26140158d46 0x32f45ab8015007a 0x56001800b14f2)) (q (w 0x20640768de91371 0x21c43f383770fa2 0x31d4417800d0a42 0x3600380030202) (w 0x5d42d4813b1565 0x6c3f381e1124a 0x20426280d71c3e 0x1cc22588710032)))))) (q (q (q (q (q (w 0x31d4417800d10c2 0x4043e186a31116 0xe4005800906ca 0xc0028883110a) (w 0x1644174009800e 0x14001800100a6 0x25c04187e4801b 0x55a00cc1e10256)) (q (w 0xc000811103b6 0x154c00c401b800a 0x7c02e805e8033 0x13400c8819152a) (w 0x1b1c5cc80490036 0x12143f3800d1116 0x218411e8cd1001e 0x40ed88850c22))) (q (q (w 0x9ac441800b1212 0xc01c80091112 0x2ec50c400d800a 0xa40a28449174a) (w 0x37435680d70236 0xfea007c00302d6 0x4bc00780130896 0x76c000851d001a)) (q (w 0x2444480571212 0xe400581491106 0x52000c0050006 0x207c004c0030c2a) (w 0xb8c05f400d800a 0x29e470f800d1416 0x22006c0030016 0x72004c00d030e)))) (q (q (q (w 0x4442ad8819039a 0x1c00188610202 0x17ec3478142801b 0x2b1428589cf13f6) (w 0x1ea007c005021e 0x2182009c0031446 0x4a00ac00310ce 0x22042df801503de)) (q (w 0x9ac308823d001e 0x2c0a4800d1112 0x21840008039110a 0x5a006c0050006) (w 0x13420b84ff061e 0xcc03c80110fce 0x44444281b71026 0x221a007c0050006))) (q (q (w 0x10fc59586451592 0xc442859b064a 0x80c3f34011800a 0x444178813001e) (w 0x4043e188190222 0x21c403b88890ab6 0x2c430800d1212 0xc00085b10072)) (q (w 0x292001c007000a 0x204004882f0896 0x222444581010296 0xc1a4818f0116) (w 0xe400085b1110a 0x7000a 0x0 0x0))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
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
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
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
  have good : Claims4 f s2728312 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3930,(R u1 Z3 1),(R u1 Z3 1)⟩,Z822,Z1551,Z2641⟩,⟨⟨Z287,(R (R Z4104 u36 36) u100 100),Z287,Z287⟩,Z1035,(R (R Z1761 u97 97) u100 100),(R u57 Z2925 57)⟩,⟨Z513,(R u120 Z1221 120),(R Z2059 u100 100),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z668 u69 69),Z1434,Z2398,Z3609⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3954,(R u65 Z64 65),(R u65 Z64 65)⟩,Z920,Z1572,(R u120 Z2684 120)⟩,⟨⟨(R Z352 u69 69),Z4141,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1080 21),(R u101 Z1889 101),(R u57 Z2947 57)⟩,⟨Z538,(R u121 Z1268 121),Z2188,Z3325⟩,⟨Z751,(R Z1470 u157 157),Z2424,Z3668⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4018,(R u65 Z126 65),(R u65 Z126 65)⟩,Z953,Z1591,Z2798⟩,⟨(R u65 Z440 65),(R u21 Z1133 21),Z1958,Z3052⟩,⟨Z558,(R Z1337 u122 122),(R u110 (R u101 Z2310 101) 110),Z3425⟩,⟨Z783,Z1510,Z2488,Z3810⟩⟩,⟨⟨⟨Z172,(R (R Z4053 u36 36) u100 100),Z172,Z172⟩,(R Z988 u81 81),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2852⟩,⟨Z488,Z1182,(R u101 Z1997 101),(R u121 Z3138 121)⟩,⟨Z599,Z1391,(R u110 (R u106 Z2372 106) 110),Z3524⟩,⟨Z805,Z1530,(R Z2588 u122 122),Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3937,(R u65 Z21 65),(R u65 Z21 65)⟩,Z827,Z1557,Z2645⟩,⟨⟨(R Z298 u69 69),(R (R Z4111 u36 36) u100 100),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1039,(R (R Z1787 u33 33) u36 36),(R (R (R u57 Z2929 57) u59 59) u185 185)⟩,⟨Z518,Z1225,(R (R Z2086 u33 33) u42 42),(R Z3258 u128 128)⟩,⟨Z674,Z1438,Z2408,Z3633⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3964,(R u65 Z69 65),(R u65 Z69 65)⟩,Z925,Z1577,(R Z2697 u100 100)⟩,⟨⟨Z401,Z4151,Z401,Z401⟩,(R Z1102 u150 150),Z1905,(R u57 Z2953 57)⟩,⟨Z543,(R u121 Z1280 121),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3352⟩,⟨Z771,(R u85 Z1482 85),Z2428,Z3691⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4026,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z959 u17 17),Z1597,Z2824⟩,⟨Z455,(R u21 Z1143 21),(R u37 Z1969 37),(R (R (R Z3101 u108 108) u122 122) u128 128)⟩,⟨Z565,Z1341,(R u101 Z2322 101),Z3488⟩,⟨Z787,Z1514,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3818⟩⟩,⟨⟨⟨Z179,Z4058,Z179,Z179⟩,Z995,Z1643,(R u120 Z2898 120)⟩,⟨(R u106 Z495 106),Z1194,Z2009,(R Z3155 u117 117)⟩,⟨(R Z614 u108 108),Z1422,Z2382,Z3547⟩,⟨Z809,Z1537,(R Z2593 u122 122),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3943,(R u1 Z37 1),(R u1 Z37 1)⟩,Z897,Z1561,Z2651⟩,⟨⟨Z331,Z4125,Z331,Z331⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1811,(R u121 Z2938 121)⟩,⟨Z522,Z1235,(R u121 Z2102 121),(R Z3262 u128 128)⟩,⟨(R u110 Z706 110),Z1442,Z2413,Z3642⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3971,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z932 u81 81),Z1582,(R (R Z2776 u53 53) u56 56)⟩,⟨⟨Z405,Z4167,Z405,Z405⟩,(R u85 Z1107 85),(R u37 Z1911 37),(R u121 Z3028 121)⟩,⟨Z547,Z1305,(R Z2220 u108 108),Z3382⟩,⟨Z775,(R u85 Z1493 85),Z2435,Z3697⟩⟩,⟨⟨⟨Z147,Z4035,Z147,Z147⟩,Z969,Z1603,(R u120 Z2837 120)⟩,⟨Z465,(R u85 Z1157 85),(R u37 Z1974 37),(R u57 Z3106 57)⟩,⟨(R (R Z586 u28 28) u140 140),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u110 (R u106 Z2361 106) 110),Z3498⟩,⟨Z791,Z1518,Z2548,Z3824⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4067 u36 36) u100 100),(R Z190 u100 100),(R Z190 u100 100)⟩,(R (R Z1014 u28 28) u148 148),(R Z1655 u128 128),(R (R u120 Z2909 120) u128 128)⟩,⟨Z499,(R Z1206 u56 56),(R (R Z2034 u36 36) u56 56),(R (R (R Z3181 u46 46) u64 64) u190 190)⟩,⟨Z621,Z1426,Z2387,Z3557⟩,⟨Z813,Z1541,Z2613,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z3949 u36 36) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,Z903,Z1566,Z2677⟩,⟨⟨Z344,Z4133,Z344,Z344⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1873 37),(R u121 Z2942 121)⟩,⟨Z531,(R u57 Z1248 57),(R u110 (R u106 Z2161 106) 110),Z3319⟩,⟨Z734,Z1447,Z2417,Z3661⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3978,(R u1 Z104 1),(R u1 Z104 1)⟩,Z943,Z1586,(R u120 Z2792 120)⟩,⟨(R u1 Z414 1),Z1128,(R u110 (R u101 Z1936 101) 110),(R u121 Z3038 121)⟩,⟨Z554,(R (R Z1312 u28 28) u154 154),(R u37 Z2290 37),Z3415⟩,⟨Z779,Z1503,(R (R (R Z2459 u46 46) u64 64) u176 176),Z3752⟩⟩,⟨⟨⟨Z155,Z4043,Z155,Z155⟩,Z981,Z1620,(R u120 Z2841 120)⟩,⟨Z476,(R u85 Z1168 85),(R u101 Z1987 101),(R u57 Z3118 57)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1384,(R u110 (R u106 Z2367 106) 110),Z3517⟩,⟨Z795,Z1524,(R Z2565 u178 178),Z3868⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4072,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1027,Z1712,(R u57 Z2917 57)⟩,⟨(R u106 Z504 106),Z1216,(R u120 Z2051 120),(R (R Z3206 u122 122) u128 128)⟩,⟨Z647,Z1430,Z2391,Z3601⟩,⟨Z817,Z1545,(R (R Z2619 u59 59) u179 179),Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3931,(R u1 Z9 1),(R u1 Z9 1)⟩,Z823,Z1553,Z2642⟩,⟨⟨Z288,(R (R Z4105 u36 36) u100 100),Z288,Z288⟩,Z1036,Z1765,(R u57 Z2926 57)⟩,⟨Z515,Z1222,Z2064,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z669 u69 69),Z1435,Z2399,Z3610⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3959,(R u65 Z65 65),(R u65 Z65 65)⟩,Z922,Z1573,(R u120 Z2686 120)⟩,⟨⟨Z372,Z4145,Z372,Z372⟩,(R u21 Z1081 21),(R u101 Z1891 101),(R u57 Z2948 57)⟩,⟨Z539,(R u121 Z1271 121),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3327⟩,⟨Z756,(R u85 Z1475 85),Z2425,Z3670⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4019,(R u65 Z127 65),(R u65 Z127 65)⟩,Z954,Z1592,(R Z2804 u117 117)⟩,⟨(R u65 Z443 65),(R u21 Z1140 21),(R u37 Z1959 37),Z3087⟩,⟨Z559,(R Z1338 u122 122),(R u110 (R u101 Z2311 101) 110),Z3427⟩,⟨Z784,Z1511,(R u57 Z2490 57),Z3811⟩⟩,⟨⟨⟨Z173,Z4055,Z173,Z173⟩,Z989,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u120 Z2886 120)⟩,⟨(R u106 Z489 106),Z1187,(R u101 Z1998 101),(R u121 Z3143 121)⟩,⟨Z603,Z1392,(R u110 (R u106 Z2373 106) 110),Z3525⟩,⟨Z806,Z1532,(R Z2589 u122 122),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3938,(R u65 Z25 65),(R u65 Z25 65)⟩,Z883,Z1558,Z2646⟩,⟨⟨(R Z322 u5 5),(R (R Z4112 u36 36) u100 100),(R Z322 u5 5),(R Z322 u5 5)⟩,Z1040,(R (R Z1788 u33 33) u36 36),(R u121 Z2935 121)⟩,⟨Z519,(R u120 Z1226 120),(R u121 (R u106 Z2093 106) 121),(R Z3259 u128 128)⟩,⟨Z683,Z1439,Z2409,Z3635⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3965,(R u65 Z70 65),(R u65 Z70 65)⟩,Z927,Z1578,Z2753⟩,⟨⟨Z402,Z4152,Z402,Z402⟩,(R u85 Z1103 85),(R u37 Z1906 37),(R u57 Z2955 57)⟩,⟨Z544,Z1288,(R Z2217 u108 108),Z3353⟩,⟨Z772,(R u85 Z1487 85),Z2429,Z3692⟩⟩,⟨⟨⟨Z139,Z4027,Z139,Z139⟩,(R Z962 u17 17),Z1598,(R (R Z2827 u53 53) u56 56)⟩,⟨Z459,(R u21 Z1144 21),(R u37 Z1970 37),(R (R Z3102 u108 108) u122 122)⟩,⟨Z566,Z1353,(R u110 (R u106 Z2356 106) 110),Z3489⟩,⟨Z788,Z1515,Z2541,Z3820⟩⟩,⟨⟨⟨Z181,Z4062,Z181,Z181⟩,Z1001,Z1646,(R (R u120 Z2906 120) u128 128)⟩,⟨Z496,Z1196,Z2011,Z3158⟩,⟨(R Z615 u108 108),Z1423,Z2383,Z3550⟩,⟨Z810,Z1538,Z2594,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3944,(R u1 Z38 1),(R u1 Z38 1)⟩,Z898,Z1562,Z2656⟩,⟨⟨Z334,Z4126,Z334,Z334⟩,(R u85 Z1060 85),(R (R Z1813 u97 97) u100 100),(R u121 Z2939 121)⟩,⟨Z524,(R u57 Z1239 57),(R u121 Z2106 121),Z3263⟩,⟨(R u110 Z713 110),Z1444,Z2414,Z3645⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3972,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z934 u81 81),Z1583,(R (R Z2777 u53 53) u56 56)⟩,⟨Z406,(R u85 Z1109 85),(R u101 Z1932 101),(R u121 Z3029 121)⟩,⟨Z548,(R (R Z1309 u28 28) u154 154),(R Z2221 u108 108),Z3384⟩,⟨Z776,Z1496,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3703⟩⟩,⟨⟨⟨Z149,(R (R Z4038 u36 36) u100 100),Z149,Z149⟩,Z970,Z1605,(R u120 Z2838 120)⟩,⟨Z470,(R u85 Z1159 85),(R Z1983 u167 167),(R u57 Z3111 57)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u110 (R u106 Z2362 106) 110),Z3500⟩,⟨Z792,Z1519,Z2560,Z3825⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4069,(R Z191 u100 100),(R Z191 u100 100)⟩,(R (R Z1015 u28 28) u148 148),(R Z1656 u128 128),(R (R u120 Z2910 120) u128 128)⟩,⟨(R u106 Z500 106),Z1213,(R u120 Z2045 120),(R (R (R Z3182 u46 46) u64 64) u190 190)⟩,⟨(R Z640 u5 5),Z1427,Z2388,Z3559⟩,⟨Z814,Z1542,(R (R Z2615 u59 59) u179 179),Z3918⟩⟩⟩,⟨⟨⟨⟨(R Z61 u130 130),Z3951,(R Z61 u130 130),(R Z61 u130 130)⟩,(R Z904 u17 17),Z1569,(R u120 Z2678 120)⟩,⟨⟨Z346,Z4134,Z346,Z346⟩,Z1076,(R u37 Z1875 37),(R u121 Z2943 121)⟩,⟨Z532,(R u57 Z1251 57),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3321⟩,⟨Z743,(R u21 Z1449 21),Z2418,Z3663⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3979,(R u65 Z116 65),(R u65 Z116 65)⟩,Z944,Z1587,(R u120 Z2794 120)⟩,⟨(R u1 Z415 1),Z1129,(R u101 Z1938 101),(R u121 Z3039 121)⟩,⟨Z555,(R (R Z1314 u28 28) u154 154),(R u37 Z2291 37),Z3417⟩,⟨Z780,Z1504,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3755⟩⟩,⟨⟨⟨Z158,Z4048,Z158,Z158⟩,Z982,(R (R Z1627 u28 28) u160 160),(R u120 Z2842 120)⟩,⟨(R Z481 u42 42),(R u85 Z1169 85),(R u101 Z1988 101),(R Z3129 u53 53)⟩,⟨Z592,Z1388,(R u110 (R u106 Z2368 106) 110),Z3519⟩,⟨Z796,Z1525,(R Z2567 u178 178),Z3871⟩⟩,⟨⟨⟨(R Z271 u5 5),Z4076,(R Z271 u5 5),(R Z271 u5 5)⟩,Z1029,(R (R (R Z1734 u33 33) u36 36) u42 42),(R u57 Z2918 57)⟩,⟨(R u106 Z505 106),(R u120 Z1217 120),Z2052,Z3211⟩,⟨Z648,Z1431,Z2392,Z3602⟩,⟨Z819,Z1546,Z2626,Z3924⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3932,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z824,Z1554,Z2643⟩,⟨⟨Z289,(R (R Z4106 u36 36) u100 100),Z289,Z289⟩,Z1037,Z1782,(R u57 Z2927 57)⟩,⟨Z516,(R u120 Z1223 120),(R u57 Z2076 57),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R Z670 u69 69),Z1436,Z2401,Z3612⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3960,(R u65 Z67 65),(R u65 Z67 65)⟩,Z923,Z1574,Z2688⟩,⟨⟨(R Z374 u136 136),Z4146,(R Z374 u136 136),(R Z374 u136 136)⟩,(R u21 Z1083 21),(R u101 Z1895 101),(R u57 Z2950 57)⟩,⟨Z541,(R u121 Z1274 121),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3328⟩,⟨Z760,(R u85 Z1478 85),Z2426,Z3689⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4022 u36 36) u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,Z956,Z1595,Z2806⟩,⟨(R u65 Z446 65),(R u21 Z1141 21),(R u37 Z1960 37),(R (R (R Z3099 u108 108) u122 122) u128 128)⟩,⟨Z560,(R Z1339 u122 122),(R u101 Z2316 101),Z3445⟩,⟨Z785,Z1512,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3816⟩⟩,⟨⟨⟨Z175,Z4056,Z175,Z175⟩,Z990,Z1635,(R u120 Z2889 120)⟩,⟨Z491,Z1188,(R u101 Z1999 101),(R u121 Z3144 121)⟩,⟨Z612,Z1393,(R u110 (R u106 Z2374 106) 110),Z3545⟩,⟨Z807,Z1533,(R Z2591 u122 122),Z3903⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3939,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z894,Z1559,Z2647⟩,⟨⟨(R Z323 u5 5),(R (R Z4113 u36 36) u100 100),(R Z323 u5 5),(R Z323 u5 5)⟩,Z1041,Z1808,(R u121 Z2936 121)⟩,⟨Z520,(R u120 Z1227 120),(R u121 (R u106 Z2096 106) 121),(R Z3260 u128 128)⟩,⟨Z688,Z1440,Z2411,Z3639⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3966,(R u65 Z71 65),(R u65 Z71 65)⟩,Z929,Z1579,Z2770⟩,⟨⟨Z403,Z4153,Z403,Z403⟩,(R u85 Z1104 85),(R u37 Z1908 37),(R u121 Z3026 121)⟩,⟨Z545,Z1294,(R Z2218 u108 108),Z3373⟩,⟨Z773,(R u85 Z1488 85),Z2430,Z3694⟩⟩,⟨⟨⟨Z141,Z4033,Z141,Z141⟩,Z967,Z1599,(R (R Z2829 u53 53) u56 56)⟩,⟨Z460,(R Z1154 u151 151),(R u37 Z1971 37),(R (R (R Z3104 u108 108) u122 122) u128 128)⟩,⟨Z567,Z1358,(R u110 Z2358 110),Z3491⟩,⟨Z789,Z1516,Z2542,Z3821⟩⟩,⟨⟨⟨Z184,Z4063,Z184,Z184⟩,(R (R Z1011 u28 28) u148 148),Z1653,(R (R u120 Z2907 120) u128 128)⟩,⟨Z497,Z1199,Z2020,(R (R (R Z3179 u46 46) u64 64) u190 190)⟩,⟨(R Z616 u108 108),Z1424,Z2385,Z3551⟩,⟨Z811,Z1539,Z2607,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3945,(R u1 Z39 1),(R u1 Z39 1)⟩,Z899,Z1563,Z2662⟩,⟨⟨Z335,Z4131,Z335,Z335⟩,(R u85 Z1062 85),(R (R Z1814 u97 97) u100 100),(R u121 Z2940 121)⟩,⟨Z528,(R u57 Z1242 57),(R u121 Z2109 121),Z3317⟩,⟨Z718,Z1445,Z2415,Z3649⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3973,(R u1 Z102 1),(R u1 Z102 1)⟩,Z936,Z1584,(R u120 Z2790 120)⟩,⟨(R u1 Z408 1),(R u85 Z1110 85),(R u110 (R u101 Z1933 101) 110),(R u121 Z3036 121)⟩,⟨Z550,(R (R Z1310 u28 28) u154 154),Z2222,Z3388⟩,⟨Z777,Z1500,(R (R (R Z2457 u44 44) u46 46) u176 176),Z3704⟩⟩,⟨⟨⟨Z152,Z4041,Z152,Z152⟩,Z971,Z1606,(R u120 Z2839 120)⟩,⟨Z471,(R u85 Z1166 85),(R u101 Z1985 101),(R u57 Z3112 57)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u110 Z2365 110),Z3501⟩,⟨Z793,Z1520,(R Z2562 u178 178),Z3854⟩⟩,⟨⟨⟨Z247,Z4070,Z247,Z247⟩,Z1016,(R Z1657 u128 128),(R (R u120 Z2911 120) u128 128)⟩,⟨(R u106 Z501 106),Z1214,Z2046,(R (R (R Z3184 u46 46) u64 64) u190 190)⟩,⟨(R Z644 u5 5),Z1428,Z2389,Z3598⟩,⟨Z815,Z1543,(R (R Z2616 u59 59) u179 179),Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3952,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z906 u17 17),Z1570,(R u120 Z2680 120)⟩,⟨⟨(R Z347 u69 69),Z4139,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u21 Z1077 21),(R u37 Z1879 37),(R u121 Z2944 121)⟩,⟨Z533,(R Z1256 u17 17),Z2170,Z3322⟩,⟨(R Z745 u143 143),(R u21 Z1452 21),Z2420,Z3665⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3980,(R u65 Z117 65),(R u65 Z117 65)⟩,Z945,Z1588,(R u120 Z2795 120)⟩,⟨(R u1 Z417 1),(R u21 Z1130 21),(R u110 (R u101 Z1939 101) 110),(R u121 Z3040 121)⟩,⟨Z556,Z1328,(R (R Z2299 u46 46) u173 173),Z3418⟩,⟨Z781,Z1506,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3756⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4049,(R Z163 u36 36),(R Z163 u36 36)⟩,(R Z983 u81 81),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2849⟩,⟨(R Z484 u42 42),(R u85 Z1170 85),(R u101 Z1995 101),(R u121 Z3132 121)⟩,⟨Z596,Z1389,(R u110 Z2369 110),Z3521⟩,⟨Z797,Z1527,Z2580,Z3895⟩⟩,⟨⟨⟨Z284,Z4077,Z284,Z284⟩,Z1031,(R u106 Z1755 106),(R u57 Z2923 57)⟩,⟨Z506,(R u120 Z1218 120),(R u120 Z2053 120),Z3226⟩,⟨Z660,Z1432,Z2394,Z3606⟩,⟨Z820,Z1547,Z2627,Z3925⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3933,(R u65 Z19 65),(R u65 Z19 65)⟩,Z825,Z1556,Z2644⟩,⟨⟨(R Z296 u69 69),(R (R Z4107 u36 36) u100 100),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1038,Z1785,(R u57 Z2928 57)⟩,⟨Z517,(R u120 Z1224 120),(R u57 Z2080 57),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z671,Z1437,Z2402,Z3613⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3963,(R u65 Z68 65),(R u65 Z68 65)⟩,Z924,Z1576,(R u120 Z2691 120)⟩,⟨⟨Z400,Z4147,Z400,Z400⟩,(R u21 Z1085 21),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z2951 57)⟩,⟨Z542,(R u121 Z1277 121),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3351⟩,⟨Z769,(R u85 Z1481 85),Z2427,Z3690⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4025,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z957 u17 17),Z1596,Z2823⟩,⟨(R u65 Z447 65),(R u21 Z1142 21),(R u37 Z1961 37),(R (R Z3100 u122 122) u128 128)⟩,⟨Z564,(R Z1340 u122 122),(R u101 Z2317 101),Z3446⟩,⟨Z786,Z1513,(R u121 Z2516 121),Z3817⟩⟩,⟨⟨⟨Z178,Z4057,Z178,Z178⟩,Z992,Z1640,(R u120 Z2892 120)⟩,⟨(R u106 Z492 106),Z1193,(R u101 Z2000 101),(R u121 Z3150 121)⟩,⟨(R Z613 u108 108),Z1421,(R u110 Z2379 110),Z3546⟩,⟨Z808,Z1536,(R Z2592 u122 122),(R (R Z3906 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3940,Z35,Z35⟩,Z896,Z1560,Z2649⟩,⟨⟨(R Z326 u5 5),Z4124,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u21 Z1050 21),Z1809,(R u121 Z2937 121)⟩,⟨Z521,(R u120 Z1228 120),(R u121 (R u106 Z2100 106) 121),(R Z3261 u128 128)⟩,⟨(R (R Z693 u46 46) u142 142),Z1441,Z2412,Z3641⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z3969 u36 36) u100 100),(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z930 u81 81),Z1580,Z2771⟩,⟨⟨Z404,Z4166,Z404,Z404⟩,(R u85 Z1106 85),(R u37 Z1909 37),(R u121 Z3027 121)⟩,⟨Z546,Z1296,(R Z2219 u108 108),Z3380⟩,⟨Z774,(R u85 Z1490 85),Z2432,Z3696⟩⟩,⟨⟨⟨Z146,Z4034,Z146,Z146⟩,Z968,Z1600,(R (R Z2830 u53 53) u56 56)⟩,⟨Z462,(R u85 Z1156 85),(R u37 Z1972 37),Z3105⟩,⟨Z570,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u110 Z2359 110),Z3495⟩,⟨Z790,Z1517,Z2547,Z3823⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4064,(R Z189 u100 100),(R Z189 u100 100)⟩,(R (R Z1013 u28 28) u148 148),(R Z1654 u128 128),(R u120 Z2908 120)⟩,⟨(R u106 Z498 106),(R Z1205 u56 56),Z2026,(R (R Z3180 u64 64) u190 190)⟩,⟨(R Z617 u108 108),Z1425,Z2386,Z3555⟩,⟨Z812,Z1540,Z2610,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3946,(R u1 Z43 1),(R u1 Z43 1)⟩,Z901,Z1565,(R u120 Z2674 120)⟩,⟨⟨Z343,Z4132,Z343,Z343⟩,(R u85 Z1066 85),(R (R Z1815 u97 97) u100 100),(R u121 Z2941 121)⟩,⟨Z529,(R u57 Z1245 57),(R u110 (R u106 Z2150 106) 110),Z3318⟩,⟨Z724,Z1446,Z2416,Z3651⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3974,(R u1 Z103 1),(R u1 Z103 1)⟩,Z941,Z1585,(R u120 Z2791 120)⟩,⟨(R u1 Z411 1),(R u85 Z1111 85),(R u101 Z1934 101),(R u121 Z3037 121)⟩,⟨Z551,(R (R Z1311 u28 28) u154 154),(R u37 Z2287 37),Z3412⟩,⟨Z778,Z1501,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3750⟩⟩,⟨⟨⟨Z153,Z4042,Z153,Z153⟩,Z980,Z1608,(R u120 Z2840 120)⟩,⟨Z473,(R u85 Z1167 85),(R u101 Z1986 101),(R u57 Z3117 57)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1375,(R u110 (R u106 Z2366 106) 110),Z3505⟩,⟨Z794,Z1521,(R Z2563 u178 178),Z3866⟩⟩,⟨⟨⟨Z262,Z4071,Z262,Z262⟩,Z1018,(R Z1658 u128 128),(R u57 Z2915 57)⟩,⟨Z502,(R u120 Z1215 120),(R u120 Z2047 120),(R u110 Z3204 110)⟩,⟨Z645,Z1429,Z2390,Z3599⟩,⟨Z816,Z1544,(R (R Z2618 u59 59) u179 179),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3953,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z908 u17 17),Z1571,Z2682⟩,⟨⟨(R Z348 u69 69),Z4140,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u21 Z1078 21),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u121 Z2945 121) u122 122)⟩,⟨Z534,(R u121 Z1265 121),Z2181,Z3323⟩,⟨(R Z747 u143 143),(R u21 Z1456 21),Z2421,Z3666⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4017,(R u65 Z118 65),(R u65 Z118 65)⟩,Z946,Z1589,Z2797⟩,⟨(R u65 Z434 65),(R u21 Z1131 21),(R u110 (R u101 Z1940 101) 110),(R u121 Z3041 121)⟩,⟨Z557,(R Z1336 u122 122),(R u110 (R u101 Z2304 101) 110),Z3424⟩,⟨Z782,Z1507,(R (R Z2486 u108 108) u128 128),Z3767⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4050,(R Z164 u36 36),(R Z164 u36 36)⟩,(R Z985 u81 81),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2850⟩,⟨Z486,Z1180,(R u101 Z1996 101),(R u121 Z3137 121)⟩,⟨Z597,Z1390,(R u110 Z2370 110),Z3522⟩,⟨Z804,Z1529,Z2583,Z3896⟩⟩,⟨⟨⟨Z285,Z4078,Z285,Z285⟩,Z1034,(R u106 Z1758 106),(R u57 Z2924 57)⟩,⟨Z512,Z1219,(R u120 Z2057 120),Z3231⟩,⟨(R Z666 u69 69),Z1433,Z2395,Z3608⟩,⟨Z821,Z1550,Z2639,(R (R Z3928 u36 36) u100 100)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
