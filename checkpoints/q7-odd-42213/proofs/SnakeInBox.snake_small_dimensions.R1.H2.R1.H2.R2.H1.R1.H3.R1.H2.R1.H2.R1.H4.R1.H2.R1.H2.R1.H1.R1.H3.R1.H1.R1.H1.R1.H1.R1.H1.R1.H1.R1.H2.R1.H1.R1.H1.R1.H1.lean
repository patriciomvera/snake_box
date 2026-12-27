import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2728004 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211631) (lf 57349) (lf 57349)) (lf 53328528744465) (lf 69823350956063) (lf 1892455)) (node (node (lf 9887797121270329483268) (lf 100066832859176) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1035927981531652230) (lf 15637995717) (lf 2056403)) (node (lf 99516339658901) (lf 11215908654132681342992) (lf 1728595) (lf 9445881521099733975230)) (node (lf 10404368998033204142098) (lf 12953526453) (lf 139103322218653) (lf 3506485))) (node (node (node (lf 13221568645) (lf 3473789) (lf 13221568645) (lf 13221568645)) (lf 106113677893777) (lf 140200551833775) (lf 9076870068535266164902)) (node (node (lf 113811198713999) (lf 138550679928886) (lf 113811198713999) (lf 113811198713999)) (lf 8560118009301034123400) (lf 14631420108) (lf 17249001657)) (node (lf 47830433718279) (lf 3959873587) (lf 14094467220) (lf 3260675)) (node (lf 51129505521685) (lf 16845873339) (lf 69825364418639) (lf 3522881))) (node (node (node (lf 11208302727) (lf 85772107743256) (lf 11208302727) (lf 11208302727)) (lf 55528894275589) (lf 141300197728417) (lf 68726792429613)) (node (node (lf 7674638256168252850312) (lf 138553766936676) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12685025453) (lf 14832738445) (lf 16980598971)) (node (lf 118208171532435) (lf 103916265447589) (lf 6376104027) (lf 3424537)) (node (lf 1302559) (lf 68723839311925) (lf 122609976598687) (lf 3293521))) (node (node (node (lf 9731907719) (lf 117658213859356) (lf 9731907719) (lf 9731907719)) (lf 56628540153895) (lf 15369543813) (lf 131407143362735)) (node (lf 15944596496403) (lf 7449600047) (lf 13893165199) (lf 1153060609606910140)) (node (lf 1261021641035644936) (lf 105015777091735) (lf 68725718605853) (lf 3375401)) (node (lf 1318945) (lf 139100905971885) (lf 1153045214564941984) (lf 3514795)))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 1204359) (lf 1204359)) (lf 88521357631633) (lf 69823216607263) (lf 13208364209916567371814)) (node (node (lf 95118293049477) (lf 138549740404776) (lf 95118293049477) (lf 95118293049477)) (lf 57727649128487) (lf 15637979273) (lf 1728691)) (node (lf 12147957909) (lf 106114751766697) (lf 1761491) (lf 17249067261)) (node (lf 120407194837147) (lf 12953526441) (lf 139103053652125) (lf 3424567))) (node (node (node (lf 13221666949) (lf 3383707) (lf 13221666949) (lf 13221666949)) (lf 123705863905425) (lf 9371810785588751483038) (lf 15638257893)) (node (node (lf 927837191354310790) (lf 125357211287616) (lf 927837191354310790) (lf 927837191354310790)) (lf 1433773) (lf 7315529805) (lf 17181884600)) (node (lf 47832447049751) (lf 12550840499) (lf 47834326425623) (lf 3416479)) (node (lf 85837127663781805736230924) (lf 12550824091) (lf 140202833862875) (lf 3293509))) (node (node (node (lf 13355835527) (lf 105563317338136) (lf 13355835527) (lf 13355835527)) (lf 99517145063557) (lf 9445602263833815416992) (lf 139104127590573)) (node (node (lf 1812111379) (lf 139653412798566) (lf 1812111379) (lf 1812111379)) (lf 11611185293) (lf 6376005711) (lf 1144052860663316666)) (node (lf 118209782210711) (lf 846777897163571348) (lf 14832853203) (lf 3195163)) (node (lf 86441664369572614550798350) (lf 33538661785629) (lf 1585320401457348688) (lf 3424599))) (node (node (node (lf 84122371432581) (lf 1277980) (lf 84122371432581) (lf 84122371432581)) (lf 10847144907794660253702) (lf 1468220762757849094) (lf 1007715)) (node (lf 29139004497941) (lf 16040468655) (lf 1712209) (lf 2089087)) (node (lf 88520954929289) (lf 9076653869361651925142) (lf 68725718491165) (lf 3522857)) (node (lf 53328528793629) (lf 9298023808194401697948) (lf 15504023779) (lf 3424613)))) (node (node (node (node (lf 1409359877) (lf 3252619) (lf 1409359877) (lf 1409359877)) (lf 106113677910169) (lf 106115691372703) (lf 131407143526599)) (node (node (lf 918828892453707908) (lf 123157382692916) (lf 918828892453707908) (lf 918828892453707908)) (lf 10920940892388331929608) (lf 127557309087880) (lf 2023639)) (node (lf 12147925125) (lf 864788446912544936) (lf 14430134419) (lf 17249050849)) (node (lf 981886983952629915) (lf 1531963) (lf 69825498701915) (lf 3359035))) (node (node (node (lf 2617319431) (lf 3539327) (lf 2617319431) (lf 2617319431)) (lf 8265006124671490523280) (lf 1441187619047702560) (lf 15638257833)) (node (node (lf 114908697059469) (lf 123159664394326) (lf 114908697059469) (lf 114908697059469)) (lf 3288703013) (lf 7315628109) (lf 8523849851)) (node (lf 118207768879251) (lf 12550824083) (lf 1540282755446259734) (lf 3383707)) (node (lf 121506840682645) (lf 35738222026805) (lf 123710025162911) (lf 3342663))) (node (node (node (lf 7305658333200028598407) (lf 1245208) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 125906229436549) (lf 15369609413) (lf 138554371571884)) (node (lf 12013707411) (lf 8707709976289488437388) (lf 7449731143) (lf 1711436586065559612)) (node (lf 7896026205551489900690) (lf 1499191) (lf 16846151899) (lf 3490077)) (node (lf 87421577519247) (lf 106115557187741) (lf 1585320401323032608) (lf 3359067))) (node (node (node (lf 92919001391241) (lf 105563719991326) (lf 92919001391241) (lf 92919001391241)) (lf 127005875314855) (lf 13893165191) (lf 811059)) (node (lf 10182836931262867980292) (lf 16040583343) (lf 15101206735) (lf 1720444884026638398)) (node (lf 720660063086346376) (lf 106115288719541) (lf 123709890977949) (lf 3309867)) (node (lf 35736342749201) (lf 35738356244535) (lf 13134568226422340206628) (lf 3359079)))) (node (node (node (node (lf 4630683653) (lf 3375485) (lf 4630683653) (lf 4630683653)) (lf 123708011454623) (lf 105015911309471) (lf 9076870068535266394310)) (node (node (lf 96216999387271) (lf 123157516910646) (lf 96216999387271) (lf 96216999387271)) (lf 101716168335497) (lf 181425459019852) (lf 17114783927)) (node (lf 47830433718291) (lf 1466419) (lf 14161584277) (lf 3162371)) (node (lf 51129505521691) (lf 8254906427) (lf 69825498701903) (lf 3375425))) (node (node (node (lf 4764917767) (lf 92368640737296) (lf 4764917767) (lf 4764917767)) (lf 29139809902597) (lf 106115691389089) (lf 15638241449)) (node (node (lf 6493974569610265067656) (lf 125359358771296) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7315234853) (lf 15906513101) (lf 8523833403)) (node (lf 100615582834823) (lf 1387141674136125460) (lf 1108007568553951382) (lf 3178773)) (node (lf 8117288054694580748428) (lf 68723570860085) (lf 140202699612375) (lf 3260747))) (node (node (node (lf 22541666164741) (lf 92369446043676) (lf 22541666164741) (lf 22541666164741)) (lf 1026919682631049348) (lf 15369543813) (lf 1648378493358686254)) (node (lf 14161207443) (lf 3288719375) (lf 14966989007) (lf 141304224768221)) (node (lf 18143619768341) (lf 1396146124410372118) (lf 9224371956933029675162) (lf 3522847)) (node (lf 8191210140627843104918) (lf 106115557138589) (lf 141302345474209) (lf 3375457))) (node (node (node (lf 6198790635083801870468) (lf 126454441230366) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 127005875298439) (lf 127008023109831) (lf 2023651)) (node (lf 99516339626131) (lf 35737416622121) (lf 14027432081) (lf 141304358887615)) (node (lf 828750302635262088) (lf 12953526455) (lf 16980386013) (lf 3375413)) (node (lf 35736342732817) (lf 35738356211743) (lf 1062977070778040516) (lf 3539303))))) (node (node (node (node (node (lf 141838207991812) (lf 3285391) (lf 141838207991812) (lf 141838207991812)) (lf 53330676293657) (lf 69823216705591) (lf 61029942616103)) (node (node (lf 86321394720901) (lf 105564391079976) (lf 86321394720901) (lf 86321394720901)) (lf 1384489) (lf 13356277897) (lf 2056371)) (node (lf 10537345173) (lf 106114751783081) (lf 6107619411) (lf 9445881521099197104318)) (node (lf 10404369013426366930962) (lf 101716973658265) (lf 16980353229) (lf 3522869))) (node (node (node (lf 11074117765) (lf 3506557) (lf 11074117765) (lf 11074117765)) (lf 123705863938193) (lf 140200551833759) (lf 9076870067985174806694)) (node (node (lf 113810124955783) (lf 139650191573046) (lf 113810124955783) (lf 113810124955783)) (lf 8560118009301034107016) (lf 1679437) (lf 17248886969)) (node (lf 47832447000599) (lf 3691405331) (lf 120960373522580) (lf 3293443)) (node (lf 51131384602653) (lf 12819325107) (lf 69825364418591) (lf 3547567))) (node (node (node (lf 13355786375) (lf 86871619387416) (lf 13355786375) (lf 13355786375)) (lf 10773348923201055662084) (lf 141300197695649) (lf 1639370194458083372)) (node (node (lf 7674638256168252833928) (lf 139653278580836) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879686285) (lf 15906480269) (lf 17114816731)) (node (lf 118209782145171) (lf 103916265447573) (lf 6376087579) (lf 3473689)) (node (lf 34636696870935) (lf 35738221912093) (lf 140202699579551) (lf 3342673))) (node (node (node (lf 92919001325703) (lf 123155772080156) (lf 92919001325703) (lf 92919001325703)) (lf 56627600613383) (lf 1630279) (lf 140203773255855)) (node (lf 29138736029715) (lf 11879702695) (lf 16040845519) (lf 1153060609606779068)) (node (lf 1261025489527685128) (lf 101717107859607) (lf 68725987057741) (lf 3408169)) (node (lf 18144022470681) (lf 139100905971869) (lf 1153045214564843680) (lf 3539297)))) (node (node (node (node (lf 9798992004) (lf 3359091) (lf 9798992004) (lf 9798992004)) (lf 106113677910173) (lf 106115691405495) (lf 13208337187768711561254)) (node (node (lf 112710479093893) (lf 139649252048936) (lf 112710479093893) (lf 112710479093893)) (lf 57727649128457) (lf 127557309087940) (lf 1126035161941164210)) (node (lf 99516339626117) (lf 97318390276241) (lf 1794259) (lf 17249067233)) (node (lf 120407060603027) (lf 12953526425) (lf 9298167940976811278492) (lf 3473719))) (node (node (node (lf 13221798021) (lf 3408255) (lf 13221798021) (lf 13221798021)) (lf 123708011454617) (lf 1581121) (lf 15638257893)) (node (node (lf 1187857) (lf 1572928) (lf 1187857) (lf 1187857)) (lf 1532077) (lf 5436448781) (lf 16510681272)) (node (lf 47832446984199) (lf 12148170899) (lf 1540282755446358086) (lf 3449251)) (node (lf 103914386186381) (lf 16845856923) (lf 123710025195679) (lf 3342661))) (node (node (node (lf 11208417415) (lf 123155503644696) (lf 11208417415) (lf 11208417415)) (lf 125905424130181) (lf 1613893) (lf 139104127393965)) (node (node (lf 1812127763) (lf 2064508) (lf 1812127763) (lf 1812127763)) (lf 15906218149) (lf 7449747535) (lf 2072701)) (node (lf 118209782145159) (lf 828761849185206420) (lf 16846135515) (lf 3293467)) (node (lf 86441664369572614550765582) (lf 68723570810925) (lf 1585320401457348640) (lf 3473751))) (node (node (node (lf 9731907717) (lf 138548935098396) (lf 9731907717) (lf 9731907717)) (lf 100617059377319) (lf 1468229558850871302) (lf 1007699)) (node (lf 29138736029701) (lf 12819226791) (lf 53331750412305) (lf 1720444884832075870)) (node (lf 101715631349909) (lf 9076626847213796245654) (lf 12839492372788972978204) (lf 3162411)) (node (lf 18144022437905) (lf 9298023808194401632412) (lf 15436906723) (lf 3457381)))) (node (node (node (node (lf 4630585349) (lf 3449251) (lf 4630585349) (lf 4630585349)) (lf 123705863954585) (lf 106115691307167) (lf 131407143526567)) (node (node (lf 25840603766799) (lf 1474612) (lf 25840603766799) (lf 25840603766799)) (lf 10920940892388331913224) (lf 127557309071496) (lf 2023607)) (node (lf 6641530511650192507012) (lf 864788446912544912) (lf 14698569875) (lf 17249050817)) (node (lf 981886983952621714) (lf 4228358203) (lf 53332690001999) (lf 3391803))) (node (node (node (lf 4764803079) (lf 83572547584016) (lf 4764803079) (lf 4764803079)) (lf 1351717) (lf 1441187619047604256) (lf 15638257833)) (node (node (lf 114909770817677) (lf 1753174) (lf 114909770817677) (lf 114909770817677)) (lf 4094042157) (lf 7315496973) (lf 8389615707)) (node (lf 87421443301511) (lf 837769598330101906) (lf 118211661586583) (lf 3178761)) (node (lf 121508719763613) (lf 35738222026781) (lf 140202833862863) (lf 3162443))) (node (node (node (lf 1122313) (lf 138548666662936) (lf 1122313) (lf 1122313)) (lf 810742502202318980) (lf 13758931077) (lf 1957999)) (node (lf 14161191059) (lf 1433647) (lf 7449862223) (lf 14020088513050138345532)) (node (lf 7896026202252887867526) (lf 11437260579116744491030) (lf 14967070875) (lf 3522845)) (node (lf 105014031999119) (lf 103916399665309) (lf 141302345490653) (lf 3178845))) (node (node (node (lf 10268844169) (lf 117658348077086) (lf 10268844169) (lf 10268844169)) (lf 127004935774343) (lf 15503909063) (lf 679987)) (node (lf 86321931657363) (lf 16040452239) (lf 14027448465) (lf 141304358985967)) (node (lf 828750302635278484) (lf 101717107974313) (lf 16980353243) (lf 3326251)) (node (lf 53330676293663) (lf 35738356244511) (lf 13134550210374361710628) (lf 3408231)))) (node (node (node (node (lf 9463472261) (lf 3391869) (lf 9463472261) (lf 9463472261)) (lf 88521223381137) (lf 140200551866551) (lf 9076870068535266394278)) (node (node (lf 113809185431687) (lf 125356540198966) (lf 113809185431687) (lf 113809185431687)) (lf 101716168319113) (lf 1695949) (lf 16577781975)) (node (lf 30238650343447) (lf 3691421747) (lf 14832672917) (lf 3187075)) (node (lf 33537051025429) (lf 94905178124558541550665754) (lf 53332689936415) (lf 3408193))) (node (node (node (lf 4765048839) (lf 105562780467216) (lf 4765048839) (lf 4765048839)) (lf 55528894308389) (lf 141300197744801) (lf 1908905)) (node (node (lf 7674566190327676371080) (lf 1835104) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7315365933) (lf 14832738501) (lf 8255135803)) (node (lf 118207768879239) (lf 1387137825643986964) (lf 1108003719927611542) (lf 3277077)) (node (lf 8117414157133615939732) (lf 68723570860061) (lf 122610245099679) (lf 3293515))) (node (node (node (lf 22541666230281) (lf 98966515908636) (lf 22541666230281) (lf 22541666230281)) (lf 1368103) (lf 15369609413) (lf 1648386740299874350)) (node (lf 12013756563) (lf 7449485359) (lf 16040730831) (lf 141304224653533)) (node (lf 13745439023113) (lf 1396149973036613654) (lf 1810525) (lf 3178789)) (node (lf 8191210140627843104910) (lf 139101174472885) (lf 141302345375905) (lf 3408225))) (node (node (node (lf 1155085) (lf 1294366) (lf 1155085) (lf 1155085)) (lf 819750800968704134) (lf 127008023044231) (lf 2023635)) (node (lf 10537312403) (lf 35737416605737) (lf 123709085556881) (lf 140204578824383)) (node (lf 32437673631771) (lf 12416639145) (lf 15101304989) (lf 3391797)) (node (lf 53328528777233) (lf 69823350956087) (lf 1062977070778040484) (lf 3178861))))) (node (node (node (node (node (lf 1106053) (lf 3309935) (lf 1106053) (lf 1106053)) (lf 53330676293649) (lf 69823216672815) (lf 61029808136231)) (node (node (lf 95118293082253) (lf 117659019165736) (lf 95118293082253) (lf 95118293082253)) (lf 26940786663461) (lf 15638077639) (lf 1859795)) (node (lf 99516071190661) (lf 97318524493969) (lf 5839151123) (lf 9445881518900173848766)) (node (lf 87421711769747) (lf 12416622761) (lf 14832738461) (lf 3359031))) (node (node (node (lf 13221601413) (lf 3539325) (lf 13221601413) (lf 13221601413)) (lf 123708011454621) (lf 140200551768223) (lf 1908841)) (node (node (lf 113811198828687) (lf 117660629778496) (lf 113811198828687) (lf 113811198828687)) (lf 385069) (lf 5436448837) (lf 17181884648)) (node (lf 47832446984211) (lf 3959840787) (lf 14765555860) (lf 3326211)) (node (lf 51131384569877) (lf 12819325083) (lf 69825364353055) (lf 3178821))) (node (node (node (lf 10134610055) (lf 98966247473176) (lf 10134610055) (lf 10134610055)) (lf 99517413531813) (lf 7121298999747529801888) (lf 1639378441399271468)) (node (node (lf 1204243) (lf 1884262) (lf 1204243) (lf 1204243)) (lf 15906250925) (lf 1695823) (lf 17114816699)) (node (lf 100615985488007) (lf 101716973625493) (lf 104576584825608357357961242) (lf 3490073)) (node (lf 52231030431771) (lf 68723839311917) (lf 140202699514015) (lf 3359063))) (node (node (node (lf 10268778631) (lf 125354795368476) (lf 10268778631) (lf 10268778631)) (lf 56628540203047) (lf 56630687948871) (lf 131407076245678)) (node (lf 29139004465171) (lf 12819243183) (lf 16040714383) (lf 1139548160517701820)) (node (lf 1261025489527668744) (lf 7010591510958326464662) (lf 53332555702301) (lf 3424553)) (node (lf 18144022470673) (lf 139100905906333) (lf 1153045214430625952) (lf 3375461)))) (node (node (node (node (lf 1089541) (lf 3391859) (lf 1089541) (lf 1089541)) (lf 123705863954589) (lf 106115691405471) (lf 13208364209366475784230)) (node (node (lf 918820095555379332) (lf 100067638165556) (lf 918820095555379332) (lf 918820095555379332)) (lf 10920940892388331929636) (lf 114362498449544) (lf 2089207)) (node (lf 10537312389) (lf 106114751766673) (lf 1728659) (lf 17249067201)) (node (lf 120407194820755) (lf 12416524441) (lf 1826911) (lf 3506487))) (node (node (node (lf 7231862348606289805445) (lf 3441023) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 123708011454609) (lf 11806208975238779502624) (lf 128108608659625)) (node (node (lf 26939175837705) (lf 138551351017536) (lf 26939175837705) (lf 26939175837705)) (lf 1532079) (lf 6241755205) (lf 17181769912)) (node (lf 87421443301523) (lf 12550856883) (lf 1540282755446358038) (lf 3514795)) (node (lf 121508719730843) (lf 9224227824150620029082) (lf 123710025162959) (lf 3227975))) (node (node (node (lf 13355901063) (lf 125354526933016) (lf 13355901063) (lf 13355901063)) (lf 99517413499013) (lf 178125984538628) (lf 138554371768524)) (node (node (lf 10134659219) (lf 2080894) (lf 10134659219) (lf 10134659219)) (lf 15906349229) (lf 5436465167) (lf 1711436586065690716)) (node (lf 6715326495144419672198) (lf 846776247694688404) (lf 14832853147) (lf 3326235)) (node (lf 105014166282391) (lf 68723570810909) (lf 12986944728738600452128) (lf 3490135))) (node (node (node (lf 10268778629) (lf 139648446742556) (lf 10268778629) (lf 10268778629)) (lf 127005338443943) (lf 14430101703) (lf 1007667)) (node (lf 29139004465157) (lf 11745419407) (lf 53331750395921) (lf 1720444884832075838)) (node (lf 101715094446217) (lf 9076653869361651826838) (lf 15101305051) (lf 3195179)) (node (lf 35736342749209) (lf 9298023808193998979228) (lf 1876069) (lf 3506533)))) (node (node (node (node (lf 4630618117) (lf 3187075) (lf 4630618117) (lf 4630618117)) (lf 106113677910161) (lf 140200686117039) (lf 127008828350631)) (node (node (lf 43432789811215) (lf 139650057355316) (lf 43432789811215) (lf 43432789811215)) (lf 101716168335525) (lf 745549) (lf 17114783975)) (node (lf 1237015) (lf 864788446912512144) (lf 14832787653) (lf 17248821441)) (node (lf 1286173) (lf 4094124083) (lf 69825498701911) (lf 3522875))) (node (node (node (lf 1543626759) (lf 85771570872336) (lf 1543626759) (lf 1543626759)) (lf 29140078370853) (lf 1441187618913386528) (lf 1908965)) (node (node (lf 114910844559501) (lf 138552827412566) (lf 114910844559501) (lf 114910844559501)) (lf 3288702989) (lf 14027432133) (lf 8389615675)) (node (lf 100615985504407) (lf 1482805) (lf 1108007568553951430) (lf 3178765)) (node (lf 103914386137229) (lf 68723839311931) (lf 123710025097375) (lf 3195211))) (node (node (node (lf 13745036271623) (lf 139648178307096) (lf 13745036271623) (lf 13745036271623)) (lf 1026915284316102788) (lf 1876165) (lf 69826438291535)) (node (lf 10403111059) (lf 3288719399) (lf 7449731087) (lf 1711436585126035516)) (node (lf 7896026205551489900678) (lf 1396149973036711974) (lf 14698569883) (lf 3359007)) (node (lf 7010483411371519295630) (lf 139100906021045) (lf 141302345490641) (lf 3277149))) (node (node (node (lf 11342585993) (lf 123155906297886) (lf 11342585993) (lf 11342585993)) (lf 127005875364007) (lf 14430036103) (lf 1666398938913718322)) (node (lf 99516071190675) (lf 8781505959783715618958) (lf 123709085573265) (lf 141304358953199)) (node (lf 828746454143238280) (lf 101717107974297) (lf 14832853149) (lf 3178801)) (node (lf 35736342732825) (lf 69823350956091) (lf 130307766132933) (lf 3424615)))) (node (node (node (node (lf 10000343173) (lf 3416479) (lf 10000343173) (lf 10000343173)) (lf 106113677893785) (lf 140200551866527) (lf 8781695141208057757862)) (node (node (lf 96217938927759) (lf 126456051843126) (lf 96217938927759) (lf 96217938927759)) (lf 8560081976655523119240) (lf 1794253) (lf 16577781943)) (node (lf 47830836387863) (lf 3959857203) (lf 14765670596) (lf 3227907)) (node (lf 51129237069845) (lf 12819341499) (lf 69825498701855) (lf 3440961))) (node (node (node (lf 9597689991) (lf 123154966773776) (lf 9597689991) (lf 9597689991)) (lf 55528088969221) (lf 141300197728441) (lf 1941613)) (node (node (lf 7674638247921714299016) (lf 139653010145376) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7315234829) (lf 15906480325) (lf 17114833147)) (node (lf 118209782161559) (lf 11363464594523139899412) (lf 1108007568553853078) (lf 3375385)) (node (lf 8117414157133615939724) (lf 35738221977645) (lf 140202699612319) (lf 3342667))) (node (node (node (lf 9740061023700435124228) (lf 100066027552796) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 30239724216359) (lf 13758931077) (lf 140203773452495)) (node (lf 7748434236364146507923) (lf 4228243495) (lf 14966972615) (lf 141304224522429)) (node (lf 10330320810210796666888) (lf 101717107957927) (lf 68725987057755) (lf 3211559)) (node (lf 8191210140627843072142) (lf 106115557073053) (lf 1153045214564942032) (lf 3440993))) (node (node (node (lf 24740957921293) (lf 138549069316126) (lf 24740957921293) (lf 24740957921293)) (lf 1035927981531660455) (lf 1035945575865442438) (lf 2023603)) (node (lf 12147925139) (lf 35737416572945) (lf 15101206673) (lf 9445881521099734106334)) (node (lf 50029859676187) (lf 12416639129) (lf 139103322218701) (lf 3424565)) (node (lf 53330676293661) (lf 35738356146207) (lf 1044961022799544484) (lf 3309933))))) (node (node (node (node (node (lf 1204357) (lf 3342703) (lf 1204357) (lf 1204357)) (lf 88521357631641) (lf 69823216672799) (lf 13208364209916567371846)) (node (node (lf 112710479126669) (lf 1376296) (lf 112710479126669) (lf 112710479126669)) (lf 26940786663433) (lf 15638077637) (lf 1859763)) (node (lf 10268876933) (lf 106114751783057) (lf 6107586579) (lf 9408965512754617893054)) (node (lf 102815008792731) (lf 12416622745) (lf 16980353181) (lf 3408183))) (node (node (node (lf 11074183301) (lf 3359103) (lf 11074183301) (lf 11074183301)) (lf 106113677861009) (lf 9371810785588751548590) (lf 57731273498665)) (node (node (lf 927837190414786694) (lf 123158187999296) (lf 927837190414786694) (lf 927837190414786694)) (lf 163831125229612) (lf 6241787981) (lf 140753999036600)) (node (lf 30238650327047) (lf 12282405043) (lf 1761367) (lf 3350935)) (node (lf 85837127663781805736280084) (lf 16845889723) (lf 123710025195735) (lf 3227973))) (node (node (node (lf 11208351879) (lf 100065759117336) (lf 11208351879) (lf 11208351879)) (lf 125905692598437) (lf 9445602264933595545776) (lf 139104127590605)) (node (node (lf 1543675923) (lf 138553901154406) (lf 1543675923) (lf 1543675923)) (lf 12684992677) (lf 5436465223) (lf 16846119099)) (node (lf 118208171532423) (lf 846777897163571364) (lf 14967087323) (lf 3522841)) (node (lf 86441664369572614550798358) (lf 68723839311901) (lf 1843297) (lf 3408215))) (node (node (node (lf 11342520455) (lf 126454307012636) (lf 11342520455) (lf 11342520455)) (lf 56628540137479) (lf 56630687883271) (lf 139654017433774)) (node (lf 15944596496389) (lf 11879702671) (lf 8781650092566125265038) (lf 1153060608667254972)) (node (lf 88520954929301) (lf 9076653869361651925158) (lf 68725987057693) (lf 3457321)) (node (lf 35736342749213) (lf 7084401006900703232156) (lf 6913040483) (lf 3391845)))) (node (node (node (node (lf 872488965) (lf 3539315) (lf 872488965) (lf 872488965)) (lf 88521357598865) (lf 106115691372719) (lf 128108608413863)) (node (node (lf 918828891648401540) (lf 105565196386356) (lf 918828891648401540) (lf 918828891648401540)) (lf 10920940888539839889416) (lf 127556637982856) (lf 2023655)) (node (lf 12147990677) (lf 106114751733905) (lf 14698602707) (lf 141304358772929)) (node (lf 837756402579759250) (lf 7084382990303170461848) (lf 53332690034775) (lf 3522871))) (node (node (node (lf 1105927) (lf 3506559) (lf 1105927) (lf 1105927)) (lf 7084274890716363292816) (lf 1441187619047702576) (lf 1908967)) (node (node (lf 44533509398537) (lf 139650862661696) (lf 44533509398537) (lf 44533509398537)) (lf 12483674284) (lf 7315497029) (lf 2056315)) (node (lf 100615582834835) (lf 12282388627) (lf 1540278906820018198) (lf 3547567)) (node (lf 103914654638229) (lf 1548349) (lf 140202833862871) (lf 3293511))) (node (node (node (lf 13356032135) (lf 126454038577176) (lf 13356032135) (lf 13356032135)) (lf 125906229502117) (lf 1679557) (lf 130307430383788)) (node (node (lf 10403094675) (lf 139654889193596) (lf 10403094675) (lf 10403094675)) (lf 15906218125) (lf 6375989319) (lf 1711436586065690684)) (node (lf 7895918115861830975622) (lf 846777897163456660) (lf 14967070931) (lf 3440925)) (node (lf 122608365609119) (lf 68723570745373) (lf 1585320401457250336) (lf 3539287))) (node (node (node (lf 11342520453) (lf 92369580261406) (lf 11342520453) (lf 11342520453)) (lf 100616656707719) (lf 15503843527) (lf 811091)) (node (lf 10182728842672787832836) (lf 16040452263) (lf 1513254010252525584) (lf 1720444884831944766)) (node (lf 6789122479188201341064) (lf 9076653868811560468630) (lf 139103322218715) (lf 3244331)) (node (lf 53328528793625) (lf 1564735) (lf 13134568226422340206660) (lf 3539301)))) (node (node (node (node (lf 2483200005) (lf 3219847) (lf 2483200005) (lf 2483200005)) (lf 123705863954577) (lf 140200686117023) (lf 131407143297191)) (node (node (lf 87420906365063) (lf 105565330604086) (lf 87420906365063) (lf 87420906365063)) (lf 101716705222823) (lf 745551) (lf 17114783959)) (node (lf 30238247673875) (lf 864788446778294416) (lf 14832787605) (lf 1157564759124213952)) (node (lf 18143888236565) (lf 4094124059) (lf 53332690001951) (lf 3350935))) (node (node (node (lf 2617434119) (lf 86871082516496) (lf 2617434119) (lf 2617434119)) (lf 55528357437477) (lf 141300197744829) (lf 15638241449)) (node (node (lf 114910844690577) (lf 139652339056726) (lf 114910844690577) (lf 114910844690577)) (lf 7315267629) (lf 14832771277) (lf 8523833435)) (node (lf 118208171548823) (lf 1387141674136125476) (lf 999917328870719638) (lf 3326221)) (node (lf 6936696433977169445004) (lf 33539064504349) (lf 140202833862815) (lf 3244363))) (node (node (node (lf 22541666164743) (lf 86871887822876) (lf 22541666164743) (lf 22541666164743)) (lf 1026919682362613892) (lf 1613957) (lf 69826438291503)) (node (lf 12013723795) (lf 4228259887) (lf 14027448519) (lf 141304224768237)) (node (lf 1253401) (lf 1396149973036711958) (lf 16846119067) (lf 3490079)) (node (lf 8191075032088930599054) (lf 139100906021021) (lf 141302345490593) (lf 3318163))) (node (node (node (lf 11342651529) (lf 125354929586206) (lf 11342651529) (lf 11342651529)) (lf 127005338427527) (lf 15503777927) (lf 2056439)) (node (lf 10268876947) (lf 1450033) (lf 15101206733) (lf 141304358887647)) (node (lf 828750302635278472) (lf 12416639157) (lf 15101305037) (lf 3211569)) (node (lf 53328528777241) (lf 35738356211759) (lf 130307766132901) (lf 3457383)))) (node (node (node (node (lf 11074084997) (lf 3441021) (lf 11074084997) (lf 11074084997)) (lf 123705863938201) (lf 105015642808479) (lf 9076843046387410583718)) (node (node (lf 113810124972175) (lf 1490998) (lf 113810124972175) (lf 113810124972175)) (lf 8560118005452542083208) (lf 1794255) (lf 16577650871)) (node (lf 30238247673863) (lf 3557187603) (lf 14765670548) (lf 3252619)) (node (lf 51131384569883) (lf 12685107355) (lf 69825364451415) (lf 3506497))) (node (node (node (lf 10134560903) (lf 1179664) (lf 10134560903) (lf 10134560903)) (lf 55528894341157) (lf 141300197728433) (lf 68726792429645)) (node (node (lf 7674638256168252850316) (lf 1867876) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11879686309) (lf 15906611405) (lf 16980599003)) (node (lf 100615985488019) (lf 1387141674136010772) (lf 1794139) (lf 3408153)) (node (lf 8117414157133615890572) (lf 35738221977629) (lf 140202699579599) (lf 3178833))) (node (node (node (lf 84122371432583) (lf 105563585773596) (lf 84122371432583) (lf 84122371432583)) (lf 30239321546759) (lf 125907840311429) (lf 140203773452463)) (node (lf 1220629) (lf 7449468967) (lf 16040714439) (lf 1153060609606910172)) (node (lf 1261025489527685140) (lf 101717107957911) (lf 53332555816989) (lf 3309863)) (node (lf 8191210140077751713934) (lf 103915996946589) (lf 1013431976714698912) (lf 3490145))) (node (node (node (lf 42333143965709) (lf 139648580960286) (lf 42333143965709) (lf 42333143965709)) (lf 1035923583082487942) (lf 14027382981) (lf 2056419)) (node (lf 86321931657349) (lf 11215841098488869093392) (lf 1008921229322190992) (lf 9445881521099734106302)) (node (lf 10404224882845128286226) (lf 106115288703145) (lf 123709890863261) (lf 3473717)) (node (lf 35736342700049) (lf 69823350956079) (lf 1062977070777794724) (lf 3342701))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23460f383f90861 0xd961b2867d06d9 0xdb63a088130fb9 0x42c12683df069d) (w 0x234e19383688fbb 0x23560858249069d 0x101c46bc6b10ddd 0xb1c16481b691b3)) (q (w 0x237633586ee91b7 0x237e032806d0015 0x14c23f3c81d0fcd 0x238639e87310f8a) (w 0x23962cb88e382c6 0x14d2473c5970a61 0x1f12474c6970b7e 0x20a43c248eb9052))) (q (q (w 0x2362477c73d11db 0x207440d48f18b3a 0x1b3447ac7db11e7 0x23de31f85630b96) (w 0x23e602b80590005 0xa9c202825d06a9 0x1c7c3ad876f0486 0xc38c871d0e36)) (q (w 0x29e17980a68487 0x1d6e33e86870c35 0x23ee33d86810df9 0x6e40df839f0325) (w 0x14b4475873c8327 0x1bbc336835691fb 0x1cb4416878d11ff 0x24063e487cd0e56)))) (q (q (q (w 0x2a481c6730a59 0x147c014890581f6 0x1a0428f49078a3a 0xd5a485c6df1213) (w 0x1af436f490d8636 0x4dc34b8538921f 0x24464148826826f 0x168c36886ef1032)) (q (w 0x3e40db49138d62 0x4cc0054915830a 0x19ec29e4917825a 0x16b423685378a6e) (w 0x246e22b85209233 0x3a419c491d8222 0x248633983bf123f 0x243a473c11d11cd))) (q (q (w 0x84c0bb49238e12 0x103420982ae924b 0x104e084851e881b 0x1d3e3be88130e9d) (w 0x2332493c81d0f35 0x22b2494c6a90d1a 0x22ba495c70d0e12 0x22be49588cf0e26)) (q (w 0x1b8a496c8170f69 0x20a43ec492f8d7a 0x19d2499c8271263 0x1aaa405c7311016) (w 0x1a9249ac62f0d1e 0x1a3c31789378e12 0x1df6409877c9273 0x1f2e3fb88090f95))))) (q (q (q (q (w 0x1ab249dc8ed0ef1 0x108c1b4493d8c76 0x18e42fc493f8d32 0x250e49887c49283) (w 0x1d3e0d4874f0679 0x1e7c4a2c7e10fbd 0x2526493877a928f 0x14ea4a5c69f06d1)) (q (w 0x19ac375494d88e6 0x2546227851c929f 0x14f24a9c6bd0dc1 0x14f634b85c308ea) (w 0x1bba4aac4750a6d 0xe1449e495787f6 0x256e414879892b3 0x1e623a4c8170e91))) (q (q (w 0x42442d495d91da 0x258633e834892bf 0x1492184c309055d 0x1e141aa4963889e) (w 0x259e4ae843292cb 0x224a4b4c72d0ea1 0x1f5c3dd496b8212 0x25b615384990ee2)) (q (w 0x1aa24b7c6910d51 0xcac1a449718d26 0x2a4bac0fd12e7 0x18ec355497781fa) (w 0x25ee23a800a92f3 0xda2122c245069d 0x1c9c3b9497d87de 0x142428f4773854e)))) (q (q (q (w 0x260634c836892ff 0x17ca4c1c8dd0a55 0x170c09b49858ce2 0x173449988d8826f) (w 0x257e081895e930f 0x12824c4c5870a3d 0x26362ba898b8b0a 0x263e24784b50921)) (q (w 0x1dea4c8c2bf055d 0x11d429d4993903a 0x161407d8524932b 0x9ac1b24997889e) (w 0x106e20d82ae9333 0x10d24cdc95b104d 0x1c24353499d9292 0x18f4373499f8d1a))) (q (q (w 0x268e41487f09343 0xdaa4d2c6b70ddd 0x1dc415349a78d32 0x26a634686a88ee3) (w 0x62e289818b0ab1 0x6a24d5c8dd0a59 0x4bc00549ad8ace 0x257421849af8272)) (q (w 0x1cc43c283589363 0x1df63be881e9367 0x159c1e686d10672 0x263448349b581d2) (w 0x26de409881e920f 0xcfc4dcc77d0da1 0x26f608889769377 0xd324dfc5670da1)))))) (q (q (q (q (q (w 0x12dc1f58493003e 0x2c22785250b06 0x1a24285850d0942 0x270e2a5868a9383) (w 0x113c00584a10656 0x2704290851f08ae 0x43429249c1937a 0x12840058585089e)) (q (w 0x2716483850b0a1a 0x258a4e3c4731165 0x142c25089c98b0a 0x124c25b85249397) (w 0x143425088df089e 0x1c1c38b49cd8a16 0x12842a385730a96 0x2734290851f089e))) (q (q (w 0x41c07b800a939b 0x5c24e6c9cd139f 0x14c24949d180e6 0x25741a949d389d2) (w 0x20621a9c3f911a2 0xfec368835511da 0xddc42349d58d62 0xe1c4464845908a)) (q (w 0x1a2a422c84506fa 0xfec1aa488d8db2 0xfec4d8835493af 0x249e493881a93b3) (w 0x3fc0bc49db8862 0x1d94409879c81ff 0x1a2c36c851e8ecb 0x13c23789cc93bb)))) (q (q (q (w 0x9ec17586170c1e 0x277e22a85fc939b 0x1a2a4f0c50b0941 0x43c4e549e38d8e) (w 0xaa415689c1120e 0x43400549c184f6 0x161428685251397 0x26e419b4907920e)) (q (w 0x27961e685671373 0xe041c283771381 0x7cc42149c18d56 0x1264496880093cf) (w 0x1f344c1492d8cb2 0x1e34395872d105a 0xfec2ca83550f12 0x20b440987c88e57))) (q (q (w 0x19b433989570a56 0x1bf2395c5950e56 0x204c3c4472d8d7a 0xd543e4c82d0f13) (w 0x204438e49838dde 0x27ae001876f13d3 0x17e42fe82cb0ca1 0xf541f082ae93db)) (q (w 0xf864f487b687ab 0x1b424f4c4990006 0x1b424f7c7291036 0x24c43c249f191ea) (w 0x27ce23089ec9263 0x12624fac31b066d 0x19a42f843e187c2 0x27e6193834a93ef))))) (q (q (q (q (w 0x17e2295c5950a55 0xc6c1aa49fb8c8e 0xf5c1f282ae93fb 0xf9611d85f287af) (w 0x109a4ffc9330ddd 0xe960ee81d7074a 0x372213c7270e49 0xb1c15747258656)) (q (w 0x234c1a583490832 0x1f6c2e54727864e 0x1f363f087cc9403 0x3e44b94a038f1a) (w 0x281635f868a92e7 0x260a503c6b10da1 0x2826358859d080e 0x10c247ac8f50ba1))) (q (q (w 0x1b42505c5cb128e 0x25242184a0d93b6 0x172a508c339141f 0x1b1415749f193e2) (w 0x285649386ce9427 0x14c450bca0306b1 0x165450cc1230636 0x239608e88e49437)) (q (w 0x225e44b8a19111d 0x183c50ec68f0d49 0x1d1e3978746943f 0x1c7638f871d0005) (w 0x76238fc73112c9 0x16c0b14965830e 0x288e3b988069443 0xd1a512c4af0d99)))) (q (q (q (w 0x1cbc3b44a27864e 0x1e3e397878e8ed3 0x9b41574a2986aa 0x1cbe397878284db) (w 0x27e23c1c9eb054d 0x1dbc15349eb86ee 0x27e633883548edf 0x1262515c6690bdd)) (q (w 0xf4c15747b78f6e 0x1c2446143d387be 0x1c2446548c39182 0x1562517c8cd145b) (w 0x28c636185bd0312 0x28ce3bd881d0e7d 0xd2251ac7e70ec5 0x259c4eb4a37858e))) (q (q (w 0x36c199496787f6 0x28e6336895681b7 0x234a51dc377144d 0x19242fd4a3d86ee) (w 0x290608d835a947f 0x290e10181f710bd 0xa522c66d0ddd 0x290238cc71b0e32)) (q (w 0x1e6c21a471b880e 0x1d9e4048766948f 0x7dc2e54a498e86 0x293650b852e9497) (w 0x14c2527c1230636 0x16345004a51822a 0x47c0b14a018e52 0x23960f788e494a7))))))) (q (q (q (q (q (q (w 0x1e743a0c8130e81 0x295e1fc835a94ab 0xd6a52cc6bd0dfd 0xfd45114a5b87de) (w 0x1bac37782e10cb2 0x256e4ad87c49447 0xd6252ec5951199 0x16544e34a5f8636)) (q (w 0x1b644a884a0938f 0x173a36cc68b0d7e 0x290c06f816513a6 0x1cf42c189070a4a) (w 0x278436c49078fb2 0x241e389890713a7 0x241e483844f13a5 0x1f1429585010db1))) (q (q (w 0x11bc45989070e62 0x118c355835d08e6 0x1854307804f0d1e 0xd764288a1f138e) (w 0x118c44b872b113d 0x271c12d84731166 0x214450f835d0e26 0xd7650f86cb145e)) (q (w 0x13c347846f1381 0xd7436cc6150c1e 0x1cae3ec85ca86bb 0x14ba3e2c4610bf9) (w 0x29540b148978ce6 0xddc3554907886a 0x1ac41fd8a0c9383 0x274e0758164938f)))) (q (q (q (w 0x14e2530c9b113f9 0x298e2e581150b1a 0x22ca532c1850375 0x96c42884731436) (w 0x13c4e24a1b88c6 0x286e50d889e938b 0xce4533c66d0da1 0x1ca43bd881b14d3)) (q (w 0xc641f78a109037 0x142c361868b0e0e 0xfbc3cd843094d7 0x1abc3bd87070e52) (w 0xf0410189b50672 0x28043bd4a6d81d2 0xf04101833914da 0x2982500c56701d2))) (q (q (w 0x11bc4e24a618782 0x298c1ac4a6d90d2 0x22dc3c287db0a12 0x1dec52787310e52) (w 0x26d419c866b0ef2 0x29b407485671402 0x96c34784630782 0x227c18d8a1b0c2e)) (q (w 0x286c51788510406 0x1c3446647299156 0x1aaa394ca1b0e52 0x1ca4307868f06f2) (w 0xd7446547319156 0x22142ca888a86bb 0x1434197868a8ef7 0x28060c280dc8f0b))))) (q (q (q (q (w 0x14341978a1b81f6 0x1b643948892949f 0x1ca6307868f0d4a 0x29a236cc6d91125) (w 0x23e2531c8230f02 0x1284535877b07c2 0x16342c98493089e 0x4642a184ab09d2)) (q (w 0x6a42e885cb00a6 0x1f7c0b2815f034e 0x298c3f087450ea2 0x185407485671166) (w 0x1ca41bd84730c2e 0x1cc41e088510406 0x1a3c355846f0d4a 0x271443486d90c1e))) (q (q (w 0x1aaa1aec35d08de 0x183c34783e186fa 0xefc434454386ba 0x1b6641487608c2b) (w 0x2732394c1890375 0x1aac352838d0716 0x171c307804f0d1e 0x75a1aec54306ba)) (q (w 0x283c19b4543819e 0x1f5c3e084ee8c1f 0xf340f489f08e63 0x1dee1c686aa8ea3) (w 0x1a2a3efc5090a71 0x5e21d5c3ab0752 0x10d247cc38d00ee 0xe1c35549c585fa)))) (q (q (q (w 0x283e1c38892939b 0xfb2534c2c707d5 0xce21f4c3e90556 0x25741ad43ed9276) (w 0xddc3534a6b8866 0x29be25e85fa94db 0x10d2538c44b0a49 0x7c2494a738782)) (q (w 0x29de284852094eb 0x29e61e381f50869 0x22ea53dc8290fc9 0xd7450f88cd0e16) (w 0x168c20086ee943f 0xdf409a836894fb 0xcec33885f094ff 0x1b842fb83469503))) (q (q (w 0x1ab435486770cfa 0x2a1605281da9507 0x5ee0bd817d12d9 0x187a0beca7b104d) (w 0x209e34786290bd2 0x1e0038005029d 0xaba53dc085037d 0x1c544b74a878cbe)) (q (w 0x26de4db87e89513 0x14d2545c5ad0a69 0x14ea546c50f0b4e 0x2a3e34f81430a22) (w 0xaba548c1430015 0x1c021e8c3d107ba 0x13c1b543dd8b6e 0x137c3334a93809a)))))) (q (q (q (q (q (w 0x195432b896c952b 0x2a662f4861a952f 0x5da54dc2eb04fd 0x2a4c54d4a9d8082) (w 0x4f429d836b06d2 0x5e400f834a9537 0x168c46c4a9f820a 0x2a8e27b85e49543)) (q (w 0x204c3f44aa58afa 0x1b4c4db85f08fd3 0x1b8211bc641046e 0x20243fb46d38c7a) (w 0x8de1e782368fef 0x3fa36cc6d90fe1 0x24c0bd40ff80da 0x1fae40487ea8127))) (q (q (w 0x1fc60bb801d02e5 0x202634786290d55 0xd2c1a4839d14d1 0x2a9e13a836694d3) (w 0x9ea1d6c1870759 0xb944c84aa98096 0x2646021861e85cb 0x1792555c1090a41)) (q (w 0x109c0014aad8972 0x6a403e817a884f 0x14da03ec1e5034e 0x9e41b54aaf8b4e) (w 0x227c094887a9563 0x10a61ce84289567 0xfaa20dc4210835 0x9441a543eb855a)))) (q (q (q (w 0x1bfc1778366956b 0x2ade34c86bd0842 0xc9c46982eb06d5 0x2aee2f386089573) (w 0x234a553c69d154d 0x2ae42144abd8d3a 0x11dc248442991a6 0x28de51b834a957f)) (q (w 0x1e82560c2fd107d 0x106c46947a18f46 0x2ae439384289587 0x2b0a214c3270692) (w 0x27c27347278d32 0xc9c55b83d49587 0x2b1622a8254956f 0x25c2563c34b0a42))) (q (q (w 0x11c05c4ac98e2a 0x240a84acb8082 0x12c1b3415182aa 0x1fd640987f482ab) (w 0x1482409c5790a3d 0x1e8c3ac4acd8042 0x2b3e2fa86de8eb3 0x24fa568c6b114f9)) (q (w 0x1c0249fc327026a 0x2b4e50982af083a 0x1c0e38186770e09 0x952382c5a311ad) (w 0x29a011c0230592 0x1a4c51e40a789ca 0x2b5634886a4947b 0x29b206dc3a901b5))))) (q (q (q (q (w 0x1a4435543a98d26 0x24fe1ba893e94db 0x29fa29ec1470a79 0xe045644a7f8d26) (w 0x2b5e0948a569593 0xa3a8c5670ea1 0x1c8400147238e46 0x1c863b582a68007)) (q (w 0xe6a153c76d054d 0x1e4c1cd476b8f22 0xe6e3ca839a8edb 0x12623c8c7b30931) (w 0x1ee424c47938f6a 0x1ece3dd84988f2b 0x151224cc7bd0931 0x203433a45458fa2))) (q (q (w 0x19d640786748f6b 0x1daa3aac8290ea9 0x20a42a2476b9052 0x1db640e876c8a8b) (w 0x1d123dac81d0f69 0x1f843ab47458fc2 0x1d4e3d187528eaf 0x1c821cdc7a30735)) (q (w 0x20543c84721902a 0xa9e40b82a68f23 0x1e9a3c9c8170f25 0x20443d647a39022) (w 0xe40180028f4f 0x1d2a3cac8030f29 0x1f5c3d4474b8fae 0x1eb63eb87ae8f53)))) (q (q (q (w 0x1c8a3d7c7d70f81 0x1f5c3d947238fae 0x1d363cb874c8f67 0x2a6a39bc7970e6d) (w 0x8ec54047978d3e 0x8ec4c283368f73 0x1ef622b800a8f77 0xf0443547c18a1a)) (q (w 0x7c12a47d1877e 0x1eea3ebc34b146e 0xd5a3ddc9930fce 0x187a3f0c3f90252) (w 0x1e3c1ab48038d3a 0x16cc250480d9062 0xb34371480f8b52 0x1a0440ac64f1023))) (q (q (w 0x242c28f8525097a 0xcac1a548178af2 0x20a620d8980903b 0x25b24c2c44b0a41) (w 0x17c42f982b7095e 0x2a6e18d87e09503 0x9241a54ad9913e 0x216a56dc3270493)) (q (w 0x1b7a42dc3c1078e 0x14340054815902a 0x71c04981ca95bb 0xcda049c1cb012a) (w 0x9c1a34095933a 0x2b7e165864e933b 0x1b843718347097e 0x1c021a3c6770cfa)))))))) (q (q (q (q (q (q (q (w 0xc1c15746e18d7a 0x45c38e4307861a 0xc362c889a4822f 0x5924d2c6810a75) (w 0x98455d4ae181ce 0x2b9619483ac95c7 0x289a573c41106d1 0x16e42504a2786e2)) (q (w 0x2bae339835695d3 0x147a001c0030e75 0x2bb62c3873b821e 0x2a577c5c30a69) (w 0x9843054af18222 0x101c2ce86f095e7 0x2bde238848c95eb 0x23a257cc4bf0dc5))) (q (q (w 0x160c4a848e988da 0x2bf6088851e95f7 0x1c8a57fc5bb0941 0x97c1ac4b0181c2) (w 0x20c03580c29607 0x2c1e1b88368960b 0x45e1ac811f022d 0x2552584c11b06ad)) (q (w 0x13540bd4955828e 0x20b40e581c715ea 0x101c3c687890eae 0x244439e417b8b3a) (w 0xa1c336815d0dde 0x37c0bd871b06ae 0x46c2ad85650a3e 0x23fa0bdc59d080e)))) (q (q (q (w 0x1f8c3ec878f1222 0x51e0a3899489ab 0xeec3c4c6b50da1 0x23fe0a58a908777) (w 0x26563c887fb0c89 0xc043bac7210ee9 0x13bc3c887be8603 0x1a6c23985349523)) (q (w 0x191615b86449617 0x1eaa586c46d0941 0x643d5c44d084e 0xc9c1b88348961f) (w 0x2c4e576886c9623 0x1f7a58ac4230dc1 0xd5258bc69f0292 0xacc36a4b1985ae))) (q (q (w 0x1e261da87889637 0x18fc2528a2b0d99 0x1cc639887709457 0x182a001c00301e1) (w 0xb5455d40398072 0x134c30340f185b6 0xdc01c42d5899e 0x133e2e1887c8073)) (q (w 0x233a322c4a90c89 0x125427744cf899e 0x12ac0404495892e 0xfd435c86ee892f) (w 0x2aee2398618919f 0x2c7606f855b12fd 0x16642e784cb0dd5 0x2c861fa8430963f))))) (q (q (q (q (w 0x2c1a591c5090e75 0x13c29b4b07864e 0x2c9e015800a964b 0xa3a529c05714a5) (w 0xadc58d4b29802e 0x2c5e2e18b169637 0x1d0e3a187670521 0x2cae0b28a490525)) (q (w 0x14ec3ef84dd0941 0x13bc39b87c2965b 0xd62255c4ab0102 0x12ec2c547378236) (w 0x50400547c38a42 0x2cc6030848c965f 0x1242599c8070cb1 0xed45904b3589d2))) (q (q (w 0xbe417d87709643 0x10cc3b28290966f 0x3f451b8ac68ecb 0x14ea563c91d0656) (w 0x2ce634f84750296 0x592467c8cf12d9 0x266c3784a5594aa 0x1b043724b3b8866)) (q (w 0xbe417d817a967b 0x244451c835682f7 0x10cc3cc8a3991da 0x1b6636c8290967f) (w 0xa3a5a0c26115c6 0x179c13085f3146a 0x2d0e48886ee946b 0x129436689b70bdd)))) (q (q (q (w 0x134430549b78c7e 0x9842f3862715c6 0x2d16227852089a3 0x23c2585c5091615) (w 0x281a5a3c71b0f92 0xa1c38d49db93b6 0xa1e3d0878f0866 0x27c238dca550865)) (q (w 0x1e3c3fc4a558d62 0x159c1e38a0c9693 0x285650a8430941b 0x2d2e2cc85910f65) (w 0x58c5a6c8ef06b5 0x1ae41908982969f 0x2d4e38f876096a3 0x1bc25aac8310de1))) (q (q (w 0x251c2e54b578ca6 0x98436c860a928f 0x57236cc6270bce 0x2d6e3c68b598e8a) (w 0x58a4a9c70912a5 0x172a524c2911492 0xdb42e74b5d8ace 0x8c0db4b5f82ca)) (q (w 0x13343984b61869a 0x1734190863f0c82 0x25141ab81cb0d9a 0x20bc3c7875911e6) (w 0x236412e88311056 0x46c2ce86b1168e 0x15d425044cd880e 0x43c290897f089e)))))) (q (q (q (q (q (w 0x142447488690a12 0x2d8c589871696c7 0x21a2589c5090b8e 0x2c4c374871715da) (w 0xd5a589c5c70a12 0x19b45b1c79911da 0x2d961e38a0d0862 0x572266c5670999)) (q (w 0x1d6414381c70336 0x17ba0cdc4070236 0x132c33488cf094a 0x1fbc4188af512ae) (w 0x1ffc24a86450336 0xecc59b87730f5e 0xbec17c84cd0b3a 0xa1e26586590c4e))) (q (q (w 0x1882252cb651459 0x13362398b0b0dee 0x46c252c3f90949 0xddc44f88ab0c8b) (w 0x201c1438af48fff 0x5ec3b988310b9a 0xecc1e1819b05f2 0x1cf43ec88d10866)) (q (w 0x23342ce8a390f32 0x5ee1fc811b117e 0x1ffc44f88ab0a12 0x66e589887b06ee) (w 0x124a143c5091239 0x2cba3ffc4f908a6 0x170c29e87df050e 0x249e4938434919f)))) (q (q (q (w 0x2bd623685c10a69 0x14ec2a9844f1619 0x50406e85210fbe 0x154e284832b01fa) (w 0x154e2a981470015 0x1242597c509050e 0x1a445974b6780c2 0x28e20cdc19b165f)) (q (w 0xbbc13d4a3987f6 0x1ffa5b4c61f0c32 0xfc03c47ff80d6 0x2db61bb889e96d7) (w 0x2dbe248898f09fd 0x191443b86d910f1 0x11cc231805b05fa 0x2dac5b746459156))) (q (q (w 0x23a458986450a76 0x1a4414185c702ae 0x191614385090156 0x14d45b784d90921) (w 0x3f42f589dc96d7 0x2dac239800b0656 0x2776284828700f2 0x11d429d803f16d5)) (q (w 0x1424322871713ba 0x1a4414185c702ae 0x122a322c0ab0d46 0x2d1a4eec4910042) (w 0x19145b64b6b84c2 0xfec59f419b8336 0x2cfe17e88aa8c8b 0x2a0cdcb2f0335))))) (q (q (q (q (w 0x25dc2904b71951e 0x2ce45b889778902 0x1aac44f82870a12 0x2a5b8c6910336) (w 0x142459c8b73958e 0x2dd6141889f050e 0x21ea5b9c14716e5 0x98453544a5894a)) (q (w 0x2cc6598800a96ef 0x128456384f9089e 0x16e408a84a51076 0x1a4414185350a76) (w 0x2b1e28488e9050e 0x2b1c4bbc47512ed 0x142434886ab1626 0x21ea563cb2f050e))) (q (q (w 0x1424455817b82f6 0x2dee07e852096f3 0x2cbc5638b791625 0x45425288aa958f) (w 0x2c4c4bb86910a76 0x129659782870a12 0x23241fc82610ec9 0x454455864510fe)) (q (w 0x25dc29a853b0b1a 0x2b1c02d8b3f094a 0x14241438b71165e 0x66c355862f0c4a) (w 0x26741a4419b8d22 0x71c1cb82a6894b 0x14d432d858d1002 0x10c423182f905f6)))) (q (q (q (w 0x1344571860b0866 0x23b43fb87570f32 0x179c1ad878b0f1a 0x231408d83f904c2) (w 0x189434888bf10f6 0xe5e28486e90c5e 0x1d96143850912ed 0x1a4446783971155)) (q (w 0x1a943548377113e 0xbc433243978d22 0x233e57c89529193 0x12321cbc19b072d) (w 0x25de035845309f2 0x23144658b6b10f5 0x227c597899d919a 0x1aa41bb83970c5e))) (q (q (w 0x2b1e348819b0d4a 0x1aa2369c3af0da5 0x2be6348819b16da 0x191417e855302f5) (w 0x14d429d858d022a 0x142446688690eca 0x22ac2848aed050e 0x1a941cb8ac715f2)) (q (w 0x1b220bdc6910336 0x1444005419b8a96 0x172c49986ea872f 0x5ec1c08b748aa7) (w 0xa0c5b9899c8d93 0x1baa3b2c2870a12 0x1c4c3b249338d62 0x1aac31786a90e1a))))))) (q (q (q (q (q (q (w 0x5ec36486910702 0x7bc597887a82f7 0x21c0df417b82f6 0x43c1e983488d93) (w 0x16742008b3a8ecb 0x2b1e08d8872933b 0x1aac087867b0a3d 0x2c4e26d866695f3)) (q (w 0x10ca0bdc17b1165 0xfe41ab4b6b81e2 0xb542e74b6d8236 0xfdc132835485ab) (w 0x2dce133835896e3 0x2dd626584c70c0d 0x6c05f42d585aa 0x16e429a401b8182))) (q (q (w 0x295e08d8a5696f3 0x1ba430c8a1f0c35 0xf043674a1f8d1a 0x2dfe2b684a096fb) (w 0x13b42e64b818aee 0x2e1627885e29707 0x1c443544b878b6a 0x2e2e38589a89713)) (q (w 0x2a5c6c4dd08f9 0x4140bc4b8f80ca 0x1a6452c4b9180da 0x2e563498b889727) (w 0x20525cbc5790a49 0x1a745584b998bea 0x264602089909563 0x5d24d4c70d1351)))) (q (q (q (w 0x22225cdc36b0082 0x19ac2964b9d8ace 0x172c4a1852c973f 0x17be31e85ee9287) (w 0x1d425d0c13d0a71 0x20aa3a8c59d0d62 0xf3446b86b113de 0x1a40bc49ef8ace)) (q (w 0x2e9638986a89747 0x5da5d3c6350d55 0x17c1078ba98266 0x2eb62ad89429757) (w 0x2ebe0b9803f02f1 0x2ec64f8866b1285 0x1b52562c4571589 0x28dc12a48f591ea))) (q (q (w 0x1a3c3534bb38696 0x18641ae861a8d4f 0x29fe20f8a7e86bb 0x2ed631485e90bf1) (w 0x2ede04e82e30171 0x2ee609f81450015 0x14925ddc5090a75 0x9e44134bbd958a)) (q (w 0x1a4c0aa8a3c977f 0x12c13f4155864e 0x27fe4ff85ca9783 0x1a3c31485e906b9) (w 0x14c43e586069787 0x1f2e3e5860a8c0f 0x14725e2c4730915 0x1a343704bc78a12))))) (q (q (q (q (w 0x85418384449793 0x2f2e3868700842b 0x9fa5e6c4550a39 0x15e43734bcf85c6) (w 0x67e0cf81c697a3 0x2eea5e9c10b1569 0x140c4a14bd58296 0x2f662ae858f17af)) (q (w 0x2f6e1e28b1b0869 0x1a2a5eec1230a5d 0x115c28e4bdf8bd2 0x2f8e0fb85d097c3) (w 0xd3c1a4832b164d 0x2f9e074815e97cb 0x24025f4c20302bd 0x14925f5c59507f6))) (q (q (w 0x18625f6c10d08ae 0x2fbe34a865d08de 0x2aea5f8c509026d 0x16cc3814abb8d36) (w 0x2f943448aaa97e7 0x11542904aab8692 0x2fde165825297eb 0x1c0a4a6c69b1299)) (q (w 0x11cc2474bf98b6e 0x2ff62c386e497f7 0x14825ffc72f0fdd 0x11b429d4c018912) (w 0x301634885389807 0xd224e8c20f13a1 0xc6c5844c078702 0x2f263848bc89613)))) (q (q (q (w 0x147a604c62f1439 0x2d8c21847c38f86 0x303617e84329817 0x303e239862f131d) (w 0x28724abc6b112ad 0x101c5844c118c52 0x304e10b85e29613 0x305629a804d0a71)) (q (w 0x1e3260bc6910a12 0x2db41fc81c70eae 0x143c25047578236 0x263c29d853709b2) (w 0x10402586910922 0x12c29d498f8c3e 0x306610685e096db 0x1a9260dc67f143d))) (q (q (w 0x242c5cb867b0bea 0x1bf44648700972f 0x1fe43c789d69193 0x307e2ca8956983b) (w 0xce2610c31b0671 0x9f40284c2381be 0x309e2848afa984b 0x1424614c1031311)) (q (w 0x30b634086e29857 0x15562aa854d0a3d 0x1b9a617c1ef0b95 0x7d42184aad955a) (w 0x16c62d889549863 0x10c24aac4f70bbd 0x30d61fc8c3383da 0x149261bc5091799)))))) (q (q (q (q (q (w 0x144406e4c3988aa 0x30ee09880f50656 0x253261ec50d0a3d 0xe0c0bc4c3f8a12) (w 0x19421c1c0770212 0x14345fa42cf859e 0x310e2da85de9883 0x31162d486c30ab1)) (q (w 0x1792623c0770921 0x1a0436f4c49896a 0x6f604381bc9897 0x313618d83fb06ad) (w 0x1aaa609c5b71825 0x1e3c5aa4c4f8c62 0x3146288894c96ab 0x11cc348898f16d1))) (q (q (w 0x314e2f4898f8c5e 0x122a62ac0870185 0x7f42184c5788aa 0x316e2cb85ca98b3) (w 0x25fa62ec50911d1 0x143c29c4c5f8212 0x17f45fb85f898c3 0x3dc6204bf78d0a)) (q (w 0x3196032817698c7 0x4e45cd4c678272 0x31a638486a89737 0xf82635c5790a39) (w 0x18d41f04c6d8d26 0x1dc0bb43e18d26 0x1a64211836e98df 0x31ce1e0843098e3)))) (q (q (q (w 0xd6263ac06b0919 0x10745724c779206 0x14e423d8396883b 0x6e21cbc69b0a6e) (w 0xc22572c57f010e 0x150424c43038606 0xac12943098962 0x2b0e2798ac298f3)) (q (w 0x31ee10281f3106d 0x2cf24f3c20313cd 0x1c9259ec2af07ae 0x150a63ec50d01fa) (w 0x13dc2504543819a 0x2e4a640c4f118ff 0x240c1ab4b938836 0x320e47588ed0246))) (q (q (w 0x1b7c166839d055d 0x161c4344c858dc6 0x78c5f34c8781d2 0x5c21383089913) (w 0xcdc36883390d9e 0x1a5c2878b789917 0x1ac41e689be96f3 0x32361e586d0937f)) (q (w 0x1a144a8c57712a1 0xbcc2728664991f 0x159c1e389f09923 0x16c17e871a9927) (w 0x92608882488e37 0x2a6264ac1e70861 0x14245fa4a9984ea 0x253e4a7852c992f))))) (q (q (q (q (w 0xd2a64cc05b02c9 0x93c51f4c9b8d12 0x327e34289de993b 0x1bb2650c38712dd) (w 0x1a0429c4ca38f92 0x1ac42ca86ea994b 0x32a60f78c5a994f 0x32ae13984770c3d)) (q (w 0x17e2656c4b90925 0xdec3554caf8972 0xebc4d04cb18d26 0x2e561be8b949343) (w 0x29c2291c6810a45 0x13642f24a7181be 0x32d620084309967 0x14aa65bc4a70ad5))) (q (q (w 0x131e58f84c70cd6 0x261254cc69d1531 0x4c4628498581be 0x32e6284891a98a3) (w 0xb3a556c57d1559 0xddc0aa42cf8986 0x130e2848c0482ab 0x2b6a602c68d18d1)) (q (w 0x1a3c1ae4adb86e6 0x2f2e3468bca86bb 0x2f525efc68f17bd 0x88c5724bd58d3e) (w 0x233e35e88ce95cb 0x26da506c1fd1419 0x7cc4ce49b7894e 0x133634d84cc933b)))) (q (q (q (w 0x1c6a3abc1ed0ead 0x189c51a471b83fe 0xc541548316946b 0x187433c8620862b) (w 0x18763138ae2862f 0x28aa310c709119d 0x179c1f248cf894e 0x39e0738b0087cb)) (q (w 0xe4c06380390f05 0xa3419d833705ae 0x1da439789fd06b2 0x28ae130831b0f1e) (w 0x28ac14682b3066d 0x98418d87690e5e 0xb845a9828c9457 0x1874130862701e2))) (q (q (w 0xe4063872281e3 0xcec2f983590032 0x1d844c987e711da 0x8ec2f3831b0ec6) (w 0xcea00cc2610c4e 0xc6c3978a2b0022 0x4c257844c8073 0xe43f785f30be2)) (q (w 0x1dc43d48019051e 0x3c42f382610c4e 0x19d200cc23b0636 0x1132063c6bb0a0e) (w 0x12bc078c7b70f46 0x141c06387aa8a0f 0x17c425782b70032 0x134401c87ef0be6))))))))) (q (q (q (q (q (q (q (q (w 0x182c1478033051a 0xe62f382610c4e 0x31e1318057051d 0x25c2131c4bd0dcd) (w 0x23ac63b44af86ee 0x13f42f244d191da 0x19d61c386ac8a0f 0x1aee19d8bff0be5)) (q (w 0xd52373c6991629 0x18221c9c393072a 0x464296439593f2 0x25c64de851e8f57) (w 0x27e6092832306b1 0x2472515c1051745 0x22da571c2490d12 0x21fa45bc59d0b2e))) (q (q (w 0x22de45b88730b2a 0x1bd637a86f30d15 0x2a580c65f0e0d 0x2a1c3114b15825a) (w 0x32cc2f04a878d2a 0x2a162128a8496a7 0xfec18d8b63085d 0x2c960258b2496c7)) (q (w 0x2a3634d84731519 0x2e8e203812906b5 0x1baa634c45718e9 0x11aa35bc6b70b3e) (w 0x16844b647b18f62 0x13d42504c758b3e 0x7b40b14c7789f6 0x172a65dc11d1967)))) (q (q (q (w 0x30ca253c5cf094e 0x11546354c338802 0x32fe31b8cb0997b 0x123a660c6551189) (w 0x7cc5084cc388ae 0x3316200859d148a 0x1d7e391875f04d1 0x1f52663c07710a1)) (q (w 0xd421347958f2a 0x67407281c70392 0x1e443e98cb701da 0x173c25384cb0932) (w 0x25143cc87550b96 0x18ec65840358f3e 0x132e31d8a6c838f 0xc3466280350861))) (q (q (w 0x100437881f311ae 0x18c465840358b3a 0x11cc1b183168eab 0x1e463178935187e) (w 0x1f4e41887a10861 0xd60f98401006a 0x17602e87190e65 0x10c421a83f1166d)) (q (w 0x1f560fe8b5c8e67 0x268c1ac86710c11 0x101465189fc96bb 0x98a132c2650cae) (w 0x8ec19d42638976 0x7425b848c8977 0x328e2278b4517c2 0xf9a65bc3751571))))) (q (q (q (q (w 0x187a662c2a9055a 0x332634d827308f6 0x332e2c9858f0f6d 0x2342666c41b0e0d) (w 0x41c292495d92ba 0x742464ccf88ae 0x922668c4570a4a 0x48c1ab424986e6)) (q (w 0x2ebc5554cd38636 0x3340bc4aab8212 0x9844fe4cd582ee 0x29061308a4099af) (w 0x2e9a66cc1eb02c5 0x18d43564cdb8d22 0x100c15d801899bb 0x264c18d8cd7066e))) (q (q (w 0x17c43b089a311da 0x179c11d87630fce 0x2f041b44cdf8c4e 0x337c1464bc186ce) (w 0x338e09184d099c3 0x1ec2672c1230a61 0x118c52847b1884e 0x19cc5ee4a5186de)) (q (w 0x31e42fc4ce786b2 0x3dc0b94c798bf6 0x2a760258a9c99d3 0x165409481f30c89) (w 0xa4067800a8c8b 0x16545f58530819f 0x2bae5758bdc99d7 0x2c8a676c32706cd)))) (q (q (q (w 0x25242174cef8af6 0x98411d8ce099e3 0x80c2194ce18c4e 0x1a6421183dc99e7) (w 0x33d6015848c87bb 0x334a5b6c04f16d9 0x203437849b19362 0x48c1fd8beb1206)) (q (w 0x18144c14cf78b2a 0x16545f58ceb1206 0x33e609183fb19ee 0x183a67dc55d152d) (w 0x2d2c4c14cfd8636 0xee4222877107de 0x16542e44983875e 0x251e4a384349697))) (q (q (w 0x2404406c9031019 0xfec091895719ff 0x340e11d83369a03 0xcda672c59519c9) (w 0x19543754d05863a 0x1c8c59b45998b32 0xcbc09f8a1a9a0f 0x13f42ef4a1b8a1a)) (q (w 0x1dbc12f871c9a13 0x46409084269a17 0x343e130835a9a1b 0x31ca688c37311a5) (w 0x159c5254c738406 0xcc0188ce69497 0xfd43b84ce78246 0x96c1ad4d1387fe)))))) (q (q (q (q (q (w 0x345e33486089a2b 0x165c09489030fc1 0x3466095871c8fc3 0x346e16e82e10c11) (w 0xcda68ec10702e9 0x1cbc21789fd050a 0x2802142c7a10f1e 0x8146064d1f865e)) (q (w 0x96612c829c9a43 0x348e02b812102c1 0x77402382ed04fd 0x34961068c710846) (w 0x21744368c7110ad 0x34962db8d249a4f 0xa4a694c6410d9d 0xefc19f429380b6))) (q (q (w 0xf146944d2b8476 0x34b649f88749a53 0x22625abcb57062d 0xdd44d348999a5a) (w 0x34b613c861e934f 0x102e205840f055d 0x445944d2f86d2 0x34c619389a69653)) (q (w 0x34ce11a83bd067d 0x8ec18d82350485 0x34d604b80508487 0x341269bc69906dd) (w 0xff43b743b98772 0xe644054d0587e6 0x11c13f435586aa 0x34e635f84a08733)))) (q (q (q (w 0x212a69dc2e10cb5 0x192412948999132 0x6940d084308c93 0xd561908354834b) (w 0x226644888991179 0x21b269ec14506c9 0x34fe42e8857127e 0x12826a0c3f70ee1)) (q (w 0x82c4344d4389e2 0x19fc37e4d459156 0x351e319848a8dfb 0x352620683030889) (w 0x1b526a5c5e70be1 0x19b419b4d4d8782 0xec41de87709a9f 0x353e6a786d09aa3))) (q (q (w 0x17ca6a9c1ff1069 0x21c3274d558bce 0x355e0df86e5010a 0x2c0634a84251601) (w 0x3566103820f1069 0x356442b821b106d 0x106c1e982449ab3 0x7c44194d5b8842)) (q (w 0x269e13789a69abb 0x322202ac05502c5 0x10641574c89823a 0xf543714d5f883e) (w 0x3e4085800a9ac3 0x269a6b2c8411ac7 0x8fc19b49a7864e 0xb741344d67877a))))) (q (q (q (q (w 0xb760c38d4884d3 0xc3c04741bb8376 0x6ec0db84450982 0x34f2047c2dd081a) (w 0x107c4cc41bb84de 0xae615c833685bb 0x10366af8965055d 0x5ca260c4e90b9d)) (q (w 0x186a4b2c1350426 0x34bc2144999952a 0x76a697c327146e 0x1c244974d3d9922) (w 0x1a9e31886a6925f 0x23a51fc247147d 0x23e1ec88d5048a 0x9161578a130839))) (q (q (w 0x57a20ec7cb17b9 0x4cc49247cb8246 0x4b443b406380c6 0xf4c1a749258016) (w 0x1a3c62741018202 0x3526388893c989f 0x35a62b8857f0941 0x1c1a20bc4171795)) (q (w 0x1c2c3524d6b8cc6 0x2e2c4664d6d8d1a 0x135c23e4d6f9176 0xc5a6b8c48f0926) (w 0x11943034d738ca6 0x87c43446078b42 0x77464887069aeb 0x35de519815e9923)))) (q (q (q (w 0xa02549ca930015 0xa7e151829f05c6 0x2cd2151c41f06dd 0x16a42504b3580a6) (w 0x35ee0f6815e9af3 0x24f260cc5b71831 0x11944f44d7d871a 0x118c6b949e988ce)) (q (w 0x35fe04f80c09ae7 0x29626a0c3f11a81 0x360634a865f084a 0x35ea0cfc1a3033d) (w 0xf5c37141a3823a 0x360e4d180389af7 0x14b2121c2390485 0x1da46c14a17942e))) (q (q (w 0x8ec2f887ef0fca 0xd526c1c31b0bce 0x138c370435591da 0x2882370c6bd0dfe) (w 0x80464c46ff8402 0x296e3c78a5a9443 0x1ee619f89a10f71 0x285a4d0c6350d49)) (q (w 0x17f250bc12b04be 0x17f2324c5f90c92 0x187a64cc45904a2 0x1fc03e4d858096) (w 0x28cc19f407d8352 0x6a622889fa80ff 0x352a4fdca450675 0x361e3f58d4b8c4e))))))) (q (q (q (q (q (q (w 0x10c46c4c99b1489 0x352a6c5c3fb13b2 0x7d44314995932a 0x363e00282529b1b) (w 0xafe63c82bf0bf5 0x2a5a6b9c25b1ae5 0x364637786eb07ea 0x227c349837d0d51)) (q (w 0x13cc05d4d9390a2 0x19963328a589b2b 0x296627885b50bb9 0x30c05d82e70621) (w 0xdf409a817685cf 0x16c0ff8b2a9b2f 0x191c2c486de9657 0x90e12183368b13))) (q (q (w 0xf5a6ccc05702c5 0x20521ebc6e31b02 0x88c0604d818972 0x199637086649b37) (w 0x1b7a1cec39d07cd 0x9d41514d819b02 0x3676641873c8547 0x17826cfc65f1531)) (q (w 0x8d419b4d799af2 0x36266c48a109b43 0xce2151c69d0545 0x368e18d83fb19e2) (w 0xf92124c3270491 0x171454243e58c4e 0x36961c68c6e950b 0x912666c6991999)))) (q (q (q (w 0xdcc6ad424587a6 0x23e1bf808e9ab7 0xe21bfc6271b05 0x79404940398476) (w 0x12f45cc86ac8127 0x15e436f867b0a3a 0x1b7e38886a90cee 0x3022047c20b011d)) (q (w 0x361c3bf420b8e22 0x24ee49d8cd69b07 0x361e4d187670071 0x2e2634983791711) (w 0x2b0a6d3cb490c15 0x57a6d4c5c50cba 0x26cc39e4dab83ea 0x36b60c481d89367))) (q (q (w 0x1e6c488899313f5 0x2d4c6bc49fb8f32 0x36266c484309af3 0x36be0fe82031081) (w 0x48c20e86711499 0x19c613088c4883b 0x35ae2e284251ad5 0x2fba6cac09f1b29)) (q (w 0x58a6d8c5e90c52 0x23b4475874119ce 0x2dc2673c7990f3a 0x2d561fd865716aa) (w 0x24da498c9310ba1 0x13c462149378d1a 0x36ce23b800a9887 0x194c1b783ef0de1))))) (q (q (q (q (w 0x45430f83170d0e 0x2444295852d08c6 0x14ae2ca869d11d6 0x1ee2343ca2f0d49) (w 0x1ee611d89930fce 0x57a6dac69d0d49 0x27ec67948fd91fa 0x4646bb833a93f7)) (q (w 0x2c7c511431f863e 0x1f8c699833b0cda 0x1cf43a389931222 0x27ea511c23b0e7e) (w 0xec41de8b371a26 0x2cdc52349fb8476 0x362419f83f51326 0x348c02c872313f6))) (q (q (w 0xc7c2ca8a2302ca 0x23f24fdc2030476 0x22fa47ec5050232 0x27ee30088cd13f6) (w 0x221a470c8e102bd 0x36d4449870913f6 0x288e38886a493f7 0x18bc4fd869d1176)) (q (w 0x1af438483d693f7 0x291e35f881487af 0x27ee44f89fb10a1 0xb2c36d80271779) (w 0x277c35285f90c92 0x1a3c2f48b1f88aa 0x177a4fdc9fb0c52 0x160c2504bbd89ea)))) (q (q (q (w 0x14344c44cf38ae6 0x18469a4d2381f6 0x34ce13c8477028a 0x18bc35287131155) (w 0x2e924fdc9fb0d1e 0xdb40af4d8986f2 0x36d6013852486db 0x243a6dbc4610f8a)) (q (w 0x173a408c6bd1022 0x4340df44c7898e 0x31dc05d490f8106 0x7720e8c18903a2) (w 0x13ec2f24db9813e 0x17ce22685f29b77 0x36f62f4862b13bd 0x27ea6dfc0330f61))) (q (q (w 0x9624fdc89f0eaa 0x18c451142598552 0x1c4c3534dc18d1e 0x92c3e246a78712) (w 0x1d6c528424b8bd2 0x1bac1f78653062e 0x1654295866b11ba 0x14ae48888eb0d3a)) (q (w 0x746041820d03a1 0x1d6e1d983c30ee1 0xede1db83c90ee1 0x33942688d73129d) (w 0x61c0de864e8793 0xc2c18282af167a 0x6f607d8a64830f 0x2664413430b8016)))))) (q (q (q (q (q (w 0xa7418281870bd2 0x2c13986310d1e 0xebc119890f037a 0x61e2c383390676) (w 0x21d441e88631326 0x2fa40d18dab0f0e 0x14c374831b189a 0x48c0af81e102c2)) (q (w 0x22f42c383d6837b 0x36ac5f4886310ea 0x10d2182c1230346 0xf5e1de833f0562) (w 0x57c0ff820b0379 0xc120dec9fb0246 0x6f64fd81bd1b82 0x48c62686cb0d0d))) (q (q (w 0x1cf4476868f0c62 0xf220dec9fb037a 0x165409188eb1222 0x20ec0c38870860b) (w 0x784521820103de 0x1de40b0815f00a6 0x24dc45783050e7a 0x370431888a7143a)) (q (w 0xc6c09186cb037a 0x20c4377418793f6 0x1a9c0c341bd8f1e 0xfe40f689b0830f) (w 0xc1449b88948793 0x223c4488be90e7a 0x1a3c31886a71446 0x61e4fd8123030e)))) (q (q (q (w 0x27ec1a8838f1269 0x1c4c6044187830e 0x61e42881870c9f 0x21ba343c5871af5) (w 0x116c25046a79582 0x223e0908d988f8b 0x1ef669187bd0a49 0x205a395c5950e55)) (q (w 0x37c45d87111822 0x321c3de4891830e 0x9e407480df10d2 0x1f02295c62f0a56) (w 0x1244249851f08ee 0x156c27487bd8c5e 0x58c2e585cf00a6 0x1f6439e80df0406))) (q (q (w 0x1f0629585951156 0x1a1428689910015 0x1ef428f85250042 0x13a43dec68f0c5e) (w 0x5642e585cf0ab6 0x37c29587d90f82 0x22440c3889f0b2a 0x198458941598c9e)) (q (w 0x142c22786190942 0x2624292847f0d0a 0x1a3c42f85870f7a 0x2fac3e489aa8a57) (w 0x1f062ca83fb189a 0x1f04327862f0a55 0x3a437480df1122 0x5660ac8123030e))))) (q (q (q (q (w 0x10d421883f5166d 0x5660ac8892830f 0x2332295c18b0941 0x164c6df415982b2) (w 0x5623e0c52d0a5e 0x8405d41599272 0x140c2964025804a 0x22560ac88509123)) (q (w 0x3be38c873901dd 0x1ce6202825d13f9 0x221a457c56512d9 0x25c05d48bd9582) (w 0x12d426d84a0921f 0x24e60958b02896b 0x253e3dd8a71067d 0x1c8a4c4c7731665))) (q (q (w 0xede1db80e501da 0x340a4fdccf11a05 0x360c6814a518636 0x29c6285851c94cb) (w 0x9842684b038ae6 0x12ec07680389667 0x1e2c4c987670fee 0x308259ec31b0f0e)) (q (w 0xce2678c15f1466 0x1cf44c988eb1206 0x3a46b9c15f0e7e 0x19ec34483669af7) (w 0x2cce0948b329b07 0x1f8237fc1230dfd 0x1d5a3f0c8ed11d6 0x1282064c3230192)))) (q (q (q (w 0x2ca425d43238c8e 0x352c3f787690e5e 0xc6c313823b06fe 0x23ac481437f84c2) (w 0x35dc25d46478e7a 0x340a3abc0e903ee 0x1b4e18d837f0da6 0x3a403fc07f02c9)) (q (w 0x19bc6d34b29877e 0x10743398a4d06b2 0x19be5ff833e883b 0x2fca526c12319e1) (w 0x48c20e4415882a 0x2052678c261083b 0x296443d4d779a72 0x1056331841494b3))) (q (q (w 0x44a6ccc4f10bb9 0x13dc2ee4da7819a 0xfb61f68cd29b7f 0x2ca60fa823b1651) (w 0x370634983790d51 0x288a6e1c68118d5 0x2e5c4094dc58cee 0x2b3c58148138af2)) (q (w 0x17d46e14acf8d7e 0x17d62bc8bd10dc6 0x1f141918c4b18d5 0x17d46e243238af2) (w 0x68a2fac5790dc6 0x2baa5cbc3f91b3a 0xc5c47688eb08c6 0x2d3c0b1825b0e7a)))))))) (q (q (q (q (q (q (q (w 0x24ec3694aeb8246 0x1cce3ad87328da7 0xfdc3adc2f90865 0x14345c747338e66) (w 0x245c667851f02e2 0x20344d5493b999e 0x203620381291202 0x24ea480c1f318b5)) (q (w 0x24024d5c1030b0e 0x1d6a480c7e10fb2 0x7dc3e543ff87fe 0xb0616083108eb7) (w 0x15aa3e5c0730925 0x164686456b8f2a 0x2b8602c8ae08f2b 0x131a4e9c05913a5))) (q (q (w 0x26aa263c91111d6 0x26ae434887b040e 0x2d3e1e182fb0869 0x333c5c7cbf70a39) (w 0x1bac170865897a3 0x124a32cc66b11ba 0xca410a46eb8c56 0x13e427984a0842b)) (q (w 0x312e20486f091bb 0x2f9a092c1251a31 0x38c2134be78246 0x13cc6bf4c5b81d6) (w 0x23e087808e9a1b 0x147a68cc63913bd 0x31326bfc50d01fa 0x142c5184d9d8246)))) (q (q (q (w 0x370e64084929463 0x371624980430915 0xdba52cca590941 0x168c4064dc7828a) (w 0x20365a98d768b47 0xefc64a4aa5954a 0x1c8c0928b72992b 0x4961f88d410ede)) (q (w 0x2dce09084670a61 0x20fa282c5050f55 0x18cc65547ab83fe 0xd32655c6850cf6) (w 0x371a6bbc6e515be 0x1a746764dc784f2 0x340a138c27106e6 0x183a1dbc4bb076e))) (q (q (w 0xbfa676c3bf03fa 0x119c47147758eea 0x2e7a6e4c12100ae 0x16540918cf917d6) (w 0x7f41028834973f 0x10d44a48d0297d7 0x22024a4c1fd077e 0x35da440c88b07f6)) (q (w 0x1a043448bfd097a 0x43c1f18aed0a4a 0x1a458a43e38b0e 0x2eac4e7817902e6) (w 0x100c377488b841e 0x18cc30f4bfd8d72 0xde44d4463388e6 0x34760368d1c99f3))))) (q (q (q (q (w 0x254c31085f715bd 0xea61d48ab71476 0x2b9a2fbc5090a69 0x18bc30c495386f2) (w 0x159c1e689f0956f 0x166e2cd85cc95bf 0x27f4573c25d1a15 0x15840774d0b8d6a)) (q (w 0xd6a077c71d0f6e 0x1fec5738719024e 0x12c40ce86430ed6 0x3b46858b7d0da2) (w 0x32543cc88ed01ca 0x79c30782350476 0x79c18d8a110636 0x1fee64a879b11e6))) (q (q (w 0x27643b5823515cd 0x6940d087990c1e 0x3b4072831b033a 0x1cbc1cd824281db) (w 0x20940cb825f0f1e 0x3b450389c713aa 0x3b6358831b01ca 0x12c40cc876b12d9)) (q (w 0x281c5be854109a6 0x244441289570dda 0x1de439782f905f6 0x3b450883391b46) (w 0xc6c38588cd0d62 0x1f4443488cb1176 0x3b61c68887141e 0x65e3518d6d1175)))) (q (q (q (w 0x6662d5856d0bbd 0x23320cec5b51779 0x227c07683fb032e 0xfe43fd40ed86fa) (w 0xe34443887b10d2 0x283c44f8a2f0fa2 0x171c38b86e906fa 0x202076c38b01da)) (q (w 0x2b9c08b40818966 0x45e18d80e301d6 0x186c30c804f04f5 0x19dc33e83ac832f) (w 0x90e33c89ec846b 0x15bc35f8bcd1b01 0xd8c30d439b8a16 0x15bc1cd85dc875b))) (q (q (w 0x7fc0f688368737 0x21c40f5883a8967 0x13c1b7456f8966 0x11b623685348ed7) (w 0xb262fd82c918f1 0x2e12236c5ad08d9 0x16c66c47fb8b5a 0x269633b89a493ab)) (q (w 0x57a518c5751461 0x10725c2c1630022 0x186220ec26708ce 0x325634785e90c52) (w 0x1cc0368b15106d 0x33660bc8173175e 0x3682208c4111295 0x157424c494b8796)))))) (q (q (q (q (q (w 0x2d0e5a187989a17 0x17f26bbc3bf0069 0xf0401a4d818c52 0x53e066814e9b43) (w 0xfb26d1c1ff1389 0x5ec44243ed8636 0x11a43d3876e9b97 0x1a34384866488d3)) (q (w 0x373642d8a068f4f 0x26fa2bfc57f12a9 0x15dc55149558efa 0x1de46c3877e9547) (w 0xe2449e4d878636 0x1e0a6e8c7151b9f 0x14923c1c0eb01c6 0x1a6c3194dd38af6))) (q (q (w 0x37563848ad48c67 0x375e18d83c11815 0x187c30c82ef0ccd 0x376e386896e9bb3) (w 0x6da6eec62f16d1 0x18d44f64ddf810a 0x378e2bd851c9bc3 0x1aa26eec68f1bb9)) (q (w 0x22342574de58e2a 0x27b2446c693064e 0xe9c5e046378c6e 0x16b460a4de7855a) (w 0x30562d38c149bd3 0x27b2297c66b0a5d 0x37ae2458caf995e 0x269a6f6c1070a41)))) (q (q (q (w 0x4241a449a78272 0x179c68d8b6a8213 0x30663858c1896d7 0x1b526f7c061121d) (w 0x340a6f8c79b11e6 0x299e4c988f314ce 0x353a4e2c2051389 0xb526a7c99311e6)) (q (w 0x205a16ac5e70c4e 0x2e6435248179026 0x242c33d8681097a 0x95a485c51f0a4a) (w 0x2e662928c390056 0x95c31a8455171d 0x297a5c7cb99004e 0x2e660918a5f84c2))) (q (q (w 0x2fda6dac02b1b69 0x28cc0b14bf788aa 0x2fd2519c12313ea 0xf043074bf797ee) (w 0x209429786cc9be7 0x37d63bc872f11d6 0x142401580270a41 0x293e527800a8057)) (q (w 0x1f12324c0270c91 0xe5c29d854709ba 0x14d26fbc69b0a12 0x37e634d861909c6) (w 0x37ee26f84e30a6d 0x2a2a6c2cd8516d1 0x1aea545c69b08f2 0x3540db4dfd8bce))))) (q (q (q (q (w 0xf3419f41b7819a 0x14345bd4dff81d2 0x3806073873296f7 0x1ddc090805505fd) (w 0xb5c3b882a70e46 0x1c6202ac4350862 0x11343d28721064a 0x1c665dc8a4e864b)) (q (w 0x1e961e381f90869 0x3182527c23b1bf9 0x17a46c04dfd8b4e 0x380e2dd87c49b03) (w 0x21b26f6c4571bd9 0x15d428f4e058206 0x2fd434285fc9c0f 0x374a704c4550c6a))) (q (q (w 0x15ec2ef4dd38206 0x1b4375847c9c17 0x3a450846eb800a 0x1bb2706c31b03ea) (w 0x2444077895709a6 0x1e6400b80e5006e 0x37cc5088c0b0ad2 0xc6c4ec89c70862)) (q (w 0xf1c1fd8e0d0d62 0x276636f88ca81df 0x5e428f802115b9 0x87c2bd8dd3175e) (w 0x30360f88c0c95bb 0x126e24d849f0b15 0x295262bc63518ad 0x1f245d14a558b2a)))) (q (q (q (w 0x254422a8de09ba7 0x2a2707c67b0cf2 0x37c43d240a985e6 0xf1c20089da85e7) (w 0x188e37e86229c23 0x32a237ec4d50b99 0x2cb2641cc830fb2 0x142461387df0b76)) (q (w 0x140894ca98292 0x1e3c3fa83949c27 0x385606f815c872b 0x294c08f825f1365) (w 0xe54416411f8ce6 0x235a1cac6ed1062 0x18bc35649b399fe 0x14e42a8868a94a7))) (q (q (w 0x1a2a2a8c0cd01a2 0x14842a58df701ae 0x1a6c28485510a3e 0xdb42e8469b8bd2) (w 0x2a627280a886db 0x35c25d0c69f1741 0x16744c34cff88b2 0x34f669e8706930f)) (q (w 0x17da6fbc3fb0dd9 0x1a146f045f78d22 0x17da6f0cbf508aa 0xfe46874e1789ae) (w 0x167420086f09a1f 0x1154586848a9c33 0x7bc2e74e1b984e 0x13f460945cf8b3a))))))) (q (q (q (q (q (q (w 0x17e02f890e9827 0x332270ec95f02dd 0xdaa664c5e90c5a 0x387e34f832f0286) (w 0x2a083c1071599 0x2b3660b84c3019a 0x1dc260bc59d185d 0x346c3764c2f85be)) (q (w 0x384e0048e129c43 0x33e28e80cf0ab1 0x1cb2464c6c31191 0x1af43808c8505e2) (w 0x2f84566897e8e5b 0xfec6904acd8a12 0x2b7e3588ade990b 0x30fa690c2f10ccd))) (q (q (w 0x28fa61fc45711fe 0x214a51fc5e90c5a 0x3602444c889071a 0xa6414d861f0906) (w 0xa6e34785e90c6a 0x168468984b10f65 0x24cc37686cf0da2 0x1cbc48888250d6e)) (q (w 0x131a35bc6b10ef2 0x13e46f744c78b2a 0x324e0fe8c929bdf 0x1c82226c0130899) (w 0x141a1f9c3fd07e6 0x34b21fec2230af6 0x270a283c69d08ee 0x144c4f14e238a26)))) (q (q (q (w 0xd241b1872493c7 0xbc41b74e25864e 0xbc634e82751532 0x17f42fd84bd0ca1) (w 0x284c4cc88029533 0x17a4193850d0d16 0x266615582ad0d3a 0x33455e83451531)) (q (w 0xe841d389991c4a 0x143434583ab0d82 0xc9c2f4869d0556 0xe9e07e834c8743) (w 0xabc12785fb059a 0xe8419385e904ea 0x1a2c37d8d2084eb 0xc9c06680d306de))) (q (q (w 0x9d430d880309be 0xd321d5c69d0bd2 0xb3612785fb059a 0x25c2360c1a91a71) (w 0x36434586c10336 0xb341578d9f05e2 0x200c30d84df0756 0x1a7400483a104ea)) (q (w 0x2a13ac3270bd2 0x186c13c83a19932 0xeae13a85e90d3a 0x93c16685190bf9) (w 0x2a5437d841b0d16 0x200c02682f106de 0xc9c2f483a104f2 0x93e1d5869d04ea))))) (q (q (q (q (w 0x9d634e847b1a59 0x366a13cc50f1409 0x18ac12742cd89f6 0x22ac6d1883e849f) (w 0x1b1454342f1910e 0x146634e8dc68757 0x2ac230dc1ed10ad 0x20a4214462b8272)) (q (w 0x22aa214c327146e 0x7c443a469d9582 0x18bc63646c1907a 0x1e9617e87a48df7) (w 0x27b2401c6eb04a5 0x12a44b64829897e 0x10d421886d505ae 0x1c7216bcbdb0f12))) (q (q (w 0xd623c4cae1111e 0x24ca134c35704d2 0x365a170c8d705c2 0x18b412549718426) (w 0x105638784148497 0x202316c6931b11 0x1a444e64081857a 0x1c3e1c08a88857b)) (q (w 0x204a4ccc5771b7d 0x1c442fa48138e22 0x254e34989528beb 0x2ada0a4c1490821) (w 0x143c60a44118d1e 0x205e38888168a1f 0xea2502c573159d 0x11e46fc43a98e12)))) (q (q (q (w 0xcb61968de69427 0xeaa543c4d91c2d 0xc6c01c43ab8cfe 0x181e32a86068073) (w 0x2caa527c627149d 0x38c18f4a9985fa 0x2ac62cb8c82863f 0x1f2179c3c705e5)) (q (w 0x159c489407d83ca 0xfae15483ea83cb 0x244e348838512f1 0x2ade35985410da1) (w 0x2af6568899b1865 0x2b3e10181231285 0x378c243c4870bc9 0x2cae38a82250af6))) (q (q (w 0xd9a243c4870a39 0xa321b8c3710816 0xf3448f428d9632 0x247e09d800a8817) (w 0x20a62f488290a49 0x306258cc0871bdd 0x4435d4bdb8af6 0x27d41478d870026)) (q (w 0x179c18d826119be 0x1f4c6fb40118476 0x30f2009c1f507f6 0xe1462746bb81f6) (w 0x10045a18cb493eb 0x30661c386a8982b 0x15b46a14c339126 0x2d643c04c3d896e)))))) (q (q (q (q (q (w 0x178425b85e296b3 0x326618d8a109907 0x292602d81ff1491 0x264c25d80eb0071) (w 0x1e2c3fb87670f0e 0xf723c5c3590073 0x1c2c60943dd8e16 0x27ac3eb8cf48fef)) (q (w 0x277431a8377064e 0x32d62bd8bec9827 0x15c60c485710ab1 0x33d6285856d1799) (w 0x1cf43a387e3098d 0x4965b881249a43 0x2dc636181891a79 0x109c68d88070cb5))) (q (q (w 0x268c4fc835b0c12 0x18262f3826111da 0x346e36185bd0e01 0x2a7a696c68d0e2d) (w 0x3192083c1070d12 0x1e540b24a9f8276 0x37c421a415f82be 0x1e5617d83c50c82)) (q (w 0xb82632c10302f1 0x2a5c7104d398b2a 0x11dc5b34d3d8bce 0x2f163178bc496cf) (w 0x3fc66a804d0015 0x16546804cd582ee 0xed41908c0a9a87 0x339e0918ce69b0f)))) (q (q (q (w 0x23b4475889706ad 0x117622e8524912f 0x27fa6c4c06f0925 0x366e20081f30b3a) (w 0x321641887a11909 0x2e3e28e8b8f193d 0xf1417d89271a51 0x327e4cd83fe924f)) (q (w 0x1e643cf8945098d 0xb2c25c8802898f 0x36045da89ed1bd6 0x32166428c1e9007) (w 0x2f8a6cfc3fb18b1 0x156c6e64be38ace 0x17426dfce0b0bbe 0x371e2b383c705ae))) (q (q (w 0x1b326e6cb8513d1 0x17262b185c90952 0x239c08e85051b99 0x14c2473c59703de) (w 0xfdc3904531823a 0x127e24f88c88e43 0x9743c787690519 0x12b62568a24851b)) (q (w 0x1282464c55b182d 0x1472287c50f1bd2 0x1c02512c5771892 0x10a234ac6950d86) (w 0x2492380c67b06ea 0x1ca2492c1c10266 0x16fc57447298aea 0x41e0b481068b7f))))) (q (q (q (q (w 0x43c4e489e10a3d 0x31261c589a895d3 0xfbc4348b3d13f9 0xbdc2248447043a) (w 0x9840088ce1075e 0x18bc45f8887118a 0x1ab466e8d7d0c4a 0x18fc4c144478716)) (q (w 0x4413282f7056e 0x3384313826106fe 0x2312132c6b10636 0x21a410e8265126a) (w 0xc6c1c5823b13ca 0x232c35887151176 0xade44f84470e26 0x27ba224c38b1269))) (q (q (w 0x21ec434859d080e 0x1c5445d8211043a 0x233422387131196 0x4cc14f49839892) (w 0xcf4478823310f6 0x209440c872f1222 0x227c18d83cd137e 0xa7c0818868853f)) (q (w 0x112447c8da501be 0xadc443863b198e 0x1c5445d838b02ae 0x233422387131196) (w 0xa7e44f89831892 0x2ea215bc10311f1 0x4b4500433d80ca 0x21ec19e800b01e6)))) (q (q (q (w 0xadc44382611412 0x5ca079c31b01fe 0x33fa15bc31b1846 0xadc096800b00da) (w 0x101c397887b067a 0xf344df89ef104a 0x22cc2ca80f310d2 0x336c33d867d118a)) (q (w 0x22fc5d388090c6a 0x22ec4658983053e 0xe2c22387150e26 0x3ce62488cd113e) (w 0x22ea14fc33d1629 0x2ecc0f28cdd0e2a 0x4c419588f91166 0x2eba0f2c38b01ea))) (q (q (w 0x2e440f2800b12d6 0x796203838b1126 0x21a215bc38b1555 0x224c1d783d903ca) (w 0x796449889f056e 0xf6c3898a83068d 0x79443d42b7974a 0x19419e817703cb)) (q (w 0xadc4658c49119a 0x5de1c580f31126 0x3d40b9829f03c9 0x23345c881770016) (w 0x224c15b88cb1892 0x1b420bbc38b01e6 0x16743588093079e 0x159c4c384ed080e)))))))))) (q (q (q (q (q (q (w 0x20ac47988310eb2 0x11a4579409391e2 0x179c32b83bb046e 0x221c31288bf0c3a) (w 0x22cc48982bd19b6 0x1fd40498ab3024e 0x20ac41684eb11e6 0x21a42b388f1130e)) (q (w 0x87445d883f10f6 0x78411582270422 0xadc46586b102ee 0x3cc4498935118a) (w 0x3124466838b113e 0x301c0b388d28127 0x12bc193843b0882 0x11f2079c6930716))) (q (q (w 0x115c667848d0936 0x4bc0b4800b0df6 0x1734274813d0272 0x16744df8823128a) (w 0x21a446588bb0ace 0x30040ba412783c2 0x1f434480df18da 0x1a4c1f7840906d2)) (q (w 0x1734275812713de 0x20944118753128a 0x3cc44983cd137e 0x21ec43485670b3a) (w 0x84410e88bb107e 0xe2c0f0822b044e 0x18b44658c49119a 0x24d413f407d8126)))) (q (q (q (w 0xcbc1b4836b081e 0x1a4c6d287f10016 0xe2c049807d18ce 0x49e4e7817881e7) (w 0x3cc097800b00da 0xe2c049807d18ce 0x112c260848c80fb 0x20bc3f389451aaa)) (q (w 0x167411986ef1056 0x289c020804f03de 0xfbc21b827f10f6 0x2c1c55c836b12a6) (w 0x2b2445d84af064e 0x22fc358863b0c4a 0x231431688cb0c6a 0x233434986ab0c5e))) (q (q (w 0x27fa027c3811352 0x5540a288b707de 0x2c0fb85670296 0x1ac4087811110d2) (w 0x24e42880fd119a 0x13a42e6859101e1 0x3554231863f1826 0x251430585991a96)) (q (w 0x208c4d189110fd2 0x159c3688819103e 0xdc4434825b03ee 0x8cc00683af07b2) (w 0x27ac5d98b11146e 0x221c2f3804f0126 0x18ec35888bf118a 0x22ec31286350c5e))))) (q (q (q (q (w 0x1aac46688cb10a2 0x1f44d4862d1592 0x13e19386930702 0x45408e895310f5) (w 0x336c0bd88868127 0x301a078c5271226 0x21a408783d9042a 0x1f6437f883f1496)) (q (w 0xe041308ce30e7a 0x338c3028ce481e7 0x292c2a987d911d6 0x23c43481f70ace) (w 0xfbc43d80f3110e 0x48c35889b30b46 0x231407888b30b2a 0x232c4d488cd126a))) (q (q (w 0x2d6a047c381056e 0x21ec0298ba303c6 0x178c26e8b87091a 0x15b406f8c810942) (w 0x121c5d988690a36 0x984595891d144a 0x1ab433d867d0246 0x1aa466e88b3110e)) (q (w 0x22ec3878dd10e2a 0x26a446288cd011e 0x13c428889f126a 0x3ce03e88930702) (w 0x2684465867b1979 0xe44c988bf0816 0xc6c13083590f0e 0x3024462414b8246)))) (q (q (q (w 0x21a4428814b02cf 0x5a66e0889e8297 0x1c5403e80f30296 0x37020bbcdd1110e) (w 0xe445f41e58e2a 0x13dc250835919ea 0x23142f28b5304c2 0xc6c0918c090af6)) (q (w 0x3cc0bb81e5113e 0x221c38a807d10a2 0x1fec5c041779ba2 0x169c63f42118e2a) (w 0x8443fd85e10bca 0x5de38a81771166 0x4542e18ca5082d 0xe439b835910f6))) (q (q (w 0x846348831b04c2 0x25ba0b4c88702d2 0x16c180421586f2 0xe4c15d828f0e72) (w 0x4466f8ce10072 0xc6c130801186fe 0x5a44668215113e 0x221c11d842b0c4e)) (q (w 0x268445f8dcf02ce 0x19246f541698d22 0x118c22a8bf513be 0x19ec34688cd19ca) (w 0x22fc31a89a10cf2 0xd643c680390f9a 0xc6c443833504c2 0x227c0b382158246)))))) (q (q (q (q (q (w 0x21440b488b31b82 0x20620b4c8bb1b9e 0x18f413086cd09a2 0x2e3c2ff88c50ab6) (w 0x22fc11984551b7a 0x221c19a84bb0676 0x19c4671421d8636 0x1962113c595060a)) (q (w 0x286441884c508ce 0x2b9c3c784a1142e 0x201c39489c90e3a 0x37c07180eb022e) (w 0x252c10e876f0ee6 0x101420182270ef2 0x168c09189b310f6 0x26d443488870b2a))) (q (q (w 0xc2a08bc6b10636 0x2bd40a3898d17c2 0xee43c1421d8a12 0x314c45f823b0976) (w 0x98412f825d118a 0x221c44f831b1296 0x8ae10e887a844f 0x26d44348227168e)) (q (w 0x45c45986b10636 0x2c241154227913e 0x22cc113877911da 0xc6c4da8869022e) (w 0x1a8c1bc86a1113e 0x1c3446686b1087a 0x21ea08bc7131196 0x140410e851d1192)))) (q (q (q (w 0x179c1f2880b0896 0x1de43588935118a 0x1e044a2877f0fd6 0x1cbc41289bf10d2) (w 0x221c66d88bf0d22 0x32343988b4a844f 0x17243bc89111a72 0x1e044a286b10b2a)) (q (w 0x22fa115c72f104a 0x8d43678ba70c82 0x239c4b6887b0796 0x2314660822b0aba) (w 0x11141838391126a 0x329c37785c907de 0x89c45985951a72 0x244447581170d62))) (q (q (w 0x26fc43489450ef2 0x1c34466872f104a 0x20fc0b487131196 0x5dc45d88871442) (w 0x1d14079807d10a2 0x153c0ed42278f02 0x6ac43d84a10a3e 0x173c27c84f3036a)) (q (w 0x26454880c10172 0x2314005859900c2 0x158c49a8bed0d76 0x10dc368855b0aba) (w 0x89c1d783d1087e 0x1de448881170d62 0x20944df8869128a 0x232c38688cd0e5e))))) (q (q (q (w 0x288441f81690e26 0x21440bb88bb110e 0x1e043a280f300fa 0x21ec10e88b28133) (w 0x1b4460b822b075e 0x21a43c089450d62 0x6ae3978825137e 0x6ac2ae8d3d12d9)) (q (w 0xf946a584ad0c82 0x1aac46286250b32 0x2e9c45f823b126a 0xc6c18e889f0d26) (w 0x23343588a210132 0x221c38988cb0e1a 0x5dc45d8169022e 0x268c079807d10a2))) (w 0x1dfc3f587791222 0x1cbc41287810e8a 0x133 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1918587496001439842308),(3,963857191877664901),(8,1416238894687192807462029270627647820054954009),(9,314473646274561299195126587417),(12,886396201694690895436865437737),(13,7674638256168252850309),(17,125355601207437),(18,7674732831760427630725),(21,14429757573),(26,4685909879624235917343),(28,770029838001851637697752670233),(39,12953510069),(42,3568500362472524113080327141714204949563457540),(46,1475820599486753849348),(47,62870046294220767264604295),(49,8301863588420138508423),(62,1581209),(63,18135842811238431282331656),(64,1207024624592855044),(71,869294240394829849),(73,7121267469046069272599),(74,19647258416744840498020384),(76,1391718399005163540),(83,131401304367238),(84,131402243891334),(99,89464348038143194538647559),(100,28412155085388391460806675),(103,75566055071195379098886278),(109,100067639189659),(115,1823973793681547270),(118,77682781902505877041258561),(119,38388006751547119590703133),(120,968375087101911065),(121,12953321524),(127,828750302903738501),(128,6789217066326187810969),(131,6789217054780443140229),(132,846777897163571353),(139,636359517689533867133201981465),(143,3062407236757427003399),(146,51509674140275880401838574466934915076),(147,828750302635163782),(155,1148536116573626521),(163,1108003719927292039),(164,7932969247590541836447),(165,633893307947536769612616474665),(167,7895918115861831000198),(168,963870386419859607),(170,104465887043719),(172,9335092931777203462169),(175,123622995624112820179902484),(179,2097254),(180,1153044662862413877),(187,15101075616),(189,8412530502476195242009),(190,3137893),(195,122113314269277611589181472),(197,9224371956933029240979),(201,544759509646406076895413289100),(203,609138438975003871658447847592),(204,1013430326641557663),(205,1144052860663341242),(206,8302025738897511932049),(207,708130115659372115451963482134),(209,10330568530181138620436),(210,11806335077677747380245),(212,1139538264443338957),(219,6936696433976968110220),(221,7010591510957722427527),(222,1400689311288639550),(227,1499305),(232,557121078272726585324201902213),(242,15101075639),(261,16980435169),(264,5172546821482539952203600039845913),(266,633876078799004691354159063065),(282,9113547359708362563741),(289,9298271529816292950212),(290,9408654724793481027741),(292,100617462030469),(293,127008962322565),(295,127008962437301),(300,4706083583113257596556229586518148),(305,1153060606586691772),(306,262728562752367557995780086074334337474601),(308,767611684168060962188527058950),(310,1040433780048076967),(312,1040435979809628329),(314,8560329705974398378119),(316,9335160511064878801074),(322,1072075721353374567144484126761),(323,14429888645),(326,130870057143776410199203876),(329,89464347790445215033270289),(333,1040457420420489353),(337,8523220018653901873302),(339,216057927548972),(348,11363685274753373192237),(351,71335183677961894102442152),(352,864795044183654568),(356,71335183677961894102368397),(358,68009641311112967805321352),(359,16913375373),(362,886471457400942560273295024160),(363,63144820480369490933441471402379542560),(366,6789226074075533926550),(368,1720444885033271343),(370,105015844151461),(371,515041091128496350622567727240),(376,11806780990671209070617),(377,37782916774043986040168465),(385,106115355779241),(386,1022608598670229528097451335705),(388,1837528577726980174),(390,1720444883154198590),(394,105564995911824),(395,1071984270166769830),(399,3209972179399069605907),(401,9445872502354197823694),(402,22972136453068998953713668),(406,75869172014832976794149032),(414,828750303037956231),(425,160950341023760704156727484438),(426,15237452002731508555814),(430,1071984270166999137),(434,855785096552431766),(438,29319845686869884097708052),(447,3984960646211910934569),(449,99517145022617),(458,314473646274736963220564008998),(459,1040453574142902404),(460,1035923583082487951),(461,1153060607929073883),(462,7084410015749225414812),(464,8560320698772861632646),(466,5152281742740121736583994464714894),(467,846776247694688403),(468,1148557005549920437),(469,9408970008105223291046),(470,609138438975003871658649247895),(475,762601591532319595810621988870),(476,1387177408666705956),(477,1711436584052023325),(484,26296534923593984560586777),(489,103915996954781),(490,139100905971886),(491,96725429056282854917668884),(494,1148555359033942175),(496,15369429145),(497,139103523217565),(498,13134545706772720951337),(500,1135012671898681500),(501,1135012671898640540),(502,26296424243129542303227924),(505,1751935993403244575),(510,140752589136017),(511,11806488200064071442464),(517,11363757328498918924313),(518,549700692219197856098387468438),(520,130857387704518),(521,120960373399705),(522,1148541613930717359),(525,140200551833772),(526,3837386685925652897799),(531,224851335888900),(532,74356022284786947610296468),(550,178125984538633),(558,120960037585029),(566,1108009217821393103),(586,184724061036560),(587,9887819639268466335748),(588,224306412503116),(591,9445881518899636977883),(594,846777897163571333),(595,1585320401457225760),(597,2988723844902211919876),(598,1711436586065436741),(599,17181368501),(601,711647910324084761),(602,131406270963909),(605,11363649242107862130708),(609,14899929238),(611,11843381705806361255968),(613,14429913257),(614,9482774999350541738150),(615,9298163434072474353694),(618,13023973324872827199510),(642,1540282755445891091),(643,1044962122311065735),(647,9076811512392852275335),(652,8523251546600273862791),(657,138003474841748),(661,75566055071188231870718099),(663,1540298698364862486),(664,12617996332615759814681),(667,122060220711062),(670,140202162249863),(673,8191075032088595030158),(674,124826092304153396034289690),(680,74357276821027540949966995),(681,38387896273767753061204000),(682,14698111124),(693,4575211414528572620828),(695,864777999537676313),(696,75566165760667020611018909),(703,1013431975707672733),(708,9445872513899338244253),(717,106389051208812818512216095),(721,69824827285535),(728,123709487833223),(735,140202699579596),(740,114860939934234693262360653),(759,13135149190774271000644),(761,881511234799957225466449133572),(762,139103590686908),(763,14899929286),(771,38387232159456451411697686),(772,4605275403091555115195978784070420346523664388),(775,19647332235247982129479712),(778,85766269542453),(781,5829873724570430832665),(784,140204712763580),(785,633902378211985201343145492646),(789,8523224525002509590663),(790,16980123831),(793,1040455773166313638),(795,9298190461722787610793),(802,38386973832963681350451231),(803,1265563178176503830),(807,16980435137),(818,77380661434359820144066734),(823,1607818055877165076),(826,140753059094681),(835,1153060609606402205),(842,9445881510652762874046),(845,8523427206779433541764),(846,105562780344361),(851,6198817656676733558814),(859,765085332285319236583472726060),(861,14765236371),(864,8264852992934283845665),(868,66498484090639526938181777),(873,5192923331756370241040753789149225),(876,31133566412661804285370376),(879,16980385976),(880,9445881522749001294014),(883,9445881522747390484639),(885,567041223198826934165619024005),(890,9482775003198496850098),(893,15503646873),(894,2576106208444534829790038247866390),(895,84628386433217748785111057),(896,63777921358654241313570964),(897,1153061708313116862),(898,14093884498192089202719),(903,123709488111797),(908,824246153520398468),(909,2398355975300804935697),(910,218254266122244),(911,1860020734655873062),(912,14351859657960319279148),(913,222652312633348),(914,7748447747163028619411),(915,9408668240540769550486),(917,15200689127221835259936),(918,9445881522749001416924),(919,3547445),(921,122113313990048935858929693),(923,11437229051169768464409),(925,120960373399709),(928,3449113),(929,10367538570177045381128),(930,3514649),(931,3547417),(932,3219739),(933,3318043),(934,3350811),(935,1866130252360779871084523250941964),(936,4686035998005518393373),(938,15503646889),(939,250093206342352544623625445398),(940,3547423),(941,84628386433217747979804692),(943,30829305680793252013326340),(946,828761849185288349),(947,3481897),(948,3547433),(949,74356280566225577106915463),(950,126035017979635242799349786),(951,217707194990636),(952,222105241501740),(953,224854020571180),(954,2140043014223769698320),(957,135255500857497),(958,3121461),(962,1126035161940942995),(964,983009019209883096316450643986),(965,2089338269688743300257584777469974),(967,3547447),(968,130857387614391),(969,216060075294796),(970,37782658519626953905217568),(971,569517405582540486678446145689),(976,3547457),(977,3252549),(978,11806479192864413949969),(979,1148557008636985518),(980,3318085),(981,79169199546393),(982,3318087),(983,3318097),(984,3763487110841554223108),(985,222657145061452),(986,1878068121400131634),(987,217709342736460),(988,8458398706495535807934369781587988),(989,126034354072493372836585513),(990,127008358662292),(992,6936836653536546730996887590084612),(993,9298167939327006572692),(994,125908712800453),(996,3137847),(997,1044949475913834641),(998,3514711),(1000,1134992872366907445),(1001,1724914395572043808),(1002,12987070831177568362525),(1003,68915560935102388437680265),(1006,828761848849604741),(1007,135254830145686),(1008,15237447501881062907935),(1011,3416421),(1013,3481957),(1016,828750302635278469),(1019,140202833338513),(1023,127557107327109),(1025,343043178153987397025129329333072850911385),(1028,15504023736),(1030,77380587534781989078532256),(1031,140202833862860),(1032,1153061709319733421),(1033,139103590686868),(1034,9445872513899271258316),(1035,16980385940),(1037,15385147558008749203476),(1038,828761848245551251),(1043,127008962560166),(1044,76171071437374698846453908),(1058,101708449873944),(1069,810733703222796349),(1088,9371765736939972976680),(1092,1135008819244761112),(1093,101165741318289),(1094,9335070436322948079797),(1095,10330568516987066195975),(1096,1540282755714834454),(1098,1139537711398584407),(1099,15237402456538739040278),(1100,67704494910301063121977368),(1111,240188478467435059386320781341),(1118,92368640942129),(1121,1157550457016516708),(1127,114861087508177387602452557),(1128,11806208974138932191261),(1130,6936804533563372576901),(1131,1720444885033271358),(1132,14093884498192558907423),(1133,6383316631413488566420),(1134,14631444625),(1135,10268852361),(1136,28412966809682178847457300),(1137,28412966809682178847457288),(1138,3579060201952221798408),(1140,140202162667727),(1141,3383639),(1142,3383607),(1143,2547993),(1145,3416445),(1146,37782916796576829731733536),(1147,37783433323428041827393568),(1148,92919471218836),(1149,1153061708313116883),(1150,3468379716618840866835),(1151,118209782145156),(1152,3579082729298489434143),(1153,1540282755446104086),(1154,86321663099012),(1155,19647258394216945212899336),(1156,16846127252),(1157,140754468700308),(1158,1396149973036736534),(1159,62870046294216368882516103),(1160,3383679),(1162,56826191963905616159858828),(1163,87421443301508),(1164,123709488226454),(1165,14094073989),(1166,14094344325),(1167,968358042658816132),(1168,11363568183911840456729),(1169,140204713017564),(1170,8412431454075081490532),(1171,37783433323410446352719904),(1172,17181376638),(1173,141304357945408),(1174,4095636601008770613294),(1175,140204712886460),(1176,1400672816600842272),(1177,1720444885033402462),(1178,1892536),(1179,17114833128),(1180,11437373169107428777991),(1181,990879889623294100),(1182,17181376681),(1183,1148518522441425049),(1184,1062975421309026473),(1185,29319919527919614859411478),(1186,3514721),(1187,29319919527907518755242016),(1188,250093206785087918140614320157),(1190,127008023134358),(1191,8458527442281703817503829112725540),(1192,15101214925),(1194,11400659863431165681693),(1195,14093884498192558989367),(1196,17181352105),(1197,2810177),(1198,11474167580812160262173),(1199,84122639171612),(1200,1112492474403037332),(1201,14765629588),(1202,8301863596116719902868),(1203,38385793097219529056239648),(1204,3514653),(1205,10268876852),(1206,3320765255823988736044),(1207,17181630648),(1208,1013410532143865992),(1209,846777897163399315),(1210,103366442524819),(1211,112713230590085),(1212,16510288041),(1213,118210855846020),(1214,9076626847213796114495),(1215,14765711508),(1216,9408695262688423854230),(1218,14093426709),(1220,4095636594410358423596),(1221,121510666289309),(1222,14832746653),(1223,1040455773166420136),(1224,9076843046387410083975),(1225,3416373),(1226,59153161086265785941850845480564891684),(1227,13758603411),(1228,140752589668557),(1229,3137857),(1230,4685968444011913281567),(1231,140204712984760),(1232,17181884645),(1233,3383655),(1234,138003139313814),(1235,9408663735840825090183),(1236,17114341560),(1237,139098488815644),(1238,703187724824897537175839735820),(1239,100615582834820),(1240,215421214167891416914290016281),(1241,38388006882169101574660118),(1242,37783433305389451108917273),(1243,37783433336941040001228877),(1244,37783433282875301464260644),(1245,37783433282875301464145940),(1246,12147925126),(1247,14020097521897922011165),(1248,135255500972213),(1249,9076816019291618558130),(1250,11806353092076122742801),(1251,38388006873149807557795872),(1252,13758603412),(1253,86321663197318),(1254,135255500955801),(1255,10268876934),(1256,716156463458975889),(1257,10330415394599735599109),(1258,10330361345906179227665),(1259,11437553318590417354790),(1260,15101001852),(1261,38388006873149807692054560),(1262,127557309087877),(1264,14161658060),(1265,9076816018189959184531),(1267,711652310518341665),(1268,31133160660864922755940356),(1269,100617461989524),(1270,9298203974172413624516),(1272,37783433305411993916112928),(1273,9298203974172413624453),(1274,15503630505),(1275,13134635782615975370788),(1276,1396163716931960851),(1277,250083535267882063511752671273),(1278,1396149973036736550),(1279,38387896215219308503482400),(1281,2810167),(1282,1153060608466002139),(1283,1711437685778513980),(1285,29319919527907518889558048),(1286,4612235510912603635741),(1287,12416393268),(1288,19647332235247982129446932),(1289,8560329705974398599375),(1290,37783433354935644885319712),(1292,28412966809694825110355993),(1293,100615985537171),(1294,17181769959),(1295,1148548762434330850),(1297,139104731594977),(1300,1950092727203282982),(1301,6789217058628868120709),(1302,17249067132),(1303,17248010364),(1304,140202430685341),(1305,215419702752330945951726510088),(1306,31133566403654604560826376),(1307,828761849185280148),(1308,15237582613718174720022),(1309,103366375415972),(1310,104465887043734),(1311,1139537714687090857),(1312,93695551328666361425813529),(1313,864776896871931929),(1314,1720444882952634419),(1315,9445872501804106473676),(1316,257511174986999934456344789009),(1318,26296350433634148407255060),(1319,31133566403653505653219348),(1320,11363649245956488470569),(1321,17181761720),(1322,38388006895682650913603616),(1323,11437274089914821238809),(1324,9445746396616359247902),(1325,1950163645703176214),(1326,139644487065687),(1327,11437445226701668032534),(1328,37781330218940160975093792),(1329,15790975927630359339028),(1330,267426182052009764086845087780),(1331,126035128835757662777286697),(1332,623979815286658158755778363540),(1333,19647332212727234408218646),(1334,15571017912),(1335,8560320698774472663204),(1336,14765744324),(1337,11806479192865219412000),(1338,1044949475913932933),(1339,14430011540),(1340,11806479192864883712025),(1341,66497856833787026402869393),(1342,14093884496542821785631),(1343,824256600089026713),(1344,59152755433121046056936124568792580132),(1346,9408771818932743168154),(1347,14430118095),(1348,123709488111800),(1349,1040455223410835663),(1350,127008694296791),(1351,118210789040275),(1352,405368501919383568),(1353,74356280539203979342659716),(1354,139654017376430),(1355,38387490413869084560539692),(1356,31434469571377318393446417),(1357,11437373174605322559519),(1358,828754151395762311),(1359,968375085693083783),(1360,14093884498192089145375),(1361,140752589529248),(1362,9445872501804442026144),(1363,8523251547150365376687),(1364,819750800968704151),(1366,9445872500153832145056),(1367,1013430327111630998),(1368,29319845718411576177057817),(1369,100066162040855),(1370,8449437547608159715461),(1371,1711436584253612092),(1372,9076626847213997645974),(1373,1071984270166999255),(1374,38388006850631809420746777),(1375,1044962121102721159),(1376,79169199677481),(1377,8781650092015765151889),(1378,108313439436965),(1379,7895918079571503816727),(1381,6494006103054195196039),(1382,14899970263),(1383,240188780772717484930513690649),(1384,14093884498192089227295),(1385,77380661402821424854696095),(1386,17181769943),(1387,11437373174605322436639),(1388,11437801028665221750815),(1389,824258248953725061),(1390,1013411081765462164),(1391,38388006895683748143300637),(1392,10330361346456203501573),(1393,101167217844357),(1394,8301958157414907936913),(1396,120960104964253),(1397,4827787959666002072814074915397640),(1398,139102315258013),(1399,9408947481311798935711),(1400,99515802730630),(1401,108202698242201285109932073),(1402,1108003719927685279),(1403,936862535100989575),(1404,1044956072178524317),(1405,16980263117),(1406,120960373399685),(1407,1004420928229703839),(1408,9408965504507206557855),(1409,16980336836),(1410,7674638256169058181253),(1412,11437553313092724842521),(1413,15503966423),(1414,119861197504711),(1415,342311506240749574),(1417,139654017458350),(1419,140202162446495),(1420,7563885733583007129735),(1421,1711436584051941421),(1422,14429167637),(1423,76473634933670583198974120),(1424,11806488233050628382752),(1425,120960708944029),(1426,122060220457095),(1427,108312969494662),(1428,30527775260712291088408584),(1430,9076779987195460681878),(1431,14429888671),(1432,7674737355151331434628),(1433,124825391327875843876003871),(1434,127556637040649),(1435,1819489987478298665),(1436,118211594346631),(1437,38387453479834795660148768),(1438,93997782959210404992327709),(1439,105556404936721),(1440,272378244514577813822673068040),(1441,1445725307562344510),(1442,14094540948),(1444,2941239),(1445,12987079838376689066064),(1446,1265545583842869270),(1447,11806208965891655467037),(1448,4685896367176019271718),(1449,1153045214430617760),(1450,38387195225417763256680495),(1451,945856316234855744563084771390),(1452,11400231966485950660616),(1454,1022632168259496368033604354070),(1455,29319919473846178935898120),(1456,4624854909797813294788254985568404),(1457,38385793119740276307787798),(1458,309514328670826706480123846678),(1459,1044962121102794887),(1460,609136625549358428175966994566),(1461,886461786031288140784654999584),(1462,1108003719927357575),(1463,8560298169780749336712),(1464,5172623584951930333804486771073181),(1465,12618036868861837647879),(1466,13208337187768711651407),(1467,255035295425001063863829135382),(1468,140202431144134),(1469,13154820243),(1470,14020088513050138124341),(1471,123709890871500),(1473,106389051217826614702506001),(1474,1261025489527685125),(1476,139103321989303),(1477,17114603704),(1478,1035950524204638342),(1479,8560320695475333660840),(1480,828761847977156741),(1481,9445881522748464226476),(1482,139103321907353),(1483,28412966787176825497002004),(1484,93695551441256352915464217),(1485,74355727132375417971966087),(1486,9297915671219567656989),(1487,38387195238940657437827097),(1488,999917328870596761),(1491,16510656696),(1493,828749752879423623),(1494,66796730625444760787353622),(1495,828750302635262087),(1496,309514329740872988338164072470),(1497,68915560935102388437680260),(1498,129757876101316),(1499,52896666541324006669254792),(1500,100615985488004),(1501,135254360244374),(1502,8302034753246746378385),(1503,1040457421293019271),(1504,609136019573626447386241253544),(1505,130857387728993),(1506,127008023118020),(1507,14765711556),(1508,140204712902846),(1509,1148555358832697534),(1510,15369732306),(1511,1035925232349929606),(1512,70126147137333933349601433),(1513,8449437547608159789189),(1514,118210789040263),(1515,29319919527921814218211350),(1516,4612122917624860639254),(1517,140202833338525),(1518,12617964804669589348377),(1519,1126026915805282482),(1520,14765670533),(1521,12987070831176628543513),(1522,7268863942938726662278),(1523,84628017354219986402648089),(1524,10330613566177009647636),(1525,702640713217089569),(1526,14765236357),(1527,1148545463832297679),(1528,140202162249881),(1529,9445881514501254799550),(1530,15369650324),(1531,8560320673483221794948),(1532,9445881514501254660255),(1533,1044962121572974728),(1534,1720444882952609847),(1535,2924853),(1537,1108003719927685270),(1538,17114833080),(1540,2097383),(1541,19647332235249081641074710),(1542,11806208975237504294929),(1543,127008023093384),(1544,17181761765),(1546,38387896201692564555038751),(1548,140753998618777),(1549,1148555909662572775),(1550,13245334237813953413158),(1551,115457101809195093984813111),(1552,1387141674270367764),(1554,4665444488107986224187216522969223),(1555,16980304077),(1556,139102315061401),(1557,139102650605721),(1558,1153060607593439420),(1559,1819515276245696551),(1560,11806208975238779346969),(1561,140753998389300),(1562,11806208974138932191257),(1563,15369732311),(1564,15369732244),(1565,968373436022988947),(1566,15101305041),(1567,127008023027895),(1568,15369142419),(1569,1013430876330262687),(1570,9408852908469007302810),(1571,1044949476048183449),(1573,14093884489946221633567),(1574,11437553318590417379350),(1575,15503655081),(1576,127008022667411),(1577,1040457422433861800),(1578,62871706577752443885592712),(1579,15369633990),(1580,11806353092076257116189),(1581,1842001386330562566),(1582,17114521807),(1583,120960708944025),(1584,1108007568822427798),(1585,15369183379),(1586,828750302903738504),(1588,114362498031749),(1589,139103322128580),(1590,15570755737),(1591,828755250907390102),(1592,9408663734191356371094),(1593,96718677692073663508422681),(1594,38386900045993434027507756),(1595,123709689569425),(1596,71335183677961894102401192),(1597,711647912471830561),(1598,99516138307731),(1600,15101280465),(1601,1153045214564819104),(1602,314474552489409746191140593681),(1603,1139532205316579349),(1604,10330568523584068886553),(1605,517280375533267470266346813816649917022214),(1606,14020088513049064284205),(1607,15235555533),(1608,5172633493308243056721180897829014),(1609,4612235510914549817373),(1610,130857387729094),(1611,15369691284),(1612,19647332235249081842401300),(1613,950360688592978068),(1614,9335097462319832539309),(1615,14130777953351474946080),(1616,140751918243993),(1617,115462479855749),(1620,1139545960084856991),(1621,127007754363015),(1622,1067480668794552456),(1623,9298203974172413665476),(1624,15570755753),(1625,10330469432297236119560),(1626,15100780677),(1627,9076622342514455814294),(1628,14429618309),(1629,10330568530181138620424),(1631,15369429161),(1632,126452360929359),(1633,127556637491333),(1634,864795044384989340),(1635,11342520344),(1636,1040457422433755271),(1637,1783478785128718412),(1638,9408965508355497320620),(1639,14765203589),(1640,120960239321221),(1641,11437373172956055117849),(1642,7342632891639305281672),(1643,11437445230550093045801),(1644,6789122479188066156560),(1645,15369691320),(1646,17181745336),(1649,15237433991081509568537),(1650,103367843486942513972305945),(1651,11843201538727830822919),(1652,828750302635278483),(1653,38386973832966430800666646),(1654,29318849481636657039179805),(1655,123709488013469),(1656,31435871731111196889522201),(1657,16980353230),(1658,15369773275),(1659,38387453493357689371549721),(1660,17114341559),(1661,2576175538225075449395465706487852),(1662,19647332235249081842434080),(1664,38388006882169101775986713),(1665,11363649245956354228265),(1666,1783461190794838047),(1667,19647184611749197334495236),(1668,1013431976714305681),(1669,15053106167432971141196),(1670,7637744768021773295752),(1671,93695551342177160307925014),(1672,9076653868811761819798),(1673,1819524072808636460),(1674,1396207697866973206),(1675,13208422760010325221414),(1676,125909249368228),(1677,9445881518898898518175),(1678,101165338640517),(1679,63475357754257671850197139),(1680,10367642179909597126688),(1681,16979828883),(1682,5172583969358076896419974768468118),(1683,440756830163169145189180882972),(1684,14020088513049668362285),(1685,93091014645392451370721300),(1686,1157563659277041856),(1687,76775866172376166591283348),(1688,9408663735840623763606),(1689,1040432129908023431),(1690,59847953106111429574983815),(1691,9408695262138332397718),(1692,14093884498192760496175),(1693,1648386740299874367),(1695,54709649410832983379918876),(1696,1819489987813892140),(1697,38388006895679900658098201),(1698,88521356869660),(1699,1040445876421034153),(1700,139103321915561),(1702,14020088505352482988085),(1703,15385147558008749203492),(1704,1819489987679658030),(1705,5756032705080064180249),(1707,5132068668660404439587100711616657),(1708,725163654659670032),(1709,77076068480927015890034836),(1710,5608458752490387791896),(1711,105015642783903),(1712,9445872513898734067886),(1713,99516339626118),(1714,6678405983748827086872),(1715,11363649248705133297709),(1716,123709890871453),(1717,9408965512752537133215),(1718,17114661089),(1719,12349063264),(1720,8560325195776425787526),(1721,232759023736076107084845989908),(1722,123705863905308),(1723,4685909879623765975069),(1724,9445881507354093650080),(1725,232759023736076107085114449942),(1726,17181253785),(1727,14765432979),(1728,127008962543780),(1729,950363987329343654),(1730,609136625549358428175966994583),(1731,37781330218942360132517910),(1732,1044949475913965701),(1733,38386863053417298511839264),(1734,8264843959344669401113),(1735,810742502202318983),(1736,7748194942240954539450896461865004),(1737,17180311576),(1738,7637672709877039988872),(1739,824246703410585736),(1740,1153045214564942031),(1741,4686022487209253806111),(1742,93696436884977388666396697),(1743,96718751479049958212427805),(1744,4686035998006323879967),(1745,11806208974137992618001),(1747,6641530511650326749316),(1748,9408879922918536241297),(1749,10330469431197724491796),(1750,67103463518288104782012566),(1751,702645111263600673),(1752,140203236565199),(1753,127006948868228),(1754,14765301893),(1755,1044961022799741061),(1756,67103020796430335752716433),(1757,9445746396615486472337),(1758,15504023716),(1759,7707872789508370827106144845013057),(1760,17181450423),(1761,1044958823239417992),(1762,127557309071495),(1763,63145470000283397004500115044350296093),(1764,31133308234798268361678855),(1765,68916667739741308687400985),(1768,15101075625),(1769,14130777965446639697951),(1770,140204712984791),(1771,37781330218940160975044630),(1772,76775866388575340004491462),(1773,140202162528440),(1774,8523413684433464918150),(1775,56825896815999337094086801),(1776,138553834700948),(1778,135255031292088),(1782,14094114949),(1785,37781330218939061262123040),(1786,93394131737687874263891990),(1787,14093884496544365289527),(1789,131406069620886),(1790,1108009218089869462),(1791,11363757328497979400217),(1792,6490532021997884431945185305468934),(1793,8449613206687204286623),(1794,1143998427991883804),(1795,120410617389204),(1796,15369273492),(1798,19647332235249081842376729),(1799,138555042865377),(1800,38388006873149805678551069),(1801,810733705035423879),(1802,10330847735215691055112),(1804,14093884489946423107615),(1805,9335097462319295946960),(1806,55616491349509744580001820),(1807,968375087236694163),(1809,9076816019291618295955)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2728004,get4 s2728004 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2728004 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf9406384ad161d 0x378445f823b0c4e 0x38c49a89c9118a 0x24120d5c8cb01be) (w 0x6ac04c41b5821a 0x1fac41289bf10d2 0x1ac43bf872f0ece 0x1c4c465870d119a)) (q (w 0x22ec0b48117110e 0x3cc03e885102ee 0x2fb435d800a8133 0x32e210ec32d0336) (w 0x8743c2800b021a 0x2e9c2f585091672 0x246a10ec9350d26 0x1ebc24a410d821a))) (q (q (w 0x32344b687710402 0x34e45a585cb0b92 0x1fac48889451042 0x13141f287e50fda) (w 0x14842ad898d0896 0x89e2ca86b10a3e 0x14743f3844b07c9 0xcb4481819b0f8e)) (q (w 0x12ec18c868b0126 0x17ac462822701be 0x22fc11d83b9126a 0x232c4438693174e) (w 0x22cc2ca807d10a2 0xc920cdc8cd043a 0x34e4320816100b2 0xf942f881ab0b92)))) (q (q (q (w 0x1ed43ec882f018e 0x1d1c3b487e711e6 0x1f3c3e388eb0f9a 0x1a2428080930a5a) (w 0x87445985950336 0x22fc312823b0bce 0x1ac43498ba70d56 0x1f442888871196)) (q (w 0x24e4668935118a 0x11545c785850485 0x99445f8635174e 0x233419a8093113e) (w 0x1c4c04c88871196 0x45c49a88c50e1a 0x21440bb88bb02d2 0x22ca0b0c0f300fa))) (q (q (w 0xc6443d889f0292 0x26d43a88c2114aa 0x3a40fb83cd0ace 0x58443441498d62) (w 0x214408b80990292 0x232c38688cd1176 0x1f40bb81690e26 0x8d4355409981e6)) (q (w 0x30841d784450606 0x2a5a08bc63b0712 0x2f6447b85530796 0x5262ca86b113e2) (w 0x20fc03a830f1a19 0x156c4c681490402 0x19ec6f0851f117e 0x25e449a88c51392))))) (q (q (q (q (w 0xfbc201811701be 0x168c091887b1366 0xe2438988cb0b2a 0x22ca08bc70d119a) (w 0x227c08b814994da 0x1aaa08bc63b0712 0x58631d83890d26 0x338c67286051189)) (q (w 0x24cc53688b3060a 0x5220cdc91111d6 0x45c3bc819b0b2a 0x1c344668161113e) (w 0x18ec1c487131196 0x159c52a8148822f 0x45c43481f7079a 0x232c04c83890c76))) (q (q (w 0x5a43868713119a 0x1f442881771176 0x9843c5409981e6 0x45e1338a1881e7) (w 0xc6c11d86270021 0xe466b401184c2 0x7ac0ae41498636 0x250c33589fe82c3)) (q (w 0x23c45d41698b2a 0x23c42841779ba2 0x1d1470a8bb2811f 0x16c520878d123a) (w 0x231433d867d080e 0x1aa4494887b107e 0x8641168cdd14a6 0x221c04788bb0e2a)))) (q (q (q (w 0x2640f0812302ee 0x23e1c0807d10a2 0x22cc38780f11175 0xe0403e8851011e) (w 0x23c027889e811f 0x4743a289d4809f 0x24c43d883f0f02 0x2b7c4348d450442)) (q (w 0x221c46588cd0b2a 0x10ac4bc862d19f2 0x1f4428809903c2 0x1a4c1bc804f1126) (w 0x23c6f288ba811f 0x2a22047c69306f2 0x25546ff409386f2 0x874466886901e3))) (q (q (w 0x8ec04988bb1bb6 0x22fc31688cb110e 0x22cc4bc837919b6 0x21441bc8693011e) (w 0x23e027889300fa 0x21ea049c3890995 0x16542d18adf1a8a 0x1c3438988cd1196)) (q (w 0x22cc49e81e10856 0x37441c488bb0126 0x1b7c10a88ba8127 0x21443898159118a) (w 0x12fc2fc41779126 0x11545c786790486 0x4445f8635174e 0x24d44d488c5119a)))))) (q (q (q (q (q (w 0x24c443842b02ee 0x13c449808f113e 0x5de04c807d10a2 0x24c44382250295) (w 0x9840ac88c48297 0x23b420583591196 0x2f9c39f873d1326 0x214409188930636)) (q (w 0x1cf459981668337 0x21ec41f85970dfe 0x66c4348d450442 0x5dc221814b1176) (w 0x24c44381e10856 0x13c449808f113e 0x52e04c807d10a2 0x1a4466d84431341))) (q (q (w 0x3ce18d80f282cf 0x18bc35584431811 0x4446641778d22 0x22fc0bb88c50422) (w 0x221c0a588b302ce 0x224c047889f0126 0x1f404c8851009e 0x310c25040118856)) (q (w 0x23e2d58570809f 0x24e06f8c8712fd 0x1b0c2dc818b12f5 0x2c243e488d88133) (w 0x273c65c800a8297 0x12820b3c13b0262 0x15dc4b141778332 0x6ae5f28a768317)))) (q (q (q (w 0x224a0f5c5470941 0x2ce400542118492 0x8764c68bec842b 0x2f5447482218016) (w 0x1e5a112c509151e 0x2c1978c510a22 0x4f454f8c6f0fe2 0x8ae34f8ca8844f)) (q (w 0xd92116c57b0d75 0x2c3211ac041007e 0x1a7c0a18a8f1bfa 0x92600e800a846f) (w 0x33ea12fc4a70ad5 0x20a45da42658ac6 0x18a46de8455068a 0x35440c3428f9012))) (q (q (w 0x278c250418787fe 0x118425f8bb4853f 0x18a42f48db713e6 0x2c6d98bbe856f) (w 0x1bcc34782b70f0a 0x1c5c31485e906ba 0xaee21585c71822 0x1f6a15ec65118f1)) (q (w 0x2a180c5cb1a9e 0x1b5c36d87851b6e 0x284c33382a918f2 0x32fc56a82750a12) (w 0x1a3c2f48629049e 0xaec44a88b28607 0x37541814307849e 0x17a41ae8c6d060e))))) (q (q (q (q (w 0xaee44f82bb0c52 0x2c9c197851117bd 0x9d631485e904ea 0x22aa181c5bd1b59) (w 0xde440442bb8576 0x94a15dc2bb113e 0x2ed46c082cb0056 0xaa415e402b849e)) (q (w 0x128437a8279152a 0xd8c41384790a66 0x1a3c608880906be 0xeb412786290bd2) (w 0x1a3c47f845f1012 0x9e601586290bd2 0xc1e2f486291575 0xaa44d286f31529))) (q (q (w 0x17a42fd8c7904ea 0x9d6608824f0c52 0xaf46ec82a91529 0x12f445d87111ada) (w 0xc1c6088dfb04ea 0x17a4347802b04f2 0x227c15d824f0c52 0x17a465689ec8057)) (q (w 0xb2c129801f0c52 0x9d66c0824f176a 0x9e644a87111161 0x304413c845504e9) (w 0x9d6127862918da 0x9d2183c5a90d29 0xae44f82bb0056 0x9d6363854917bd)))) (q (q (q (w 0xae44f8cbf0055 0x1e2215dc755113d 0x1a146c2430b8a0a 0x11e42d68a8b0a6e) (w 0xc961e28772861f 0x30fc28485d30a39 0x13a196cc091616 0xbc427e82170332)) (q (w 0x37c19f89930f36 0x37fa027c9510a3e 0x281c43488250e5e 0x85e1e0855b0af6) (w 0x124c3cd84fd05e1 0x14946ff801d1326 0x2c65a845710d2 0x13c342850d0a0e))) (q (q (w 0x22cc55e887b042e 0x35b442888cd065a 0x22ac1e0862f0df6 0x264c4a7404f83ca) (w 0x222c43d42178476 0x8ec027432d907e 0x85c2ad8a66809f 0x82c02788ca8677)) (q (w 0x13e45f8893110e 0x13c1a3c3771269 0x13e44f82bb0056 0x371a1afc421154d) (w 0x4445543658fc6 0x151c27184a086e3 0x11cc58587911946 0x25321c8c50917c2))))))) (q (q (q (q (q (q (w 0xe46284839111fe 0x21ec50d8d330015 0x1e6c39f82f11976 0x1a1428343939156) (w 0x37c35d851f0016 0x264c533833f0ab6 0x8ec59488690726 0xe4e45583c1110e)) (q (w 0x56c21a895b0f81 0x340c19f828b0ce6 0x8ec18f89930676 0x56e02c83c10406) (w 0x26d4699871910d1 0x341435a831d10f6 0x10d463982fb166e 0x1c7441f815b0f36))) (q (q (w 0x16402b805b0e46 0x8ec18f86010726 0x221c45582030782 0x17442ad8a7080af) (w 0x11bc27484f90942 0x123c249883f0fb6 0x1804029805b02b6 0x26320adc2030c5e)) (q (w 0x4345f6868517de 0x115c0ad8b2910d2 0x18bc604871700ae 0x22ac46588bb110e) (w 0x21441c888b302b2 0x224c49a837d06f2 0xaec01588bf068e 0x25fa015c04f113e)))) (q (q (q (w 0x5ec449404f8b0e 0x56e342894c80af 0xa2e039820f1b2d 0x217215dc3d3037d) (w 0x2c4c24843479926 0x209c6ee82ef0082 0xe462f4802b06a2 0xe4e22784b71a8d)) (q (w 0xe9a1d6c011071d 0x18400543a78656 0x4441c743b980d6 0x22421e2cccf0a4a) (w 0xe2462743cf8b1e 0xf6633486d087a3 0x11721edcc1b0e0d 0x152201c4a1131a))) (q (q (w 0x1e6419b84350562 0x1e3447689930e8a 0x3ac07182030f0e 0xc2436840558782) (w 0x23ac297877316fa 0x1cf4158859311e6 0x28cc48388e30e7e 0x1d7c018803b02c6)) (q (w 0xfdc1f8805506b2 0x80c09183c11362 0x232c07580e30636 0x180401582831156) (w 0x1560ab833502b2 0x1a3c32e85c507b5 0x128c51884a08563 0x163c49087b310d6))))) (q (q (q (q (w 0xec4708bdd0b26 0xa9c158875d04d2 0xa0c300887d1a82 0xcd40ac82030c62) (w 0x23ac39f899302ae 0xfbc18d83590fc2 0x23b466983f107ee 0xac0918be90e7a)) (q (w 0xec1e08c208077 0x1d144c9879f07ae 0x48c02a8be90e7e 0x22ac10188cd0056) (w 0x1564fa88928077 0x152134c3f11b0d 0x124202ac0110076 0xe3442842b1896a))) (q (q (w 0x4ac00b872287af 0xcdc19c8d671a82 0x1cbc4fe835913f2 0x24d200bc31b0f1e) (w 0xfe4605412b87ae 0x1bc43e48c4c87af 0x14d429d858d022a 0xc5c32983db87f6)) (q (w 0x1016015868f08e6 0x214445d838b1bc9 0x2a541c8438b8d1e 0xac1a8868f032e) (w 0x22aa0cbc6290bd2 0x102601588cd07f6 0x21ea207c65d17e5 0x320c25044178b6e)))) (q (q (q (w 0x105c43d8213086f 0xc1c20788ab07f2 0x22ec1f7802b0e16 0xc1e1c588510812) (w 0x190a142c31b0509 0x1ff415282f913f6 0x12c426987b3125a 0x1b3c4ab86ed0a82)) (q (w 0xefc6ba8aac85f3 0x2b042164409875e 0x2b02114c1e10452 0x10242f289fb09f6) (w 0x15e440644098afa 0x102645f831b0812 0x78410f86150c1d 0x221c45f823b0812))) (q (q (w 0x1c446198c110636 0x22ca204c02b0d1e 0x17842d784171536 0x264c476879b0452) (w 0x1c2c45f8a510ef2 0xbe4503440f8056 0x1ac414288251062 0x188a17cc3c10636)) (q (w 0x320c5bf865d09ae 0x2acc45944178bc6 0x96c20b85af0b6e 0x1e6c11489fd06ae) (w 0x29443bc899311da 0xd44347840f117e 0x233438583c10636 0x4ac20488cb05f2)))))) (q (q (q (q (q (w 0x22ec300802b060e 0x23343858c1110a2 0x232c015860105f2 0x214418388bb0812) (w 0x8a609588870256 0x24d217cc91f072d 0x8a4183c893070e 0x8a61c588ab10a2)) (q (w 0x1cbc1468939076d 0xa3611d831b0f1e 0x200a0d5c1ab1125 0x17a4347862f139a) (w 0x36c41dbc4550717 0xbe409883968813 0xbe62858e068263 0x17a1cbc46f1b51))) (q (q (w 0xb1415f405f841e 0x273406182e7057f 0x1a3c2f4862900e6 0xb161b8842b0256) (w 0x249400580f702e1 0x18bc3e5807308ae 0x83c02f82c5041e 0xb3c164405f90a2)) (q (w 0x18a42f4868f139a 0x17c45f812b058b 0x360202fc8510d96 0x264455f42c994de) (w 0x16f437c81de859f 0x307c25088cd031a 0x1de45da891108a2 0x94c09683370596)))) (q (q (q (w 0x36f4237800b0466 0xf041678b69014e 0x30244e688930636 0x4ac01583510d1e) (w 0x18a42f4885106e2 0x1baa0c6c2291786 0x145b4846f08b2 0x1a3c2f48629031a)) (q (w 0x2144095802b06a2 0xeda02fc05f117e 0x17c45f8bc309b6 0x214436582290256) (w 0x2dbc10d8aca80bf 0x1a3c4c88477104e 0x1a9a0c6c6290bd2 0x1e843c784351536))) (q (q (w 0x183c1fc887a83bf 0x353431e85fb0466 0x156c63d81df104a 0x11fc241852b017a) (w 0x6346ee800b0152 0x114422c82bd057e 0x1bcc18d83c10716 0x3b44498db10dee)) (q (w 0x24d416289cd0e2e 0xac1a8868f1812 0x1b2c21585c70256 0x18a42f4885106e2) (w 0xc1a054c2291786 0xfe40f981291bae 0xac02f80a910ee 0x22cc42883710452))))) (q (q (q (q (w 0x2a63588d9a80bf 0x2f618d823b1be5 0x17ca0c6c9f716f9 0x18fc33482890f52) (w 0x25245a78d41001a 0x2c6a686d103fa 0x156c434835706b2 0x263408a8133025a)) (q (w 0xc6c1cb89d11276 0x1fac3bc88ed0476 0x83c39788250efe 0x264c3cd89c5107e) (w 0x2e2096c3c114a2 0x25243a782f700f6 0x21a404b81fd0ace 0x37c0b68103139e))) (q (q (w 0x233411d831b025a 0x22cc3bc8911183e 0x1e6c4e2883f041e 0xac02f8a511326) (w 0xf04114812b110e 0xdc449a83871126 0x7cc6eb405f90a2 0xd4443d8ab307f2)) (q (w 0xdc4114805f060e 0x17e01588b310a2 0x30243428aef0e2d 0xd44347898f08e6) (w 0x8a42e3812b0056 0x17c36583710856 0x45468a407b90f6 0x263a04bc53b062e)))) (q (q (q (w 0x4b6015835102b6 0x1c5c37b82b70261 0x10ac2e38bc31822 0x214411483710d96) (w 0x2f4183405f80be 0x2144443805f117e 0x4ac03d83f903e6 0x17e1b882290056)) (q (w 0xac1a88c53117d 0x24dc204407b8256 0x302205ec6290256 0x17c03d80bd1186) (w 0x9d4250407b8dd2 0x358415786210652 0x197c1c78c9d07aa 0x36c435e8709133e))) (q (q (w 0x214c2f486291786 0xac1a8807b109a 0xdc421582290256 0x6a438b407b80be) (w 0x30441c884df0942 0x171c09585e91786 0x18bc1b8842b0452 0x27b203dc07b117e)) (q (w 0x273424e8455163e 0x1ec428812b0d1e 0x1ee45f86290bd2 0x355a05ec7090e59) (w 0x2b041d786810436 0xd42c38c290206 0x33b44d588690c8a 0x4ac11488870476)))))))) (q (q (q (q (q (q (q (w 0x1c2446683fb0bda 0xac18d83711812 0x18bc42889cd1126 0x4b203dc07b0d1e) (w 0x214403d88b302ce 0x17e02f88cb0256 0x1ee04e842503b5 0x4ae12283d31bbd)) (q (w 0x1ee07c818500f6 0x1b0c0c48b010255 0x18bc1c88c948257 0xc3c64784a08263) (w 0xd44347898f151a 0x2b1a099c62f0056 0x1d1c0ae815b8246 0xc5c32989331062))) (q (q (w 0x66402980410ade 0x11dc5b384a10922 0x35fc28f800b01be 0x16342e985d50bae) (w 0x29aa0b3c91d12a2 0x56c45583fb117a 0x10424884fd0ade 0xab4333831704b6)) (q (w 0x5b623b8009031e 0x11c24885db0749 0x11dc025804104ee 0x21a41e382f0808f) (w 0x22ac6fb88310f42 0x22aa025c6b109fa 0x1ac439e89111bee 0x57409188b28313)))) (q (q (q (w 0x7840298189031f 0x194c02585df0922 0x43c0b68047062e 0x19fc28f855901be) (w 0x11dc2508dd90ada 0x4cc0b3895106a2 0x232c6b688cd13ea 0x1a3c35583810416)) (q (w 0x17c449862f1812 0x2dfc6bf40478056 0x24744a880470016 0x28413d40479126) (w 0x4a025c31709ce 0x22ac3588869078e 0x15ec02586530143 0x2c03c8d7f0ba6))) (q (q (w 0x17c0ab802b06a2 0x1aac1c08c0913ea 0x233410588cb0d1e 0x18bc27884911ada) (w 0x15ec050404b88de 0x7840c740798ca6 0x1e428f85df01be 0xc5c32984e30312)) (q (w 0x1244029804b0082 0x247402384f108de 0x1a3c355838100be 0x35b4466820b1196) (w 0x27d4099802b0c5e 0x2bc43de40479126 0x1a14317868f059e 0x11bc250404b8a1a))))) (q (q (q (q (w 0xb3c0258ddd0aee 0x11c342850b1902 0x27d401583510d1e 0x21ea023c62f1126) (w 0x77445d88b311ca 0x14c37c86f7014e 0x1c5c1188493143e 0x12842c187ff096e)) (q (w 0x54c231846f0806 0xac1a8800b1bba 0x30244fa805f02ae 0x1a3c31786ab0702) (w 0x1434284850b0d0a 0x123a025c5150a2e 0x271a03cc4771322 0x229c43183c703ea))) (q (q (w 0x1e402540a19196 0x1a3c31786850a2a 0x1e64de85208097 0x2bc0608ac11071) (w 0x1f6421985d105ee 0x74c44b8aeb0f32 0x233438383ef039a 0x17c015868f19d6)) (q (w 0x18bc4fa8dcb022a 0xd4402f815702a2 0x17c52188ab0056 0x1a3c31786ab0702) (w 0x15343088c7d1176 0x388c2ba85470a96 0x120c005832b0942 0x1e4227845508fe)))) (q (q (q (w 0x118c237847308ee 0x12c48e855b0d1e 0x2ff4159898880f3 0x29ac6c582d31c32) (w 0x1e3c12d827b1062 0x138c04b88cd062e 0x12841fc84c511d2 0x5042c6854710de)) (q (w 0x80c0968b0b022a 0x18040bd8883110a 0x27d402f802b06a2 0x1a3c31786ab0702) (w 0x2dec22a844f0012 0x29e1fd8168812f 0x17145808aa9062d 0xf1c43440af8cba))) (q (q (w 0x1ec20b3c8cb0267 0x164c44b8741170a 0x282c3cc879d19ce 0x48c06281670862) (w 0x2cdc21a41698406 0x1b44517416d910e 0x5b43d6846b0a5e 0x1e7c3f185cb0b26)) (q (w 0x1d143a388f311d6 0x45c2873f0e7a 0x48c10180a70c02 0xd92000c02b00be) (w 0x1cfc3a3859311e6 0x47c4478869159e 0x48c10180a7145e 0x5b4391802b00be)))))) (q (q (q (q (q (w 0x174208fc05f0406 0x1d044a28163166a 0x221a0b6c79d0f3e 0xac1f88001023e) (w 0x15d40b4816d02ce 0x1c2405784a10a7e 0x180410180a7119a 0x3142ad862f1812)) (q (w 0x377433f8b7b089e 0x54409189f50012 0xac1a8805f02ae 0xe0445540018a4e) (w 0x29e347862f0d56 0x61443840018002 0x2be10181ef1486 0x2b12062c3050e55))) (q (q (w 0x6b413d83a70552 0x1c2432e87c3062e 0x128405780c5119a 0x25c00087250aaa) (w 0x2dec07e844f1176 0x17c01583510012 0x1aac1c08c0913ea 0x12c2ad868f0c5e)) (q (w 0x296c3f1400180f2 0x13a426c85d10e0e 0xc5c12d80410922 0x25e5f7865d0cfe) (w 0x12441ad84e91261 0x1c1c12d804107de 0x24c41ac40af862e 0x1bd4167831909d2)))) (q (q (q (w 0x21ea08fc25b0c26 0x58c0298b6f1a6a 0x21ea0b3c7e30e8e 0x1244118803d03ae) (w 0x59c2e884e916ce 0x2bc08f88ab1202 0x15d42a3854b0a9a 0x25c0ab8b450942)) (q (w 0x17c09180c5119a 0xac3178c090ab6 0x18427f40af8d1e 0x47e245848f096e) (w 0x2fa44438e0110d1 0x13a42e887e30e8e 0x15d401f84911156 0x113c28d84a1015e))) (q (q (w 0x2c0178097023e 0x48c062816d119a 0xe044fa805f0056 0x12c48e855b0d56) (w 0x4317868f00f2 0x133204bc893008e 0xa3c0bd888516da 0x27d402f87090016)) (q (w 0x2474347862f1812 0xc5c1588bfa815f 0x2c2c5b6803f0a8e 0x5ec442800b025a) (w 0x27d402f80af0262 0x316317868f123a 0x20ec25084f316cd 0x2c08782f90b0a))))) (q (q (q (q (w 0x25c1018a430402 0x1aac1c0805f018a 0x12c48e868f0c5e 0x224c023800100f2) (w 0xf12000c0471176 0xbe4250404b88ae 0x20ec27987bc80f3 0x290c100810f15d2)) (q (w 0x1aac1c0805f0406 0x28ba04bc68f0c5e 0x1f8c2e888690ace 0x2fa439e8747060a) (w 0xac09180df021e 0x12d430c40c580be 0x147c29286850a16 0x17c062817a823f))) (q (q (w 0x17443848b9c818b 0x1d1c18287e3119a 0x17c015875b0e7a 0x20c43ac819e8263) (w 0x1e6437885cd11a2 0x220451c865309aa 0x16344378317119a 0x51c5b680af022a)) (q (w 0x2214284812d1616 0x36f406288590262 0x47c06f8345021e 0xac1a884e9014e) (w 0x35fc3558c0913ea 0x29e317868f012e 0x241c42b83c710f9 0x1be43f08ac103ba)))) (q (q (q (w 0x233439e87090dee 0x5ec0918cf702ba 0x27d402f802b110e 0xc5c11888ab0ca6) (w 0xf402080df021e 0x12443de8053007e 0x55c0538c5716ce 0x1aac1c08c0900be)) (q (w 0x22ec04b868f0c5e 0xe040258d7f0016 0x27d4347862f0d56 0x12c6d9802b06a2) (w 0xe0402380011afe 0xd44347862f0d56 0x644989f50056 0x326a023c2d115a5))) (q (q (w 0x12e57e81111b6a 0x8ba04bc1f510d1 0x178c273809b0146 0x2ec16180908147) (w 0x28401540918182 0x88c6dd40a180be 0x2be08d8cb2814f 0x31631485e90591)) (q (w 0x31d208fc7c91bed 0x157c5eb412d8ad2 0xfec50641318b1e 0x218445281678d62) (w 0x7ac3714169916a 0x5b635e87090c42 0x9ea0bdc3bf1c19 0x198441382951b1e))))))) (q (q (q (q (q (q (w 0xcd4015835109be 0x18bc18b41898002 0x1bc45b6847b0ca6 0x2b345f0858d0016) (w 0x22cc466868f0a12 0xfec4eb878f1062 0xac18d8709119a 0x55c000833502b2)) (q (w 0x5662c38d2300be 0x28743548631071d 0x55c01583510d1e 0x63e000833500be) (w 0x5660c781591155 0x9620ccc3b11421 0x124418b8b1305d2 0xe3c005806708ee))) (q (q (w 0x96c317893517da 0x55c015835102b2 0x348c000833500be 0x193c0c787090b0e) (w 0x5ec43441598bda 0x63c38488cd07f6 0x17c00081590022 0x56600888ab0056)) (q (w 0x2f1c005869b0f89 0xe3c6798cc90496 0x17a431488091426 0x1c4413c88b90a12) (w 0x55c0158351031e 0x193c000833500be 0x62458184a0831f 0x17a46de84550352)))) (q (q (q (w 0xe3c51f88090c52 0x193c45f88091786 0x55c0158351031e 0x564000833500be) (w 0x56422a863682b3 0x3044386838f0bd2 0x419a802b06a2 0x62602f81571012)) (q (w 0x6242288cad1769 0xd44386838f0536 0xcd402f81570056 0x3044404862f0002) (w 0x12e453a82528313 0xaf463c8451018a 0x1c5c1e881970552 0x56400083350312))) (q (q (w 0x31660885e90c5e 0x23820c4c331053d 0x5a452181230b2a 0x21d442d83c882d3) (w 0xac46588b1114e 0x564000833500be 0x218442d8352831f 0xec45a88a510e6)) (q (w 0x2c40eb815b031e 0xbe41f482d10166 0x2dbc06d80d101ae 0x1c3437a8b790922) (w 0xa6414b826d0dd2 0x2da437b825b052a 0xd44208861f1bb2 0xac000831b066a))))) (q (q (q (q (w 0x1a3c355815900be 0x144c0048c090c5e 0x22cc02a88ba8163 0xe3c38b86e90167) (w 0x419a815706a2 0x1aac0ac805f0056 0x2c423980110d1e 0x18bc06281590c9a)) (q (w 0x128434781891812 0x142c4e18be08163 0x2dc0ec818e818b 0x22cc14e86e900aa) (w 0x17c30b871709fe 0x284466405582b2 0x9c02a8a1f06ba 0xe8c086855b0a8e))) (q (q (w 0x147429080db0666 0x115c06284930a16 0x54c005806f0942 0x30240ac847308ee) (w 0xd44008838f0162 0x1aac00083350056 0x17c0ab862f0d1e 0xa64661800a804f)) (q (w 0xe3c013861f04e6 0xac1a880b10022 0x419a805f02ae 0x9e317868f0d56) (w 0xf4426d82cf16d1 0x2fbc23787170822 0xd443478c09004e 0x9e31781590056)))) (q (q (q (w 0x1e3c5b6883116ad 0x2c2420380cd0016 0x233443e897f17c2 0xac5bc85bb0a8e) (w 0x16340ac800100be 0xeb202ac68f0a6a 0x136418b84910532 0x15425080a189c6)) (q (w 0x419a815706a2 0x18bc355805f0056 0x1a3c2398535129a 0x55c1a880a080ab) (w 0x17c0158001066a 0x11cc29a862f0d56 0x4443840a18d1e 0x3340058b6d080a))) (q (q (w 0x23344bf8be10296 0x12845bc85bb0a8e 0x14d42c680550142 0x43478473129a) (w 0x1a14317805f0056 0xee01d88b280ab 0x1ba438680b3071d 0x1a3c355802b06a2)) (q (w 0x55c02a8c090c5e 0x9c000833500be 0x9c0088716804f 0x17a013cc0902b2) (w 0xe3c35540558166 0x2f1c25b8bc48163 0xa6460740b3889e 0x1ba401d40b78c66)))))) (q (q (q (q (q (w 0x17c00080b70e2e 0x24d4008802702b2 0x5a402a403b9812 0x37c1c9858508c6) (w 0x113c0598b450a3a 0x9c0ac805f0056 0x9e01d86850022 0xee358811f1899)) (q (w 0x2c2013c0271175 0x55c01583510d1e 0x18bc000833500be 0x2a013c011004e) (w 0x1aec06f851f1956 0x21a41f6857b196a 0xf041fd817b1166 0x35b41c788cd1156))) (q (q (w 0x55c0158351126a 0x232c317833500be 0x60008159004e 0x2cc28480a10941) (w 0x440008027151a 0x9e26784c28003 0x1cbc3f588250319 0xae1e083370efe)) (q (w 0x1b3a02ac0a71af1 0x35b202fc3cb0572 0xe1444940a18c76 0x2c6658889e814f) (w 0x19ec20940b38c76 0xce205bc38512f2 0xc6c0778a070342 0x2dc42840c5878e)))) (q (q (q (w 0x224c4ac85d31862 0x1e8439788f3018a 0x255c1e388311056 0x22ac466886907f6) (w 0x16340508dd10166 0x1d462a40b79196 0x16ac41f84a109fa 0xbdc0f081ff0b6a)) (q (w 0x30d4217843110f6 0x33542ea8c46818b 0x331c1c68d7d043e 0x2582068c63b10a2) (w 0x224c1c28979021e 0x1e8406283af0782 0x16341fd89571062 0x233431d80d10162))) (q (q (w 0x232c05080111156 0x2bec40a40b1816e 0x15e4062cbcd016f 0x18ec35286770cf6) (w 0xe0a058c0b10e22 0x23e2068c4130bb2 0xe340318213139e 0x2a6c068889280c7)) (q (w 0x21ec55088310f1e 0x227c33d88b300c6 0x18ec636877b14da 0xe346a488cb1afa) (w 0x23346e888ab10a2 0x28446640638142 0x346388839a8143 0x35e566856d1619))))) (q (q (q (q (w 0x36e1c280fd1039 0x43628881410a71 0x35a08fc3fb1bad 0x35e28485f712a2) (w 0xfec6ce817b10c1 0x36fc412878f0166 0x1284278857b01ae 0x22ac44985770ada)) (q (w 0x374405080b100c6 0xa0418982a08167 0x120c1f582c70122 0x2c2908be501b6) (w 0x2cc1c28ae3137a 0x71c6e8863b0002 0x11c4278857b0d96 0x15dc2b684a109c2))) (q (q (w 0x2ce4e3889e8123 0x256444988ab0782 0x71c04881e10bb2 0x2462ad8dd10142) (w 0x1e3c44f8d9d1165 0x22ac1e08a07104a 0x5060fa8d5281b7 0xebc44f88ab138e)) (q (w 0x36c449838512ea 0x277403a80670016 0x156c0e3863b0922 0x14546c4800a81b7) (w 0x36c23880910a1a 0x15dc2b684a109e2 0x2840318dd10af6 0x246058863b01ae)))) (q (q (q (w 0x36e18d83fb1421 0xf040a0814b913e 0x224c28f88ab01be 0x19c0058d7f0a1a) (w 0x370a03ac06f00ea 0x271a0a9c45519ea 0x48c6948d87025a 0x195c4598869117e)) (q (w 0x37dc46b879b11e6 0xfec21887991222 0x502096c8c50d62 0x4b20acc1e11a12) (w 0x444f81590266 0x71c03a81531156 0x1d66e8863b01ae 0x4b631d838515f1))) (q (q (w 0x264c4798c8b1a01 0xec3c380e31982 0x22cc0918d9d07da 0xc6c1fd83c10d62) (w 0x4b444988ab113e 0x32d435d800b005e 0x3744000809100ea 0x35c0e380a100c6)) (q (w 0x3664250402f8162 0x1c442bc80d11332 0xbe058802f1196 0x2fda031c3f10e41) (w 0x237c4e68d71000a 0x18d400085210cf6 0x2fb2002cc6308aa 0x35a40df40758b0e))))))))) (q (q (q (q (q (q (q (q (w 0x30c04e809f0582 0x8240148021004a 0x33c28f40218106 0x11b2012c6bf0ae6) (w 0x291a014c6910a12 0x16a424f4091893a 0x24204fc0010d1a 0x129444940918ae6)) (q (w 0x2c62e28db88143 0xb5a068c6810a41 0x11545e840d7956e 0x4ce6778892825b) (w 0x30620acc10f1125 0x28f4449415b8e16 0x5ee1be8b9a82d3 0x626359855d13e1))) (q (q (w 0x63631f84ed11e9 0x2842087c10f0575 0xefc50681fd0cda 0x65e1ef8892831f) (w 0x224a0cfc24d1125 0x1f7444941a18696 0x7361a48892838f 0x224a0e9c3771125)) (q (w 0xd3c44941df869a 0x7be48a889283d7 0x44a100c8d51125 0x42c4494113866a) (w 0x3e607c88928217 0x224a07ac0f51125 0x41444940fd81fa 0x82e1a18892820b)))) (q (q (q (w 0x224a088c1111125 0xdd4449420f86e6 0x8c619388928453 0x224a125c33507cd) (w 0x944449424d8652 0x96619a838e84a3 0x95a129c33504a5 0xcd41f44257866a)) (q (w 0x9b61a0889284b7 0x224a139c4131125 0xf4c44942759476 0x9e64f5889284ef) (w 0x224a13dc93f1125 0x29a44494281946e 0xa3e39388928513 0x224a14acab91125))) (q (q (w 0x2bb44494297956a 0xa6e3eb88928533 0x224a14ec91d1125 0x26f4449429f8eca) (w 0x5560aa88928543 0x224a157cb611125 0x2c8c44942b19722 0xade59788928567)) (q (w 0x224a15ccc3b1125 0x328444942bb97a6 0xafe63e8892857b 0x224a143c2871125) (w 0x28ac44942c198be 0xb1665b88928587 0x224a163c3351989 0x34c444942c99a22))))) (q (q (q (q (w 0xb466978892859f 0x224a169cd651125 0x356c4494245848a 0xb9e69f889285af) (w 0x224a178c9611125 0x25cc44941018202 0xc1633a889285ef 0x224a183c3350739)) (q (w 0xea4449427184e2 0xc4e2578892861f 0x224a18bc3351b4d 0x424449432787c6) (w 0xca66bf88928213 0x224a195c9a71125 0x25d4449433196f6 0xcde44688928667))) (q (q (w 0x224a19cc4291125 0x358c44943418742 0xd1619a8e128687 0x224a127c24f1125) (w 0x2b6c44943499936 0x66e19a819a8697 0x224a1a6c9c11125 0xe9c449434f8e02)) (q (w 0x41e083889286a7 0x224a03dc07b1125 0x12c449412b8256 0xd5e39d88928097) (w 0x224a096c3350259 0x43c449415b82b6 0xcd640b88ca821f 0x62c19a86cb1bc1)))) (q (q (q (w 0x374028800a86b3 0x13940c884570912 0x1a0c36280d109be 0x9f45e587030d02) (w 0xbc00084150872 0x178c34686a50d52 0x16cc6cc857b09e2 0x1c2c0c5809f0942)) (q (w 0x1b14126868a80a3 0x26c3318c2481bb 0x64415f800b0146 0x1454240848901ba) (w 0x36642bd822f08ae 0x28e2d984f10bc6 0x23ec26f8c691661 0x28c290833101bb))) (q (q (w 0x5440288259045e 0x1a94354802f0002 0x13c42f180290d1a 0x12842d98d990af6) (w 0x146385818b013e 0x227c41f8b3f1681 0x14c44388bf118a 0x23ec32984df091a)) (q (w 0x189401780010a42 0x16cc278868d0d4a 0x1c2c0c5809f0942 0x119c11e860880a7) (w 0xa4436c8a350ec2 0x48c59f826100b6 0x22fc462889f107e 0x14c22588b3110e)))))) (q (q (q (q (q (w 0x1ba402882190fee 0x189401780010bd6 0xa4262868d0d4a 0x12842d984f10bc6) (w 0x1460c5870b013e 0x198c0468257008d 0x108c068870308ae 0xbc117831507ba)) (q (w 0x15ec27885e30d1a 0x27c25085b31b32 0x1c2c18981e50316 0xf945ff8dfe808f) (w 0x22fc46288690476 0x372029c44b110e 0x11c02985210a1a 0x1440f2831304b6))) (q (q (w 0x16cc2788d990af6 0x1c2c017809f0942 0x62c1ac864d0002 0xbe19a86cb10a2) (w 0x11e13b8a7b0489 0x642028c2d704e1 0x1a145fa40538a9a 0x124c02182a10682)) (q (w 0xc92046c3310916 0x1d04185409f876a 0x28e3cc879d11d6 0x28c62c8b4f1a25) (w 0x16540fe87b30f6e 0x23f2051c5650abe 0x1dbc447871d01ce 0xffc57083f51a26)))) (q (q (q (w 0x131c6908c59169e 0x28e2ca81fd0146 0x92206ec0e111f9 0x54c61c850d068a) (w 0x14244a84151979a 0x2f820c8c23702a7 0x2ce40f2c00b0a12 0x12820c8c1910a12)) (q (w 0x2f8418b8919019e 0x33e0a985090cee 0x143c0a68dfd1659 0x246455784a0829b) (w 0x1a440a6421988ea 0x5360a981910a12 0x12842d380cf18c1 0x2419480cd1232))) (q (q (w 0x16c40f240cf82a6 0x2a067c0cf029a 0x4ec10c414d8a1e 0x54c66780f70016) (w 0x3ec348814c81ef 0x142407b80cf17da 0x33e284851f02a6 0x15dc2b680290941)) (q (w 0x156c4e34029819e 0x19f40d040cf875e 0xc6c1df8c0a81ef 0x19b460e8d16829b) (w 0x620a9c3fb072a 0x40c5fa419187e2 0x86631a849283cb 0x8be63188df08aa))))) (q (q (q (q (w 0x4b211bc4b70b15 0x8bc64082370c6a 0x12e4328412d8a16 0x115468c8941048e) (w 0x1211bc22f0d0a 0x8dc284812d0206 0x8de26b84a0825b 0x8f61e685671035)) (q (w 0x8da123c55f115d 0x18e44a0848f0972 0x237c285868508aa 0x8da124c22f18c6) (w 0x18d4342848f0352 0x8bc46f8455025a 0x12096cc630a16 0x1424124812d12d6))) (q (q (w 0x320457b84a0800b 0x2f3422a8cf50aee 0x37b4631800b00ca 0x13cc57b412d800a) (w 0x268407683708353 0x15345d3816b03ae 0x33cc25082430a8e 0x121426b804d0092)) (q (w 0x37b4631800b17ea 0x2f3425b845503ca 0x18d42474049800a 0x318c00580650092) (w 0x86422a80051bda 0x1154631800b00ca 0x1832002c0051bda 0x1343b540499346)))) (q (q (q (w 0xf340748a4c81db 0x3ec62041d783ee 0x6a603081a883cb 0x48c130874302b9) (w 0xa1c07e800a8433 0x3840af40fd992e 0x316a070c7410f12 0xc3a0afc15f111e)) (q (w 0x67c0ef422f83a6 0x90e2c286c8846f 0x9261fc81290299 0x93656884010fa5) (w 0xd3205ec68d0179 0xf0406b42578d26 0x17bc37240d78992 0x92212dc6af0cd2))) (q (q (w 0xb1c371424983ce 0x61a13ec6bd0cca 0x2a0c3c9d30e46 0xb7413b82f70142) (w 0x6ee10781bb0462 0x6ec5dc810b0695 0x232c1018a728377 0xa4645588511176)) (q (w 0x8c434c82d706cd 0x3ac02c807e8543 0x1da4063818680ff 0x92a063c7a10e8e) (w 0xab40b684a10b12 0x1b845e48d1b0552 0x1a3435e80010f4e 0x4fc0a741878e12))))))) (q (q (q (q (q (q (w 0x92e0aa81690016 0x10c29d86890399 0x2a021c13b02ea 0xab65d78179003e) (w 0x2b7215fc6b113fd 0x159c36a42dd8206 0x9458642f7879a 0x9623a8509184e)) (q (w 0x9da0dec1bd1219 0x83c118836704d6 0xc3e0e98b8a8617 0xb3406084f500f1) (w 0xba42ab8ccc80f3 0x6e40c9880f0552 0x2405a84fb021e 0x128205ac1590af6))) (q (q (w 0xba42738ccd0d86 0x214043880f0622 0x56403c80b50176 0x116022804d007e) (w 0xce2026c2c30015 0x3d403cc6990452 0x10ac108800b025e 0x9fa05ac8510656)) (q (w 0x1a6416282cf153a 0x4bc02641938452 0x79c41b81930272 0x8a413d81e103f2) (w 0x26ba026c0b510a2 0x257c0bc8107820e 0x78402681938452 0x10470e41b990a2)))) (q (q (q (w 0x6e416282cf04fe 0x214411480b5009a 0xe62026c69903c2 0x108c0ee82c9013a) (w 0x50442b8d270b6e 0x1ba40f0823106a2 0x1340fa81ed0d32 0x8c4692887a816b)) (q (w 0x50602681ed016a 0x9bc0e380f90015 0xb241b5828f05ae 0x8c405a8141041e) (w 0x108c0b440b58d32 0x7b410180b510ea 0x1ac05c40b5809a 0x5145e7827f013a))) (q (q (w 0x8da05ccbb90106 0xd9a0a0c24504ee 0x1a6411880b903a6 0xc2c10040b98846) (w 0x2ee421180b9041e 0x1a64431883d10ea 0xc2c100800a8173 0x6e62118699041e)) (q (w 0x2fe421b86630281 0xc520a0c10b0b6e 0xabc05282f503a2 0x67c00f8251048a) (w 0x6720cfc10b03be 0xbd45428315035a 0x1bcc0cf8277014a 0x2242bd81be814b))))) (q (q (q (q (w 0x2946b5824504ee 0x2dc40a0842b0216 0x20fa044c1e10b6e 0x9b4229802d00d6) (w 0x12846b4808b037e 0x6e411883630112 0x4fc0058b710216 0x2e42db8699028a)) (q (w 0x80c0f681f5016a 0x108c0f0804d03fe 0xa6c0e8883e805b 0x2f0415d82ed03b6) (w 0x2c085802d06ce 0x108c0a2813f0372 0x2e434c82310b6e 0x80c0f681f5016a))) (q (q (w 0xb60f0804d03fe 0x311425085b31779 0x53c06a80d915ca 0x11602280070016) (w 0x56414f826b0541 0x8c42bd8045041e 0xb425981330856 0x7b40fa80b50172)) (q (w 0x1340ab81ff0406 0x1340fa886903c2 0x11604b8850805b 0x15ec08785231601) (w 0x4ac0418c770042 0x14641a185b7107e 0x10ac21182710462 0x2c022885103fe)))) (q (q (q (w 0x4d42118519027e 0x8601681e10462 0x84026c1ed10f5 0xab4080408990a2) (w 0x224114810306be 0x22601681e10462 0x106c13b88db03d5 0x7aa045c3610842)) (q (w 0xd7c13b81b70046 0x334028824f0462 0x11bc2bf84a08047 0x29638386c30756) (w 0x2b942b78d5d1085 0x2942d485b30942 0xabc0cb82770cbe 0x144045802306c6))) (q (q (w 0x224066812f01aa 0x1a640f0842b0462 0x8e010802d049e 0x1460fa81e71085) (w 0x146028861b1081 0x1440f081e70325 0x20da044c0210046 0xb9c00581f90586)) (q (w 0x4bc044805103c2 0x8c02882290c56 0xb4374823106a2 0x7b442540218042) (w 0x22ea011c9e710ea 0x14642880210406 0x144114835f053d 0x215a028c02d0462)))))) (q (q (q (q (q (w 0x218a044c1fd03e6 0x9ec044889903ce 0x84374835102ae 0x3634425408b80a2) (w 0x84028808b1b5e 0x61411b800a8043 0x76420682770686 0x108c28c82a30b6e)) (q (w 0x784010887b0462 0x114428802d03da 0x2c44c5804680a3 0x212c16982051066) (w 0x8c0f08303032a 0x2c0858242808f 0x2c404284a103de 0x11c0ff8203107a))) (q (q (w 0xa8c181824504ee 0x14401184230a32 0x840f08231008a 0x8403c8045805a) (w 0x3d400540218856 0x8a43158021020a 0x86118802d008a 0x2c0fc8069106d)) (q (w 0x1a441a402d90ae 0xb40f381f10016 0x5cc5d78179025e 0xb6114896b03c2) (w 0x8a4016896b12c9 0x8d41408d5e805b 0x7840b940458462 0xb40818229008f)))) (q (q (q (w 0x7840bc8229020e 0xb6114802d0206 0xb0c028cc7b0d81 0x4d409c812f0016) (w 0x1e6016822903c2 0x2fac41e81f910c5 0x7c07b82c50202 0x784082816f00d2)) (q (w 0x1a603c802d0452 0xd3c0228d1f0015 0x116114810302de 0x5ba045c69305a1) (w 0x20f411480a580e6 0x1a4022886303f2 0xb421581e100f2 0x116016887512d6))) (q (q (w 0x11402381fd12bd 0x292022c22900f2 0x7cc02888630206 0x1e402281c103ce) (w 0xb60f08229005a 0x80c41e404590a2 0x81442540479066 0xb94565405183fe)) (q (w 0x9dc042800b04ea 0x357c20c810b01f2 0x5a4045836b052a 0x840f082310d26) (w 0xb402880470046 0x7c5db836680d3 0x6840418d5f04ee 0x1a4c0858281039a))))) (q (q (q (q (w 0x14402380691772 0xb40f082310046 0x27427e801a803f 0x2ea00dc2e31772) (w 0x42c14b80830536 0x23c5dc8c770376 0x6c1b38d830cee 0x6e118841f013a)) (q (w 0x13400d8231053d 0xb442881e1003e 0x6c3d580448037 0x840ac808a8037) (w 0xb442880970036 0x9429a401b83a6 0x43d3401f8a12 0x8e1048b188043))) (q (q (w 0x1542012c69302f5 0x88c02a402d81a6 0x11e2de8b70808b 0x1ab4026c38d110d) (w 0x15631d888680a3 0x221a034c37b110d 0x1c444340798712 0x1de03b888680e3)) (q (w 0x221a033c067110d 0x29c443406f80de 0x25e141827e8117 0x94a052c28304a9) (w 0xa0c12c40a78506 0x17e416580a6816b 0x8a408440a78bfa 0xf405f40b98462)))) (q (q (q (w 0x15d404c403d8186 0x26662e821d16f2 0x387c4c08421012d 0x1940058c51065e) (w 0x4f40ba806d00ee 0x1b61fc8c9880cb 0x2a03bcb25012d 0x96344850d004a)) (q (w 0xa241f5809706cd 0x8a411880b91736 0x2ee4b580110d32 0x268c41283d915e5) (w 0x2eea05fc7790e5e 0x1aaa01fc475007e 0x32ba061c0550116 0x18d45d3808d0cf2))) (q (q (w 0x2f5400540cd88aa 0x190454b40d39526 0x276c50a85690ac2 0x15435540d58026) (w 0x29a07ac06901b3 0x348c4e540a78d0a 0xbac04b404f809e 0xcbc0a18e1f06d2)) (q (w 0x3e634980f481ef 0x18d422a80a70a39 0x190411f85f0814f 0x4162ca8b728203) (w 0x41e09d897b0a75 0x1cbc3dd8985067d 0x42611d87f90fe6 0x203c2f18c3d0bc1)))))))) (q (q (q (q (q (q (w 0x26c250410b9546 0xf601e80c1010e 0x21e111820d106d 0x60435a83210ed9) (w 0xbfc3bb8749054e 0x30608a8c908137 0x1be033806f0015 0x25a04ec09d012d)) (q (w 0x3b43838d3705de 0x343c42440ed8d12 0x29e441a410f909e 0x14da095c69d1076) (w 0x4f434b8ba101da 0x31c404e81d481db 0x25dc005832f030a 0x2c4250802308fa))) (q (q (w 0x25da04ec699008e 0x20c6ca84a108fa 0x51409f800b00d6 0x11e34c8047013a) (w 0xa12035c3c11371 0x10c0d540838782 0x10e160896b0dba 0x1a5c61385bf003d)) (q (w 0x25ec4cb8b0c803f 0x26662e821d0132 0x22442f81e910e1 0x72406581828113) (w 0x312c4b6409d8396 0xc740cc40b1952e 0x3d634f80f48197 0x20c416c87590139)))) (q (q (q (w 0xa9432b80b11676 0x4be1de8774813b 0x2da099cb4d17d1 0x28bc35e85bf0b12) (w 0x2b3428486cb119a 0xebc3f2825a816f 0x45401a8a39037a 0x227c5dd887b07f6)) (q (w 0x3d423a8147117e 0x142434880b7186e 0x2f1c2258acd0b1a 0x4ba09cc55b009e) (w 0xd406589670156 0x21ec30184d909fe 0x11d40a383db0922 0xc6c1fd8b55184e))) (q (q (w 0x214405b889f0406 0x142400085c7118a 0x37c566858d1856 0x1a4401f855b12fe) (w 0x13c3128a6d00d2 0x192c18340698272 0x24bc38485bf04fa 0x1a440008923017a)) (q (w 0x12842f5802c8157 0x44c6018c27186e 0x36a016c509062e 0x13406c40b7877e) (w 0x25fc5f0802d0197 0x1a400086910a12 0x46c1eb402d8ab6 0x113c2df871680d3))))) (q (q (q (q (w 0x36e34880550d4a 0x171c2ad8acd178e 0xc6c034412f8856 0xb6016812e80d3) (w 0xf92097c88901b1 0x85209cc23b0cde 0x1b443688a301f6 0x37c28483c11b42)) (q (w 0x249c0be8d9080db 0x21e443b86b107ca 0x2bd457f40fb90fe 0x113c2df806d01f6) (w 0x2f8461b858d0896 0x14245668bc712fe 0x157410186910002 0x156c01685670ac6))) (q (q (w 0x219c081884e80db 0x2134081886481f7 0x4fe70288548277 0x215a0a0c5c11c05) (w 0x36840a088430206 0x4ec22d85bf027e 0x112c06f80fb0272 0xf045668bc712fe)) (q (w 0x156c2b3806d0002 0x4462406d805a 0x4ee18d8a4e81f7 0x227a09fc3e5117d) (w 0x30dc59c88bf0276 0x2f1c4bf81b50896 0x22fa09dc55b0a12 0x35dc09c887b0282)))) (q (q (q (w 0x2f1c2258869077e 0x10ac05588cd159a 0x2c7409d88cb0ab6 0xb607d806d005a) (w 0xb4036c0291175 0x400480f6805b 0x2d0c21840098d22 0x3de34880ca8157)) (q (w 0x1ab2016c02d06e1 0x16944b6413b80aa 0x50e1e089c68283 0x1f8c2e580d70ba1) (w 0x1d143a388f30f3e 0x13ac2e640d78e7e 0x2ce457a8220828b 0x53e284869f1436))) (q (q (w 0xf340748b591841 0x58602d816082d3 0x108c09b868101d9 0x25f452240ed8b86) (w 0x2e0c05841378632 0x19544888945061a 0x30344ce87990f3e 0x10042ce81f305fa)) (q (w 0x5be06f881a8163 0x5ce203859d0df9 0xf040418825140d 0xefc6cf408387f6) (w 0x21a46bb887a82eb 0x2c3426c85f682f7 0x30dc5818cf31c36 0x5f62848afb08aa)))))) (q (w 0x21ec08a84e902e5 0x19c0a38bbb0922 0xefc434804f08ea 0x1a4428480930296) (w 0x50c465835100aa 0x233401683710406 0x33c8511176 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,231),(1,1918587496001439842308),(2,1876121),(3,963857191877664901),(4,968375087236538409),(8,193),(9,314473646274561299195126587417),(11,1072086602608110823239584227366),(12,886396201694690895436865437737),(13,100609676443681),(15,17114833111),(16,140204712640686),(17,923325345322639495),(18,950360136957984900),(19,9298127369541327487006),(20,1843415),(21,309517654655852330344134361124),(22,14429167669),(23,140202833281172),(26,4685909879624235917343),(28,770029838001851637697752670233),(29,38388006954214600514904086),(30,539804727765020336780639010951),(31,135254359744647),(33,77682819070744939690401844),(34,9445881507354093265041),(35,42373807849748800875809804796642336809),(36,15237506057474526461990),(37,120958628175924),(38,12416393256),(39,139102650605702),(40,140753058865192),(41,995397782834741403),(42,1908776),(43,8412152194057900466201),(46,1475820599486753849348),(47,114859316620756203868667949),(49,1751935993403334700),(50,9408807852679107911828),(51,76775054655231460932755496),(52,19647258425753687946420249),(53,37783433282878050243330084),(54,1761376),(55,9799016488),(56,84122371432488),(58,16979828869),(59,8486502191232848289833),(60,12953526312),(61,631416521322206814367086944308),(62,1581209),(63,18135842833758628912242693),(64,1207024624592855044),(65,38388006873149807222235177),(67,1013398437380734992),(68,864778000343506977),(69,12415565864),(70,1044961021591584820),(71,9224385467181551575197),(72,140754468765915),(74,19647258416744840498020384),(75,1035923583015108649),(76,140202162577565),(77,312047864561856678258408049167157133999874822549684240),(78,211029054222247739833520606002540916965192227208028188),(79,1842040971433844782),(80,846777896961876020),(81,2576106208142118839890548996939801),(82,1026915284114505769),(83,1031445269805703209),(84,4686035998008135917599),(85,38387896201692564689485856),(87,10330469445491778330632),(88,21103583761462890917954476002917998609),(89,55010810828460884993998880),(90,7084382990301290471465),(91,38385793097221177249865748),(92,103366375186484),(93,631425590848506180246937436201),(94,140204712902876),(95,6267574083974059259697620790468649),(96,5172633493308243056721180897828887),(97,16509206568),(98,1153060609606779090),(99,589390163111124138332913788712963226673170),(100,28412155085388391460806675),(101,16510033960),(102,138553834537012),(103,66800124974994000628342816),(104,16845930644),(105,74356870835014338048311428),(106,11602063208963860993736116218557868742740810113049),(107,84931650950845872663339040),(108,16510287912),(109,76170591781487587511238696),(110,3468379716619109343251),(112,1042469140390452417533277610009),(115,1823973793681547270),(118,77077507471081052151423017),(119,38388006751547119590703133),(120,38388006895661207014055961),(121,31133566345106709893292054),(122,14429904936),(123,14429659176),(124,1499176),(125,102),(126,125908510883892),(127,828750302903738501),(128,107599010100150317097590829),(130,103367843513969610435272711),(131,74356870952091433537953924),(132,108508840411353817052258345),(133,140754602959008),(134,1108007568553533587),(135,6288116487584136505771231159713814),(136,10000310324),(137,5756068780064155664437),(139,255044061059598031454329839623),(143,38388006751547119590703126),(146,51509674140275880401838574466934915076),(147,828750302635163782),(149,792339659338017616201775259664),(150,15369773209),(151,1135042354349408280),(152,3579078225696647258134),(153,240180014953576495066407682068),(155,945860545741162890045994811443),(156,31133566403657354145243156),(157,17181376552),(159,13135108657825653891113),(160,314465485287458675995600846879),(162,106389051217826614836723729),(164,31133566376633007601950745),(166,19647332212729982784610326),(167,118209782210717),(168,70126147159865124015243317),(169,38387453524891682856165414),(170,104465886666804),(172,10537312308),(173,1148553160010440756),(175,123622995624119417853706265),(176,84626320145663420233056273),(179,4686035998006323896349),(180,309501634506863772821818097672),(182,1148557008167354556),(183,15385255662543895494709),(186,96718751479049957876867101),(187,8301971695155180470431),(189,5829873758659586564149),(190,139103792046295),(195,77078356084363787456733237),(196,4612122919274396745760),(197,15101173908),(198,309515538777373061912037949457),(199,37782510824075525559132180),(200,7261357684283166105865730734260265),(205,45942391126551853416054813),(208,828760198978109492),(209,10330568530181138620436),(210,11806335077677747380245),(212,113812608000135),(218,10537312390),(230,846777896961998900),(233,12416639028),(235,37782510923150869070585881),(242,15369216147),(261,103916265185332),(267,126038633730647414276530217),(268,17282053248811273806551123588829839368),(274,1148536115768516765),(275,968375087236645017),(277,139102650818719),(278,15100780691),(279,140204712583220),(280,12282388532),(282,855785096552194183),(286,15385147560757058314260),(290,9408623198495705374772),(291,29319882571365127322697757),(292,3210026233041367851037),(293,64684541936372975169208372),(294,38388006850631809420754975),(299,15570755636),(303,7139715218935050295962470921273372),(305,1153060606586691772),(306,314474553005990655443782287404),(308,4611978784842451255318),(313,120960373170228),(316,100616321007668),(320,828760199582089268),(323,14429495348),(325,100615985504401),(326,1072087509819083444718221467677),(328,96723363737095363438747696),(329,89464347790445215033270289),(332,139102315061300),(334,14093951028),(335,828760199649271860),(344,828750302635139124),(345,120960708747316),(347,14429708340),(348,968358592548855860),(350,140751918014516),(351,38388006895683750760792096),(352,120960708714548),(355,864795044049289269),(362,886471457400942560273295024160),(366,123707407442073),(368,1720444885033271343),(376,1112492474402766900),(377,37782916774043986040168465),(379,14020088505352818434077),(380,14698127508),(384,309514329740872973494287368224),(386,140753058865204),(388,1837528577726980174),(390,1720444883154198590),(391,140202833535028),(393,17181368372),(399,3209972179399069605907),(401,9445872502354197823694),(403,139103523020852),(406,101165337657360),(409,103366442246196),(411,9335070436322948079668),(412,74356022284786945529905204),(413,126035128849273409461723177),(414,828750303037956231),(418,702645114753835061),(419,450657327019078901515644575798),(420,950360687451996212),(425,103365100068916),(426,15237452002731508555814),(427,120960373202996),(438,29319845686869884097708052),(440,64),(447,3984960646211910934569),(476,9799082121),(477,1711436584052023325),(487,1540284404982276118),(496,15369429145),(498,13134545706772720951337),(501,1135012671898640540),(502,26296424243129542303227924),(505,1751935993403244575),(510,140752589136017),(511,11806488200064071442464),(517,11363757328498918924313),(526,3837386685925652897799),(531,224851335888900),(550,178125984538633),(587,9887819639268466335748),(588,224306412503116),(595,1585320401457225760),(597,2988723844902211919876),(611,11843381705806361255968),(642,1540282755445891091),(664,12617996332615759814681),(670,140202162249863),(673,8191075032088595030158),(674,124826092304153396034289690),(681,38387896273767753061204000),(717,106389051208812818512216095),(721,69824827285535),(762,139103590686908),(763,14899929286),(771,38387232159456451411697686),(790,16980123831),(803,1265563178176503830),(835,1153060609606402205),(846,105562780344361),(859,765085332285319236583472726060),(873,5192923331756370241040753789149225),(879,16980385976),(880,9445881522749001294014),(883,9445881522747390484639),(898,14093884498192089202719),(909,2398355975300804935697),(910,218254266122244),(911,1860020734655873062),(913,222652312633348),(919,3547445),(921,122113313990048935858929693),(923,11437229051169768464409),(928,3449113),(930,3514649),(931,3547417),(933,3318043),(934,3350811),(939,250093206342352544623625445398),(951,217707194990636),(953,224854020571180),(958,3121461),(964,983009019209883096316450643986),(967,3547447),(969,216060075294796),(970,37782658519626953905217568),(977,3252549),(978,11806479192864413949969),(985,222657145061452),(987,217709342736460),(988,8458398706495535807934369781587988),(996,3137847),(1000,1134992872366907445),(1002,12987070831177568362525),(1007,135254830145686),(1008,15237447501881062907935),(1011,3416421),(1013,3481957),(1019,140202833338513),(1032,1153061709319733421),(1033,139103590686868),(1035,16980385940),(1037,15385147558008749203476),(1058,101708449873944),(1093,101165741318289),(1127,114861087508177387602452557),(1134,14631444625),(1141,3383639),(1142,3383607),(1143,2547993),(1145,3416445),(1147,37783433323428041827393568),(1156,16846127252),(1157,140754468700308),(1159,62870046294216368882516103),(1160,3383679),(1163,87421443301508),(1169,140204713017564),(1171,37783433323410446352719904),(1173,141304357945408),(1175,140204712886460),(1179,17114833128),(1181,990879889623294100),(1186,3514721),(1187,29319919527907518755242016),(1188,250093206785087918140614320157),(1195,14093884498192558989367),(1198,11474167580812160262173),(1202,8301863596116719902868),(1204,3514653),(1205,10268876852),(1206,3320765255823988736044),(1207,17181630648),(1208,1013410532143865992),(1222,14832746653),(1225,3416373),(1226,59153161086265785941850845480564891684),(1229,3137857),(1232,17181884645),(1236,17114341560),(1237,139098488815644),(1238,703187724824897537175839735820),(1240,215421214167891416914290016281),(1243,37783433336941040001228877),(1245,37783433282875301464145940),(1250,11806353092076122742801),(1252,13758603412),(1255,10268876934),(1260,15101001852),(1261,38388006873149807692054560),(1264,14161658060),(1268,31133160660864922755940356),(1270,9298203974172413624516),(1279,38387896215219308503482400),(1281,2810167),(1282,1153060608466002139),(1285,29319919527907518889558048),(1286,4612235510912603635741),(1287,12416393268),(1288,19647332235247982129446932),(1290,37783433354935644885319712),(1293,100615985537171),(1297,139104731594977),(1300,1950092727203282982),(1302,17249067132),(1303,17248010364),(1304,140202430685341),(1308,15237582613718174720022),(1316,257511174986999934456344789009),(1318,26296350433634148407255060),(1320,11363649245956488470569),(1323,11437274089914821238809),(1324,9445746396616359247902),(1326,139644487065687),(1327,11437445226701668032534),(1328,37781330218940160975093792),(1329,15790975927630359339028),(1330,267426182052009764086845087780),(1331,126035128835757662777286697),(1340,11806479192864883712025),(1342,14093884496542821785631),(1343,824256600089026713),(1344,59152755433121046056936124568792580132),(1347,14430118095),(1352,405368501919383568),(1355,38387490413869084560539692),(1356,31434469571377318393446417),(1362,9445872501804442026144),(1368,29319845718411576177057817),(1369,100066162040855),(1374,38388006850631809420746777),(1376,79169199677481),(1377,8781650092015765151889),(1387,11437373174605322436639),(1388,11437801028665221750815),(1409,16980336836),(1410,7674638256169058181253),(1414,119861197504711),(1415,342311506240749574),(1419,140202162446495),(1421,1711436584051941421),(1424,11806488233050628382752),(1436,118211594346631),(1438,93997782959210404992327709),(1442,14094540948),(1444,2941239),(1447,11806208965891655467037),(1448,4685896367176019271718),(1449,1153045214430617760),(1454,1022632168259496368033604354070),(1455,29319919473846178935898120),(1457,38385793119740276307787798),(1458,309514328670826706480123846678),(1461,886461786031288140784654999584),(1466,13208337187768711651407),(1467,255035295425001063863829135382),(1474,1261025489527685125),(1476,139103321989303),(1478,1035950524204638342),(1481,9445881522748464226476),(1482,139103321907353),(1483,28412966787176825497002004),(1484,93695551441256352915464217),(1487,38387195238940657437827097),(1491,16510656696),(1493,828749752879423623),(1494,66796730625444760787353622),(1496,309514329740872988338164072470),(1516,4612122917624860639254),(1517,140202833338525),(1521,12987070831176628543513),(1526,14765236357),(1528,140202162249881),(1530,15369650324),(1537,1108003719927685270),(1538,17114833080),(1546,38387896201692564555038751),(1556,139102315061401),(1557,139102650605721),(1558,1153060607593439420),(1559,1819515276245696551),(1560,11806208975238779346969),(1561,140753998389300),(1563,15369732311),(1569,1013430876330262687),(1579,15369633990),(1580,11806353092076257116189),(1582,17114521807),(1586,828750302903738504),(1588,114362498031749),(1589,139103322128580),(1593,96718677692073663508422681),(1600,15101280465),(1602,314474552489409746191140593681),(1604,10330568523584068886553),(1611,15369691284),(1615,14130777953351474946080),(1623,9298203974172413665476),(1626,15100780677),(1637,1783478785128718412),(1639,14765203589),(1640,120960239321221),(1643,11437445230550093045801),(1644,6789122479188066156560),(1645,15369691320),(1652,828750302635278483),(1654,29318849481636657039179805),(1656,31435871731111196889522201),(1658,15369773275),(1662,19647332235249081842434080),(1664,38388006882169101775986713),(1666,1783461190794838047),(1667,19647184611749197334495236),(1669,15053106167432971141196),(1673,1819524072808636460),(1677,9445881518898898518175),(1678,101165338640517),(1680,10367642179909597126688),(1685,93091014645392451370721300),(1686,1157563659277041856),(1693,1648386740299874367),(1697,38388006895679900658098201),(1702,14020088505352482988085),(1708,725163654659670032),(1715,11363649248705133297709),(1717,9408965512752537133215),(1718,17114661089),(1719,12349063264),(1720,8560325195776425787526),(1721,232759023736076107084845989908),(1723,4685909879623765975069),(1725,232759023736076107085114449942),(1733,38386863053417298511839264),(1737,17180311576),(1741,4686022487209253806111),(1742,93696436884977388666396697),(1744,4686035998006323879967),(1745,11806208974137992618001),(1749,10330469431197724491796),(1760,17181450423),(1762,127557309071495),(1764,31133308234798268361678855),(1769,14130777965446639697951),(1776,138553834700948),(1786,93394131737687874263891990),(1796,15369273492),(1799,138555042865377),(1800,38388006873149805678551069)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2728004 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xa403380f5113d 0x102c3be82f680cf 0x17dc06d851c8127 0x4ea06dc099131a) (w 0x36a03cc0790e1a 0x1e402a89371ada 0x20206dc50918ba 0x5a40068735015a)) (q (w 0x2c6c08a800b00c6 0x20943ef810d135a 0x170c29e89690522 0x21ec531879b0e5e) (w 0x63c11e840b0126 0x21a418d806901d2 0xf0407c80db113e 0x214445d88cb0406))) (q (q (w 0x35b449b80791156 0x1a44016805500ce 0x6d45438dc4801b 0xde44504063931a) (w 0x18b44544067915a 0x18a03cc8c11136 0x30dc22a8c970c6a 0x23140a488be80c7)) (q (w 0x336c46683fb10a2 0x10ac0008351016a 0x18d40be87168127 0x10ac2e386911342) (w 0x8ac027817a81b7 0x21a2027c5091672 0x3684078887b029e 0x22fc11d804f1196)))) (q (q (q (w 0x24c44f885101b6 0x1b44668371001a 0x1cdc08a8026809f 0xc6c13080f30072) (w 0x445088c71182 0x1cd402c8496804f 0x7141f9815d0b9a 0x69c5a787a50386)) (q (w 0x25143cd818f135a 0x21a443d874512d2 0x1f444658a631036 0x325c0318b1701be) (w 0x80c34889a10e12 0xdc42158cdb016a 0x1e5408481908073 0x231444f88bf0292))) (q (q (w 0x9c35583c10c4a 0x1ba434880010a12 0x80c21580b5180a 0x202013c03906e2) (w 0x19b44d6802b002a 0x298c09c89bb12d2 0x189c11d820301d2 0xf04533879b138a)) (q (w 0x21a404c8224802b 0x31cc1f98735002a 0x21ec3ca8a670f36 0x232c1e088c5117e) (w 0x80c000801f162e 0x1b41b88039004e 0xb4006804f10a2 0x21a200ac005001b))))) (q (q (q (q (w 0x20c67688cb1856 0x9e11d831b07f6 0xdac53f81cf00ed 0x21a44a4831906d2) (w 0x414582071582 0xdf4113813d0d22 0x86c058883e8073 0xd443483bd0762)) (q (w 0x89c01c887b1aee 0xdc4013889f06fa 0x233445f806d01ee 0x54016800d01f6) (w 0x1fcc35a8018804f 0xf04533806b0c82 0xc6c1bf801f1196 0x7e07b823b06e2))) (q (q (w 0x1fac5408b750b35 0x1acc35a843516d6 0x1e6c3ed87f30efe 0xf04533833f1376) (w 0x21ec06f81e11196 0x3b40328227180a 0x400f889f06fa 0x3dc313823b06e2)) (q (w 0x3ec45f806d0bce 0xb40068015004e 0x80c1df8d7a801b 0x1d5c3238c88802b) (w 0x26a00fc597023a 0x264c47980e300be 0xec3c383ed05b6 0x48c6ce83fb16c6)))) (q (q (q (w 0x9e35883c10636 0xf92016c3f51a0d 0x1fbc08284a7161e 0x189c06387cf0fc6) (w 0xd610180e30476 0xe65288627017d 0x190429483550031 0x179c01c87790fe6)) (q (w 0x9845288a6706fe 0x645a48a5e8073 0x13e1fd8cfc8077 0x24443918c2f0de1) (w 0x8fc07280370d72 0x53405587990482 0x5d467680b71b16 0xfec18d81fd077e))) (q (q (w 0x17e5d58126806f 0x3ba031c1e70499 0x13402f406583f2 0x34459405f80e2) (w 0x1b611c807e80d7 0x1a9433b867b0189 0x37c70488be80e3 0x13c05b80370466)) (q (w 0xdc4466889f077e 0x22b201bc06b14ba 0xdc2027c85300fa 0xde01b807783fa) (w 0x227c0cd80550d49 0x1fe3468157145a 0x1a3402a8937025d 0xfc417d80188103)))))) (q (q (q (q (q (w 0xa3436989490ff2 0x24dc4d08625117e 0x23144658a2d0d7a 0x1a34000831b06e2) (w 0x1dc03f889f0102 0xb200cc06b006e 0x37450589470242 0x23342ca80a3002a)) (q (w 0xdc41df80f900da 0x27144cd8136802b 0x8ec41f869d012a 0x21ec45f888b026a) (w 0x16546bb837d000a 0x10ac1df88cd10a2 0x1a4c00a80f906e2 0x22b403389a8802b))) (q (q (w 0x1b84163816c805b 0x8621186e70042 0x268403c801f10e2 0x24ac34983511b82) (w 0x541a8802d01f2 0x7c010887a805b 0x232c51689a1117e 0xb421580f90d26)) (q (w 0x28b46c9401f802a 0x561a88015003e 0x224424828b1075 0x7f40fd804f0c5a) (w 0x1ac00c801503ee 0x6602a8050802b 0x159c1e680b31199 0x860eb889e803f)))) (q (q (q (w 0x154428804d0d55 0xea016c0210d1a 0x29841f880390f2a 0x1445f403784c2) (w 0x231444f8851006e 0xdc400f8021005a 0x1ac00a8567079a 0x12aa00fc0770002)) (q (w 0x2b415a800f0b26 0x5942e58be3135a 0x1cfc3ed896914f2 0xdc411e8a630f36) (w 0x3e2b383cd01d2 0x26dc254866d0055 0x17343df8b7509de 0xa2c43d859707e6))) (q (q (w 0x316421a89c51582 0x299c3cd87db0fe6 0x3e411d86270f2a 0x21441f088bf0bce) (w 0x40078371118a 0x542b383cd00d6 0x22ec4348077003e 0x22ac03e8850801f)) (q (w 0xdac18c8a10802b 0x7e411a804107de 0x259441f80df139e 0x21ec4b881351116) (w 0xefc2e38d6f00c6 0x2a9200fc37d0d26 0x1c405a863502d6 0x1c442bc86df102e))))) (q (q (q (q (w 0x143466881128043 0x17741a28c6b171a 0x4e46408b950896 0x15445f80910042) (w 0x205c03880df0c6a 0x10ac1df88c50af2 0x34465871106e2 0x2682010c00f0002)) (q (w 0x17c428402b9c1e 0x21ec41f81e103ea 0x2334124806501de 0x34459889f1ada) (w 0x1541b88021001e 0x2d4355402d81f2 0xde31a812d1c1e 0x190466b87f90321))) (q (q (w 0x9841bf8b3d002e 0x2314459889f117e 0x3c000800d006e 0x10ac01083cd0d96) (w 0x44a00bc02d06e2 0x1284270801d0a86 0x15dc62b84931bc2 0x54464085d30bb2)) (q (w 0x18d467a84550056 0x1e6c5908a96803b 0xcec35b85610ad2 0x189c69589271376) (w 0x21ec00e88bf0476 0x1b2c46686b100c6 0x3a400088c5079a 0x113200ec85103ea)))) (q (q (q (w 0x474682815d0f46 0x4ac21887f710f6 0x17c431f842b1b46 0x1fac3a2879b0202) (w 0x4e43bf87811326 0x22fc2f3823b1a56 0x1c2c6b6802b0c4a 0x214407481f5003a)) (q (w 0x23141e686cb003e 0xb400b88b30002 0x3c006802106e2 0x5e02a8070801f) (w 0x1282007c00f10d1 0x32ba00ecb030352 0x1154249851d0d0a 0xdb42748dc4803f))) (q (q (w 0x11546f080df036a 0x8c225801c8043 0xae1048046803b 0x92016cbed014d) (w 0xde081851f17da 0x242a01cc25f0b95 0xebc2c68d7301be 0x2334517892f017a)) (q (w 0x23145cf81230077 0x10610188cb0002 0x104023c0f9113d 0x22ec465800f0b0e) (w 0x13e00688b306e2 0xef41e784a71329 0x35cc3e787e30fde 0xd418f8607018e))))))) (q (q (q (q (q (q (w 0x22fc2f3823b0c4e 0x44628595005a 0xec10188cb0b0e 0x22cc00788cb0b0e) (w 0x22ec1b88203001a 0x741f2403b809e 0x31c54c87ef107e 0x22fc11d8627006a)) (q (w 0x165403a802d0016 0x286c1018001118a 0x232c2c38041113e 0x8ec18c8a64803b) (w 0x61c17788bf06de 0x2e4c34383af0c7a 0x24bc49184231022 0x744668a2f0d7a))) (q (q (w 0x45408c811d10f6 0x227c349804f0076 0x23141b8842b0082 0x232c2c388bb0002) (w 0x76007800d1166 0x28e43f28005027d 0x4a44d540358b2a 0x32c01b889f006a)) (q (w 0x149433d8a2f0896 0x21440818c291216 0x22ec4658587003a 0x6540008371118a) (w 0x7600688b3001e 0xd61a880110169 0x5e3888581002d 0x28140d78b530645)))) (q (q (q (w 0xee38885810bea 0x1d8c41f8ac10525 0x22fc11d87b907fa 0x288c45586250076) (w 0xd444f86931712 0x1b7c40b80df002e 0x232c388800f0b02 0x214200bc157003a)) (q (w 0x5c46588170206 0x263200bc00f003a 0x7c2478d7108e2 0x422a81e500de) (w 0x1740b1401d80aa 0x27a42b1818d01ae 0x80c5ec83c108ce 0x196c0248778803f))) (q (q (w 0x1c744008d6704ce 0xc6c665879312da 0x1e3c09240358bce 0x37d46a68d67104a) (w 0xee18d85630c7e 0x126401a8117084d 0x1284262801f0076 0x38c1fb8a311392)) (q (w 0x9a443d80df01d6 0x29344d888cd17b2 0x80c5cf812300d2 0xdc444f88bf0782) (w 0x22cc45d80f9003a 0x3c000800d118a 0x30200ec0170d96 0x8433f84230362))))) (q (q (q (q (w 0x16144f680b51bc2 0xb431a8ba70ab6 0x1a340ab800108aa 0x20fc015889e803f) (w 0x31cc6d18b9907de 0x2314007879b0f0e 0x5c1b883c10002 0x1654466859710f6)) (q (w 0xcea010c00d1166 0x22fc010802b8c4e 0x165443d88cd003e 0x1b2c007858d0b2e) (w 0x344598001118a 0x80c00b83c10022 0x5bc3ed401f86e2 0x156c2c285cb1bc2))) (q (q (w 0x1262010c6cb005a 0x1f6c3f9815f05aa 0xc042b1802b0e7e 0x62401088bf0476) (w 0xdc41e08203003e 0x7446288b31176 0x5c0078001001a 0x6469680d8803b)) (q (w 0x297c44f4019809a 0x5c40bc811506fa 0x271441f80730436 0x189c19d879b0f0e) (w 0x40c00288bf0032 0x54428842b0782 0x400e88bb118a 0x5600b86cb001e)))) (q (q (q (w 0x9a00ec04d05b9 0x340408f859f03fe 0x233409183c1157a 0x746b6889f10a2) (w 0xdc40ca805501f2 0x13f40118176803b 0x21ec41f80871886 0xdc42bd8abd1b46)) (q (w 0x20fc08e8160803f 0xbc022887b01be 0x7c466870b17b6 0x32d4005857b02ae) (w 0x2b6443d401f845a 0x40c10f80371276 0x1e1c39f801f10a2 0x22fc31382170f36))) (q (q (w 0xdc41e0801d005a 0x542bd88c51166 0x5c0078001001a 0x2c030803c801b) (w 0x158c685400f960a 0x1514282817e802b 0x23ac2c785030d66 0x278404784a0802f)) (q (w 0x15ec0c58c431212 0xa4459401d841a 0x3e46e800e803f 0x10a010cd5919b1) (w 0x3415e8a0f0d22 0x160028850804f 0x11d431a803f091d 0x34348845501fa)))))) (q (q (q (q (q (w 0x2600480d28053 0x204c36f820b0be9 0x2e7c1b8402b801a 0xb412b889e805b) (w 0x44628635001a 0x22cc002802b1176 0x2332015c8cb0052 0x232c0158635126e)) (q (w 0x33d4640808c8057 0xd604f8014805b 0x305201bc95d14ad 0x27404f403b8b3a) (w 0x157400a83b50e9a 0x10046cd803b0ac6 0x22ca01dc6b10b3a 0x18d401640298052))) (q (q (w 0xb645d800d08aa 0x147406f855b06d9 0x13a4657868517ea 0x1b2c22a8635011a) (w 0x48c101800d0056 0x2d72002c029000a 0x14016402991da 0x332002c371113e)) (q (w 0x74c006802b0d96 0x22002c00d000a 0x340e982310d26 0x1e64336871e8013) (w 0x7f41e38a0d0862 0xb6083800a8057 0x1c2468d86e10941 0xba4122403d8d1a)))) (q (q (q (w 0x128404284711586 0x1ec1dc8023121e 0x682011c00d0412 0x340e6403f801a) (w 0x10e00681588083 0x442022c00d0415 0x341184049801a 0x13e0068272809b)) (q (w 0x2112028c00d12d5 0x3413c405d801a 0x186006828080bf 0xa72032c00d0531) (w 0x340014067801a 0x15e00680568007 0x552034c00d053d 0x34158406b801a))) (q (q (w 0x1be00680a080db 0xada038c00d0565 0x3415c4075801a 0x1e6006828680ef) (w 0xbc203ec00d0581 0x34182407f801a 0x20e006822e8103 0xc9a042c00d0625)) (q (w 0x341994087801a 0x23600683368113 0xd22047c00d0671 0x341a94093801a) (w 0x2660068356812b 0x74a04dc00d1865 0x340ad409d801a 0x2860068a0e813f))))) (q (q (q (q (w 0x1ea025c00d0095 0x34045407b801a 0x29e006824a8117 0xc3a00dc00d0035) (w 0x3405c40ad801a 0x2ce00680c28163 0x27a006c00d0175 0x374c382409f8d1a)) (q (w 0x245c674800a816b 0x84c036c33d00da 0x2a42b3803a816f 0x25e1f580968077) (w 0xaac1cf80a50129 0x1403e807700a6 0x224037800a80a7 0x1de02b885080df))) (q (q (w 0x19ec03f80cf0131 0x2ca03ec0430d56 0x43a044c8b30d22 0x232c42189570f92) (w 0x28402b884900ba 0x25ba02ec0050002 0x163402e80958e2e 0x1ba403a8b0d0bee)) (q (w 0x2d1417c80650112 0x263460181150086 0x17634885090132 0x232c4208167108d) (w 0x1405080571092 0x1e400486e9012a 0x9c03b40098112 0x4402e80890012)))) (q (q (q (w 0x54a004c8bb000a 0x24459402784c2 0x1fc36e804e8013 0x36402a80810cf6) (w 0x232c045885100a2 0x23145cf88aa809f 0x11c0008009009e 0x1b2c00c8850809f)) (q (w 0x350c4554019809e 0x11c02780090032 0x13e103806c8033 0x172c3368a290fc5) (w 0x19541e1824713fe 0x9c5a88d8b0cae 0x7f41fd82610c4e 0x140408a8bac804f))) (q (q (w 0x1760338d1d199e 0x129c01c87890f6d 0x28c4a340398406 0x80c2ca82fb0786) (w 0x1ae41d980aa80cb 0x2514186803880cf 0x1e7c26389110e82 0x1dbc1ff87990f3a)) (q (w 0x80c2ca80dd00ce 0x6cc025403980ca 0x5c3ec406581fe 0x165454b82650b96) (w 0x19e64f82e0802f 0x22fa036c005010d 0x1840524075800a 0x147c344809300ef)))))))) (q (q (q (q (q (q (w 0x214203fc005199e 0x94046408180a2 0x1744628027113e 0x17ac2ca80a100fe) (w 0x214400281fd0002 0x20403a806d10d2 0x9600c80091196 0x10405286dd0095)) (q (w 0x274026805f00c2 0x2a42013c005010a 0x1f8c5af830d094e 0x1d1c69080591222) (w 0x1c6c3c4871d0e7a 0x12405383ef0072 0x37444f802701be 0x21c4348b9f1b92))) (q (q (w 0x165429388c51196 0x1410181570002 0x22ac00c8009004a 0x9e38b8d92804b) (w 0x214405080510041 0x20bc2d189450faa 0x1ba40138c8512ae 0x1b2c00c80090b2a)) (q (w 0xd40554021804a 0x154a013c6b1057e 0x1dcc3a58015002e 0xec01383f51a26) (w 0x23dc49384a1098a 0x65402189c905f2 0x1ac41a3889b113a 0x165410180671a86)))) (q (q (q (w 0x1c5c0424015800a 0x1b2c00086e9002a 0x9400c80210012 0x2645d80111156) (w 0x7200ac3c71861 0x7c00440178086 0x190416f81408033 0x4c05585690ac2)) (q (w 0x38441348a15006e 0x46c0f186b1078e 0xf1c0314013880e 0x1403b803e803b) (w 0xc2407087b68043 0x16842cf863f0f3a 0x2ac50a89db0862 0xf1c03a86b10032))) (q (q (w 0x21ec00e8868804b 0x2844ec82dd016e 0x29f2013c0090032 0xd6c52c878f1062) (w 0x98c357812307f6 0x1b8c28e889f04c2 0x2140458045185a 0x1b7c40b85790122)) (q (w 0x446280190e22 0x1401388510012 0x1e6400a8868806b 0xd6c43d88ed002e) (w 0x44628261016a 0x48c00480351196 0xfec00c802710a2 0x21a402a807c802b))))) (q (q (q (q (w 0x232c03a81ed0026 0x22c0138851006a 0x9a406a4013802a 0x446281f5078e) (w 0x6409180750d62 0x5c434401587f6 0x2144009887b002a 0x2401a88cb004e)) (q (w 0x10200ac0470027 0x741d788690086 0x9c4288019157a 0x27402680351196) (w 0x1ba00cc013113e 0x40358367012e 0x76349809d009a 0x21a400e83ef0049))) (q (q (w 0x10ac00c887b002e 0xd4465802710a2 0x4c44f801b0012 0x692004c371002a) (w 0x2ac43f08b970f32 0xa009c3f90b2e 0x2e5c39e80c9170a 0x48c2cb80130fc2)) (q (w 0x263403840038406 0x5600488cc8027 0x4a00bca0315ad 0x5c298401398ba) (w 0x1cf405780330062 0xe2cb80030fc2 0x5e045868d01b1 0x3442928d6b1319)))) (q (q (q (w 0x5e00b80148033 0x1a34516809b10a1 0x974015401b802a 0x512012c01707ee) (w 0x1b44359896d0b26 0x23cc4a2863f0776 0xbf43cd879f05e6 0x7f43ca83c70f4a)) (q (w 0x2d92013c0170ace 0xae0fe83f90252 0x1e45f880530059 0x4e00b85090026) (w 0x2b0410d807318c9 0x2acc1fc81f316ee 0xb600b804f10f6 0x9401580270659))) (q (q (w 0x1445f802d10d2 0x28400988b3113e 0x22ac45d8851118a 0x6c00080110d1a) (w 0x1940104011802a 0x214402880b1001a 0x134000809d0106 0x27c00b80150022)) (q (w 0x2922006c851002a 0x15a008c01705fa 0x2a009c017000a 0x171403d800f0046) (w 0xc634887b0412 0xbe44e488dd0942 0x34ec1ad400b8086 0x1ccc3cc88ed0052)))))) (q (q (q (w 0x5c0048261100a 0xf446788ca8013 0xfbc1b687e711e6 0x4cc25185650e7e) (w 0x2407387b31b56 0x21a4001813110f6 0x44231883f0016 0x984678841d08ca)) (q (w 0x80c09188c50c4e 0x22fc1b8889f0002 0x5c00a800d0026 0x232a001c8bb000a) (w 0x165c5d840098106 0x64003400b823a 0x1a4010808f08ae 0x5c34c804d0086))) (q (q (w 0x108c005887a800f 0x21a400e8567078e 0x15c293809d000e 0x340ab842b0406) (w 0x5400180090d96 0xdc445d8005002e 0x20fc02d82188007 0x295a002c0170d3a)) (q (w 0x1fdc43d81a311de 0x189413081e1000a 0x35b406f88c50216 0x7c01780010e16) (w 0x340ab842b113e 0xdc400b8003002a 0x18015015a 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h36 h42 h44 h56 h58 h59 h64 h100 h108 h120 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u106 := (R (R (R Z4120 u42 42) u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have u124 := (R (R (R Z4162 u56 56) u60 60) u120 120)
  have good : Claims4 f s2728004 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3820,(R u1 Z3 1),(R u1 Z3 1)⟩,Z795,Z1563,Z2594⟩,⟨⟨(R Z270 u5 5),Z4018,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z988 u81 81),(R u100 Z1847 100),(R u121 Z2940 121)⟩,⟨Z497,(R Z1206 u56 56),Z2064,Z3260⟩,⟨(R Z640 u5 5),(R u124 Z1433 124),Z2371,Z3569⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3877,(R u65 Z65 65),(R u65 Z65 65)⟩,Z817,Z1597,Z2645⟩,⟨⟨Z336,Z4063,Z336,Z336⟩,Z1040,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u124 Z3085 124)⟩,⟨Z521,(R u57 Z1248 57),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3323⟩,⟨Z684,(R u85 Z1482 85),Z2399,Z3619⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3918,(R u65 Z117 65),(R u65 Z117 65)⟩,Z903,Z1648,Z2771⟩,⟨⟨Z404,Z4146,Z404,Z404⟩,(R u85 Z1104 85),(R u101 Z1940 101),(R u121 Z3138 121)⟩,⟨Z551,Z1325,(R u37 Z2278 37),Z3434⟩,⟨Z724,Z1513,Z2426,Z3694⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3951,(R u100 Z174 100),(R u100 Z174 100)⟩,Z945,(R u106 Z1758 106),Z2851⟩,⟨Z460,(R u21 Z1144 21),(R u101 Z1997 101),(R Z3206 u122 122)⟩,⟨(R (R Z589 u28 28) u44 44),Z1373,Z2339,Z3508⟩,⟨Z777,Z1544,(R Z2484 u108 108),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3830,(R u65 Z25 65),(R u65 Z25 65)⟩,Z805,Z1573,(R Z2616 u59 59)⟩,⟨⟨Z290,Z4032,Z290,Z290⟩,Z996,(R u100 Z1860 100),(R u121 Z2944 121)⟩,⟨(R u106 Z501 106),Z1219,(R u121 (R u106 Z2093 106) 121),(R u124 Z3291 124)⟩,⟨Z648,(R u124 Z1438 124),Z2375,Z3575⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3881,(R u65 Z70 65),(R u65 Z70 65)⟩,Z821,Z1603,(R u124 Z2675 124)⟩,⟨⟨(R Z352 u69 69),Z4071,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1060 85),(R u37 Z1908 37),(R u124 (R (R Z3101 u108 108) u122 122) 124)⟩,⟨Z531,(R u121 Z1268 121),Z2185,Z3331⟩,⟨Z697,(R u85 Z1490 85),Z2411,Z3639⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3925,(R u65 Z127 65),(R u65 Z127 65)⟩,Z923,Z1658,Z2797⟩,⟨⟨(R u1 Z411 1),Z4153,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1108 85),(R u37 Z1960 37),(R Z3155 u117 117)⟩,⟨Z557,(R Z1337 u122 122),(R u101 Z2307 101),Z3443⟩,⟨Z748,Z1517,(R (R Z2456 u44 44) u64 64),Z3719⟩⟩,⟨⟨⟨Z178,(R (R Z3957 u56 56) u120 120),Z178,Z178⟩,(R Z959 u17 17),(R (R Z1787 u33 33) u36 36),(R u57 Z2923 57)⟩,⟨Z471,(R u85 Z1159 85),Z2011,Z3211⟩,⟨Z596,Z1390,Z2349,Z3515⟩,⟨Z781,Z1549,(R u121 Z2516 121),Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3854,(R u1 Z37 1),(R u1 Z37 1)⟩,Z809,Z1585,Z2632⟩,⟨⟨(R Z298 u69 69),Z4041,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1014 u28 28),(R (R u100 Z1869 100) u108 108),(R u124 (R u121 Z3028 121) 124)⟩,⟨(R u106 Z505 106),(R Z1230 u120 120),(R u121 Z2106 121),(R u124 Z3302 124)⟩,⟨(R Z668 u69 69),Z1447,Z2385,Z3589⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3886,(R u1 Z91 1),(R u1 Z91 1)⟩,Z829,(R (R Z1629 u28 28) u64 64),(R u124 Z2682 124)⟩,⟨⟨Z383,Z4124,Z383,Z383⟩,(R u21 Z1077 21),(R u37 Z1913 37),(R u57 Z3106 57)⟩,⟨Z542,(R u121 Z1280 121),(R (R Z2195 u44 44) u59 59),Z3341⟩,⟨Z710,Z1501,Z2415,Z3651⟩⟩,⟨⟨⟨Z139,(R (R Z3936 u56 56) u120 120),Z139,Z139⟩,Z929,(R u100 Z1750 100),(R (R Z2803 u117 117) u120 120)⟩,⟨(R u65 Z440 65),Z1128,(R u37 Z1970 37),(R (R Z3181 u58 58) u64 64)⟩,⟨Z561,Z1341,(R u101 Z2316 101),Z3456⟩,⟨Z761,Z1529,(R (R Z2461 u44 44) u64 64),Z3733⟩⟩,⟨⟨⟨Z184,Z3966,Z184,Z184⟩,Z971,(R u100 Z1798 100),(R u57 Z2927 57)⟩,⟨(R Z484 u42 42),(R u85 Z1170 85),(R u100 Z2042 100),(R (R Z3236 u59 59) u64 64)⟩,⟨(R Z613 u108 108),Z1421,Z2359,Z3524⟩,⟨Z785,Z1554,(R Z2563 u58 58),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3873,(R u1 Z44 1),(R u1 Z44 1)⟩,Z813,Z1591,Z2641⟩,⟨⟨Z332,Z4056,Z332,Z332⟩,Z1023,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z3038 121)⟩,⟨Z516,Z1235,(R u106 Z2152 106),Z3317⟩,⟨Z675,(R u21 Z1462 21),Z2390,Z3614⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3900,(R u1 Z103 1),(R u1 Z103 1)⟩,Z897,Z1638,(R u100 Z2689 100)⟩,⟨⟨Z400,Z4133,Z400,Z400⟩,(R u21 Z1083 21),(R u101 Z1934 101),(R u57 Z3118 57)⟩,⟨Z546,(R (R Z1311 u28 28) u58 58),(R Z2219 u108 108),Z3412⟩,⟨Z719,Z1507,Z2420,Z3666⟩⟩,⟨⟨⟨Z155,Z3943,Z155,Z155⟩,(R Z934 u81 81),(R u100 Z1754 100),(R (R Z2829 u53 53) u56 56)⟩,⟨(R u65 Z447 65),(R u21 Z1132 21),(R u101 Z1986 101),Z3187⟩,⟨Z566,(R (R Z1365 u28 28) u59 59),Z2325,Z3467⟩,⟨Z773,Z1538,Z2477,Z3758⟩⟩,⟨⟨⟨Z188,Z3974,Z188,Z188⟩,Z982,Z1808,(R u121 Z2936 121)⟩,⟨Z491,Z1187,(R u100 Z2050 100),Z3246⟩,⟨(R Z617 u108 108),(R u124 Z1427 124),(R u106 Z2367 106),Z3563⟩,⟨Z791,Z1559,(R Z2588 u122 122),Z3792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3823,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z796,Z1566,Z2601⟩,⟨⟨Z284,Z4019,Z284,Z284⟩,Z989,(R u100 Z1848 100),(R u121 Z2941 121)⟩,⟨(R u106 Z498 106),Z1213,(R u57 Z2076 57),Z3261⟩,⟨(R Z643 u5 5),Z1434,(R u106 Z2372 106),Z3570⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3878,(R u65 Z67 65),(R u65 Z67 65)⟩,Z818,Z1598,Z2646⟩,⟨⟨Z344,Z4064,Z344,Z344⟩,Z1041,Z1905,(R u124 Z3096 124)⟩,⟨Z522,(R u57 Z1251 57),(R (R u106 Z2168 106) u122 122),Z3325⟩,⟨Z687,(R u85 Z1484 85),Z2401,Z3620⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3919,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z906 u17 17),Z1651,(R (R Z2776 u53 53) u56 56)⟩,⟨⟨Z405,Z4147,Z405,Z405⟩,(R u85 Z1105 85),(R u101 Z1941 101),(R u121 Z3143 121)⟩,⟨Z554,Z1326,(R u37 Z2291 37),Z3436⟩,⟨Z736,Z1514,Z2427,Z3696⟩⟩,⟨⟨⟨Z175,Z3952,Z175,Z175⟩,Z946,Z1765,Z2852⟩,⟨Z462,(R u85 Z1156 85),(R u101 Z1998 101),(R Z3207 u122 122)⟩,⟨(R (R Z590 u28 28) u44 44),Z1375,Z2343,Z3509⟩,⟨Z778,Z1545,(R Z2486 u108 108),Z3764⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3833,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z806,Z1580,(R Z2618 u59 59)⟩,⟨⟨Z291,Z4033,Z291,Z291⟩,Z1008,(R (R u100 Z1865 100) u108 108),(R (R u121 Z2945 121) u122 122)⟩,⟨Z502,Z1220,(R u121 (R u106 Z2096 106) 121),(R u124 Z3296 124)⟩,⟨Z651,(R u124 Z1439 124),Z2379,Z3577⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3882,(R u65 Z71 65),(R u65 Z71 65)⟩,Z822,Z1606,(R u100 Z2676 100)⟩,⟨⟨Z353,(R (R Z4075 u56 56) u120 120),Z353,Z353⟩,(R u85 Z1062 85),(R u37 Z1909 37),(R u124 (R (R Z3102 u108 108) u122 122) 124)⟩,⟨Z532,(R u121 Z1271 121),(R (R Z2191 u44 44) u59 59),Z3333⟩,⟨Z705,(R u85 Z1493 85),Z2412,Z3641⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3931,(R u65 Z128 65),(R u65 Z128 65)⟩,Z925,Z1712,Z2799⟩,⟨⟨(R u1 Z417 1),(R (R Z4163 u56 56) u120 120),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1109 85),(R u37 Z1961 37),Z3158⟩,⟨Z558,(R Z1338 u122 122),(R u101 Z2310 101),Z3447⟩,⟨Z749,Z1518,(R (R Z2458 u44 44) u64 64),Z3721⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3959,(R u100 Z180 100),(R u100 Z180 100)⟩,Z967,(R (R Z1788 u33 33) u36 36),(R u57 Z2924 57)⟩,⟨Z473,(R u85 Z1166 85),Z2020,(R (R Z3232 u59 59) u64 64)⟩,⟨Z603,Z1391,(R Z2354 u42 42),Z3517⟩,⟨Z782,Z1550,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3861,(R u1 Z39 1),(R u1 Z39 1)⟩,Z810,Z1587,Z2633⟩,⟨⟨Z308,(R (R Z4046 u56 56) u120 120),Z308,Z308⟩,(R Z1015 u28 28),(R (R u100 Z1870 100) u108 108),(R u124 (R u121 Z3029 121) 124)⟩,⟨Z506,(R Z1232 u120 120),(R u121 Z2109 121),(R u124 Z3303 124)⟩,⟨(R Z670 u69 69),(R u21 Z1449 21),Z2387,Z3591⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3895,(R u1 Z92 1),(R u1 Z92 1)⟩,Z883,(R (R Z1631 u28 28) u64 64),(R u100 Z2683 100)⟩,⟨⟨Z394,(R (R Z4129 u56 56) u120 120),Z394,Z394⟩,(R u21 Z1078 21),(R u37 Z1915 37),(R u57 Z3111 57)⟩,⟨Z543,(R Z1282 u81 81),Z2211,Z3351⟩,⟨Z713,Z1503,Z2416,Z3661⟩⟩,⟨⟨⟨Z141,Z3938,Z141,Z141⟩,(R Z930 u81 81),(R u100 Z1751 100),Z2806⟩,⟨(R u65 Z441 65),Z1129,(R u37 Z1972 37),(R Z3183 u58 58)⟩,⟨Z562,(R Z1362 u28 28),(R u101 Z2317 101),Z3458⟩,⟨Z767,Z1532,Z2464,Z3742⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3971,(R u100 Z185 100),(R u100 Z185 100)⟩,Z972,(R u100 Z1799 100),(R u57 Z2928 57)⟩,⟨Z486,(R u85 Z1171 85),(R u100 Z2044 100),Z3239⟩,⟨(R Z614 u108 108),Z1422,(R u106 Z2361 106),Z3525⟩,⟨Z787,Z1556,(R Z2565 u58 58),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3874,(R u65 Z62 65),(R u65 Z62 65)⟩,Z814,Z1592,Z2642⟩,⟨⟨Z333,Z4057,Z333,Z333⟩,Z1029,(R u101 Z1889 101),(R u121 Z3039 121)⟩,⟨Z518,(R u57 Z1239 57),(R u106 Z2161 106),Z3318⟩,⟨Z677,Z1470,Z2391,Z3615⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3903,(R u1 Z104 1),(R u1 Z104 1)⟩,Z898,Z1642,(R u124 (R u100 Z2693 100) 124)⟩,⟨⟨Z401,(R (R Z4137 u56 56) u120 120),Z401,Z401⟩,(R u21 Z1085 21),(R u101 Z1936 101),(R u57 Z3124 57)⟩,⟨Z547,(R (R Z1312 u28 28) u58 58),(R Z2220 u108 108),Z3417⟩,⟨Z720,Z1510,Z2421,Z3668⟩⟩,⟨⟨⟨Z158,Z3944,Z158,Z158⟩,Z936,(R u106 Z1755 106),(R (R Z2830 u53 53) u56 56)⟩,⟨(R u65 Z449 65),(R u21 Z1133 21),(R u101 Z1987 101),Z3198⟩,⟨Z567,(R (R Z1366 u28 28) u59 59),Z2329,Z3488⟩,⟨Z774,Z1539,Z2481,Z3759⟩⟩,⟨⟨⟨Z247,(R (R Z3977 u56 56) u120 120),Z247,Z247⟩,(R Z983 u81 81),Z1811,(R u121 Z2937 121)⟩,⟨(R u106 Z492 106),Z1193,Z2052,Z3252⟩,⟨Z621,(R u124 Z1429 124),(R u106 Z2368 106),Z3564⟩,⟨Z792,Z1560,(R Z2589 u122 122),Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3824,(R u65 Z19 65),(R u65 Z19 65)⟩,Z797,Z1571,Z2613⟩,⟨⟨Z287,Z4024,Z287,Z287⟩,Z990,(R u100 Z1850 100),(R u121 Z2942 121)⟩,⟨Z499,Z1214,(R u57 Z2080 57),Z3262⟩,⟨Z645,(R u124 Z1435 124),(R u106 Z2373 106),Z3572⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3879,(R u65 Z68 65),(R u65 Z68 65)⟩,Z819,Z1599,Z2647⟩,⟨⟨Z346,Z4069,Z346,Z346⟩,(R u21 Z1044 21),(R u37 Z1906 37),(R u124 (R (R Z3099 u108 108) u122 122) 124)⟩,⟨Z528,(R u57 Z1254 57),(R (R (R u106 Z2169 106) u108 108) u122 122),Z3327⟩,⟨Z690,(R u85 Z1487 85),Z2402,Z3632⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3923,(R u65 Z125 65),(R u65 Z125 65)⟩,Z920,Z1653,(R (R Z2777 u53 53) u56 56)⟩,⟨⟨Z406,(R (R Z4150 u56 56) u120 120),Z406,Z406⟩,(R u85 Z1106 85),Z1958,(R u121 Z3144 121)⟩,⟨Z555,Z1328,Z2299,Z3437⟩,⟨Z740,Z1515,Z2428,Z3716⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3953,(R u100 Z176 100),(R u100 Z176 100)⟩,Z954,Z1782,(R (R Z2855 u117 117) u120 120)⟩,⟨Z465,(R u85 Z1157 85),(R u101 Z2000 101),(R Z3209 u122 122)⟩,⟨(R (R Z591 u28 28) u44 44),Z1388,Z2344,Z3510⟩,⟨Z779,Z1546,(R Z2487 u108 108),Z3775⟩⟩⟩,⟨⟨⟨⟨Z35,Z3835,Z35,Z35⟩,Z807,Z1582,(R Z2620 u59 59)⟩,⟨⟨(R Z295 u69 69),Z4034,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1011 u28 28),(R (R u100 Z1866 100) u108 108),(R u124 (R u121 Z3026 121) 124)⟩,⟨(R u106 Z503 106),Z1222,(R u121 (R u106 Z2100 106) 121),(R u124 Z3297 124)⟩,⟨Z657,(R u124 Z1440 124),Z2382,Z3578⟩⟩,⟨⟨⟨Z87,Z3883,Z87,Z87⟩,Z823,(R Z1627 u28 28),Z2677⟩,⟨⟨Z365,Z4077,Z365,Z365⟩,(R u85 Z1066 85),(R u37 Z1910 37),(R u124 (R (R Z3104 u108 108) u122 122) 124)⟩,⟨Z539,(R u121 Z1274 121),(R (R Z2193 u44 44) u59 59),Z3337⟩,⟨Z707,Z1496,Z2413,Z3645⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3932,(R u65 Z129 65),(R u65 Z129 65)⟩,Z926,(R (R (R Z1734 u33 33) u36 36) u42 42),(R (R Z2800 u117 117) u120 120)⟩,⟨⟨(R u65 Z434 65),(R (R Z4164 u56 56) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1111 85),(R u37 Z1962 37),(R (R Z3179 u58 58) u64 64)⟩,⟨Z559,(R Z1339 u122 122),(R u101 Z2311 101),Z3449⟩,⟨Z756,Z1519,(R Z2459 u64 64),Z3722⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3960,(R u100 Z182 100),(R u100 Z182 100)⟩,Z969,(R u100 Z1796 100),(R u57 Z2925 57)⟩,⟨Z476,(R u85 Z1167 85),Z2026,(R (R Z3233 u59 59) u64 64)⟩,⟨Z605,Z1392,(R u106 Z2356 106),Z3519⟩,⟨Z783,Z1552,Z2541,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3866,(R u1 Z42 1),(R u1 Z42 1)⟩,Z811,Z1588,Z2636⟩,⟨⟨Z309,Z4049,Z309,Z309⟩,Z1017,(R u37 Z1875 37),(R u121 Z3036 121)⟩,⟨Z512,(R Z1233 u120 120),(R u106 Z2148 106),(R u124 Z3309 124)⟩,⟨Z671,(R u21 Z1452 21),Z2388,Z3596⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3896,(R u1 Z99 1),(R u1 Z99 1)⟩,Z894,(R (R Z1632 u28 28) u64 64),(R u124 (R u100 Z2687 100) 124)⟩,⟨⟨Z395,Z4131,Z395,Z395⟩,(R u21 Z1079 21),(R u101 Z1932 101),(R u57 Z3112 57)⟩,⟨Z544,Z1288,(R Z2217 u108 108),Z3372⟩,⟨Z714,Z1504,Z2417,Z3663⟩⟩,⟨⟨⟨Z146,Z3939,Z146,Z146⟩,(R Z932 u81 81),(R u106 (R u100 Z1752 100) 106),Z2823⟩,⟨(R u65 Z443 65),(R u21 Z1130 21),(R u37 Z1974 37),(R (R Z3184 u58 58) u64 64)⟩,⟨Z563,(R (R Z1363 u28 28) u59 59),(R u101 Z2320 101),Z3460⟩,⟨Z771,Z1533,Z2469,Z3746⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3972,(R u100 Z186 100),(R u100 Z186 100)⟩,Z980,(R u100 Z1800 100),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨Z488,Z1180,Z2046,Z3242⟩,⟨(R Z615 u108 108),Z1423,(R u106 Z2362 106),Z3545⟩,⟨Z789,Z1557,Z2579,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3875,(R u65 Z63 65),(R u65 Z63 65)⟩,Z815,Z1595,Z2643⟩,⟨⟨Z334,Z4058,Z334,Z334⟩,Z1038,(R u101 Z1891 101),(R u121 Z3040 121)⟩,⟨Z519,(R u57 Z1242 57),(R (R (R u106 Z2164 106) u108 108) u122 122),Z3321⟩,⟨Z678,(R u85 Z1475 85),Z2392,Z3616⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3909,(R u65 Z115 65),(R u65 Z115 65)⟩,Z899,Z1645,Z2753⟩,⟨⟨Z402,Z4140,Z402,Z402⟩,(R u21 Z1086 21),(R u101 Z1937 101),(R u121 Z3132 121)⟩,⟨Z548,(R Z1313 u58 58),(R Z2221 u108 108),Z3432⟩,⟨Z721,Z1511,Z2424,Z3670⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3945,(R Z164 u36 36),(R Z164 u36 36)⟩,Z941,(R u106 Z1756 106),Z2849⟩,⟨Z455,(R u21 Z1140 21),(R u101 Z1995 101),Z3200⟩,⟨(R Z586 u28 28),Z1369,Z2332,Z3500⟩,⟨Z775,Z1540,(R Z2482 u108 108),Z3760⟩⟩,⟨⟨⟨Z261,Z3979,Z261,Z261⟩,(R Z984 u81 81),(R Z1817 u97 97),(R u121 Z2938 121)⟩,⟨(R u106 Z495 106),Z1199,(R u100 Z2055 100),Z3258⟩,⟨Z622,(R u124 Z1430 124),Z2369,Z3566⟩,⟨Z793,Z1561,(R Z2591 u122 122),Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3825,(R u65 Z21 65),(R u65 Z21 65)⟩,Z804,Z1572,(R Z2615 u59 59)⟩,⟨⟨Z288,(R (R Z4030 u56 56) u120 120),Z288,Z288⟩,Z995,(R u100 Z1856 100),(R u121 Z2943 121)⟩,⟨(R u106 Z500 106),Z1216,(R u57 Z2083 57),Z3263⟩,⟨Z647,(R u124 Z1436 124),(R u106 Z2374 106),Z3574⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3880,(R u65 Z69 65),(R u65 Z69 65)⟩,Z820,Z1601,Z2651⟩,⟨⟨(R Z349 u69 69),Z4070,(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1907 37),(R u124 (R Z3100 u122 122) 124)⟩,⟨Z529,(R u121 Z1265 121),Z2170,Z3328⟩,⟨Z694,(R u85 Z1488 85),Z2409,Z3635⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3924,(R u65 Z126 65),(R u65 Z126 65)⟩,Z922,Z1654,Z2796⟩,⟨⟨(R u1 Z408 1),Z4152,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1107 85),(R u37 Z1959 37),(R u121 Z3150 121)⟩,⟨Z556,(R Z1336 u122 122),(R u101 Z2304 101),Z3439⟩,⟨Z747,Z1516,Z2435,Z3718⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3954,(R u100 Z177 100),(R u100 Z177 100)⟩,Z956,Z1785,(R (R Z2856 u117 117) u120 120)⟩,⟨Z470,(R u85 Z1158 85),Z2009,(R Z3210 u122 122)⟩,⟨Z592,Z1389,Z2345,Z3512⟩,⟨Z780,Z1547,(R u57 Z2490 57),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3841,(R u1 Z36 1),(R u1 Z36 1)⟩,Z808,Z1584,Z2630⟩,⟨⟨(R Z296 u69 69),Z4035,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1013 u28 28),(R (R u100 Z1868 100) u108 108),(R u124 (R u121 Z3027 121) 124)⟩,⟨(R u106 Z504 106),Z1225,(R u121 Z2102 121),Z3300⟩,⟨(R Z665 u69 69),Z1441,Z2383,Z3579⟩⟩,⟨⟨⟨Z88,Z3885,Z88,Z88⟩,Z824,(R (R Z1628 u28 28) u64 64),(R u124 (R u100 Z2681 100) 124)⟩,⟨⟨Z372,Z4078,Z372,Z372⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1911 37),Z3105⟩,⟨Z541,(R u121 Z1277 121),(R (R Z2194 u44 44) u59 59),Z3339⟩,⟨Z709,Z1500,Z2414,Z3649⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3933,(R u65 Z130 65),(R u65 Z130 65)⟩,Z927,(R u106 (R u100 Z1749 100) 106),(R (R Z2802 u117 117) u120 120)⟩,⟨⟨(R u65 Z437 65),Z4167,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1112 85),(R u37 Z1969 37),(R (R Z3180 u58 58) u64 64)⟩,⟨Z560,(R Z1340 u122 122),(R u101 Z2313 101),Z3454⟩,⟨Z760,Z1520,(R (R Z2460 u44 44) u64 64),Z3724⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3963,(R u100 Z183 100),(R u100 Z183 100)⟩,Z970,(R u100 Z1797 100),(R u57 Z2926 57)⟩,⟨(R Z481 u42 42),(R u85 Z1168 85),(R (R Z2034 u36 36) u56 56),(R (R Z3234 u59 59) u64 64)⟩,⟨Z612,Z1393,Z2358,Z3521⟩,⟨Z784,Z1553,(R Z2562 u58 58),Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3868,(R u1 Z43 1),(R u1 Z43 1)⟩,Z812,Z1589,Z2639⟩,⟨⟨Z331,Z4050,Z331,Z331⟩,Z1020,(R u37 Z1879 37),(R u121 Z3037 121)⟩,⟨Z515,(R Z1234 u120 120),(R u106 Z2150 106),(R Z3314 u120 120)⟩,⟨Z672,(R u21 Z1455 21),Z2389,Z3613⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3897,(R u1 Z102 1),(R u1 Z102 1)⟩,Z896,Z1636,(R u124 Z2688 124)⟩,⟨⟨Z399,Z4132,Z399,Z399⟩,(R u21 Z1080 21),(R u101 Z1933 101),(R u57 Z3117 57)⟩,⟨Z545,(R (R Z1310 u28 28) u58 58),(R Z2218 u108 108),Z3380⟩,⟨Z718,Z1506,Z2418,Z3665⟩⟩,⟨⟨⟨Z149,Z3940,Z149,Z149⟩,(R Z933 u81 81),(R u106 (R u100 Z1753 100) 106),Z2824⟩,⟨(R u65 Z446 65),(R u21 Z1131 21),(R u101 Z1985 101),Z3186⟩,⟨Z565,(R (R Z1364 u28 28) u59 59),(R u101 Z2322 101),Z3465⟩,⟨Z772,Z1536,Z2471,Z3756⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3973,(R u100 Z187 100),(R u100 Z187 100)⟩,Z981,(R u100 Z1801 100),(R u121 Z2935 121)⟩,⟨(R u106 Z489 106),Z1182,(R u100 Z2048 100),Z3245⟩,⟨(R Z616 u108 108),(R u124 Z1424 124),(R u106 Z2366 106),Z3546⟩,⟨Z790,Z1558,Z2580,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3876,(R u65 Z64 65),(R u65 Z64 65)⟩,Z816,Z1596,Z2644⟩,⟨⟨Z335,(R (R Z4061 u56 56) u120 120),Z335,Z335⟩,Z1039,(R u101 Z1895 101),(R u121 Z3041 121)⟩,⟨Z520,(R u57 Z1245 57),(R (R (R u106 Z2166 106) u108 108) u122 122),Z3322⟩,⟨Z681,(R u85 Z1481 85),Z2394,Z3618⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3914 u56 56) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,Z901,Z1647,Z2770⟩,⟨⟨Z403,(R (R Z4144 u56 56) u120 120),Z403,Z403⟩,(R u85 Z1103 85),(R u101 Z1939 101),(R u121 Z3137 121)⟩,⟨Z550,(R (R Z1314 u28 28) u58 58),Z2276,Z3433⟩,⟨Z723,Z1512,Z2425,Z3689⟩⟩,⟨⟨⟨Z172,Z3946,Z172,Z172⟩,Z944,Z1757,Z2850⟩,⟨Z459,(R u21 Z1142 21),(R u101 Z1996 101),(R Z3205 u122 122)⟩,⟨(R (R Z588 u28 28) u44 44),Z1370,Z2333,Z3505⟩,⟨Z776,Z1543,(R Z2483 u108 108),Z3762⟩⟩,⟨⟨⟨Z262,Z3980,Z262,Z262⟩,(R Z985 u81 81),(R u100 Z1845 100),(R u121 Z2939 121)⟩,⟨Z496,(R Z1205 u56 56),(R Z2061 u120 120),Z3259⟩,⟨(R Z639 u5 5),Z1431,Z2370,Z3568⟩,⟨Z794,Z1562,(R Z2593 u122 122),Z3817⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
