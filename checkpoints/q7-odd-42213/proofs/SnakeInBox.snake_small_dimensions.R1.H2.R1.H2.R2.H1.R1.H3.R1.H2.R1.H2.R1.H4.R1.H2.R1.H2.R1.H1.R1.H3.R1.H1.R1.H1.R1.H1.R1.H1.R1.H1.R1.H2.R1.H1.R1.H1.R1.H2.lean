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
private def s2728043 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293443) (lf 57349) (lf 57349)) (lf 18144022437905) (lf 12819341499) (lf 14967070875)) (node (node (lf 10268844169) (lf 3326271) (lf 10268844169) (lf 10268844169)) (lf 30239724216359) (lf 69823216607263) (lf 123709957996704)) (node (node (lf 10537312403) (lf 139647641436176) (lf 10537312403) (lf 10537312403)) (lf 15906218149) (lf 1630279) (lf 68726792429613)) (node (node (lf 88520954912905) (lf 123158187999296) (lf 88520954912905) (lf 88520954912905)) (lf 32988905898004) (lf 16040730831) (lf 8523833403))) (node (node (node (lf 10000343173) (lf 3178773) (lf 10000343173) (lf 10000343173)) (lf 88521357631641) (lf 35738221977629) (lf 53332690001999)) (node (node (lf 9961448981879765196806) (lf 3342667) (lf 9961448981879765196806) (lf 9961448981879765196806)) (lf 127005875364007) (lf 140200551866527) (lf 486445941139210276)) (node (node (lf 47830433718291) (lf 92369446043676) (lf 47830433718291) (lf 47830433718291)) (lf 11879702671) (lf 14027382981) (lf 140203773452495)) (node (node (lf 120407060603027) (lf 138553498501216) (lf 120407060603027) (lf 120407060603027)) (lf 30239925518358) (lf 123709085573265) (lf 141304224768237))) (node (node (node (lf 4765048839) (lf 3162407) (lf 4765048839) (lf 4765048839)) (lf 106113677861009) (lf 103916399665309) (lf 123710025195679)) (node (node (lf 7674566190327676371080) (lf 3211615) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 101716168335525) (lf 106115691421873) (lf 56631493189671)) (node (node (lf 87421443301523) (lf 123155906297886) (lf 87421443301523) (lf 87421443301523)) (lf 11215841098488869093392) (lf 1794255) (lf 2023635)) (node (lf 86322065875085) (lf 136901614297269) (lf 14161584277) (lf 141304358953199))) (node (node (node (lf 22541666164741) (lf 3309873) (lf 22541666164741) (lf 22541666164741)) (lf 10773132750418941878276) (lf 1564735) (lf 9371954918371161129118)) (node (node (lf 14161207443) (lf 3342703) (lf 14161207443) (lf 14161207443)) (lf 1532077) (lf 9445602264933595480224) (lf 57731273498665)) (node (node (lf 6715326495144419672198) (lf 117659824472116) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3557187603) (lf 13758931085) (lf 16577781975)) (node (lf 88521357615255) (lf 136901614182553) (lf 135804653068439) (lf 141304224751841)))) (node (node (node (node (lf 1106053) (lf 3178761) (lf 1106053) (lf 1106053)) (lf 53328528793617) (lf 16845889723) (lf 53332555816989)) (node (node (lf 9887797121270329483268) (lf 3227973) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 56628540203047) (lf 96114251522628260181950494) (lf 140752589553824)) (node (node (lf 10537345173) (lf 98966247473176) (lf 10537345173) (lf 10537345173)) (lf 3288719399) (lf 1468229558850871302) (lf 139104127590573)) (node (node (lf 828750302635278484) (lf 138551351017536) (lf 828750302635278484) (lf 828750302635278484)) (lf 101716973625493) (lf 13893165199) (lf 16980598971))) (node (node (node (lf 13221601413) (lf 3293461) (lf 13221601413) (lf 13221601413)) (lf 88521357598865) (lf 68723839311901) (lf 53332689936415)) (node (node (lf 113809185431687) (lf 3260753) (lf 113809185431687) (lf 113809185431687)) (lf 1035923583082487942) (lf 140200551768223) (lf 130307766132901)) (node (node (lf 30238247673863) (lf 117658213859356) (lf 30238247673863) (lf 30238247673863)) (lf 16040452263) (lf 127557309087940) (lf 139654017630382)) (node (node (lf 981886983952621714) (lf 136354743648356) (lf 981886983952621714) (lf 981886983952621714)) (lf 105015777091735) (lf 15101206673) (lf 140754468946108))) (node (node (node (lf 13355786375) (lf 3309863) (lf 13355786375) (lf 13355786375)) (lf 7084274890716363292816) (lf 106115557138589) (lf 140202833862863)) (node (node (lf 7674638256168252833928) (lf 3342691) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318121808009) (lf 141300197744801) (lf 468430992672604198)) (node (node (lf 100615985504407) (lf 138549069316126) (lf 100615985504407) (lf 100615985504407)) (lf 106114751783057) (lf 6241787981) (lf 2056371)) (node (lf 720662262378037388) (lf 101717107875993) (lf 14094467220) (lf 9445881521099734106334))) (node (node (node (lf 92918464454791) (lf 3227955) (lf 92918464454791) (lf 92918464454791)) (lf 125905692598437) (lf 35738356211759) (lf 53332690051105)) (node (node (lf 29138736029715) (lf 3309947) (lf 29138736029715) (lf 29138736029715)) (lf 3288703013) (lf 55530505150469) (lf 15638257893)) (node (node (lf 18143619768341) (lf 136351522422836) (lf 18143619768341) (lf 18143619768341)) (lf 12282405043) (lf 5436465223) (lf 141303956299961)) (node (lf 122606218076311) (lf 9150418326558640242840) (lf 1108003719927611542) (lf 1157564759124410592)))) (node (node (node (node (lf 1089541) (lf 3326217) (lf 1089541) (lf 1089541)) (lf 53328528777241) (lf 1548349) (lf 68725987057693)) (node (node (lf 95118293082253) (lf 3227975) (lf 95118293082253) (lf 95118293082253)) (lf 10847144912193109417990) (lf 106115691372719) (lf 15436906723)) (node (node (lf 99516339626117) (lf 123155503644696) (lf 99516339626117) (lf 99516339626117)) (lf 4228243495) (lf 13893165191) (lf 138554371571884)) (node (node (lf 1269787) (lf 126458199326806) (lf 1269787) (lf 1269787)) (lf 846776247694688404) (lf 8781650092566125265038) (lf 68727732019293))) (node (node (node (lf 7231862348606289805445) (lf 3326231) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 123705863954577) (lf 68723570745373) (lf 69825364451359)) (node (node (lf 113810124955783) (lf 3293523) (lf 113810124955783) (lf 113810124955783)) (lf 26940786663433) (lf 1581121) (lf 1062975421309026468)) (node (node (lf 47832446984211) (lf 1277980) (lf 47832446984211) (lf 47832446984211)) (lf 1450033) (lf 127557309087880) (lf 1007699)) (node (node (lf 51129505521685) (lf 138553901154406) (lf 51129505521685) (lf 51129505521685)) (lf 9076653869361651925158) (lf 5839151123) (lf 69827243663423))) (node (node (node (lf 13355901063) (lf 3244331) (lf 13355901063) (lf 13355901063)) (lf 1351717) (lf 139101174472861) (lf 122610245099679)) (node (node (lf 3422740499) (lf 3260781) (lf 3422740499) (lf 3422740499)) (lf 8560081976655523119240) (lf 106115557105825) (lf 9076870068535266394310)) (node (node (lf 118209782161559) (lf 105564391079976) (lf 118209782161559) (lf 118209782161559)) (lf 106114751733905) (lf 7315497029) (lf 1126035161941164210)) (node (lf 1302559) (lf 106115288703129) (lf 52232641470487) (lf 9445881518900173848766))) (node (node (node (lf 11342520455) (lf 3244349) (lf 11342520455) (lf 11342520455)) (lf 99517413499013) (lf 69823350956079) (lf 436900847076114464)) (node (node (lf 29138736029701) (lf 92368640737296) (lf 29138736029701) (lf 29138736029701)) (lf 7315234853) (lf 13758931077) (lf 15638257833)) (node (node (lf 144128933447761928) (lf 123157516910646) (lf 144128933447761928) (lf 144128933447761928)) (lf 12282388627) (lf 6375989319) (lf 140754200477880)) (node (lf 8191075032088930599054) (lf 4228358203) (lf 6241869907) (lf 1157563659344150720)))) (node (node (node (node (lf 1409392645) (lf 3162383) (lf 1409392645) (lf 1409392645)) (lf 35736342700049) (lf 33539064504349) (lf 1826911)) (node (node (lf 112711552966797) (lf 3195211) (lf 112711552966797) (lf 112711552966797)) (lf 100616656707719) (lf 140200686117039) (lf 59930162274341)) (node (node (lf 6641530511650192507012) (lf 136349643374616) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 7449600047) (lf 127008023109831) (lf 1648386740300070990)) (node (node (lf 10404369013426366930962) (lf 125359358771296) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 30239992635415) (lf 12396644407632502292496) (lf 68727664902236))) (node (node (node (lf 4764803079) (lf 3178789) (lf 4764803079) (lf 4764803079)) (lf 123705863938201) (lf 95509714830349899516968988) (lf 105785658228184424664121374)) (node (node (lf 44533509398537) (lf 3277149) (lf 44533509398537) (lf 44533509398537)) (lf 468396903785332744) (lf 35738289143856) (lf 61029942616103)) (node (node (lf 47832446984199) (lf 98966650126366) (lf 47832446984199) (lf 47832446984199)) (lf 35737416605737) (lf 745551) (lf 679987)) (node (node (lf 3394345040695296950284) (lf 2080894) (lf 3394345040695296950284) (lf 3394345040695296950284)) (lf 9076653868811560468630) (lf 1728659) (lf 69827176546366))) (node (node (node (lf 13745036271623) (lf 3178801) (lf 13745036271623) (lf 13745036271623)) (lf 55528894308389) (lf 139100905906333) (lf 140202699579551)) (node (node (lf 10403094675) (lf 3211631) (lf 10403094675) (lf 10403094675)) (lf 483373) (lf 141300197695649) (lf 9076870068535266164902)) (node (node (lf 100615985488007) (lf 138549740404776) (lf 100615985488007) (lf 100615985488007)) (lf 864788446778294416) (lf 14027432133) (lf 16712130743)) (node (lf 3468132018089646800910) (lf 136901614280857) (lf 51682885648406) (lf 141304359002305))) (node (node (node (lf 92919001325701) (lf 3211583) (lf 92919001325701) (lf 92919001325701)) (lf 1026915284316102788) (lf 69823216705567) (lf 123710025113761)) (node (node (lf 86321931657363) (lf 117657408552976) (lf 86321931657363) (lf 86321931657363)) (lf 11879686285) (lf 15369609413) (lf 16712016041)) (node (node (lf 17593863929864) (lf 136351656640566) (lf 17593863929864) (lf 17593863929864)) (lf 33538661720085) (lf 7449731087) (lf 8523849851)) (node (lf 1318945) (lf 4228341811) (lf 6376087579) (lf 3227907))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 155653) (lf 155653)) (lf 35736342749209) (lf 12685107355) (lf 16846119067)) (node (node (lf 11342585993) (lf 3350935) (lf 11342585993) (lf 11342585993)) (lf 30239321546759) (lf 96111964126363120197550110) (lf 140752589668512)) (node (node (lf 12147925139) (lf 85772107743256) (lf 12147925139) (lf 12147925139)) (lf 15906349229) (lf 56630687948871) (lf 1639370194458083372)) (node (node (lf 101715631349909) (lf 125357211287616) (lf 101715631349909) (lf 101715631349909)) (lf 99517816152213) (lf 14027448463) (lf 13946306041455445753914))) (node (node (node (lf 11074084997) (lf 3195157) (lf 11074084997) (lf 11074084997)) (lf 88521357631633) (lf 68723839311925) (lf 69825498701911)) (node (node (lf 9961593105863934074886) (lf 3178833) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 127005338427527) (lf 105015642808479) (lf 130307497681093)) (node (node (lf 17044108140551) (lf 98966515908636) (lf 17044108140551) (lf 17044108140551)) (lf 16040468655) (lf 15637995717) (lf 140203773452463)) (node (node (lf 120409073901723) (lf 139653010145376) (lf 120409073901723) (lf 120409073901723)) (lf 34088551759894) (lf 15101206733) (lf 141304224653501))) (node (node (node (lf 9597689991) (lf 3211559) (lf 9597689991) (lf 9597689991)) (lf 123705863905425) (lf 139100906021045) (lf 123710025162959)) (node (node (lf 7674638247921714299016) (lf 3277151) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 92919941079177) (lf 106115691421857) (lf 61029808136231)) (node (node (lf 100615582834835) (lf 125354929586206) (lf 100615582834835) (lf 100615582834835)) (lf 11215908654132681342992) (lf 14631420108) (lf 2023603)) (node (lf 103914386186381) (lf 106115288719529) (lf 1720516) (lf 141304358887647))) (node (node (node (lf 22541666230281) (lf 3326257) (lf 22541666230281) (lf 22541666230281)) (lf 10773348923201055662084) (lf 35738356244535) (lf 9371950412022486253726)) (node (node (lf 7748434236364146507923) (lf 3252619) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1532079) (lf 9445602264933327044768) (lf 66527500754985)) (node (node (lf 7895918115861830975622) (lf 123157382692916) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3959873587) (lf 15906480269) (lf 16577781943)) (node (lf 122606352326807) (lf 7084382990303170461848) (lf 1108007568553951430) (lf 141304224751809)))) (node (node (node (node (lf 1204357) (lf 3211529) (lf 1204357) (lf 1204357)) (lf 53330676293663) (lf 12550824091) (lf 68725718605853)) (node (node (lf 9887797121271134814221) (lf 3260741) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 56628540137479) (lf 106115691405495) (lf 6913040483)) (node (node (lf 99516071190661) (lf 100065759117336) (lf 99516071190661) (lf 99516071190661)) (lf 4228259887) (lf 1468229559387742214) (lf 130307497500845)) (node (node (lf 828746454143238280) (lf 139650862661696) (lf 828746454143238280) (lf 828746454143238280)) (lf 846777897163571364) (lf 16040845519) (lf 17114816731))) (node (node (node (lf 11074183301) (lf 3211543) (lf 11074183301) (lf 11074183301)) (lf 106113677910169) (lf 33538661785629) (lf 69825498701855)) (node (node (lf 96217938927759) (lf 3293521) (lf 96217938927759) (lf 96217938927759)) (lf 1384489) (lf 7084410014100092207262) (lf 1062977070778040516)) (node (node (lf 47830433718279) (lf 123155772080156) (lf 47830433718279) (lf 47830433718279)) (lf 16040583343) (lf 114362498449544) (lf 131407076245678)) (node (node (lf 1286173) (lf 138553766936676) (lf 1286173) (lf 1286173)) (lf 101717107859607) (lf 1008921229322190992) (lf 139105000063164))) (node (node (node (lf 10134610055) (lf 3326247) (lf 10134610055) (lf 10134610055)) (lf 8264866511433774596240) (lf 139101174472885) (lf 123710025097375)) (node (node (lf 1543675923) (lf 3178861) (lf 1543675923) (lf 1543675923)) (lf 128104447385737) (lf 106115557171377) (lf 495453140528185382)) (node (node (lf 118208171548823) (lf 139648580960286) (lf 118208171548823) (lf 118208171548823)) (lf 106114751766697) (lf 7315529805) (lf 1859795)) (node (lf 846764701413228692) (lf 136901614297257) (lf 1605780) (lf 9445881521099734106302))) (node (node (node (lf 9731907719) (lf 3277107) (lf 9731907719) (lf 9731907719)) (lf 99517145063557) (lf 35738356211743) (lf 53332555735073)) (node (node (lf 29139004465171) (lf 83572547584016) (lf 29139004465171) (lf 29139004465171)) (lf 4094042157) (lf 178125984538628) (lf 128108608659625)) (node (node (lf 13745439023113) (lf 139650057355316) (lf 13745439023113) (lf 13745439023113)) (lf 12550840499) (lf 6376005711) (lf 141303956185273)) (node (lf 122606218076303) (lf 9150449853405433495704) (lf 1108007568553853078) (lf 1157564759124410560)))) (node (node (node (node (lf 1409359877) (lf 3178765) (lf 1409359877) (lf 1409359877)) (lf 35736342732817) (lf 35738222026805) (lf 68725718491165)) (node (node (lf 112710479126669) (lf 3293511) (lf 112710479126669) (lf 112710479126669)) (lf 100617059377319) (lf 106115691372703) (lf 1876069)) (node (node (lf 10537312389) (lf 125354526933016) (lf 10537312389) (lf 10537312389)) (lf 3154436111) (lf 15503909063) (lf 1957999)) (node (node (lf 10404224882845128286226) (lf 1753174) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 846777897163456660) (lf 1712209) (lf 68727732019261))) (node (node (node (lf 1105927) (lf 3195163) (lf 1105927) (lf 1105927)) (lf 123708011454623) (lf 95507501207548606221221916) (lf 69825364418639)) (node (node (lf 113811198828687) (lf 3178845) (lf 113811198828687) (lf 113811198828687)) (lf 26940786647049) (lf 35738356260897) (lf 1062977070777794724)) (node (node (lf 30238650327047) (lf 138548935098396) (lf 30238650327047) (lf 30238650327047)) (lf 35737416622121) (lf 127557309071496) (lf 1007667)) (node (node (lf 51131384602653) (lf 139653412798566) (lf 51131384602653) (lf 51131384602653)) (lf 9076653869361651925142) (lf 1522266157846519826) (lf 69827243532351))) (node (node (node (lf 13356032135) (lf 3260715) (lf 13356032135) (lf 13356032135)) (lf 29140078370853) (lf 103915996946589) (lf 140202699612319)) (node (node (lf 5570224147) (lf 3309933) (lf 5570224147) (lf 5570224147)) (lf 8560118005452542083208) (lf 141300197728433) (lf 9076870068535266394278)) (node (node (lf 100615985488019) (lf 117659019165736) (lf 100615985488019) (lf 100615985488019)) (lf 864788446912544936) (lf 7315628109) (lf 17114800375)) (node (lf 34636831121431) (lf 136902151184565) (lf 47834326425623) (lf 9408965512754617893054))) (node (node (node (lf 84122371432581) (lf 3277117) (lf 84122371432581) (lf 84122371432581)) (lf 125906229502117) (lf 69823350956063) (lf 53332622835744)) (node (node (lf 29139004465157) (lf 98965710602256) (lf 29139004465157) (lf 29139004465157)) (lf 7315365933) (lf 1876165) (lf 16712016101)) (node (node (lf 17593863946260) (lf 125356540198966) (lf 17593863946260) (lf 17593863946260)) (lf 1482805) (lf 7449731143) (lf 136905708339384)) (node (lf 8191210140627843104918) (lf 4094124083) (lf 8255152219) (lf 3162371)))) (node (node (node (node (lf 2483200005) (lf 3211535) (lf 2483200005) (lf 2483200005)) (lf 53328528744465) (lf 68723570860085) (lf 53332690034775)) (node (node (lf 918828891648401540) (lf 3244363) (lf 918828891648401540) (lf 918828891648401540)) (lf 127005875314855) (lf 140200686117023) (lf 486445941139456068)) (node (node (lf 1237015) (lf 138548666662936) (lf 1237015) (lf 1237015)) (lf 4058562945784431820814) (lf 127007486173319) (lf 1648386740300070958)) (node (node (lf 87421711769747) (lf 126458870415456) (lf 87421711769747) (lf 87421711769747)) (lf 34638307581975) (lf 1513254010252525584) (lf 68727664902204))) (node (node (node (lf 1543626759) (lf 3195173) (lf 1543626759) (lf 1543626759)) (lf 106113677893777) (lf 106115557187765) (lf 105785658223678075989245982)) (node (node (lf 2951623176328392572936) (lf 3293533) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 468400752277372936) (lf 35738289143840) (lf 57731273252903)) (node (node (lf 84022336846697872777953286) (lf 100066161770526) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 26941055115281) (lf 181425459019852) (lf 67076786634802)) (node (node (lf 3394471143134332141588) (lf 139654620758136) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 106115288719541) (lf 14698602707) (lf 69827176415294))) (node (node (node (lf 22541129293831) (lf 3211569) (lf 22541129293831) (lf 22541129293831)) (lf 55528088969221) (lf 7084401006900703232156) (lf 140202699514015)) (node (node (lf 12013707411) (lf 3244399) (lf 12013707411) (lf 12013707411)) (lf 483375) (lf 7121298999747529801888) (lf 9076870067985174806694)) (node (node (lf 118208171532423) (lf 139649252048936) (lf 118208171532423) (lf 118208171532423)) (lf 1466419) (lf 15906513101) (lf 17114783975)) (node (lf 3468267126628559306774) (lf 106115288604825) (lf 47834259308566) (lf 141304358969569))) (node (node (node (lf 10268778629) (lf 3244351) (lf 10268778629) (lf 10268778629)) (lf 1026919682362613892) (lf 34638307647519) (lf 141302345490593)) (node (node (lf 99516071190675) (lf 123154966773776) (lf 99516071190675) (lf 99516071190675)) (lf 15906250925) (lf 13758931077) (lf 1117020816129425576)) (node (node (lf 88520954929301) (lf 138550679928886) (lf 88520954929301) (lf 88520954929301)) (lf 32988906012708) (lf 4058707078566841466894) (lf 8389615707)) (node (lf 18144022470681) (lf 4228341787) (lf 4501428942933745877018) (lf 3252619))))) (node (node (node (node (node (lf 155655) (lf 3326211) (lf 155655) (lf 155655)) (lf 53328528793625) (lf 16845873339) (lf 1126021967331868826)) (node (node (lf 11342651529) (lf 3178821) (lf 11342651529) (lf 11342651529)) (lf 56628540153895) (lf 96114251527134608856891438) (lf 1153045214564843680)) (node (node (lf 86321931657349) (lf 86871619387416) (lf 86321931657349) (lf 86321931657349)) (lf 15906218125) (lf 56630687883271) (lf 1639378441399271468)) (node (node (lf 6789122479188201341064) (lf 126456722931776) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103916265447589) (lf 14966972615) (lf 17114833147))) (node (node (node (lf 13221568645) (lf 3227925) (lf 13221568645) (lf 13221568645)) (lf 106113677910173) (lf 35738221912093) (lf 53332690001951)) (node (node (lf 9961593105864873598982) (lf 3211601) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 127005875298439) (lf 140200551833775) (lf 130307497681061)) (node (node (lf 30238650343447) (lf 100066027552796) (lf 30238650343447) (lf 30238650343447)) (lf 12819226791) (lf 15638077637) (lf 131407143362735)) (node (node (lf 837756402579759250) (lf 126459138850916) (lf 837756402579759250) (lf 837756402579759250)) (lf 101717107957927) (lf 14027432081) (lf 140754468946156))) (node (node (node (lf 10134560903) (lf 3227943) (lf 10134560903) (lf 10134560903)) (lf 123708011454617) (lf 139100906021021) (lf 140202833862871)) (node (node (lf 7674638256168252850316) (lf 3293535) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 101716168335497) (lf 106115691323553) (lf 495453140528414790)) (node (node (lf 118207768879251) (lf 126454441230366) (lf 118207768879251) (lf 118207768879251)) (lf 106114751783081) (lf 1679437) (lf 2056419)) (node (lf 103914654638229) (lf 106115288719513) (lf 1720468) (lf 141304358887615))) (node (node (node (lf 9740061023700435124228) (lf 3162419) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 99517413531813) (lf 35738356244511) (lf 1843297)) (node (node (lf 1220629) (lf 3187075) (lf 1220629) (lf 1220629)) (lf 12483674284) (lf 9445602263833815416992) (lf 66527500738601)) (node (node (lf 7896026205551422750854) (lf 126455917625396) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 3691405331) (lf 1062963875027648652) (lf 16577650871)) (node (lf 87421577519247) (lf 9150449853405433594024) (lf 999917328870719638) (lf 141304224555201)))) (node (node (node (node (lf 1204359) (lf 3227913) (lf 1204359) (lf 1204359)) (lf 18143888220177) (lf 16845856923) (lf 68725987057741)) (node (node (lf 9887797121271134789636) (lf 3293509) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 10846928735012546469894) (lf 106115691405471) (lf 194620404039779)) (node (node (lf 10268876933) (lf 105563317338136) (lf 10268876933) (lf 10268876933)) (lf 3288719375) (lf 14430101703) (lf 139104127393965)) (node (node (lf 828750302635278472) (lf 123159664394326) (lf 828750302635278472) (lf 828750302635278472)) (lf 846777897163571348) (lf 14966972559) (lf 17114816699))) (node (node (node (lf 13221666949) (lf 3277079) (lf 13221666949) (lf 13221666949)) (lf 123705863954585) (lf 68723570810925) (lf 69825364451415)) (node (node (lf 113810124972175) (lf 3162451) (lf 113810124972175) (lf 113810124972175)) (lf 26940786663461) (lf 9371810785588751548590) (lf 1062977070778040484)) (node (node (lf 47832447000599) (lf 125354795368476) (lf 47832447000599) (lf 47832447000599)) (lf 16040452239) (lf 1044949476048404616) (lf 139654017433774)) (node (node (lf 33537319477275) (lf 139653278580836) (lf 33537319477275) (lf 33537319477275)) (lf 105015642742935) (lf 1728595) (lf 140754468831420))) (node (node (node (lf 11208351879) (lf 3162411) (lf 11208351879) (lf 11208351879)) (lf 8265006124671624773784) (lf 106115557073053) (lf 140202833862815)) (node (node (lf 1812111379) (lf 3195245) (lf 1812111379) (lf 1812111379)) (lf 6789194545579406164104) (lf 106115557171361) (lf 128108608413863)) (node (node (lf 100615582834823) (lf 98967321215016) (lf 100615582834823) (lf 100615582834823)) (lf 97318390276241) (lf 5436448781) (lf 1859763)) (node (lf 846764701413228684) (lf 136901614297241) (lf 1761367) (lf 9445881521099733975230))) (node (node (node (lf 92919001325703) (lf 3178813) (lf 92919001325703) (lf 92919001325703)) (lf 125906229469349) (lf 69823350956087) (lf 53332622934096)) (node (node (lf 15944596496389) (lf 85771570872336) (lf 15944596496389) (lf 15944596496389)) (lf 7315267629) (lf 1679557) (lf 16712016103)) (node (node (lf 18143619768329) (lf 105565330604086) (lf 18143619768329) (lf 18143619768329)) (lf 12148170899) (lf 7449747535) (lf 140754200477928)) (node (lf 122608365592731) (lf 9150449853405299277976) (lf 1794139) (lf 1157564759124213952)))) (node (node (node (node (lf 2483101701) (lf 3195149) (lf 2483101701) (lf 2483101701)) (lf 53328528777233) (lf 35738222026781) (lf 12839366271999406604316)) (node (node (lf 95118293049477) (lf 3342663) (lf 95118293049477) (lf 95118293049477)) (lf 96218610196615) (lf 140200686117047) (lf 59930162520133)) (node (node (lf 12147990677) (lf 126454038577176) (lf 12147990677) (lf 12147990677)) (lf 7449468967) (lf 14430036103) (lf 69826438291535)) (node (node (lf 10404368998033204142098) (lf 138552827412566) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1499191) (lf 53331750412305) (lf 68727731888189))) (node (node (node (lf 1543577607) (lf 3277083) (lf 1543577607) (lf 1543577607)) (lf 88521223381137) (lf 95509714830349899919622172) (lf 52232641437727)) (node (node (lf 927837190414786694) (lf 3195229) (lf 927837190414786694) (lf 927837190414786694)) (lf 57727649128457) (lf 35738356162593) (lf 1892455)) (node (node (lf 47830836371463) (lf 139648446742556) (lf 47830836371463) (lf 47830836371463)) (lf 26941189333009) (lf 647245) (lf 811091)) (node (node (lf 51129237020685) (lf 2031736) (lf 51129237020685) (lf 51129237020685)) (lf 9076626847213796245654) (lf 1761491) (lf 69826438225983))) (node (node (node (lf 7305658333200028598407) (lf 3309867) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 55528357437477) (lf 139100905971885) (lf 140202699579599)) (node (node (lf 3025491222364862709779) (lf 3342701) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 8560118009301034123400) (lf 141300197728417) (lf 8781695141208057757862)) (node (node (lf 118208171532435) (lf 123156577386536) (lf 118208171532435) (lf 118208171532435)) (lf 864788446912544912) (lf 6241755149) (lf 16712130791)) (node (lf 52231030431767) (lf 101716973658265) (lf 52232641372183) (lf 141304359002361))) (node (node (node (lf 92918464454789) (lf 3309885) (lf 92918464454789) (lf 92918464454789)) (lf 125906229436549) (lf 34638576148511) (lf 53332488618016)) (node (node (lf 10182728842672787832836) (lf 100065222246416) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 11879686309) (lf 1613957) (lf 136904835899561)) (node (node (lf 13745371906056) (lf 126456051843126) (lf 13745371906056) (lf 13745371906056)) (lf 33538661834789) (lf 5302181903) (lf 140754200363192)) (node (lf 8191210140627843104910) (lf 4094124059) (lf 6241869851) (lf 3187075)))) (node (node (node (node (lf 4630683653) (lf 3244303) (lf 4630683653) (lf 4630683653)) (lf 53330676293657) (lf 68723570860061) (lf 69825498701915)) (node (node (lf 918828892453707908) (lf 3260747) (lf 918828892453707908) (lf 918828892453707908)) (lf 127004935774343) (lf 105015911309471) (lf 486445941139456036)) (node (node (lf 17044108140563) (lf 139648178307096) (lf 17044108140563) (lf 17044108140563)) (lf 11879702695) (lf 127008023044231) (lf 1648378493358686254)) (node (node (lf 102815008792731) (lf 1835104) (lf 102815008792731) (lf 102815008792731)) (lf 34088551858214) (lf 15101206735) (lf 68727664771132))) (node (node (node (lf 2617434119) (lf 3227941) (lf 2617434119) (lf 2617434119)) (lf 123705863938193) (lf 106115557187741) (lf 123710025195735)) (node (node (lf 114910844559501) (lf 3342685) (lf 114910844559501) (lf 114910844559501)) (lf 468400752277356552) (lf 35738289045536) (lf 61029808365639)) (node (node (lf 84023517438318590189256710) (lf 105563719991326) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 35737416605713) (lf 1695949) (lf 2056439)) (node (node (lf 3394471143134332092428) (lf 139654889193596) (lf 3394471143134332092428) (lf 3394471143134332092428)) (lf 101717107974313) (lf 14430134419) (lf 69826371108926))) (node (node (node (lf 22541666164743) (lf 3244337) (lf 22541666164743) (lf 22541666164743)) (lf 55528894341157) (lf 9298023808194401632412) (lf 9371954918371161194702)) (node (node (lf 14161191059) (lf 3285391) (lf 14161191059) (lf 14161191059)) (lf 163831125229612) (lf 9445602264933595545776) (lf 1908841)) (node (node (lf 118209782210711) (lf 100067638165556) (lf 118209782210711) (lf 118209782210711)) (lf 3691421747) (lf 14027432077) (lf 17114783959)) (node (lf 3468267126628559306766) (lf 136902151184553) (lf 51682885550102) (lf 141304358969537))) (node (node (node (lf 11342520453) (lf 3277119) (lf 11342520453) (lf 11342520453)) (lf 1026919682631049348) (lf 69823216672815) (lf 141302345375905)) (node (node (lf 10268876947) (lf 125353990062096) (lf 10268876947) (lf 10268876947)) (lf 12684992677) (lf 125907840311429) (lf 1941613)) (node (node (lf 101715094462613) (lf 139650191573046) (lf 101715094462613) (lf 101715094462613)) (lf 32988906012692) (lf 14027448519) (lf 8389615675)) (node (lf 35736342749213) (lf 8254906427) (lf 14967070931) (lf 3260675))))) (node (node (node (node (node (lf 141838207991812) (lf 3350935) (lf 141838207991812) (lf 141838207991812)) (lf 35736342749201) (lf 12819325083) (lf 68725987057755)) (node (node (lf 42333143932933) (lf 3195205) (lf 42333143932933) (lf 42333143932933)) (lf 56627600613383) (lf 96114251527134608856825886) (lf 1153045214564843680)) (node (node (lf 99516339658901) (lf 92369177608216) (lf 99516339658901) (lf 99516339658901)) (lf 1433647) (lf 1468220762757849094) (lf 139104127590605)) (node (node (lf 720660063086346376) (lf 1572928) (lf 720660063086346376) (lf 720660063086346376)) (lf 103916265447573) (lf 16040714439) (lf 16980599003))) (node (node (node (lf 11074117765) (lf 3277077) (lf 11074117765) (lf 11074117765)) (lf 123705863954589) (lf 68723839311917) (lf 69825498701903)) (node (node (lf 87420906365063) (lf 3244369) (lf 87420906365063) (lf 87420906365063)) (lf 819750800968704134) (lf 140200551833759) (lf 130307766132933)) (node (node (lf 47830836387863) (lf 105563585773596) (lf 47830836387863) (lf 47830836387863)) (lf 11745419407) (lf 14027366537) (lf 140203773255855)) (node (node (lf 981886983818403986) (lf 1867876) (lf 981886983818403986) (lf 981886983818403986)) (lf 101717107957911) (lf 123709085556881) (lf 1153060609606910140))) (node (node (node (lf 11208302727) (lf 3260711) (lf 11208302727) (lf 11208302727)) (lf 123708011454609) (lf 106115557138605) (lf 123710025162911)) (node (node (lf 7674638256168252850312) (lf 3318163) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 128105521160359) (lf 141300197744817) (lf 495453140528414758)) (node (node (lf 87421443301511) (lf 1294366) (lf 87421443301511) (lf 87421443301511)) (lf 97318524493969) (lf 5436448837) (lf 2056403)) (node (lf 6936696433977169445004) (lf 136902151184567) (lf 14094467220) (lf 140204578824383))) (node (node (node (lf 84122371432583) (lf 3195187) (lf 84122371432583) (lf 84122371432583)) (lf 95119098552453) (lf 69823350956091) (lf 53332690051153)) (node (node (lf 15944596496403) (lf 3219847) (lf 15944596496403) (lf 15944596496403)) (lf 1417261) (lf 1613893) (lf 136904835916005)) (node (node (lf 1253401) (lf 1474612) (lf 1253401) (lf 1253401)) (lf 11289668611578937106450) (lf 1695823) (lf 2039929)) (node (lf 105014032031895) (lf 9150449853405433594008) (lf 1108007568553951382) (lf 141303956119745)))) (node (node (node (node (lf 9798992004) (lf 3293449) (lf 9798992004) (lf 9798992004)) (lf 35736342732825) (lf 9224227824150620029082) (lf 53332555702301)) (node (node (lf 86321394720901) (lf 3342661) (lf 86321394720901) (lf 86321394720901)) (lf 10847144907794660253702) (lf 140200686117051) (lf 15504023779)) (node (node (lf 12147957909) (lf 117657945423896) (lf 12147957909) (lf 12147957909)) (lf 7449485359) (lf 15503843527) (lf 130307430383788)) (node (node (lf 828750302635262088) (lf 125358687682646) (lf 828750302635262088) (lf 828750302635262088)) (lf 828761849185206420) (lf 16040714383) (lf 2072701))) (node (node (node (lf 13221798021) (lf 3293463) (lf 13221798021) (lf 13221798021)) (lf 106113677910161) (lf 68723570810909) (lf 52232909938719)) (node (node (lf 96217938911367) (lf 3277139) (lf 96217938911367) (lf 96217938911367)) (lf 22542605918217) (lf 9371810785588751483038) (lf 1044961022799544484)) (node (node (lf 30238650327059) (lf 126454307012636) (lf 30238650327059) (lf 30238650327059)) (lf 8781505959783715618958) (lf 127556637982856) (lf 1007715)) (node (node (lf 33537319477269) (lf 1884262) (lf 33537319477269) (lf 33537319477269)) (lf 7010591510958326464662) (lf 6107619411) (lf 2089087))) (node (node (node (lf 11208417415) (lf 3195179) (lf 11208417415) (lf 11208417415)) (lf 8265006124671624773776) (lf 139101174472877) (lf 140202699612375)) (node (node (lf 5570207763) (lf 3244397) (lf 5570207763) (lf 5570207763)) (lf 8560118009301034123428) (lf 141300197728441) (lf 127008828350631)) (node (node (lf 118207768879239) (lf 100066832859176) (lf 118207768879239) (lf 118207768879239)) (lf 106114751766673) (lf 6241755205) (lf 1728691)) (node (lf 846764701413179532) (lf 106115288703145) (lf 52232641470535) (lf 9445881521099197104318))) (node (node (node (lf 10268778631) (lf 3195197) (lf 10268778631) (lf 10268778631)) (lf 125905424130181) (lf 35738356146207) (lf 53332622934048)) (node (node (lf 29139004497941) (lf 86871082516496) (lf 29139004497941) (lf 29139004497941)) (lf 4094009381) (lf 15369609413) (lf 136904835915945)) (node (node (lf 18143619751945) (lf 117659958689846) (lf 18143619751945) (lf 18143619751945)) (lf 12550856883) (lf 5436465167) (lf 1153058410315186360)) (node (lf 7010483411371519295630) (lf 1531963) (lf 6376104027) (lf 1157564758855778496)))) (node (node (node (node (lf 4630585349) (lf 3260685) (lf 4630585349) (lf 4630585349)) (lf 53330676293661) (lf 68723839311931) (lf 12839492372788972978204)) (node (node (lf 112710479093893) (lf 3162443) (lf 112710479093893) (lf 112710479093893)) (lf 127005338443943) (lf 106115691307167) (lf 59930162520101)) (node (node (lf 12147925125) (lf 1245208) (lf 12147925125) (lf 12147925125)) (lf 4228243471) (lf 15503777927) (lf 69826438291503)) (node (node (lf 10404369013426501156891) (lf 139652339056726) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 34638307680279) (lf 53331750395921) (lf 68726792364093))) (node (node (node (lf 2617319431) (lf 3293467) (lf 2617319431) (lf 2617319431)) (lf 106113677893785) (lf 95509714816837451367415836) (lf 69825364418591)) (node (node (lf 1187857) (lf 3244381) (lf 1187857) (lf 1187857)) (lf 468400752277372964) (lf 292768064666468384) (lf 61029942616135)) (node (node (lf 47832447049751) (lf 92369580261406) (lf 47832447049751) (lf 47832447049751)) (lf 35737416622097) (lf 745549) (lf 811059)) (node (node (lf 51131384569877) (lf 2064508) (lf 51131384569877) (lf 51131384569877)) (lf 9076653869361651826838) (lf 1794259) (lf 69827176546398))) (node (node (node (lf 1122313) (lf 3326251) (lf 1122313) (lf 1122313)) (lf 29139809902597) (lf 139100905971869) (lf 122609976598687)) (node (node (lf 10134659219) (lf 3162479) (lf 10134659219) (lf 10134659219)) (lf 8560118009301034107016) (lf 141300197695665) (lf 9076843046387410583718)) (node (node (lf 118209782145171) (lf 1376296) (lf 118209782145171) (lf 118209782145171)) (lf 864788446912512144) (lf 3984911095072614285324) (lf 16712130775)) (node (lf 2287540397372235497486) (lf 136901614280873) (lf 51682885648454) (lf 141304359002337))) (node (node (node (lf 9731907717) (lf 3326269) (lf 9731907717) (lf 9731907717)) (lf 810742502202318980) (lf 69823216705591) (lf 141302345490641)) (node (node (lf 10182836931262867980292) (lf 105562780467216) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 12685025453) (lf 15369543813) (lf 15638241449)) (node (node (lf 17593863946248) (lf 1490998) (lf 17593863946248) (lf 17593863946248)) (lf 29140480991253) (lf 7449862223) (lf 2056315)) (node (lf 8191210140627843072142) (lf 8254890043) (lf 6376087635) (lf 3195139)))) (node (node (node (node (lf 2508919334607006007301) (lf 3260687) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 53330676293649) (lf 35738221977645) (lf 53332690034719)) (node (node (lf 43432789811215) (lf 3293515) (lf 43432789811215) (lf 43432789811215)) (lf 100617059360903) (lf 140200551866551) (lf 468429893160960036)) (node (node (lf 30238247673875) (lf 86871887822876) (lf 30238247673875) (lf 30238247673875)) (lf 12819243183) (lf 1035945575865442438) (lf 1648386740299874350)) (node (node (lf 120407194837147) (lf 136354475212896) (lf 120407194837147) (lf 120407194837147)) (lf 34088551858198) (lf 14027448465) (lf 68726725247036))) (node (node (node (lf 4764917767) (lf 3309861) (lf 4764917767) (lf 4764917767)) (lf 123708011454621) (lf 139101174472891) (lf 140202833862875)) (node (node (lf 6493974569610265067656) (lf 3162463) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 97318121824421) (lf 35738154827808) (lf 61029808365607)) (node (node (lf 84023517546408279781031942) (lf 117658348077086) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 35737416572945) (lf 1794253) (lf 2023651)) (node (lf 88521223397525) (lf 101717107974297) (lf 14698569875) (lf 141304358985967))) (node (node (node (lf 13745036271621) (lf 3260721) (lf 13745036271621) (lf 13745036271621)) (lf 55528894275589) (lf 9298010295745849426076) (lf 8265145767599913156766)) (node (node (lf 10403111059) (lf 3309935) (lf 10403111059) (lf 10403111059)) (lf 1433773) (lf 9445602264933595545760) (lf 66527500755045)) (node (node (lf 118209782145159) (lf 105565196386356) (lf 118209782145159) (lf 118209782145159)) (lf 3959857203) (lf 15906480325) (lf 17114783927)) (node (lf 3468267126628559273998) (lf 136902151184537) (lf 118211661586583) (lf 141304358772929))) (node (node (node (lf 92919001391241) (lf 3309887) (lf 92919001391241) (lf 92919001391241)) (lf 1368103) (lf 69823216672799) (lf 140752589668560)) (node (node (lf 99516339626131) (lf 1179664) (lf 99516339626131) (lf 99516339626131)) (lf 11611185293) (lf 15369543813) (lf 68726792429645)) (node (node (lf 88520954929289) (lf 117660629778496) (lf 88520954929289) (lf 88520954929289)) (lf 29140413874196) (lf 14966989007) (lf 8523833435)) (node (lf 53328528793629) (lf 4501284810151336230938) (lf 16846151899) (lf 3285391))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x7f44dfc46b0975 0xebc3a183b69383 0x9c42298392875f 0xda41d943b78222) (w 0x44413583929387 0x271e3bc87ba938b 0xbfc0e349c988fe 0x126417249cb85fa)) (q (w 0x1cc43dd448f891e 0x1bc03d800e939b 0x27463ef8688939f 0xe324e9c6250bb9) (w 0x19542f149d587a2 0x18ac4e449d78eba 0x174030800693b3 0x11f4140839c93b7))) (q (q (w 0x20e4428826305ba 0x1fcc3fc87f50ff6 0x1d3436949dd800e 0x99438749df8e86) (w 0x17042af839104da 0x2a406149e18e9e 0x6a24f1c543013a 0x6a60e481cf0806)) (q (w 0x1eec4f2c733073d 0x27a6320854293cf 0x1ce42ec49eb8c96 0x27be080800e93db) (w 0x27c62e185c5005a 0x1e944f9c7470b89 0x27de1ae839e93eb 0x1e143d249f9826e)))) (q (q (q (w 0x27f63ae85e693f7 0x71a4ffc7790f39 0x3a500c19b01fe 0x28160a08a03828e) (w 0x17962f287410bd5 0x171a503c6430a1a 0x282e08b8a0989ea 0x1084506c0ef06f9)) (q (w 0x49c4e94a0f8e72 0x211e46e884693a7 0x632508c7d513f5 0x125c1724a13845a) (w 0x8ac0c6448d891a 0x285e34586c4942b 0x28663c287d90f51 0x26e250dc10f0b89))) (q (q (w 0x262250ec7710ea6 0x226250fc7dd0faa 0x23744684a2191ce 0x8ac4a048d19172) (w 0x1e143d44a23848a 0x289e2258a18944b 0x2476486891b123a 0x28a637687550ee5)) (q (w 0x1ea2515c7df0d05 0x28b63eb878508aa 0x1bb4517c7d50ed9 0x129c1d74a318eaa) (w 0x28d637c87749467 0x28de3af84a70765 0x28e64a883c912d9 0x28e41e283db129d))))) (q (q (q (q (w 0x241c1e1890c9473 0x1b5a483ca391216 0x1d941d94a3b8a26 0x28fe28985e8947b) (w 0x175c520c7310f6d 0x291627685c29487 0x17aa523c7850f4d 0x17ae3ae86590a2a)) (q (w 0x1eea524c5150bc9 0x1ffc40f4a4b88da 0x207e3eb8a248fff 0x249a419c8e71065) (w 0x29360c68a150442 0x24f4527c237123d 0x4ea526c18d149a 0x994172413b9056))) (q (q (w 0x294608789229057 0xe72529c34b05c9 0x172a189c3170626 0xd741bf431789da) (w 0x295e087895c94ab 0x20ba4b4c10f12d1 0x1d243d348039006 0x2966087896a905f)) (q (w 0x227a52dc10f12cd 0xb7429d8855118e 0x297e3ab877094bb 0x1dc2530c2990769) (w 0xdb41c64a638eb2 0x3a533c10314cb 0x15e45214a698206 0x1be43b945758aea)))) (q (q (q (w 0x290e28a800e8af3 0x1ea2535c2650725 0x201c42b4a6d8896 0x16d42e2485785ba) (w 0x29c63af83b294df 0x124c539c299075d 0x99424784dc94eb 0x1cdc34f4a778896)) (q (w 0x29ee22b87a894f3 0x294253ec78905c9 0xf244ae4a518212 0xefc4a74a7f929a) (w 0x14c253fca7f07aa 0x20c2540c52f0ab2 0xbd41724831900e 0x2a1628a85e89507))) (q (q (w 0x13b4543c1010b95 0x2a2e3c28a7a9513 0xe32546c371001d 0xa4c1d74a8f88ae) (w 0x127e24f82e49523 0x2a4e1c8874f0b91 0x1dba54ac26d09e6 0x1eb23b7c7530faa)) (q (w 0x1dfc3dd4a978dfa 0x1d043a783b49533 0x2a763af83b49537 0x1dc242ac85505b9) (w 0x19343434a9f8ea6 0xa7416a4aa1845a 0x2a341da4aa38de2 0x2a9614d87630a2e)))))) (q (q (q (q (q (w 0x2a9e2df81a10c09 0x2aa61a5826505ad 0x3a555c9cd0bb1 0xed2556c14f028a) (w 0xda45474aaf8eca 0x2ac60a1800e951f 0x10bc3ce4ab3829a 0x45c5344ab58c22)) (q (w 0x2ae6308879c956f 0x17142db83170a85 0x172a55ecab71577 0x150c00784ed0226) (w 0x27c64f885b70b72 0x3a55fc5131325 0x2b0e0868ac181fa 0x2040c34ac59576))) (q (q (w 0x2b26236839c958f 0x2fa565c105031d 0x180432e4acd8382 0x7dc0f78585159f) (w 0x14c2878ac495a3 0x2b4e27986ae958b 0x3a56ac5b70a85 0x10bc1bd4ad78226)) (q (w 0x2b6e105890495b3 0x2b7629d8a2111b1 0x94415b4adf8e3a 0x2b8e3998a4a95c3) (w 0x1f22572c6231592 0x238c3fc4ae78f0a 0x2bae003885115d3 0x1aac35783010e21)))) (q (q (q (w 0xbec18082d695db 0x11541724aef8e22 0x2ba444d4af18886 0x2bce29d800715d3) (w 0x14ea57ac35d06f5 0x1cbc34e4ae995d2 0x2be61b4838e95ef 0x1aaa57dc6230bad)) (q (w 0xd741ce4afd8e0e 0x111422c82e495ff 0x2c0612c869e888b 0x7dc0f884070959) (w 0x101e403880483e3 0x225a256c36d01c5 0x23429d881311ca 0x127417e82e4900b))) (q (q (w 0xda44e1838f071a 0x299607f8a64900f 0xb92581c259056d 0x11b457f4b0586de) (w 0x2c263c38750960f 0xb92585c47f0f75 0x4b42ee4b0d8f1a 0x5da588c623161f)) (q (w 0x2c3c4b64b13824e 0x2c563aa876c961f 0x11342464b178d9a 0x2c6611284e509c6) (w 0x2c6e3fd87f9000d 0x2c76192831d09b9 0x5da58fc19d03e5 0x215c4704b2180c6))))) (q (q (q (q (w 0x2c9608d81729647 0xeca593c5510f31 0xe2a594c2a1160a 0x10243a84b2b86d2) (w 0xa841728b2906de 0x2cbe14b82e4965b 0xb72598c19d0399 0xf0457c4aeb95d6)) (q (w 0x214642882dc95f3 0x1a6a599c7370739 0x226c29d4b358e5e 0x2cde21d82e49137) (w 0x1106229844105c9 0x2ce64d587d51359 0x26e459dc7d5136d 0x2cfe0cf8604967b))) (q (q (w 0xe325a0c78b0ca6 0x1fe44ed4b4385fa 0xf044e147f98ff6 0x2d1638486ac8ff7) (w 0x249a5a3c1250745 0x1eea5a4c21d0422 0x1fcc0034b4b8e66 0x11fc5a347f38fea)) (q (w 0x2d3624984da8feb 0x17725a7c2110cdd 0xafc26d4b518236 0x2d56094817696a7) (w 0x5ca5abc19f0a85 0x1e143e54b5981ca 0x2d76093893a96b7 0xc6438e84671645)))) (q (q (q (w 0x24c2591c7b70f76 0x188c4dc4b5f81de 0x2d8e1ae83a096c3 0x150a55fc623157d) (w 0x1d443c38b65948a 0x143c4c98afb0b5a 0x14043b983a50a26 0xe9636786cd0eaa)) (q (w 0x14045878ae512ed 0x2afc13f85131326 0x245c58b83a50fc6 0xe9658b878f167a) (w 0x2af6029850f1579 0x2afe2ed87390741 0x1dca572c4ff0d5d 0x129c3e94b0f8782))) (q (q (w 0x2da6078817896cf 0x264a5b5c19b0395 0x140448b85131622 0x27c602989f096db) (w 0x1e725b6cb6d12ed 0x2dc61be8b6f8e66 0x1d445b9c35b06f9 0x27c25bac5b70f16)) (q (w 0x196448f4b778a1e 0x2de608d812513fa 0x108c5068b771261 0x2cf448b897706ba) (w 0x26e25bbc98716da 0x2db65b68b770fba 0x1dca5bbc35b0765 0x2db43668755078e))))))) (q (q (q (q (q (q (w 0x13fc2e54b7b930e 0xe961d289b696fb 0x2dfe4a9862312b5 0x2e062dc83710ea1) (w 0x4045c1c19b01c5 0x2e1e2dc8371170b 0x1db455e8b6d12cd 0x259a5b6c6cd0eaa)) (q (w 0x2ba44ed4abd957a 0x13b42a18b7516fe 0x15342c986210a66 0x19bc02b81210bf2) (w 0x5cc0dd81bd0cea 0x3bc308899302f2 0x2db41e585130d9e 0x2dec2118917043a))) (q (q (w 0x1d543b9850f0eda 0x27c44988abd0d9a 0x3020ddc3a50a1e 0xf343b941bd80e6) (w 0x15362108930874b 0x6ea366c19f0395 0x15b438e41bb958a 0x231c455859a8d9f)) (q (w 0x27c60ff866e93b7 0x1d4255ec5b50bcd 0x2302205c40d0816 0x103631d853b1442) (w 0x2d20dec08f0379 0x2140c740b5864e 0x176a562c3e11443 0xcfc25f4ae98236)))) (q (q (q (w 0x2dd6217892696db 0x1dca5bdc7310bad 0xf644b34b7f87b2 0x2cde2238b369713) (w 0x172a17ec2fd08b9 0x108c25f4b8b89ce 0x2e3e2da85c6971b 0x2e46214820f097d)) (q (w 0x2c5c4dc87db1339 0x11cc3dd4b178376 0x1cdc34e4b938c6e 0x1b125cbc37f172b) (w 0x2cda5ccc5db0e6a 0x2e6e27184df0692 0x31a5cec20111e9 0x1a3c36b4b9f8156))) (q (q (w 0x58a5d0c7550dce 0x73a005c00b0012 0x1c8c1724ba38122 0x2e9e32185e2974b) (w 0x2ea62dd863d0bc5 0x1d940ab85bd0bd1 0x2eb60ab800e9757 0x1d9424a86450f99)) (q (w 0x10f422682e4975f 0x221e47388869763 0xb841b582790715 0x14402983b49767) (w 0x2ede2c3872c976b 0x2ee638a871714b9 0x1b225ddc44909b5 0x1a3c3694bbd8e6a))))) (q (q (q (q (w 0x2f0619282a8977f 0x2f0e3a78a9b0766 0x2f025e2c0470319 0x17a41da83b3176a) (w 0x8c1c74bc182a2 0x27225e3c10b031e 0x12445d84bc98c6e 0x1a225e5c4e309ca)) (q (w 0x1ec5654bcd8b46 0x1c4c28086da9597 0x2f4608d83b4979f 0x840c44bd384fe) (w 0x1b9c3b94bd5831a 0x100417e4bd78eaa 0x138a17ec38f071a 0x111c59b848d063a))) (q (q (w 0x13941a7848c97b3 0x2ac1974bdb89be 0x2f64246834917bb 0x2f665ed8447166e) (w 0x176a5efc2a10761 0x6742074bbd977a 0x1d7c24a83b097c3 0x2f96273869e97c7)) (q (w 0x72a5d7c7df175d 0xc7c5414be7833a 0x2fa602486d69507 0xe341c9836b1505) (w 0x43c2e34beb89ca 0x2fbe3a6838a97db 0x2fb25f8c75b0dad 0x156c3444bf38b6a)))) (q (q (q (w 0x101e203800697eb 0x269a5fbc63d0bc9 0xa941da4bf98dca 0x25dc09b894697f7) (w 0x2ffe05581f697fb 0x127a257c401095d 0xb8c22e449f894a 0x300e13a838e9803)) (q (w 0xec2602c7130f95 0x12943e58c078652 0xed2604c75f0f0a 0x302e1b489c3064a) (w 0x303639e878905ca 0x2f7a607c68b0d8d 0x1d8c4e14c118ec6 0x270c60584ae9827))) (q (q (w 0x305628b8530895f 0x23fa5a1cb43071d 0xc9c0fb4c17867e 0xeba60cc4a3075e) (w 0x127c4e14c1b863a 0x307e01381ce983b 0x12ba610c68b0d91 0xda41c68c0b100e)) (q (w 0x30763af8c1c895f 0x308e24a875f1385 0x2bc2612c0ad0b21 0x9e2604c3691812) (w 0xe3c2e38c2789e6 0x30ae3f38a629853 0x30b6023804d017d 0x30be119848d09c5)))))) (q (q (q (q (q (w 0xb92618c04f0761 0x2d6a619c44f087e 0x1f2a61acc330646 0x306c2714c378e92) (w 0x942e34c1b8922 0x30ee35387a49873 0x2e4a61ec7790f71 0x11843e64c3f8ef2)) (q (w 0x31063998777073e 0x310e1b48149146d 0x2c3417284a10f99 0x112c5f584de988b) (w 0x1f3c39e87d097d7 0x1f4631b89c68f9f 0x311e01382ff04f1 0x1fea05ac04d0169))) (q (q (w 0x1d5c3b647fb8eb2 0x312e3ab87729893 0x310a611c3bb1845 0x56453a4c43877e) (w 0x17ae0ad85ea94eb 0x2aa2551c0711545 0x8d40de4aa9879e 0x30ae1e98c2a837b)) (q (w 0x2f6a594c7631651 0x1d045e14bdb845e 0x15d631985749787 0x30d2626c61113e1) (w 0x8bc5ec4c3589a6 0x2cb63b18b2c97b3 0x1a403cc0b100d 0x1fdc00348019002)))) (q (q (q (w 0x1e3fe80068fef 0xb723fec84d05b9 0x214c16e484d909e 0x213e434836685bb) (w 0xd9a429c86b06cd 0x21941b3486790ce 0x219644b853a86cf 0x14ea434c8990a75)) (q (w 0x227c29d486b913a 0x14ee450853a912f 0x16ca44cc8b10b65 0x22b42d9489d915e) (w 0x1a36464868c8b67 0x20623c1c8e90f05 0x2394420481991ca 0x227e47288be9083))) (q (q (w 0x1ff2450c8e511ad 0x23941b347fd91ca 0x2196472886486cf 0x20522d9c8e50b65) (w 0x239c411481591ce 0x20ee473883a9047 0x22d2437c8e710dd 0x239c46648ad91ce)) (q (w 0x1fde47387f6915f 0x219a426c8e71099 0x239c434486791ce 0x2036471880c90d3) (w 0x20f2412c8e31049 0x238c422483d91c6 0x22264718888908b 0x213a448c8e31121))))) (q (q (q (q (w 0x2374445484f91c6 0x205e46e88169117 0x22a242fc8dd10bd 0x237400348a991ba) (w 0xb7646e82dc800f 0x203a435c8dd10d5 0x231c414480f918e 0x20de46388369053)) (q (w 0x224a446c8c71119 0x231c4554893918e 0x22c646388ba9157 0x200245ac8c71189) (w 0x231c44b4801918e 0x22664638898912f 0x212a440c8831101 0x220c408484b9106))) (q (q (w 0x21de44188769023 0x29d2431c88310c5 0x2ca41d748838786 0x13062608c349177) (w 0x2f0245fc3cf14ed 0x244f148c58eca 0x232639b837e918f 0x27e2466c259172d)) (q (w 0x96435048d788d6 0x96453c837a91bb 0x16e427a800e91c7 0x239e2e285cb11cb) (w 0x23a621084231265 0x278e1b0835f15d5 0x29d61c0837d04ae 0xe3c5a1802304f1)))) (q (q (q (w 0x11ac09b839e94ef 0x2ca63b186d694f3 0x19242a14b978536 0x1ea261ac63f1783) (w 0x31463878c4f8606 0x17142e5855f0e8e 0xbd413e4c5393ea 0xa743788aa305a6)) (q (w 0x315e23f89f898ab 0x1e345a1845d0719 0xd741be445d8e92 0x316e24f8a7098b3) (w 0x12fa62ec4730975 0x4340074c5f8842 0x318e2108c5c98c3 0x1a7c176855114b9))) (q (q (w 0x18bc44b4c658d3a 0x11ac4be46358c6a 0x235c4bb4c6788e6 0x3a635c96718d3) (w 0x9ac1c74c6d829a 0x26ba638c36918df 0xa640074c738dbe 0x31443d24c759536)) (q (w 0x31de2dc800e98a3 0x157c6284c799436 0x27ec3c28c7b8b86 0x31fe21089c098fb) (w 0x30cc260849909c5 0x320624884e28983 0x137a641c4e70b91 0x46c2f444c18982)))))))) (q (q (q (q (q (q (q (w 0x321e015838a990b 0x73a5d9cbb306d6 0x1cbc3cc4c89988e 0x2e541cf4c8b8d3a) (w 0x323e180870e991b 0x29f2648c73d0f51 0x29f63d687a905f6 0x9e2649c7850f99)) (q (w 0xe2c1c6802b0602 0x32563d687a90e92 0xe3264bc27f056d 0xb925d9c36b1766) (w 0x2c6a64cc34f0692 0x187454c4c9b823e 0x1c3c3a487aa9533 0x311c04880930722))) (q (q (w 0x1d1c2f44c9d839e 0x32860768178993f 0x2f82651c285181d 0xe6c15d4ca586d6) (w 0x47c5794ca782ee 0x16f40aa80e29953 0x3fc0cd836d1957 0x32be003882c995b)) (q (w 0xd941cf4cb1827e 0xeca65ac11f1967 0xeec0ae8cb78926 0x2c9265cc76506d2) (w 0x18743374cbb83f2 0xadc5e98172997b 0x32fe3ae8c9297a7 0x33064be849b1275)))) (q (q (q (w 0x330424984951295 0x330e08e81729983 0x150a662c3bb1655 0x1ce41cf4cc78c9e) (w 0x332e3c487a89993 0x32fa666c2dd10e5 0x333e3ec86590936 0x32f2668c007104d)) (q (w 0xbd413c4cbd8c12 0x2762b0809c85eb 0x13aa669c51514d1 0x335634d869d04b6) (w 0xe3412880e517a5 0x1d941b483bb1656 0x335e3978cd497a7 0x17120dcc0e70371))) (q (q (w 0x336e2da8cd9822a 0x5ca66ec117001d 0x214266fc11f01ce 0x118c2348ca70ff2) (w 0x337c25f8425097a 0x321664281728ff3 0x150a4ebc50d13ad 0x338e32b8ce18ca2)) (q (w 0xe72672c0e71001 0xa0c1d04ce78e66 0x23c03b80c899d3 0x33b63ec84e099d7) (w 0x136a677c7d91925 0x2b340f74cf18776 0x3c035815b014e 0x2fa566ccad0222))))) (q (q (q (q (w 0xeca679c0a70122 0x32e44924cf58776 0x33c267bc2111692 0x11e43dd4cf18926) (w 0x3304676897c99f3 0x5da676c1d119e2 0x23d2678c05d0246 0x326a67dc22f1972)) (q (w 0x33f61d08c9b8252 0xe5c1b280f702e9 0x209415c825b19fa 0x3c08d8a4899ff) (w 0x394081811702e6 0xdb43a84d018b8a 0x26cc0b087850d22 0x178c2f385130a2a))) (q (q (w 0x3946424d038b6a 0x328c4d985c50a26 0x32162da8a19135a 0x1d844d68ca31365) (w 0x23ba642cc850eba 0xe7a682c23b044a 0x56c5244d07824a 0x342615881769493)) (q (w 0x8441028cf7123d 0x1ff4436843299ef 0x1fa21fbc3f71a17 0x343627284db092a) (w 0xab44288cff0739 0x1cbc3be869d0566 0xb7443e4d0f8e66 0x344e1f88d11890e)))) (q (q (q (w 0x171268ac68b0521 0xfdc3cc4d1781ca 0x336449343f78f3e 0x1dec2064d198b6a) (w 0x1ee268dc9ff0f3a 0x225c206885507e2 0x56e0ad8a849a3b 0x2a16350806109d5)) (q (w 0x195c2f24d1f857a 0x348e3be879c9a43 0x57c5d64d25883a 0xc2c18787b8975b) (w 0xc2c18787bc9a4f 0x34ae3ec8a469a53 0xfaa696c12315e5 0x34be1c9839106d2))) (q (q (w 0x1740bb803d0571 0x1c14457885a9a63 0xbb42a58d338686 0x219446587049a6b) (w 0x34e6176854b1a6f 0x24c269dc0610571 0x34fe1088d3d99b6 0x349a6a0c2ed1a6d)) (q (w 0x339e185830919ce 0x1a2c6a1c71d0f6d 0x1ff442c4d458e5e 0x743504d478686) (w 0x166c43288a29a93 0x351c23b839c9a97 0x1a8439b82e9055a 0x35366a585470d36)))))) (q (q (q (q (q (w 0x1a8439b82ad0739 0x34d46a64d4f8d36 0x32e4258897719ce 0x1d8428985e29aa3) (w 0x1a6c34589451aa7 0x16d469c8d4b0a8e 0x1864315861d1aa2 0xbb43824d518ad6)) (q (w 0x1c642258c849aab 0x22846aa8cd50d16 0x22944518887115e 0xcc42258ced0b36) (w 0xc2c42f83428e33 0x1a846a788c305d2 0x14dc2a3854b0c76 0x15ac1988ced0e32))) (q (q (w 0x1c660e8844b0962 0x1c6638c822f11fd 0x1a2c4a5875d1a05 0x35546a58cd50c3e) (w 0x166c4528887115e 0x5e2461c56b0c32 0x35540728251150a 0x221c457838d1656)) (q (w 0x230c45283690776 0x112c2b581670b36 0x1d0c1b48d029187 0xacc0bc80e50722) (w 0x1a6c350868b04a2 0x1c6446185470a96 0x112c30c81671aa2 0x230e28685428e33)))) (q (q (q (w 0x2a162758407111d 0x96c5794c85803a 0x4a469b8c850d42 0xeec1c64ced8196) (w 0x18746764d0386d2 0x16d466c893499db 0x355e0728a6e9aa3 0x356e0318d5982f2)) (q (w 0x1c6633a866f0e32 0x2af25eec4a317b9 0xacc6ac4d5d8eca 0x151c2a586a11ab3) (w 0x15ac30e8d5b1a96 0x35862538c929abf 0x358e3b2815d1579 0x187c6b2c977128e))) (q (q (w 0x359e2b586191a96 0x5dc3b2811b1579 0x152c35082b312ee 0x359e30c8d670a8e) (w 0x35a60bb82b10741 0x1a846b5c01d02f1 0x4a43fb825b00c2 0x335439b8d69023e)) (q (w 0x229444388af1aaa 0x230431d4d6d8b36 0x47c09481250fee 0x1a8439b825b1ad2) (w 0x14dc2a3854b0d36 0x359e2b58d671ada 0x46c6b7c75d1579 0x18c19f81771316))))) (q (q (q (q (w 0x19d438c8d5f1ace 0x1c6669f866f0c32 0x34c409f88310a75 0xfe442788509063) (w 0x5e467681769abf 0x3534031833b0b2e 0x25ec673861d0ad6 0x18ac4a484b11972)) (q (w 0x33b62b5861d1a72 0x25ea6a6c71d0f71 0x35b26b1c9491ac6 0x358c2368d4f0a8e) (w 0x34e46768989067e 0x15ac30c862b0c3a 0x34e639b86c899db 0x5dc6b489b10562))) (q (q (w 0x178c08d85010a26 0x2eb26a7c5b5157a 0x16d455e8d639416 0x34b6696840c9acf) (w 0x26f43ae8d6712f5 0x26f43ae8d4f0c32 0x19bc30c871919da 0x14ea38ccd3f0cea)) (q (w 0xbac37f834310c6 0x187431387991a4e 0x25da676c77913fe 0x330422484db0776) (w 0x7e467b89871983 0xe8a6a7c205043a 0x2c6a6b3c30b0612 0x5b40b48129003e)))) (q (q (q (w 0xe7c04586950d2e 0x21741f988150e76 0xd0c6a38cb510b6 0xae200fc2ed1a26) (w 0x5b4094800704b6 0x10cc65a83a310e6 0x7c16d830b0612 0x103468d877b0bee)) (q (w 0xe72045c2ed0dfe 0x343c15686958616 0x1e6464582eb0e66 0x32d42d94d0f8f3e) (w 0x1df43ce801f1a26 0xbb41a18d4710b2 0x2c6c438401f8dfe 0xae43ce825b0866))) (q (q (w 0xe740b681290e66 0xc2c1848cb50746 0x14e400f8d7185b6 0x353c68782ed0116) (w 0x874102821b19da 0x22e19883730422 0x187433a856b1a95 0x343e3bc87990dfe)) (q (w 0x452e841d01ed 0x21ac410882d027e 0x5e40bb80cb10ca 0x15ac1b98d0f00c6) (w 0x349c30e862b0cea 0x1e6437f89ff05d6 0x105c52e4d0f8ef2 0x35ce17587791a4e))))))) (q (q (q (q (q (q (w 0x1c746bac68b0e75 0x297468e83631aef 0x21ac44e889711be 0x18c0bc81770196) (w 0x1bfc6878d7319da 0x18743cc8d2705d6 0x15ac3bc89ff0c56 0xbac3cf4ced8cea)) (q (w 0x348a68ec7011a1f 0x1bfc2cd4d73882e 0x21843be88ab0f32 0x15ac68e83431a8e) (w 0x219c39d4d798cea 0x32c34b859b114a 0xdcc0bc81770572 0x2240dc843290cf))) (q (q (w 0x229440a886f0fee 0x226030805d0b36 0x4a458d88a70b35 0xae4433811f04b6) (w 0x17e43cc808902ee 0x103468d877b0bee 0x352a044c56b06e6 0x19d42b580890c3e)) (q (w 0x151c59a87988113 0xc2404441b98dfe 0x6e468e8d7905b6 0x2152044c08b0cea) (w 0x19d40dc856b13b6 0x347404483331ae6 0x34c464240898116 0x1a5c39d45f98d32)))) (q (q (q (w 0x205666880f68d33 0x26cc433c7611579 0x17dc696486f9ade 0x1a2c34f873b04b6) (w 0x1e742fc83f310de 0x46c30c877d0f32 0x214c34c45f98196 0x3b458d81291a62)) (q (w 0x17dc68d87990866 0x22d4436863b0ef6 0x21543fe82dd10a2 0x17de06583730bf2) (w 0x96c15c8d150d3d 0x321444b8d2d1092 0x17dc30f81250246 0xcd40bc81770196))) (q (q (w 0x6e40448063067e 0x22c33a856b19da 0x351a044c7191a3a 0x27fc4e38d2907e2) (w 0x166c29c801e8117 0xd0c1fb88611156 0x34746b8401f9a3a 0x81410e8211003e)) (q (w 0x22c6a781b90436 0x19bc336821d0436 0xdcc38c8d1d0112 0xfc364401f8662) (w 0xc3c1848c0e8113 0x1fdc0948d688117 0xd0c6a3885b06c6 0xfde345869c8373))))) (q (q (q (q (w 0x17de1dd8b370725 0x17e62b885770d89 0x35aa38cc88f09d5 0x32c203485380c2) (w 0xacc12d817902ee 0x112c224893290c3 0x33462258d02916b 0x5da044c03d0111)) (q (w 0x2c6c42e4ced824a 0x346e66d891e9a2b 0x138468d849b1aa1 0x121c64648b5916a) (w 0xd0c16c82ed05d2 0x32366b3887b10ba 0x26245a48a8b1315 0x22d610881f9116a))) (q (q (w 0xacc39b8d350d39 0x34760bb8d691ace 0x3552696c54709d5 0x1a2c34d4d6b8a96) (w 0x6660cc81dc9adf 0x34ea6a4c25b1a91 0x232c46a87f310c2 0x262457883909a77)) (q (w 0x34b22fbc3690bee 0x112c5954d71910e 0x3942fb4d798776 0x15bc05145f782f2) (w 0xd0c16c848503be 0x77e43d881d10ba 0x21f41a182d90909 0x28c40c87ff10b2)))) (q (q (q (w 0x3340ed81d90ade 0x5cc03081df1636 0x166a051ccf102ee 0x3da0ecc5390a6e) (w 0x216c41188690c1e 0x5e418380cb0686 0xacc12d85f702ee 0x76e1b9825105d2)) (q (w 0x77e2a785530d41 0x22e4242c0e70c2d 0x14de44d886b1636 0x1c7416c84830f71) (w 0x218c46f8d270686 0x14ec44b872f10fa 0x35041fb869d10d6 0x17bc33481db03be))) (q (q (w 0x6d440241db8c4e 0x32c401d80bb0aaa 0x20c22fbc0cb04b6 0x5e406585f703be) (w 0x76c031833b02ee 0x199c2f7862b0c4e 0x33c2d941db8cd2 0x14e430b45f78be2)) (q (w 0x1cec345871d0a6a 0x1ffe45081750bee 0xa7c616809105c9 0x32b46978111001e) (w 0x262449e88f708ae 0x46c4e183b90776 0x1edc23083f90ffe 0xfbc3c088ad0f76)))))) (q (q (q (q (q (w 0xd0c6a3885b10b2 0x59c12882e90566 0xda43b283310556 0xbb469943ef9a52) (w 0x5741dd893c8fff 0xda43b283b90762 0xfec06a87f6900b 0xfee1a18d4710b6)) (q (w 0x21e440ec88709d5 0x5b41fd82d90906 0xae4030805d02de 0x1eec230880504fe) (w 0x1a8439b872f0e6a 0xfbc0ef87ff0d3a 0x844102821b19ee 0x35da0b7cd2903f2))) (q (q (w 0x1eec3db8d5f0ada 0x1e0406588a10bee 0x351c0bb817910b2 0xdcc17482b30686) (w 0x35c446c43ef9a52 0x214c3db856d0e3a 0xfdc34e86a10e5e 0x19cc6948d3507de)) (q (w 0x25dc0ed816f1ab6 0x47c3fb416f803e 0x5dc42d81db8252 0xba4159825b0686) (w 0x214c6548d6887df 0x350434e86a10e6e 0x2321fdcd3103be 0x29405d8555036a)))) (q (q (q (w 0x1fdc3f9881b1026 0x5dc0bc8129023e 0xba4159825b07de 0x17bc315862707f6) (w 0xe8a052c6690cce 0x217415682b319fe 0x216c0ed82e90686 0x6d6174825b0686)) (q (w 0x155638e881d11b1 0x185c45c888b09d5 0x5d46a485550a72 0xae22aac3a10562) (w 0x1edc2aa816d0736 0x1a8439b872f0f76 0x77c3ff83f70d3a 0x339c108821b036a))) (q (q (w 0x1edc46d86ce836b 0x47c39788531636 0xfdc34e86a11a62 0x339c69a83ef1a3a) (w 0x35ac6a28cd487df 0x218469d888f11c2 0x2a622aac549055a 0x155415c83fb0736)) (q (w 0x16540bb8129023e 0x6d433983ef00c6 0xdcc0b78ce7014a 0x1d243d440a5803e) (w 0x6d6225816f8722 0x35321f7c5531a81 0x2974434846711b2 0x77c34e83f70e5e))))) (q (q (q (q (w 0x1b3e42b88d48aab 0x182407b47ff9aaa 0x335439787b6900b 0x223c4028a5d0ada) (w 0x1ffc16e8857104e 0x34bc20884bb08ce 0x5dc0bc80e50196 0x59c12882b304b6)) (q (w 0xccc25882ab06e6 0x87433985490672 0xfbc2338a989027 0x1cbc591481b8ffe) (w 0x206e40d869d07ee 0x119c39787ff0d39 0x206c2b687bd0f6e 0x35642aa481b8a92))) (q (q (w 0x8742f7862707de 0x1eea1f7c3390666 0x208e233881d8f02 0xfbc33988131035) (w 0xce4199821d003e 0x1f644c340a5814a 0x101a409c9b907df 0x103429d85371986)) (q (w 0x76c1d0440d8bde 0x351c1a1836310b6 0x142e285857a83b7 0x22d240dc813136d) (w 0x29440d8331040a 0x14ec30788149063 0x101c0038827100a 0x5dc0bc811f0252)))) (q (q (q (w 0x261c0da89b6900b 0x944159817901ca 0x22dc30b48619036 0x321427580e71112) (w 0x22b66ab817290c7 0x46c4c38c231371 0x1a7a45ac8ad12ee 0x5cc39b8365190a)) (q (w 0x22de0ef8d311ad2 0x23541ff88770871 0x17cc1768d550ffe 0xfec6a480ed0bea) (w 0xc240bc81df100a 0x22dc15c83990736 0x355464286a087f7 0x77c6988b1b119e))) (q (q (w 0x10e60bc88b7023e 0x3b46aa88d10c2d 0xfec29c84391a92 0xfee0ef837302f2) (w 0xc2c24382d90371 0x355434e8737073a 0xac40038d3b10fa 0x4941fd806100c6)) (q (w 0x34c40ef88b7023e 0x2944188861116a 0x144c36841b9803e 0x10e6345808887f7) (w 0x7722fac659128d 0x214423284bb07ea 0x35620eeccf11636 0x10321fac1b9043a))))))))) (q (q (q (q (q (q (q (q (w 0x3554350440d83be 0x229444388af09d6 0x103433988058b36 0x5dc03081df1a62) (w 0x34ec45884849063 0x218c3508d5511a6 0x18415888310a72 0x77c698817702e6)) (q (w 0x20160ef8804890b 0x19ca418c3f70521 0x26e2206c40d100a 0x104425d48058f0a) (w 0x3592430c7a908c2 0x32c243bc6190c52 0x17d44dc48af83ba 0x22bc08e85f59aca))) (q (q (w 0x103443b86730ade 0xccc2428d310672 0xa42206c21d067e 0x355434588cb1082) (w 0x214c15c86a10d3e 0x34c40ef840d00c2 0x874052801f07ea 0x21421fac1b90666)) (q (w 0x104425d840d88c6 0x4a40728b1b0726 0x96c0bb8179023e 0xce419982510566) (w 0x355454286a09083 0x21de0ef840711aa 0x14e42f78d6d0ce5 0x355446988b10c2e)))) (q (q (q (w 0x214c0bc86a101da 0x121408f887700c2 0xfac4208d3103be 0xaac0b383f5072a) (w 0x87425880a5003e 0x5d2052c1b9067e 0x1cec2d985f701a6 0xfe41f8879b0d2e)) (q (w 0xd0c4e388591a8e 0x349c303821b0cd2 0x350a0dcc2e90ef2 0xd0c05d86670b2a) (w 0x228440b885f011a 0xec21c8821104e 0x5e4065881501ee 0xacc12d81b902ee))) (q (q (w 0x349c308860d05d2 0x2b3453741b98ef2 0x136c1dd88f51276 0x271c2308d190892) (w 0x81410d866919ee 0xfd6308833103f2 0x189c09f8479138d 0x2124434884d1006)) (q (w 0xbb434582911086 0x20544298d490d3e 0xae40bb81790196 0x121669887791a4e) (w 0xd0c27587010d41 0x1eda2fbc859110a 0x189c33986678ada 0x1c04175879a8d2f))))) (q (q (q (q (w 0x351c23b89c69083 0x349c10d866907ea 0xe6c6a643f58ef2 0xae40bb8485050a) (w 0x216446c834300c6 0xfd434b886510d2 0x181c30683730372 0x1de44208d270c22)) (q (w 0x3dc43288208373 0x96c0bb81790196 0x119c25d43f58566 0x155452e8797090b) (w 0x6e410e869707ea 0x1844303860d06e6 0x6e63bc88411a4e 0x101c44a850b0a75))) (q (q (w 0x359c0458cb50252 0x76c185830f061a 0x86c33586691a9e 0x6e4303860d0662) (w 0x76e12d82ad05d2 0xfd605d859510c9 0x1e6a2aac7910d31 0xda467a4699966a)) (q (w 0x13ac2aa86988f23 0xd0c16d83670866 0x217c438808d07ea 0xec2d9888b102e) (w 0x208441388250252 0x5e406580f7102a 0x18341b981db02ee 0xacc17486110c0e)))) (q (q (q (w 0xfe42aa403b84b6 0x1ff420b84bb0d32 0x16cc445860d09d6 0x32c07b8821104e) (w 0x874199817702f2 0xba4159825b0076 0xee308860706e6 0x19ca046c0cb1029)) (q (w 0x14ec31481dd0ade 0x3de10e84071962 0x1a820edc02f001d 0x122427584bb0f2e) (w 0x21343fe8879110a 0x21bc32c89b886cf 0x1df46ba83f59a36 0x34c068811d06ce))) (q (q (w 0x1844303860d01ee 0x34608d821d1a62 0x21344018465027d 0xa4425d88431092) (w 0x1a7c350868b0f2e 0xc03088530572 0x34610e8d3101a2 0x34e20b84650975)) (q (w 0x34610e80d11159 0xac439b84630739 0x20040bc869f10aa 0xce4199808d150a) (w 0x1e5c25d40f7823e 0x214c15c86a10736 0x34445b80f700c2 0x87419983391a62)))))) (q (q (q (q (q (w 0x18440dc860d06e6 0x34600f80a50076 0x32e467d8cc11249 0xc340cc40f79a36) (w 0x17dc31482db0616 0x101c3f988350a76 0x346407b811d000e 0x211442e41998662)) (q (w 0x1a2c17682910686 0xae434f86a10612 0x6660cc806110a6 0x165409f809f0175) (w 0x210c42488691006 0x214c34f868b0522 0x5e406588150032 0x66403183350572))) (q (q (w 0x28c339401986e6 0x1842fb88650c52 0x75a04fc17700c6 0x33404f830b061a) (w 0x18c68c881501ee 0x640bb817300c2 0xcc41b98d4f1a62 0x1cdc34a85f68033)) (q (w 0x1fcc0bc869f0562 0x27e08f808d150a 0xffc42d88330329 0xbb43cb8d470686) (w 0xc241cc839b0e5e 0x214c15c869f0d42 0x47c092809f00c2 0xae414283f4813f)))) (q (q (q (w 0x49404f80630147 0xdcc69888b70236 0x27e30886070c1a 0x2ee3808af71081) (w 0x28e08d816d0145 0xa14050871b0a15 0x21a440c88a10506 0xd8c42d88590742)) (q (w 0x32346a383431122 0x19a405d80a31ace 0x27c102821b0cd6 0x6e401d80d10032) (w 0x29430686070c22 0x1745aa4019803e 0x6600c89a6803f 0xae201dc5b51ac5))) (q (q (w 0x184400409f8036 0x28e1768d0e8143 0x29631381d50911 0x1a5c244811d03b9) (w 0x19cc2b78d1f04b6 0x21344428879014a 0x12f41f88a5d0ffa 0x45469740a5897e)) (q (w 0x196455e40bb926a 0x346c05d875d019b 0x11bc18882b704a2 0x59c08d80a508e2) (w 0x12fc20884b10556 0x12fc21388ad097a 0x181c30887970f2a 0x20c2052c4bf0c1a))))) (q (q (q (q (w 0x95417982b71a62 0x21e443e884d108e 0x1c1466b86968177 0x10dc304860f112e) (w 0x215443688851196 0xfc405d84890ffa 0x223a05dc4bd097e 0xfdc68f82911096)) (q (w 0xadc0ef8d3101a3 0x12fc05d825505e6 0x96c03082bc8177 0x10dc0738cc281ef) (w 0x1ff442a886d1002 0xadc0ef80d0832b 0x33c40ca825505e6 0x12fc25e83f10176))) (q (q (w 0x76433940bb81ee 0x18ec33940d18bde 0x34430b85350a92 0x21d444f88a91162) (w 0x65621b886d10e6 0x12f4238846f0be9 0x2961b980a50176 0x47c05dc2af0741)) (q (w 0x22144008d1f06ca 0x109c07b87fd10aa 0x218a0ccc60d0f2e 0x221c0b988a501a2) (w 0x1a840ef8d1f0736 0x3dc12a82f3056e 0x1fe40ca40d1803e 0x11ac031819901a2)))) (q (q (q (w 0x7c653846908da 0x12f41f88373014a 0x17a2052c019097e 0x1d9450585c519a6) (w 0x1e42068c96d0b6a 0x3444bb81958eca 0x6e608d88ac8333 0x337453741998332)) (q (w 0x25b401d80d083ab 0x124459b8bd281a3 0x644bb80d10332 0xfc421940d1814a) (w 0x21cc12a85550d32 0x2a14003889d056e 0x7c08f83970736 0x18644e3419981ee))) (q (q (w 0x6645bc85e51aa2 0x3c0b985150236 0x282c2e280e50206 0x18441b98cdb0b6a) (w 0x24f20ccc60d0c0e 0x46c09285e50ca2 0x3c0b985150a86 0x29142e280e50206)) (q (w 0x226c2b385b51416 0x150a0ebc01f1636 0x7762f48abd0b0a 0x9562da873d0f0e) (w 0x1a6c44d872f0d2d 0x1ea43d588130dfa 0x16d42e184ed04aa 0x3940b9811b136e))))))) (q (q (q (q (q (q (w 0x112c4db425594de 0x1fcc44284eb04aa 0x337c0eb801f1636 0x66469e86090c1e) (w 0x29400c80d101ee 0x322469740199a7e 0x34623087ba814b 0x34020ccca49001d)) (q (w 0x6433786190b6a 0x75e12886a08033 0x6212ac74f0bcd 0x11bc25e40199a7e) (w 0xb6e3c087b88563 0x150a186c1250741 0x8744c3434393ae 0xe5e0aa800e86cf))) (q (q (w 0x1c0a1ccc06b0a55 0x1c721fac89711a6 0x644d343f991c2 0x105c242401997f2) (w 0xccc19c885487ff 0x45422b8d2e8867 0x121623884bc886f 0x264a285c74f0b89)) (q (w 0x21f424440198032 0x14d63a287d28913 0xdb40818b431851 0x57c2f4456f9416) (w 0xae22d9c7650a2a 0x208c52e45f584fe 0x18ee3c487aa8bef 0x340a34ccae3073d)))) (q (q (q (w 0x1e6238dc449022a 0x15cc36447958dfe 0xa1434586e11946 0x205e27685c68ff3) (w 0x179240cc5b51aa5 0x26d2413c11b0a02 0x1ddc3dd40198032 0x1844214879c9063)) (q (w 0x189c30e88969067 0x189c30e889a906b 0x2e6c1958b369083 0x211e1178bdb17b2) (w 0x19ba429c5970ce9 0x211c47f485d8c22 0xe4462381c6908f 0x218e21484ba90bf))) (q (q (w 0x1f0c36c486d9676 0x21b23e1c5131032 0x25dc4c3886d88d6 0x18ac34c486f8782) (w 0x21c623581251372 0xf044378977130e 0x21be00c8d3d128e 0xe5c439c5b51415)) (q (w 0xe5e32c85eb157a 0x21d628686570bc5 0x17a430084ed1185 0x55407185c7157a) (w 0x21de2da836d0206 0x21cc43b815b001d 0x6443bc7570b6a 0x11b434c486f90de))))) (q (q (q (q (w 0x1b4419482a68d33 0x94294487d8dae 0xa143fa48858a62 0x222e23684bc910f) (w 0x3a44fc33f130d 0x29a42e348a19756 0x16cc45085238a46 0x1dcc4bb88730b6a)) (q (w 0x22a600c875710de 0x16cc457c56f001d 0xaac4bb88730b6a 0x22be0ad88ae916b) (w 0x3a436c86d128d 0x15bc2d284ed0732 0x193c43688f70a86 0x21cc3ab82ab0bc6))) (q (q (w 0x148a1ccc5b513ae 0x1dcc69e83990a2a 0x21dc43985b50eae 0x261c43889468733) (w 0x21c608185c68a47 0xe6643b83990a45 0x21dc69e886d130d 0x252c23584bc8a47)) (q (w 0x227c29189871116 0x21bc45488770732 0x321c1c643998032 0x21b614283a28a47) (w 0x251c4d7812508d6 0x1d5c1cb89870dda 0x1db43b883c112ee 0xcac39543978eae)))) (q (q (q (w 0x227e65f8ae710df 0xe5e00c8399072d 0x221e4d78887128d 0x25dc43b88a99372) (w 0x1dc41e083970dda 0x643ab83990eda 0xe5c1e988b4872f 0x22bc45443998032)) (q (w 0x22a643985b50556 0x22a2457c7790f6d 0x1dcc37687710fba 0xe5c1cc875707a6) (w 0x21dc4a343978032 0x6600c8397040a 0x2f7a1cbc093039d 0x11041c643998946))) (q (q (w 0x1d042e24877822a 0x22d62c0872c9153 0xac200cc0191325 0x22c25e48b7866e) (w 0x17e62fc867291a3 0xe72542c05705a1 0xe82566c4690512 0x200464d8ae38516)) (q (w 0x1b1257bc85510a2 0x17e459ac56d0ad2 0x2d5619e84be8bf3 0x178a5bcc2930761) (w 0xbc41304b9b8c9e 0x1b4458b86d284c3 0x1e6a58bc7530f5e 0x232c3814bd38846)))))) (q (q (q (q (q (w 0x2f7e2ce868697b3 0x1f843b84c298c96 0x32263ed8a9e990f 0x3a2c2c5850a3d) (w 0x42c0c74c8d80de 0x1d7c5ad4ca380f6 0x32a630c87ba994f 0x321a656c6190bad)) (q (w 0x1d7c2604cb18eb2 0x1a9c62844c1892a 0x2fee3b18bfa997f 0x2a7a5f4c04717d1) (w 0x11c0c54a9f8fba 0x18ac6264cc1876a 0x334e14f83ae9987 0x2d6a260c7d90981))) (q (q (w 0x1cc0c74cd58fb2 0x337e3f1877099af 0x632678c6f30ee5 0x19c1148cf5828e) (w 0x624022818e99ef 0x309e27a8c2699f7 0xe3c67fcb4304f1 0xd3e1a784da9a03)) (q (w 0x1b4a687c44d09b5 0x19ca0ddc6d10376 0x1aaa68cc20b0c4a 0x301a68dc6e70d1e) (w 0x5640074c078656 0x17a268fc1531a3b 0x309c2e54d318b6a 0x34ce1528ba0984f)))) (q (q (q (w 0xda43ac8c310ff5 0x34ee02782a89a6b 0x2c6621e8c991631 0x6ea69ec4511431) (w 0x34fe3aa86e70d1e 0x170a2bac5750af5 0x2c645ed457b8b6a 0x8bc64c84da9633)) (q (w 0x351601380be9a87 0x170a6a6c7dd0f99 0x309c1c74d4f89e6 0x354e18e82a89aa3) (w 0x7226aac1111805 0x19ba0f4c1e303d2 0x12fa6acc6070c36 0x176a051c4270146))) (q (q (w 0x1a3c3a84d5b825a 0x359627a85c29ac7 0xe4c1c6836d03b5 0x35ae07781729ad3) (w 0x8740b94d6d8422 0x35d619681f69ae3 0x18944f84d778f9e 0x35ee300868293e3)) (q (w 0x44c6bec4f50b95 0x1c8428786d09aff 0x16743404d818eb6 0x1d841fd4d838c86) (w 0x62404283e49b0b 0x19243e74d87830e 0x35a43a78bec9b13 0x1d842f44d69871a))))) (q (q (q (q (w 0x363627985c69b17 0x172a6c7c30104ed 0x2140c54d9189e6 0x1d8451f4d9387b6) (w 0x365622887a8947f 0x1c243c2844f0f4d 0x366627986b29b2f 0x17a26cdc5b51ac9)) (q (w 0x1d5c2f34d9d8a1a 0x2b1e1148ac69b3f 0x341a6d0c3d30719 0x1bb458a4da386ba) (w 0x369e42d83409b4b 0x292a6d4c33f0979 0x1b9c58a4dab8ef2 0x368e23f8da29b5b))) (q (q (w 0x179a6d7c2310d0d 0x1c3a6d8c5e300a2 0x16d46d84db38abe 0x16ec2a14db58eae) (w 0x2a042f485e50afe 0x11c02787570a62 0x13c2f44db78dae 0x1d04353876c9b73)) (q (w 0x1f324fac9f50b96 0x36aa3e4c7c910de 0x3941be486f8c46 0x36f6210837c9b77) (w 0x16d45224dbf86ba 0x370e08485c49b83 0x14545404dc58b6a 0x372632b8a489b8f)))) (q (q (q (w 0x1eaa6e5c2050cdd 0x2fd43d64dcd8dfa 0x1f94122868297eb 0x37463238a489b9f) (w 0x12ea6e9c5a30d01 0x375e2358dd58406 0x36426ecc5b51a9d 0x16e42e24ddb821e)) (q (w 0x377e2da8a3e9bbb 0x1aba6f0c5b91b19 0x192c3404de38d1e 0x379e3f28a6c9bcb) (w 0x18126f4c46d0971 0x1f3a6f5c63f0f16 0x37aa6f6c57f0b02 0x1d1c3d24def8b6e))) (q (q (w 0x15642ad8df18b86 0x37d611686629be7 0x37de1ae846d073d 0x1dca6d7c64d1b5d) (w 0x16f451f4df98dde 0x1d5c6db887c9bf7 0x1a3c6dbc6ed0a26 0x37fe1ae8a0c9bfb)) (q (w 0x14c2700c4f30a51 0x85c25d4e038a1e 0x381e03781869c0b 0x275a704c6250cdd) (w 0x43c5374e0b8b6a 0x383e2dd85e69c1b 0x1d2c3578d8f0d55 0x384621084ba9b1f)))))))) (q (q (q (q (q (q (q (w 0x3782709c29b05a5 0x1bc0c64e1581fa 0x330270cc14d1c2f 0x1d941dc4cc1829a) (w 0x387618a871e9c37 0x27ea70fc495075d 0xa6c1da4e218fae 0x3896087838e9c47)) (q (w 0x389e012802d0315 0x1a02714c7590749 0x7f46314e2b8c32 0x38b60878cd098c7) (w 0xe963ac86f30749 0x38be13680fb071d 0xa42718c0850319 0xbfc13b4e33908a))) (q (q (w 0x2d9e3af8b669c6b 0x38de3af84a70771 0x12ea71cc3bd0719 0x1dc2954e3b8846) (w 0x38fe4f683a09c7b 0x722652c4a11949 0xc8c3964e418126 0x9b41b5838a9c87)) (q (w 0x294e1a28a529c8b 0x2972723c7630761 0x9da724c47708fa 0x115c4934e4b805e) (w 0x1b2418a828c9c9b 0x1a3c5cb4e4f8d8a 0x30962cf8c249ca3 0x394e10f820b11dd)))) (q (q (q (w 0x18ea56dc21d15b5 0x12b231dc2e5088a 0x150a72ac5b90206 0x39662ce8e578b46) (w 0xe7a653c49f194d 0xb9272dc12d13da 0x1ea43d283030802 0x397e0fd8d6a9cbb)) (q (w 0x2e6a4f1c9e306f9 0x2ad25cdc75d0b76 0x10b43ce4e618ef2 0x99c1a682d09cc7) (w 0x1bac7284e6580ea 0x13845f08a529ca3 0x399e3a68745044a 0x20f409c8ce904c5))) (q (q (w 0x39a642a88511002 0x1caa735c2f10f3d 0xdea196c32d0b1e 0x176a735c42d1cd6) (w 0x39b609c83a10082 0x2aaa737c5690a11 0x2aaa738c46d0c46 0x2de2739c63708e6)) (q (w 0x45c6374e758922 0x29860af8a6098df 0x10a473bc1fd0975 0x39ee18f82ce9cf3) (w 0x58a739c1271ce5 0x176273ec29901be 0xa845df4e7f8c32 0x3a063228abc977f))))) (q (q (q (q (w 0x3632741c89111b5 0x29042ec4e858b6a 0x3a1e03181789483 0x2d12744c74f071d) (w 0x8ac26f4e8b84e6 0x3a3e3a58ad29d1b 0x1bf4748c4110f55 0xfee34783fa9d27)) (q (w 0x179a44ec86b1139 0x188c3db4e958e8e 0x43c5104e978ef2 0x16e42b74e99848a) (w 0xf3c21d8e448adf 0x3a7610681789d37 0x382274fc3db1441 0x145c36b4e09840a))) (q (q (w 0x156c2994ea1853a 0x3a962ad86aa9d47 0x1dca753c36f0761 0x2a5a754c7590796) (w 0xc143874a978822 0xf346584eab8ac6 0x3ab63a385c89963 0x3a325c5c0e51715)) (q (w 0xd1c5cf4e8d87b6 0x3ac604281869d5f 0x185a759c57f0d11 0x8743374eb58a92) (w 0x1cc457d4eb78c46 0x2efa75cc6970ad2 0xdbc5f04bbf8ec6 0x37ee0a28dfa9d77)))) (q (q (q (w 0x367a69ac3c11a69 0x1f646cb4d9f8b6a 0x31c61de8c709b2f 0x303a610c6df1841) (w 0x1b7c21c4ebd8dbe 0x6ee3aa81ba9d7f 0x35321ccc7630731 0x1d546b14d4d8ea6)) (q (w 0x29863b28a609ac7 0x38ba720c23d1c81 0x1e1422e4e2f87aa 0x3b0636f83f688bb) (w 0x22fa45bc207116d 0x2462a48bf8fb2 0x31f63eb8c7c98ab 0x227a3cac5490f29))) (q (q (w 0x1d843e1489f8eba 0x35465a18d508f87 0xd5e1ab82df06b1 0xd6636a873f0db1) (w 0x289236ac36d1c5d 0x1c462a46d98faa 0x38be12c8a5498ab 0x2eac3b28c750bd1)) (q (w 0x3b0e1328d7898eb 0x3392580c68b1601 0x27cc53d4ce581da 0x1b7c5804a7b822a) (w 0x3b1e2b1870e9d8b 0x1eb4755ceab039d 0x32c0448aea9d93 0xdfc1bd830b07e2)))))) (q (q (q (q (q (w 0xd7457f83a1056e 0xbac1bd4ecb850a 0xa141ae8ecb056e 0x3b2c009837e9d97) (w 0x15442754ecb86ba 0x3b2c15c4ecd802e 0x96434582850dc2 0x1a36346873a9d97)) (q (w 0xae2767c25f06fd 0x2b9a768c28700ba 0xa141d04ed38fae 0x3b5e2af87ac9dab) (w 0x1a22531c3c114c5 0x4842ed4ed98b52 0x1d7c6b04edb8b62 0x345668a83409ac3))) (q (q (w 0x3b761f883f30739 0xc3c1858b330d8d 0x3b7e09681749667 0x5e40bb80cb1909) (w 0x3b8e09085d89dc3 0x18e643488c10c71 0xe82460cab70b89 0x335a772c13106ca)) (q (w 0x3ec0c44cd78216 0x33fc7124ee7828a 0x9140c74cff821e 0x31bc3a78a0a9dd3) (w 0x294c2714eeb87a2 0x196c32985429ddb 0x18ac31289969ddf 0x24fc311894a9de3)))) (q (q (q (w 0x1c8c1ac4ef19de2 0x1f043df87509de7 0x3bd639187d28f83 0x4dc31b847f1555) (w 0x3be614a82cc9def 0x63a77dc141001d 0xb52164c4d10592 0x43c1e882c9010a)) (q (w 0x3bf66ee800e8593 0x1b45298ef905c9 0x111c21d836d001e 0xf440878393071e) (w 0x3bac77e443b9dd6 0x10ec161818b009e 0x251a161c3d1021e 0x3bfe3378ef98c4a))) (q (q (w 0x1d3c50d4f019326 0x3c0e08783d1071a 0x1d0430c87cd1de1 0x18444ca4f058e8e) (w 0x16b478285d91252 0x26740a78f011436 0x8ac0fc844b0892 0x46c0c784d50986)) (q (w 0x3c0c16482cb0316 0xf44087843b0586 0x247a161ceeb18f2 0x23b2164c8ef042a) (w 0xb2616481ff0412 0xb2e3ad8ba50db5 0x1a7c34d82f10e09 0x1a0a5d2c7350877))))) (q (q (q (q (w 0xf0c1d74eb39d66 0xa6c5f14eeb8926 0xda471c4f018786 0x3c0e10c8b549c73) (w 0xe7c1ce803d0279 0x1d842898ba89e0b 0x38f627a8e3c9e0f 0x3c263bf862d0f6d)) (q (w 0x3c2e09386371481 0x18be093862f0bb1 0x1422786c9e50f71 0x18cc52e4f0f912a) (w 0x16842a14f118c5a 0x1f5c6b04f138b4e 0x3c5e3a585c89e2b 0x3c66093820302ed))) (q (q (w 0x3c6e33985490cdd 0x3aa26eac4731ba9 0xcf42cd46f58dea 0x3c764348a5d114a) (w 0x26ba78fcdc5125d 0x13d42974f218e2a 0x2004424828e9e47 0x25cc36f89749e4b)) (q (w 0x3ca604289169e4f 0x3ad4435c86b1171 0xfee37483fa9173 0xa32795c6f91895) (w 0x1762796c8011092 0x82c25d4135826a 0x1bbc7544f2f88e6 0xa6c37586d29d53)))) (q (q (q (w 0x15443824f318d1e 0x9643458b010d3a 0xed414982e49e67 0x3cd639e87490f12) (w 0x202603287f31011 0x3cde1318801107d 0x3ce642888450519 0x12ec25f84630865)) (q (w 0x3cf610b885c9e77 0x3cfe1d087370d8d 0x3d06144847d15fd 0x16f43b281570bcd) (w 0x3d1612c837e9e87 0x1e927a3c07d001d 0x1bc43694f498e92 0x73a7a5c74d0e86))) (q (q (w 0x302a182c3050606 0x5446ae4c0b877e 0x219445986149abb 0xdf400d8f369e9b) (w 0xbec2704f4f86f6 0xf446514f518606 0x1de41be896a9ea7 0x4ea7aac79d0e66)) (q (w 0xb8c22d413b8fee 0xef45954f5785be 0xa7428e86d69eb3 0x186c44d4f5b8ec2) (w 0xc3c38e4f5d8c42 0x316c1498b049ebf 0x127c3e94f61875e 0x388e3b18e229ec7))))))) (q (q (q (q (q (q (w 0x3d9627a810d0b95 0x13d42e580210a55 0x3da61de8c6e9ecf 0x3dae1ae812d073d) (w 0x3db631b81270bb1 0x35a27b7c0e514a9 0x14226b4c10f19f6 0x63a7b8c89b1122)) (q (w 0x2bfa7b9c18d01ae 0xa145a34f75850a 0x3dde1008176968f 0x1dd27bcc75719e1) (w 0xa1415d4f7b8de6 0xec469d83b29efb 0x3dfe3da83a29a77 0x1ec774c10d1dd1))) (q (q (w 0x3e0e086818e9f03 0x38fa74cce990585 0x101c7874f85825a 0x3e1e3bc87989e1f) (w 0x2d461dc850116a1 0x3e261d087391ab5 0x392e3568e4b0d55 0x33527c5c1310bb1)) (q (w 0x3f40c44f8d8eb6 0x2f160278bc49f1f 0x3e460a280fd0315 0x3a7c9c20b1115) (w 0x33fa7cac02d01b2 0xe7267fc369077e 0x33246ad4f979696 0x5245094cc9825a)))) (q (q (q (w 0x2f942e44a13810a 0x3e661b483b097cb 0x1a727cdc5d50745 0xb4a7cec2ef05e6) (w 0x2c0a7cfc07904d6 0x2b227d0c6e1050a 0xee269cc2851a72 0x2ef27d1c4610236)) (q (w 0x12f25dec5050272 0x1d0c1c54fa5843a 0x34e47cd8f969f4f 0x36e27cdc28508da) (w 0x1de43cd4db980a6 0x3eae3038bb89f53 0x1eea7d6c2510701 0x136c42a8461106a))) (q (q (w 0x6227d7c4110836 0x9641bd4fb18212 0x3c40748af69f67 0x3ede64d88509f6b) (w 0x1a6a7dcc02b04ed 0x2772130c69f04c2 0xdea7ddc129023e 0x1c543db4fbd86be)) (q (w 0x54c5c246278c4e 0x30825c2c5b906e2 0x5e2143c2870a0a 0x16a434040a18142) (w 0x21441418b1a9f7f 0x3f0e1428e3e9f83 0x101a7e2c9ed06fd 0x1e6a7e3c1210256))))) (q (q (q (q (w 0x270a7e4c77d0836 0x87471d4fcb877a 0x2d3e3088b4e9f9b 0x3e227e7c3c309c5) (w 0x3f460968039006e 0x3f4e147884d1085 0x3f56238846710a9 0x2df27e7c4931f9d)) (q (w 0xba41bd4b7d8226 0x1cbe39786c69faf 0x29e27ecc56d14b9 0x3f6e312813713da) (w 0x214a7eec61b14b9 0x4e458d48538c1a 0x2ef61458bbc9fbf 0x3f8618883190d8d))) (q (q (w 0xdea7f1c10d0315 0x12e457f8fe5855a 0x32be6578f049fcf 0x2e0a782c2371f61) (w 0x87c6d44fb186e2 0x3fae13e82d09fd3 0x3fb602e812b02e9 0x3c527f7c4251fa9)) (q (w 0x49c0b94f158c9a 0x12e27f9c2031fe3 0x176a7fac4bd035e 0x3fde7e384070a0a) (w 0x7dc02683270551 0x3fe61138e37094e 0x249449a8e37123d 0x30842b9871e9ff7)))) (q (q (q (w 0x3ffe2f9873a9ffb 0x22ba7fcc64d1ff1 0x18cc2eb90018ae6 0x40161188688a007) (w 0x292803ce6f0bad 0x1c043cd40a588ae 0x39362258e4ca013 0x25b449e8f151315)) (q (w 0xc24148500b9302 0xae2148c2b9057a 0x1f9464a500d8082 0xda471b500f8896) (w 0x89411f8940a023 0x4056360873aa027 0x3c3678686c30745 0xed43b1875f1365))) (q (q (w 0x9642108380a02f 0x10d66668434a033 0x9741c04ccd85d6 0x109c804501b883e) (w 0x40766218940a013 0x2a3e08383bf151d 0x2a7280ed01d12e1 0xf1470f4a9d877e)) (q (w 0x1ba43478bf09c3f 0x38ce719885097e3 0x407e4bb8c43128d 0x2fc64d38bf1135d) (w 0x40861e284950765 0xeca811c2a50dad 0x34639e877701a2 0x4096245849105c9)))))) (q (q (q (q (q (w 0x1bf40eb50278766 0x27a0b7c7ad02de 0x6c15e409f8026 0xda454e41d78026) (w 0x40ae19a8850a053 0x40b6129841f0701 0x14ea67cc78119f1 0xbcc382502f8efe)) (q (w 0x40c612c88cd0702 0x9641ae825313b9 0x40ce053805493bb 0x40d63c083f10f75) (w 0x26644d68f151285 0x1d7c810503792e6 0x40e63af83b8a043 0x40ee492845112d9))) (q (q (w 0x40aa81ec3c50311 0x106c7de502b8676 0x119423788509f7b 0x41063998798a07f) (w 0x1c243af849f1925 0x410e3c287a512ee 0xaa2822c7d71339 0x1e1c2a15047809a)) (q (w 0x403601c900ca093 0xae2825cd61128d 0x40342ed803d006a 0x1ac40138e34a01b) (w 0x1d7c24a8cee9c6b 0x41363f289a299df 0x413e3ec87d71301 0x4136827904d1315)))) (q (q (q (w 0x1f644b68b671279 0x10ac1c0504f8f0a 0x1ecc346505184a6 0x1a361d0839f050a) (w 0x1aaa80ed01d1221 0x1c8c76950538e8a 0x4c46594ed38eb6 0x415638482769967)) (q (w 0x4ea82bc2850a11 0x14242ed50598196 0xeec1e8890aa0b7 0x24441198904a0bb) (w 0x40744d14a239446 0x5641d7501d92c6 0x247c6218934a0bf 0x11a442a5061924a))) (q (q (w 0x41966038f62a0c7 0x392452e84750c71 0x419e2288ec88c73 0x1eac2b183050e1d) (w 0x89c0524305839e 0x115c3c28304814b 0x261c1128930a0d3 0x41b6041852aa0d7)) (q (w 0x176a837c7df1339 0xd7473650718a02 0x1394223848ea0e7 0x123c26f444789c6) (w 0x111c1a2834b166e 0x41d62808ae8888f 0x404c4958233123d 0x13941a5848ea027))))) (q (q (q (q (w 0x294c26d507789be 0x294a83dc48d20f3 0xe4c1c688bf06d6 0x10fc529507d8896) (w 0x42062478eeca0ff 0x1f6483b844f087e 0x293e1158a4ea107 0x139426f848b14a5)) (q (w 0x30cc5298c80a10b 0x1f32640d085087e 0x39f2843c75f093e 0xdbc20783b103c2) (w 0x7863af8f6105ca 0x1e7a73ec0891c9d 0x1ccc1bd50898846 0x378e3758de2a117))) (q (q (w 0x4236209841f10a9 0x1a7a847c21911d9 0xcb40fb50918d16 0x1d6c25087cf2127) (w 0x35da250cc4505ca 0x1d7c8324d778952 0x24c38750658f0a 0x42560e787ab0122)) (q (w 0x3bd63ad84a91de9 0x128284bc59f018d 0x2d042a144a19aee 0x88411488ec9aef) (w 0x247c11a88eea133 0x105c25d5099a132 0x378e1368de2a137 0x29aa5bcc49f16f1)))) (q (q (q (w 0x4276252849f0882 0x2a7284fc20711d5 0x11348404a9d8532 0x10f63ef9077087a) (w 0x7942228347017d 0x113604781c9039e 0x2fa83bc3310979 0x1640bb50818156)) (q (w 0x10f61e1843ca143 0x397a539c14d14e5 0x88449e50a3824e 0x6741724a4f949e) (w 0x11140e781cb0122 0x429e119893aa14b 0x42a609381fb02e5 0xb92855c26d1eb1))) (q (q (w 0x421224ec4a3093a 0x42b61e1823f08a2 0x41e27e7d07f1f9d 0xd2c6875079833a) (w 0xd2c0f04d0f9ec2 0x78624a84dd068a 0x324c5ad858b0cbd 0x3d8624f8f60a0ff)) (q (w 0x2be14a80af00a9 0x14cc02886f10a3d 0x19e632486790a56 0x3a857caf10f51) (w 0x240c858c0ff0222 0x2a761b48a9ca167 0x42d620f825d06f5 0x388a85bc3711c45)))))))))) (q (q (q (q (q (q (w 0x2f9c17250b986d2 0x1d345cb4be7888a 0xa3a85dc6f11c46 0x3b9465990bd8622) (w 0x430614d8e46a17f 0x41ee0e5819d20f5 0x25c2861c4db0696 0x347c1d750a7a14e)) (q (w 0x38e457882930946 0xa6482f4c7198e2 0x3f3e7e79084a0bf 0x3f3a856c7e52159) (w 0xb5a7e7c7e50466 0x9b474d86f714a6 0x431e1a5848ca18b 0x30ba746ce8d09ca))) (q (q (w 0x30be227843f14a6 0x1d8c7288bb71e61 0x1ee47af84b89ca3 0x127458f82e49e63) (w 0x3d7e5d89078963f 0x35d283ccd270971 0x2e5c3698bb70946 0x2a9655290ba9aeb)) (q (w 0x2ec2864c5930ce5 0x432e8428bcb068a 0x43360a4822d0311 0x2002867cbb70da5) (w 0xcac5db50d18256 0x42ec7118f4b075e 0x13c42954f4b8536 0xbcc68550bb8b46)))) (q (q (q (w 0x2cda869c3191a17 0x7d286ac3691cea 0x9a45a250d7865a 0x1124535907aa1b3) (w 0xb945868ca494d7 0x41ee0968172994b 0x31443d2855b0d09 0x436e3c287d70c9a)) (q (w 0xb92679c06919e5 0x2d1417250dd8e12 0xc745788e4517de 0x1bdc5a2c2d305ae) (w 0x3a722c26d010a 0x11041c950df80da 0x2c6c7ae4107820e 0x1a246fa867ea1c3))) (q (q (w 0x1e9429e853f0ab6 0x9b45a24df598a2 0x20044698704968b 0x37e63aa8df8a1c7) (w 0xe341c9836b1055 0x33ca872c4411057 0x126c6a64cf3869a 0x248c228895e9a9b)) (q (w 0x43a639387d2a1cf 0x1db2875c0371e49 0x26e2876c7530fb6 0x1a7a877c99d1912) (w 0x11c483c50f186ee 0x43ce28085d6a0f3 0x14bc299857d0a3d 0x43de3898358a1eb))))) (q (q (q (q (w 0x24c287ccfc70a75 0xcb43e950fb8472 0x13dc35950fd83ee 0x1aba87fc6f704de) (w 0x9bc27b91018e7e 0x441610f859aa207 0x72a883c0370d91 0x14aa0f3d0c303ce)) (q (w 0x192c05a45898b12 0x136c0f981ef06a2 0x3bac5488bb11ebe 0x3d7e1e1823f0926) (w 0x44261d083111a25 0x3a9a367c6cf0e05 0x19b2263ca53098e 0x128c1dc4ea7a00e))) (q (q (w 0x394614d8e51200f 0x32b2885c63f0a85 0xf8451a4cad8a02 0x443e12e8a5ca21b) (w 0x344a809d01309bd 0x140c579511185de 0xa2c5754af38a0a 0x43de28090f6a227)) (q (w 0xdf41bf841f04c5 0x445e4008fd4a22b 0x2d32728c7631ca1 0x1bc47094b4d86a2) (w 0x418e2319062a233 0x1d6c39184a916b5 0x10fc2468eeca237 0x3a361158e8d089e)))) (q (q (q (w 0x440a523c709148d 0x414c3d24eed8dee 0xe02829c70709de 0xbbc21a5103802a) (w 0x32043c281e0886b 0x20c16b41e18786 0x447e22287a8a23b 0x30bc27290c709bd)) (q (w 0x95c4ee4c2f8466 0x431e18f8a7c93bb 0x448634582590d39 0x324a891cd97091d) (w 0x44963c287cb0b16 0x3a1a893c21b1641 0x429c34151298436 0x44b62088380a257))) (q (q (w 0x30a68538c291275 0x24ec61489e92255 0x34ea895cbcd1853 0x29d258ec3b1163a) (w 0x2a5c466512fa0a2 0x1bcc3b64a978702 0x2bc45238c44a263 0x1762523cc930952)) (q (w 0x41543574c458236 0x9d435750558d56 0x2fe44ab513389ee 0x44de1b78e46a26b) (w 0x3e3289cca5305a9 0x1c8c3694f8d8e46 0x294c59782cea277 0x1a3c74d826d21b2)))))) (q (q (q (q (q (w 0x8ac0a48c1a9d37 0x26e64c809aa27b 0xa6c76190251c8d 0x3e3289fc3cf06d2) (w 0x3e36619844f091e 0x3f3a8a0c0631d39 0x3b0c8124fcf8786 0x4b409390a6a287)) (q (w 0x4516183912ea14f 0x1d6c1728b2f2275 0x2bf62778afc965f 0x3cd63a290d91e69) (w 0xfda75dcebb05c9 0x11b425d43f78dc2 0x451e107892aa277 0x43da8a4c00904ed))) (q (q (w 0x119c5dc50f784fe 0x1dc28a5c7bb0f6e 0x245c4bb8759079a 0x453e2cf80c0a29b) (w 0x454665387230889 0x2d6a8a9c723194d 0x192c33f4b5b8e56 0xc841a951558b3a)) (q (w 0x22ea8abc0c90182 0x16543395159893a 0xf340a4818ca2b7 0x1864312904aa2bb) (w 0x35867778d60a097 0x3aea86ec78921b9 0x3aee3d58709093a 0x29d28afc7070f49)))) (q (q (q (w 0x8b44a3516188e2 0x45964ee837aa2c7 0x27aa8b3c05d02ed 0x29728b4c683179a) (w 0x156c628516b86be 0x8f611e80c6a2db 0x11143d490dd0f59 0x2d6e8928b5aa1bb)) (q (w 0x1e9222dc40108b5 0xa84803516da2da 0x5248498b66a00f 0x24c2b25093894e) (w 0x13be38384ef0b4a 0x401a8b7c25306f5 0xa404e50078ec6 0x3da61b48f68813b))) (q (q (w 0x29ca1fdc76107f5 0xef485c4a738792 0x293e0d58a4ea173 0x3a62580c6e11601) (w 0xf547cf4e9987a2 0x10f611f843c9f3f 0x41f2509c3c91425 0xf84718507d879e)) (q (w 0x1ffe17687fea2e3 0x3df2317c5af0c5d 0x1d7c7b14f7d8dc6 0x43561e790d49ec7) (w 0x3292862c3cf2189 0xf0c8424ca58882 0x111e1e78446a10b 0x3912865c3c32195))))) (q (q (q (w 0xf6c7464e4587aa 0x32061e18c809d1b 0x29aa84ec3bd2139 0xb7c8324a6b879e) (w 0x131e26b84c6a0cb 0x2cca26bc6eb1d35 0x1b847994b338512 0x3463a480d09d37)) (q (w 0x4482799c005217d 0x1f640f050bf8dc2 0x430e11290c283c3 0x79a614c6651851) (w 0x142c1c641e7844a 0x45ce22b81152243 0x170c2af8cbf0ee9 0x1dc439e87a50e82))) (q (q (w 0xf142604cbf8fc2 0x33ce1118cf2a2eb 0x29aa638c3bd18e1 0x1f946174a6b844a) (w 0x135e1e784d6985f 0x3aea614c7e51851 0x88c2264ebb888a 0x45de3f08da4889b)) (q (w 0x3b4e6498ed31cb9 0x321a6fac7871be9 0x35d2643c759078e 0xee26bac29b0ec6) (w 0x1cb28bcc73d0e92 0x2bc29883590b06 0x2be28b829d00aa 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(5,963857191877664901),(12,8412530502476195242009),(15,247720521641435143),(29,118209782390935),(68,468430992672219143),(69,468430992873758767),(70,1918587497101152796676),(77,61662338081325388810788996),(78,108313439338637),(79,468396903785209861),(80,122405252013124181435760646),(81,563000535318634528),(82,344406966016805578102372218072538373357716),(87,628943666177667785952968376455),(90,113260906021007),(93,2029367050631890780169),(102,1148553159339401366),(104,9261094287949012394078),(105,562985691508899871),(123,3837377657284981891077),(131,6789217066326187810969),(154,423386199231815687),(157,16321605477540953080250372),(173,1108003719927292039),(183,633901771608996330661837840452),(202,7932969250889076744342),(204,999917325447741572),(212,65892360838755939798630540),(218,9445872482560035291284),(220,118207633686553),(221,9187550532977523703905),(222,7674552683927042113669),(234,118209647886470),(235,468400752277233669),(236,184724061036560),(237,108312969494662),(238,9076779987195460681878),(239,468429892825489444),(240,631425892489710327135999434904),(243,477901681466841688566125486228),(244,8227964015537009361036),(248,5152281742740121736583994464714894),(286,68009751991577410062631048),(298,1108007568553697430),(304,722988418740655753939327975428),(323,4464575992130506661895),(328,727940178934492589958258294790),(344,292760367212527647),(353,1008912431551160473),(356,711654512695975969),(357,77077544414117043620905126),(365,69826370846779),(366,220455974060076),(378,1026918033095172228),(382,623979815286658158755778363540),(386,76473782489586229948162196),(390,247725469846462489),(393,30239925592079),(395,1679508),(406,16040902799),(417,1148537766177030348),(423,58337681405931763935740049),(427,105564995911824),(428,1071984270166769830),(435,105559626096665),(459,7564011834922329342097),(460,8523224525002509770911),(466,136904567087257),(471,855785096552431766),(475,828761848849604741),(503,141304359002176),(506,4021840617514677665836),(507,486445391383175204),(508,1837529677708247086),(509,130857387729111),(511,572025876515348512),(515,224851335888900),(517,1108009767241474203),(518,14610114074992051601452),(537,1819489987478298665),(538,37479061866046405432614940),(539,626472620363583494314794393752),(540,468430992873545735),(541,110016824845891428028088388),(542,9408852893623184072861),(544,103915996954781),(546,139100905914525),(547,9445881489759290073248),(550,5131868101517745363237142298427525),(557,7084410015749225414812),(558,77078282130749907755303060),(578,571992890025566240),(580,120897230824728158263427102),(582,106115691282591),(583,140200686117036),(590,105015642783903),(591,140200551833772),(592,77380661294707545067479190),(598,7748447747163028619411),(599,628947895979257966596365402260),(608,9408978994412817670304),(611,77682560577619534850367654),(619,9335092958717990576297),(631,1139536613564719249),(645,1466516),(657,846777897163571333),(666,9408947493957323702462),(667,2515249074903823188992562502352900),(669,224306412503116),(678,85766269542453),(682,37782953708079925550268453),(695,101167217836179),(698,38387453479846891496267846),(700,136905707946153),(701,1761476),(706,1035950524204638342),(708,936862535101046920),(729,118211594346631),(754,122060220711062),(757,140202162249863),(762,752158315127275528),(763,314465183056012789434441646124),(764,3837386691975785865248),(787,572024229798355023),(791,50033617788953),(794,1824010081726464031),(796,1947346557761733558664032065798188),(797,1139540459775164573),(819,572024229194244175),(828,5172571589354364912007824364724360),(838,8275537585286510760625446454632470),(842,247725470584791078),(843,572024229395554336),(844,572008834085085206),(870,8080520668986331078804),(871,4021840609816753848364),(874,1031423831812808851),(876,140204713124028),(890,136904567087273),(908,224305472905220),(909,106115154485405),(919,554003234286264358),(951,1148557009912398008),(961,14905536733288342437946),(968,9076667383459068944534),(970,563017030409265229),(992,9482775003198496850098),(993,9482774999350541738150),(996,77380661420849021262217422),(999,1153061708313116862),(1000,572025877991768095),(1017,213856219611140),(1018,571987391796207641),(1019,216055242866692),(1020,463926292258414633),(1021,1121500773102297238),(1022,213858904293420),(1023,4575283464424686755886),(1024,222652312633348),(1025,3318039),(1026,16980598910),(1027,74355727132377067642077332),(1028,1475820599486753849348),(1030,3252489),(1031,3318025),(1032,3350793),(1033,141304223744064),(1034,1918587496001439842308),(1035,14094540948),(1036,15503966423),(1037,141295700901952),(1038,69825297104955),(1039,140204712927420),(1041,69825297129531),(1042,3252501),(1043,122060219670551),(1044,3318037),(1045,6936804533563708219540),(1047,1153060608666992819),(1048,137997232881726),(1049,563017030140698653),(1050,1824027674583752780),(1051,3318043),(1053,3219749),(1054,3252517),(1056,1783495277937418316),(1058,3252519),(1059,9445602261634590695440),(1061,3350823),(1062,216057927548972),(1063,14646976032994075500562),(1064,217707194990636),(1065,563003284902903825),(1066,222105241501740),(1067,224854020571180),(1070,563003286043754525),(1071,4624854909797813294788254985568404),(1072,9445872513896786960416),(1073,562985691710226461),(1074,213861052039244),(1075,127008492937366),(1076,216060075294796),(1077,191870819483724),(1078,463904850170945558),(1079,4686035998007800373303),(1080,115461875736723),(1081,14429888645),(1082,1108003719927685279),(1083,828761849185288349),(1086,609136625549358428175966994566),(1088,3350847),(1089,869295344739147911),(1090,127557309087877),(1091,8486213912470197968921),(1092,3252549),(1093,571992890495336480),(1094,3318085),(1096,3252551),(1097,3318087),(1099,222657145061452),(1100,1824007332880343058),(1101,217709342736460),(1102,3320801288470640820242),(1103,77380661434351023514378446),(1104,968382783817826436),(1108,2023572),(1109,3318097),(1110,118199647674390),(1111,69827377872990),(1112,3318109),(1114,139654017458350),(1115,35737282273297),(1116,37480131907819716311875612),(1117,8523251547150365327510),(1119,77078355922228152618000549),(1120,14094344326),(1121,119861197504711),(1122,569517405582540486678446145689),(1123,4422080338314117699579800034803847),(1124,54429382639636),(1126,3984965149811403989012),(1128,31435871794158843363450912),(1131,391848905400557599),(1134,3984965149812410720297),(1137,3837377668281373466665),(1138,14161584262),(1139,1212550),(1140,1134992872366907445),(1155,833201119059836952),(1166,6678405971103772573720),(1204,1116976830227611700),(1247,292766964819165215),(1248,292766964819157021),(1249,9076653869361651949718),(1250,6936804533563372576901),(1251,69827377741886),(1252,572025878461472799),(1253,6383316631413488566420),(1254,69825297276990),(1255,10268852361),(1256,1148541613997826208),(1257,436896997308620825),(1258,7121289988699581522068),(1259,140202162667727),(1260,572025878662799391),(1261,1824002384541089808),(1262,314454301432251563378183651334),(1263,1071984270166614182),(1264,8744707058774215925929),(1265,18135842856281024290144260),(1266,67624126308374),(1267,572008833883758614),(1268,1013432525530955935),(1269,123710025072799),(1270,51682885394454),(1271,86321663099012),(1272,436899747228540957),(1273,2056340),(1274,9445872513349582479508),(1275,34088551882774),(1276,391847256133115935),(1277,140754603188460),(1278,1148539965200285846),(1279,69827377725500),(1280,56826191963905616159858828),(1281,716156463526068356),(1282,87421443301508),(1283,123709488226454),(1284,14094073989),(1285,14094344325),(1286,270245118056046617),(1287,373834506756661273),(1288,140204713124076),(1289,1013410532815003801),(1290,7121271962204766388360),(1291,495453140528439366),(1292,140204712665276),(1293,14094344345),(1294,140754199969918),(1295,1157565308677881920),(1296,828755250907390100),(1297,869283245211238424),(1298,140754603188412),(1299,140204712665269),(1300,16711999672),(1301,1148541614937350304),(1302,1148557008301367469),(1303,1148557009912512744),(1304,140204713124071),(1305,9408668240539762811030),(1306,140754199969961),(1307,9408668240540568117398),(1308,833250047998476328),(1309,9076843046387410722982),(1310,7932955736791659724950),(1311,127008023134358),(1312,572017632124526614),(1313,118210855846020),(1314,1720525),(1315,633902378470275646072586412191),(1316,122060220391559),(1317,572024229194113079),(1318,55616233081574212350754844),(1319,725165861937610782),(1320,84122639171612),(1321,106115355779241),(1322,30240126828564),(1323,819739254820618292),(1324,1143998427991883828),(1325,10268876852),(1326,3320765255823988736044),(1327,140754200223928),(1328,7932928714643804070023),(1329,140754199961781),(1330,846777897163399315),(1331,103366442524819),(1332,99515802632324),(1333,7121258456903845126292),(1334,1153060609606557877),(1335,1761428),(1336,9408695262688423854230),(1337,855784545856987271),(1338,18135842856281025699545094),(1339,68915560935102388437680265),(1340,391848905400533023),(1341,140754468380829),(1342,1153060605445677230),(1343,833250047327371304),(1344,127557107761288),(1345,105015844151461),(1346,8560081976655523119113),(1347,13154623635),(1348,13758603411),(1349,1153061709319413917),(1350,100617327526020),(1351,1139511323186667673),(1352,7010591510958125162646),(1353,882808893205676180),(1354,1031427680908943508),(1355,633901768509582986077412818964),(1356,69825498669118),(1357,950360688727212182),(1358,77075773324008039138902151),(1359,140204444229816),(1360,9445881507353287975065),(1361,1040432680804884615),(1362,8523224525001905586308),(1363,1126021967331434643),(1364,8560158544446727987336),(1365,572008835561537558),(1366,118207768879236),(1367,7932928714643804045462),(1368,824242854582861956),(1369,100615582834820),(1370,563017030140600349),(1371,12147925126),(1372,563017030140657693),(1373,1687700),(1374,135254830145686),(1375,391851654179504150),(1376,84122639843460),(1377,10268876934),(1378,1121489226686472340),(1379,716156463458975889),(1380,571992890495352870),(1381,828750302903738501),(1382,463906499438460975),(1383,9371954918370892693659),(1384,5152286701149998147341654684778638),(1385,127558718603428),(1386,14161658060),(1387,86321663197318),(1388,562979093835186205),(1389,711652310518341665),(1390,201766424133708),(1391,4095636601008770613294),(1392,743151116342337574),(1393,463901001544548359),(1394,1044961022799282309),(1395,9445881522749001547998),(1396,83018967040070),(1397,2140029502323630850052),(1398,9298203974172413624516),(1399,76171071437359852419358856),(1400,139100905971886),(1401,31133160660864922755940356),(1402,32989040255012),(1403,2089231806845254059076751080964100),(1404,1121496924677243028),(1405,572010484829143110),(1406,1139538264443338957),(1407,34088551882790),(1408,463926291520200745),(1409,3837377660034230853670),(1410,100617327853740),(1411,571992890495377446),(1412,9335160511064878760114),(1413,572024229194031135),(1414,140204578291884),(1415,1121531562716225717),(1416,4685909891719534927897),(1417,391830761847857160),(1418,140754200363239),(1419,9408961004756541432034),(1420,9445602261633114284177),(1421,218254266122244),(1422,42540285907390561996526975170991505576),(1423,549700692219197856098387468438),(1424,184665178586136593),(1425,38387896237737305700835372),(1426,83015275585556),(1427,563017029805252677),(1428,8560329705973257527462),(1429,846777897297813668),(1430,571996610207115187458072174742),(1431,77077581330138582339649705),(1432,6936818032816711508108),(1433,468430989786751023),(1434,468430992672694351),(1435,106115557138606),(1436,9482747975546707083364),(1437,141304358969468),(1438,141303955308668),(1439,9224371956382669463709),(1440,1148538315596882077),(1441,828761849185280148),(1442,76473118411300978417803400),(1443,3800308532600386084889),(1444,864776896871931929),(1445,69825297104947),(1446,477901681466904744458668204177),(1447,563003286043729945),(1448,609126650398519927660924878935),(1449,477902286077393007963029151904),(1450,292766964148076561),(1451,927853684095951003),(1452,81915763957782),(1453,77380661434359820144066734),(1454,6715326459403781218327),(1455,85765463941141),(1456,139644487065687),(1457,30240126844950),(1458,14631452878),(1459,9408965508355497320607),(1460,238708374114467845),(1461,6936696435076882399379),(1462,292766963879641105),(1463,68725651243059),(1464,563000534983155732),(1465,98410317651988),(1466,7084252354570109820981),(1467,9076653869361651695667),(1468,631423775762676315618001911977),(1469,67626274054214),(1470,15369216133),(1471,1121531562716209305),(1472,1126035161940942995),(1473,63475173286816934754680979),(1474,100615985537171),(1475,824246153520529555),(1476,136901614051380),(1477,565269),(1478,562985691106377760),(1479,14430011540),(1480,562985690770677785),(1481,572024228724351007),(1482,486445941139071012),(1483,8560329705973257527465),(1484,4058752127208035762198),(1485,140202431144134),(1486,6715263390865646936089),(1487,62870636662092569238446216),(1488,1121523316177813670),(1489,6936754982421794029713),(1490,110016824845891427021455428),(1491,9076811512392852299974),(1492,1108009218089869510),(1493,118210789040275),(1494,118209782145156),(1495,9408965501208202059959),(1496,106115557081245),(1497,8412562077158187901096),(1498,9076694401758298259591),(1499,139654017376430),(1500,38387490413869084560539692),(1501,58337681387915716360143005),(1502,468430991934283783),(1503,8781695141208258961583),(1504,1148541615004664012),(1505,69521019982603231002017926),(1506,828754151395762311),(1507,6789217068524942598277),(1508,572025877991710751),(1509,77378373727311667630702749),(1510,140752589529248),(1511,9076838540034976899143),(1512,9076626847213796245527),(1513,563017030878896181),(1514,828750302635278469),(1515,136904701681848),(1516,1747456585514975276),(1517,9445602263833815277713),(1518,71937838568131166416920721),(1519,1153045214564835488),(1520,75564874335441879278280861),(1521,9408708773487305965734),(1522,7748299100884245954596),(1523,76470978332270053733671060),(1524,9076843046387410083975),(1525,77380587377133459514589332),(1526,115461875736729),(1527,1022420481855627428),(1528,1148526767771533412),(1529,118210654806169),(1530,9445872500153832145056),(1531,1013430327111630998),(1532,125352446599209),(1533,8523224525002509566087),(1534,100066162040855),(1535,67102393539577835217404049),(1536,9298023808193663434908),(1537,8449437547608159715461),(1538,9445881521099733713007),(1539,9076874545743393079471),(1540,77380661434328480975610037),(1541,9076622342514455814294),(1542,76473819184913246393303190),(1543,495453140528439334),(1544,8523251547150365376687),(1545,8523251547150365401238),(1546,1044962121102721159),(1547,79169199677481),(1548,67102172214685994126139542),(1549,77378373727311667563593878),(1550,9408668240540769550486),(1551,6936718953624775065733),(1552,544992186539229222),(1553,1148524020133961878),(1554,8781650092015765151889),(1555,94569275629716),(1556,76472860044298903668310046),(1557,1121520015226888373),(1558,6494006103054195196039),(1559,9335065917328412975263),(1560,74355948497810652570771591),(1561,139101174472878),(1562,140202833862860),(1563,9445881518900173586611),(1564,115458654150789),(1565,9445872513899606876357),(1566,69827377872958),(1567,572025877991792671),(1568,77380661402821421431185430),(1569,1148518522441425049),(1570,83019436843090),(1571,125355601207437),(1572,140754200363223),(1573,136904768676024),(1574,563003286043746333),(1575,1153060609606918317),(1576,1153060609606844620),(1577,140754468765844),(1578,8523422683936004055175),(1579,572004985123282975),(1580,32989040254996),(1581,9408668240540568223894),(1582,571992890830749727),(1583,292763116058705949),(1584,84122639941766),(1585,571992890360979485),(1586,2109620692289712716710386317246500),(1587,1144014365272825887),(1588,819702965299748895),(1589,819754094066933791),(1590,824242854582960260),(1591,828761849185247365),(1592,9334876759545986932884),(1593,126451958227045),(1594,64987068543702455215636612),(1595,14161068164),(1596,99516071067780),(1597,9445872513899875303634),(1598,1148557008503054546),(1599,292764215905869853),(1600,9445872482560169549984),(1601,14094073925),(1602,342311506240749574),(1603,1139547610023469239),(1604,140204444491960),(1605,4612172464368527310884),(1606,84122438541444),(1607,130307430383781),(1608,140754468921532),(1609,9445881522749001416894),(1610,77380587534761645697310888),(1611,752158315597078564),(1612,106115355779217),(1613,1787959290313760772),(1614,5132014187207978750598971510653073),(1615,1130538760830238870),(1616,144131132672245765),(1617,828761847977156741),(1618,9408654724793481027741),(1619,9445881522748464226476),(1620,122604070322238),(1621,7932901679850289528979),(1622,122608901873746),(1623,1744440747103489872843257378029572),(1624,1139547610023387289),(1625,47832917008403),(1626,34088551653395),(1627,74356059178275094828146838),(1628,968380035039142047),(1629,88520819679252),(1630,572010485097168925),(1631,139104932864184),(1632,74355727132375417971966087),(1633,572025878662602781),(1634,869298094457921700),(1635,1148540514956067020),(1636,391851654649405465),(1637,140754468438203),(1638,37479061866046405634015260),(1639,1148557007630377119),(1640,1139516820879220884),(1641,7010591510958125006983),(1642,9408979023553499766974),(1643,6789217058628868120709),(1644,14094344349),(1645,14429888669),(1646,99515802730630),(1647,1139547611432755384),(1648,1004420928229703839),(1649,122609976574111),(1650,1823973793681547270),(1651,69822679752751),(1652,247725470047715335),(1653,7674638256169058181253),(1654,247715573772001288),(1655,1148557008100139191),(1656,136905708314808),(1657,6383334645262242160775),(1658,6789122482486937452679),(1659,828749752879423623),(1660,69825297080351),(1661,828750302635262087),(1662,14646962519995230396420),(1663,8412539555860442194052),(1664,68915560935102388437680260),(1665,869298094457921684),(1666,869283249304879120),(1667,279253416822431769),(1668,1807965588250882678806),(1669,32945590042491546430193692),(1670,5111781306086673683860640257933472),(1671,5172492351217105772658322333474966),(1672,38083524784860919274766366),(1673,38083524784862568542208030),(1674,121332028120386467543837097988),(1675,1720341),(1676,436896997979987999),(1677,1121526065091354820),(1678,824246153117843588),(1679,100615985488004),(1680,968387732626989206),(1681,68725651243067),(1682,68725651234845),(1683,69827176046639),(1684,69825296998447),(1685,1148557009039663292),(1686,178126320082948),(1687,614076294861681134167680811156),(1688,135254360244374),(1689,9187519006128649724039),(1690,1121500773102297223),(1691,4575283472122610548780),(1692,38387232159441056772317225),(1693,609136019573626447386241253544),(1694,140204712665245),(1695,1121527164602982497),(1696,4575283472122610548785),(1697,58337681405932864185557137),(1698,53198824209243672341971077),(1699,2361444477154332344336),(1700,3984965149810598518789),(1701,405368501919383568),(1702,9408965514402811355295),(1703,1876178),(1704,828761849185239188),(1705,1035925232349929606),(1706,8449437547608159789189),(1707,1761301),(1708,563003285842878496),(1709,391858252256043033),(1710,122060220588185),(1711,19042574141505591390339090),(1712,9445881522746182525087),(1713,9224493560170953719986),(1714,1720453),(1715,30239858483222),(1716,846777897163423897),(1717,238708374383042582),(1718,436878302859436054),(1719,486445941273698372),(1720,436884899660742676),(1721,68725651284027),(1722,42207694957195736802066763856286572694),(1723,9408785346777008300189),(1724,1139516820879220900),(1725,1153045214363123867),(1726,1212549),(1727,1286277),(1728,1148545463832297679),(1729,123709488226464),(1730,1071984270166999255),(1731,614076294640315697284754096276),(1732,9445881514501254799550),(1733,1040449725517054102),(1734,15369650324),(1735,70126147096801536703266948),(1736,1876116),(1737,869287647083937940),(1738,1153060609606557853),(1739,1148557008569901229),(1740,129757943210148),(1741,1761413),(1742,1108003719927685270),(1743,136904097587350),(1744,9187347846801680384148),(1745,571987392802840601),(1746,17181909223),(1747,14462468055461750177808),(1748,292768063391268881),(1749,572025878461554743),(1750,140754200355045),(1751,9445881507353287975057),(1752,1108007568553951367),(1753,130307430326444),(1754,136904097587335),(1755,9187519004480523124904),(1756,1108003719927357575),(1757,81917643235378),(1758,292763116192899092),(1759,292764215905853460),(1760,1761485),(1761,14094147737),(1762,14429692057),(1763,1044953324808372359),(1764,118211392823431),(1765,436900847075713049),(1766,139104999669869),(1767,1139534415682609305),(1768,123709487833223),(1769,123709957972128),(1770,571992890830741529),(1771,292766964819157017),(1772,1876183),(1773,15369412761),(1774,1212563),(1775,15503909014),(1776,15369142419),(1777,1040457421158785193),(1778,1013424279260496031),(1779,1139548159779283125),(1780,571992890830938160),(1781,1148541614736162970),(1782,1153061706366836926),(1783,140202833830042),(1784,140754468831428),(1785,140754468610253),(1786,633902076238739675422775754905),(1787,571992890495377430),(1788,136904701313193),(1789,127008022667411),(1790,9187519006129790566568),(1791,270246217769000985),(1792,127558718456006),(1793,1044962121103302792),(1794,436884902144081949),(1795,720660063086346375),(1796,436899747228540953),(1797,17114521807),(1798,14429888665),(1799,1108007568822427798),(1800,292768064196575261),(1801,70126220762173494038659208),(1802,15369183379),(1803,828750302635278471),(1804,828762947488784519),(1805,7932955736241568268438),(1806,1648386740299874343),(1807,9408708772936409096342),(1808,140204713017569),(1809,8523224525002509721750),(1810,828761849185206425),(1811,887310291930628229),(1812,136904768413849),(1813,123709018079327),(1814,1139516820879220889),(1815,454893802491289620),(1816,828755250907390102),(1817,30829748465705265861550086),(1818,71335072983970160288530573),(1819,9408663734191356371094),(1820,846777347407683732),(1821,562985691710398496),(1822,114362498031749),(1823,423386197419933718),(1824,8301958157414907936913),(1825,139654017433777),(1826,1139536611954204825),(1827,8523251547150365376678),(1828,38386715538020300621275180),(1829,71335183677961894102401192),(1830,1139514621720789020),(1831,727940178971584252433408524294),(1832,628943363872488966842255401110),(1833,711647912471830561),(1834,99516138307731),(1835,123709689569486),(1836,15101280465),(1837,423386197889835033),(1838,1153060609606541486),(1839,238707824627228694),(1840,572025878662783005),(1841,563017029805056045),(1842,8560068465856640852101),(1843,633893913775676830700539207837),(1844,16617114660564635238629881849370001412),(1845,563000534513369133),(1846,391858251249369095),(1847,1468229559052197894),(1848,4685909891719199383574),(1849,572004985794191385),(1850,74356059178275094828277929),(1851,292768064666329117),(1852,562985691710218269),(1853,70124745022643199228035236),(1854,727940178971584252433408524311),(1855,122601385639958),(1856,1148553160010948758),(1857,3006791),(1858,15369691284),(1859,184665178586120209),(1860,950360688592978068),(1861,9335097462319832539309),(1862,9445872482559229943961),(1863,127558718480548),(1864,139105000063037),(1865,139104999022653),(1866,1130538761300140182),(1867,572025879535558743),(1868,106115020169369),(1869,110016824841387825380556841),(1870,130618134431408136),(1871,869287647553724564),(1872,9076843046387410346119),(1873,1067480668794552456),(1874,8560320698774741164228),(1875,807167736801559851526183862278),(1876,136904701305001),(1877,8744783615018199654548),(1878,16845930644),(1879,62870599741582824055120008),(1880,761196308224721044),(1881,140752589545632),(1882,12839492372788973019164),(1883,4685909894469454929945),(1884,4685909891720273322016),(1885,76473782494087081736003741),(1886,544996034964398118),(1887,544992186538844167),(1888,544994935452770340),(1889,9334921796642577686697),(1890,4464575992129231691817),(1891,130307430121613),(1892,77380587534761644086501524),(1893,463926290647785513),(1894,178128199131145),(1895,454892702778163205),(1896,3837386660635610390535),(1897,633902378470293669817549070558),(1898,463901001544704022),(1899,1153060606586691772),(1900,140752589160593),(1901,47833453633555),(1902,33539064520742),(1903,391843405828882440),(1904,2804215865172004241414),(1905,423386199231766547),(1906,47832447107091),(1907,7932928713543084351635),(1908,8301904129062719258757),(1909,7121267464103569645718),(1910,135805055344773),(1911,140202699489439),(1912,1144031963700273247),(1913,9408884439712303276198),(1914,9408965504507206557855),(1915,69824827285535),(1916,86867928932439),(1917,716156463525970052),(1918,9933209732),(1919,711622073613213728),(1920,9408879915220948369577),(1921,292766964148019217),(1922,869295893689606294),(1923,127008694296791),(1924,69826371084375),(1925,572017631654305817),(1926,4685936904520669257750),(1927,3763487110841554223108),(1928,38386900045993434027507756),(1929,123709689569425),(1930,1148557008301383839),(1931,15235317908),(1932,391848903789715464),(1933,53332622811168),(1934,222853690697250030531020988462),(1935,1035946122063691804),(1936,126452360929359),(1937,127556637491333),(1938,30829305680793252013326340),(1939,8486529194685113376822),(1940,11342520344),(1941,136903627571369),(1942,16322195845417701916852228),(1943,572010483352567839),(1944,906210496653136089734894305340),(1945,10847144930335655264275),(1946,626473528533903912762921525398),(1947,30224768984008543076139012),(1948,17531416839961858464342022),(1949,14905261978522136944672),(1950,563003286044024861),(1951,4058752127205888016406),(1952,572013781216305199),(1953,122060220588179),(1954,454892702778335252),(1955,92918531563654),(1956,140754468831411),(1957,9371986422125726867606),(1958,3542193746400837730332),(1959,247606143699950350403966746630),(1960,9445800424966601416864),(1961,869294244623491205),(1962,9371756706103030153236),(1963,864795044384989340),(1964,846777347407683748),(1965,8560329705974398263431),(1966,1783478785128718412),(1967,68009198620786994177089686),(1968,9408668240540165546134),(1969,9408965508355497320620),(1970,1253509),(1971,13960265861),(1972,100617462030469),(1973,391847256133115929),(1974,572004986935042073),(1975,81917307691044),(1976,3763541157889266212870),(1977,828750302635253896),(1978,463904850171043881),(1979,139625333820366856),(1980,136904567349432),(1981,140754200338616),(1982,4464575966839121977352),(1983,4685972946511357853718),(1984,1013416031379726469),(1985,828750302635163781),(1986,423386197419933721),(1987,69827377856604),(1988,3210048751038498021398),(1989,423386199232012307),(1990,1148557008704118973),(1991,828750302635278483),(1992,968375085223272584),(1993,4685909879623900332063),(1994,108312298430598),(1995,572008833883758630),(1996,9076653869361651949734),(1997,38387232159450402621153321),(1998,468429893160902701),(1999,8560104494653659881605),(2000,3800484172986658979881),(2001,9076622340864583655447),(2002,436884902143983641),(2003,1112492474403037348),(2004,69827377856572),(2005,2576175538225075449395465706487852),(2006,90713736257556),(2007,17631415408447654716592887725795045160654182137900),(2008,63475357754257671850197139),(2009,454896551270432809),(2010,2089231806845364757556692634509333),(2011,17531453733450004876681220),(2012,810742502202318997),(2013,21103522817663573781386730943732178948),(2014,68723436593188),(2015,123709957603473),(2016,143617668984422448746939432964),(2017,3800452665381587591190),(2018,3468379728164451172372),(2019,1842020078028251140),(2020,68726724976693),(2021,9076653868811761819798),(2022,4612122903329531928601),(2023,9335065917328345866399),(2024,391843405828792327),(2025,30829748429675369062522886),(2026,1819524072808636460),(2027,270245118056210477),(2028,33551012273072582468943916),(2029,436896996973273119),(2030,240189082819664412155060797484),(2031,14647106637931078631428),(2032,468430992672546863),(2033,828746454143139973),(2034,2213848007116476194855),(2035,19647332235249081842548777),(2036,436884902143926289),(2037,4706083583113257583045430704406660),(2038,391835709247488007),(2039,14905541204448350019613),(2040,391830761847857172),(2041,391848903789715476),(2042,292768063861006357),(2043,123616465476733266517180420),(2044,5172583969358076896419974768468118),(2045,440756830163169145189180882972),(2046,906210194384828244073138995238),(2047,441403896880578610),(2048,572025878461669447),(2049,572025877991931983),(2050,1153045213624918161),(2051,8523220018653901873302),(2052,563017030409134125),(2053,76471642207855933670211614),(2054,3837314625581896466439),(2055,76472970819338938235658408),(2056,9408663735840623812758),(2057,633883637795520632507118895132),(2058,4501469469831491633191),(2059,55617340012335922936791142),(2060,3726535066004918345748),(2061,454899300049461268),(2062,67704494910301063121977368),(2063,1148517421049888798),(2064,9408708772937214402710),(2065,74357498236005667501957255),(2066,106115691372716),(2067,74356059178275094828253334),(2068,9408663735840623763606),(2069,1783457341564592145),(2070,292763115857453076),(2071,1837538475210555468),(2072,901257829137542566309928443924),(2073,59847953106111429574983815),(2074,69825297096763),(2075,76472970373431441928667166),(2076,9408695262138332397718),(2077,9334903781686459678748),(2078,7121267459154894831764),(2079,1783461190794838047),(2080,68726725247027),(2081,9445881522747860566070),(2082,141304359002208),(2083,1035923583082487951),(2084,139105066926284),(2085,77380661434325176601534551),(2086,1157564200911634496),(2087,636378258548810373966470758430),(2088,238715522013962260),(2089,1153060608398893261),(2090,626467786025566774630070681732),(2091,98530332310453589293457414),(2092,16321605477540953281576964),(2093,98531217826241567279726598),(2094,869296445055221784),(2095,7010591510957722427527),(2096,54709649410832983379918876),(2097,1819489987813892140),(2098,77078356052834191549022383),(2099,77380587534764392865570964),(2100,77078356079854138502127764),(2101,88521356869660),(2102,936857587298934929),(2103,141304358510688),(2104,109407246106646),(2105,391858251249393671),(2106,109411541114962),(2107,97311141642272),(2108,572024227247915055),(2109,391843406298685460),(2110,9408978994412616229012),(2111,5192928284428498070106432943407262),(2112,53199193144132843315757192),(2113,9408978994412817555616),(2114,9445602263833748250784),(2115,9445881521098123042988),(2116,563009333223759925),(2117,67623992074276),(2118,1819489987679658030),(2119,5756032705080064180249),(2120,468430992873914404),(2121,631424986385772028161695146137),(2122,626473226154690395735344709777),(2123,7637744768020833747080),(2124,725163654659670032),(2125,562985691710447648),(2126,77076068480927015890034836),(2127,5608458752490387791896),(2128,144128933447737351),(2129,391842306719981593),(2130,76470978278226308315119761),(2131,58337386136381010359820311),(2132,391830211957825556),(2133,1031427681043259561),(2134,9335065917328345866397),(2135,1153060609606459566),(2136,99516339626118),(2137,6678405983748827086872),(2138,454899300049502253),(2139,8523224525001905586323),(2140,1040432131384615062),(2141,1013422629388877957),(2142,10847144917140509089798),(2143,486445391383273513),(2144,8523251547150365376681),(2145,477902286077393007962492215444),(2146,1031430429688012936),(2147,1153060605647093937),(2148,114905475432480),(2149,9445602261084029583517),(2150,8301863596116719902868),(2151,628947897455209185316324098214),(2152,14942254526617757040644),(2153,274855634311405921422960656412),(2154,9076667382909313130665),(2155,72241804224151581202047130),(2156,9335097462319832473769),(2157,9408979013657022431391),(2158,1153060608197116061),(2159,761192459464155268),(2160,29319956398883712532529156),(2161,37480722140559335242121220),(2162,6789217066326523355284),(2163,9334903780586948034588),(2164,77078245480477032680243375),(2165,30829305680793252013350916),(2166,140204444549345),(2167,136901546721376),(2168,31435797993673398306627605),(2169,109407715909714),(2170,8560325195776425787526),(2171,1044962114592628775),(2172,27204041026120535947534340),(2173,123705863905308),(2174,5172633493308243056721180897829014),(2175,129757741392005),(2176,1112516666678870180),(2177,270245116042616837),(2178,101553347880813606199631905),(2179,3837386691973973352455),(2180,2555742085427971411525413065965590),(2181,1148541615004565708),(2182,140754199847065),(2183,250091091644622525645818544165),(2184,38083524784862568542150686),(2185,255033179546521786635035754500),(2186,722987208486467894123423760388),(2187,38385793133245025526792196),(2188,8523224525001905701000),(2189,9445881522747994398879),(2190,8560118009301034107025),(2191,1153060609606402205),(2192,103366442524820),(2193,1148557008569901247),(2194,9445881522749001294014),(2195,436871705521209361),(2196,436871705521192977),(2197,633893309312730979190870294558),(2198,103907405889556),(2199,18135842856279375626797062),(2200,140754200477925),(2201,1044961022799421573),(2202,125355600846953),(2203,8523251548799699968166),(2204,70124818818631641123307656),(2205,571992890830938144),(2206,77378373727311667563585689),(2207,9335092938926110187689),(2208,184663529318678545),(2209,9334921801040758481065),(2210,52892718456142193724915718),(2211,8264843959344669401113),(2212,810742502202318983),(2213,314473646016437503046470606892),(2214,140754198904856),(2215,7637672702180257267848),(2216,633902378470208070085325979805),(2217,77380661434351570652618924),(2218,140752589545631),(2219,515041091128496350622567727240),(2220,8523224525002106986646),(2221,436900846203306001),(2222,9187302795410767290504),(2223,1153060609606852813),(2224,2576026970911664750211264705363974),(2225,123705863905310),(2226,2576014589999930154452790685089798),(2227,184665178586136583),(2228,140752589160607),(2229,27203708975707367282163756),(2230,1153060609606844625),(2231,270245118056177705),(2232,1121489226686472342),(2233,139100570427549),(2234,9408978994412750373017),(2235,139104932913377),(2236,1130507972356915350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2728043,get4 s2728043 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2728043 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x160e24e8bff163d 0x30925ffce830e39 0x2bc2741c65b0e42 0x28b640f8a2d22a6) (w 0x7ca8bdc20f02e5 0x874481517d833e 0x115c64e517f842e 0x5dc02b852c993b)) (q (w 0x460e14289aea303 0x43a632d84a921d1 0x2c5a8a7c0ad229d 0x2c5e34786e70e42) (w 0x1a128c2c2270d09 0x100425551878b42 0x28ba255cf5716b6 0x2bc44154a2f8ea6))) (q (q (w 0x462e3718956a313 0x2bec7cb90f70f79 0x1904341518d8c46 0x37962ce8de4a31f) (w 0x46464a786e512e5 0x464e39f874d0765 0x18128cac517001d 0x1b7c4d951978346)) (q (w 0x11843de5199935a 0xd643a687130772 0x1764280811b0dae 0x466e311876315f6) (w 0x46760a483c92325 0xb9235bc6b70bad 0x269a665caf11996 0x1d143d4519f98e6)))) (q (q (q (w 0x1d341b78b2ea343 0x468e14d849f1c8e 0x3d3a83bc46120ed 0xec28d2c2d90826) (w 0x1e8c66582931cf6 0xda413686b32202 0x332e8558455077a 0x1ffa73dc4130ffd)) (q (w 0x96454b51a786be 0x1d8c3b689b4952f 0x46ae1b0837ea353 0x107c2198fd51f49) (w 0x18440083810826 0x9648d581791fda 0x4840b951ad843a 0x26e48d689a6a35f))) (q (q (w 0x46c62dc8b82a35b 0x278a8d9c12b02e5 0x46d680d838104be 0x225c73785f10bad) (w 0x4ac2ec51b79126 0x1f548d68956a373 0x46a68d48967136a 0x26748d6c7e10ed9)) (q (w 0x46a68d48763136a 0x46a68d486ed1369 0x245a8ddc78718a1 0x309a8d4c9772352) (w 0x1aac82a83010056 0x1a3c8dec4f315a6 0x172a8d4d1a90dce 0x1ba48de51bf8056))))) (q (q (q (q (w 0x1d3c1cc51c18d1e 0x47162d08680a387 0x37728d4d1a91369 0x1ac8194ddd8202) (w 0xa9428b8159238f 0x1db43f18986a393 0x46a68d487550dda 0x44928e5c3c719bd)) (q (w 0x8ec5e551cd892a 0x473e7c68a189797 0x2b4c82a802b183d 0x307e34786e909e6) (w 0x13fe27f91bf15c9 0x29f28d4d1a91369 0x26e28e8c4e10692 0xacc1c051d3a096))) (q (q (w 0x188c06842b3897e 0x1ea43c289b923ab 0x5cc08d82b30822 0x25f28ebc96702f2) (w 0x423425e8471144a 0x200420884130866 0x5cc03082b30242 0x475c4ae8fed02f2)) (q (w 0x1e1462789faa3af 0x1ea418187a4989f 0x4564627895b23aa 0x3fcc0b989370236) (w 0x12c41f691d7129e 0x26e28ebd1a90ece 0x2e7c61951d9a39e 0x23fc11791d10996)))) (q (q (q (w 0x113c3d44b9f8926 0x124c5cf88bb23aa 0x188c3398593128e 0x5cc02b811b23b2) (w 0x252a5cfd12902f2 0x2e7c4c351d9a39e 0x2e7e4ab8ff123ae 0x104481d91451865)) (q (w 0x3fb447a8bdb228b 0x253c4ae83e92252 0x3fc45cf893b12da 0x2e7e8d4876723ae) (w 0x23fc498845123a1 0x118441851d78926 0x188c22891d10f52 0x475c8ec88ef123e))) (q (q (w 0x86c10281f906ce 0x40ec5ed43678422 0x25b41f4893b11ea 0x81410d821106ce) (w 0x46a43b38b9f043a 0xa946b2800e86cf 0xecc1d7874f06e2 0x20c63b383ed0ec6)) (q (w 0x2e7e4b388cd134d 0x1bf43848bdba26a 0x10441be8966a077 0xd6c3a4903b0f56) (w 0x1fba81dc7630766 0x456481d91d7894e 0x5cc08d83670cca 0x251c8d4876707da)))))) (q (q (q (q (q (w 0x11845bb503b9fe2 0x255a5bbc4bb06fa 0x188c40d503ba076 0x2f6a8eec66f23b7) (w 0xb9c8714bdb983e 0x1eac3a490070c76 0x34145ed86fd0aa6 0x19ca173c78f08a2)) (q (w 0x188c29d863b9d72 0x206c304860f080e 0xb9c4a34d059262 0x46c09091dd1a0a) (w 0x3fb40bc817300c2 0x12c47f8878f2252 0x46a41b3903b12ae 0x4644581897285cf))) (q (q (w 0x88c25e8c1f0622 0x104c84689250866 0x253c15984110842 0xb9c4bb503b92ba) (w 0x19948eb883085cf 0x470c2e450e38ece 0x44c0e784f5088a 0x5640a9800f011e)) (q (w 0x2d2447b893d21c6 0x8740fc876707da 0x45e2871c21b040a 0x44d43d582590bea) (w 0x2f6c60f86fd134e 0x145c8e345f592ce 0x7e42fa5191854a 0x470e1ad83b88beb)))) (q (q (q (w 0x124c08d816d0be9 0xd9c17390e308a2 0x15cc787416da352 0x177452085b10beb) (w 0x1e3c40d86230bb2 0x5b40ba80610d6a 0xd9c1738fed043a 0xd9e108893082db)) (q (w 0x8141b3816d128d 0x5b64bb895705ce 0x44c173d191001d 0xa848e14367839e) (w 0x113c619837d204a 0x245a871c7630822 0x16a4802416d82da 0x40164d1894b1202))) (q (q (w 0x12f438482b5173d 0xecc1da8461165a 0x1eb43a387490dfa 0x10443b191a10f52) (w 0x46c1f689870566 0x2cb64ab876702f2 0x46444738b8715ad 0x470e4a58901126a)) (q (w 0x207c4a084a71061 0x413415984212386 0x251c1138bda9063 0x3443d586fd1262) (w 0x89c7df40d18842 0x24c45edc94711fe 0xacc21080d10c32 0x20c43d787ef130e))))) (q (q (q (q (w 0x260a068c76707da 0xacc1c082592382 0x46c03180d10822 0x255c5968179024e) (w 0x3464b391a902da 0x18447a88012075 0x253c49d896d00c6 0xd4093812101a2)) (q (w 0x3468d4817902e6 0x269a159c6e51199 0x1d241bf8ebb04b2 0x3c15283b506b6) (w 0x23fc04881cf0226 0x2e1c3b1915905be 0x24c2596c9311063 0x251c8ac8b2d08b2))) (q (q (w 0xfb40fc8219041e 0x34409389870ece 0xd9a596d1a90236 0xd9e5c384590122) (w 0x83c8ac88f31246 0x2cb44af89390432 0x1d9c1f6811b024e 0x2cb606881f92352)) (q (w 0x456422c80631061 0xfb41078931128e 0x3f12418c1f90ece 0x260c34082590c32) (w 0x260447b91c10b52 0x3c08988e69f7f 0x23c08981ce9f8b 0x470e2b88f0ea077)))) (q (q (q (w 0x1ce41b089ed0bb6 0x475e8e0892ca38f 0x477e0ac81531f89 0x475c8ef91c11285) (w 0x20c48e3837f04b2 0x5b47df8ff3041e 0x18c7f680d103f2 0x1ad4596817500c2)) (q (w 0x16b45224831a352 0x1a0430c89eb0bb2 0x23cc7f985a91272 0x18c418895f12c6) (w 0x7e40b68b2d02ea 0xd9c8ac483181a2 0x79478980c086cf 0x15c0e489eb833e))) (q (q (w 0x347c0ba808f0226 0x23c449083670236 0x3fcc10c820f126e 0x5b4418895112aa) (w 0x7e48d4876707da 0x95c40040d181a2 0x346068897686cf 0x3a418c0ad03ed)) (q (w 0x1a7a4aacb872076 0x2b4a275c73709d6 0x31a596c68f0dd2 0x3efe05681f70afe) (w 0x2e046b281190b89 0x45e28acc7870b6e 0x13843d48a7d0542 0x475e0b6899c94fb))))))) (q (q (q (q (q (q (w 0x250a53ed0e314f9 0x1eb437e87090566 0x12442458c3305ca 0x46c0938a7d0926) (w 0x470447e51df8fca 0x471c1bf82591db2 0x477c0ba806300c2 0x23f67f687e50d6a)) (q (w 0x1f9409391691271 0x18c76c88f2a38f 0x1f9447e91c702ea 0x29f4249893691fb) (w 0x35928e3c11b024e 0x477e3f287a90e8e 0x15c48f0c0391e1d 0x1ce41b089ed0bb6))) (q (q (w 0x477c8f1c41106fa 0x124c53e8d1f0022 0x29f63f291c70d6a 0x11444e6846123a1) (w 0x18dc47889210bb2 0x29f449b820103f6 0x256c8e3817302ea 0x1f9447e894d239e)) (q (w 0x24dc03188ee91e3 0x91c0bc8173024e 0x475c47881f90466 0x4512478c0d12352) (w 0x431c27248fd8962 0x429c0b944e589be 0x1f9447e84e503f2 0x25741f489711fda)))) (q (q (q (w 0x1d9c06888f1129e 0x34648b816d2352 0x26d20b6c2dd0911 0xb4216ec0d11d52) (w 0xc7c17244899c86 0xb7616e897691e3 0x1b4c5cb9007176d 0x1d8c3d491a10e92)) (q (w 0x35948ca4a7d8536 0x1d343a78371172e 0x3fae16f8feaa14f 0x3ab2863c8b50da5) (w 0x3aac0e787ab0052 0xb3a8a2c2270226 0x131481287a70602 0xf0c71183af0e92))) (q (q (w 0x12ea262cc810536 0x1e9e107917b1f46 0x12fc0bc83311509 0x12cc3dc89a2950b) (w 0x45e408d8173043a 0x2e5c3898bb70656 0x1ea48d087770da6 0x388e512829b0ec6)) (q (w 0x1e145cb907514f9 0x8744a087a92342 0xe0439c8251150a 0x3fcc14d8e2306fa) (w 0xb4403a8d1e94fb 0x23ec2228347200e 0x87410c892b1282 0xd6c12887a7150a))))) (q (q (q (q (w 0x29f4208837d0702 0x259c14d87631fe6 0x3eb45424a7d930e 0x10845b987a6950b) (w 0xb4417d87aa9c47 0xdbc1bf8b2f04a2 0x1e1414d835b0e9a 0xc0417d82d09f47)) (q (w 0x3e8c1dc849f0f56 0xbee3c2829b0ec6 0x15c17d84111509 0x8740b981790236) (w 0x15c17d4fa38536 0x3eb60b981790236 0xbec4aa874d17d1 0x250414d87631c6e))) (q (q (w 0x1d422642fb9256 0x23ec17d8d1f0226 0x25047d681f90432 0x1ce465640759256) (w 0x11141be8ef51de6 0x250449580750822 0x1d8c7f98e231f46 0x2b9203ac7850536)) (q (w 0x259a17dc68f04de 0x29f43b387ef00ea 0x2d4203ac0d105ba 0x1184389835913be) (w 0x466c39889cd0f6e 0x204c16ec7630c46 0xd1c5ee444d8536 0x1d4226898092ab)))) (q (q (q (w 0x35d203ac0d114fa 0x7343d581ed0e8a 0xb4413e82ff0602 0x11848a284bd0662) (w 0xa6c3b183b91ca2 0x161c24441cd844e 0x277c1bf8b9704a2 0x7b614d835b0e9a)) (q (w 0x15c0f681cd1261 0x46c5428411128e 0x388c7f9817302f2 0x431a0e6c7630536) (w 0xbfc3d580c90e8a 0xa6c3b182d10602 0x23fc24e8083069a 0xa6c3b183b9200e))) (q (q (w 0x7b45f48f4685ff 0x7b63b1874d06e2 0x401c17f84451261 0x7b43b1829b1c46) (w 0x3c4c2b180c085ff 0x1eac0d181e50e1e 0xb420d1c789081e 0xb941a380ab1a8a)) (q (w 0x45144768e650346 0x56414d800f05f6 0x99c70941a382a6 0x54c00783a9093a) (w 0x448f181a302b2 0x54c0ba8057001e 0x1ad417f811b02b2 0x7b43b1829b1c46)))))) (q (q (q (q (q (w 0x7967f989468347 0x7340fc82190346 0x247c18191508347 0x1e143eb8f150f4a) (w 0x3fcc71181a3103e 0x261c4b3829b0ec6 0x3d2203ac07501a2 0x68e3a4874f18f6)) (q (w 0x736047822713d5 0x46d217fd08d2369 0x1136238834d8966 0x4342244c6f101a1) (w 0x3b3c25981730242 0x109442a49df86fa 0x122403a49eb882a 0x16bc3bf85fa80eb))) (q (q (w 0x10ac42a44898c5a 0x438c2624a7d8832 0x32040fc81730236 0x13147f88938898b) (w 0x32040fc83c3185e 0x2f440ba4b518fca 0x131c16a805703da 0xa6c3b184c50fb2)) (q (w 0x3e340f041ed8786 0x258c16e896a83c3 0x7845a8829b03da 0x3442e680750de2) (w 0x5e00b869e80eb 0x1d6c3eb864d1da5 0x1d44bb40d18f0a 0x3b645ce912a80eb)))) (q (q (q (w 0x7860fc87e50cca 0x1bc40ac8071015d 0x1d603a891683db 0x391a262c35f06f9) (w 0x1c4c23086db0e9a 0x177452089cd0a02 0x3f4a263c7630bb2 0xc447e882ef07e2)) (q (w 0x3dac1d08edf18b2 0x258e096835d14aa 0x2c4471f90f71481 0x16e46ca811896a3) (w 0x1f946a785cb0e8e 0x2ec4b14b9d89e6 0x2ee096835d14aa 0x2f462d48e2b0d31))) (q (q (w 0x1ad476f80bb12cd 0x4045b5407580ea 0x12fa5b5c00f0177 0x30be20f838105d2) (w 0x2d4263dc12d1bed 0x260a5a8c623025a 0x1f8c6d24cad9e8a 0x1d603a89169a8b)) (q (w 0x45a26bacbcd0a85 0x1f9433289051446 0x188c4e6918c9447 0xe8402085dc9c47) (w 0x160436d4e518272 0x3b4e6c88c529ccb 0x2e5e2d69071172d 0x353a76cc0e518a5))))) (q (q (q (q (w 0x13e42a14ef38e8e 0xb7614d82dc89f3 0x239a7a4c21d0975 0x7b607287af03da) (w 0x261c7d1ce73128d 0x7b603a897703da 0xa947878ae91535 0x2a6e2d686b50066)) (q (w 0x2a6a574c0e51df9 0x16dc57485430ace 0x172c2e284ed09ea 0x1d407480f101ca) (w 0x7b60f6897707da 0x13d42e48f17172d 0x3ad42d78afa9537 0x2ba644a88bd1cde))) (q (q (w 0x24c422889f30f51 0x7b403a80ef01ca 0x2e5c3f2899c972f 0x16b42e24e6f83da) (w 0x3eb631185d91dfb 0x3f1c8ee8ae90ce5 0x1e3c7d6812b02d2 0x3c407780e50d6a)) (q (w 0x1762574c6230962 0x2ba47374fad8b5a 0x259c0f68b9700ea 0x290402e85f483db) (w 0x459a574c1770bba 0x16bc6a54b978256 0x449c2ec8a410ae6 0x261a737c6230bba)))) (q (q (q (w 0x2cfa838c12d1bee 0x39c283ac7870b6e 0x41c44b350c7825a 0x3bf4839507183da) (w 0x4b41d082ab1e4a 0x41ce7b5847d06ba 0x248412c82531cd1 0xd74208845106f6)) (q (w 0x19943f290129cd3 0x39442fa5013933a 0x404c3118b111482 0x11dc83983e91cd2) (w 0x3dac62b846108fa 0xd741ca812d01ca 0x17d607480f101de 0x1d40f690710d6a))) (q (q (w 0x145c47241ed92ce 0x1bb429885330b8a 0x16e45f4800e91cb 0x17142e580250e96) (w 0x23963aa86ed11ca 0x1b442a187251169 0x14843a585b709da 0x1d5447285c50b96)) (q (w 0x7b43d780e50dda 0x119c21941ed80ea 0x247a734c4bf0976 0x249449a892b1e2a) (w 0x404e068891e9e2b 0x41c63c2911b223d 0x1e146279153223d 0x1bc48538e36a0e7)))))))) (q (q (q (q (q (q (q (w 0x411476950a78536 0x1d40f680e51372 0x7b60f689b89da7 0x3a868cfd11e49) (w 0x46c0a981591536 0x2a6e07286f1214e 0x1d3c11183992149 0x176c31091e0a14f)) (q (w 0x142c53850f78bb2 0x429c47f450b894e 0x3c27a91270b92 0x46c0a9815912ae) (w 0x39454d83ed0a16 0x1d47698b5f1a7a 0x1f14369450b83da 0x17143a7874b2072))) (q (q (w 0xa6c3ad811b0de2 0x18947d647c5a0e6 0x1f163e289470b8a 0x449c78d85691a95) (w 0x189468c862f13a6 0x255c4a3821d024e 0x39428587c5130e 0x1d47698b5f1a7a)) (q (w 0x3bf487b450b83da 0x4b44bb47c582ee 0x2a6c10e87c49537 0x261c07480f101ca) (w 0x3b4c5af8d3d0d6a 0x1d628581ed00ea 0x14da285c12d16b9 0x14fc32f47c58ad2)))) (q (q (q (w 0x28c40f6465f8a7a 0x7b64b3807580ea 0xa601480250181 0xb1e36d82c70da1) (w 0x18b4518c5af0bb1 0x2d760f689169537 0xdec67382ad051d 0x210c07a84211fea)) (q (w 0xd743f987f71042 0x3d268ccb0708da 0xb72769c7f31042 0x16c47c54efd8de2) (w 0x3eb611190a49f17 0x3b4c82c85b10bb1 0x11f41408afe9feb 0x40b48b084b8a0b3))) (q (q (w 0x2f3e5e785d6a05b 0x23fa7a5c3c91e95 0x7f410989472322 0xa941dc84610976) (w 0xdf41ad800f029a 0x42449884210ec6 0x2d7407280fd021a 0x429660b8956a0e7)) (q (w 0x429e0fc824318be 0x42de1e48143216d 0x239a87bcf65001d 0x163c02a4e079c0e) (w 0xa9436d854300ab 0x145c276806f029a 0x172c3a585b711ce 0x2d7483987630b8a))))) (q (q (q (q (w 0xf1487184e48b1f 0x146c02a86daa0e7 0x261c3f2907280ab 0xd6c656507396ba) (w 0x60c4a883b52382 0xa947a59073048a 0x4340728763001e 0x4345598b5d01fa)) (q (w 0x150a656cb5d0b1e 0x1bc839c4ed00aa 0x172c87b8763054a 0x17142db85b90e96) (w 0x262c31b893ca1c7 0x1764895c6191b9e 0x438c08d814922a3 0x2d7465685c50b5a))) (q (q (w 0x2f3c3de458f8b1e 0x163c4ce4bcf939a 0x1f944c3458f92ce 0x438e05380c0995b) (w 0x454e48f8dbf1275 0x458677b8c631249 0x36fe4988dbf12ed 0x2d748b3c0e50212)) (q (w 0x61c6359162a31b 0x1b48394c6b80f2 0x172c635800f053a 0x16dc2dc874b0e82) (w 0xf948c68b5d0b8a 0x25f2635c4b10b1e 0x319e633916113f2 0xcc07980eb1a31)))) (q (q (q (w 0x3c48f893b1296 0x59c35a8dbf18ce 0x16e4713822d0472 0x459c2e285cb0312) (w 0x31ae5ae858f18d6 0x34665ae83db130d 0x37cc2a191c11be9 0xf943f286891d66)) (q (w 0x2d742e681831a32 0x13963f284e49a33 0x389e62c8411130e 0x253c4b688fd09c9) (w 0xcc0c6806d1c4e 0x262c62b893c91fb 0x23f4122822d12da 0x31ac2c78d19001e))) (q (q (w 0x2d7408680fd01ca 0x346677b893c91fb 0x8b4713c96d1316 0x31ac47e8e07048a) (w 0x23f64b3858f16ba 0x3c0a38c6722a5 0x39407e810d0212 0x160416383e498d7)) (q (w 0x3c0128543031e 0x186428086810ab2 0x8b425885d90bb6 0x172c08d85cd02ca) (w 0x16e43a585ad0e82 0x2d7463585c50b6e 0x15642c08542858f 0x8e46339162a0e7)))))) (q (q (q (q (q (w 0x41cc2ec86190d02 0xb1c028804f0db6 0x1d042d6874b0b6e 0x163c63585c50b96) (w 0xb1e47e811b16ba 0xdf420884e51c4d 0x3c0a3912b13da 0x3f4086817b02fa)) (q (w 0x39920bec11b01ca 0xd741d0854304fe 0x373c340896d0ab2 0x17642ed86190a02) (w 0x17340b2822d0236 0x1d2c2d687410b96 0x5962e285b70b72 0x16b40b2814722a1))) (q (q (w 0x163c163817d0b8a 0x259c47e811b16ba 0x1a34188885682cb 0x4c47728cb31f16) (w 0xd7471789dd0b62 0x5f652a8c5905de 0x5f4163c13919d1 0x5944ce417d86ba)) (q (w 0x13965ca8fb282cb 0x394641455984b2 0x1a3654b88e30b1f 0x23f64718b8b0701) (w 0x22ea1fcc85707f1 0x3cc4004b8ba04a 0x45dc4ce4b9581d6 0x2e5453e416582ca)))) (q (q (q (w 0x319e0848ec8972b 0x1712635c35d1f65 0x37b42994ce981fa 0x37b689184f30dee) (w 0x3b3a713c75f2399 0x3b265798e6581e6 0x1e14677865f18a1 0x14cc6f985aa8cbf)) (q (w 0x32122d5c4f31bda 0xdec6f6c38106c2 0x1bf42a88d2b0822 0x3b1412c8ec1050e) (w 0x25dc5fe8fc29a57 0x45462db85c2a257 0x41fc312875f2255 0x44ae33285cd128e))) (q (q (w 0x196c2a1870713f5 0xa141d0811b0942 0x8ac8ba897706ba 0x365c27991512256) (w 0x34ae69589a72246 0xf0c5ad81e31521 0x126c3af8c8119de 0x448e851891683c7)) (q (w 0x2e7a895c0ef20f5 0x462c4fd86fd0e0e 0x25dc0f18d6112ae 0x26bc89189472256) (w 0x24c410880ef06e6 0x78e48b89871a7a 0x3b52891c47b1fa5 0x1d3c1d8515386ba))))) (q (q (q (q (w 0x4dc7e151618e82 0xdf42d68d169f87 0x44ba8b3c9ed0bb2 0x3bc0b980ef0256) (w 0x45d609b85dca25f 0x23728c6c12d22a5 0x2b3c0fb458f8b1e 0x2b3e0558fbf03de)) (q (w 0xe2a8cdc12d224d 0x2faa8d0c3cf04ca 0x2fae11583d1021e 0x24928d4c5b70ea1) (w 0x150a8e0c96d0842 0x12a472e51c78e0e 0x3bc0bc51cd8f0a 0x31442af85caa3af))) (q (q (w 0x23728eec78513f6 0xb1c5ca51df89ce 0x47861ae905914aa 0x17228f1c7470b85) (w 0x2752358c6b11f72 0x320c0b749d5821e 0x5be53687470896 0x33fc2e5802f1c49)) (q (w 0x320e0878369077e 0x200224cc4991b11 0x33fe07480f11fa2 0x21526c4c84511b5) (w 0x5dc234846319fe 0x4b47b590b502e6 0x4b47c44cff86ba 0x96476089ae9f13)))) (q (q (q (w 0x3ee64ab89a7239e 0x3ee28f2c24513a1 0x289c4b38e210dfa 0x255c2ac89a69f73) (w 0x479e08791dc8ab3 0x3884383910b1b9d 0x47a61428f88a217 0x471c8f5c5b71a9d)) (q (w 0x37d46f98542a3db 0x31426f9c2450d12 0x8fc8334df5a092 0x2a5c07280ef1262) (w 0x3b5c8f15049934e 0x259c833c44b14da 0x255c48b8df52092 0x1d1c35851efa26a))) (q (q (w 0x1e94227844b0e8a 0x150c27c87070f5a 0x91475946b1a3d6 0x47ce8aa8946a3e3) (w 0x5bc49880e52152 0x245c824896714f6 0x47c489a8957134e 0x30cc3938498a093)) (q (w 0x37c0d34499903e 0x123405981f703ea 0x428c4a382330c96 0x10fc619893112ce) (w 0x150422784510896 0x123677987a8887f 0x1c94151851b0db5 0x245c21f848c8a37))))))) (q (q (q (q (q (q (w 0x442c8b6443fa3e2 0x58a779c78523ca 0x3d845c08679008a 0x259a33ccfcf0ebe) (w 0x104469e89311bfe 0x251a885ca27103e 0x259c4bb90a31f9e 0x3fdc38c4fcf9262)) (q (w 0x1ce41b0825f0d36 0xdf41c090370e6e 0x33ba38cc0ef2146 0x313c64083c30cf2) (w 0x38843c28c510abe 0x249233cd1cf0d22 0x473c33c89750e32 0x1bf469e87af0b9a))) (q (q (w 0x151440f84111c42 0x245c885878518a2 0x1734885867912ba 0x467a33cc917144e) (w 0x3bcc8f68679239e 0x1d241c546799c42 0x112c1e78a6d04da 0xa741aa82cc8e33)) (q (w 0x60c7ab827d0956 0x6043a0800f0486 0x1a24084810d01fa 0x207c55091dd18fa) (w 0x29c43c2916d189e 0x4240bd818308b6 0x479c0d191dd0d12 0x1e148b68c4f103e)))) (q (q (q (w 0x16b473f8c928303 0x118407285c90e82 0x68e0968f6b18b2 0x24c41078ed902e5) (w 0x257a1aac12d130e 0x16b42e480e506fa 0x49c30c85d913da 0x1ebc4b6900b210e)) (q (w 0x19fa255cc4f0f0a 0x1cac3e74a718b3a 0x32067ab845b0e57 0x462649c7410b91) (w 0x47c46f94e7f81ae 0x468438787ac9be7 0x3b6662887490896 0x403a81bc5a30cfd))) (q (q (w 0x83c8eb50878776 0x1d641e38770a217 0x475e39e91aca343 0x45424fac9f50b89) (w 0x478a61dc7871876 0x1a9e3d687a90d4e 0x37c627c91c71be1 0x1a9e3d486a723ad)) (q (w 0x71422d8f5716b5 0x9828e3c81f189e 0x11dc42a51d789ce 0x10cc8068800a3cb) (w 0x1ce41af8361003a 0x9647d988e30702 0x33340eb51ed8dca 0x478481a8f8b1da6))))) (q (q (q (q (w 0xd74163862320b2 0x478685a8f38999b 0x47b462f51f58e72 0x240a8fbc2170842) (w 0x47e63378e0903fe 0x19d279dc9eb1e75 0xccc25e51fb8c1e 0x47fe79d846923fb)) (q (w 0x10cc25e8fef097d 0x3f1a900ccbd112e 0x17c203520381da 0x46bc8d9853b1a96) (w 0x3c6c65e80ef02f2 0x13928d9c6230ce6 0x1ea44fd84110dfa 0x381a272c78504b2))) (q (q (w 0x44a2902cf65140a 0x4dc5555203a406 0x43c902520788fe 0x46a483f52099206) (w 0x46a63c2875f06d2 0xab61fb82ad1d79 0x3fa425f8fe113d5 0x85c44b8d4b067e)) (q (w 0x151c2a5869aa417 0x482e372868b2416 0xc542b98bff0a11 0x2d2c1ce8afb0d86) (w 0x11b409c89cd0f7a 0x443a5ffc6231ce2 0x443e3458ec10bf2 0x46d43ff83771d81)))) (q (q (q (w 0x10947814377897e 0x483675c8d4b14ba 0x381a907c1092409 0x4832908c2210212) (w 0x208c3398f1b197a 0x46bc050520d8c46 0x27ac25f40a199ca 0x4ac57452138866)) (q (w 0x2840028001050e 0x47f2050c8232426 0x17540b94ae988e2 0x47f61438a1719ca) (w 0xb1c7c5847722c9 0x20744ee516586ba 0x3e2c8b2837b058e 0x394649481d86ba))) (q (q (w 0x44d420885589927 0x269a2acc9670dfa 0x259c89a84110d1a 0x15643d2874712ae) (w 0x156422589868ab3 0x40340e9813a8ab3 0xd844f68169003a 0x3ecc1c087391696)) (q (w 0x7640e88e304b2 0x41ea09dc58f152d 0x275448b41d38422 0x3941dd897d03a6) (w 0x29ec0b78c95126a 0x1d1c3a4813b12d6 0x1eb43d489ad0dfa 0x261c89a89571432)))))) (q (q (q (q (q (w 0x269c09d896682df 0x44d43a387ad0dfa 0x3bdc4a3458f8f52 0x3fc482e468d92ee) (w 0x24ea806c623240e 0x4596482891f03a6 0x5cc894812d11e9 0x8bc8e85213922e)) (q (w 0xeec80691652426 0x14f432e81f4a01b 0xb9438782c90642 0x7e47a884e123a2) (w 0x394081900d034e 0x27543dd84610b8a 0x1e1c2c78a7b192a 0x1d1c3a487770f12))) (q (q (w 0x255c2e687ad0f52 0x15640b786230f5e 0xc86108891682df 0x14aa0b7c16f130d) (w 0x2042d68559a1e6 0x47b44b3458f948a 0x12fc4ab8c95934e 0x305c2c9858e9ea3)) (q (w 0x3c644a3458f897e 0x32406280570156 0x15b412d8536a01b 0xab414383f702f2) (w 0x446c06189af00ae 0x245c806824d0156 0x1bf42b1855f0b1e 0x1e144fd860918a2)))) (q (q (q (w 0x269c4dc893115e2 0x3c6c2c98957182e 0x12c43c7866f0ce6 0x3d4453d84bf0662) (w 0x26ba061c16f0822 0x446c37e8713055a 0x251c57889fb0f9e 0x18944ab89a71372)) (q (w 0x11847a880c30c32 0x10440b784bf0976 0x259c27289b88187 0x247a126d135134e) (w 0x255c1268a7b2412 0x7e410e820b042e 0x24c2061c16f0186 0x3254900824d94f6))) (q (q (w 0x19cc78d8eb912ae 0xab63118823097e 0x24c400e8a7b12cd 0xab410b8957134e) (w 0x5bc20880c30c46 0x28944dc40c3a26a 0x245c6338930855b 0x13960fc821d042e)) (q (w 0x4ec900824d12cd 0x1bf43a39135134e 0x3c6c75c87ad0f52 0x188c41189570ce6) (w 0x5bc06184e5055a 0x78c69589ae8187 0x26e42258f8d12ce 0x3946c6413b930e))))) (q (q (q (q (w 0x9361e2913c82df 0x46341428ee51da5 0x139604f835d058e 0x255a2c7ce4d21cd) (w 0x3e2c769413b8276 0x34ae17b835298cf 0x39364d7811b1da9 0x252a09dc13b1449)) (q (w 0x8440ff891717d6 0x262c4b58a7b126a 0x4ee09d89b8944b 0x3ac39c81351635) (w 0x94c828837b01e6 0x32f4183889b14ba 0x114420889311866 0x3ae467c86231e36))) (q (q (w 0x245a09ac6230ce6 0x251c619824d2366 0x2074228893112ee 0x188c3398eb90822) (w 0x2fae70c800e84a7 0x38547b283c50482 0x3d4649d88ef120a 0x255c4b3813504a5)) (q (w 0x9344a341358896 0x30cc10881ff122e 0x2074228893112ee 0x255c4b384110c46) (w 0x4d609d81350896 0x261a09dc5ad1889 0x4d6061848d026a 0x259c48b8e2d12ed)))) (q (q (q (w 0x5f44ee8ccc849b 0xd747288f8b206a 0x1ea20bec623103a 0x146c2a14253a3c6) (w 0x39441b3837a891b 0xd9e8318f8b06ba 0x1d7c6b091eb20fd 0x12ec230836712ee)) (q (w 0x1c1c2e684bf0672 0x376c4b3436793f6 0x4d406183670a37 0x26ba1b3c9570822) (w 0x8a42504c45a316 0x12fc79f8c170236 0x1c4c4d7918b050a 0x47343e687cf0eb6))) (q (q (w 0x25dc3c28957189e 0x186431291d3128e 0x26e4208813506ce 0x316414284e486cf) (w 0x26bc6b0918b12ee 0x2a2c838915f12ce 0x82c10b89471262 0x22e2250c78512ae)) (q (w 0x251c2f689d30ad2 0x11843af8d6120fe 0x44bc33786731e36 0x463419984bb12ee) (w 0x259c5ae89af097e 0x245c4ab85cd0f1e 0x38fc68484be89cb 0x1a8c2e44a8b825a))))))))) (q (q (q (q (q (q (q (q (w 0x41fc1c391a90b6e 0x1d7c24f8c091ac2 0x1c1c2728a8b12ee 0x255c2e68c4f13f6) (w 0x26e42508367122e 0x139606181350822 0x259c5ae918d135d 0xa1479f46a3922e)) (q (w 0x1f3c4d787132316 0x1a8c57884a92236 0x474c4a38977025a 0x245c27286190c4a) (w 0x30c4dc84a106ce 0xd9e4ab8411026a 0x3c6c7ea8eb913b5 0xce419f84bb0ce6))) (q (q (w 0x255c2088623097e 0x304033800e8943 0x70c32e857f037a 0x12745c381ef033e) (w 0x20744bb81490b06 0x116486e89670156 0x251c49888ff14f6 0x82c10b821f122e)) (q (w 0x188c25081f9043a 0x17344ab83670f5e 0x19e20881350186 0x52490092111261) (w 0x19cc75c8f1b1046 0x292c4bb8b93128e 0x4752061c6230eee 0x24c408d8a7b07da)))) (q (q (q (w 0x30c48b920d1cde 0x1ea43bb8a4b12ee 0x1d9c5748f1b0ce6 0xab431189570962) (w 0x24c2033c13500ce 0x85c48b8947241e 0x19c0fc821d0416 0x370a033c99d026a)) (q (w 0x8dc75587ab0e8e 0x3e92061c4510212 0x4d610b84bf1fde 0x34b2156c11520d1) (w 0xd9e81888e301e6 0x1ccc2a586671a6d 0xace2158f450566 0x352a22cc86b0c2d))) (q (q (w 0x3ae429d8e6f2406 0x84465e8f1b0ce6 0x373476044a18c46 0x1a34115920489cb) (w 0x185e4b38a5b1c5a 0x185c81881b706cd 0x225c44d88d31112 0x1e3c4d3881b1d72)) (q (w 0x4ec70341b78c12 0x6dc03343678b8a 0x19bc78d89570cca 0x6de4c391350ce6) (w 0x6b433684890565 0x185c00e81b3035e 0x1e3c4d389871036 0x44d44ab866500ce))))) (q (q (q (q (w 0x37b4471401d836e 0x720d7c2591f66 0x1994033878f23b6 0x261c0618930803b) (w 0x128448b401d803a 0x1847e341b79036 0x5dc02e85368567 0x3282250cfc702e6)) (q (w 0x1845b4461780c2 0x6de3c781b68ccf 0x327240ec503142d 0x204c033486b822a) (w 0x86c6a548d38cca 0x276e22c866f0cda 0x2d744d78f211039 0x7e410d88ff10d6))) (q (q (w 0x207648b91350c76 0x96458085511d81 0x21ac5ae8967135e 0x3c6c0fc821b11fe) (w 0x19c4ab81b71262 0x292e00e89170cca 0x1b0c39d91a71605 0x26bc12c868b1d82)) (q (w 0x25dc38d8b5d12ce 0x2bec2ec8319025a 0x16bc3bf8a991e12 0x245c40e8a4b13b6) (w 0x740db878f1262 0x234c332806712ae 0x476c4d38987226a 0x7633280670f1e)))) (q (q (q (w 0x15a42eb85ad1435 0x25dc2348f3a903b 0x225c6a58c831fd2 0x19bc30486731e36) (w 0x20748fb8967042e 0x19cc4ab91f712ce 0xd9a40ec01d042e 0x292e49888d38212)) (q (w 0x2bee3398a8b83f2 0x3a6a5c9c2ad12cd 0x107c42b91b711aa 0x12fc4b38413211a) (w 0x305c47f88b7151e 0x88411a894717fa 0x175c2ec8a4b007e 0x1e3c33588b90b5e))) (q (q (w 0x19ba335c93115f6 0x7440e866b1516 0x23745c9466b92ae 0x152c2a3893103f2) (w 0x1b9457d866b1e36 0x12c43f7881d12ae 0x19940338767003a 0x22de2d68dc28cd7)) (q (w 0x2bec2b485d71262 0x259a335c81d0cd6 0x225c8ff881da03e 0x2a2e10b86750c1e) (w 0x2b1c163811b20b5 0x1a6c90587370e6a 0x165c2a5854711fe 0x20748ff8893112e)))))) (q (q (q (q (q (w 0x47dc10b894714b6 0x47dc3f78a8b0dca 0x12c433280670ece 0x186c3108957003a) (w 0x483a40ec66b0c4a 0x24c44a38a8b8442 0x20745c9c62515f7 0x128429d466b8cd6)) (q (w 0x23546968ba48943 0x175c2ee8fc7111e 0x449c2cd481d8ad2 0x12844518fc70cea) (w 0x4642250c8650a76 0x20742504ba58236 0x3c6c37289170c2e 0x1e3c33786730c12))) (q (q (w 0x185c250481d842e 0x85c3c78917193b 0x328640e861b0c42 0x45ec0078ba512ed) (w 0x394081811703a6 0x3bd41288af11a5e 0x151c4d788ff0d42 0x251c4b385970a96)) (q (w 0x47dc33a920b122e 0x186c3128ca10c1e 0x1e1440e86190c42 0x19c3b382170fde) (w 0x1b9400e84b10cca 0x19b240ec66b12ae 0x35225d2c66f220a 0x18407b81791a82)))) (q (q (q (w 0x1a82250c6e50942 0x151e33a854b0a8e 0x2d7420884e5135d 0x1b941b98259035e) (w 0x94460b8c9689cb 0xda469782232072 0x259c08a8457055a 0x4b44bb84a709ca)) (q (w 0x175c2ec811b007e 0x276c31785af128e 0x1b943c78931122e 0x1e144ab881d0cd6) (w 0x1d9c00e84b10fde 0x2d72272c66500ce 0x251c4d7822310d6 0x16544e98a1711fe))) (q (q (w 0x87433985690ada 0x245a350c931122e 0x139478d89db843a 0x255c372801d0d42) (w 0x1282272c81d0cd6 0x19ac3c78917043a 0x186c310801d12ae 0x10dc4b344a189ca)) (q (w 0x151a21bc25104b2 0x245c10e843703be 0x207425084b11262 0x255c3b386e50cd6) (w 0x188c31d401d803a 0x109419c84be83bf 0x7600e89a6886f 0x13cc6ed8f6520a9))))) (q (q (q (q (w 0x13966c785c28943 0x151e3db83190e39 0x1562335c731139a 0x170c00785ad00de) (w 0x164c2798f651c2a 0x1ba429945598ce6 0x1e3c8ed85588d43 0x8dc70341b7836e)) (q (w 0x199c3fb471d8212 0x1cec1af848310f2 0x307c4b389af0d7a 0x251c4bb82250e36) (w 0x245c0938121025a 0xc6449884510e3a 0x175c2ec803f0236 0x16bc3bf8a991e12))) (q (q (w 0x1ebc31d87ef1172 0x1e3c33786731026 0x744ab81b70ece 0x5ca01fc66500ce) (w 0x6de2d685d102de 0x3eb406383231849 0x176c07280570a02 0x2b6056817302ee)) (q (w 0x19c3c791db007d 0x4242e5403f8cca 0x1c762888c248ba3 0x3c6a056c59f0159) (w 0x19c3c7803f23b6 0x1a3c250403f8cca 0x25da3bfc6dd135e 0x3c0be8cf7078a)))) (q (q (q (w 0x59c1b38f6514b6 0x251c70a881b0c46 0x7e410a81ff11fe 0x188c0fc8a4b0f1e) (w 0x255c4c3878f1036 0xfc00e866500ce 0xd9e2cf854282fb 0x13cc2e848138b4a)) (q (w 0x3efa4e6c935103b 0xd242ec85430236 0x3eb42d685b7092e 0x326461644978b92) (w 0x2b4481981c1033a 0x25dc249815903de 0x29c24b81150d46 0x2ec277800f00d6))) (q (q (w 0x11444a388ff2076 0x24c431182050436 0x1e3c40d891712ae 0x19c3ec81f90b9a) (w 0x5f419084f30cca 0x3aea190c01d007e 0x24f44b6904f0e4e 0x3bbc83a85430f0a)) (q (w 0x125e27787ef127a 0x2d744af918d1309 0x125c1ca83eb22e6 0x81410d8b4911ee) (w 0x5f41908951121a 0x7433280670ece 0x1234007417d807e 0x17245f387410b6e))))))) (q (q (q (q (q (q (w 0x24c44a380bb022a 0x2bf42258e8b2266 0x1a3c5ae8211040a 0x1dfc4d784f3122e) (w 0x261c36e81f92316 0xfe00e803f02fa 0x1c7c1af8fe50d95 0x108462f83330866)) (q (w 0x1824337417d91be 0xccc53a43218c36 0xcc2108c5f185e 0x172c007896701ca) (w 0x38542798f651bb6 0x7401f8957092f 0x1a8c5c985588d47 0x2bcc78746a3803a))) (q (q (w 0x3c6407385690072 0x237e1908ff113a6 0x14ec6a58fc7224d 0x45c17389ae9497) (w 0x17e44b389770206 0x283c08d812d1b1a 0x177447f85ad0e6a 0x292c2b485950bae)) (q (w 0x245c30b88df128e 0x3c6c339832112ae 0xb9e01f86a3003a 0x237e28085d52301) (w 0x2bc43d586a91a5d 0x1d042db854321d2 0x3945af8d8d12ce 0x6ac2ea88df22f6)))) (q (q (q (w 0x251c48b801d09e6 0x12c43f787850c4a 0x19940338767007e 0x259c13f901095a3) (w 0x2004389817d0d96 0x46c095812116ce 0x2b446ad85db12ee 0x251c3118619036e)) (q (w 0x12c43f787850c4a 0x164c2a286170ece 0x245c64e860f0cea 0x19c351801d12ae) (w 0xc8417386210cca 0x465a0bec78f007e 0x9cc2a182e50b6e 0x1ba45ae8ef51b02))) (q (q (w 0x5f44d7868f165a 0x251c3c28c9d0a8a 0x18943f78957122e 0x1e3c17386190c42) (w 0x7433280670ece 0xfc19086a30962 0x251c2778d7682fb 0x175c4e988ff0b5a)) (q (w 0xb9e2b385690b2a 0x24c2088c17097d 0x13e438385650f56 0x1d7c75d90e90a86) (w 0x17644a3812d12ee 0x22e42f685af0c5e 0x24c448b878505ce 0x1d9c3c789570fde))))) (q (q (q (q (w 0x12c400e866500ce 0x19bc78d817d0d46 0xb9e3398593007e 0x292c19f81d72251) (w 0x116445186750b36 0x88c05644ef90ca 0x3aea056d12711fe 0x4b44bb875f21d2)) (q (w 0x13bc2a28543015a 0x251c3c29075036e 0x1e3c3f78931122e 0x186425886650ece) (w 0x255c312861b0c42 0x19c351817d05ce 0x2b601f801d0cca 0x5f610b820b15f5))) (q (q (w 0x87448b803f015a 0x1dfa056c03f015a 0x6de056801d2316 0x2b543a883831b19) (w 0x2cb45ae8afd1b02 0x26bc3c2868f0eb6 0x1d9c0db918b0fde 0x12c400e866500ce)) (q (w 0x7605686dd007e 0xda439e8c311819 0x24d40ff894a807f 0x7e41ed8e8d2106) (w 0x3164649907e80cf 0x3144208853f0abe 0x313c24789fb1432 0x45d2056c5cd0f0a)))) (q (q (q (w 0x26cc4a586091d92 0x3a3405689ad126a 0x19c3378f1b1f16 0xd7400e86650186) (w 0x15a43048f70836f 0x2b435a9175126a 0xd7472881b723b2 0x19cc746866f1e36)) (q (w 0x7433280c300ce 0x7433282c312ce 0x6cc0d88c58815b 0x6de0868a028367) (w 0x12c43c7881b0159 0xb9e746868c815b 0xe0e00e80ad072a 0x269c4988e651a09))) (q (q (w 0x3e2c258866f09df 0x31822cdc35d1ca2 0x288447f8f7319ee 0x24c43468f29042a) (w 0x166c2f6c1f902ce 0x30c1ca83db0f1e 0x259c1c180ad003a 0x2b600e86650586)) (q (w 0xe041bd80f309d5 0x29744448a7d04ba 0xe0e65e889b112e 0x3a344bb865f1371) (w 0x17343c7881b0cca 0x136a275c01d0962 0x12043de459b9866 0x33e44d783830e2e)))))) (q (q (q (q (q (w 0x269c4bb89471dfa 0x52450a43839e36 0x24c44bb8f290706 0xe0e31d83db02ce) (w 0xd4403f8acf0b35 0x251c47f81490926 0x24c44bb81ff042a 0x166e0fc83db0cca)) (q (w 0x24ec0c6810d1409 0x24940ff80851442 0x166c1c1465f83f2 0x1ebc061801d0b9a) (w 0x2b412680ad09d6 0x118c57540ad82ce 0x12ec00d830b05d2 0xd7462c837b097e))) (q (q (w 0xe0e1ea9188849b 0x288470c8f7318c1 0xaac51c896d010a 0x166e469891e89d7) (w 0x38c2351d20f1249 0x1a8e35183c90292 0x1b2e10582170b36 0x2b44c3477f89d6)) (q (w 0x9342108afa90cb 0x3f6c7c5835d1ca2 0x51c0c5424d90ca 0x296c7b283d518f2) (w 0x251c0b38f2912ce 0x934444c01d028f 0x26ba126c8651fb6 0x3d94887800f216e)))) (q (q (q (w 0x269c4bb87ff14e6 0x12ec185846108ca 0x62a432c42118be 0x296c7b28c79029a) (w 0x59c4bb8f2912ce 0x62a451c2ab14fe 0x4ee04285c50276 0x1e3c19088651145)) (q (w 0x2b412689871e36 0x2acc0c54865803a 0x27ee7b2810911a7 0x25dc79489310792) (w 0x10e48da4a4b82ce 0x459c18580e5135e 0x5240c58aa50976 0xf247b2842118be))) (q (q (w 0x25dc79488a3128e 0x292c4328167134e 0x2b400e824d130e 0x10e610b8986849b) (w 0x4dc49388b70bb1 0x483c49348658416 0x219457d48b7927a 0x1dfc12680ad0872)) (q (w 0x74056824d03f2 0x10840798c58815b 0x1dfe84189b8849b 0x3ca427986f70a65) (w 0x2a962c98a7d82ce 0x2b4600e8acf8ce6 0x3a2acc5590159 0x23cc70a8f6519ee))))) (q (q (q (q (w 0x19b2479c1b31272 0xb0c1ed88f3154a 0x15640ff82150872 0x10e6056801d0cca) (w 0x27343ec8d3d00cd 0x2852033d20710ca 0x38540428f651406 0xd9a2cdc59b07b6)) (q (w 0x13cc53e85a522a2 0x87c1b3c81d11da 0x7e4033859b116e 0x2b400e843915a2) (w 0x4ec4418ac280cf 0xaac51c81671ea2 0x7fc10a865f09d6 0x7e41558a390356))) (q (q (w 0x166c10483668277 0x1b2c0fc84eb0276 0x2b4033855903f2 0x2fac32f4067803a) (w 0x28847b9810d0212 0x3f7a056c1f9010a 0x206c74641318262 0x43c1c1413b8f1e)) (q (w 0x4ec4c341ff9272 0xd9e231884c8277 0xe0e49d8cef1279 0x419221cc7d91d19) (w 0x24ec49c81ff06d2 0x1b6a0ffc2ab14fe 0x3be403344eb8e8a 0x19c311813b0ab3)))) (q (q (q (w 0x1d2c57e413b803a 0x118c17488568b37 0x12ec1bd853b08d2 0xd7462f84210c1e) (w 0x189430d862115f6 0x197e33a813b00ce 0x3c7442685971b4d 0x11a423182e90d97)) (q (w 0x317c21084bb06f6 0xaac32f8afb06ba 0x189430d8621003a 0x2bea32fc13b00ce) (w 0x19c312865f042e 0x1894444413b8276 0x288209dc13b00ce 0x8ac50a8f73036e))) (q (q (w 0x62a0dbc08507b6 0x29cc8ce8b8118c2 0x214253875f0292 0x28e41c1843912da) (w 0x2dda1c1c7850556 0x1d7c0a4818b01ca 0x21421089770792 0x4ec1c1855915f6)) (q (w 0x7403386190c4a 0x2b41e4893a8873 0x15660fc82170d46 0x295c00784a714e5) (w 0x31ba32fc10d01fa 0x13d44ae8bed0e9e 0x197c0c58a050292 0x10e453f81ff010a)))))))) (q (q (q (q (q (q (w 0x7415583830ab2 0x4ec03386250c32 0x12ec2308a7283ff 0x3f452c8421001e) (w 0x2b40c58935021a 0xf240a48a8b1316 0x3bc44be8085036e 0x19c311813b03fe)) (q (w 0x247a033c01d0b9a 0x206c0f140ad9a7a 0x4ee5ae87af0f1e 0x84405641b786e6) (w 0x101a056c905127a 0x3eb20ffc0f101d2 0x3abc06081f50382 0xe0e03381b68383))) (q (q (w 0x17742b486090a6d 0x10e6339866f1e36 0x10e47ae859723f5 0x2c6c3fb880b00ca) (w 0x248a21cc01301ce 0x29ea2acd07d1a7a 0x1564493895f07de 0x5dc0728fd10872)) (q (w 0x4b4155878f02e6 0x13841a888ec8ab3 0x197e24d87d91a7a 0x45466c89e10b95) (w 0x249c4af86a38f56 0x86c2c780ad0cbe 0x15640fc8211040a 0x19c00e8383122e)))) (q (q (q (w 0x2ef457543838f0a 0x3ac234846305d2 0x316425d837b122a 0x317c12684212256) (w 0x245a126c35d042e 0x16bc75a455980ce 0x1b6e339866f0bb2 0x1c7c5cc85cf2029)) (q (w 0x1b6c310861b0f06 0x1fcc40088d91166 0x118c7e88f250fee 0xe8407880e908d2) (w 0x4b46b88f6b02ee 0x74155878f0ab2 0x2d74126835d0f5e 0x276c033838306e6))) (q (q (w 0x10e2126c0670706 0x5dc00e82ab0f1e 0x1a8e22b86a28db7 0x1e1436d89671262) (w 0x4b46b881771fa2 0x741c1824d0ab2 0x242435189028db7 0x93436d821d042e)) (q (w 0x19c00e87850706 0x3c6c2d787c4849b 0x17742ec86730cde 0x118440d84e08707) (w 0x25ac0ce8f6b14a6 0x114453582250396 0x3bc44c58439126a 0x3f4400983830c46))))) (q (q (q (q (w 0x4b40b9817701ca 0xaac2e6878f0ab2 0x258a112c24d003a 0x15cc3618f0f01e2) (w 0x29044dc43838082 0x3e2c00e82ab0706 0x28921c1c12d0bba 0xa3a351c78f1036)) (q (w 0x15cc361866b1b12 0xaac1c186a31482 0x177402085d9003a 0x454535428f825a) (w 0x1a8e44988488cd7 0xc4414746db8a12 0x4b41268e5b1c7e 0x31a147c559044a))) (q (q (w 0x3c03480a71026 0x2ec83a83512076 0x262c49a890108a2 0xa3c30c86231de2) (w 0x7e42ac82110436 0x93400e85cd044a 0x42347eb84be80d3 0x11a44008f2515ee)) (q (w 0x3dac07483a1234a 0x4b410e835d19fe 0x25ac3f78a7a844b 0x4c21c8935044a) (w 0x35c486381771fa2 0x12c42ac821d025a 0x1d9c3c7824d00d2 0x1a600e82ab0cca)))) (q (q (q (w 0x89637b84f30a59 0xef422a8b7915e1 0x1b12126c75f06d2 0x45ca147c7350b9e) (w 0x3c44044783877a 0x17640b981770b62 0x4ea3e2c5dd0a0a 0x14da09dc96700ce)) (q (w 0x17640b985af01e2 0x22e229bcf1b0cde 0x428c31789d30a06 0x2ec56b90c29017) (w 0x124c498906b08a2 0x18ec8d983c31106 0x25dc4dc8987128e 0x3c6c4058069003a))) (q (q (w 0x156409d86730cde 0x2d744d789670f1e 0x1a44bb413b80ce 0x165401c85368c77) (w 0x19cc3e281770bba 0x352c02f8af28a6f 0x140c077832102f2 0x20760388f468f8b)) (q (w 0x16bc50785f91171 0x16c440a48658e6a 0x177400980390872 0x22260bb81730bb2) (w 0x5e5b4825f002d 0x223c46a8d2d0875 0x10ee3458017080e 0x269c5c3881d0449)))))) (q (q (q (q (w 0x14043e289471262 0x25dc08d880b0b26 0x14dc09581210876 0x7415580690cde) (w 0x1e3c2ac86731e36 0x3c6c3c788650bae 0x8962ac866f0ce6 0x483444b8d290269)) (q (w 0x4d60ef8f1b0642 0x229c7ce8f0303b1 0xc8639d884f1abe 0x26bc09d822512cd) (w 0x25da09dc06716ba 0x39f2112c3ef2096 0x17547e380151192 0x3bc21dc17302f2))) (q (q (w 0x3d7429d8459108a 0x10ea22cc61b0c42 0x3a47fb443b9096 0x89221dc43b01e2) (w 0x4ec31189b900d2 0x3aec6b789a6844b 0x2d9c83a85430e4e 0x154c4a389771262)) (q (w 0x11642a2860f0a9e 0x1a400e82ab0f1e 0x156409d86250c32 0x5468a44598f0a) (w 0xc2c1b0812b0172 0xdf40b98179185e 0x10840778f490702 0x387436440b998be)))) (w 0x10ec39a85cf051e 0x10ee434853b11b2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,220453289377796),(5,963857191877664901),(11,31435797993665150559920133),(12,8412530502476195242009),(14,1139503072822435927),(15,247720521641435143),(20,7674732831760427630725),(29,118209782390935),(31,626473526984174748038197510279),(42,609136323133350497794323972231),(51,9334741618567454400599),(52,9334597494033059864631),(58,76473081297118850762317849),(68,468430992672219143),(69,468430992873758767),(70,1918587497101152796676),(77,61662338081325388810788996),(78,108313439338637),(79,468396903785209861),(80,172883549018029115284711195503370193575961),(81,563000535318634528),(82,344406966016805578102372218072538373357716),(86,631425890423490293260041330718),(87,628943666177667785952968376455),(90,113260906021007),(92,1967609157604193849929311482781721),(93,846764701547470995),(97,1139536063003599001),(102,1148553159339401366),(104,1148557008704381087),(105,562985691508899871),(123,3837377657284981891077),(131,6789217066326187810969),(152,1787976884513071108),(154,314466089897991979343116738585),(157,626452066004865570943399551008),(163,92919000629278),(173,1108003719927292039),(178,9372085527155850346583),(182,38083487868852574695555102),(183,15369650197),(190,84119149617185),(192,633902378470194579078257123481),(202,7932969250889076744342),(204,999917325447741572),(209,5192928284426652778619040948461593),(212,65892360838755939798630540),(215,31435797894589808457883654),(217,418865005472260125),(218,9445872482560035291284),(219,631425890201989752788621983797),(220,118207633686553),(221,9187550532977523703905),(222,7674552683927042113669),(224,344402645620084422297903629032693978742920),(230,557121078272726585324201902213),(233,3579060193705750372372),(234,118209647886470),(235,468400752277233669),(236,184724061036560),(237,108312969494662),(238,9076779987195460681878),(239,572010484829118496),(240,76472859994753251863175193),(241,42540468506033417830265380049319886901),(242,711616574242627604),(243,477901681466841688566125486228),(244,8227964015537009361036),(246,9335092931777203462169),(248,5152281742740121736583994464714894),(255,1842001386330562566),(274,626452066004865570942929600544),(286,68009751991577410062631048),(294,9408978992213727289513),(297,140754468503740),(298,1108007568553697430),(304,722988418740655753939327975428),(323,4464575992130506661895),(327,4058752127208572772435),(328,727940178934492589958258294790),(342,9408979013654069641373),(344,292760367212527647),(345,15089828488003660734473),(353,1008912431551160473),(355,391843407506776071),(356,711654512695975969),(357,77077544414117043620905126),(365,69826370846779),(366,70126220757662195010773079),(371,633901771793468286546721366103),(378,1026918033095172228),(381,1044962122512277637),(382,623979815286658158755778363540),(383,122105234316143551899140102),(386,76473782489586229948162196),(390,247725469846462489),(393,30239925592079),(395,1679508),(400,747935655208560304839922319968544346940821030939333435410),(406,16040902799),(417,1148537766177030348),(422,250083535304744022612348403718),(423,58337681405931763935740049),(426,633901773084785400551408328729),(427,105564995911824),(428,1071984270166769830),(435,14499433610549794291756),(443,11327987024612126935276132092973844360765928374278),(449,42208120615411612263880543366654779417),(459,7564011834922329342097),(460,8523224525002509770911),(466,136904567087257),(471,855785096552431766),(475,828761848849604741),(503,141304359002176),(506,4021840617514677665836),(507,486445391383175204),(508,4095636594410358423596),(509,130857387729111),(511,572025876515348512),(515,224851335888900),(517,1108009767241474203),(518,14610114074992051601452),(537,1819489987478298665),(538,37479061866046405432614940),(539,292758717542432797),(540,168796172646903050376107501927560997052422),(541,11510485172943305652766260210235602596395554701337),(542,9408852893623184072861),(543,77380587539285587833397335),(544,103915996954781),(546,139100905914525),(547,9445881489759290073248),(550,314467297753792344709077827590),(556,347130054745857272279802196975555455655968),(557,7084410015749225414812),(558,77078282130749907755303060),(578,571992890025566240),(580,572007736318550042),(582,74357461319995124302078087),(583,140200686117036),(587,8449297872238841954333),(588,9445881522747592007873),(590,105015642783903),(591,140200551833772),(592,9335097462319832432793),(597,2854842515466990313752965078619957001298821145),(598,7748447747163028619411),(599,628947895979257966596365402260),(608,9408978994412817670304),(610,32989308690452),(611,571983915489803958286568579094),(619,9335092958717990576297),(626,8560320682280120287364),(629,9261373541367915528358),(631,23477912546937062574909104792581252395196980805638),(636,125908712800453),(639,127558718603397),(645,819741999438700567),(653,15369183284),(657,846777897163571333),(666,9408947493957323702462),(669,224306412503116),(675,110621398517228527652814911),(678,85766269542453),(682,37782953708079925550268453),(684,9334597494033059864600),(695,101167217836179),(698,38387453479846891496267846),(700,136905707946153),(701,1761476),(705,549700692145356836058130727057),(706,1035950524204638342),(708,936862535101046920),(711,1139514613868953628),(717,1139538264443216077),(725,42540468506034025134437698258859065480),(729,118211594346631),(744,13154623641),(754,122060220711062),(757,140202162249863),(758,3732414028329079188416006015606817),(762,2821381859793386006771935864637248369154269205),(763,314465183056012789434441646124),(764,3837386691975785865248),(779,184665178854596613),(787,572024229798355023),(791,50033617788953),(794,1824010081726464031),(796,1947346557761733558664032065798188),(797,9334872222956648144983),(815,5172640904928661893899529132146704),(819,238713322386694149),(821,869294245227520157),(828,42540468506031908665563520481354317911),(838,100066162368599),(842,247725470584791078),(843,572024229395554336),(844,572008834085085206),(848,1040457421964214408),(849,2679079),(851,9445872513349582594236),(856,9445872502352922550440),(859,4095650118955552137298),(869,16118715066326296425348870962831261736),(870,8080520668986331078804),(871,4021840609816753848364),(874,1031423831812808851),(876,140204713124028),(877,1328617970402385926),(890,136904567087273),(908,9445872502352050036905),(909,106115154485405),(910,8781650092013147791495),(917,77380661330763832964399278),(919,554003234286264358),(951,1148557009912398008),(959,9334921797191528087678),(961,1139511323186765981),(968,9076667383459068944534),(970,563017030409265229),(979,4989925902356012958122069815664660),(992,9482775003198496850098),(993,9482774999350541738150),(996,77380661420849021262217422),(999,1153061708313116862),(1000,572025877991768095),(1017,213856219611140),(1018,571987391796207641),(1019,216055242866692),(1020,463926292258414633),(1021,1121500773102297238),(1022,213858904293420),(1023,4575283464424686755886),(1024,222652312633348),(1025,3318039),(1026,16980598910),(1027,74355727132377067642077332),(1028,1475820599486753849348),(1030,3252489),(1031,3318025),(1032,3350793),(1033,14631444625),(1034,1918587496001439842308),(1035,14094540948),(1036,15503966423),(1037,141295700901952),(1038,11342594185),(1039,140204712927420),(1041,69825297129531),(1042,3252501),(1043,122060219670551),(1044,3318037),(1045,6936804533563708219540),(1047,1153060608666992819),(1048,67103020796430335752716433),(1049,563017030140698653),(1050,1824027674583752780),(1051,3318043),(1053,3219749),(1054,3252517),(1056,1783495277937418316),(1058,3252519),(1059,9445602261634590695440),(1062,216057927548972),(1063,14646976032994075500562),(1064,217707194990636),(1065,563003284902903825),(1066,222105241501740),(1067,224854020571180),(1070,563003286043754525),(1071,4624854909797813294788254985568404),(1072,9445872513896786960416),(1073,562985691710226461),(1075,127008492937366),(1077,76472970621166809125200017),(1078,463904850170945558),(1079,4686035998007800373303),(1080,115461875736723),(1081,14429888645),(1082,1108003719927685279),(1083,828761849185288349),(1086,609136625549358428175966994566),(1088,3350847),(1089,869295344739147911),(1090,127557309087877),(1091,8486213912470197968921),(1092,2515258979633395224964573660651542),(1093,571992890495336480),(1094,3318085),(1096,3252551),(1097,3318087),(1099,222657145061452),(1100,1824007332880343058),(1101,217709342736460),(1102,3320801288470640820242),(1103,77380661434351023514378446),(1104,968382783817826436),(1105,92919000645684),(1108,2023572),(1109,3318097),(1110,118199647674390),(1111,69827377872990),(1112,3318109),(1114,139654017458350),(1116,37480131907819716311875612),(1117,8523251547150365327510),(1119,77078355922228152618000549),(1120,14094344326),(1121,119861197504711),(1122,569517405582540486678446145689),(1123,4422080338314117699579800034803847),(1126,3984965149811403989012),(1128,31435871794158843363450912),(1129,6789226061979496546436),(1131,391848905400557599),(1134,3984965149812410720297),(1135,574467049602587974962543591449),(1137,3837377668281373466665),(1138,136904701509780),(1139,1212550),(1140,1134992872366907445),(1144,105015844151468),(1150,3837377663882857095204),(1155,833201119059836952),(1166,6678405971103772573720),(1194,71937838563624268254666897),(1201,30830818381368988665061396),(1204,1116976830227611700),(1247,292766964819165215),(1248,292766964819157021),(1249,9076653869361651949718),(1250,6936804533563372576901),(1251,69827377741886),(1252,572025878461472799),(1253,6383316631413488566420),(1255,10268852361),(1256,1148541613997826208),(1257,436896997308620825),(1258,869298094323679385),(1259,140202162667727),(1260,572025878662799391),(1262,314454301432251563378183651334),(1263,8214625979663397105617850123624468),(1264,8744707058774215925929),(1265,18135842856281024290144260),(1266,67624126308374),(1267,572008833883758614),(1268,1013432525530955935),(1269,1819489987679600669),(1270,51682885394454),(1271,86321663099012),(1272,436899747228540957),(1273,2056340),(1274,1153060609539743892),(1275,34088551882774),(1276,391847256133115935),(1277,828762947287457928),(1278,1148539965200285846),(1279,69827377725500),(1280,56826191963905616159858828),(1282,87421443301508),(1283,123709488226454),(1284,14094073989),(1285,14094344325),(1286,270245118056046617),(1288,140204713124076),(1289,1013410532815003801),(1291,495453140528439366),(1292,140204712665276),(1293,14094344345),(1294,140754199969918),(1295,1157565308677881920),(1296,828755250907390100),(1297,9335065917326264352792),(1299,140204712665269),(1300,16711999672),(1301,1148541614937350304),(1302,77380661434351573471256757),(1303,140204713124072),(1304,51683154124822),(1305,9408668240539762811030),(1306,140754199969961),(1307,9408668240540568117398),(1309,9076843046387410722982),(1310,7932955736791659724950),(1311,127008023134358),(1312,572017632124526614),(1313,118210855846020),(1314,1720525),(1315,633902378470275646072586412191),(1316,122060220391559),(1317,92919000645660),(1318,55616233081574212350754844),(1319,725165861937610782),(1320,84122639171612),(1321,106115355779241),(1322,30240126828564),(1325,10268876852),(1326,3320765255823988736044),(1327,140754200223928),(1328,7932928714643804070023),(1329,140754199961781),(1330,846777897163399315),(1331,103366442524819),(1332,99515802632324),(1333,7121258456903845126292),(1334,1153060609606557877),(1335,1761428),(1336,140752589668559),(1337,855784545856987271),(1338,18135842856281025699545094),(1339,68915560935102388437680265),(1340,391848905400533023),(1342,125908041408665),(1344,127557107761288),(1345,105015844151461),(1346,4705937501953285857870488042414100),(1347,13154623635),(1348,13758603411),(1349,10671595673),(1350,100617327526020),(1351,1139511323186667673),(1352,7010591510958125162646),(1353,882808893205676180),(1354,1031427680908943508),(1355,77380586976267454355152916),(1356,69825498669118),(1357,69825095983126),(1358,77075773324008039138902151),(1359,140204444229816),(1360,9445881507353287975065),(1361,1040432680804884615),(1363,1126021967331434643),(1364,8560158544446727987336),(1365,572008835561537558),(1366,118207768879236),(1367,7932928714643804045462),(1368,824242854582861956),(1369,100615582834820),(1370,563017030140600349),(1371,12147925126),(1372,563017030140657693),(1373,1687700),(1374,135254830145686),(1375,391851654179504150),(1376,84122639843460),(1377,10268876934),(1378,1121489226686472340),(1379,716156463458975889),(1380,571992890495352870),(1381,828750302903738501),(1382,463906499438460975),(1383,8449369978215150108704),(1385,127558718603428),(1386,14161658060),(1388,562979093835186205),(1389,711652310518341665),(1390,201766424133708),(1391,4095636601008770613294),(1392,743151116342337574),(1393,463901001544548359),(1394,1044961022799282309),(1395,9445881522749001547998),(1396,571992889958408224),(1397,2140029502323630850052),(1398,9298203974172413624516),(1399,76171071437359852419358856),(1400,139100905971886),(1401,31133160660864922755940356),(1402,32989040255012),(1403,2089231806845254059076751080964100),(1404,1121496924677243028),(1405,10267901980),(1406,1139538264443338957),(1407,34088551882790),(1408,463926291520200745),(1409,3837377660034230853670),(1410,100617327853740),(1411,571992890495377446),(1412,9335160511064878760114),(1413,572024229194031135),(1414,140204578291884),(1415,1121531562716225717),(1416,4685909891719534927897),(1417,391830761847857160),(1418,140754200363239),(1419,1148554809681158351),(1420,9445602261633114284177),(1421,218254266122244),(1422,42540285907390561996526975170991505576),(1423,549700692219197856098387468438),(1424,184665178586136593),(1425,38387896237737305700835372),(1426,83015275585556),(1427,563017029805252677),(1428,8560329705973257527462),(1429,846777897297813668),(1430,15504023716),(1431,77077581330138582339649705),(1432,6936818032816711508108),(1433,468430989786751023),(1434,468430992672694351),(1435,106115557138606),(1436,9482747975546707083364),(1437,141304358969468),(1438,141303955308668),(1439,9224371956382669463709),(1440,1148538315596882077),(1441,828761849185280148),(1442,76473118411300978417803400),(1443,3800308532600386084889),(1444,864776896871931929),(1445,69825297104947),(1446,477901681466904744458668204177),(1447,563003286043729945),(1448,70126220505421030774726681),(1449,477902286077393007963029151904),(1450,292766964148076561),(1451,927853684095951003),(1452,81915763957782),(1453,77380661434359820144066734),(1454,1139537711398584407),(1456,139644487065687),(1457,30240126844950),(1458,14631452878),(1459,9408965508355497320607),(1460,238708374114467845),(1461,6936696435076882284676),(1462,292766963879641105),(1463,68725651243059),(1464,563000534983155732),(1465,98410317651988),(1466,7084252354570109820981),(1469,67626274054214),(1470,15369216133),(1471,1121531562716209305),(1472,1126035161940942995),(1473,63475173286816934754680979),(1474,100615985537171),(1476,136901614051380),(1477,8523265057949247438998),(1478,562985691106377760),(1479,14430011540),(1480,562985690770677785),(1482,2250741493063529701382),(1483,391835709717291015),(1484,4058752127208035762198),(1485,140202431144134),(1486,76473007712827085386088580),(1487,8412526004925089783828),(1488,1121523316177813670),(1489,6936754982421794029713),(1490,101553347939368098071150657),(1491,9076811512392852299974),(1492,1108009218089869510),(1493,118210789040275),(1494,118209782145156),(1495,9408965501208202059959),(1496,106115557081245),(1497,8412562077158187901096),(1498,9076694401758298259591),(1499,139654017376430),(1500,38387490413869084560539692),(1501,58337681387915716360143005),(1502,468430991934283783),(1503,8781695141208258961583),(1504,1148541615004664012),(1505,69521019982603231002017926),(1506,828754151395762311),(1507,6789217068524942598277),(1508,572025877991710751),(1509,77378373727311667630678161),(1510,140752589529248),(1511,609136323133165828765366542398),(1512,68007980964518247453351958),(1513,563017030878896181),(1514,828750302635278469),(1515,136904701681848),(1516,1747456585514975276),(1517,1013431972485382160),(1518,71937838568131166416920721),(1519,1153045214564835488),(1520,75564874335441879278280861),(1521,9408708773487305965734),(1522,7748299100884245954596),(1524,9076843046387410083975),(1525,6789226065828122869892),(1527,1022420481855627428),(1528,1148526767771533412),(1529,118210654806169),(1530,9445872500153832145056),(1531,1013430327111630998),(1532,125352446599209),(1533,8523224525002509566087),(1534,100066162040855),(1535,572010484829003831),(1536,9298023808193663434908),(1537,8449437547608159715461),(1538,9445881521099733713007),(1539,9076874545743393079471),(1540,77380661434328480975610037),(1541,9076622342514455814294),(1542,76473819184913246393303190),(1543,495453140528439334),(1544,8523251547150365376687),(1545,8523251547150365401238),(1546,1044962121102721159),(1547,79169199677481),(1548,67102172214685994126139542),(1549,77378373727311667563593878),(1550,9408668240540769550486),(1552,544992186539229222),(1553,1148524020133961878),(1554,8781650092015765151889),(1555,94569275629716),(1556,76472860044298903668310046),(1557,1121520015226888373),(1558,6494006103054195196039),(1559,292763115857379348),(1561,139101174472878),(1562,140202833862860),(1563,9445881518900173586611),(1564,115458654150789),(1565,1153060608466002139),(1566,69827377872958),(1567,572025877991792671),(1568,77380661402821421431185430),(1569,1148518522441425049),(1570,126455112474729),(1571,125355601207437),(1572,140754200363223),(1573,136904768676024),(1574,563003286043746333),(1575,140754603188397),(1576,1153060609606844620),(1577,140754468765844),(1578,8523422683936004055175),(1579,572004985123282975),(1580,32989040254996),(1581,9408668240540568223894),(1582,571992890830749727),(1583,292763116058705949),(1585,571992890360979485),(1586,2109620692289712716710386317246500),(1587,232759023551496071958751133700),(1588,819702965299748895),(1589,454896551404675113),(1590,824242854582960260),(1591,828761849185247365),(1592,9334876759545986932884),(1593,126451958227045),(1594,64987068543702455215636612),(1595,14161068164),(1597,4685864843627626668057),(1598,1148557008503054546),(1599,292764215905869853),(1600,42540468449085760164066824263562526876),(1601,1026921332502495385),(1602,342311506240749574),(1603,1139547610023469239),(1604,140204444491960),(1605,4612172464368527310884),(1606,84122438541444),(1607,130307430383781),(1608,140754468921532),(1610,564555064040519978410309984297),(1612,106115355779217),(1613,1787959290313760772),(1615,1130538760830238870),(1617,828761847977156741),(1618,9408654724793481027741),(1619,9445881522748464226476),(1620,122604070322238),(1621,7932901679850289528979),(1622,141304224555072),(1623,1744440747103489872843257378029572),(1624,1139547610023387289),(1625,47832917008403),(1626,34088551653395),(1627,74356059178275094828146838),(1628,968380035039142047),(1629,88520819679252),(1631,139104932864184),(1632,74355727132375417971966087),(1633,572025878662602781),(1634,869298094457921700),(1635,1148540514956067020),(1636,391851654649405465),(1637,76473118411307575621886121),(1639,1148557007630377119),(1640,1139516820879220884),(1641,7010591510958125006983),(1642,9408979023553499766974),(1643,6789217058628868120709),(1644,14094344349),(1645,14429888669),(1646,99515802730630),(1647,1139547611432755384),(1648,1004420928229703839),(1649,122609976574111),(1650,1823973793681547270),(1651,69822679752751),(1652,14094114963),(1653,7674638256169058181253),(1654,247715573772001288),(1655,1148557008100139191),(1656,136905708314808),(1657,6383334645262242160775),(1658,6789122482486937452679),(1659,828749752879423623),(1660,69825297080351),(1661,828750302635262087),(1662,14646962519995230396420),(1663,30528586971502428029190169),(1664,68915560935102388437680260),(1665,869298094457921684),(1667,279253416822431769),(1669,32945590042491546430193692),(1670,5111781306086673683860640257933472),(1671,5172492351217105772658322333474966),(1672,38083524784860919274766366),(1673,38083524784862568542208030),(1675,1720341),(1676,7084261362870419718199),(1677,1121526065091354820),(1678,824246153117843588),(1679,100615985488004),(1680,968387732626989206),(1681,68725651243067),(1682,68725651234845),(1683,69827176046639),(1684,69825296998447),(1685,864795044183654568),(1687,614076294861681134167680811156),(1688,135254360244374),(1689,9187519006128649724039),(1690,1121500773102297223),(1692,38387232159441056772317225),(1693,609136019573626447386241253544),(1694,140204712665245),(1695,1121527164602982497),(1697,58337681405932864185557137),(1698,139104932913345),(1699,2361444477154332344336),(1701,405368501919383568),(1702,9408965514402811355295),(1703,1876178),(1704,828761849185239188),(1705,1035925232349929606),(1706,8449437547608159789189),(1707,1761301),(1708,563003285842878496),(1709,391858252256043033),(1710,122060220588185),(1713,9224493560170953719986),(1714,1720453),(1715,30239858483222),(1716,846777897163423897),(1717,238708374383042582),(1718,436878302859436054),(1719,486445941273698372),(1720,436884899660742676),(1721,68725651284027),(1722,1153045214296391840),(1724,1139516820879220900),(1725,1153045214363123867),(1726,1212549),(1727,1286277),(1728,1148545463832297679),(1729,123709488226464),(1730,1071984270166999255),(1731,614076294640315697284754096276),(1733,1040449725517054102),(1734,15369650324),(1736,1876116),(1737,869287647083937940),(1738,1153060609606557853),(1739,1148557008569901229),(1740,129757943210148),(1741,1761413),(1742,1108003719927685270),(1743,136904097587350),(1744,9187347846801680384148),(1745,571987392802840601),(1746,17181909223),(1748,292768063391268881),(1749,572025878461554743),(1750,140754200355045),(1751,9445881507353287975057),(1752,1108007568553951367),(1753,130307430326444),(1754,136904097587335),(1755,9187519004480523124904),(1756,1108003719927357575),(1757,81917643235378),(1758,292763116192899092),(1759,819740898450907156),(1760,1761485),(1761,14094147737),(1762,14429692057),(1763,1044953324808372359),(1764,118211392823431),(1765,436900847075713049),(1767,1139534415682609305),(1768,123709487833223),(1769,123709957972128),(1770,571992890830741529),(1771,292766964819157017),(1772,1876183),(1774,1286291),(1775,15503909014),(1776,15369142419),(1777,1040457421158785193),(1778,123708950970527),(1779,1139548159779283125),(1780,571992890830938160),(1781,1148541614736162970),(1783,140202833830042),(1784,1153060608197476558),(1785,633902076238739675422440038553),(1786,1153060608130269388),(1787,571992890495377430),(1788,136904701313193),(1789,127008022667411),(1790,9187519006129790566568),(1791,270246217769000985),(1792,127558718456006),(1793,1044962121103302792),(1794,436884902144081949),(1795,87971199107220),(1796,436899747228540953),(1797,17114521807),(1798,14429888665),(1799,1108007568822427798),(1800,292768064196575261),(1801,70126220762173494038659208),(1802,15369183379),(1803,828750302635278471),(1804,828762947488784519),(1805,7932955736241568268438),(1807,9408708772936409096342),(1808,140204713017569),(1809,70126220505421030774784055),(1810,828761849185206425),(1811,9445881522746383933623),(1812,136904768413849),(1813,123709018079327),(1815,454893802491289620),(1816,828755250907390102),(1817,30829748465705265861550086),(1818,71335072983970160288530573),(1819,9408663734191356371094),(1820,846777347407683732),(1821,562985691710398496),(1822,114362498031749),(1823,423386197419933718),(1824,8301958157414907936913),(1825,139654017433777),(1826,1139536611954204825),(1827,8523251547150365376678),(1828,38386715538020300621275180),(1829,71335183677961894102401192),(1830,1035910931114508329),(1831,727940178971584252433408524294),(1832,423386197420032007),(1833,711647912471830561),(1834,99516138307731),(1835,123709689569486),(1836,15101280465),(1837,423386197889835033),(1838,1153060609606541486),(1839,238707824627228694),(1840,572025878662783005),(1841,563017029805056045),(1842,454892702778236933),(1843,633893913775676830700539207837),(1844,14905541204448148529184),(1845,563000534513369133),(1846,391858251249369095),(1848,4685909891719199383574),(1849,572004985794191385),(1850,74356059178275094828277929),(1851,292768064666329117),(1852,562985691710218269),(1853,307042075775556673538286297134),(1855,6641530511650326749316),(1856,1148553160010948758),(1857,9408879922918536241297),(1858,15369691284),(1859,184665178586120209),(1860,950360688592978068),(1861,9335097462319832539309),(1863,127558718480548),(1864,139105000063037),(1865,139104999022653),(1866,1130538761300140182),(1867,572025879535558743),(1868,106115020169369),(1870,130618134431408136),(1871,869287647553724564),(1872,9076843046387410346119),(1873,1067480668794552456),(1874,8560320698774741164228),(1875,807167736801559851526183862278),(1876,136904701305001),(1878,16845930644),(1880,761196308224721044),(1881,140752589545632),(1883,4685909894469454929945),(1885,76473782494087081736003741),(1886,544996034964398118),(1887,544992186538844167),(1888,544994935452770340),(1889,9334921796642577686697),(1890,4464575992129231691817),(1891,130307430121613),(1893,463926290647785513),(1894,178128199131145),(1895,454892702778163205),(1896,3837386660635610390535),(1897,1033125766064871882756),(1898,463901001544704022),(1899,1153060606586691772),(1900,77380587534770442394312873),(1901,47833453633555),(1902,33539064520742),(1903,391843405828882440),(1904,2804215865172004241414),(1905,423386199231766547),(1906,47832447107091),(1907,7932928713543084351635),(1908,8301904129062719258757),(1909,7121267464103569645718),(1910,135805055344773),(1912,1144031963700273247),(1913,77380661434348273661386905),(1914,9408965504507206557855),(1915,69824827285535),(1917,716156463525970052),(1919,711622073613213728),(1920,9408879915220948369577),(1922,869295893689606294),(1923,127008694296791),(1924,69826371084375),(1925,572017631654305817),(1926,4685936904520669257750),(1927,3763487110841554223108),(1928,38386900045993434027507756),(1929,123709689569425),(1930,76470314042282625911210012),(1931,15235317908),(1932,391848903789715464),(1933,53332622811168),(1935,1035946122063691804),(1937,127556637491333),(1938,30829305680793252013326340),(1939,8486529194685113376822),(1940,11342520344),(1941,136903627571369),(1942,16322195845417701916852228),(1943,572010483352567839),(1944,906210496653136089734894305340),(1945,10847144930335655264275),(1946,626473528533903912762921525398),(1947,30224768984008543076139012),(1948,17531416839961858464342022),(1950,563003286044024861),(1952,572013781216305199),(1953,122060220588179),(1954,454892702778335252),(1956,436884902144081945),(1957,9371986421575031398550),(1958,3542193746400837730332),(1959,247606143699950350403966746630),(1961,869294244623491205),(1962,9371756706103030153236),(1963,864795044384989340),(1964,846777347407683748),(1965,8560329705974398263431),(1966,1783478785128718412),(1967,68009198620786994177089686),(1968,9408668240540165546134),(1969,9408965508355497320620),(1970,1253509),(1971,13960265861),(1972,100617462030469),(1973,391847256133115929),(1974,572004986935042073),(1975,81917307691044),(1976,3763541157889266212870),(1977,828750302635253896),(1978,463904850171043881),(1979,139625333820366856),(1980,136904567349432),(1981,140754200338616),(1982,4464575966839121977352),(1983,4685972946511357853718),(1984,1013416031379726469),(1985,828750302635163781),(1986,423386197419933721),(1987,69827377856604),(1988,391851654179504153),(1989,51682885427219),(1990,1148557008704118973),(1991,828750302635278483),(1992,968375085223272584),(1993,4685909879623900332063),(1994,108312298430598),(1995,572008833883758630),(1996,9076653869361651949734),(1997,38387232159450402621153321),(1998,468429893160902701),(1999,8560104494653659881605),(2000,3800484172986658979881),(2001,711638565951905817),(2002,436884902143983641),(2003,1112492474403037348),(2004,69827377856572),(2005,2576175538225075449395465706487852),(2006,9334836215053907296401),(2007,17631415408447654716592887725795045160654182137900),(2008,63475357754257671850197139),(2009,454896551270432809),(2010,2089231806845364757556692634509333),(2011,17531453733450004876681220),(2012,77078356079878329972621433),(2013,21103522817663573781386730943732178948),(2014,68723436593188),(2016,143617668984422448746939432964),(2017,3800452665381587591199),(2018,10537287814),(2019,1842020078028251140),(2020,68726724976693),(2021,9076653868811761819798),(2022,4612122903329531928601),(2023,5132006761078863423848857070911513),(2024,391843405828792327),(2025,30829748429675369062522886),(2026,1819524072808636460),(2028,33551012273072582468943916),(2029,436896996973273119),(2030,240189082819664412155060797484),(2032,468430992672546863),(2033,828746454143139973),(2035,19647332235249081842548777),(2036,436884902143926289),(2037,4706083583113257596556229586518148),(2038,391835709247488007),(2040,391830761847857172),(2041,391848903789715476),(2042,1906761920631698171574775615373316),(2043,123616465476733266517180420),(2044,5172583969358076896419974768468118),(2045,440756830163169145189180882972),(2046,906210194384828244073138995238),(2047,441403896880578610),(2048,572025878461669447),(2049,572025877991931983),(2050,9445876949320317779984),(2051,8523220018653901873302),(2052,563017030409134125),(2053,76471642207855933670211614),(2055,76472970819338938235658408),(2057,77078356093389126370574364),(2059,55617340012335922936791142),(2060,3726535066004918345748),(2061,454899300049461268),(2062,67704494910301063121977368),(2064,9408708772937214402710),(2065,74357498236005667501957255),(2066,106115691372716),(2067,74356059178275094828253334),(2068,9408663735840623763606),(2069,1783457341564592145),(2070,314456417236903333564894052358),(2071,1837538475210555468),(2073,59847953106111429574983815),(2074,69825297096763),(2075,140752589668557),(2076,9408695262138332397718),(2077,846764701413154949),(2078,7121267459154894831764),(2079,1783461190794838047),(2080,68726725247027),(2081,9445881522747860566070),(2082,141304359002208),(2083,1035923583082487951),(2084,5192923325111779716167864555610199),(2086,1157564200911634496),(2088,238715522013962260),(2089,1153060608398893261),(2091,98530332310453589293457414),(2092,571987392802971689),(2094,869296445055221784),(2095,7010591510957722427527),(2096,54709649410832983379918876),(2097,1819489987813892140),(2099,1153060606586658997),(2101,88521356869660),(2102,936857587298934929),(2103,141304358510688),(2105,131406270963909),(2107,105015239254048),(2108,572024227247915055),(2109,391843406298685460),(2110,9408978994412616229012),(2112,53199193144132843315757192),(2114,9445602263833748250784),(2115,76472970819338938168549544),(2116,563009333223759925),(2117,67623992074276),(2118,1819489987679658030),(2119,5756032705080064180249),(2120,468430992873914404),(2121,631424986385772028161695146137),(2122,626473226154690395735344709777),(2123,7637744768020833747080),(2124,725163654659670032),(2125,562985691710447648),(2126,77076068480927015890034836),(2127,5608458752490387791896),(2128,144128933447737351),(2129,391842306719981593),(2130,92368640942129),(2131,68008276184495314495250461),(2132,391830211957825556),(2133,1031427681043259561),(2134,9335065917328345866397),(2135,1153060609606459566),(2136,99516339626118),(2137,6678405983748827086872),(2138,454899300049502253),(2139,1040432130579177619),(2140,1040432131384615062),(2141,1013422629388877957),(2142,10847144917140509089798),(2143,486445391383273513),(2144,8523251547150365376681),(2146,1031430429688012936),(2147,4685909891719199383577),(2148,114905475432480),(2149,9445602261084029583517),(2150,8301863596116719902868),(2151,628947897455209185316324098214),(2152,16949421652080503519083001931184021508),(2153,274855634311405921422960656412),(2154,9076667382909313130665),(2155,72241804224151581202047130),(2156,9335097462319832473769),(2157,9408979013657022431391),(2158,1153060608197116061),(2159,761192459464155268),(2160,29319956398883712532529156),(2161,62870046294216368882516103),(2162,6789217066326523355284),(2164,9408965512752537133215),(2165,30829305680793252013350916),(2166,140204444549345),(2167,136901546721376),(2168,31435797993673398306627605),(2170,8560325195776425787526),(2171,10268852358),(2172,27204041026120535947534340),(2173,123705863905308),(2174,5172633493308243056721180897829014),(2175,129757741392005),(2176,1112516666678870180),(2177,270245116042616837),(2179,3837386691973973352455),(2180,2555742085427971411525413065965590),(2181,292763114783580168),(2182,140754199847065),(2184,38083524784862568542150686),(2185,255033179546521786635035754500),(2186,722987208486467894123423760388),(2187,38385793133245025526792196),(2188,8523224525001905701000),(2190,8560118009301034107025),(2191,1153060609606402205),(2192,103366442524820),(2193,2068961777548874065597864459100166),(2194,9445881522749001294014),(2195,436871705521209361),(2196,436871705521192977),(2197,3209981195944173215769),(2198,103907405889556),(2200,140754200477925),(2201,1044961022799421573),(2202,125355600846953),(2203,8523251548799699968166),(2204,70124818818631641123307656),(2205,571992890830938144),(2207,9335092938926110187689),(2208,184663529318678545),(2209,9334921801040758481065),(2210,76472970819336187778670725),(2211,8264843959344669401113),(2212,810742502202318983),(2213,314473646016437503046470606892),(2214,140754198904856),(2215,7637672709877039988872),(2216,1794244),(2217,463901001746030614),(2218,140752589545631),(2219,515041091128496350622567727240),(2220,626472017155223429045707571352),(2221,436900846203306001),(2222,9187302795410767290504),(2223,1153060609606852813),(2224,950363987329343654),(2225,123705863905310),(2228,140752589160607),(2229,27203708975707367282163756),(2230,1153060609606844625),(2231,270245118056177705),(2232,1121489226686472342),(2233,139100570427549),(2234,423386198426705951),(2235,139104932913377),(2236,1130507972356915350),(2237,292749920375586836),(2238,67103463518288104782012566),(2239,702645111263600673),(2241,126447528517671),(2242,9445746397715199418525),(2243,9445746397715132317841),(2244,9334881263145949929620),(2245,92367097765991),(2246,3800421122591875735577),(2247,1153045214363123871),(2248,8523220008206863573127),(2249,1022421581367271574),(2250,127006948868228),(2252,9371981942711529709673),(2253,3579060193706555678737),(2255,126459139006569),(2256,140754200043703),(2257,77077581330115492394139817),(2261,29139474219027),(2262,1139547611433074913),(2263,391830761445163027),(2264,6567757048903082606739),(2266,30527775292244086690578438),(2268,423386199231766535),(2269,1153060608130375884),(2270,9335097462319832531112),(2271,13154689157),(2272,7084369465202650300469),(2273,3763563672035219521540),(2274,1013431975841890449),(2275,42540468506038256411704340658999533717),(2276,1040432129908023431),(2277,1139547611432755383),(2279,140204712976577),(2283,723016526376655785801453731844),(2286,1153061709319798932),(2287,7268503610982702424105),(2288,16782821947026167265237107175562993670),(2290,14905541203348301398060),(2291,9445881522747793121433),(2292,3800421130838347161625),(2293,1876187),(2295,5192923325111779711664264928493689),(2296,1153045213558087833),(2297,140752589545502),(2298,16783187047731402508026675650149801990),(2300,47153715212069792593403935),(2301,436893149487693853),(2302,4516065617647035488064849224679543504176914457),(2303,14905261975772418277405),(2306,87971601784980),(2307,572008835561480223)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2728043 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20c111832d0381 0x24c447f84a716ce 0x251c21d859712ee 0x116433a85930172) (w 0x2d74034801d0556 0x1884311861900ce 0x89409d86250c36 0x188c4dc87850ab2)) (q (w 0x1c2435940b98276 0x3d8c37b84f304d2 0x4ee3c2893b1286 0x2d744d780b912cd) (w 0x9343d4406780ce 0x2e63c283ef12ee 0x25dc253875f1f95 0x222408d8127128e))) (q (q (w 0x19c1b982ab0f1e 0x7062ac801d00d2 0xfc3d586fd0d39 0x9444d3800f0d16) (w 0x450c6bc90ab0206 0x261c2258cd11d86 0x18ec00e8f69077a 0xc844b9403f80ce)) (q (w 0x2a542eb84710d7a 0x16bc2f98a991e12 0x249445c811508ae 0x25f40ef8823026a) (w 0x19bc78d867300d2 0x70401f88890242 0x74155806706e6 0x2bc209ac5590f1e)))) (q (q (q (w 0x10447a484611522 0x1fbc3d44225877a 0x8945958265181a 0x12c43328767077a) (w 0xfc444811b026a 0x74155878f0382 0xfe03383730ab2 0x3da4638888314d1)) (q (w 0x2e4778897d1316 0x9442738a928173 0x1eac37e8ec10d36 0x1bdc56941358d16) (w 0x9945928c5a8383 0x93471c8b2b01ca 0x18ec134c3bd06d2 0xc862ac801d00ce))) (q (q (w 0x3c21dc49d20bd 0x38e4595810304ca 0x3da468f822508b3 0xc84778897d077a) (w 0x173401f86230172 0x19c2ac8069003a 0x42e408d8888807f 0x1e3c1b982ab135e)) (q (w 0x19c31d803f0ab2 0x347c85c4069803a 0x188c1348ef11366 0x173431d8f6900d2) (w 0xfc0338559003a 0x251c5a688fe807f 0x7e449884510786 0x87400e898700cf))))) (q (q (q (q (w 0xfc10d82050422 0x16aa01fc63b0ab2 0x3ca41ed877f0482 0x1ebc1f78917233e) (w 0xfc36e86b50cca 0x2b3c8cf4069803a 0x7405cc6b5122e 0x1a44dc4225807e)) (q (w 0x1a61128623130e 0x2452112d1cf135d 0x1a4112426996ba 0x29f454584ee844b) (w 0x3944339866f0b26 0x481c4a382e71f16 0x259c4bb89b906ba 0x894134801d0f1e))) (q (q (w 0x4654297406980d2 0xbec0428e1509e6 0x8945b0806885cf 0x78c4b34069930e) (w 0x1a40b381ed0fb2 0x4b41c18e3e83c7 0x26e44b389770c46 0x1a64c381e300d2)) (q (w 0x36fc0f1c0e51b21 0x2e431289471516 0x1ad448b8967233e 0x2e6034803f003a) (w 0x145c00785b919d1 0x1b740428f650a62 0xfc00e86730b26 0x297436591fa844b)))) (q (q (q (w 0x12fc25d846908c6 0x269c57d90b50842 0x74155897706ba 0x186c31282e700d2) (w 0x1b7400e82250c42 0x9a44d78967007e 0x43440bb40b98172 0x3c407484690742)) (q (w 0x4b41ae896313ee 0x356a112c97512ca 0x1aec0728d8d0b5a 0x4b41ae83a11ae2) (w 0x1b7c4b38977134e 0x2e40b381ed044a 0xfc00e82ab00d2 0x3ccc36d8d5a80d3))) (q (q (w 0x188421c88150b62 0x5dc44480131fa2 0x70205cc12d02e6 0x9b422583cf17de) (w 0x261a112d19f130e 0x41f2134c9170586 0x26e2161c98716b2 0x1b74161832196a2)) (q (w 0xfc134812d044a 0x261a134c665003a 0x25da161c22509ae 0x3bea134c06904d2) (w 0xd1c1ac824f0a2e 0xa5c7cf82d50646 0x28848b991890316 0xa5e08783d5010a)))))) (q (q (q (q (q (w 0x245c8cf86b50171 0x19943c7919f052e 0xfc36e801d0556 0x177205cc4b106e6) (w 0x4b41c1ce3f0d76 0x291c3d183908873 0x188c6b889b901ca 0x10e430c8625128e)) (q (w 0x1b7427991010d66 0x391448b812d0e9a 0xfc00e826d0382 0x2d1221cc0b9135e) (w 0x245c1ea86d521be 0x27843a844d78dba 0x1d6c597844306d6 0x135c5a889b90f0a))) (q (q (w 0x1a3c17d8e8b0d5a 0x2e413684391bc6 0x25dc01f86dd003a 0x260a034c06904d2) (w 0x291205cc9850dbe 0x14bc2be85430b36 0x13cc0428a7d22a2 0xe0c0db8b6084d3)) (q (w 0x17d44d941b7807e 0x6dc4c289631a7a 0x245c108812d1262 0x25dc112896704d2) (w 0x741558767233e 0x6de034803f0dba 0xf6c3bf83db0bd9 0x7e400e89870186)))) (q (q (q (w 0x197c5a440c380d2 0x8140fc82ad015a 0x8441b9858f0436 0x30c5ae89170642) (w 0xfc36e801d12ee 0x2d72056c1b700d2 0x6dc05682c305ce 0x2b601f86dd003a)) (q (w 0x1b748cf8269122d 0x1a40be80ac8187 0x1a4056821d122e 0x16bc35b8f0880d3) (w 0x16e408185c4815b 0x1eac072912c82fb 0x35aa0dbc7451e2e 0x3d840fc89310236))) (q (q (w 0x259c2608d3d1b2e 0x1b748cf84f31996 0x35b449842258786 0x30cc08d800b17c2) (w 0xd145299025204e 0xb5c38487450e9a 0x1f413790ff0382 0x332c4b382691dda)) (q (w 0x30c36e919f09e6 0x36408c42ad8786 0x409c20787411b1a 0x3cd461982e506de) (w 0x3bc0b9811b1522 0x13cc66581ab0422 0xb0e38490250786 0x103c3a081bf1b19))))) (q (q (q (q (w 0xafc1b784db204e 0xebc79a81c105ca 0x40941e191931522 0x3bc42ec42bf88a2) (w 0x17346c681e70b5a 0x86c03341e78236 0x79c0728173040a 0x24c422882bf0236)) (q (w 0xf0c13487090586 0x259c06182ad044a 0x1b748cf84f31996 0x173400e803f00d2) (w 0x1acc12881b680cf 0x332c4b381b78d56 0x19c36e919f09e6 0x19e00e803f00d2))) (q (q (w 0xe041b0812b1e6d 0x3bc1be8173185e 0x44c78b41e78842 0x9bc0e081e71262) (w 0x259c63982ab0022 0x1a48cf84f31996 0x19c4c3821d0dba 0x89600e803f0186)) (q (w 0x79c156d10302f1 0xdfa0f3c42101de 0x5be1ad874f02de 0x189446f85810275) (w 0x176c0ac85430c32 0x16dc007811b0bb2 0x2e043a890390b5a 0xe543c2875f093e)))) (q (q (q (w 0x1d1c43083b88277 0x1eec4a542bf8e82 0x45e4230849d1de2 0xdfc20887330f52) (w 0x36340728a851fe6 0x5bc10e85cd057e 0x17640ac8ef0857f 0x36342d685b9001e)) (q (w 0xafc08d817301ca 0xb040b7813b0fde 0x19943b381c104a2 0x19c4c3821d044a) (w 0x1a42798ccb12ce 0x31cc2e680c30dba 0x467c3848707003a 0x41dc16842c3807e))) (q (q (w 0x46c02b82990772 0x4040b98179001e 0x1d343528f1701ca 0xa4c15f43218e7e) (w 0x1d9c7b087ef21ba 0x94416187090cca 0x79c49883210382 0x87411282ab18e6)) (q (w 0x332c4b38067130e 0x1b7403480c309e6 0xafe00e803f233e 0xa640ac813b1de1) (w 0x16b42dc800f0bb2 0x46c0b980e51b1a 0x704128816f057e 0x89438387090642))))))) (q (q (q (q (q (q (w 0x261c10e81e71262 0x13cc665896700ce 0x30c36e8069233e 0x741558c730b9a) (w 0x332c4b381b7007e 0x1b7400e919f09e6 0x44da033c069007e 0x214061d1390916)) (q (w 0xaac4838917130e 0x4ee14d83950dba 0x59c0f6913f130d 0x19c034801d0276) (w 0xb744dc413b807e 0x384c00782672346 0x42dc14b808518aa 0x1b7400e86650792))) (q (q (w 0x12c401f806700d2 0xc7c578416f8276 0x6de1de8f59059e 0x468c24e8fa31371) (w 0xda472381b704ca 0x5bc5ae8917077a 0xa6c01f86dd0276 0x1a600e806900ce)) (q (w 0x2cb4173826d16b9 0x1b7403380690277 0x24da00ec01d007e 0xfe4a6892118fe) (w 0x10cc67291af1001 0x83c25d84bf08ce 0x9443a38be480cf 0x1a2c3b38d2f026a)))) (q (q (q (w 0x5be40089ea80d3 0x1ac20dbc01d1339 0x33944f541ed887e 0x1d048e38688844b) (w 0x31f48ee91e722da 0x6ba14bc7850fae 0x2c0421083f70aa2 0x16dc5a042bf84b2)) (q (w 0x1f947dc8df28587 0xb762e68987122e 0x269c48b8a9714b5 0x255c8c58c5301ca) (w 0x139c2e8893085cf 0x320c4b38b01057e 0x26e47cd8977050e 0xb748c589a7122e))) (q (q (w 0xc7e72c8532857f 0xaf4273805722a2 0x252a190c2591602 0x1f5c15f4439a40a) (w 0xafe0db895705ce 0x59c4c3904923dd 0x6dc65681b7057e 0x14cc024852885cf)) (q (w 0x45c2d184ed001e 0x45544b38df50206 0x3944d38947152e 0x314c0728ff318a6) (w 0x32542a88e7a887f 0x3b1419083f70666 0x255c3c7837304b2 0x462c0db87670df6))))) (q (q (q (q (w 0x24c2190c9a705ce 0x1a4052841100ce 0xa1c25881670ece 0x39cc4a3918b134e) (w 0x27ac3da91fc80d3 0x19c57480a1097a 0x1a408a8931041e 0x462c4d3828701ee)) (q (w 0x186410780a080d3 0x8c443586811262 0x1a460b83330b52 0x39cc4a3832112ce) (w 0x10fc3eb89a71372 0x1d9c37d82bf05ce 0x1a60db918b12ae 0x28665681ed130d))) (q (q (w 0x174475990a71261 0x364448b8a5b0a86 0x1c1c05084f322a2 0x6dc6a787470f4a) (w 0x47cc2a140a580d2 0x1c1c0528ff303db 0x1d1c27991510f4a 0x2846c880e51a9e)) (q (w 0x2d2a052c1b700d2 0x125c1be902d096a 0x108485386810c32 0x3c49880331cb2) (w 0x296c4dc8f650ba2 0x353c2dc84f3122e 0x13cc8a88d9101ca 0x5641dc42878142)))) (q (q (q (w 0x3c251829f057f 0x19a173cb7d1d76 0x185c574812102de 0xb9c498820f22f6) (w 0x26e44a38f9b12ee 0x1f5c1438ff31fda 0x16e407280a1014a 0x36443a087470e9e)) (q (w 0x255c0db80691a9e 0x37ca034c9af2316 0x2863f291f11de6 0x2960db85cd130e) (w 0x245a0b7d0671db1 0x42b47e740a5814a 0x210c1b087f6850f 0x3f843d9828d0e76))) (q (q (w 0xfde7598df48643 0xdcc7e7443f979a 0x1f940b74443a0f6 0x7e411f844282df) (w 0x1f9462980e5087e 0x1a40db816f12ce 0x68c25540a5814a 0x260440f841106e6)) (q (w 0x2944c3416f803a 0x68e2108e76814b 0x2144400813115c5 0x3202221c46320c6) (w 0x193462882270a7a 0x1f5c40f8c4f21b6 0x3946df44518f0a 0x3ca457d81870356)))))) (q (q (q (q (q (w 0x27e46fb91630236 0x1a6224bc46d072a 0x51c255c637026e 0x1a414b89b9092e) (w 0x245c0db80a50962 0x3c07e88d2828f 0x3d944bb83c914e6 0x292a14bc461010a)) (q (w 0x251a0d1c8a30346 0xa5c0d189771426 0x2940348147122e 0x3c346644147836e) (w 0x47820d1c12d08da 0x285c3db85050e66 0xa5e2388467181e 0x17742eb8ebf23e9))) (q (q (w 0x3c480d44978d86 0xa3c28283211e72 0x1a2c3da8c0f142e 0x2baa147c47108ce) (w 0x1c5c85a8ebf0242 0x1ef44118b4b1556 0x12d61078e108643 0x2d2c19080f11d9d)) (q (w 0x16c485a91168643 0xdda26bc5d913da 0x5a434f8ec10aa2 0x3f5484682ff04ba) (w 0x4842e988010e76 0x125c364850509ae 0x1a2c0d182970f62 0x113214bc47108ce)))) (q (q (q (w 0x20021bbc01701e2 0xdf483180e901e2 0x33fc1ae84b3216a 0x1414796444d977a) (w 0x177224bcc0f142e 0x3b8a26bc12b0a0a 0x3c41a644ef8b62 0x3a44ef434d802e)) (q (w 0xd3424b453786c2 0x141414688490a6e 0x1a2c7f08c0f142e 0x115c08a8134851b) (w 0x51c8cf844c826b 0x4d41aa434d814a 0x744dc8967208a 0xd341aac8050962))) (q (q (w 0xd368cf80a5028e 0xa343af90451809 0x1e1423089771372 0x1a4155801d1372) (w 0xd340528147233e 0x25dc1268966851b 0xd3414689b9103e 0x312126c069036e)) (q (w 0x24ec4778ca7065a 0xcc40fc82030432 0x104476384b90976 0x207c2288c4f22da) (w 0x12c43c28e210fae 0x2f743898496851b 0xa4c1a380e901e2 0xaac2088445236a))))) (q (q (q (q (w 0x3dac14689b8865b 0x2940a381b706e6 0x83c78a4347849a 0x4d420884bb0406) (w 0x467c3c2881f051a 0x3c21d894a826b 0x39408182651fe6 0x12ec2088e391eb2)) (q (w 0x3da43c18935041e 0x4d44be896b077a 0x6dc126834706aa 0x2940a38069003a) (w 0xdda09ac9a7233e 0x68c147829709ae 0x86447f424d8d16 0x25dc208832d0976))) (q (q (w 0x352146c4b51262 0x200406ac5b10242 0x104c12f8375032e 0xbfc8da869d106e) (w 0xc143d580e50dfa 0x24c44a3868b051a 0x2554222428f896a 0x39410c830511fe)) (q (w 0x9fc01b817502ee 0x141424b8c210e26 0xa3c00280010256 0x24c44a389770556) (w 0x8645ed4001896a 0xa3e739808b097a 0xde41ba819701a9 0x423463288371002)))) (q (q (q (w 0x5c25e84bb0826 0x127467988ff0432 0x3c14c815922f2 0x1a2c14691450176) (w 0x24c4113800112ee 0x239a000c947096a 0x308401b817501ca 0x4019812b0a0a)) (q (w 0x68c7398931051e 0x18cc30c84b5036e 0xaac12683210c5a 0x40c47340018f1e) (w 0x3da482f8017801e 0x25dc4b38947077a 0x3560d18e7308c2 0x83c25d841108b1))) (q (q (w 0xef47b487831262 0x3544bb8967128e 0x60d18e730002 0x269a06ac20f03cd) (w 0x29409a80690002 0x19e2000c147233e 0x1bdc13440a58932 0x4d648b80690002)) (q (w 0x7020a3c7e50e31 0x41ea0cbcd4f0e96 0x68e7b58c590966 0x7405284f302dd) (w 0x2e741378196814b 0x4134052898b02df 0x2961b98167003a 0x1bdc829918f03d9)))))))) (q (q (q (q (q (q (q (w 0x261c34687e50466 0x6dc05283951dee 0x261c1438976814b 0x2960db8373014a) (w 0x257c0f3c26d032d 0x2e643da85dc83db 0x5ba126c12d1992 0x59c05281ed028e)) (q (w 0x1a40008135036e 0x410c3838c34814b 0x51e4dc8e210fae 0x6dc0a381e30345) (w 0x51e05281350002 0x1d043a3874f05cd 0x25dc4a38d4f1bba 0x51c7398c7b1262))) (q (q (w 0x434982ab01aa 0x29609a80a500d2 0x405281e712cd 0x1f5c0c0400180d2) (w 0x600089ae80d3 0x29609381fb02ed 0x45ae816705b9 0x2e7c01f40d5836e)) (q (w 0x314c55080e50212 0x38843eb86fd22da 0x10e201fcb5d0f0a 0x295453c80e522c6) (w 0x26b44b5825906ba 0x3f4646413592b6 0x458c08d8189031a 0x12ac7b289671bee)))) (q (q (q (w 0xe541f2803f026a 0x6dc0008b5d0ece 0x237201fc0d50962 0x1d1c27388e31d26) (w 0x15209ac5c50b96 0x156152806f029a 0x51e2a1800f129e 0x150c007805512e5)) (q (w 0x16dc2768147026a 0x172c3a0874b0b72 0x24c202acf650b8a 0x4244ab89a72032) (w 0x35401f805501ca 0xfe4b3800116ba 0x281470380af1581 0x262c62b893d045a))) (q (q (w 0x257c7b280850de2 0x3d2a02ac00116ba 0x1544b640af9566 0x2840348f65015e) (w 0x6dc0008b5d0b9a 0x1a40db4055807e 0x45ae801d02ca 0xfe02a84b1007e)) (q (w 0x1d2c3a086f11d41 0x3563eb89b880ab 0x4d63d58c8f0721 0x4d4473848d15e1) (w 0x1d3c3a585b709da 0x51e2e587410e8e 0xfc000810f1436 0x1e9c1cc891e82cb))))) (q (q (q (q (w 0x1d8c0728411070e 0x17220b7c2a106d2 0xc043a3870f1dae 0x112c0da8de70f5a) (w 0x3444ad41818fca 0x404c49a40d1926e 0x256c3eb8a2c8347 0x18dc58541b5929e)) (q (w 0x403c511877720ba 0x1e3c48e890d1bce 0x402c513900483cf 0x5e40da812700c6) (w 0x10fc0fc907b02e6 0x748268c5301ca 0x35420dac1b70002 0x17140c0874f07d6))) (q (q (w 0x24dc3f291688303 0x39620f6c1f912a2 0x1f946f386890f0e 0x14ac17c809c84d3) (w 0x16a405380c70182 0x3c49e88f70a2e 0x7e40f6806304d2 0x45476f907b00ae)) (q (w 0x6040728103022e 0x43b383951dee 0x171204ec1b5036e 0x421c4a74147828e) (w 0x3fc4614418192a2 0x94c76b83bb03c2 0x6d63f2844b201e 0x5648c8914111ed)))) (q (q (q (w 0x25b449390a9127a 0x4540c081b5001e 0x51c0728103022e 0xfc00081e7013a) (w 0xafa04ec1b702ca 0x2f440d14181854a 0x45ec0fc821911da 0x68e7f9812d20f6)) (q (w 0x401440f816f15e1 0x18c4bb80d5022a 0x34478a820f02f2 0x3fcc08a8001003a) (w 0x19a00ec1b701ca 0x464447640d193d6 0x34455b8925123e 0x18408d81211002))) (q (q (w 0x2ba40bc817300c6 0x3947f68ff3022a 0x247c8e488ec81a3 0x83c10c8ab7124a) (w 0x68c00e895701a2 0x51c07281151fe6 0x59401f8001122e 0x3e6200ec09d036e)) (q (w 0x27614d83bd0ec6 0x3462e2805511cd 0x390c551838905a1 0x14c41ac859d18fa) (w 0x145c14e807100aa 0x3440818117001e 0xfc00e80558de2 0x36fa00ec1b70002)))))) (q (q (q (q (q (w 0x2840348987015e 0x344072810912ce 0x17345ae8f65226a 0xfe0db801d0002) (w 0xfc00e80552269 0x3b4a00ec001036e 0x12845ae403f8196 0x4374813b0d1e)) (q (w 0x145c2944055803a 0x4544081800f1cb2 0x15413a81b7184e 0x1ba4355813b0e12) (w 0x743478b2d09e6 0x2e547d940018002 0x10841bd401d9e8a 0x85c10f88ec80ab))) (q (q (w 0x28610b8c5e80d3 0x1d3c3d5855f0269 0x115c66c85cb0e8e 0x1cc77d40af822a) (w 0x33dc561818f0312 0x11dc3dd40d18452 0x19142f140d58f02 0x4d63b28baf0e8e)) (q (w 0x4ee28986f10dad 0x20620a3c3c7153d 0x1ec7f141658c8a 0x68e08b8c0282df) (w 0x178a0dacc090db1 0xf1c65b41b78b6a 0x79e37686d083c3 0x3f020f6c015056d)))) (q (q (q (w 0x190434042538502 0xa1e32591c484d3 0xa364a38c7f1261 0x2cd42b587350bad) (w 0x3c41298cfc851f 0x2f8214bc35d01d2 0x227a15fc73d0e86 0x353c8b642dd8fae)) (q (w 0x1b4a173c5b70f0e 0xb9c33f42ff8756 0xc861e18a90860b 0xcb610c820311dd) (w 0xcb449e820111ed 0xd1e31e83048403 0x1aa413e434d8fca 0x58a1aac2d5059a))) (q (q (w 0x2c1b8835500e2 0x30cc1498a910762 0x1e9422784c309a2 0x5c21aaca6d0f52) (w 0x45621bacb8b0236 0x17f41bbcd4f0d22 0x3bc0318375060a 0x24a447c890f12a6)) (q (w 0x91c0fc8a6d12c2 0xd34119824506aa 0x1e1c3f287a9089e 0x2d742db8376860b) (w 0x1f943c38a6d060a 0x353c6284305848a 0x14fc18287410fca 0x13343d443058f0e))))) (q (q (q (q (w 0xc163f28787060a 0xc143f282e70d11 0xb9e3f287871b2a 0xc160008c871369) (w 0x22821a6c50d0bc5 0x366c6e085b31186 0xc144c982e70b6a 0xc163218a7085cf)) (q (w 0x2f7a1a6c6430699 0x18c7bb43558c86 0xd541a38d7486eb 0x150a1bbc7e5048a) (w 0xc163f28347060a 0xc121ccc73d193d 0x32ec50343059b82 0x10c468943eb86aa))) (q (q (w 0x17f433044398852 0x37fa21dc5e50bd2 0x4c0b94445885e 0x14147c4401382ee) (w 0x35cc428444d8516 0x3bec47744518146 0x62467d808100f6 0x124c51e4459831e)) (q (w 0x125e216916e891b 0x1d1c3bb8ca90bcd 0x85442e44998e7a 0x12866338ff4842b) (w 0x1b22255c6070a75 0x3afc0bb80370072 0xdc40ab80e28967 0x359c25e44b58b7a)))) (q (q (q (w 0xd8c01b8aea8a6f 0xe7c1d1801302ee 0x3cba2acccb50a6e 0x1b9c357458f8842) (w 0x166e2118f2e8b2f 0x58a2d5c2670599 0x108c1bd416381ae 0xf3c59b882a8b9f)) (q (w 0x1d4c3ea8b5a8ba7 0x17b62a98f4c8bab 0x1a1a2f9c57114b9 0xb6a2fac7df0c8a) (w 0xf7451a42db88ee 0x2baa307c7e70bfb 0x4ea31dc0f101d2 0x18b48dc413b8ec2))) (q (q (w 0x3a430a88010b5e 0x197e45880f101de 0x43222c1c15d0b05 0x19e62f1852b0c32) (w 0x41b2343c7d51891 0xca4396468d8b52 0x19e234dc6d70da2 0x17a408d817700ae)) (q (w 0x1aa6376887c8d4b 0x172a358c091038d 0x1bcc57646b381ca 0xf6c11b8a208d6f) (w 0x1aa63aa86a88d77 0x36c235ec7e70ee1 0x18f46d846cb8c86 0x1b6e1228a2a8dab))))))) (q (q (q (q (q (q (w 0x14a4384cea515d9 0x9dc011852c8e1f 0x2bb435583010ab6 0x1c6608685c68a5b) (w 0xeec611804f17c5 0x53454e477f86d2 0x1e0e087838c8f03 0x12da3d1c0e90fed)) (q (w 0x22e3458fe10116 0x12de6598f6b1029 0x1e963458fe111a1 0x3acc344863f1cad) (w 0x1ac87147a78d06 0x1ec65b78fb28f5b 0x314a3d9c21f16d9 0x3a1400c47b593ea))) (q (q (w 0x3644017827a8f6f 0x13cc27247c58b96 0x1f14015827b0de6 0x139601791be84f7) (w 0x171a3e2c6511c1d 0xae2da802f0056 0x178a402cb05204d 0x202e3b086d10b16)) (q (w 0x207e2c3858b0bc9 0x20ae3b08519174d 0x212617982ed097d 0x71a425cef10cdd) (w 0xe02430c0d701be 0x21c2432c0ef085e 0x106c12948698b72 0x2bd424b80e901e2)))) (q (q (q (w 0x21ae1ae83a114aa 0xd02438c35d0b9d 0x200442d812b2142 0x12ec1858855109a) (w 0x44241cf4883897e 0x10a410984be9113 0x228631e8e0e913f 0x13e22cbc68f0b2d)) (q (w 0x13d438c48a38ca2 0x14cc2d18aee8e33 0x147a27bc4f721fe 0x1a86004807b0d42) (w 0x26da453c4292275 0x9463b48b1997e 0x174467d818f0b8a 0x81c6d448b38472))) (q (q (w 0x22e63798e00916f 0x1712464c6230cdd 0x1ada468c61114a2 0x1d0439f8a4509e6) (w 0x41608281868d6f 0x1ec2cf85890379 0x2af432881dc837b 0x16260ae85b51b82)) (q (w 0x9f246fc0090231 0x188c4e348e38696 0x23ce376877491cf 0x179c2ffc5ff0ea1) (w 0x1714483c0d701b6 0x242634787610b6a 0x702293c5270b95 0x435c3e941c184de))))) (q (q (q (q (w 0x247623687b8921f 0x279a491c757036d 0x2b8a49bc47f024a 0x11cc3de40898112) (w 0x230c29449398c56 0x19ca4a6cdc109e6 0x24724a7c62b040a 0x16a46d7495193ca)) (q (w 0xb7632282dc92ab 0x256e03b808f229d 0x22ea49bc62b126d 0x151c3dd434f869e) (w 0x160e11185828a8f 0xfc43cc90d3115d 0x22ee3bc89c713fe 0xb4a4aeca510309))) (q (q (w 0x3d6a471c2d511c6 0x362a4afc68f0dd6 0x55c1da49618a3a 0x2a1a4b2c76506e2) (w 0x43461c496b89e6 0x367c06b800e821b 0x84445d49cd9b6a 0x277e3158dca93b7)) (q (w 0x276a4f0cfe10f71 0x120a4edc66f043a 0xc6481a8a5d084e 0x21fc3bc87bb115e) (w 0x9fc6104a03912e 0x276e30889da941f 0x181246fc00d11bd 0x3d22509c5c31f2a)))) (q (q (q (w 0xbac25e4a1588da 0x8742368559142a 0x32645d88b309447 0x1e2c3e443498692) (w 0x39741958ae68f93 0x29ba512c7850f9a 0x27362da8d65139a 0x377a515c32b0e59)) (q (w 0x4362516c4f5175a 0x246a51cc68f0dd6 0x1e8a4acc95907c2 0x1d241d847a381e2) (w 0xa3a51ec75f0fa6 0xbdc478428f8ad2 0x5452a42f78802 0x1eb2200cb6901e2))) (q (q (w 0x2d40f745a58b4a 0x1eb61b7819d0772 0x26da2b2ce350ac9 0x11943fe48f18002) (w 0x145c811446f88de 0xeac2564a478ec6 0xee2256c369071a 0x1d8c1508bbf0656)) (q (w 0x1ab42af87108657 0x433c5944a4b8d5e 0xda42dc8751161a 0xb8417187630d1e) (w 0x304c1c48a4a94af 0x102452b84ad01ae 0x1d442058789080a 0x1a3c3b182e10b72)))))) (q (q (q (q (q (w 0x40c1c8440586d2 0xb9413986ad0606 0x10141b4868f0542 0x1d443e38a2a8813) (w 0xda406b80dd0772 0x10243698b290b0e 0xe42204c7630d1e 0xc0e13986ad0606)) (q (w 0xb9419580e11181 0x3420284090606 0x3a202c3690d1e 0x1b4c1528409a266) (w 0x102e202868f0ec6 0x9cc18185c10d5d 0x2edc3e3849f0ea2 0x2ca4028832b0772))) (q (q (w 0xda43478409054a 0xa962058763080a 0xc0e3b1851d2045 0x8f2195c5bb1611) (w 0x1ba4152423d8b4e 0x10161078862854b 0x102e13984550721 0x602165c78d0595)) (q (w 0x9cc66241818ec6 0x247a139d025166e 0x5345fd44ad8406 0x2d0c62d84ae8a3b) (w 0x81c4a044af86d2 0x15742b245c191f6 0x2b7a2aec5630ac2 0x1ee418785770bde)))) (q (q (q (w 0x2f4c2a984b90f76 0x158621189ff0ef2 0x2a0a2b1c6ed1c51 0xcfc44f46d386de) (w 0x1a8635082768ea3 0x1e7c185854b14b9 0x28c6b984bf0976 0x1e741f88d0a8f13)) (q (w 0x176418887310f32 0x1e360968e5b1f0a 0x1f1e01c8037157d 0x1a8e28486a32179) (w 0x197244fc0ef1d39 0x2c6a32ec53d0a7e 0xe8a460c617172e 0x154c56e4a2b88fe))) (q (q (w 0x1de44ff879b1e62 0x15dc3bc879d0bde 0x12da525cc3d138e 0x41ec1d180130082) (w 0x3a0225bc12d1992 0x42f41d04a578eba 0xf0c73a4a59873e 0x1f7c322872a94d3)) (q (w 0x1d9453484951e02 0x12e4176879a8e57 0xc6445744b9884e 0x8b48ae47df938e) (w 0x1f663ec8e2694d3 0x472a17dc6eb05f5 0x12441904a6d8eb2 0x27d63f089f48643))))) (q (q (q (q (w 0x17d2353c7e10d4d 0x1d640f045f5848a 0x12360ae848c83c3 0x1b520f3c75503cd) (w 0x1f843da45bb8b76 0x9ce24882728dab 0x202a0dac7d50369 0x1d14165480b8a32)) (q (w 0x1a8e02086a28597 0x46aa1a4c23b0691 0x18948fc4a7381d2 0x14de234853694f3) (w 0x12ca27bc07d09ed 0x1b7c4a144b38dbe 0x19048c24a7b928a 0x2a0e213855894ff))) (q (q (w 0x1222056c62d0159 0x18b42a341938326 0x2a1681788e10a76 0x10b47d482f115e9) (w 0x2a2e30889fe950f 0x15e2548c2df1801 0x1e72549c75707ae 0x28922f7c77b0bde)) (q (w 0x1a723ebc6450fae 0x14943444a9585d2 0x115c0e745258b86 0x1a5634a82b6953b) (w 0x2ee418c856d07f1 0x2a864e388af0cda 0xe7a506c42f1419 0x28ea1f9c3f307e2)))) (q (q (q (w 0x28ee3b0868f0dd2 0x36c22d2c0930b49 0x1a8a551c75d0c8a 0x4b46ad85d90c42) (w 0x2aae1eb8df8954b 0x166255fc5712001 0x15262a4853b0c0e 0x16662b6856b115d)) (q (w 0x2052560c3512239 0x1f1c00981731f16 0x1844312820502ee 0x2b461ec8770959f) (w 0x1ec0824ad392ce 0x2b5e03182ba820b 0x255256ec749146d 0xff439d49558fb6))) (q (q (w 0x1fcc1b180cf196a 0xbc413088390ffa 0x1a2c8488d6f0036 0x188c3618a40819f) (w 0x110a126c12d049a 0x67c4874261959a 0x194c3e643fd8f16 0x1d4c3f644438f16)) (q (w 0x4343a78bc68f9b 0x20e667d800e821b 0x29523e3c0350f8d 0x14b2487caf5172a) (w 0x14b63478b2d09e6 0x286a571c20502e5 0x43c18b4ae78b6e 0x2bae0a78e16821f))))))))) (q (q (q (q (q (q (q (q (w 0x279a557c369155d 0x47c0b949e788fe 0x185c8ff880119ca 0x17c1a04aef841e) (w 0x2004672885902f2 0x222c67389eb0ffa 0x10542128129023e 0x2bbc10e8a151446)) (q (w 0x35ba212ca230252 0xa6c061488b8dbe 0x409452985aa8187 0xacc0bc45ab8916) (w 0x109c25f42b382e6 0x4240c74a158672 0x1c047ce8fa89447 0x27fc0d688ba95df))) (q (q (w 0x188c30384890cde 0x122631187de835b 0x22ee3458bb913c1 0xb9227dc4fb0b95) (w 0xee43d689e1853e 0x1eb63318159093a 0x3a3a582cc071a75 0x1a8213dc5c304f6)) (q (w 0x2bb438783010ab6 0x38122adc5971a36 0x21247d446a188da 0x1e263c486748e1f) (w 0x1e62584c01315e5 0x2c2e306866d0a96 0x274c09384ef1611 0x1772584c625040a)))) (q (q (q (w 0x14343954b29824e 0x4d65d781350e92 0x14b2395c4690ff9 0x15a4336452d8dd2) (w 0x34e441383a28ffb 0x209e23682850dc6 0x375c09282031505 0x193411386809507)) (q (w 0x1f262a087c8965f 0x2cc60968f7f1f09 0x71e0e3819d1a85 0x3c6c33982eb1fb1) (w 0x24e46948a9919f2 0x11cc10584bd18ba 0x1a5614086949273 0x1b6a54cc42f18b1))) (q (q (w 0x153c5934b358c7e 0x2c9e08f8af68a9f 0x16ee2dd86cb0a85 0x1eda365c09f1029) (w 0x1ede0b980e50b9a 0x2d063a083bf095d 0x61c0c4807f07c9 0x32cc234840c968b)) (q (w 0x20fc41e882901ea 0x1282206c01b04c6 0xd2484048299ca2 0x87425f4b4d9762) (w 0x2d8632a8cc696bf 0x2db62898a2d0a5d 0x259a5bbc47b21d5 0x5fc086445d88ba))))) (q (q (q (q (w 0xda41df8e24821b 0x2de656a85c482ff 0x117a55dc1151575 0x335416f82e31796) (w 0x2c1458e8d3b063a 0xc763af84950762 0x2bfa22fc3df153d 0x104419884dd08c2)) (q (w 0x26bc1428c6b1f42 0x443437689a712ae 0x13761ef87751ef6 0xcc417686ff1f5d) (w 0x3e8485f8c6b1e82 0x28a44d74b058ef2 0x2b644988237160a 0x26741ae83df04b2))) (q (q (w 0x13743f189b70fce 0x27644a34ad992ee 0x2df64ce822b163b 0x13743f189b70fce) (w 0x24c25c3c45f1372 0x2b147308b8b8212 0x1f9c4ce8ad912ae 0x26e426e87e3136e)) (q (w 0x2b664bb8b8708be 0x2e0a5c9c06f19e9 0x2e4c00780f90282 0x3e656589d9128e) (w 0x1d0c07c8e611261 0x2b644d38cf10e82 0x1f8c4ce89b7170e 0x25dc1ef84dd0fce)))) (q (q (q (w 0x3bea07cc45f1372 0x1f9c4ce41419726 0x2b146808a8b1ef6 0x13761ef80fb06da) (w 0x13740078a5b19f5 0x13761ef89671946 0x24c2545c3df1ad1 0x259c208844909ba)) (q (w 0x324226ec9671516 0x2a2e66f844b0fc6 0x26dc22f84dd1371 0xf7c07c89671516) (w 0x13741228b7c89bb 0x3e44b38a8b136e 0x117c4dc83df12ee 0x36840bd89c281f3))) (q (q (w 0x298c1b484c909aa 0x259a0bdc75907be 0x2674498817b1cc2 0x117c4dc8245046e) (w 0x5ee07c8a6d136e 0xed42488a290551 0x2f5400783710766 0x5ec70c875922e2)) (q (w 0x63a22fc3df01f2 0x3c03d84919586 0x386422f84c98286 0x3e61ef80f902f6) (w 0x11844a3862b0f75 0x26741b4879103c2 0x29b44db87791856 0xf4c54f89b90eb2)))))) (q (q (q (q (q (w 0x57c0ac884a82f7 0x24c400782110c22 0x245c0818115022e 0x137655c893088bf) (w 0x117c68184110892 0x26dc4ce877902f6 0x2a7c5368c2b1372 0x251a0bdc3d301f2)) (q (w 0x78608d812703c2 0x2a4c7bc801912ad 0xa147c2445f8b9a 0x2ae63618b109527) (w 0x19ac562cb4f1261 0x3bdc4a38a9312ae 0x26bc22f89930c46 0x26dc54f89b91452))) (q (q (w 0x149222fc3d31516 0x1f9c3b887750e82 0x245c4bb845f133a 0x3e44b383d302f6) (w 0x19ae6d289ae8a4b 0x25da545c917231a 0x14945458a93a342 0x183c4ab87e701f2)) (q (w 0x2df63f391a095b3 0x2e0e61a8bdf0a85 0x1a0c344863d1cad 0x2b644c98b8786aa) (w 0x193c3e44ad98fce 0x196474a8d4c972b 0xc341d089470236 0x2e663ab835d050a)))) (q (q (q (w 0x297a549c9571526 0x18c6a34a5f878e 0x3b7417982b920b2 0xbce85f8c6b1f42) (w 0x26e452f8977050a 0x96425886e11526 0x269c2fe866b12ae 0x255a52fc7572262)) (q (w 0x19ac096835d1daa 0x297c4c991a112ee 0x3e122fec5fd122e 0x255c3118b512306) (w 0x56c6b28b6a8cd7 0x3ef431d4a5f8b6a 0x37f44d382591e8a 0xa141418281135e))) (q (q (w 0x255c4bb835d092e 0x1fd452f89468c77 0x1de455a89310c76 0x1da44bb866b1326) (w 0x26e4267876b078e 0x18ee3f189b70fba 0x3a335c11313dd 0x16d42d98d7f1bba)) (q (w 0x1dae0898a088ed3 0x171e2e384e71601 0x3d141ad81e113d9 0x28a44d785c701ca) (w 0x255c3ac8cf1134e 0x264c31180f9122e 0x17622e3c9b90ed2 0x171c3a785ad03c2))))) (q (q (q (q (w 0x245c3b489930c46 0x9ea0f0c9b901f2 0x9ee4d386f309e6 0xdcc0f08977160a) (w 0x1f8c4ab89b71372 0x18ec51489af0fba 0x245c56c899d0bfa 0x3984498852501f2)) (q (w 0x26dc3ee89b9133a 0x3e456c85fd0fc6 0xafc3b945c78a4a 0x316420884db14a6) (w 0x15e215fc6f907ba 0x118415f80e51152 0x188c77b8947138e 0x26e41ee87e3136e))) (q (q (w 0x312c4c942bf8fba 0xf744bb82bf0c77 0x1d643b942bf8df2 0xafe15f86f907ba) (w 0x84430888c90c75 0xf7437c82bf1262 0x1f8c4dc89b70b8e 0x2b644ce85fd0fba)) (q (w 0xafe29280f9122e 0xa1412c86e105e5 0x183c22f899c85e7 0x117e22f89168a4b) (w 0x8cc47988871439 0x255c22f899d0fce 0x3e448b82bf0a4a 0x5ec4bb445f87a6)))) (q (q (q (w 0x784498417b88be 0x26dc4dc862310ba 0x7e42bc8a6d028e 0xf1c0bd8967057e) (w 0x1af44ce41478eb2 0x51e3ac83c7028e 0x1da40f0c8651261 0x29b44db895704b2)) (q (w 0x15e41e38f79134e 0xf1c3ac81471326 0x5ec4b380f9122e 0x117e1ee8f2a828f) (w 0x3bdc42e906b128d 0x1f8c4dc89b70c46 0x28d40fc84b10fba 0xf744ce845f1326))) (q (q (w 0xbcc13d445f8c1e 0x28a454f89af1372 0x25dc22f89570962 0x245c0bd8967028e) (w 0x255a13dc2bf01f2 0x259a292c45f1516 0x14922bcc9172256 0x51c4bb827b09b2)) (q (w 0xafc07c817b12ce 0x3de426c913084f7 0x13646d245258eae 0x13663ab86ed0ee6) (w 0x26bc5cc82f31371 0x264c29289a709b2 0x25dc22f895704f6 0x245c0bd8967028e))))))) (q (q (q (q (q (q (w 0x51e25880f9057e 0x333c8358a0d136d 0x3a1c47f417b8962 0x494066894684f7) (w 0x264c3ae91530236 0x5ac15c40cda31a 0x47c09489dd14aa 0xa1457f915308ee)) (q (w 0x255c62280cd1372 0x150a066c9af136a 0x15148f5811f9bca 0x188c3198639133a) (w 0x4b47b580ad0706 0x2a1c8cf8dd91326 0x251c83589af1e82 0x26dc1ae8a0d1b46))) (q (q (w 0x36441288f6e815b 0x37444c94129832e 0x2bdc05d85b1001e 0xdf476784110836) (w 0xd7450689311afe 0x65e3208b3e82d7 0x1cec2d68d1702d5 0xd7409489a70d16)) (q (w 0x271c5858e488253 0x32aa0b5c779150e 0x4040cd8abd0e86 0x1dac007415582aa) (w 0x16d45248155057f 0x188c1268f8482ab 0x19bc10d81d8849b 0x215430388ab0cda)))) (q (q (q (w 0x55430c80d502d6 0x2674313824d1326 0x1de47a08a870252 0x28344988da3128e) (w 0x251c83580ad06ba 0xd744db8da3141a 0xc6a056c9b9135e 0xc4c38b82891666)) (q (w 0x44c9412988fa 0x7660728a6f02d7 0x7641be424d94aa 0x5544c941d986ba) (w 0x40d41f886191ed6 0x1e3c2588931086a 0x26bc0948da3128e 0x5560ec824d06ba))) (q (q (w 0x326a179c0011369 0xe0e1088d6d0802 0x8cc5e683eb0a85 0x21421f8c7e5068e) (w 0x26740aa84190706 0xde4179899307e2 0x4a412681d905de 0xd744da8da3128e)) (q (w 0x3eec0b94129935e 0xd7420c82110802 0xc6a0aac37905de 0xc4c38b828919ce) (w 0x1ae416d431388fa 0x55418984351dba 0x1e3c1ae824d03b2 0xd545fa854282ab))))) (q (q (q (q (w 0xc144c942db868e 0x5544ce80010637 0x26e4056812918e6 0x3344d789b50962) (w 0xfac16e40ad828e 0x334571899c819b 0x251c09284b107de 0x355c0008993199e)) (q (w 0xd0a066c0011326 0x19142da8b95206e 0x4a64ce906f0eba 0x14544a382050d49) (w 0x13b4544800f0bd6 0x5562da8d7f0eba 0x1e2c3278aa71485 0x5542a182dd9736))) (q (q (w 0x4a450689311afe 0xd744db85b513ae 0x8fc3d34129819a 0x267483784451262) (w 0x121c20d8c588687 0x2bcc584887f01e2 0x16bc2818b0b112e 0x176427785dd0e62)) (q (w 0x4b41d082891ed6 0x106c691434786ba 0xe0e243860d06ab 0x1e8c58d88791136) (w 0x31621f5c0e901e2 0x18841f58a552222 0xa2c1a386250c36 0xd0c7b583a10512)))) (q (q (q (w 0x26dc0948993025a 0x26bc05687af019a 0xd740a389b50962 0x1e747358d12815b) (w 0x3f4431281770cd2 0x3c43988f251ca2 0xc444b18aa501d2 0x3dac1ae812d0742)) (q (w 0x96459689a6819b 0x4b4066886b04a2 0x21aa066c9b70d6a 0x554663412984b2) (w 0x1bc41ac87211032 0x9fc5f8812912ae 0x283449886b50742 0x4a628989b706ba))) (q (q (w 0x4a4145c11b1bbd 0x3363d780cd1326 0x355c4a3812515c5 0x33403a8993199e) (w 0x2b40b383730962 0x1d43eb8992819b 0x4a63ad816706e6 0x24c21a1c23f0d05)) (q (w 0x5ca1a1c343088a 0x172c4e880e503f2 0xd0c61a85a309da 0x26dc0b28993025a) (w 0x3344ce906f0252 0x1d418d40cd815a 0x251a094c16706e6 0x150c4c9918f1792)))))) (q (q (q (q (q (w 0x1a247598b870b46 0x26dc5068931047e 0x4a64dc835d0252 0x215c5428abf0bb9) (w 0x1514543847d08ee 0x264c2a1812d138e 0x251c323864b0c82 0x18643f289b71b46)) (q (w 0x3774025800e82cb 0x150c0cf81f303ea 0x24c46bf8dd31bca 0x8cc1cf8a0d08c2) (w 0x264c0968ef7128e 0x1f940b289b71032 0x26e435a835d0252 0xfcc18884348253))) (q (q (w 0x5cc10883a1073e 0x7644c983790516 0xdcc3c78075049a 0x264a0b2c16706ba) (w 0x76608d812d1bbe 0x399c5a8813b1325 0xe5426f83e90de2 0x41ac498816706e6)) (q (w 0x24dc4a389b71cc2 0xe7c23083a104fe 0xd74258816503b2 0x3c44728413b936a) (w 0x183440085551132 0x3c414b82630c0e 0x2bd43ce8fa901d2 0x20f409d841118b2)))) (q (q (q (w 0xc4423b885510a2 0x2a1c0ec83a1073e 0x5944db87e90ef2 0x3344dc8129133a) (w 0x51c4da84b1015a 0x6c25040ad86ba 0x18447288af506fa 0xd7477b86230f3a)) (q (w 0x31ac4d340cd8ef2 0x4a67588e8512ae 0x4a409dc0e518b1 0x264c58e822b0296) (w 0x3364db8917019a 0x4a60a2814f21ed 0x14544618ac3062d 0x4a44fe85e90c9e))) (q (q (w 0x255a0b2c5b50eba 0x27c449841d99b26 0x28841158237128e 0x26dc3d8895707b6) (w 0x255c35d8930849b 0x269c1268fb30c22 0x264c1be80e51b22 0xd7406689b902ca)) (q (w 0x3364db80ad122e 0x5963cb91df0b95 0x93644986351d4d 0x1b34145c5670a85) (w 0x276441a89470a8e 0x143c27587d28637 0x150c13f87210cb6 0x344c24d82c3073a))))) (q (q (q (q (w 0x26e43ad84b1128e 0xb1c2d7824c8687 0x382c4c9434786ba 0x21542b38a5d068e) (w 0xcc39a824c868f 0x2064007869f1326 0x72c30081a109ce 0xd1c2a18f650b96)) (q (w 0x1bfc18d89b90686 0x26bc0b28c8b0f26 0x215442b8ecb11c2 0x1a4c89a82590d2a) (w 0x10440a389b506ba 0x255c18b842d0836 0x24c411b81091d3e 0x245c4db80cd085e))) (q (q (w 0x1ba4726424d815a 0x1d2c4e78aed030e 0xc6e2798d8d1bc2 0x255c18d824d134d) (w 0xd7408483171d3e 0x3342178931046e 0x3360568917136e 0x27dc1d083112225)) (q (w 0x2c040ec424d86ba 0x3a145c789a709ce 0x7660948ddf135e 0x269c4458e9318b1) (w 0x3944d784e709e6 0x14ac2bf85428637 0x17941cc831b22a2 0x764561806f0a2a)))) (q (q (q (w 0x264c6e081291bbe 0x383a0ecc9170002 0x285a18dc75d0c9e 0xd0e4d789a7233e) (w 0x51c4da81d90199 0x2e542a140cd815a 0x17d43ae906f0b46 0x2b0c2e541d9933a)) (q (w 0x91431e86810a42 0x27244a343478a2a 0x230c6e986190c8e 0x26dc0ec89b9068e) (w 0x9141bb85130a1a 0x9a42a141d9933a 0x174418b8de50a42 0x4ec2e543478212))) (q (q (w 0x10bc134852106ef 0x37921bcc3471262 0x13b41bb43e9848a 0x10bc1bc83e90a86) (w 0x2f244a383471262 0x44db82451372 0x2f3461a86da868f 0x7644c9834720de)) (q (w 0x24c20ecc99d048a 0x481407281091532 0x264c0948bf6868f 0x26dc1a389471792) (w 0x2cd44dc82451b9e 0x45e489b6868f 0x190431e89471326 0x245c59a89b9068e)))))))) (q (q (q (q (q (q (w 0x41bc5e68b82868f 0x4a45034377933a 0xfa44a38bc91326 0x91475987e5136e) (w 0x172c0378ac286f3 0x150c2d184ed0a56 0xd1c1bb89b906f2 0x3344ce824503b2)) (q (w 0x51c4da80ad122e 0x3b9c575800e819b 0x15bc41c41d99946 0x9146518a5b1d32) (w 0x35f21a3c96707a2 0x3344b38017022e 0x112c3f282da86f3 0xa2414280ce85b7))) (q (q (w 0x269c8cf84e71456 0x4940728e85171e 0x21c2ab43e9935e 0x184c2a786ff0f2a) (w 0x2bbc42a8bb91002 0x15c31890c5134e 0x1ae435f836312ae 0x5c44e487b90512)) (q (w 0x1fd465a839f168e 0x1de423f81fb024a 0xcc4b389af07d2 0x29143b085ba810f) (w 0x16d455189b9010e 0x26dc4a38cdb1262 0x245c4b382db1ba2 0x35ec6f742db868e)))) (q (q (q (w 0xdde332906f06ee 0x47e77b811f128d 0x23fc0b9820d1261 0x17142d480e5022a) (w 0x4b4522811f04d2 0x38aa08fcef7128e 0x16b42db85d91cb2 0x4b41bb89b9023e)) (q (w 0x259c1bc82db1326 0x26d40668347122e 0x2d642e5411f828e 0x29c42a1426989da) (w 0x41bc13482db986a 0x16dc4c98ef71372 0x4940fc86650b6a 0x255a134c233128e))) (q (q (w 0x42a44c943799642 0x171400780e51546 0x251c11f893102fa 0x17121f4ca0b0466) (w 0x1d8404343eb84d2 0xfac081800f0b76 0x3bdc4c98305136e 0x282c52283e91372)) (q (w 0x8fc498896704d2 0xd1c48b8233128e 0x51c4da80cd023e 0x29c0359096810f) (w 0x24c0078c990a86 0x73c81d80bb033a 0x24c422486cd0396 0x1c7208fc22f0c22))))) (q (q (q (q (w 0x3c17285430e4e 0x2ec0ce80930122 0x1b340e581cf2076 0x112430c86231372) (w 0x264c25889310f1a 0x259c08f822f122e 0xe8418884388177 0x1e64820879f13ca)) (q (w 0x18843118d4b0a96 0x8445a786751ab2 0x259c47f811f0176 0x26dc48b812d019a) (w 0x51c4da89930002 0x2ee0e88087133a 0x24c45a780e721c1 0x4c4ab8fd114d6))) (q (q (w 0x466c429817702e6 0x3344b380bb0436 0x44db8917025a 0x26740a389b51326) (w 0x74c49840bb810e 0x382208fc0e5022a 0x47c05d8947159e 0x3344b38917025a)) (q (w 0x26744c98001136e 0x2ee0a389b5010e 0x2c2c46887fd1ee1 0x394439885ad0b5e) (w 0x17642ee89ed1f86 0xe544a38bfd0c4a 0x50208fc001136e 0x47c11581891ea6)))) (q (q (q (w 0xf4452d8e9912ae 0x51c4da89930176 0x21c4ce80cd12ce 0x47e4ed89b68177) (w 0x19440a0cdc10a85 0x21cc0078a490cae 0x2ec4b3817d12ce 0x169447f4269819a)) (q (w 0x7661e881d8868f 0x76448b81251159 0x3a12104c99d0412 0x814092817301ca) (w 0x251c05d81d9122e 0x259c043899d04d2 0x1ccc26e43e9819a 0x136c18684110892))) (q (q (w 0x2aa416a848f04fe 0x26e4223881b079e 0x24c21f5c4b1126e 0x32d407384611776) (w 0x26bc34584b31012 0x5cc00983eb0de2 0x5dc1e783510106 0xfa44d3801912ae)) (q (w 0x494104820511fe 0x51c4da81d9122e 0x21c4ce80cd12ce 0x9a44a380bb0b9a) (w 0x1a2c25988088413 0x5cc4d780ed01ce 0x3b615586f102ee 0x19d439987951a95)))))) (q (q (q (q (w 0x19bc314861f061a 0x22fc13f89b70c22 0x26e40768ac105aa 0x431409289a7126e) (w 0x8ec04189171262 0x51c4da80b70482 0x9a44a38087133a 0x259c1e7820903f2)) (q (w 0x2c342074083819a 0x174a076c2e5091e 0x3c16a8295022a 0x11244e28a65103a) (w 0xa561e781670496 0x21c14a8e99122d 0x3344b3820904d2 0x139c33c42958106))) (q (q (w 0xe34183874f019e 0x3943ae851521ca 0x299402c89b9001e 0x24dc22489c502e6) (w 0x245c125812502ee 0x7e44a3899d1d32 0x23fc4b383cf0556 0x15c6768f28819f)) (q (w 0x1bc44d389af019e 0x20c14a86dd0dee 0x251c05d8087019a 0x20e10481f904d2) (w 0x174c4dc81bf01d9 0x3a6448b824b126e 0x294c1a5835106d6 0x259c04184d1068a)))) (q (q (w 0x251c043899d019a 0x1eda041c20904d2 0x33e0fc8957024a 0x33c48b8a5b1d09) (w 0x26ba076c967133a 0x1f2c29d87230ff2 0x1bfc3bb877b10ae 0x1e7c3ce83070e02)) (q (w 0x104426a8b370986 0x26dc3088d252242 0x24c41e8899d144e 0x296c3ae89a7046e) (w 0x1bf92ce 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979533911),(3,220453289377796),(5,963857191877664901),(9,17593863946245),(11,12147802244),(12,8412530502476195242009),(14,30527332525346472761466886),(15,247720521641435143),(20,7674732831760427630725),(21,14429757573),(29,118209782390935),(31,1033125767164584837124),(42,292763116192956445),(51,2576081440877856162699231914672132),(52,702640713217089569),(58,76473081297118850762317849),(65,12953395255),(67,15101075511),(68,3837386691972967055367),(69,31435871794158843229233184),(70,1918587497101152796676),(77,61662338081325388810788996),(78,1040435979809628329),(79,468396903785209861),(80,436884901540003869),(81,563000535318634528),(82,391830211957825544),(86,106106563502105),(87,139103523217565),(90,113260906021007),(92,8486529200182671515712),(93,14362878007),(97,70126220802706441380372616),(102,12952461365),(103,532368926984882221813200052249),(104,101165741318289),(105,562985691508899871),(106,69825297080375),(118,567044245771459230084465328159),(123,3837377657284981891077),(124,16711688345),(130,720662262310944901),(131,6789217066326187810969),(134,6789217054780443140229),(135,13758800025),(143,76167012545617204623941657),(148,14429659287),(152,1787976884513071108),(154,9408852905718483181737),(157,81917643251765),(160,14631493838),(163,2040001),(170,9408807864222234714137),(173,1108003719927292039),(177,7895918115861831000198),(178,366468034397713200557186261033),(181,16980295801),(182,38083487868852574695555102),(183,101165338640517),(189,631414406919516605923318972441),(190,1482899),(191,100617461989529),(192,8523251546600273862791),(201,5719953972808401096545890828779538),(202,7932969250889076744342),(203,9224385467181551575197),(204,999917325447741572),(209,1031425481885761669),(212,65892360838755939798630540),(214,38388006895682101157822516),(215,31435797894589808457883654),(217,418865005472260125),(218,9408979025199143248053),(219,135254830145734),(220,118207633686553),(221,9187550532977523703905),(222,7637834838364650610821),(223,42373767309695950513488535600901816361),(224,125909249368197),(227,32071479521656860513864413860519354508),(230,557121078272726585324201902213),(233,3579060193705750372372),(234,118209647886470),(235,468400752277233669),(236,968380034904752281),(237,108312969494662),(238,9076779987195460681878),(239,572010484829118496),(240,702630264903598105),(241,1875989),(242,711616574242627604),(243,1121527164602958022),(244,8227964015537009361036),(246,3837138962656239099909),(248,5152281742740121736583994464714894),(255,1842001386330562566),(256,864777999537676313),(260,12953321527),(266,563003286043729937),(274,19647295278696244109811718),(286,68009641311112967805321352),(294,255033179546553311831286497284),(297,17531453724441157293981700),(298,1108007568553697430),(304,2089303610390326816050881071562756),(308,12953313335),(313,1031430430359216309),(317,648540888477409300),(323,1013423726350557329),(325,14631403599),(326,711654507394031669),(327,468430991934496847),(328,727940178934492589958258294790),(331,982941922646356913473246666773),(338,127008962437301),(342,2213847997219260760069),(344,292760367212527647),(345,15089828488004130512916),(351,115459258204294),(353,140202430685341),(355,391843407506776071),(356,711654512695975969),(357,9408970008105223291046),(365,1153061707440668876),(366,1148538315932409988),(371,139103321989303),(377,16980574295),(378,1026918033095172228),(379,12819341489),(381,127008962322565),(382,623979815286658158755778363540),(383,609138438975003871658649247895),(385,8560329705974398378119),(386,139103322169537),(390,247725469846462489),(393,572013781216280623),(395,1679508),(397,140202431144086),(398,42540468449076994640177341614242726033),(399,1044958823239417992),(400,869295345141883030),(405,9335160511064878801074),(406,711647910324084761),(417,1035953266741854278),(419,7563885733583007047696),(420,7121240437007643189388),(422,1108009217821393103),(423,4685714520729613260947474187731089),(426,68725651234869),(427,105564995911824),(428,1071984270166769830),(435,14499433610549794291756),(442,184664628830322705),(443,140202833617056),(444,756622331262189585),(449,52839368725574795171957323847669497886),(459,7564011834922329342097),(460,138003139313814),(466,136904567087257),(471,855785096552431766),(475,828761848849604741),(503,141304359002176),(506,4021840617514677665836),(507,9445872501804441895072),(508,4095636594410358423596),(509,130857387729111),(510,5172623584951930333804486771073181),(511,572025876515348512),(512,247727118711201797),(514,562985691710201881),(515,224851335888900),(516,8560320698772861632646),(517,9335083925129450070164),(518,16617114677895795567237251366784270357),(530,4685909879623900176409),(537,1819489987478298665),(539,292758717542432797),(541,628947897159989211547749826710),(542,9408852893623184072861),(543,1153060608130424992),(544,103915996954781),(545,9445881518898898518175),(550,463918594066161671),(552,14610384306913283522592),(556,6789122479188066156560),(557,7084410015749225414812),(558,77078282130749906077515828),(567,1751935993403244575),(578,571992890025566240),(580,572025878663061551),(582,7932969247590541836447),(584,828750302635163782),(587,562979093835259945),(588,1130521714037350462),(590,105015642783903),(591,140200551833772),(597,15053106167432971141196),(598,5829873724570430832665),(599,74356022284786947610296468),(601,36573806527539157284364295),(602,968374535534575763),(603,3210012722241076428825),(604,563017027993190445),(608,9408978994412817670304),(610,32989308690452),(611,571983915489803958286568579094),(612,6789226065828122910854),(619,463922444504342535),(626,1351813),(631,51682885181459),(635,76170886956419861313822853),(636,125908712800453),(637,13758529669),(639,127558718603397),(645,819741999438700567),(653,15369183284),(654,8523224525002509590663),(657,846777897163571333),(659,14026965129),(662,9298199470570907009192),(666,9408947493957323702462),(667,292764215503224854),(669,224306412503116),(675,13503588686185123004494),(676,123322830375710794787176464),(678,85766269542453),(679,68727664648261),(682,37782953708079925550268453),(684,19647332212725034982252566),(685,2810232854804609451968964071187737441385906329),(686,8449626711986783191181),(688,4686036000755103023157),(689,136904701304985),(690,584376917884737610024945615016),(695,101167217836179),(698,38387453479846891496267846),(700,6641512461511245955101),(701,1761476),(705,67103315912816914783772817),(706,1035950524204638342),(708,135254360121503),(711,4685909879623765975069),(715,1121523316177797284),(716,69827377635407),(717,4686035998006323879967),(722,7563885733583007129735),(725,477902588161269455430951698565),(729,118211594346631),(733,9076811512392852275335),(736,8264852992934283845665),(743,562985691106394148),(744,13154623641),(746,9408979025202230313134),(754,122060220711062),(758,4021822604766240948252),(759,68725852823612),(761,28715308972093318854197292),(763,314465183056012789434441646124),(764,3837386691975785865248),(767,9076816020391130185906),(779,184665178854596613),(787,572024229798355023),(791,50033617788953),(814,1144037465621446861),(815,8214690355266556165292223898001429),(819,238713322386694149),(821,10537312390),(835,1148557009912398039),(838,1013418780964233361),(842,3837170492802037260324),(843,572024229395554336),(844,572008834085085206),(845,76775866388575340004491462),(848,4685909879624235933725),(849,3763487110844574400551),(851,1139547610292166844),(852,75264155684695099590377606),(856,56825896815999337094086801),(857,1605653),(859,138555177230565),(862,1121531562246545592),(869,257507245719818253582884552710),(871,4021840609816753848364),(873,860288146155643045),(874,139104932864148),(876,140204713124028),(890,136904567087273),(900,9298203974172413665476),(903,4686035980413802225696),(908,14094114949),(909,106115154485405),(917,14351859657960319279148),(919,554003234286264358),(936,562985690300915729),(948,14429905053),(949,14094147717),(951,1148557009912398008),(959,1148524020133961863),(960,9408663735840825090183),(961,846777897163571353),(964,309514329667076999896604573728),(968,9076667383459068944534),(978,3837386693622905561120),(979,140754602959008),(982,23204081787855600190437895772152417621635981508743),(984,4612140932571314167849),(985,436884902009708561),(986,140754468937876),(992,9482775003198496850098),(993,9482774999350541738150),(994,1108005919286091926),(995,47832446869511),(996,9445881518899636977883),(998,9482761497898582278336),(999,1153061708313116862),(1000,572025877991768095),(1004,1148557007093506231),(1007,69827377741871),(1017,213856219611140),(1019,216055242866692),(1021,1121500773102297238),(1023,4575283464424686755886),(1024,222652312633348),(1025,3318039),(1026,74356059178275094559817878),(1027,74355727132377067642077332),(1029,8560329705974398599375),(1030,3252489),(1031,3318025),(1032,3350793),(1033,14631444625),(1034,1918587496001439842308),(1035,14094540948),(1036,15503966423),(1038,11342594185),(1039,131406069620886),(1041,69825297129531),(1042,3252501),(1043,549710361891531115279700910121),(1044,1906761920934667505250779770560516),(1045,1040455223410835663),(1047,1153060608666992819),(1048,67103020796430335752716433),(1049,563017030140698653),(1051,3318043),(1053,3219749),(1054,3252517),(1056,1783495277937418316),(1058,3252519),(1059,9445602261634590695440),(1060,59927746158624),(1061,9371909846632638414880),(1062,216057927548972),(1063,14646976032994075500562),(1064,217707194990636),(1065,563003284902903825),(1066,222105241501740),(1067,224854020571180),(1070,563003286043754525),(1071,4624854909797813294788254985568404),(1072,6936696433976968110220),(1073,562985691710226461),(1074,562979092895604761),(1075,127008492937366),(1076,13154820243),(1078,463904850170945558),(1079,4686035998007800373303),(1080,562985691240636452),(1081,14429888645),(1082,1108003719927685279),(1083,828761849185288349),(1086,609136625549358428175966994566),(1088,3350847),(1089,14456672959355533238530143528209760260),(1090,127557309087877),(1092,311980234963780165804189007894),(1093,544994935452770372),(1094,3318085),(1096,3252551),(1097,3318087),(1099,222657145061452),(1101,217709342736460),(1102,3320801288470640820242),(1103,238706724847099912),(1104,1108009218089869462),(1105,8449613206687204286623),(1107,4686035980413466574877),(1109,3318097),(1111,69827377872990),(1112,136904298659964),(1113,1013411081765462164),(1114,139654017458350),(1115,292768063391260689),(1116,136904567292102),(1117,21103969144579846724001501168001212460),(1120,119989097514885949906165778),(1121,119861197504711),(1122,569517405582540486678446145689),(1123,4422080338314117699579800034803847),(1126,3984965149811403989012),(1129,6789226061979496546436),(1131,391848905400557599),(1134,3984965149812410720297),(1135,810733705035423879),(1137,4706083587042561680726951893991556),(1138,136904701509780),(1139,572025878663061566),(1140,1134992872366907445),(1144,8322490455),(1150,3837377663882857095204),(1155,74357276821027540949966995),(1156,1040457422702567571),(1159,2029380564179484909574),(1166,572024230267854903),(1169,136904097587398),(1179,572010482681241625),(1180,572010485298765855),(1190,1044961022262829264),(1191,572010484358963225),(1192,4685968426419525967894),(1194,1148554809277931665),(1196,9298280511169976664088),(1197,7637672709877845336197),(1198,55616491349509744580001820),(1199,1040457422433755271),(1200,1040449725516660871),(1201,30830818381368988665061396),(1202,968375087236694163),(1204,1116976830227611700),(1205,15369216147),(1247,292766964819165215),(1248,292766964819157021),(1249,9076653869361651949718),(1250,6936804533563372576901),(1251,69827377741886),(1253,6383316631413488566420),(1254,16711925975),(1255,10268852361),(1257,436896997308620825),(1258,869298094323679385),(1259,140202162667727),(1260,572025878662799391),(1261,38388006895683748076167193),(1263,572010485164269593),(1264,837770147548946567),(1265,18135842856281024290144260),(1267,572008833413799958),(1268,1013432525530955935),(1269,1819489987679600669),(1270,51682885394454),(1273,2056340),(1274,1139547610292166804),(1275,34088551882774),(1276,391847256133115935),(1277,828762947287457928),(1279,69827377725500),(1280,56826191963905616159858828),(1281,2576175533086661015109635490103326),(1282,87421443301508),(1283,123709488226454),(1285,14094344325),(1286,562979093835128857),(1287,752167665137393734),(1288,140204713124076),(1289,9224371956382669381766),(1290,562985690569449504),(1291,495453140528439366),(1292,140204712665276),(1293,14094344345),(1295,1157565308677881920),(1297,828750302903738504),(1298,1153061709319946462),(1300,16711999672),(1302,127008023027895),(1303,140204713124072),(1304,51683154124822),(1305,9408668240539762811030),(1307,9408668240540568117398),(1308,1139537714687090857),(1309,127008962699430),(1310,77077802650515278864507046),(1311,127008023134358),(1312,572017632124526614),(1313,118210855846020),(1314,1720525),(1315,1044962122311065735),(1316,122060220391559),(1317,4686036000755103023164),(1318,55616233081574212350754844),(1319,725165861937610782),(1320,84122639171612),(1321,106115355779241),(1322,30240126828564),(1323,140202833797270),(1324,88859811125191751070040070),(1325,10268876852),(1326,3320765255823988736044),(1328,7932928714643804070023),(1329,140754199961781),(1331,103366442524819),(1332,9187491959239500570760),(1335,1761428),(1337,29139474259987),(1338,18135842856281025699545094),(1339,68915560935102388437680265),(1340,5756068751473229094943),(1341,8486529181490973843486),(1342,125908041408665),(1343,9445746396065931976861),(1344,127557107761288),(1345,4611978786491718688793),(1346,15053115177380602298444),(1347,572025875844210733),(1348,13758603411),(1350,100617327526020),(1351,1139511323186667673),(1352,1135012671898640540),(1354,3984965149814423953453),(1355,77380586976267454355152916),(1356,562980193548083220),(1357,69825095983126),(1358,9334867740801054703756),(1359,140204444229816),(1360,2576175533993503016831289418793004),(1365,136904701288617),(1366,118207768879236),(1367,7932928714644005372054),(1368,824242854582861956),(1369,100615582834820),(1370,563017030140600349),(1371,12147925126),(1372,314470321470447071964445335577),(1373,13825908893),(1374,135254830145686),(1375,69827377619015),(1377,10268876934),(1378,702630267856863257),(1379,716156463458975889),(1380,571992890495352870),(1381,828750302903738501),(1382,463906499438460975),(1384,1153058410314768537),(1385,1153058410314539060),(1386,14161658060),(1387,3837138962656239230993),(1389,711652310518341665),(1390,9408969982265693298838),(1391,4095636601008770613294),(1392,743151116342337574),(1393,436866207963070484),(1394,1044961022799282309),(1395,14698324121),(1396,571992889958408224),(1397,968375085693083783),(1398,9298203974172413624516),(1399,4686036001857030864941),(1400,139100905971886),(1401,31133160660864922755940356),(1402,32989040255012),(1404,1121496924677243028),(1405,10267901980),(1406,1139538264443338957),(1407,34088551882790),(1408,463926291520200745),(1409,3837377660034230853670),(1411,571992890495377446),(1412,31133418928798801221378073),(1413,563017030140936269),(1415,1121531562716225717),(1416,4685909891719534927897),(1417,391830761847857160),(1418,140754200363239),(1419,1148554809681158351),(1420,9445602261633114284177),(1421,218254266122244),(1423,549700692219197856098387468438),(1425,38387896237737305700835372),(1426,83015275585556),(1427,2089231806845254059076751081005060),(1428,423386198426509337),(1429,846777897297813668),(1430,15504023716),(1431,1148541613997547677),(1432,4685972942113311342617),(1435,106115557138606),(1436,9482747975546707083364),(1437,141304358969468),(1438,141303955308668),(1440,63777921358654241313570964),(1441,828761849185280148),(1442,5030513005693466192156705556693137),(1444,864776896871931929),(1445,69825297104947),(1446,477901982812807839588769955976),(1447,563003286043729945),(1449,477902286077393007963029151904),(1450,292766964148076561),(1451,927853684095951003),(1452,81915763957782),(1453,77380661434359820144066734),(1454,1139537711398584407),(1455,436884902009765913),(1456,140202699579596),(1457,30240126844950),(1458,14631452878),(1459,9408965508355497320607),(1460,238708374114467845),(1462,1044962121572868232),(1463,68725651243059),(1464,563000534983155732),(1465,98410317651988),(1466,7084252354570109820981),(1467,2068961776641626276041733942878212),(1468,13826097300),(1469,67626274054214),(1470,136904298733751),(1471,1121531562716209305),(1472,1126035161940942995),(1474,100615985537171),(1476,136901614051380),(1477,10268876828),(1478,562985691106377760),(1480,562985690770677785),(1481,828750303037956231),(1482,9445881518899636953303),(1483,391835709717291015),(1485,140202431144134),(1487,8412526004925089783828),(1488,1121523316177813670),(1489,6936754982421794029713),(1490,101553347939368098071150657),(1492,1108009218089869510),(1493,118210789040275),(1494,118209782145156),(1496,106115557081245),(1497,8412562077158187901096),(1498,9076694401758298259591),(1499,139654017376430),(1500,38387490413869084560539692),(1504,1148541615004664012),(1505,69521019982603231002017926),(1506,828754151395762311),(1508,572025877991710751),(1511,609136323133165828765366542398),(1513,563017030878896181),(1514,828750302635278469),(1515,136904701681848),(1516,1747456585514975276),(1518,71937838568131166416920721),(1520,75564874335441879278280861),(1521,9408708773487305965734),(1524,9076843046387410083975),(1525,6789226065828122869892),(1529,118210654806169),(1530,9445872500153832145056),(1531,1013430327111630998),(1532,125352446599209),(1535,572010484829003831),(1541,9076622342514455814294),(1544,8523251547150365376687),(1545,8523251547150365401238),(1546,1044962121102721159),(1547,79169199677481),(1548,67102172214685994126139542),(1549,77378373727311667563593878),(1550,9408668240540769550486),(1552,544992186539229222),(1553,1148524020133961878),(1554,8781650092015765151889),(1558,6494006103054195196039),(1559,292763115857379348),(1561,139101174472878),(1562,140202833862860),(1563,9445881518900173586611),(1565,1153060608466002139),(1566,69827377872958),(1567,572025877991792671),(1568,77380661402821421431185430),(1569,1148518522441425049),(1570,126455112474729),(1571,125355601207437),(1572,140754200363223),(1574,563003286043746333),(1575,140754603188397),(1576,1153060609606844620),(1578,8523422683936004055175),(1580,32989040254996),(1582,571992890830749727),(1585,571992890360979485),(1586,2109620692289712716710386317246500),(1587,232759023551496071958751133700),(1588,819702965299748895),(1589,454896551404675113),(1590,824242854582960260),(1591,828761849185247365),(1594,64987068543702455215636612),(1597,4685864843627626668057),(1599,292764215905869853),(1602,342311506240749574),(1604,140204444491960),(1605,4612172464368527310884),(1617,828761847977156741),(1618,9408654724793481027741),(1619,9445881522748464226476),(1623,1744440747103489872843257378029572),(1624,1139547610023387289),(1628,968380035039142047),(1631,139104932864184),(1632,74355727132375417971966087),(1633,572025878662602781),(1635,1148540514956067020),(1636,391851654649405465),(1639,1148557007630377119),(1640,1139516820879220884),(1641,7010591510958125006983),(1643,6789217058628868120709),(1644,14094344349),(1645,14429888669),(1646,99515802730630),(1648,1004420928229703839),(1649,122609976574111),(1650,1823973793681547270),(1653,7674638256169058181253),(1655,1148557008100139191),(1659,828749752879423623),(1660,69825297080351),(1661,828750302635262087),(1664,68915560935102388437680260),(1667,279253416822431769),(1670,5111781306086673683860640257933472),(1671,5172492351217105772658322333474966),(1672,38083524784860919274766366),(1676,7084261362870419718199),(1677,1121526065091354820),(1678,824246153117843588),(1679,100615985488004),(1680,968387732626989206),(1683,69827176046639),(1685,864795044183654568),(1687,614076294861681134167680811156),(1688,135254360244374),(1689,9187519006128649724039),(1690,1121500773102297223),(1693,609136019573626447386241253544),(1695,1121527164602982497),(1698,139104932913345),(1699,2361444477154332344336),(1701,405368501919383568),(1703,1876178),(1704,828761849185239188),(1705,1035925232349929606),(1706,8449437547608159789189),(1707,1761301),(1708,563003285842878496),(1709,391858252256043033),(1710,122060220588185),(1713,9224493560170953719986),(1714,1720453),(1719,486445941273698372),(1720,436884899660742676),(1721,68725651284027),(1727,1286277),(1728,1148545463832297679),(1729,123709488226464),(1730,1071984270166999255),(1731,614076294640315697284754096276),(1734,15369650324),(1736,1876116),(1740,129757943210148),(1741,1761413),(1742,1108003719927685270),(1745,571987392802840601),(1746,17181909223),(1749,572025878461554743),(1750,140754200355045),(1753,130307430326444),(1755,9187519004480523124904),(1756,1108003719927357575),(1757,81917643235378),(1758,292763116192899092),(1760,1761485),(1761,14094147737),(1762,14429692057),(1763,1044953324808372359),(1764,118211392823431),(1768,123709487833223),(1769,123709957972128),(1770,571992890830741529),(1772,1876183),(1774,1286291),(1775,15503909014),(1778,123708950970527),(1780,571992890830938160),(1781,1148541614736162970),(1784,1153060608197476558),(1787,571992890495377430),(1788,136904701313193),(1789,127008022667411),(1790,9187519006129790566568),(1791,270246217769000985),(1793,1044962121103302792),(1794,436884902144081949),(1797,17114521807),(1798,14429888665),(1799,1108007568822427798),(1802,15369183379),(1804,828762947488784519),(1805,7932955736241568268438),(1807,9408708772936409096342),(1809,70126220505421030774784055),(1812,136904768413849),(1815,454893802491289620),(1816,828755250907390102),(1817,30829748465705265861550086),(1819,9408663734191356371094),(1821,562985691710398496),(1822,114362498031749),(1823,423386197419933718),(1824,8301958157414907936913),(1827,8523251547150365376678),(1828,38386715538020300621275180),(1829,71335183677961894102401192),(1831,727940178971584252433408524294),(1832,423386197420032007),(1833,711647912471830561),(1834,99516138307731),(1836,15101280465),(1839,238707824627228694),(1840,572025878662783005),(1841,563017029805056045),(1842,454892702778236933),(1844,14905541204448148529184),(1845,563000534513369133),(1846,391858251249369095),(1848,4685909891719199383574),(1849,572004985794191385),(1852,562985691710218269),(1855,6641530511650326749316),(1857,9408879922918536241297),(1858,15369691284),(1860,950360688592978068),(1864,139105000063037),(1867,572025879535558743),(1873,1067480668794552456),(1876,136904701305001),(1878,16845930644),(1881,140752589545632),(1883,4685909894469454929945),(1886,544996034964398118),(1888,544994935452770340),(1890,4464575992129231691817),(1893,463926290647785513),(1894,178128199131145),(1896,3837386660635610390535),(1901,47833453633555),(1903,391843405828882440),(1904,2804215865172004241414),(1906,47832447107091),(1908,8301904129062719258757),(1909,7121267464103569645718),(1912,1144031963700273247),(1914,9408965504507206557855),(1915,69824827285535),(1919,711622073613213728),(1922,869295893689606294),(1923,127008694296791),(1925,572017631654305817),(1927,3763487110841554223108),(1928,38386900045993434027507756),(1929,123709689569425),(1932,391848903789715464),(1933,53332622811168),(1935,1035946122063691804),(1937,127556637491333),(1938,30829305680793252013326340),(1939,8486529194685113376822),(1943,572010483352567839),(1945,10847144930335655264275),(1948,17531416839961858464342022),(1950,563003286044024861),(1953,122060220588179),(1954,454892702778335252),(1958,3542193746400837730332),(1959,247606143699950350403966746630),(1961,869294244623491205),(1962,9371756706103030153236),(1963,864795044384989340),(1966,1783478785128718412),(1967,68009198620786994177089686),(1968,9408668240540165546134),(1969,9408965508355497320620),(1970,1253509),(1971,13960265861),(1972,100617462030469),(1973,391847256133115929),(1974,572004986935042073),(1977,828750302635253896),(1978,463904850171043881),(1982,4464575966839121977352),(1984,1013416031379726469),(1985,828750302635163781),(1987,69827377856604),(1989,51682885427219),(1990,1148557008704118973),(1991,828750302635278483),(1992,968375085223272584),(1993,4685909879623900332063),(1995,572008833883758630),(1997,38387232159450402621153321),(2002,436884902143983641),(2003,1112492474403037348),(2004,69827377856572),(2005,2576175538225075449395465706487852),(2006,9334836215053907296401),(2008,63475357754257671850197139),(2009,454896551270432809),(2010,2089231806845364757556692634509333),(2011,17531453733450004876681220),(2014,68723436593188),(2018,10537287814),(2019,1842020078028251140),(2020,68726724976693),(2021,9076653868811761819798),(2022,4612122903329531928601),(2024,391843405828792327),(2025,30829748429675369062522886),(2026,1819524072808636460),(2029,436896996973273119),(2030,240189082819664412155060797484),(2032,468430992672546863),(2035,19647332235249081842548777),(2036,436884902143926289),(2037,4706083583113257596556229586518148),(2038,391835709247488007),(2041,391848903789715476),(2043,123616465476733266517180420),(2044,5172583969358076896419974768468118),(2045,440756830163169145189180882972),(2046,906210194384828244073138995238),(2047,441403896880578610),(2049,572025877991931983),(2051,8523220018653901873302),(2052,563017030409134125),(2059,55617340012335922936791142),(2060,3726535066004918345748),(2062,67704494910301063121977368),(2064,9408708772937214402710),(2066,106115691372716),(2068,9408663735840623763606),(2069,1783457341564592145),(2073,59847953106111429574983815),(2077,846764701413154949),(2078,7121267459154894831764),(2079,1783461190794838047),(2083,1035923583082487951),(2088,238715522013962260),(2091,98530332310453589293457414),(2092,571987392802971689),(2096,54709649410832983379918876),(2097,1819489987813892140),(2101,88521356869660),(2105,131406270963909),(2108,572024227247915055),(2109,391843406298685460),(2112,53199193144132843315757192),(2114,9445602263833748250784),(2116,563009333223759925),(2117,67623992074276),(2118,1819489987679658030),(2119,5756032705080064180249),(2120,468430992873914404),(2121,631424986385772028161695146137),(2122,626473226154690395735344709777),(2124,725163654659670032),(2125,562985691710447648),(2126,77076068480927015890034836),(2127,5608458752490387791896),(2129,391842306719981593),(2130,92368640942129),(2132,391830211957825556),(2133,1031427681043259561),(2135,1153060609606459566),(2136,99516339626118),(2137,6678405983748827086872),(2138,454899300049502253),(2141,1013422629388877957),(2144,8523251547150365376681),(2147,4685909891719199383577),(2149,9445602261084029583517),(2150,8301863596116719902868),(2154,9076667382909313130665),(2161,62870046294216368882516103),(2164,9408965512752537133215),(2166,140204444549345),(2167,136901546721376),(2168,31435797993673398306627605),(2170,8560325195776425787526),(2171,10268852358),(2172,27204041026120535947534340),(2173,123705863905308),(2174,5172633493308243056721180897829014),(2176,1112516666678870180),(2179,3837386691973973352455),(2181,292763114783580168),(2186,722987208486467894123423760388),(2188,8523224525001905701000),(2191,1153060609606402205),(2193,2068961777548874065597864459100166),(2194,9445881522749001294014),(2195,436871705521209361),(2196,436871705521192977),(2197,3209981195944173215769),(2200,140754200477925),(2202,125355600846953),(2209,9334921801040758481065),(2211,8264843959344669401113),(2212,810742502202318983),(2213,314473646016437503046470606892),(2214,140754198904856),(2216,1794244),(2217,463901001746030614),(2219,515041091128496350622567727240),(2221,436900846203306001),(2222,9187302795410767290504),(2223,1153060609606852813),(2224,950363987329343654),(2228,140752589160607),(2229,27203708975707367282163756),(2233,139100570427549),(2234,423386198426705951),(2235,139104932913377),(2237,292749920375586836),(2238,67103463518288104782012566),(2239,702645111263600673),(2243,9445746397715132317841),(2249,1022421581367271574),(2250,127006948868228),(2252,9371981942711529709673),(2255,126459139006569),(2256,140754200043703),(2262,1139547611433074913),(2263,391830761445163027),(2264,6567757048903082606739),(2269,1153060608130375884),(2270,9335097462319832531112),(2272,7084369465202650300469),(2273,3763563672035219521540),(2274,1013431975841890449),(2283,723016526376655785801453731844),(2290,14905541203348301398060),(2292,3800421130838347161625),(2293,1876187),(2303,14905261975772418277405),(2306,87971601784980)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2728043 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa1408d8ddf135d 0x18ac5a5839d073e 0x3b40df89b908fe 0x20c4ab80cf122e) (w 0x2ec13489470412 0x3344b38087133a 0x1e4426189d48107 0x259c1b481510eca)) (q (w 0x189442e89b6810f 0x26d404389930002 0x21e11b893103f2 0xee139803b0329) (w 0x18944db871b1589 0x245c01d89930002 0xeec533403b936a 0x3367b489668177))) (q (q (w 0x24c2067c08312ee 0x44db89db0e36 0x1dfc4c98ef11372 0x259c1b483bb14c2) (w 0x3b4067800e81db 0x26740e88087122e 0x51c4da808312ee 0x1d7c308884a819f)) (q (w 0x43544db89310eca 0x33c05d844b0892 0x26740fc896703a2 0x205205dc08312ee) (w 0x17403085b1169e 0x2c4c4db85d915c6 0x640008625024e 0x245c01d80bb12ae)))) (q (q (q (w 0x51c4da8967010e 0x7e44ce808312ee 0x10bc3088b6e810f 0x3b144d740bb941a) (w 0x32147428ddf134e 0x47409180e51326 0x44a4429811b024e 0x24c411d88ff224e)) (q (w 0x255c0fc89b70176 0x9ea067c147136a 0x3b64ab81f90476 0x13341be835b0639) (w 0x28641b984111f1a 0x2e7a0dfc4b107de 0x18ac78d87051bb2 0x414446581bf1372))) (q (q (w 0x47409180610fe6 0x24c4125817302f2 0x44c98d5701da 0x20c4bb80cf0f1e) (w 0x255c1b981f903a2 0x51c4da8917010e 0x15044a640cf933a 0x30cc50c869b116a)) (q (w 0x144c1fd8a3b0542 0x1a3c4da80011326 0x274c4c940ed8ec6 0x3b429685010a26) (w 0x33c36e9135188a 0x26740418977122e 0x21c0a389b506e6 0x1ccc6dd8d90819f))))) (q (q (q (q (w 0x18443d8879d134e 0x2a32076c9b7085e 0x377c0b788c50b66 0x44c981510b6a) (w 0x8dc1e2893101da 0x51c4da8957019e 0x21c4ce808312ee 0x189410a89b6819f)) (q (w 0x3b64ce89930002 0x5bc08ec5b3001d 0x3b40a885b51f22 0x8dc04288ff1262) (w 0x3b61e189b50482 0x352c6ec856d0685 0x19bc78d86730c12 0x2af42f486190a02))) (q (q (w 0x1d940a389b51bbe 0x2c942da808312ee 0x6ac077824b016e 0x2de4ce891703f2) (w 0x2eac18b81a11185 0x24c415f8101096a 0x25dc2da85b3016e 0x33c07681d10106)) (q (w 0x51c0418977010e 0xe45848f0e810f 0xe63398f1b0ad2 0x5dc00985dd09de) (w 0x189409389b71ab2 0x245c04389930002 0x26d40fc80cf01da 0x26740418977028e)))) (q (q (q (w 0x356401c89d2810f 0x81400981770c4a 0x35fc5d6831a8073 0x5542da89d70a86) (w 0x5cc07480391326 0x26dc05d8931040a 0x2dc08d8d0e816f 0xf0c86587e9092a)) (q (w 0x24c4043808312ee 0x51c4ce89b70176 0x2af40aa8b60819f 0x269c3458aee81db) (w 0x33e43038dd91772 0x26e43378f1b115e 0x3b44d78c450c32 0x264c3b28ddf157a))) (q (q (w 0x26dc102811b024e 0x253c2b6854881db 0x229431588af13be 0x1743fb84071372) (w 0x5dc00980b701d2 0x255c076837502e6 0x25dc05d8931019e 0x26744db82050106)) (q (w 0x33ba02ec147136a 0x3a05bc7d9198e 0x35943308691120e 0x2af46ce8dd914de) (w 0x2dc0b9811b1bbe 0x355c2da8dc10b66 0x17400089930eca 0x26740418977040a)))))) (q (q (q (q (q (w 0x1760a389b503a2 0xdc46fd85bd1189 0x2bac7188bd5001e 0x2b2c55940b782a2) (w 0x267466189311e0a 0x2dc4c98001136e 0x1322067c9b5078a 0x2faa076c3c5029a)) (q (w 0x3b4810837102de 0x245c1e280cf1372 0x20c4bb814700ba 0x2cdc4ea405d810e) (w 0x264c00087e91836 0xda41dd89b503b2 0x294c68640cf9846 0x255c86a848b2286))) (q (q (w 0x264c00c8765032a 0x3432076c3bb133a 0xe2c291908505ea 0x43f48c1b166e) (w 0x33c48b803b01da 0x26741dd83691846 0x184453c403b936a 0x55c6688993136e)) (q (w 0x33e38d89310206 0x43128b4f136d 0x264c0af81d481db 0x24c448b80cf01da) (w 0x25dc0a389b50e36 0x3d4c00740cf8106 0xec067814d0286 0x51c043805d12ce)))) (q (q (q (w 0xee4ce808312ee 0x17670c8ac32079 0x1622043c22b0292 0x2ec449840cf8eca) (w 0x188c60d84df169e 0x44db89b90fd2 0x3a076c9b5133a 0x3940899129068e)) (q (w 0x196c2a184ed0b92 0xd3c05a41238ca6 0x7dc87e87211762 0x24c40918b671832) (w 0x1d243a783710176 0x1d7c6118a3712ce 0x264c00089b701da 0x26744da8917019e))) (q (q (w 0x21c4ab8493075e 0x46678992816b 0x259c1ad8a0d136e 0x47a091cc23146e) (w 0x32e44c980010c46 0x26e444f811f92ce 0x8bc47f80630246 0x12c44ab80b520d6)) (q (w 0x26744da8087122e 0x48e0678992816b 0x25dc73089b70002 0x47c4a384b120d6) (w 0x41ac4bb89b51372 0x23c208fc9470962 0x5ec1be8993085e 0x28dc4b3835b01de))))) (q (q (q (q (w 0x12c4835811f1846 0x47e4da8977128e 0x2ec40aac0bb1261 0x3d844db834b1a1a) (w 0x5ee190899d0982 0x136c271844f0fd1 0x264c3b288050696 0x3b6190817b01da)) (q (w 0x270c59b8b531f4d 0xc8408f80ed12ce 0x124c4ce83af016a 0x25dc4a38087122e) (w 0x3b61b48c6e816b 0x2cdc2698c472101 0x45c0d18523071e 0x449c47f884700ee))) (q (q (w 0x245c1b480ed12ae 0x2ec42699080823f 0x2c6403b808f038e 0x14ec7ae915a82f7) (w 0x3a402c84071636 0x214c6ac817302ee 0x44c0bd88ff0436 0x47c4b380bb1262)) (q (w 0x26dc00889170926 0xde202cc9b50002 0x23fc05d896701da 0x1640fc906b045e) (w 0x264c0078001136e 0x46c0ae815902a6 0x12c40438917016a 0x251c4ce8977136a)))) (q (q (q (w 0x3bc89488fe80b3 0x21e258906b045e 0x25dc01d8123128d 0x2d5c0f740b58106) (w 0x237208fc0a70b4a 0x44d433781af0f2e 0x2c6c6c68f5d134e 0x32c5b48ee101ca)) (q (w 0x449c03188532252 0xcc08f88ff0436 0x26dc05d893112ae 0x21c24982bf0002) (w 0x251c5c283c312ae 0x259c4db80bb1262 0x2d44da89170002 0xec02c83c50776))) (q (q (w 0x51c4ce808312ee 0x1dc0478b4c8247 0x449c00788ff2076 0x5ee5c2811b02b2) (w 0xca40fb87cb0cb9 0x6562678bb1064e 0x44a4007811f11fd 0x3a0d0c0e50226)) (q (w 0x73c04b809913c2 0x150c0ca8be10342 0x1d1c3a785b70772 0x124c0bd81230e82) (w 0x17341e18957010e 0x26dc05d8931170a 0x26d448b800112ce 0x1641e283bb016a))))))) (q (q (q (q (q (q (w 0x51c4ce808312ee 0x26a04cc03b128e 0x196c3f484e105f2 0x14f400780b103ee) (w 0x1dec2d785fa8137 0x7dc29d86190c0e 0x449c42980b31f8e 0x25447f82e50436)) (q (w 0x67404d80112076 0x267400089b70322 0x7ba04dc567136a 0x30b2058c1f30b1a) (w 0x144403590330692 0x44c894800f11fe 0x267404d81cf01ca 0x4487c409b8162))) (q (q (w 0x1e7400791270c0e 0x1de414f88ff1616 0x15fc4dc832f018a 0x7dc30c865b0b16) (w 0x10445d884cb0166 0x24c41e189570386 0xeec4b389b70176 0x159c1e289170002)) (q (w 0x124c04d84930162 0x2e141e18957010e 0x259c4db80bb1262 0xeec4da89170002) (w 0x23fa04dc99d078a 0x564893800f12b6 0x2e1404c809b0236 0x44db80bb1262)))) (q (q (q (w 0x255c48b8087016a 0xeec1e183c512ce 0x267401d894700b2 0x20c4bb8147136a) (w 0x1fcc2a98bd88077 0x3d548288fa904b2 0x3bc21788651fda 0x4094608405992ce)) (q (w 0x148c5a186fb166e 0xeec1b481170346 0x14044dc8edb00b2 0x1dc71e853306ee) (w 0xb9c4db85a9048e 0x24c427a80110556 0x304c5e140119afe 0x251c08d8a0b0926))) (q (q (w 0x227c052817712ce 0x259a043c20d0012 0x18c44f80870776 0x35fc498801111fe) (w 0x1644dc40118556 0xd8412b823306ee 0x428c5068865128e 0x1eb202cc967136e)) (q (w 0x1d2c6e985650e16 0x150c72c87410e9e 0x21e8f584f31a9e 0x120c2a78f11138d) (w 0x213414888791602 0x40ac19d8335108a 0x44d412c8fbd057a 0x23fc0318087134e))))) (q (q (q (q (w 0x3c0198159023e 0x7442498b851bca 0x259c2e682ab0962 0x8fc1bb89b90ef2) (w 0xb9c4db80591262 0x13a458d408792ee 0x2ee44d384d71602 0x125c6a783f910a2)) (q (w 0x27b43ef85ad157e 0x33e427785d90bba 0x49c31b862f1e16 0xddc4dc8087128e) (w 0x259c02c8931047e 0x1664bb82e7136e 0x2cdc3208bb3034d 0x13414f81f703de))) (q (q (w 0x124c1198159075e 0x340407290a9128e 0xda41dd82ab0d26 0x21e007871b1262) (w 0x14e02980470a55 0xebc02280510a55 0x47ac2798e5900a6 0x3c04389a704e6)) (q (w 0x16415583bb0ade 0x464da89770022 0x376470d8a0f134d 0x26e44d789c708c2) (w 0x295c51f86190a02 0xdc40ab8f431756 0x219202cc5b5136e 0x259c4db89a704b2)))) (q (q (q (w 0x21e6bf893110e6 0x3c04391eb16c9 0x16d41a685b300b2 0x264c3b282e7136a) (w 0x271a008c9770022 0x3d0c1d9861908c2 0x31d428a800f06e2 0x4d43b28bad1372)) (q (w 0x1661e182e7136e 0x12544a387d11371 0x21e4db84610926 0x16e404cc0d90b89) (w 0x2c44f481f28137 0x16e452282330136 0x40472f89308137 0x16e472a80e312ce))) (q (q (w 0x26c4a381270132 0xa6400783710b72 0x264c04383c3075e 0x475a04cc2e700b2) (w 0x4c6728869107e 0x7ec85489670966 0x1a2c6ee89312146 0x36344d789a7233e)) (q (w 0xdc407080d72182 0x1644c980870786 0x255c04c811b05ce 0x1bfc12f8af28137) (w 0x424431784ef0bba 0x18dc36e89af1116 0x269c4718c5509ce 0x259c6a785c31372)))))) (q (q (q (q (q (w 0x46c4db871b087a 0x21c14c91610132 0xf0c17380591326 0x2948548930814b) (w 0xa648b085c501ca 0xf0c04d800f103a 0xb9c02c8993010e 0x347c4a3405992ae)) (q (w 0x1664ab809900b2 0x147c106868d11fd 0x13946f281732232 0x35fc27a893101de) (w 0x46c0ae80ed12ce 0x8cc03e80090786 0x22ec8018a5c810f 0x182c309873906be))) (q (q (w 0x1a2c4ff837d15de 0x26e44d3919f0ef2 0xddc0e080ef085e 0xb9c4db80ed12ce) (w 0x124c1e191930466 0xa6c4d78f5f1262 0x123204cc0871dd6 0x264c3b2864704aa)) (q (w 0x21e1e180870132 0xdbc52984e50599 0x308413f85ab0762 0x1d9403e83c30a02) (w 0x150c32181b68133 0x1d9403e8ba92176 0x29637b84f68137 0x269c4d780990135)))) (q (q (q (w 0x26617383c3014a 0x26e1e186f10185 0x259c6bf90a31261 0x26c04c899301da) (w 0x16403e8087128e 0x26d400889570786 0x3e04558401192ee 0x9141e28e1900ba)) (q (w 0x164008891680b3 0x51c04189770076 0x143432185908023 0x11c02283ae80b3) (w 0x2eac45088c280bb 0x40f2041c76502ae 0xe02043c14301fa 0x10b47d4809985e2))) (q (q (w 0x5f4272800e8137 0x6b45858aa0814b 0x1de44ff8431083a 0x8400740b18c22) (w 0x2d6000898c8043 0x4242061c001131d 0x3eaa06ccec11d9a 0x21e424140e38c1a)) (q (w 0xe242e540ed909a 0x44e5eb8b2d09e6 0x47e574908d1cd1 0x48e373868f09fd) (w 0x2e0400791951a65 0x6ec3df87550246 0x36b43f686e70d1e 0x392a091c4b10cca))))) (q (q (q (q (w 0x13fc00741358e22 0xb7c72587a11702 0xc0c2da880b0e5a 0x1b9c15286f51892) (w 0x264a0bdc7550d1e 0x646152812316ba 0x38a40c8868702f5 0x48c373868f0376)) (q (w 0x16f46b1412392ee 0x1a3c18181db06e2 0x194c8be417b8dce 0x48e09189868323) (w 0x48c4bb83c717ad 0xc0401582768247 0xae1528d1b0b2e 0xcac5db82df0269))) (q (q (w 0x14642ef85430f82 0x2f5c1d383ab1742 0x1b9c34787551b5a 0x13f45eb82ff054a) (w 0x1b9c3478755175a 0x1b9c6c241958056 0x1efc5db419d8d1e 0x392c0bd82df0732)) (q (w 0xa94373868f0d5a 0xb7c5db417b9b5a 0x1f8487681350d36 0x207c0bd855f133a) (w 0xac0ca819d1b5a 0xa94373868f0eaa 0x2f4a015c9770246 0x3a8c57641358e66)))) (q (q (q (w 0x9dc01186e70d1e 0x165c1528d1b0602 0x2d743f0898c82f7 0x654279817a832b) (w 0xa943738e291b5a 0x1bd44bb81230056 0x3aa44bb402b92ee 0x233407281648247)) (q (w 0x215a0b2c2591916 0x4d41be417b884e 0x17140728380833b 0x3c6bf81e08343) (w 0x6843a585b9148e 0x108c3768563122e 0x23f20d0cb7d130e 0x3444a341a784b2))) (q (q (w 0x9640d041ad91fe 0x259c4ab9177136e 0xf0451441a1934e 0x48c01581a1035f) (w 0x129460841a192ee 0x6ee0088986836f 0x16d46cd8bad147d 0x3c3a58a46837f)) (q (w 0xe040728ddd0b8a 0x255c12c910b1262 0x12fa0e0c9870846 0x108c10e81a7056a) (w 0x255c4c381c10387 0x442c6bf89308383 0x255c37681c10386 0x1d44c389b7133a)))))))) (q (q (q (q (q (q (q (w 0xf1c48b81bf1326 0x6bc4b38a29079a 0x25dc091802b134e 0x644b3402b8342) (w 0x48e3a58a3e80eb 0x686040822922b9 0x24920d7c441039d 0x22d429841bf9e7a)) (q (w 0x2e843548329008e 0x706347802b072a 0x3a0e1c14707c5 0xf8a0e3c07700d6) (w 0x7567b285cb022e 0x37e20ecc61b1461 0x13ec2a141e187ba 0x3c9401b817683df))) (q (q (w 0x4b47b584690742 0x3c4074835d043a 0x1ad401582ab130e 0x8261618542806f) (w 0x35c2106c42318b1 0x261c015812d006e 0x8be5558966806f 0x8ba119c4632135)) (q (w 0xde332803b006e 0x14c201dcf3301e9 0x8be297835920e6 0x200211dc3e1122d) (w 0x42d483181390036 0xe84772837b06fa 0x28a211fc35d15fe 0x18643de423b8476)))) (q (q (q (w 0xd64389846d0bc6 0x91e01587550a26 0x245c4ce83df0d79 0x11b44c3424b8eaa) (w 0x251a12ac02b1372 0x8b434142698c9a 0x261c2358269128e 0x9544ce802b0fb6)) (q (w 0x3f9a12ac24b122e 0x43ec5fa426986ba 0xfdc7d984110842 0xdea139c9a706ba) (w 0x96413982390a9a 0x36b41ae8957134e 0xac3aa87e115a6 0x9a6211826884e7))) (q (q (w 0x267413989b70056 0x255c11d891704aa 0xf6451442558476 0x261c48b825512ce) (w 0xb1c00e424b8496 0x7612c835d0d2a 0x1d543768b7f0ab5 0x95658b84f30d1e)) (q (w 0x3482139c109062d 0x51c4c3427b8296 0xa562db85c48523 0x305214fc50f1d05) (w 0x9441bd42a197d2 0x259c1ae8423165a 0xa44015875516fe 0x31ac4d386e7122e))))) (q (q (q (q (w 0x108c11d89570056 0xa4451483d912ce 0x48c6db42b5922e 0x269a091c02b072a) (w 0x8ec01583951bfa 0x8ec5178254857b 0x2ce46d242558dce 0x1ebc15a82bd04aa)) (q (w 0x1c8c85783e284ab 0x34fc3c287d50ede 0x954489891b0dce 0x92c11d802b072a) (w 0x95615a82910962 0x161c2a18afd0fd9 0x1a3c69f8dad0382 0x12c412586650476))) (q (q (w 0x9544d386ed0522 0x13cc8de8aec8383 0x8ec3aa8b7f0a7e 0x1b9c34781c1122e) (w 0x1f5451241c1934e 0x1d1c11a909484ab 0x370c0848c170822 0x2bec4988f931e5e)) (q (w 0x92c4ab825900aa 0x1f544dc86930476 0xac1ae82911b4a 0x1bb448b8b7f12ce) (w 0xad44db81c10eaa 0x2ac25481f48383 0x329422086b08477 0x3fc0cd823b0497)))) (q (q (q (w 0x67c77a824a8477 0x3964442419f8f16 0xd6438988ae8497 0x3c28b8531008e) (w 0x282c30c867702fa 0x11b485284bc8523 0x14c42d48201130e 0xb8c3968359008e)) (q (w 0xad628b800d034a 0x134298867d03e1 0x145c02780470546 0x1de448e8986809b) (w 0x1340f8c3590e26 0x17143028115056a 0x145c2a1869b0e8a 0x2aac1488a45072a))) (q (q (w 0x45dc4db90ed1372 0x36943aa877307a6 0xac0e089670dda 0x1364b38a0b002e) (w 0x14c400b804703e1 0x282c026859d0a1e 0x26dc3aa877307a6 0x1bb487689b922ee)) (q (w 0x239200bc9670056 0x1bb43aa82a119ba 0x16dc72c85b90e96 0x261a00bc967002e) (w 0x1d54376877307a6 0x254c6dc87c2809b 0x70400781130032 0x1d543768da51556)))))) (q (q (q (q (q (w 0x13c11741139416 0x13d40ea404f808a 0x23dc2cf88e483ab 0x2d2410d81151576) (w 0x1dcc1e981c1043a 0x35c20f8c7550dda 0x704015812d01ca 0x16dc83986d08437)) (q (w 0x8be2e285cb0e96 0x86e0e0821b0031 0x74e0e081d30055 0x46c30c86991371) (w 0x16d409188190226 0x86c49081d312a6 0x3941c48115165a 0x2aac015804d045e))) (q (q (w 0x1bb43aa817d0ee6 0x44e0968170809b 0x70401589570032 0x239402b80e51556) (w 0x1bb402688b90a62 0x7548ca899d03e2 0x1dcc1e9801702fa 0xac1ca87550dda)) (q (w 0x3a2200bc9671556 0x66505811709ca 0x37fa026c20f1261 0x452415341238842) (w 0x161c3928ba10582 0x5c1b9802b072a 0x1f5456489b882e3 0x74e00b802b06ba)))) (q (q (q (w 0x2c543b886ef07c5 0x59c01583950eaa 0x75600b83730382 0x74e0ea81d3130d) (w 0xd6445a83231fd5 0x3c03885170a62 0x1bb45148d7f07c6 0xac1ca81d304fe)) (q (w 0x5c1b981c102ce 0x35140ea87d51bba 0x48c49841d38d26 0xac0e0801703a6) (w 0x13e2091c147130e 0xbec2bd800f1212 0x2f5c40583e312be 0x26642da868f0dce))) (q (q (w 0xe540ea87e1032a 0xdcc0e081670056 0x150a0cacd45002e 0x13cc57e817122a2) (w 0x2f5c373868f165a 0x2f5c69f83e31472 0xe540ca8d45134e 0xdcc0e081670056)) (q (w 0xa52091c123002e 0x79c34d87c101b6 0x16fc6d286ed0eaa 0x264c01b899c81b7) (w 0xe540b8c3e3006f 0xac00b837302ce 0x2b43aa87730382 0xac00b80db0a26))))) (q (q (q (q (w 0x36e2a186ed0382 0xaa0cac5b71ac9 0x2b600b81c1015a 0x145c00781950a85) (w 0x3c8c007419581b6 0x65436b829d058a 0xe5406d80ad07c6 0xdcc0e081670056)) (q (w 0x1bb43aa8773002e 0x1604150887c815b 0x143c3f681e703c2 0x1d546d280ad1b02) (w 0x1bb4091802b072a 0x14c416281c2815b 0xe542c5857f06b2 0xac00b837302ce))) (q (q (w 0x178c37687730382 0x24f206dc7550a26 0x3c6dc8247028e 0x29bc6b28da301ae) (w 0x150c5cd86511372 0x144c51f85e301b6 0x70401580170eaa 0x5c20cac74b0dda)) (q (w 0x1dcc01583950fba 0x6546d286ed0eaa 0x5c1b981c102ce 0x51c3f640ad815a) (w 0x2b66d28123015a 0x1dca01bc0370381 0x370401b412387c6 0x1d540914037815a)))) (q (q (q (w 0x7040b3802b072a 0xdc376801706e6 0x3dac4c94037828e 0x43b44dc898708da) (w 0xdc37681c10056 0x36c2a14017802e 0xdc7838dc10b6a 0x176200bc147002e)) (q (w 0x368c4a3402ba386 0x2b614b8850806f 0x36e1ae849718b2 0xdf2091c3d712cd) (w 0xd7445389ff0362 0x291462841718852 0x1cf43a08d4f032b 0x83c84741b18eda))) (q (q (w 0x70e62c89768383 0x74e27991eb063d 0x43d20eac4630e55 0x34ac0e741e189ea) (w 0x9401480c90156 0x960478223005a 0xa63c38a130b89 0x1f22016c53f2375)) (q (w 0x79e00b87530c7e 0x2c6c7a786ff1135 0x1dec07580f31cda 0x1e7462c879f0e62) (w 0x7c61ae842f1cd6 0x7c43ce856916f5 0x49c01c421b885e 0x148c4b3403989de))))))) (q (q (q (q (q (q (w 0x91e32d8830845f 0x27da148cce510a9 0x143413d429788fe 0x271c7248a0284f7) (w 0xa863198f4c853b 0xa8e8f58e590d01 0x24e2125cf070495 0x1c3c7ea42a78c56)) (q (w 0xe63128038856b 0x259a15ec46d12a1 0x11ac54142bf99b6 0xb1608a89668583) (w 0x259a163c7db15a1 0xdb44b342e38ff6 0xbc61e68cc085cf 0xc2c617916b06f9))) (q (q (w 0x19ba17ac4bb097e 0x4540d742f98c0e 0x20cc399837c822b 0x3bc61741af8842) (w 0xba484542fb841e 0x107c42484bf17a6 0xc0e229896685ff 0x259a138c27112cd)) (q (w 0xe2c4b3426584ca 0xc761c789668637 0x259a18fc3b712cd 0xf044b34321871a) (w 0xcd61c889668657 0x259a19dc39312cd 0x27144b343439402 0x4661b98118868f)))) (q (q (q (w 0x259a088c11112cd 0x3ec4b340ff81fe 0x40e081896681f7 0x259a085c10b12cd) (w 0x45c4b34349870e 0xd361ea8966822f 0x259a135c26b12cd 0xefc4b3434f877a)) (q (w 0xd661b4896686a3 0x259a136c26d12cd 0xdcc1f6427584ea 0xdae1b983e286d3) (w 0xf921b6c37307cd 0xdcc13b437586e6 0x9f61b9827c84ef 0x259a1bcc38512cd))) (q (q (w 0x11544b3438588ae 0xe2650d8966870f 0x259a1c5cb2b12cd 0x11044b3438d900e) (w 0xe4657c8966871f 0x259a1c9cc4312cd 0x2d0c4b3439997e6 0xbf617e8966873b)) (q (w 0x259a1d3caf112cd 0x33644b343b7983a 0xef653b89668777 0x259a1dfcd2f12cd) (w 0x2adc4b343c190ee 0xf4669a8966879f 0x259a1e9c85f12cd 0x35444b343d59946))))) (q (q (q (q (w 0xf666aa896687af 0x259a1efc87312cd 0x335c4b343e39c1a 0xf9e605896687cb) (w 0x259a1f4c3731ead 0x2a3c4b343eb9f96 0xfbe814896687db 0x259a1f8d0b312cd)) (q (w 0x42ac4b343f3994a 0xfee84e896687ef 0x259a203d06112cd 0x45cc4b34107820e) (w 0x10761b9845a881f 0x259a04ec09d12cd 0x298c4b341b5836a 0x10c61b98e7e884f))) (q (q (w 0x361a057c0af12cd 0x1e0c4b3443586e6 0x5f60be89668873 0x259a21ec78112cd) (w 0x299c4b3444190d2 0x111e2578966888b 0x1572204c40912cd 0xdcc2b2444986e6)) (q (w 0x102e20589668897 0x237a227d0b112cd 0x68c4b3445386e6 0xa9615289668347) (w 0x259a22acae712cd 0x2abc4b34457953a 0x117e744896688b7 0x15e20bfc17f12cd)))) (q (q (q (w 0x2c3c4b3448786e6 0x12365a089668917 0x259a1b9c3731689 0x2944b3410d821a) (w 0x43e0878966814b 0x259a11dc23b12cd 0x644b3419f833e 0xb1e16389668033)) (q (w 0x215208ac11512cd 0x20b409e847508f6 0x7c2003c0071002 0x86c336413d8c22) (w 0x4f6308813d0c42 0x26d43ed81e705b5 0x2e8c1f941e7862e 0x1dc06041f1871e))) (q (q (w 0xb6e1fd809c8437 0xf3c204874b1b19 0x110429485330092 0x5ee20b817a8093) (w 0x2e5c58d8ce5235d 0x185c2338fd510a2 0x85c702843715d2 0x123e07391ae8813)) (q (w 0x36442dc84530041 0x20a010cd4f03a6 0x366c00740839b82 0x20c2da85b303a7) (w 0x124e78389ae8107 0x30f44c283051361 0x16423f8713057a 0x3c6e8804b128a)))))) (q (q (q (q (q (w 0x3d9c4ba85c501ae 0x20ac28689b30236 0x16d47058a070b3a 0x124c2a143058106) (w 0xc162da8a45060a 0x10c45038a130a85 0x37042da873d1aca 0x58445081dc8927)) (q (w 0x2fdc2a141618b76 0x9220eec515140e 0x1fac33f86830b52 0x100c6d987ab0022) (w 0x9220d2c1a505c2 0xb7c19188c70022 0x39646c180590e52 0x12c0d286050a86))) (q (q (w 0x3c0ee85e1008a 0x1d5c3ae8d650b86 0x37642da81610e7a 0x370418286b50106) (w 0x18f42498e0e80b3 0x5f406b8a070a86 0x74a0b0cdc1001a 0x1660b080591ba2)) (q (w 0x7720b0c5bb001d 0x3d9407e800f029e 0xdc4dc417d9b82 0x1d746e8891712ee) (w 0x20c0be8059057e 0x1640808d7f001e 0x35fc080816102fa 0x37042da817d00b2)))) (q (q (q (w 0x3a01bc5b50b8a 0xbb454a40598336 0x5863a1831c8107 0x5f614181330741) (w 0x2f4c0d2c5530e05 0x2c1a0e9c4230f3a 0x1a5c52e41dd850a 0xc5418c8afe8493)) (q (w 0xb8617391b08507 0x3ef47e482590349 0x2b0c6c841a585b2 0x38544e7852b0a22) (w 0x6744d0430589e6 0x1a0c47484bb0592 0x127c8ab86630fd6 0xee40c18461093a))) (q (q (w 0x39428f8051176a 0x39447481c30962 0xc66399879a8593 0x1c2c38382c90375) (w 0x364422585d10dfa 0x147c029851b0892 0x1bcc37483050a86 0x13cc53e85330a56)) (q (w 0x16dc3a5874f0e82 0x14e70a89cf0b6a 0x2dc2164c57d0a85 0x2674498842f0c22) (w 0x36442e880e5136e 0x16dc0298e5909e6 0x14bc57e82c8860b 0x5ac4da42c98e96))))) (q (q (q (q (w 0xc1416486f30b6a 0x16dc02989cf09e6 0x14e6a7851b1c2a 0xb2632d873f0a69) (w 0x3a108c2112255 0xc1674283df0206 0xace1598b9703fd 0x6d2201c6231481)) (q (w 0xda416241b58656 0x1d1c3a48817146e 0x2c631180b08893 0x1a0215ac2b50975) (w 0x4b4241444b8462 0x2a142d788810bb2 0x9c419a448395be 0xbb41ff82488927))) (q (q (w 0x41e425f860d0c0e 0x108c4ff8bd3043a 0x187417c42498ef2 0xbe63158cf885db) (w 0x122a12ac75304a9 0x10479c448b8eb2 0x125620984c48083 0x1cba24dc2e915e9)) (q (w 0x27da250cd270612 0x39aa01ecaff007a 0x192c8c344a98e66 0xf6e1ed8956895f) (w 0x27dc421846906cd 0xd7400280cb14b2 0x1394559848c800b 0x32e0bf8a5b0712)))) (q (q (q (w 0x1e145ad83e90f51 0x130623a89f886cf 0x47e3338801023d 0x26744db821d1719) (w 0xec2261c987122e 0x13261ac875f07f6 0x166438a86330ae9 0xfde1fb89568997)) (q (w 0x4792266c46d0ac1 0x5e223ec47d150e 0x3b4408f44cf80c2 0x110c8af854289a3) (w 0x1f543a98785224a 0x3c0a981628887 0x192269c3d105c6 0x1212001c13f0006))) (q (q (w 0x14ec15a817b1a4e 0x87c42982ed112e 0xb5c4ab42b58ef2 0x9b6136895685af) (w 0x3a176cdfb001d 0x121667d818f0046 0x255a26ac22b1725 0xd6428e406d80da)) (q (w 0x136e029897289b3 0x255a26ec1091165 0x118c7db42d385a6 0xa446144df88d2) (w 0xa628a85b51b82 0x2474270c57707f1 0x278a271c7331696 0xd425d82fb0616))))))))) (q (q (q (q (q (q (q (q (w 0x10840bc8173097e 0x6c01f42fb81de 0x27dc272c03d007f 0xec4149838e89d3) (w 0xaa2275c34f06b2 0x160c0fb82df014e 0x1f2a053c4a70cb2 0x112408a83290fe2)) (q (w 0x2f7439381ee8893 0xcac64441ef8586 0x31c2d08b7889ef 0x180c7b1423d847a) (w 0x6a461a82df0646 0x2f42d381150392 0x150a006c2c5001a 0xc8c2c88f630f16))) (q (q (w 0x2440498c3506a6 0xb1411e800d0182 0x360258051008a 0x111a025c3e5001d) (w 0x3ec028c75f06a2 0x12c4066800f0286 0xaa205ec917087a 0x1d7c1f383ef178a)) (q (w 0x50c02540c186a2 0x7f447780c1029a 0xd441c981f90426 0x2aca025c0bd122e) (w 0x29440c780c1821a 0x7e402580cd86a2 0x11c4ae410d922e 0x4341f383ef0552)))) (q (q (q (w 0x245c1a880bd0096 0x411a025c75f03f2 0x7dc1f580bd8156 0x247c7fd864d094e) (w 0x7e41ac83950382 0x83c101875f0f5e 0x3fe44a3410d8096 0x12c101810d06b2)) (q (w 0xc7c07f800e8353 0xed41db83fb0532 0x4340d4834f07d6 0x112207fc75f06b2) (w 0x267c2a180b50126 0xb8c12383eb014e 0x25042538e370322 0xd6407f892b11f6))) (q (q (w 0x59c3af81f90962 0x83c101821d0432 0x1dc05f40a78096 0x5646a982a90156) (w 0x1f3a055cd1f011e 0x4440f783230fe2 0x1d7c1ac83b10656 0xe3c24940bf894e)) (q (w 0x2d40f480bf07e6 0x2ac1d8832b133e 0x444253875f06b2 0x2ae0ae8d1f011e) (w 0x2ac1a784eb068d 0x23ec4a08d1f094e 0x3a055c75f1256 0x1d7c1a784eb068e))))) (q (q (q (q (w 0x193434140b5894e 0xcbc0e68356817f 0x9d41f983d30166 0x44419a82710046) (w 0xcbc143835681ff 0x1efc07f838f0166 0xe3c04a81ce8167 0x44405990e907e6)) (q (w 0x2560fc80bf0962 0x13c4018807711fd 0x150c04b81cf06f2 0x2d41ac83ab012a) (w 0x54c00783fd0222 0x2ac326875f02b2 0x874101820f014e 0x12c40fc804b0432))) (q (q (w 0x73447f4031894e 0xf6419381f5077a 0x44401883b11a76 0x5640a980b5001e) (w 0x1d7c1ac864d094e 0x80c10780a70156 0x7e40258219043a 0x19248e240318962)) (q (w 0x3847208deb0a86 0x2c007816301be 0xa4c264400b801a 0x2c1a782c50782) (w 0xcb415f84b106b2 0x83c05380ab0062 0x59c10c821d0406 0x24c425881f90096)))) (q (q (q (w 0x245a005c04b041e 0x3ab477a400d809a 0x23c7898025022a 0x113c32688ff033e) (w 0x129c04e83590302 0x3448b82190962 0x129c0c08153001e 0x2c0fc83590292)) (q (w 0xc61018946804b 0x41a025c917004a 0xd4408481b7090a 0x2c0fc83590096) (w 0xe3c4e5833a8097 0x1de1d484a5093e 0xe3c4308c470675 0xb6c1528359036e))) (q (q (w 0x374c2a1408f81ae 0x1f4c3c582cb0a1e 0x80484f8904812b 0x18fc32485431c82) (w 0xc0c1c78723012a 0x1dc04783ab07a6 0x35c0a180df05b6 0x7e425883590096)) (q (w 0x9400582a50ebe 0x83c0fe89048097 0x1dc256890280ef 0x7e40fe80cc80ef) (w 0x23e012804b00ee 0x3c10983e511dd 0x23c03b81f9080e 0x1dc1a8851d0286)))))) (q (q (q (q (q (w 0x1ebc1ac83950096 0x2442012c0250016 0x12e56d89410406 0x9403bc21d1339) (w 0x6dc1e0408f922e 0x2c1ac808f06a2 0x85c105891e811f 0x40740fe892a812b)) (q (w 0xe540b38393012a 0x25604780250f5e 0x2548bf91471221 0x3a012c025011e) (w 0xe3c227819b0926 0x401c32681f3163e 0x251c1ac84a70302 0x2c10181f9004a))) (q (q (w 0x23aa047c00d122e 0x24441f8821f03e2 0x25602581f90356 0xd0c0078111072d) (w 0x23ec12380910a86 0xe3c04a8219043a 0x604803819107e6 0x34047804b094e)) (q (w 0x2c01281f906b2 0x12c401280510097 0x42c07d800e804b 0x12c1a8851d004a) (w 0x23ba005c3590016 0x247c007821300e6 0x3c03988ec804b 0x50c01281fd040e)))) (q (q (q (w 0x7e40c48cfb031e 0x4332012c35114b6 0x961a8802514b6 0xd6402e839d0939) (w 0x1460fc81888097 0x304012810906a2 0x4240fc818f06a2 0x1702012c351004a)) (q (w 0x3c1f2805d9ca6 0x7e40a4814d0286 0x24aa047c02506a2 0x41c03488fb0426) (w 0x1cc011816107ce 0xd440fc810b030a 0x3a011c08f004a 0x614246804b1f62))) (q (q (w 0x612025c3510212 0x23ec1a880698102 0x8c025892b0426 0x9425881f9011e) (w 0x8e012894114b6 0x8c028821714a1 0x1a2011c351011e 0x82c02e892b0212)) (q (w 0x23c01181d103fa 0x8e0fc8351004a 0x12e1018025922e 0xf5a028c40f1291) (w 0xb141ac832109d6 0x271c31682a080bb 0x3ea42a9805d08c2 0xc8449f841113fe))))) (q (q (q (q (w 0x6ac1ac82c5057e 0x2c4a580510cca 0x1d041dd404b8096 0x564669404b8096) (w 0x17240b084a303b6 0xd6416283c1170a 0x292028c04b0e82 0xb1418e838d02b2)) (q (w 0x12e028804b06b2 0x12c0118077122d 0x12e0118917009a 0x7da026c0011251) (w 0x1460ae8e1b017a 0x2ba006c0230019 0xd6400682c50816 0x23fc323805080bb))) (q (q (w 0x6044da80011326 0x162028c49d06b2 0x115c1df81cb004e 0x1740288385089e) (w 0xd3c01181f90962 0x9410c804b0656 0x86c0074023801a 0x113c0e4819b03d6)) (q (w 0x150c34280930b4a 0x7e42d48a7f095e 0x12c19587eb001a 0x23fc258800b0046) (w 0x8744ce80250432 0xc4012400b804a 0xa42f1400b8016 0x44b7400d8b6a)))) (q (q (q (w 0x961a884d88047 0x1692013c0170ba9 0x1d745ca40318446 0x1463ac82f08097) (w 0x128202cc0dd120d 0x108c0ce405d861e 0x1ce00880ca80d3 0x132a03bc77920f1)) (q (w 0x1a2c259408f8a06 0x25e0b281a6812b 0x1dd404ec3e112ad 0x29e1a58956814b) (w 0x255a055c26712ad 0xd144ab40b384ca 0x2f637c8956816b 0x255a05fc6eb12ad))) (q (q (w 0x1bc44ab40c18dee 0x3361e589568197 0x255a06bc3dd12ad 0x1fc4ab40dd8786) (w 0x216042895680ff 0x255a03cc07912ad 0x9ac4ab407180e2 0x3861e4895681bf)) (q (w 0x255a07fc34f12ad 0xa6c4ab41078526 0x43613789568217 0x255a03ec07d12ad) (w 0xd344ab41118532 0x48e0918956822b 0x255a0a9c2cf12ad 0xb544ab4159859a))))))) (q (q (q (q (q (q (w 0x586168895682bb 0x9e20b1c2ab0551 0xaac13b41658556 0x61615586fa8303) (w 0xdaa0c8c2ab06d1 0xaac1ba419b8556 0x12ec1758558833b 0xc040c0419f897a)) (q (w 0x260a0c0c6af0d56 0x1d7c4dc41a980a6 0x4d609a85ce836f 0x7063af8c370761) (w 0x72614182890d8d 0x47a04dc09b01d9 0x694228411f972e 0x3a44008b1b0866))) (q (q (w 0x2e5c33388d514ea 0x138a0d2c4230566 0xe7c1d18363062a 0x15ac2f787888397) (w 0x15cc24141cd8cea 0x3a5c5888b0b01aa 0x188c43788e70912 0x72a0e7cef70ef2)) (q (w 0x1de4236891d2012 0x5d400a837e8397 0x1f45d6401581e2 0x391c055902482eb) (w 0xbea055c0dd05a6 0x83c0778421055a 0x2600481e083b7 0x78608580dd17c5)))) (q (q (q (w 0x10e06480430189 0x632062c0791dd1 0x2f3a064cf7318da 0xebc1da84610e9a) (w 0x1d8c08584c70236 0x324036800e83d3 0xdf400d826283d7 0x213420d835f1f7a)) (q (w 0xa5c4b841ef9076 0x3a0f8c11b02a2 0x230a0f9c3df0882 0x34c434883710bfe) (w 0x2eb451685e7001e 0x16cc3b284f509da 0x35fc16e41f58b6a 0x1b9421181a683ef))) (q (q (w 0x16e4028800e83fb 0x37c0bf40518e9e 0x62403f824e8403 0x44470f42198316) (w 0x434572414d829a 0x2db205fc0bf0d1e 0x114698410d8196 0x48c3b9421b8a2a)) (q (w 0x7d40f9423d817a 0x7c60f8894083e7 0x2aa0fac4d50921 0x2d413e82e506de) (w 0x42c0ae82d3014e 0x18647cb40a78196 0x322055c285104e 0x2f43b940b59f06))))) (q (q (q (q (w 0x16cc18281f2848f 0x33412341f38b6a 0x6063a58180819b 0x58a132c66b14dd) (w 0x55c4b283b3064a 0x1d64066415786e2 0xed4369815c84cf 0x1b94581415d875e)) (q (w 0x9be1b8902084d7 0x1762138c41b0989 0x9ba13ac5db0ae2 0x574169426f8286) (w 0xec417b815282bb 0x11c438b8c3c82a7 0x13cc0c085c284ef 0x3f842f941818de6))) (q (q (w 0x2ee43dc8a17115e 0x1a7213cc7790d16 0x135a13ec70104ba 0x16c6a342838c46) (w 0x3ac1298b030572 0x1a542158419121e 0x399463582591e8a 0x9440ac405b86ba)) (q (w 0xa1e19f8f7c84a7 0x21c1e280c503d5 0x1e40074087848a 0x2cc1c5406d80da) (w 0x50c07d8446818b 0x4440af845a81f7 0xe1c062415f81fe 0x4940cf40c581fe)))) (q (q (q (w 0x20f4467419f88d6 0x30bc59341eb84c6 0xa4e2f88ffe8513 0x1934849814915b9) (w 0x67e101819e852f 0x31c04980a90a85 0x8b414b40438086 0x2a60f581d28127)) (q (w 0x1a2063c11b0499 0x4d2034c2710d9e 0x40fc367883d04c6 0x3ef209ac2ff01a6) (w 0x4d40b6877d0152 0xd04429806901e2 0x12ec18581ef10b6 0x108c10e82ff16be))) (q (q (w 0x38456580c88153 0x39aa064c239010a 0x422209ac2ff0cd2 0x21641a041d38dfe) (w 0x103409a882883d7 0x834438801b06ba 0x2542838e4e826b 0x8e451141ef8d16)) (q (w 0x562126c085022a 0x3a0acc3ad05ee 0x2082131c07100fa 0x6c07a84e903aa) (w 0x2dda002c25d000a 0xabc52a40f581d2 0x95c04f8a5483ab 0x454c142812f000e)))))) (q (q (q (q (q (w 0x1e1ae817d1eea 0xe6c09881ed0575 0x118c21180da813f 0xccc0d240db88d2) (w 0x225c310915a8263 0x418c428809f03b2 0x3fa4429841708d2 0x87c50a833f0f66)) (q (w 0x157c7488c58813f 0x5f640b85c301ca 0x320d2c4e910e1 0x363ae8dc116c2) (w 0xd7456682891ae1 0x67c4a341ed843a 0x694106419f922e 0x1fc40258140834b))) (q (q (w 0x12e3b38e0b001a 0x5bc2f48f911485 0x16d40708151010a 0x3cf430881cc82df) (w 0x104c0f641cd8852 0x7b610e840118b2 0x206401b80110095 0x73610b81cc8097)) (q (w 0x7dc5218a891185 0xfd47e441f79afe 0x36c134425785b2 0x67e0cf898681b7) (w 0x5020f5c46f03d5 0x12e02586550c9e 0x10c20a0c42316e9 0x13c03e85270cd6)))) (q (q (q (w 0x144c6ef852f0a52 0x55c007404f89da 0x42c519407d8eca 0x3363b280cc82af) (w 0x652134c30f07f1 0x2cf43c28b6122be 0x27342da878f1372 0x34c408d8698832b)) (q (w 0x654066851512ee 0x9944e686190eae 0x1c3420e4195936a 0x1b643ea8b6106ce) (w 0x1d5c00b8a1104aa 0x150c348805884ab 0x4646ce8dc11bb2 0x91a02cc5b50862))) (q (q (w 0x359402c8289813a 0x5c3ab85b514de 0x1fb20cac195136a 0x2f43b684ed16c2) (w 0x27342bd82978eae 0x6544da84b10cca 0xa664ac8246832b 0x24d44be81010239)) (q (w 0x16d4211859b18b2 0x2c044a1410181ca 0x21d4670411d928a 0x13b45b08101023a) (w 0x29bc6b28dd909ce 0x5c2da89cd0af6 0x65430889b50eae 0x47632b88a28203))))) (q (q (q (q (w 0xa6e4da8017135d 0x16cc4d38e2f12ed 0x16d4537866b1bb2 0x251c08e89a68543) (w 0x139c498858f1602 0x9544dc89cd0af6 0x355c15089b70962 0xa6c4da8101032a)) (q (w 0x47601b899c8203 0x1d5c14441018202 0x40608081ba832b 0x16212ac0bd0ee9) (w 0x29bc2e18d65145a 0x214202cc7650b6a 0x3f12144c41b085a 0xa6e2da8b850b66))) (q (q (w 0x150a150c7c50a85 0x92a152ca071142 0x3f4036424b8a26 0x3ac0798cae8553) (w 0x4bc58d40f386ba 0x11cc45b412f8266 0xaae31586708267 0x251a156c4210d41)) (q (w 0xaaa159c9310b1e 0x56c29889470b26 0x24c4132851500e2 0x16d46ab81c30842) (w 0xe544da80bd0eae 0x26e408081bb043a 0x25da0adc917133a 0xdc4da815b019a)))) (q (q (q (w 0x248c14b85c2819b 0x1f7412a415b83ee 0x43b40ad40d781ae 0x16d406b80bd145e) (w 0x24c407781ae82b7 0x245c4ce89b702b6 0x43b451780d7130e 0x3364da80bd019a)) (q (w 0x35e4c483c712f5 0x26e42368f75135d 0x994159415b802e 0x25dc2da85b3019e) (w 0x6ec4da80cd02b6 0x269a0adc11d1372 0x344db84230f62 0x3340ad81bb1bb2))) (q (q (w 0x56e02980cd8202 0xd7402a8dc51261 0x284498405584b2 0x2dc0d08221182e) (w 0x4cc47f40a1879a 0x251c2c78931046a 0x25dc1e680b70142 0x4740ca81bb00aa)) (q (w 0x26d406689b9134e 0x108c3d8405582b6 0x6540dd800d136e 0x3340ad8055134e) (w 0x3b2006c9b50202 0x18b431789c70fbe 0x37413180a680ab 0x29e0f083710143)))))))) (q (q (q (q (q (q (w 0x1e6a05bce59165d 0x3363bc89ff0bda 0x1342080c05f1001 0x1242099c2590dc2) (w 0x13d40de415b99ee 0x433415480b4832b 0x1b20d0c0e1045a 0x55c04941438286)) (q (w 0x229a049c0e10292 0x2740ad41578426 0x344c9415b80fe 0x26e41568976835f) (w 0x85c0dd41bd8376 0x59c24389768387 0x2f4517829883c3 0x744d341f78ea6))) (q (q (w 0x2cec51791310dba 0x26d40fb8753136e 0x6f40e181e112ee 0x99c4da401d835e) (w 0x6f420489b8837b 0x26920dec1bb0842 0x23fa0e1c91500a6 0xf344a380d10f66)) (q (w 0x10844dc89170b1e 0x26d40de82670376 0x262406b8a9e81a3 0x9c1f486d881af) (w 0x428c49e8027894e 0xe5406b8a1f2342 0x251a06bc0d1136a 0x12c44db90a3004e)))) (q (q (q (w 0x9e4da80d101ae 0x3440138b3b2299 0x6bc00e8395136a 0x9e05e80a4803b) (w 0x184421789ff1371 0x3461088976814b 0x2f448b809d0ee5 0x35e06889b50ea6)) (q (w 0x245c7658053134d 0x34406b89af12ee 0x5c0d7801d014a 0x1ec413340a5936a) (w 0x2ec48b83a5134e 0x74308842f136a 0x764ce8931014a 0x2964c380f9122d))) (q (q (w 0x1fe121807f0169 0x2b0c0238b730769 0x29a40a490cd01ca 0x19948778c3f128e) (w 0x11e1e687590842 0x66c3798183087d 0x1f8465f86d50362 0x16e47b3811881a3)) (q (w 0x19fc22985c30b0a 0x2c0472c8cb109ce 0x2f44d3802d01a2 0x26bc36a81b10de6) (w 0x26dc3f081bb0962 0x744da8017001a 0x83c0ad8916805b 0x229c4a388ff03f2))))) (q (q (q (q (w 0x43b44dc8c7f02ae 0x6ec016801d12ee 0x26d413389b5017a 0x1adc0cd877281a3) (w 0x8fa06bc6f300a6 0x264c4bb89a7050a 0x5c00680d7135e 0xb4217878f136a)) (q (w 0x35e06881bb0962 0x269a010c6f30041 0x245c07780212032 0x34406b8993008e) (w 0x26d4006802d0376 0x2f40d8401d803a 0x7600e89308043 0xb62e1874b0e11))) (q (q (w 0x602023c4f30a66 0x35fc02840d19afe 0x1ed2028c1090b8a 0x35e59e817301ca) (w 0x8744db90c7025a 0x466133897681f3 0x264c0dd899d01f2 0x13420a4c9b5001a)) (q (w 0x964370815794e6 0x5c4d780d1134e 0x744db80d7043a 0x26740dd821d136a) (w 0x4cc4d340d78292 0x87400b89af01a2 0xee41ad8fb28267 0x10442218329134e)))) (q (q (q (w 0x129c6278ca7223e 0x26e459e87850db2 0x48409389470266 0x1d640a480d70236) (w 0x26740dd80f912ee 0x344da8993136e 0x4dc57d40d7803a 0x2cf402889771ce2)) (q (w 0x35c48b81090f6a 0x6ac0dd899d136e 0x344da8993003a 0xe54008819a80a3) (w 0x863f0802081af 0x30ec0e28eb31be1 0x269a07cc7e10d4e 0x46b436e80f9152e))) (q (q (w 0x8406b89770eb2 0x7465f86d501ca 0x1444da89b70fc2 0x42448b402182ce) (w 0x14401089b70daa 0x2bca010c01d136a 0x4b4588801503b2 0x14631184ef06ba)) (q (w 0x2f44b58263008d 0xd7485a8a5c808f 0x35c30681d281af 0xb0c18b85430ace) (w 0x8cc4a380e508d2 0x41ec7b589b91ab2 0x108c10e90c7137e 0x11c0dd8977134e)))))) (q (q (q (q (q (w 0x344c9899d04ce 0x843c7801d136a 0x35e0b485dc808f 0x269c07cc6e1034d) (w 0x26bc00e80d181a2 0x8421189b5002e 0x91a023c0470376 0x3e404e80270f9a)) (q (w 0x12c42118053134e 0x11c4d780a5122e 0x843c789b5002e 0x11e04e84dc804f) (w 0x25dc48b8c7b1371 0x2f4133804721da 0x6ec21180d10376 0x3401389af1326))) (q (q (w 0x8400e89b5002e 0x100c55c8e3e801b 0x1dc53a401d8c46 0x9e01e8fd28043) (w 0x9c2023c04d1265 0x104363404d8d66 0x41c1d840418d8a 0x29618c837c813b)) (q (w 0x3b44e384e11879 0x25bc025897c81a3 0x26cc025899081db 0x26f4025899481f3) (w 0x52644e85548267 0x56e21687011f51 0x5a646d88410a8d 0x252a0c0c24912e1)))) (q (q (q (w 0x25fa0c1c93f0096 0x268a0cdc98b0096 0x3ed20d3c98d0096 0x52412b41af86ba) (w 0x3ef47e483550c0e 0x11c47d2414986be 0x2b34593405d80ba 0x8c4bd41b186ba)) (q (w 0x10b404c80a48047 0x31641778a548133 0x107c24d8de8814b 0x8342728af4837b) (w 0x108c2368df702e2 0xc541888c3c82e3 0x1de40068d2704d6 0x5cc01a8178838b))) (q (q (w 0x78639b90f0806b 0x265a050c9650141 0xd400141f794de 0x2c1a001c17302f2) (w 0x263a013c46d004e 0x3a108c9ad0096 0xac205fc0bf12d6 0x12c4dc42138406)) (q (w 0x150a121c993047f 0x206432b8651009e 0x8740dc8dde809f 0x6e608e89af0376) (w 0x2fe3478a47017d 0x2fa0dcc1b91325 0x1c8416440bf8196 0xb0c05b42559b02))))) (q (q (q (q (w 0x3447881b8816f 0x377c0ba810c8373 0x5d611f800c821b 0x4b45b181d51dbd) (w 0x874277811e83ab 0x164492411f8c46 0x12ec20981b080b3 0x6c62368df7037a)) (q (w 0x6c40f680e503ed 0x12c2e6821d0802 0x17e40f741b1801a 0xd8488a81ef8d16) (w 0x2114001813f00be 0x203c4018893107a 0x5e401a885510a2 0x3424a8c2f02e6))) (q (q (w 0x173402e8d57043a 0x25ca001c2a70362 0x37746ec800f0b66 0x1662da80591afe) (w 0x340ed80030dbe 0xe0dc81bb0362 0x3b40ed87691269 0x173402581b10006)) (q (w 0xe0dd800d0372 0xe001816b0019 0x2b3420f8413035d 0x118c0d7405d86ba) (w 0x12fc25d8af505d2 0x2b3410e81ed00ba 0x1b8c0ab405d86ba 0x96402c405f801a)))) (w 0x77410e81db00be 0x16600181bb0372 0x6ec02c811f1325 0x598006))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16979533911),(1,76470166459323386668843033),(2,16949705630576475990890531720144289813),(3,2109625640421801014704750918361112),(4,1044961571749560453),(5,100609676443681),(6,983093),(8,193),(9,17593863946245),(10,238718269719232517),(11,2040039),(12,12349120564),(14,38387195238940656766492694),(15,247720521641435143),(16,2576175524320841905651567187623942),(17,963870384137904182),(18,1040432129505288244),(19,2576118579078961000194774382510120),(20,139103120842951),(21,252566065176379990021716885508),(22,1135034664815829188),(24,923325345322639495),(26,17593863929863),(27,1843415),(28,563003285573984281),(29,48854727042712330370368120658547875844),(30,34088551882759),(31,1365185175439756402694),(32,2231322579063310783884993268908072),(33,539804727765020336780639010951),(35,963856090486743068),(36,1044961021591584820),(37,17114521721),(38,107760528613429),(39,70126220901771887205851176),(40,314467903397401871777993760793),(41,1876121),(42,2576175532179855906873930494083097),(44,76470166472849031910826009),(45,31435797840543864150368285),(46,3800466164085841895449),(51,2576081440877856162699231914672132),(52,309515235771033296773925142548),(54,84122438541352),(56,9195020328),(57,12282175540),(58,8412152194057900466201),(59,572025876515356719),(60,84121834528808),(62,69521167556555818396581929),(63,8301863596116317184040),(65,468429893160804397),(66,10268778536),(67,1013416031312617512),(68,3837386691972967055367),(69,31435871794158843229233184),(70,1918587497101152796676),(71,572025879065714767),(73,9408852888124015190056),(74,4464575992126815543303),(75,4612172464368526991401),(76,68723033874452),(77,21104029892761363691404072155282128916),(78,74355948497810652570968104),(79,309516445471715248288376889361),(80,4685801184088334077598886965714984),(81,563000535318634528),(82,30240126902292),(83,77077544423121493894275112),(84,2555893125296656269965773613891609),(85,532352604752062255020540092457),(86,143617669242685874627529613333),(87,139103523020852),(88,38388006895679900590964765),(89,95118829191208),(90,828762947488784520),(91,140202833338525),(92,8486529200182671515712),(93,563003283292266521),(94,16712015912),(95,1040457420286173224),(96,15638241320),(97,1139536064412590180),(98,1139511322648936488),(99,373889023844109959390608637956),(100,1013410532009648168),(101,15638257704),(102,38388006891177951170625564),(103,14429905055),(104,2576175535503553333562972760801310),(105,562985691508899871),(106,69825297080375),(107,3468379737510098706453),(108,97927455969281793736343561),(109,4611978782643293855769),(110,106115288719400),(111,90718635196456),(112,101717107744808),(113,314474553005990655443782287404),(118,819724409534857270),(121,1744440747103600553310448817184774),(122,138845674489873461241259262748374111166468),(123,3837377657284981891077),(124,1035897191648772182),(125,74356022284786945731223604),(127,101717106917416),(128,14941975299592166645766),(129,10000425012),(130,720662262310944901),(131,100617059360808),(133,127005875298344),(134,127008022913064),(135,13758570548),(136,100616522227752),(137,3209981184398831288328),(138,101715093651496),(139,10000310324),(140,16710549544),(142,1761376),(145,136901613223976),(148,14429659287),(151,1787959290716413956),(152,2535516621670294603471349908504601),(153,1134976383652405334),(154,170157800778025695948220237893458068733976),(157,81917643251765),(158,37782510923150869070675997),(160,864776898751209525),(161,824242854582886440),(163,2040001),(164,309514329445662026716647170066),(166,9408708772935536533544),(169,4990047223805073543605530114949160),(170,702630267856527385),(172,472950223541218124266982146088),(173,572025878931218477),(174,609136623815170812868958421032),(175,968374534258720808),(176,8560081975006121230376),(177,1035923583015108649),(178,1026915284114505769),(180,119688342164338246664437836),(181,16980295801),(182,38083487868852574695555102),(183,1108003718115303464),(184,4686035980413466746904),(186,14429438005),(189,1842040971433844782),(190,9335178516666354425909),(191,100616321048628),(192,554652148410678809195656421401),(193,711638018477965342),(194,1117020816129425449),(200,9150449853403419287593),(201,5719953972808401096545890828779538),(202,932331444797317253),(203,9224385467181551575197),(204,999917325447741572),(205,864760405808562240),(206,9150449853405432553513),(207,105563720712247),(208,1013410532143865896),(209,1031425481684066356),(210,37781330218940160975011864),(211,1008875593884500054),(212,105563384741952),(214,101165337657360),(216,64983563270450403982352409),(217,418865005472260125),(218,1148557009911996468),(219,16577388670),(220,68176566460441),(221,64),(222,571992890495377453),(223,55011880739619910873260086),(224,77380661366775036320866470),(225,126450683117592),(226,4686036000204541780009),(227,9799082121),(228,3837386691972967079983),(229,38388006918205595376345110),(230,68725986828317),(231,38388006918203397829484569),(233,4612140932572455116853),(234,3209981195944777162772),(235,468400752277233669),(236,53332421566486),(237,35737684910105),(238,4685936901221664596009),(239,572010484829118496),(240,3837377668280903688213),(241,1875989),(242,711616574242627604),(243,140202833248376),(244,69822255308792517060386856),(245,160951247496746475144723292176),(247,3635421659530673657595164407163490558751801369),(248,554662123192514910529805615157),(249,14429904948),(250,7121271962754924880008),(254,4612231009511999447081),(255,1842001386330562566),(256,824242853374230568),(260,1148531168368648349),(262,562985691240636436),(264,1026889992394014806),(265,292760367212519449),(266,563003286043729937),(268,4543735175809477337035644383428648),(269,135254359744647),(274,19647295278696244109811718),(279,846777896961876020),(281,562985691509088288),(285,631416521322206814367086944308),(286,136905706864680),(289,8456708182),(291,136905707946024),(292,4686035998006323879961),(293,1044962122244219013),(294,1013396238089224232),(297,6789194543928124440613),(298,9408884439712907378847),(304,2089303610390326816050881071562756),(305,9799016488),(308,4095636594410358448172),(310,125905154768936),(311,1148524020133732499),(312,68723436593172),(313,13758603417),(314,47834259382294),(315,572025879065534511),(316,2576175536109455283082613892792364),(317,118211392823449),(318,4612154448320548741165),(321,4685936918815997894663),(323,36573806365385931802943496),(324,1783494176009527342),(325,14631403599),(326,711654507394031669),(327,468430991934496847),(328,17531121683041232512786438),(329,53882311630898),(330,1794196),(333,118209782210717),(334,2576175533086661015109635490021406),(335,1148544912465322129),(336,9076766471448373223574),(337,125909182693536),(338,1108009217821343894),(339,69825498456095),(340,84122639867944),(342,4685909879623900373021),(346,4686035998007196393489),(350,572017630178107414),(351,14429691956),(352,562985691240456217),(353,140202430685341),(354,10537312308),(355,9408961009154117541940),(363,8560118009300698333224),(368,5866771763054439981108),(371,12013690932),(374,1040449721691324548),(377,16980574295),(378,222852783929048800919285923860),(380,69825498406943),(382,623979815286658157105034461236),(383,562985691106353184),(386,125908510883892),(390,247725469846462489),(393,572013781216280623),(395,1679508),(397,846777896962129972),(398,828760198978109492),(400,846777896961998900),(405,136901614297140),(410,846774597487591476),(413,846777896022474804),(420,103916265185332),(424,101717107744820),(426,68725651234869),(428,12282388532),(438,9150449853405433364533),(441,5030513005692728290866910381350965),(443,140202833617056),(449,52839368725574795171957323847669497886),(452,14094114868),(453,846777897297674292),(456,1121496923536261172),(460,118210654576692),(462,828760199582089268),(467,139100905914420),(471,855785096552431766),(477,14094147636),(480,828760199649271860),(487,10000318516),(488,1121500773101920308),(490,828750302635139124),(493,106115288473640),(497,14429659188),(502,1139511321576022068),(505,9408623198495705374772),(507,1031427681042202664),(508,4095636594410358423596),(511,572025876515348512),(512,247727118711201797),(514,562985691710201881),(530,4685909879623900176409),(531,140754199961652),(538,614076294640225621443714646069),(539,292758717542432797),(540,846777896962039860),(541,628947897159989211547749826710),(546,103366442246196),(547,74356022284786945529905204),(549,1013431975908991121),(550,463918594066161671),(552,14610384306913283522592),(554,14698094644),(556,6789122479188066156560),(558,77078282130749906077515828),(559,950360687451996212),(574,14905541237433698803765),(580,572025878663061551),(581,136904768413748),(583,391830761713639443),(586,35738087759892),(587,562979093835259945),(588,1130521714037350462),(590,105015642783903),(591,140200551833772),(596,563017579560869933),(597,15053106167432971141196),(602,968374535534575763),(603,3210012722241076428825),(604,563017027993190445),(608,391845606865674271),(609,9298167925029462253616),(614,4686036000755102965813),(615,184665178586120197),(617,616558824106055749874933071924),(619,463922444504342535),(621,100065826603062),(623,19647369106213181931577348),(631,51682885181459),(635,1148554809278128180),(645,819741999438700567),(667,292764215503224854),(669,224306412503116),(675,13503588686185123004494),(679,68727664648261),(688,4686036000755103023157),(711,4685909879623765975069),(729,118211594346631),(754,122060220711062),(763,314465183056012789434441646124),(764,3837386691975785865248),(779,184665178854596613),(787,572024229798355023),(815,8214690355266556165292223898001429),(843,572024229395554336),(849,3763487110844574400551),(851,1139547610292166844),(869,257507245719818253582884552710),(871,4021840609816753848364),(908,14094114949),(936,562985690300915729),(949,14094147717),(964,309514329667076999896604573728),(978,3837386693622905561120),(979,140754602959008),(985,436884902009708561),(995,47832446869511),(1000,572025877991768095),(1007,69827377741871),(1023,4575283464424686755886),(1024,222652312633348),(1030,3252489),(1032,3350793),(1033,14631444625),(1034,1918587496001439842308),(1041,69825297129531),(1042,3252501),(1047,1153060608666992819),(1051,3318043),(1058,3252519),(1062,216057927548972),(1063,14646976032994075500562),(1064,217707194990636),(1065,563003284902903825),(1066,222105241501740),(1067,224854020571180),(1070,563003286043754525),(1073,562985691710226461),(1075,127008492937366),(1078,463904850170945558),(1079,4686035998007800373303),(1080,562985691240636452),(1089,14456672959355533238530143528209760260),(1092,311980234963780165804189007894),(1093,544994935452770372),(1094,3318085),(1096,3252551),(1097,3318087),(1099,222657145061452),(1109,3318097),(1111,69827377872990),(1112,136904298659964),(1120,119989097514885949906165778),(1129,6789226061979496546436),(1131,391848905400557599),(1144,8322490455),(1159,2029380564179484909574),(1179,572010482681241625),(1194,1148554809277931665),(1200,1040449725516660871),(1201,30830818381368988665061396),(1204,1116976830227611700),(1248,292766964819157021),(1251,69827377741886),(1260,572025878662799391),(1265,18135842856281024290144260),(1267,572008833413799958),(1269,1819489987679600669),(1270,51682885394454),(1273,2056340),(1274,1139547610292166804),(1275,34088551882774),(1276,391847256133115935),(1277,828762947287457928),(1279,69827377725500),(1282,87421443301508),(1290,562985690569449504),(1297,828750302903738504),(1303,140204713124072),(1309,127008962699430),(1310,77077802650515278864507046),(1313,118210855846020),(1314,1720525),(1316,122060220391559),(1317,4686036000755103023164),(1318,55616233081574212350754844),(1319,725165861937610782),(1325,10268876852),(1326,3320765255823988736044),(1335,1761428),(1341,8486529181490973843486),(1344,127557107761288),(1347,572025875844210733),(1352,1135012671898640540),(1356,562980193548083220),(1357,69825095983126),(1366,118207768879236),(1369,100615582834820),(1370,563017030140600349),(1375,69827377619015),(1377,10268876934),(1379,716156463458975889),(1380,571992890495352870),(1382,463906499438460975),(1385,1153058410314539060),(1386,14161658060),(1387,3837138962656239230993),(1391,4095636601008770613294),(1392,743151116342337574),(1396,571992889958408224),(1399,4686036001857030864941),(1401,31133160660864922755940356),(1402,32989040255012),(1413,563017030140936269),(1421,218254266122244),(1425,38387896237737305700835372),(1428,423386198426509337),(1432,4685972942113311342617),(1437,141304358969468),(1450,292766964148076561),(1452,81915763957782),(1455,436884902009765913),(1457,30240126844950),(1472,1126035161940942995),(1474,100615985537171),(1476,136901614051380),(1477,10268876828),(1478,562985691106377760),(1480,562985690770677785),(1481,828750303037956231),(1483,391835709717291015),(1490,101553347939368098071150657),(1494,118209782145156),(1504,1148541615004664012),(1508,572025877991710751),(1513,563017030878896181),(1532,125352446599209),(1535,572010484829003831),(1547,79169199677481),(1554,8781650092015765151889),(1559,292763115857379348),(1566,69827377872958),(1567,572025877991792671),(1568,77380661402821421431185430),(1574,563003286043746333),(1580,32989040254996),(1582,571992890830749727),(1585,571992890360979485),(1586,2109620692289712716710386317246500),(1587,232759023551496071958751133700),(1588,819702965299748895),(1631,139104932864184),(1636,391851654649405465),(1648,1004420928229703839),(1649,122609976574111),(1650,1823973793681547270),(1653,7674638256169058181253),(1667,279253416822431769),(1672,38083524784860919274766366),(1676,7084261362870419718199),(1678,824246153117843588),(1679,100615985488004),(1688,135254360244374),(1701,405368501919383568),(1708,563003285842878496),(1709,391858252256043033),(1710,122060220588185),(1719,486445941273698372),(1720,436884899660742676),(1721,68725651284027),(1736,1876116),(1740,129757943210148),(1741,1761413),(1742,1108003719927685270),(1749,572025878461554743),(1758,292763116192899092),(1760,1761485),(1761,14094147737),(1762,14429692057),(1763,1044953324808372359),(1764,118211392823431),(1770,571992890830741529),(1772,1876183),(1774,1286291),(1775,15503909014),(1778,123708950970527),(1787,571992890495377430),(1789,127008022667411),(1793,1044962121103302792),(1794,436884902144081949),(1809,70126220505421030774784055),(1817,30829748465705265861550086),(1821,562985691710398496),(1822,114362498031749),(1827,8523251547150365376678),(1831,727940178971584252433408524294),(1832,423386197420032007),(1836,15101280465),(1840,572025878662783005),(1841,563017029805056045),(1842,454892702778236933),(1849,572004985794191385),(1852,562985691710218269),(1858,15369691284),(1867,572025879535558743),(1883,4685909894469454929945),(1886,544996034964398118),(1888,544994935452770340),(1901,47833453633555),(1906,47832447107091),(1912,1144031963700273247),(1919,711622073613213728),(1928,38386900045993434027507756),(1932,391848903789715464),(1935,1035946122063691804),(1938,30829305680793252013326340),(1939,8486529194685113376822),(1958,3542193746400837730332),(1966,1783478785128718412),(1970,1253509),(1973,391847256133115929),(1974,572004986935042073),(1987,69827377856604),(1989,51682885427219),(1991,828750302635278483),(1997,38387232159450402621153321),(2002,436884902143983641),(2004,69827377856572),(2006,9334836215053907296401),(2014,68723436593188),(2019,1842020078028251140),(2020,68726724976693),(2022,4612122903329531928601),(2024,391843405828792327),(2026,1819524072808636460),(2029,436896996973273119),(2030,240189082819664412155060797484),(2038,391835709247488007),(2041,391848903789715476),(2043,123616465476733266517180420),(2046,906210194384828244073138995238),(2052,563017030409134125),(2059,55617340012335922936791142),(2091,98530332310453589293457414),(2092,571987392802971689),(2097,1819489987813892140),(2124,725163654659670032),(2138,454899300049502253),(2147,4685909891719199383577),(2161,62870046294216368882516103),(2171,10268852358),(2176,1112516666678870180),(2179,3837386691973973352455),(2193,2068961777548874065597864459100166),(2195,436871705521209361),(2196,436871705521192977),(2213,314473646016437503046470606892),(2214,140754198904856),(2228,140752589160607),(2234,423386198426705951),(2237,292749920375586836),(2252,9371981942711529709673),(2255,126459139006569),(2272,7084369465202650300469),(2292,3800421130838347161625),(2293,1876187),(2303,14905261975772418277405),(2306,87971601784980)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2728043 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x16d43b585b300f9 0x6c407681db126a 0x3435a85cd0096 0x64402c800d02d6) (w 0x1d9c0dd84b10006 0x141a001c1b9001a 0x224c0208e4f0e2a 0x166426884310aa)) (q (w 0x402001c0030239 0x5cc0bc80350242 0x34001816a806b 0x1fac8b44003936e) (w 0x3c035804280bf 0x32c027404399d6 0x1ae138809a809f 0x188c55f80d703bd))) (q (q (w 0xc12481ba80fb 0x24d402589288137 0x3e4027899281af 0x13e006809b0306) (w 0x10040b980f502ed 0x814092830d1a0e 0x282027c35d009e 0x28606e810b1476)) (q (w 0x2844cb80bf014d 0x3e40cd804f01da 0xc05d809b01ae 0x137c0bb404f801a) (w 0xb5c02b8fcd0802 0x2d7c128833105d2 0x1d9c1ca887106da 0xc21184b1001a)))) (q (q (q (w 0x4344c940a1843a 0x32c02780a101da 0x13e04d800d01f2 0x100423180e91105) (w 0xbfc7e6842312c6 0x98c0b040a1843a 0x252c4be810b170a 0xa053c0cb126a)) (q (w 0x95410440bf82aa 0x29c05f8317128e 0x39412889af0196 0x2840b682711f7a) (w 0x118418580390662 0x8747e68b5f05fe 0x26c02781bb0846 0x3662027c0030176))) (q (q (w 0x17e40a4409b8182 0x26c10886df0d16 0x3a430682510dfa 0x9c41aa8fbd1f92) (w 0x1b7c0f7409b801a 0x213444988430152 0xc2c124809b10aa 0x3f345af82ff00ba)) (q (w 0xc0dd8423043a 0x27fa04dc00d009e 0x2c6c29d82890c0e 0x14403580f103fe) (w 0xe427789c71616 0x189c24486230492 0x12aa028c7790506 0xa3c339406b8c1a))))) (q (q (q (q (w 0x27b400a40a18c42 0x1cd48838176802b 0x2bcc0ff8ff71f8e 0x3c4306860700d6) (w 0x398a050c0a101d2 0x1b7c05440a78952 0x3402e821d0142 0xc2c0b6827106aa)) (q (w 0x2d7c17f803900ba 0x6ec211821d1f9a 0xc027809b00a2 0x2b540cb8542809f) (w 0x17618b8de513e6 0x26e2a786ff1add 0x238440085050a8d 0x28642b8855157e))) (q (q (w 0x2a6c2eb812b0a11 0x2a629c862d0b5e 0x3f5202ec22700b9 0x2ee2b0865f2012) (w 0x154c61f87791286 0x2fe21189ff1f52 0x2fc02e80bb1259 0x3ea42a987791b22)) (q (w 0x2ee072842313fe 0x225445e80a90c29 0x2ec24a809910ae 0x27fc7d4855300ee) (w 0x2fe4ce81db0846 0x80c06982ff1105 0x37607480f10846 0x3a6498805d128d)))) (q (q (q (w 0x37607280ef01ba 0x2de4dc80b7128d 0x3fcc078c1db1262 0x2fc06ec99d01ba) (w 0x2fe001804f0376 0x1a2c07ac1e10525 0x108c4a18a7b019a 0x3d207cc6b5001a)) (q (w 0x24b4066868b0dbe 0x172c27380f900ba 0x39400684231b22 0x27fc0478c3f019b) (w 0x278a077c0ef0846 0x97c52e862d09ae 0x125404c83810d9e 0x3ea42a9808f04ee))) (q (q (w 0x267207ac42313fe 0x2fc06e80f501de 0x2fe00181bb009e 0x2fc06ec0371325) (w 0x24aa027c04f133a 0x26344a081db0536 0x375406d81810492 0x37402781bb0846)) (q (w 0x1bfc13c40bf8006 0x25c7de80d100aa 0x1b940fe81c502b6 0x8202ac00d04b2) (w 0x26403440218846 0x2ec04780cc80d3 0x1dc0ed855300d2 0x6ec21189ff17a6)))))) (q (q (q (q (q (w 0x156332877900aa 0x416454384770159 0x15602a8f6b03aa 0x120459484970141) (w 0x544f685b108f2 0x49c7b687d10c6e 0x8200ac77900aa 0xa010cfed0132)) (q (w 0x5605f804f002a 0x2a2010c0210375 0x2c2c0b48adf1122 0x3a5c311805100fa) (w 0x844ce87790912 0x13c00180bf002a 0x860068243002b 0x6ea028c2430019))) (q (q (w 0x6ea02ac00d03fa 0x78c7f9406981e2 0x15403489a70376 0x54010804f0006) (w 0x87419c8130802b 0x1e3c258899d0986 0x54010804f0006 0x204c02140038376)) (q (w 0x860978850802b 0x264a001c003122d 0x14c0014043823a 0x318c0798dbc809f) (w 0xf41ae800302ce 0x52c0f8405588da 0x30fc4a340698006 0x25dc4db81a100fb)))) (q (q (q (w 0xc021899d0002 0x21c4c34097801a 0x25c001899d12ee 0x1d9c258805e812f) (w 0xc116800d0f5e 0x26dc5e489470376 0x25c021899d0002 0x1b41294097801a)) (q (w 0xec41ad837106f6 0x12fc25d833108c2 0x1fc4a388ff040e 0x108c070810b0126) (w 0x26e44db89770eb6 0x108c09d406d8006 0x340008093936e 0x8b47b28a05030e))) (q (q (w 0xc0428043133a 0x1b41ca8c69128e 0x10c4ce80970002 0x9141bb4043801a) (w 0x10e02181ba80db 0xc0c482a90319 0x42454c8926812f 0x26ba04cc00301ca)) (q (w 0x8a41b940438086 0x3d9455940a191ea 0x384085876302ba 0x32c001808512ee) (w 0x59c09e81348153 0x8340028fdb0006 0xc0b38871027a 0xfc1be40058086))))) (q (q (q (q (w 0xfe001816706f6 0x11c47c81091f59 0x26547788003001a 0x1ef410f861910ce) (w 0xc1c1848315097a 0xf401f8413004e 0x46c15681bd1592 0xd7435a804313ee)) (q (w 0x1334054846d0f5e 0x26da013c0a90d6a 0x405486b5000a 0x9c01ec00d00a2) (w 0x32c01e846d1c46 0x9e35a80430152 0xee41288450075 0xf61ae8139007d))) (q (q (w 0xc0b38e5118cd 0xd741be837b0036 0x18941c18f5c807f 0x27dc5b18311007e) (w 0x6c01d887b007a 0xc0b3837b06fa 0xee021813d06ba 0x4dc4fc912316c5)) (q (w 0x10c1ae86251ca2 0x293c08d8434807b 0x249c04c803d1112 0xc1ae83950ece) (w 0x106c2168043027a 0x2932023c00d0076 0xc01e88890236 0x8dc511403d86ba)))) (q (q (q (w 0x11c1ed803c8153 0x4f401d842d0836 0x26dc00180850086 0x9c4c3403b8002) (w 0x8ac0fa40278022 0x52c13d82a0807b 0x225c03581d2808f 0x418c310861b10ae)) (q (w 0x108c0d2803f08c6 0x59c5668135216a 0x2b609e835d0006 0x261205dc62522e9) (w 0x1601389b1000a 0x27dc27a804d1a21 0x293c21a811b140a 0x341ca8767127a))) (q (q (w 0x2c2a026c0990006 0x764281853b0e62 0x4dc05d88570bb2 0x9f402684c10c4a) (w 0x6a4493868b0392 0x3400180530172 0x13446b80ac809b 0x40028027027a)) (q (w 0x35cc063404d801a 0x7e40d98435014e 0x3ac1ca80030ece 0x29e211800d18b2) (w 0x12fc71d82e904c1 0x6c07480eb014e 0x24c62c88d715ea 0x144c3842306ba))))))) (q (q (q (q (q (q (w 0x1344ce800d0002 0x6e0068001136e 0x297201dc03b0019 0x140c13e87311616) (w 0x11ec2ec81d908ea 0x189409b89f90176 0x24b448f86df0d16 0x26e2026c00d027a)) (q (w 0xc4ce824506ee 0x1344db40a78036 0xf4054803b014e 0x400d84b107b6) (w 0xc0428053001a 0x25a00dc00d0486 0xee00180b50286 0x189442e89fb124d))) (q (q (w 0x7e400680011312 0x25da026c003016a 0x39446940978036 0x1e243068f6505ea) (w 0x4262053c4230006 0x1884339859503d6 0x12ec17f830b014e 0x2140e68d59171a)) (q (w 0x38401d81f90846 0x19ec51e40a78006 0x140c364827f0382 0x215c38988e10e3e) (w 0x34c19e868b0082 0x251c47f89a71372 0x12fc230830b03f2 0x108c029801b0976)))) (q (q (q (w 0x1fc021803b03f2 0x29c4ce81a101c2 0x467c0018097130e 0xc029800d004e) (w 0x25e478800c8083 0x340008041136d 0x26743128c4c8083 0x25f449d892500da)) (q (w 0x9bc87b406d8006 0x2402056c003029a 0x2b47788935042a 0x21c4ce803b0482) (w 0xf6c01e80a900da 0xc020801b010a 0x1440068001136e 0x18b40d98f4c8037))) (q (q (w 0x271c25d85530c66 0x11b42118fa913fe 0xa7441b8192807b 0x35423e862701c6) (w 0x2f245438f8b007e 0x1de43dd8e97000a 0x38c4ff40058c46 0x136c211882302b6)) (q (w 0x2c2c002897512da 0xc3118ab51d2e 0x343bc8001004e 0x24f4116805e800b) (w 0x43d78767007a 0x345e48003000a 0x25dc00d8005133a 0x3400089b70022))))) (q (q (q (q (w 0x249c0268a4e800b 0x214053862310ba 0xc070803b03f2 0x182c788914a807b) (w 0xcdc19e84670dfe 0x12fc25d8fa913fe 0x247c47789430ef2 0x6840a08987187e)) (q (w 0x10c4ce80c900fe 0x14c01d81f9007a 0xc00280e10036 0x164c980970022) (w 0x1200dc2210869 0x52c21a403b82ea 0x2764493893d149e 0x179201ec0991cc2))) (q (q (w 0x24ca014cce30052 0x1d9c04989490036 0x46c2e680550006 0xec00680051bee) (w 0xcf407280a08037 0x343b38003185e 0x2b0c0198058807f 0x1d9c01e80028067)) (q (w 0xa201ec96d001a 0x1c64522893d155a 0x844f340298b6a 0x974014862b05f2) (w 0x37144938e65121e 0x1a2c044803d1312 0x25b40d4835d0626 0x9c0028003130a)))) (q (q (q (w 0x5c44bb40218076 0xec010800302ce 0x2b0c3288a48807b 0x247c13d8a6f0a86) (w 0x16d400d8dc502fa 0x12642e68055007a 0x842368df70236 0x6e00280030076)) (q (w 0x6c0e88dc50519 0x6e00280210006 0x119c01f803314dd 0x22c25f893b155a) (w 0x470410b858f1c0a 0x371438c868b124a 0x8400d897509b6 0x16d400180270b9a))) (q (q (w 0x1408e803b000a 0x14c6e1892c8037 0x1b7c00280030b6a 0x9c0018f1f001a) (w 0x8600d82ad000a 0x86010811d0009 0x3400d80531e4d 0x860108003004e)) (q (w 0x9c4c286df0351 0x6c0108003001a 0x1d9c21a80028043 0x14c8cc4033801a) (w 0x9c001801b0042 0x4400680050096 0xc3b2816e8037 0x24ba002c0050036)))))) (q (q (q (q (q (w 0x14492892703ba 0x470402d81a88037 0x8600280030842 0x31641c0825909b5) (w 0xc084801b0042 0x6740c580e5000a 0xc002800d0ece 0x60c11080d68043)) (q (w 0xd7405280071b7a 0x844d980ed0336 0x63402585cd02ce 0x1d9c0ce818b01ca) (w 0x377c0018005001a 0x23d2003c0030252 0x1415684210f66 0x8401489888043))) (q (q (w 0x6c1278e6103a2 0x37ec07e80331bba 0x3c0408003028a 0xc003807b00de) (w 0x66c14389008037 0x37ec00d89b301da 0x20403d806f001e 0x1734001800700ae)) (q (w 0x1e00680050096 0x7740348ddf1335 0x1c4b881a71302 0x1e00680050b9a) (w 0x18047b284b51485 0x2b0c0678d5d0cc2 0x34c4006804b0b66 0xc0a885b51b3a)))) (q (q (q (w 0x1e01b80070eca 0x70a00dc06f0005 0x14c42bf843b0ec2 0x12c0b385150bca) (w 0x3437186e50dba 0x6c001814f000a 0x16d44b081c28043 0x3437186e502ce)) (q (w 0x9e001814f000a 0x3c00185b50e31 0x9c001818b028a 0x140068767033a) (w 0x37ec0e14029800e 0xc0b3807b001e 0x1400686e30dca 0x1c01380290067))) (q (q (w 0xde03d82ec8053 0x1c0138ac30051 0x92c17640278006 0x3437189ae8053) (w 0x15fc21d403b800a 0xec28988670a62 0x3402580210066 0x6c6e340218dba)) (q (w 0xa44d7401b8dba 0x1b8c36e82a50036 0x5443b28005001a 0x144c54040298006) (w 0x11c00d803b006e 0x1d9436e80290042 0x9c003800302a2 0x44a440038022))))) (q (q (q (q (w 0x6e0b589b6800f 0x24f2001c00d0006 0x864ec893f10de 0x340fe804f134d) (w 0xe0dd8003000a 0xf8a002d09908b1 0x1c4297400d8006 0x13cc18280c10a2a)) (q (w 0x44040a940278006 0xd6413684f30182 0xa600183f701fe 0x6a019c053122d) (w 0x86c297401b9bb2 0x13cc18285150de6 0x26d201bc0030eae 0xde01b801b8036))) (q (q (w 0x27d465f83490d4d 0x431c0dd403b8006 0xf42458976807b 0xec4ce86f30006) (w 0x6c01b89930066 0x28bc4dc4037936e 0x6c4db80370de6 0x47ac72c80488037)) (q (w 0xde00184f30182 0xcd201dc00305c1 0x2b2415b835b04a2 0x105c13483f90502) (w 0x3e6c52584b90822 0xc2368779187a 0xfe0bd806a807b 0xc72013c0271325)))) (q (q (q (w 0x73a020c2e70206 0x6c4ce812d003a 0x3048808c40803b 0x1cec4dc87f109e6) (w 0x9d430c86a30d82 0x16c477284ef1db6 0x12dc7e8881506ca 0x7346b881770026)) (q (w 0x6c136878f043a 0xcc013801d025a 0x267400881bb0006 0xc020401d806e) (w 0x24c41628e84804f 0x264c23684bb0852 0xde001801b0486 0x83c4c982bf1261))) (q (q (w 0x17201bc003006e 0xdc0194041858a 0x3b6c13a9056806f 0x224458d85b11dca) (w 0x28544288043825a 0x14dc1198013172e 0x13600d812d008f 0x67c49880411339)) (q (w 0x12c40b380418006 0xdc026820f043a 0x760dd801d0066 0x1b2a01bc6131f0d) (w 0x744da404d8006 0xa60888028803b 0x13e00182c51b21 0x3a00ec01d12ed)))))))) (q (q (q (q (q (q (q (w 0x3fc0d180270052 0x9e001826d06b2 0x7400181f31325 0x1460e689308053) (w 0x34c14840538036 0x8c415140559fe6 0x26e402a89470c9a 0x185c60b833300ce)) (q (w 0x24c44ce8b910852 0x6c0298a15172e 0x6ec00180270016 0xa4019801d009e) (w 0x9e00182be803b 0x13cc379802d0091 0xc00e801b0f1e 0x7623680aa8037))) (q (q (w 0x1444612832307e5 0xc487185430122 0xc111823b038e 0xb6001831a8053) (w 0xc82018c0030639 0xc19a40338006 0x13e001833a8093 0x40a029c0030589)) (q (w 0xc08b40578006 0x16e001835880b3 0x25a202fc0030711 0xc52d40698006) (w 0x1c6001838a80db 0xe6203dc0030721 0xc1ce407f8006 0x22600182fc810f)))) (q (q (q (w 0xeea048c003074d 0xc22e40938006 0x266001884e812f 0x232050c0031029) (w 0xc03a408d8006 0x29600183c080eb 0xf52053c00307a1 0xc11740a98006)) (q (w 0x2b600183ce8157 0x6d205ac00307d9 0xc21340b98006 0x2be00180ae8177) (w 0x111205fc0030871 0xc22340c18006 0x326001845e818f 0x43a066c00302fd))) (q (q (w 0xc05840cf8006 0x34600184548163 0xd4206ac00315a5 0xc19540d78006) (w 0x38600182c681b7 0x62074c0031711 0xc11d40198006 0x3b6001812281d7)) (q (w 0x134a077c0030229 0xc01240f18006 0x37e00180de804b 0x13da005c0030015) (w 0xc03940f38006 0x3d600180fe80e7 0x932059c0030165 0xc07d40f98006))))) (q (q (q (q (w 0x31600180c481f7 0x57a07ec0030479 0xc10040ff8006 0x3863a980e08007) (w 0x2a45028f8f001d 0x40611680a99726 0x2fa081ca9102c5 0x74208882f01de)) (q (w 0x271c62e86fd136e 0x4a46ef89af1116 0x1fc105862b09ce 0x1fbc48b894708da) (w 0x269c4bb8987136a 0x26744c9801b0f5e 0x1094013891e803b 0x24f203fc2a71276))) (q (q (w 0x24fa05fc96d126e 0x2fc03f896f126e 0x66200ec99d003a 0x3724670407f9b36) (w 0x370402b80ad00fe 0x7600e899314de 0x16d42d980ad0b89 0x304055800e80ff)) (q (w 0x16406f80308157 0x3c02b80c6817f 0x3d407f80bf175a 0x7603f801c80af) (w 0x41c08880910155 0x16c062849d075e 0x744c9407f81ea 0x1d9402d8056803b)))) (q (q (q (w 0x3fe077821880af 0x2b400780df009d 0x4400e404f8182 0x30603a8916803b) (w 0x24e3b987410125 0x3f206fc1110159 0x7600e89930eae 0x6c00e800d0181)) (q (w 0x261a006c993133a 0x26da00ec00d17fe 0x3f600680c185e6 0xc559807f01fd) (w 0x24640348979016a 0x7400689b711e2 0x38c4558ba480ff 0x1c545778b0b1faa))) (q (q (w 0x1a2c4e388af08ce 0x2d63bc86230dbe 0x3a071c01b134e 0x943b1800301f6) (w 0x245c07789af12ee 0x1fc4da898701c6 0xeba001c01d001a 0x7607a81070946)) (q (w 0x41c0888091009d 0x181c6a5402581ea 0x1a5c75b8673056a 0x34311821d1616) (w 0x3f400189870ef2 0x91c3a0805e8007 0x13e00180ed122e 0x3402790c7130d)))))) (q (q (q (q (q (w 0x2a2001c0030232 0x87421b404f8442 0x1fe20a84ba80bf 0x87403f8ae910a1) (w 0xa2c591405f80be 0x2d4804829504e6 0x1de431189731216 0x1fe00d805310de)) (q (w 0x1a5c33786070bed 0x1de45858489142a 0x1fc0df40918c46 0x188c43780910016) (w 0xbc2e5407f801a 0x334017c08702ca 0x25e4054c05b01ae 0x1fc48c806910de))) (q (q (w 0x4812034c01b001a 0x1b45e48021149e 0x2c42e68927121a 0x3f4006800300d2) (w 0x84054896c8043 0xc034890d00da 0x32010c01b01fa 0x844c3821d0122)) (q (w 0x269a010c0fd0006 0x21c0b240698036 0x17143a780c900ff 0x245a043c01b1eca) (w 0x3a4043409180da 0x840018091122e 0x16c017807a810f 0x17a017c01b01b6)))) (q (q (q (w 0x16407884611182 0x431c2478977005e 0x17344db80af1262 0x21c00d821d02ce) (w 0x261c0108003001a 0x36ac3f6914c8007 0x8400686230f5e 0x12ea017c0030f1e)) (q (w 0x19ba01fc66f007e 0xfc233885700d6 0xa5480485430ace 0x6fc4b98053062e) (w 0x8743ef886f0ef2 0x2ea01fc01b0c46 0x1e3c3d7803f0fda 0xc010802f001a))) (q (q (w 0x26aa001c011130e 0x3600d89a90186 0x3192001c0031339 0x96c07b873b0b5e) (w 0x1422010c8010132 0x4842d88edb04ea 0x4c021402f972e 0x281200fc12d003e)) (q (w 0xfe0c4818f00f2 0x72021c05300b9 0x2fc0528b851a3a 0x1b7c04d401d80b6) (w 0x17606e800280b3 0x17e23f81fb10c5 0x173449d8c3f0045 0x8b4036803e8047))))) (q (q (q (q (w 0x72c3618cc8807f 0x1e615e846d1662 0x17428580690046 0x1ee68c896c8047) (w 0x1ec7398023000d 0x4b403c400780ba 0xa011c06900ba 0x94406c40798086)) (q (w 0x894038888d02f2 0x1b7c005841113d6 0x339401a834080f7 0x20c426885510b6) (w 0x17425d84bf08ce 0x254345807b00d2 0x1a436f800b0f4a 0x36ac319803c806b))) (q (q (w 0xf602e80690dca 0x23c78884ef0041 0x1a4372868b00b2 0x2154428805d0ef2) (w 0x5e4460804c8043 0xbc7198b1b00c2 0x215c42888950042 0x17403486e5172e)) (q (w 0x10a430b80668043 0x1342674059972e 0x38cc44a802f1636 0xbe5cb885710a2) (w 0x2c57483ff0041 0x8c03487792012 0x13610780588043 0x8400380791249)))) (q (q (q (w 0x174011804d0962 0x8637f8036800f 0xde00d807f0061 0xf4077803f00f9) (w 0xc4da806d0182 0x1cc4bb403d80ba 0x3c440f4403d807a 0x10a401089af00ee)) (q (w 0xffc8048931006a 0x25dc00580f5003a 0x39cc0038023128e 0x1de4034803d122e) (w 0x6ec02e89b50182 0x22c4080807c800f 0xc003805d01d2 0x4b423683a2803b))) (q (q (w 0x2ec0768977050a 0x26bc02e87e1197e 0x245c0018007002e 0x21b44d74021803a) (w 0x245c0968007002e 0x8e236805d003a 0x17c49880bd0125 0x7448b8021136e)) (q (w 0x8e003802301da 0x24c201ac46d0809 0x8c4a380350086 0x844db801d122e) (w 0x1c08c801d8006 0x26dc61f805c8047 0x40c05540358042 0x16c00b80a70762))))))) (q (q (q (q (q (q (w 0x218a01ec75901b6 0x10c498803d08c2 0x26dc2588035128e 0x2c00380030042) (w 0x6ec011801d12ee 0x3bc0428a228007 0xc7fe8ebc800f 0xc12189b4803b)) (q (w 0x90a011c0c10043 0x3e448b40358006 0xc4dc4043933a 0x29740bd8b54809b) (w 0x3f7202cc60700d6 0x214c02c866f0146 0x1a2c11987a50bf2 0x88400340598dbe))) (q (q (w 0x10c7ed8917128e 0x162021c021000f 0x2e2c0028059843e 0x3f6c0e6890301de) (w 0x11ac73c8930800b 0x3bc01f894680bb 0x144ce805d122e 0x1a401080230086)) (q (w 0x1ac228400592ee 0x1640328811101a 0x17e43d281770026 0x1134096868b043a) (w 0x20c14840438dbe 0x2e448bd808b0466 0x1b7c3458429041e 0x4b422680430082)))) (q (q (q (w 0x144bb81670962 0x26d401080690046 0x3c04b8b80800b 0x6dc0634021815a) (w 0x2fc48b806d1566 0x12c400180f500b6 0x127c1d84043800a 0x265c06280250ebe)) (q (w 0xc07a805b0266 0xed406f80c6804b 0x26f43af80f500b6 0x11943ff40598006) (w 0x1a7c25d84bf0aa2 0xcc12884111d82 0x5cc4a380e50062 0x402c811b1a3e))) (q (q (w 0x1a2c36f87a5004a 0x15c021800b001a 0x16c07a80bf0962 0x129404e400d800a) (w 0x963af80f500b6 0x222010c75f0041 0xed41d8811b16b2 0x9405280210222)) (q (w 0x343c7804d0ebe 0x1ad434884b1017e 0x1400580f500b6 0x1c2006c01b0086) (w 0x11424f80b302b2 0x8408883b50762 0x3d402d80bf014a 0x26ec010c0250ebe))))) (q (q (q (q (w 0x1ad43488005001a 0x1600d80030962 0x2512003c0071261 0x3600089b700ba) (w 0x396400680cb1c05 0x33c068803f0a86 0x2672006c08501de 0x6ac48b800d039a)) (q (w 0x44db8005000e 0x1a8a003c03512ee 0x16c476d8ee504ea 0x4c25b87c70142) (w 0x4b410e8d7102ee 0x360b384b10082 0xe8439c802b1ab5 0x4c07387c71e4a))) (q (q (w 0x83c8bd81770a6e 0x144bb812d001a 0x1e4da8007006a 0xc34880211365) (w 0x114056400d8036 0x2cc016803102b2 0x405c723804d093e 0x14258800d0216)) (q (w 0xc00380f500b6 0x3b43a98246800b 0x160dd8005009a 0x1d4c59d80d5122d) (w 0x23ba003c04d0046 0x1bc040800f0076 0x42640298105030e 0x6542a1400d8356)))) (q (q (q (w 0xa5413988ff140a 0x3f6c04f8947001a 0x261c48b89930dca 0x1a40298027136a) (w 0x1444c3400d800a 0x863a880048027 0x8e10b846b10c5 0x1c00680131339)) (q (w 0x364bb8011133a 0x305c11a80811445 0x251c235820b097a 0x6b2009c005009e) (w 0x4c49880230042 0x267448b80e912ee 0x1c0068147130e 0x3600c8036800f))) (q (q (w 0x2b82003c073000d 0x4e0b680490622 0x1a02003c007122d 0x3440678e591782) (w 0x12c4c940198472 0x28140c280088043 0x23fc0408ac7053e 0x10a44e089470ea2)) (q (w 0x26dc4c389771262 0x33c2a180210002 0x64068806d0022 0x1340258767000e) (w 0x6039801b000a 0x1c00080e11369 0x11a000c917009a 0x1403a812d043a)))))) (q (q (q (q (w 0xcfc56b40078036 0x75c0464009800a 0x148949127067e 0x90c00380c08023) (w 0x1d9c4ce81bb12ee 0x1d2003c0030002 0x3a00cc0050036 0x196c07580150052)) (q (w 0x3f6c71e89470446 0xa5418b88130a86 0x47fc002400f80a6 0x84672917a8043) (w 0x140447f800f1262 0xa148f4844d0012 0x87409689af0dc2 0x269c0dd8977002e))) (q (q (w 0x1340008019136a 0x267400d8005000e 0x1b943d2801c800f 0xabc06c4009800a) (w 0x2600286e50012 0x12fc20884170025 0x88c00a83311f4a 0x14c5c282c311fe)) (q (w 0x1444a38b970022 0xe410e8a15039a 0x1d40dd8bf90182 0x1c02d8395009a) (w 0xc00280010ece 0x223c004400f8036 0x1e94426885711b2 0xbc19982128013)))) (q (q (q (w 0x285478c80d30012 0x2672004c0050002 0x2e44db400f801e 0x14c0064011936a) (w 0x3bfa006c00500b6 0x24c401e8611094e 0x1d44da80db001a 0x1e3c00084b1043a)) (q (w 0x134003800f0022 0x6ec4ce801b000a 0x8cc00f8850800f 0x2e4410783390666) (w 0x30416080b71262 0x3600180050ece 0x1447f80630225 0x3c4aa81e4801f))) (q (q (w 0x1f6c07287a703f2 0x37400689b503ce 0x1c026800112ee 0x1b94004400d8376) (w 0x6c4968009800a 0x2e441998054801f 0x450a8b97001e 0x6ac0044001800a)) (q (w 0x16a422540018002 0x24c4326875111fe 0x30400080b7128e 0x2c4d380dd136a) (w 0x13400680f3072a 0x6c0028003000e 0x376 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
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
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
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
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h36 h42 h44 h56 h58 h59 h64 h100 h108 h110 h120 h122 h188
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
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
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
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u106 := (R (R (R Z4120 u42 42) u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2728043 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3325,(R u1 Z3 1),(R u1 Z3 1)⟩,Z782,(R u85 Z1475 85),(R u101 Z2317 101)⟩,⟨⟨(R u100 Z185 100),Z3612,(R u100 Z185 100),(R u100 Z185 100)⟩,Z941,Z1573,(R (R Z2483 u108 108) u110 110)⟩,⟨⟨(R u106 Z492 106),Z3917,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u85 Z1109 85),Z1765,Z2771⟩,⟨⟨Z602,Z4070,Z602,Z602⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u101 Z1987 101),(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3412,(R u65 Z63 65),(R u65 Z63 65)⟩,Z804,Z1512,Z2387⟩,⟨⟨(R Z321 u5 5),Z3670,(R Z321 u5 5),(R Z321 u5 5)⟩,Z980,Z1595,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z516,Z3943,Z516,Z516⟩,(R u85 Z1158 85),(R u100 Z1845 100),Z2849⟩,⟨⟨Z651,Z4139,Z651,Z651⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2046,Z3186⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3498,(R u1 Z104 1),(R u1 Z104 1)⟩,Z820,Z1532,Z2412⟩,⟨⟨Z401,Z3752,Z401,Z401⟩,Z1017,Z1634,Z2610⟩,⟨⟨Z539,Z3972,Z539,Z539⟩,(R Z1205 u56 56),(R u101 Z1895 101),(R u121 Z2937 121)⟩,⟨Z702,Z1424,(R u106 Z2152 106),Z3242⟩⟩,⟨⟨⟨Z155,Z3550,Z155,Z155⟩,(R Z904 u17 17),Z1553,Z2432⟩,⟨⟨(R u65 Z447 65),Z3825,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1062 85),Z1656,Z2651⟩,⟨⟨Z559,Z4040,Z559,Z559⟩,(R u57 Z1245 57),(R u101 Z1938 101),(R u121 Z3039 121)⟩,⟨Z751,Z1440,Z2215,Z3302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3351,(R u65 Z19 65),(R u65 Z19 65)⟩,Z786,(R u85 Z1488 85),Z2333⟩,⟨⟨(R Z270 u5 5),Z3635,(R Z270 u5 5),(R Z270 u5 5)⟩,Z954,Z1579,(R (R Z2487 u108 108) u110 110)⟩,⟨⟨(R u106 Z498 106),Z3923,(R u106 Z498 106),(R u106 Z498 106)⟩,(R u21 Z1130 21),(R (R Z1788 u33 33) u36 36),Z2797⟩,⟨⟨(R Z614 u108 108),Z4077,(R Z614 u108 108),(R Z614 u108 108)⟩,Z1328,(R u101 Z1997 101),(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3418,(R u65 Z68 65),(R u65 Z68 65)⟩,Z808,Z1516,Z2391⟩,⟨⟨Z333,Z3692,Z333,Z333⟩,(R Z985 u81 81),Z1599,Z2580⟩,⟨⟨Z520,Z3951,Z520,Z520⟩,(R u85 Z1168 85),(R (R u100 Z1865 100) u108 108),(R (R Z2854 u117 117) u120 120)⟩,⟨⟨(R Z670 u69 69),Z4145,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1373,(R u100 Z2055 100),(R (R Z3207 u110 110) u122 122)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3505,(R u65 Z118 65),(R u65 Z118 65)⟩,Z824,Z1538,Z2416⟩,⟨⟨Z405,Z3774,Z405,Z405⟩,Z1027,Z1642,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z544,Z3979,Z544,Z544⟩,Z1216,(R u37 Z1907 37),(R u121 Z2941 121)⟩,⟨(R Z719 u110 110),Z1428,(R (R (R u106 Z2168 106) u110 110) u122 122),Z3258⟩⟩,⟨⟨⟨Z173,Z3557,Z173,Z173⟩,Z922,Z1558,Z2439⟩,⟨⟨Z462,Z3871,Z462,Z462⟩,(R u21 Z1077 21),Z1731,(R u100 Z2676 100)⟩,⟨⟨Z566,Z4047,Z566,Z566⟩,(R u121 Z1265 121),(R u37 Z1959 37),Z3085⟩,⟨Z763,Z1444,(R Z2220 u108 108),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3359,Z35,Z35⟩,Z790,Z1500,Z2345⟩,⟨⟨Z287,Z3645,Z287,Z287⟩,(R Z962 u17 17),Z1584,(R (R (R Z2537 u81 81) u97 97) u117 117)⟩,⟨⟨Z502,Z3931,Z502,Z502⟩,(R u21 Z1140 21),(R u100 Z1798 100),(R (R Z2803 u117 117) u120 120)⟩,⟨⟨Z618,Z4126,Z618,Z618⟩,(R Z1339 u122 122),Z2009,Z3166⟩⟩,⟨⟨⟨Z87,Z3430,Z87,Z87⟩,Z812,Z1520,Z2398⟩,⟨⟨Z344,Z3704,Z344,Z344⟩,Z995,Z1606,(R Z2592 u122 122)⟩,⟨⟨Z528,(R (R Z3957 u56 56) u120 120),Z528,Z528⟩,Z1182,(R (R u100 Z1869 100) u108 108),(R u57 Z2924 57)⟩,⟨⟨Z684,Z4152,Z684,Z684⟩,Z1389,(R u57 Z2080 57),Z3226⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3521,(R u65 Z129 65),(R u65 Z129 65)⟩,Z883,Z1542,Z2421⟩,⟨⟨(R u1 Z420 1),Z3814,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1038,Z1646,Z2641⟩,⟨⟨Z548,Z4019,Z548,Z548⟩,Z1225,(R u37 Z1911 37),(R (R u121 Z2945 121) u122 122)⟩,⟨Z724,Z1432,Z2183,Z3262⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3601,(R u100 Z177 100),(R u100 Z177 100)⟩,Z926,Z1562,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z473,Z3900,Z473,Z473⟩,(R u21 Z1083 21),(R u100 Z1751 100),(R u100 Z2683 100)⟩,⟨⟨(R (R Z586 u28 28) u140 140),Z4056,(R (R Z586 u28 28) u140 140),(R (R Z586 u28 28) u140 140)⟩,(R u121 Z1277 121),(R u37 Z1969 37),(R (R Z3101 u108 108) u122 122)⟩,⟨Z772,(R u21 Z1449 21),(R u37 Z2281 37),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3382,(R u1 Z40 1),(R u1 Z40 1)⟩,Z794,Z1506,Z2382⟩,⟨⟨Z293,Z3663,Z293,Z293⟩,Z970,Z1588,Z2560⟩,⟨⟨Z506,Z3937,Z506,Z506⟩,(R u21 Z1144 21),Z1808,(R (R Z2827 u53 53) u56 56)⟩,⟨⟨(R Z643 u5 5),Z4133,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1355,(R Z2033 u36 36),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3488,(R u1 Z92 1),(R u1 Z92 1)⟩,Z816,Z1526,Z2406⟩,⟨⟨Z372,Z3746,Z372,Z372⟩,(R (R Z1013 u28 28) u148 148),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2601⟩,⟨⟨Z532,Z3964,Z532,Z532⟩,Z1193,(R u37 Z1879 37),(R u57 Z2928 57)⟩,⟨⟨(R Z693 u142 142),(R (R Z4164 u56 56) u120 120),(R Z693 u142 142),(R Z693 u142 142)⟩,Z1393,(R u121 (R u106 Z2100 106) 121),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨Z146,Z3545,Z146,Z146⟩,Z898,Z1546,Z2427⟩,⟨⟨(R u65 Z437 65),Z3820,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1046 21),Z1651,Z2645⟩,⟨⟨Z555,Z4032,Z555,Z555⟩,(R Z1234 u120 120),(R u101 Z1932 101),(R u121 Z3029 121)⟩,⟨(R Z746 u143 143),Z1436,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3294⟩⟩,⟨⟨⟨Z181,Z3608,Z181,Z181⟩,(R Z932 u81 81),Z1569,Z2470⟩,⟨⟨Z486,Z3908,Z486,Z486⟩,(R u85 Z1105 85),(R u106 Z1755 106),(R u100 Z2693 100)⟩,⟨⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z4062,(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,Z1305,(R u37 Z1974 37),(R u57 Z3106 57)⟩,⟨Z777,(R u21 Z1458 21),(R u37 Z2291 37),Z3321⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3326,(R u1 Z5 1),(R u1 Z5 1)⟩,Z783,(R u85 Z1481 85),(R u101 Z2322 101)⟩,⟨⟨(R u100 Z186 100),Z3613,(R u100 Z186 100),(R u100 Z186 100)⟩,Z944,Z1574,(R (R Z2484 u108 108) u110 110)⟩,⟨⟨(R u106 Z495 106),Z3918,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u85 Z1111 85),Z1782,(R (R Z2776 u53 53) u56 56)⟩,⟨⟨Z603,Z4071,Z603,Z603⟩,Z1322,(R u101 Z1988 101),(R Z3129 u53 53)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3413,(R u65 Z64 65),(R u65 Z64 65)⟩,Z805,Z1513,Z2388⟩,⟨⟨(R Z323 u5 5),Z3689,(R Z323 u5 5),(R Z323 u5 5)⟩,Z981,Z1596,Z2573⟩,⟨⟨Z517,Z3944,Z517,Z517⟩,(R u85 Z1159 85),(R u100 Z1847 100),Z2850⟩,⟨⟨Z660,Z4140,Z660,Z660⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u100 Z2048 100),Z3199⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3500,(R u65 Z115 65),(R u65 Z115 65)⟩,Z821,Z1533,Z2413⟩,⟨⟨Z402,Z3754,Z402,Z402⟩,Z1018,Z1635,Z2613⟩,⟨⟨Z541,Z3973,Z541,Z541⟩,(R Z1206 u56 56),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z2938 121)⟩,⟨Z705,Z1425,(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),Z3245⟩⟩,⟨⟨⟨Z158,Z3551,Z158,Z158⟩,(R Z906 u17 17),Z1554,Z2434⟩,⟨⟨Z455,Z3854,Z455,Z455⟩,(R u85 Z1066 85),Z1657,Z2656⟩,⟨⟨Z560,Z4041,Z560,Z560⟩,(R u57 Z1248 57),(R u101 Z1941 101),(R u121 Z3040 121)⟩,⟨Z757,Z1441,(R Z2217 u108 108),Z3303⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3352,(R u65 Z21 65),(R u65 Z21 65)⟩,Z787,(R u85 Z1490 85),Z2339⟩,⟨⟨(R Z271 u5 5),Z3637,(R Z271 u5 5),(R Z271 u5 5)⟩,Z956,Z1580,(R u57 Z2490 57)⟩,⟨⟨Z499,Z3924,Z499,Z499⟩,(R u21 Z1131 21),(R (R Z1789 u33 33) u36 36),Z2798⟩,⟨⟨(R Z615 u108 108),Z4078,(R Z615 u108 108),(R Z615 u108 108)⟩,(R Z1336 u122 122),(R u101 Z1998 101),(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3424,(R u65 Z69 65),(R u65 Z69 65)⟩,Z809,Z1517,Z2392⟩,⟨⟨Z334,Z3694,Z334,Z334⟩,Z989,Z1600,(R Z2588 u122 122)⟩,⟨⟨Z521,Z3952,Z521,Z521⟩,(R u85 Z1170 85),(R (R u100 Z1866 100) u108 108),(R (R Z2855 u117 117) u120 120)⟩,⟨⟨Z671,Z4146,Z671,Z671⟩,Z1375,(R Z2061 u120 120),(R (R Z3209 u110 110) u122 122)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3506,(R u65 Z125 65),(R u65 Z125 65)⟩,Z825,Z1539,Z2417⟩,⟨⟨(R u1 Z408 1),Z3810,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1031,Z1643,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z545,Z3980,Z545,Z545⟩,Z1219,(R u37 Z1908 37),(R u121 Z2942 121)⟩,⟨(R Z720 u110 110),Z1429,(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122),Z3259⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3559,(R u100 Z174 100),(R u100 Z174 100)⟩,Z923,Z1559,Z2450⟩,⟨⟨Z465,Z3895,Z465,Z465⟩,(R u21 Z1078 21),(R (R (R Z1734 u33 33) u36 36) u42 42),Z2677⟩,⟨⟨Z567,Z4049,Z567,Z567⟩,(R u121 Z1268 121),(R u37 Z1960 37),Z3096⟩,⟨Z765,Z1445,(R Z2221 u108 108),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3372,(R u1 Z37 1),(R u1 Z37 1)⟩,Z791,Z1501,Z2349⟩,⟨⟨Z288,Z3649,Z288,Z288⟩,Z967,Z1585,Z2541⟩,⟨⟨(R u106 Z503 106),Z3932,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u21 Z1141 21),(R u100 Z1799 100),Z2806⟩,⟨⟨(R Z639 u5 5),(R (R Z4129 u56 56) u120 120),(R Z639 u5 5),(R Z639 u5 5)⟩,(R Z1340 u122 122),Z2011,Z3167⟩⟩,⟨⟨⟨Z88,Z3443,Z88,Z88⟩,Z813,Z1521,Z2399⟩,⟨⟨Z346,Z3742,Z346,Z346⟩,Z1001,Z1609,(R Z2593 u122 122)⟩,⟨⟨Z529,Z3959,Z529,Z529⟩,Z1187,(R (R u100 Z1870 100) u108 108),(R u57 Z2925 57)⟩,⟨⟨Z687,Z4153,Z687,Z687⟩,Z1390,(R (R Z2086 u33 33) u42 42),Z3227⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3522,(R u65 Z130 65),(R u65 Z130 65)⟩,Z894,Z1543,Z2424⟩,⟨⟨(R u1 Z421 1),Z3816,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1039,Z1647,Z2642⟩,⟨⟨Z550,Z4024,Z550,Z550⟩,(R Z1230 u120 120),(R u37 Z1913 37),(R u121 Z3026 121)⟩,⟨Z730,Z1433,Z2185,Z3263⟩⟩,⟨⟨⟨Z178,Z3602,Z178,Z178⟩,Z927,Z1563,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z476,Z3901,Z476,Z476⟩,(R u21 Z1085 21),(R u106 (R u100 Z1752 100) 106),(R u100 Z2687 100)⟩,⟨⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z4057,(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,Z1288,(R u37 Z1970 37),(R (R Z3102 u108 108) u122 122)⟩,⟨Z773,(R u21 Z1452 21),(R u37 Z2284 37),Z3317⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3384,(R u1 Z43 1),(R u1 Z43 1)⟩,Z795,Z1507,Z2383⟩,⟨⟨(R Z296 u69 69),Z3665,(R Z296 u69 69),(R Z296 u69 69)⟩,Z971,Z1589,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z512,Z3938,Z512,Z512⟩,(R Z1154 u151 151),Z1810,(R (R Z2828 u53 53) u56 56)⟩,⟨⟨Z645,Z4134,Z645,Z645⟩,Z1358,(R (R Z2034 u36 36) u56 56),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3489,(R u1 Z99 1),(R u1 Z99 1)⟩,Z817,Z1527,Z2408⟩,⟨⟨(R Z375 u136 136),Z3747,(R Z375 u136 136),(R Z375 u136 136)⟩,(R (R Z1014 u28 28) u148 148),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2604⟩,⟨⟨Z533,Z3965,Z533,Z533⟩,Z1194,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R Z694 u142 142),Z4166,(R Z694 u142 142),(R Z694 u142 142)⟩,Z1421,(R u121 Z2102 121),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨Z147,Z3546,Z147,Z147⟩,Z899,Z1547,Z2428⟩,⟨⟨(R u65 Z440 65),Z3821,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u21 Z1050 21),Z1653,Z2646⟩,⟨⟨Z556,Z4033,Z556,Z556⟩,Z1235,(R u101 Z1934 101),(R u121 Z3036 121)⟩,⟨(R Z747 u143 143),Z1437,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3296⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3609,(R u100 Z182 100),(R u100 Z182 100)⟩,(R Z933 u81 81),Z1570,Z2471⟩,⟨⟨Z488,Z3909,Z488,Z488⟩,(R u85 Z1106 85),(R u106 Z1756 106),(R Z2695 u120 120)⟩,⟨⟨Z592,Z4063,Z592,Z592⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z1983 u167 167),(R u57 Z3111 57)⟩,⟨Z778,(R u21 Z1461 21),(R Z2299 u173 173),Z3322⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3327,(R u1 Z9 1),(R u1 Z9 1)⟩,Z784,(R u85 Z1482 85),(R Z2325 u110 110)⟩,⟨⟨(R u100 Z187 100),Z3632,(R u100 Z187 100),(R u100 Z187 100)⟩,Z945,Z1575,(R Z2485 u110 110)⟩,⟨⟨Z496,Z3919,Z496,Z496⟩,(R u85 Z1112 85),Z1785,(R (R Z2777 u53 53) u56 56)⟩,⟨⟨Z612,Z4072,Z612,Z612⟩,Z1325,(R u101 Z1995 101),(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3415,(R u65 Z65 65),(R u65 Z65 65)⟩,Z806,Z1514,Z2389⟩,⟨⟨(R Z326 u5 5),Z3690,(R Z326 u5 5),(R Z326 u5 5)⟩,Z982,Z1597,Z2574⟩,⟨⟨Z518,Z3945,Z518,Z518⟩,(R u85 Z1166 85),(R u100 Z1856 100),Z2851⟩,⟨⟨(R Z665 u69 69),Z4141,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1369,(R u100 Z2050 100),(R (R Z3205 u110 110) u122 122)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3501,(R u65 Z116 65),(R u65 Z116 65)⟩,Z822,Z1536,Z2414⟩,⟨⟨Z403,Z3755,Z403,Z403⟩,Z1023,Z1640,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z542,Z3974,Z542,Z542⟩,Z1213,Z1905,(R u121 Z2939 121)⟩,⟨Z709,Z1426,(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122),Z3246⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3553,(R Z164 u36 36),(R Z164 u36 36)⟩,Z920,Z1556,Z2435⟩,⟨⟨Z459,Z3866,Z459,Z459⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z1658,Z2662⟩,⟨⟨Z564,Z4043,Z564,Z564⟩,(R u57 Z1251 57),(R Z1957 u110 110),(R u121 Z3041 121)⟩,⟨Z761,Z1442,(R Z2218 u108 108),Z3306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3353,(R u65 Z25 65),(R u65 Z25 65)⟩,Z788,(R u85 Z1493 85),Z2343⟩,⟨⟨(R Z272 u5 5),Z3639,(R Z272 u5 5),(R Z272 u5 5)⟩,(R Z957 u17 17),Z1582,(R (R (R Z2511 u17 17) u33 33) u53 53)⟩,⟨⟨(R u106 Z500 106),Z3925,(R u106 Z500 106),(R u106 Z500 106)⟩,(R u21 Z1132 21),(R u100 Z1796 100),Z2799⟩,⟨⟨(R Z616 u108 108),Z4124,(R Z616 u108 108),(R Z616 u108 108)⟩,(R Z1337 u122 122),(R u101 Z1999 101),(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3427,(R u65 Z70 65),(R u65 Z70 65)⟩,Z810,Z1518,Z2394⟩,⟨⟨Z335,Z3697,Z335,Z335⟩,Z990,Z1601,(R Z2589 u122 122)⟩,⟨⟨Z522,Z3953,Z522,Z522⟩,(R u85 Z1171 85),(R u100 Z1867 100),(R (R Z2856 u117 117) u120 120)⟩,⟨⟨Z674,Z4147,Z674,Z674⟩,Z1384,Z2064,(R (R Z3210 u110 110) u122 122)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3517,(R u65 Z126 65),(R u65 Z126 65)⟩,Z826,Z1540,Z2418⟩,⟨⟨(R u1 Z411 1),Z3811,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1036,Z1644,Z2630⟩,⟨⟨Z546,Z4017,Z546,Z546⟩,Z1220,(R u37 Z1909 37),(R u121 Z2943 121)⟩,⟨(R Z721 u110 110),Z1430,Z2170,Z3260⟩⟩,⟨⟨⟨Z175,Z3598,Z175,Z175⟩,Z924,Z1560,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z470,Z3896,Z470,Z470⟩,(R u21 Z1080 21),(R u106 (R u100 Z1749 100) 106),(R u100 Z2681 100)⟩,⟨⟨Z570,Z4050,Z570,Z570⟩,(R u121 Z1271 121),(R u37 Z1961 37),(R (R Z3099 u108 108) u122 122)⟩,⟨Z766,Z1446,Z2276,(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3373,(R u1 Z38 1),(R u1 Z38 1)⟩,Z792,Z1503,(R Z2351 u42 42)⟩,⟨⟨Z290,Z3651,Z290,Z290⟩,Z968,Z1586,Z2547⟩,⟨⟨(R u106 Z504 106),Z3933,(R u106 Z504 106),(R u106 Z504 106)⟩,(R u21 Z1142 21),(R u100 Z1800 100),Z2823⟩,⟨⟨(R Z640 u5 5),Z4131,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1341,Z2020,Z3168⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3446,(R u1 Z90 1),(R u1 Z90 1)⟩,Z814,Z1524,Z2400⟩,⟨⟨(R Z349 u69 69),Z3743,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1008,Z1614,Z2594⟩,⟨⟨Z530,Z3960,Z530,Z530⟩,Z1188,(R u37 Z1873 37),(R u57 Z2926 57)⟩,⟨⟨Z689,(R (R Z4162 u56 56) u120 120),Z689,Z689⟩,Z1391,(R u121 (R u106 Z2093 106) 121),Z3231⟩⟩,⟨⟨⟨Z139,Z3524,Z139,Z139⟩,Z896,Z1544,Z2425⟩,⟨⟨(R Z429 u137 137),Z3817,(R Z429 u137 137),(R Z429 u137 137)⟩,Z1040,Z1648,Z2643⟩,⟨⟨Z551,Z4025,Z551,Z551⟩,(R Z1232 u120 120),(R u37 Z1914 37),(R u121 Z3027 121)⟩,⟨Z743,Z1434,Z2188,Z3291⟩⟩,⟨⟨⟨Z179,Z3603,Z179,Z179⟩,Z929,Z1565,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R Z481 u42 42),Z3902,(R Z481 u42 42),(R Z481 u42 42)⟩,(R u85 Z1103 85),(R u106 (R u100 Z1753 100) 106),Z2688⟩,⟨⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z4058,(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,Z1293,(R u37 Z1971 37),(R (R Z3104 u108 108) u122 122)⟩,⟨Z774,(R u21 Z1455 21),(R u37 Z2285 37),Z3318⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3385,(R u1 Z44 1),(R u1 Z44 1)⟩,Z796,Z1510,Z2385⟩,⟨⟨(R Z298 u69 69),Z3666,(R Z298 u69 69),(R Z298 u69 69)⟩,Z972,Z1591,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z513,Z3939,Z513,Z513⟩,(R u85 Z1156 85),Z1811,(R (R Z2829 u53 53) u56 56)⟩,⟨⟨Z647,(R (R Z4137 u56 56) u120 120),Z647,Z647⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u100 Z2042 100),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3491,(R u1 Z102 1),(R u1 Z102 1)⟩,Z818,Z1529,Z2409⟩,⟨⟨Z395,Z3749,Z395,Z395⟩,(R (R Z1015 u28 28) u148 148),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2606⟩,⟨⟨Z534,Z3966,Z534,Z534⟩,Z1196,(R u101 Z1889 101),(R u121 Z2935 121)⟩,⟨⟨(R Z697 u142 142),Z4167,(R Z697 u142 142),(R Z697 u142 142)⟩,Z1422,(R u121 Z2106 121),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨Z149,Z3547,Z149,Z149⟩,Z901,Z1550,Z2429⟩,⟨⟨(R u65 Z441 65),Z3823,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1654,Z2647⟩,⟨⟨Z557,Z4034,Z557,Z557⟩,(R u57 Z1239 57),(R u101 Z1935 101),(R u121 Z3037 121)⟩,⟨(R Z748 u143 143),Z1438,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3297⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3610,(R u100 Z183 100),(R u100 Z183 100)⟩,(R Z934 u81 81),Z1571,Z2481⟩,⟨⟨(R u106 Z489 106),Z3910,(R u106 Z489 106),(R u106 Z489 106)⟩,(R u85 Z1107 85),Z1757,Z2753⟩,⟨⟨Z594,Z4064,Z594,Z594⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u101 Z1985 101),(R u57 Z3112 57)⟩,⟨Z780,(R u21 Z1462 21),(R u101 Z2313 101),Z3323⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3328,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z785,(R u85 Z1487 85),Z2332⟩,⟨⟨Z265,Z3633,Z265,Z265⟩,Z946,Z1577,(R Z2486 u108 108)⟩,⟨⟨Z497,Z3922,Z497,Z497⟩,Z1129,(R (R Z1787 u33 33) u36 36),Z2796⟩,⟨⟨(R Z613 u108 108),(R (R Z4075 u56 56) u120 120),(R Z613 u108 108),(R Z613 u108 108)⟩,Z1326,(R u101 Z1996 101),(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3417,(R u65 Z67 65),(R u65 Z67 65)⟩,Z807,Z1515,Z2390⟩,⟨⟨Z331,Z3691,Z331,Z331⟩,(R Z983 u81 81),Z1598,Z2579⟩,⟨⟨Z519,Z3946,Z519,Z519⟩,(R u85 Z1167 85),(R u100 Z1857 100),Z2852⟩,⟨⟨(R Z669 u69 69),(R (R Z4144 u56 56) u120 120),(R Z669 u69 69),(R Z669 u69 69)⟩,Z1370,Z2052,(R Z3206 u122 122)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3503,(R u65 Z117 65),(R u65 Z117 65)⟩,Z823,Z1537,Z2415⟩,⟨⟨Z404,Z3756,Z404,Z404⟩,Z1024,Z1641,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z543,(R (R Z3977 u56 56) u120 120),Z543,Z543⟩,Z1214,(R u37 Z1906 37),(R u121 Z2940 121)⟩,⟨Z718,Z1427,(R (R (R u106 Z2167 106) u108 108) u122 122),Z3252⟩⟩,⟨⟨⟨Z172,Z3555,Z172,Z172⟩,Z921,Z1557,Z2437⟩,⟨⟨Z460,Z3868,Z460,Z460⟩,Z1076,Z1712,Z2675⟩,⟨⟨Z565,(R (R Z4046 u56 56) u120 120),Z565,Z565⟩,(R Z1256 u17 17),Z1958,Z3052⟩,⟨Z762,Z1443,(R Z2219 u108 108),Z3309⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3357,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z789,Z1496,Z2344⟩,⟨⟨Z284,Z3641,Z284,Z284⟩,(R Z959 u17 17),Z1583,(R u121 Z2516 121)⟩,⟨⟨(R u106 Z501 106),Z3930,(R u106 Z501 106),(R u106 Z501 106)⟩,(R u21 Z1133 21),(R u100 Z1797 100),(R (R Z2802 u117 117) u120 120)⟩,⟨⟨(R Z617 u108 108),Z4125,(R Z617 u108 108),(R Z617 u108 108)⟩,(R Z1338 u122 122),(R u101 Z2000 101),Z3158⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3428,(R u65 Z71 65),(R u65 Z71 65)⟩,Z811,Z1519,Z2395⟩,⟨⟨Z343,Z3703,Z343,Z343⟩,Z992,Z1603,(R Z2591 u122 122)⟩,⟨⟨Z524,Z3954,Z524,Z524⟩,Z1180,(R (R u100 Z1868 100) u108 108),(R u57 Z2923 57)⟩,⟨⟨Z683,(R (R Z4150 u56 56) u120 120),Z683,Z683⟩,Z1388,(R u57 Z2076 57),Z3211⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3519,(R u65 Z128 65),(R u65 Z128 65)⟩,Z827,Z1541,Z2420⟩,⟨⟨(R u1 Z415 1),Z3813,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1037,Z1645,Z2636⟩,⟨⟨Z547,Z4018,Z547,Z547⟩,Z1222,(R u37 Z1910 37),(R u121 Z2944 121)⟩,⟨(R Z723 u110 110),Z1431,Z2181,Z3261⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3599,(R u100 Z176 100),(R u100 Z176 100)⟩,Z925,Z1561,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z471,Z3897,Z471,Z471⟩,(R u21 Z1081 21),(R u100 Z1750 100),Z2682⟩,⟨⟨Z576,Z4055,Z576,Z576⟩,(R u121 Z1274 121),(R u37 Z1962 37),(R Z3100 u122 122)⟩,⟨Z771,Z1447,(R u37 Z2278 37),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3376,(R u1 Z39 1),(R u1 Z39 1)⟩,Z793,Z1504,(R Z2354 u42 42)⟩,⟨⟨Z291,Z3661,Z291,Z291⟩,Z969,Z1587,Z2548⟩,⟨⟨(R u106 Z505 106),(R (R Z3936 u56 56) u120 120),(R u106 Z505 106),(R u106 Z505 106)⟩,(R u21 Z1143 21),(R u100 Z1801 100),Z2824⟩,⟨⟨(R Z642 u5 5),Z4132,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1353,Z2026,Z3178⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3447,(R u1 Z91 1),(R u1 Z91 1)⟩,Z815,Z1525,Z2401⟩,⟨⟨Z353,Z3745,Z353,Z353⟩,(R (R Z1011 u28 28) u148 148),(R (R Z1627 u28 28) u160 160),Z2600⟩,⟨⟨Z531,Z3963,Z531,Z531⟩,Z1190,(R u37 Z1875 37),(R u57 Z2927 57)⟩,⟨⟨Z690,(R (R Z4163 u56 56) u120 120),Z690,Z690⟩,Z1392,(R u121 (R u106 Z2096 106) 121),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨Z141,Z3525,Z141,Z141⟩,Z897,Z1545,Z2426⟩,⟨⟨(R u65 Z434 65),Z3818,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1041,Z1650,Z2644⟩,⟨⟨Z554,(R (R Z4030 u56 56) u120 120),Z554,Z554⟩,(R Z1233 u120 120),(R Z1931 u166 166),(R u121 Z3028 121)⟩,⟨(R Z745 u143 143),Z1435,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3293⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3604,(R u100 Z180 100),(R u100 Z180 100)⟩,(R Z930 u81 81),Z1566,Z2469⟩,⟨⟨(R Z484 u42 42),Z3903,(R Z484 u42 42),(R Z484 u42 42)⟩,(R u85 Z1104 85),(R u100 Z1754 100),(R u100 Z2689 100)⟩,⟨⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R (R Z4061 u56 56) u120 120),(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,Z1296,(R u37 Z1972 37),Z3105⟩,⟨Z775,(R u21 Z1456 21),(R u37 Z2287 37),Z3319⟩⟩⟩,⟨⟨⟨⟨(R Z61 u130 130),Z3386,(R Z61 u130 130),(R Z61 u130 130)⟩,Z797,Z1511,Z2386⟩,⟨⟨Z309,Z3668,Z309,Z309⟩,Z979,Z1592,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z515,Z3940,Z515,Z515⟩,(R u85 Z1157 85),(R Z1817 u97 97),(R (R Z2830 u53 53) u56 56)⟩,⟨⟨Z648,Z4138,Z648,Z648⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u100 Z2044 100),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3495,(R u1 Z103 1),(R u1 Z103 1)⟩,Z819,Z1530,Z2411⟩,⟨⟨Z400,Z3750,Z400,Z400⟩,Z1016,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2607⟩,⟨⟨Z538,Z3971,Z538,Z538⟩,Z1199,(R u101 Z1891 101),(R u121 Z2936 121)⟩,⟨Z698,Z1423,(R u121 Z2109 121),Z3239⟩⟩,⟨⟨⟨Z152,Z3548,Z152,Z152⟩,Z903,Z1551,Z2430⟩,⟨⟨(R u65 Z443 65),Z3824,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1060 85),Z1655,Z2649⟩,⟨⟨Z558,Z4035,Z558,Z558⟩,(R u57 Z1242 57),(R u101 Z1937 101),(R u121 Z3038 121)⟩,⟨(R Z749 u143 143),Z1439,Z2211,Z3300⟩⟩,⟨⟨⟨Z184,Z3611,Z184,Z184⟩,Z936,Z1572,(R (R Z2482 u108 108) u110 110)⟩,⟨⟨Z491,(R (R Z3914 u56 56) u120 120),Z491,Z491⟩,(R u85 Z1108 85),(R u106 Z1758 106),Z2770⟩,⟨⟨Z596,Z4069,Z596,Z596⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z1986 101),(R u57 Z3117 57)⟩,⟨Z781,(R Z1470 u157 157),(R u101 Z2316 101),Z3324⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
