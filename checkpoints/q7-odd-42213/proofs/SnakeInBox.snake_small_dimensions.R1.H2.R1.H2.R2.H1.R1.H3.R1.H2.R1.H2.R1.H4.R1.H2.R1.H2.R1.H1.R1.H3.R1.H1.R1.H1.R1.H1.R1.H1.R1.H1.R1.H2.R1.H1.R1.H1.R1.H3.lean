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
private def s2728043 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162451) (lf 57349) (lf 57349)) (lf 88521357631633) (lf 106115557187741) (lf 6510329888)) (node (node (lf 11342585993) (lf 123155906297886) (lf 11342585993) (lf 11342585993)) (lf 1035927981531660455) (lf 106115691421857) (lf 68726792429613)) (node (lf 10537312403) (lf 11879702671) (lf 1712333) (lf 17114816731)) (node (lf 101715631349911) (lf 9076653869361651925158) (lf 1108003719927611542) (lf 3326223))) (node (node (node (lf 9463472261) (lf 3309935) (lf 9463472261) (lf 9463472261)) (lf 123708011454609) (lf 9298023808194401697948) (lf 59930162520101)) (node (node (lf 113809185431687) (lf 123157382692916) (lf 113809185431687) (lf 113809185431687)) (lf 128104447402149) (lf 9445602263833815416992) (lf 140203773255855)) (node (lf 47830433718291) (lf 11215908654132681342992) (lf 4058707078566841466894) (lf 69827243532351)) (node (lf 981886983818403986) (lf 106115288703129) (lf 1794205) (lf 3309863))) (node (node (node (lf 9597689991) (lf 139647641436176) (lf 9597689991) (lf 9597689991)) (lf 99517413531813) (lf 34638307647519) (lf 61029808136231)) (node (node (lf 7674566190327676371080) (lf 1572928) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1532077) (lf 14430101703) (lf 2056371)) (node (lf 100615582834835) (lf 11289668611578937106450) (lf 15101206735) (lf 9408965512754617893054)) (node (lf 34636831121431) (lf 4228358203) (lf 69825498701903) (lf 3277107))) (node (node (node (lf 22541666164741) (lf 98966515908636) (lf 22541666164741) (lf 22541666164741)) (lf 56627600613383) (lf 140200686117023) (lf 66527500755045)) (node (node (lf 12013756563) (lf 1867876) (lf 12013756563) (lf 12013756563)) (lf 15906218149) (lf 127556637982856) (lf 141303956299961)) (node (lf 7895918115861830975622) (lf 846777897163571348) (lf 1728709) (lf 3162371)) (node (lf 35736342749209) (lf 68723570860085) (lf 140202833862863) (lf 3162439)))) (node (node (node (node (lf 1204357) (lf 3211615) (lf 1204357) (lf 1204357)) (lf 123705863954585) (lf 139100906021021) (lf 17248821471)) (node (node (lf 9887797121271134814221) (lf 138549069316126) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 1384489) (lf 141300197744817) (lf 139104127590573)) (node (lf 10537345173) (lf 16040452263) (lf 1941709) (lf 2072701)) (node (lf 828750302635278484) (lf 9076653868811560468630) (lf 6376087579) (lf 3293461))) (node (node (node (lf 10000375941) (lf 3219847) (lf 10000375941) (lf 10000375941)) (lf 8265006124671624773776) (lf 35738356244535) (lf 468429893160960036)) (node (node (lf 113810124955783) (lf 117659958689846) (lf 113810124955783) (lf 113810124955783)) (lf 101716168319113) (lf 15369609413) (lf 1007699)) (node (lf 30238247673863) (lf 106114751766697) (lf 14027448463) (lf 69827176415294)) (node (lf 33537050976269) (lf 136901614280857) (lf 16980385997) (lf 3244331))) (node (node (node (lf 10134610055) (lf 100065759117336) (lf 10134610055) (lf 10134610055)) (lf 125906229502117) (lf 96114251527134608856891422) (lf 495453140528185382)) (node (node (lf 7674638256168252833928) (lf 123159664394326) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288703013) (lf 14430036103) (lf 1126035161941164210)) (node (lf 118208171548823) (lf 12550856883) (lf 15101206673) (lf 141304358969569)) (node (lf 7010483411371519295630) (lf 12819341499) (lf 52232909938719) (lf 3277117))) (node (node (node (lf 9731907719) (lf 123155772080156) (lf 9731907719) (lf 9731907719)) (lf 10847144907794660253702) (lf 105015642808479) (lf 136904835916005)) (node (node (lf 29138736029715) (lf 1884262) (lf 29138736029715) (lf 29138736029715)) (lf 1433647) (lf 745551) (lf 140754200477880)) (node (lf 7896026205551422750854) (lf 1499191) (lf 14094467220) (lf 3252619)) (node (lf 53330676293663) (lf 68723839311925) (lf 122610245099679) (lf 3162443)))) (node (node (node (node (lf 1409359877) (lf 3342691) (lf 1409359877) (lf 1409359877)) (lf 88521223381137) (lf 106115557073053) (lf 17248821409)) (node (node (lf 112710479126669) (lf 105564391079976) (lf 112710479126669) (lf 112710479126669)) (lf 26940786647049) (lf 141300197728417) (lf 1957999)) (node (lf 99516339626117) (lf 1450033) (lf 5436465223) (lf 8389607484)) (node (lf 10404224882845128286226) (lf 136901614297269) (lf 2056411) (lf 3293467))) (node (node (node (lf 7231862348606289805445) (lf 92368640737296) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 55528357437477) (lf 35738356211743) (lf 1062977070778040484)) (node (node (lf 44532435656713) (lf 1490998) (lf 44532435656713) (lf 44532435656713)) (lf 8560118009301034123428) (lf 15369543813) (lf 679987)) (node (lf 47832446984211) (lf 864788446912512144) (lf 16040845519) (lf 141304358887647)) (node (lf 88521223397525) (lf 136901614182553) (lf 1135030266031079580) (lf 3178801))) (node (node (node (lf 13355901063) (lf 125354526933016) (lf 13355901063) (lf 13355901063)) (lf 1026915284316102788) (lf 106115691405495) (lf 131407143297191)) (node (node (lf 5570207763) (lf 138552827412566) (lf 5570207763) (lf 5570207763)) (lf 7315234853) (lf 1035945575865442438) (lf 16712130743)) (node (lf 100615985488019) (lf 1482805) (lf 5839151123) (lf 141304224751809)) (node (lf 8191210140627843072142) (lf 12550824091) (lf 69825364418591) (lf 3277119))) (node (node (node (lf 84122371432581) (lf 136349911810076) (lf 84122371432581) (lf 84122371432581)) (lf 127005338443943) (lf 9371810785588751483038) (lf 15638257833)) (node (node (lf 29138736029701) (lf 2031736) (lf 29138736029701) (lf 29138736029701)) (lf 4228243495) (lf 1794255) (lf 8523849851)) (node (lf 18143619768329) (lf 34088551858198) (lf 51682885648406) (lf 3350935)) (node (lf 35736342732817) (lf 33538661785629) (lf 140202699579551) (lf 3293515)))) (node (node (node (node (lf 2483200005) (lf 3162479) (lf 2483200005) (lf 2483200005)) (lf 123708011454621) (lf 139100905971885) (lf 15504023779)) (node (node (lf 918828892453707908) (lf 138549740404776) (lf 918828892453707908) (lf 918828892453707908)) (lf 468400752277356552) (lf 9445602264933595545776) (lf 1648378493358686254)) (node (lf 6641530511650192507012) (lf 26941055115281) (lf 7449731143) (lf 17249050813)) (node (lf 120407060603027) (lf 101717107875993) (lf 14967070875) (lf 3309861))) (node (node (node (lf 4764803079) (lf 123154966773776) (lf 4764803079) (lf 4764803079)) (lf 55528894341157) (lf 69823350956063) (lf 61029942616103)) (node (node (lf 114908697059469) (lf 117660629778496) (lf 114908697059469) (lf 114908697059469)) (lf 8560118009301034107016) (lf 56630687948871) (lf 2023635)) (node (lf 84022336846697872777953286) (lf 3959857203) (lf 1712209) (lf 9445881521099734106302)) (node (lf 12684894365) (lf 9150418326558640242840) (lf 53332690034719) (lf 3309873))) (node (node (node (lf 13745036271623) (lf 138548666662936) (lf 13745036271623) (lf 13745036271623)) (lf 30239724216359) (lf 106115691372703) (lf 9076843046387410583718)) (node (node (lf 14161191059) (lf 1835104) (lf 14161191059) (lf 14161191059)) (lf 11879686285) (lf 15638077637) (lf 16577781975)) (node (lf 118208171532423) (lf 29140413874196) (lf 1728659) (lf 1157564759124410560)) (node (lf 18144022470673) (lf 35738222026805) (lf 123710025195679) (lf 3195205))) (node (node (node (lf 10268778629) (lf 98966650126366) (lf 10268778629) (lf 10268778629)) (lf 100617059360903) (lf 35738289143840) (lf 16712016041)) (node (node (lf 86321931657363) (lf 139654620758136) (lf 86321931657363) (lf 86321931657363)) (lf 7449600047) (lf 7315529805) (lf 8523833403)) (node (lf 17593863946248) (lf 101717107957911) (lf 122609976533143) (lf 3195149)) (node (lf 53328528744465) (lf 95507501207548606221221916) (lf 9371954918371161129118) (lf 3244369))))) (node (node (node (node (node (lf 155655) (lf 3277139) (lf 155655) (lf 155655)) (lf 106113677910173) (lf 139101174472891) (lf 53332622835744)) (node (node (lf 11342651529) (lf 125354929586206) (lf 11342651529) (lf 11342651529)) (lf 1035923583082487942) (lf 106115691389105) (lf 1639370194458083372)) (node (lf 12147925139) (lf 16040468655) (lf 15906513101) (lf 17114816699)) (node (lf 101715631349909) (lf 9076653869361651925142) (lf 1108007568553853078) (lf 3178773))) (node (node (node (lf 10000343173) (lf 3342703) (lf 10000343173) (lf 10000343173)) (lf 7084274890716363292816) (lf 9298023808194401632412) (lf 59930162274341)) (node (node (lf 96217938927759) (lf 1474612) (lf 96217938927759) (lf 96217938927759)) (lf 101716705222823) (lf 1613893) (lf 131407076245678)) (node (lf 17044108140551) (lf 106114751783081) (lf 14027448519) (lf 69826438225983)) (node (lf 1286173) (lf 136902151184565) (lf 1843405) (lf 3326247))) (node (node (node (lf 10134560903) (lf 85772107743256) (lf 10134560903) (lf 10134560903)) (lf 95119098552453) (lf 69823216672815) (lf 495453140528414790)) (node (node (lf 7674638247921714299016) (lf 136352327729216) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1532079) (lf 15503843527) (lf 1859795)) (node (lf 118207768879251) (lf 12282405043) (lf 14027448465) (lf 141304359002361)) (node (lf 52231030431767) (lf 4094124083) (lf 53332689936415) (lf 3178813))) (node (node (node (lf 22541666230281) (lf 100066027552796) (lf 22541666230281) (lf 22541666230281)) (lf 56628540203047) (lf 105015911309471) (lf 57731273498665)) (node (node (lf 7748434236364146507923) (lf 136354743648356) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 15906349229) (lf 127557309087880) (lf 141303956185273)) (node (lf 7896026205551489900690) (lf 828761849185206420) (lf 1728661) (lf 3187075)) (node (lf 53328528793625) (lf 68723570860061) (lf 123710025097375) (lf 3227975)))) (node (node (node (node (lf 1204359) (lf 3277151) (lf 1204359) (lf 1204359)) (lf 106113677910161) (lf 106115557138605) (lf 15101321377)) (node (node (lf 86321394720901) (lf 139648580960286) (lf 86321394720901) (lf 86321394720901)) (lf 26940786663461) (lf 141300197744801) (lf 138554371768524)) (node (lf 99516071190661) (lf 16040583343) (lf 1679501) (lf 68727732019261)) (node (lf 828746454143238280) (lf 106115288719541) (lf 549490837693284378) (lf 3211543))) (node (node (node (lf 11074117765) (lf 83572547584016) (lf 11074117765) (lf 11074117765)) (lf 8265006124671490523280) (lf 35738356244511) (lf 486445941139210276)) (node (node (lf 927837190414786694) (lf 123157516910646) (lf 927837190414786694) (lf 927837190414786694)) (lf 128104447385737) (lf 13758931077) (lf 1007667)) (node (lf 47830433718279) (lf 106114751766673) (lf 14966972615) (lf 69826371108926)) (node (lf 144131132739452940) (lf 106115288604825) (lf 2072781) (lf 3260715))) (node (node (node (lf 11208351879) (lf 105563317338136) (lf 11208351879) (lf 11208351879)) (lf 125905692565637) (lf 96114251527134608856825886) (lf 128108608413863)) (node (node (lf 1204243) (lf 125358687682646) (lf 1204243) (lf 1204243)) (lf 4094042157) (lf 15503777927) (lf 17114800375)) (node (lf 100615582834823) (lf 12282388627) (lf 1008921229322190992) (lf 141304358969537)) (node (lf 8191075032088930599054) (lf 16845873339) (lf 69825364451359) (lf 3162431))) (node (node (node (lf 92919001325703) (lf 125354795368476) (lf 92919001325703) (lf 92919001325703)) (lf 10847144912193109417990) (lf 140200551833775) (lf 15638257893)) (node (node (lf 29139004465171) (lf 136354877866086) (lf 29139004465171) (lf 29139004465171)) (lf 3288719399) (lf 181425459019852) (lf 136905708339384)) (node (lf 1253401) (lf 34638307680279) (lf 1761367) (lf 3260675)) (node (lf 18143888220177) (lf 35738221912093) (lf 140202699612319) (lf 3195211)))) (node (node (node (node (lf 2483101701) (lf 3178861) (lf 2483101701) (lf 2483101701)) (lf 106113677893785) (lf 139101174472877) (lf 1153045214564843680)) (node (node (lf 918820095555379332) (lf 117659019165736) (lf 918820095555379332) (lf 918820095555379332)) (lf 468400752277372964) (lf 141300197695665) (lf 69826438291535)) (node (lf 10537312389) (lf 35737416622121) (lf 6376005711) (lf 8389492796)) (node (lf 10404369013426501148690) (lf 106115288719529) (lf 1794203) (lf 3178789))) (node (node (node (lf 1105927) (lf 100065222246416) (lf 1105927) (lf 1105927)) (lf 29139809902597) (lf 69823350956087) (lf 1044961022799544484)) (node (node (lf 44533509398537) (lf 136351656640566) (lf 44533509398537) (lf 44533509398537)) (lf 8560081976655523119240) (lf 125907840311429) (lf 67076786634802)) (node (lf 30238650327047) (lf 864788446778294416) (lf 14966972559) (lf 141304358887615)) (node (lf 10805813403) (lf 7084382990303170461848) (lf 1826911) (lf 3211569))) (node (node (node (lf 13356032135) (lf 126454038577176) (lf 13356032135) (lf 13356032135)) (lf 1026919682362613892) (lf 106115691405471) (lf 9076870068535266394310)) (node (node (lf 1812127763) (lf 139652339056726) (lf 1812127763) (lf 1812127763)) (lf 7315365933) (lf 15637995717) (lf 17114783975)) (node (lf 118208171532435) (lf 33538661720085) (lf 1522266157846519826) (lf 141304224555201)) (node (lf 8191210140077751713934) (lf 16845856923) (lf 105785658223678075989245982) (lf 3309887))) (node (node (node (lf 92918464454789) (lf 138548935098396) (lf 92918464454789) (lf 92918464454789)) (lf 100616656707719) (lf 1581121) (lf 16712016101)) (node (node (lf 29139004465157) (lf 2064508) (lf 29139004465157) (lf 29139004465157)) (lf 3154436111) (lf 14631420108) (lf 8389615707)) (node (lf 144128933447761928) (lf 30239925518358) (lf 47834259308566) (lf 3178761)) (node (lf 53328528777233) (lf 68723570810925) (lf 140202699514015) (lf 3342667)))) (node (node (node (node (lf 4630683653) (lf 3211631) (lf 4630683653) (lf 4630683653)) (lf 106113677861009) (lf 139100905971869) (lf 15436906723)) (node (node (lf 9961593097067841052678) (lf 139649252048936) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 97318121824421) (lf 9445602264933595545760) (lf 1648386740299874350)) (node (lf 1237015) (lf 35737416605713) (lf 5302181903) (lf 16980484285)) (node (lf 102815008776339) (lf 136901614297257) (lf 1843419) (lf 3162407))) (node (node (node (lf 2617434119) (lf 125353990062096) (lf 2617434119) (lf 2617434119)) (lf 55528894275589) (lf 34638576148511) (lf 57731273252903)) (node (node (lf 114909770817677) (lf 123158187999296) (lf 114909770817677) (lf 114909770817677)) (lf 483375) (lf 56630687883271) (lf 2023603)) (node (lf 84023517438318590189256710) (lf 3557187603) (lf 53331750412305) (lf 9445881521099733975230)) (node (lf 10537312397) (lf 9150449853405433495704) (lf 53332690001999) (lf 3326257))) (node (node (node (lf 22541129293831) (lf 139648178307096) (lf 22541129293831) (lf 22541129293831)) (lf 56628003282983) (lf 140200686117047) (lf 9076870068535266164902)) (node (node (lf 10403111059) (lf 138553498501216) (lf 10403111059) (lf 10403111059)) (lf 15906250925) (lf 15637979273) (lf 16577781943)) (node (lf 118209782210711) (lf 32988905898004) (lf 14698602707) (lf 1157564759124213952)) (node (lf 35736342749213) (lf 35738222026781) (lf 123710025162959) (lf 3227973))) (node (node (node (lf 11342520453) (lf 100066161770526) (lf 11342520453) (lf 11342520453)) (lf 127005875364007) (lf 35738289045536) (lf 1117020816129425576)) (node (node (lf 99516071190675) (lf 139654889193596) (lf 99516071190675) (lf 99516071190675)) (lf 4058562945784431820814) (lf 5436448781) (lf 17114833147)) (node (lf 17593863929864) (lf 101717107859607) (lf 1108007568553951430) (lf 3326221)) (node (lf 53330676293657) (lf 95509714830349899919622172) (lf 1843297) (lf 3260753))))) (node (node (node (node (node (lf 141838207991812) (lf 3342675) (lf 141838207991812) (lf 141838207991812)) (lf 88521357598865) (lf 103916399665309) (lf 53332622835744)) (node (node (lf 6198790635083801870468) (lf 126454441230366) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1035927981128999046) (lf 106115691389089) (lf 1639378441399271468)) (node (lf 86321931657349) (lf 12819226791) (lf 1679557) (lf 16846119099)) (node (lf 6789122479188201341064) (lf 9076626847213796245654) (lf 1794139) (lf 3227925))) (node (node (node (lf 11074084997) (lf 3252619) (lf 11074084997) (lf 11074084997)) (lf 8264866511433774596240) (lf 9298023808193998979228) (lf 486445941139456068)) (node (node (lf 113810124972175) (lf 139650057355316) (lf 113810124972175) (lf 113810124972175)) (lf 101716168335497) (lf 178125984538628) (lf 139654017433774)) (node (lf 30238650343447) (lf 97318524493969) (lf 14966989007) (lf 69827176546398)) (node (lf 33537319477275) (lf 101716973658265) (lf 2072801) (lf 3162411))) (node (node (node (lf 11208302727) (lf 86871619387416) (lf 11208302727) (lf 11208302727)) (lf 99517145063557) (lf 69823216672799) (lf 495453140528414758)) (node (node (lf 7674638256168252850316) (lf 138551351017536) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12483674284) (lf 13893165191) (lf 1859763)) (node (lf 87421443301511) (lf 12550840499) (lf 15101206733) (lf 141304359002337)) (node (lf 88521357615255) (lf 8254890043) (lf 69825498701855) (lf 3195197))) (node (node (node (lf 9740061023700435124228) (lf 105563585773596) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 56628540137479) (lf 140200551866551) (lf 66527500754985)) (node (node (lf 1220629) (lf 138553766936676) (lf 1220629) (lf 1220629)) (lf 15906218125) (lf 127557309071496) (lf 140754200477928)) (node (lf 7896026202252887867526) (lf 846776247694688404) (lf 14161584277) (lf 3195139)) (node (lf 35736342749201) (lf 35738221977645) (lf 140202833862815) (lf 3293511)))) (node (node (node (node (lf 9798992004) (lf 3293535) (lf 9798992004) (lf 9798992004)) (lf 123705863954577) (lf 106115557138589) (lf 141302345490593)) (node (node (lf 112709673787525) (lf 98967321215016) (lf 112709673787525) (lf 112709673787525)) (lf 22542605918217) (lf 106115557105825) (lf 130307430383788)) (node (lf 10268876933) (lf 16040452239) (lf 15906480269) (lf 8389607532)) (node (lf 828750302635278472) (lf 101717107974313) (lf 1827035) (lf 3277079))) (node (node (node (lf 11074183301) (lf 85771570872336) (lf 11074183301) (lf 11074183301)) (lf 1351717) (lf 69823350956091) (lf 130307766132901)) (node (node (lf 927837191354310790) (lf 125356540198966) (lf 927837191354310790) (lf 927837191354310790)) (lf 128105521225897) (lf 1876165) (lf 811091)) (node (lf 47832447000599) (lf 106114751733905) (lf 16040714439) (lf 141304358985967)) (node (lf 270233571774644244) (lf 136902151184553) (lf 1679517) (lf 3309867))) (node (node (node (lf 13355835527) (lf 117657945423896) (lf 13355835527) (lf 13355835527)) (lf 125906229436549) (lf 96114251527134608588390430) (lf 131407143526599)) (node (node (lf 1543675923) (lf 126458199326806) (lf 1543675923) (lf 1543675923)) (lf 7315267629) (lf 127008023109831) (lf 16712130791)) (node (lf 118207768879239) (lf 12550824083) (lf 1728595) (lf 141304358772929)) (node (lf 8191210140627843104918) (lf 12819325107) (lf 69825364418639) (lf 3211583))) (node (node (node (lf 10268778631) (lf 126454307012636) (lf 10268778631) (lf 10268778631)) (lf 100617059377319) (lf 140200551833759) (lf 16712016103)) (node (node (lf 15944596496389) (lf 138553901154406) (lf 15944596496389) (lf 15944596496389)) (lf 4228259887) (lf 1695949) (lf 140754200363192)) (node (lf 18143619768341) (lf 34638307581975) (lf 52232641372183) (lf 3293443)) (node (lf 35736342732825) (lf 68723839311917) (lf 140202699579599) (lf 3244363)))) (node (node (node (node (lf 4630585349) (lf 3195245) (lf 4630585349) (lf 4630585349)) (lf 123705863938201) (lf 139101174472861) (lf 6913040483)) (node (node (lf 918828891648401540) (lf 123156577386536) (lf 918828891648401540) (lf 918828891648401540)) (lf 468396903785332744) (lf 141300197695649) (lf 69826438291503)) (node (lf 12147990677) (lf 26941189333009) (lf 7449747535) (lf 17249050875)) (node (lf 87421711769747) (lf 106115288719513) (lf 14967070931) (lf 3195173))) (node (node (node (lf 1543577607) (lf 105562780467216) (lf 1543577607) (lf 1543577607)) (lf 55528894308389) (lf 35738356146207) (lf 1062975421309026468)) (node (node (lf 1771031555610981269512) (lf 138550679928886) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 8560118005452542083208) (lf 15369543813) (lf 2056439)) (node (lf 47832447049751) (lf 1466419) (lf 16040714383) (lf 140204578824383)) (node (lf 10537361549) (lf 9150449853405433594024) (lf 53332690034775) (lf 3244337))) (node (node (node (lf 7305658333200028598407) (lf 1245208) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1026919682631049348) (lf 140200686117051) (lf 9076870068535266394278)) (node (node (lf 10134659219) (lf 125359358771296) (lf 10134659219) (lf 10134659219)) (lf 11879686309) (lf 13356277897) (lf 17114783959)) (node (lf 118209782145171) (lf 32988906012708) (lf 1761491) (lf 141303956119745)) (node (lf 1318945) (lf 9224227824150620029082) (lf 123710025195735) (lf 3326271))) (node (node (node (lf 9731907717) (lf 139648446742556) (lf 9731907717) (lf 9731907717)) (lf 127005875314855) (lf 292768064666468384) (lf 136904835899561)) (node (node (lf 10182728842672787832836) (lf 2080894) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 7449468967) (lf 1679437) (lf 8389615675)) (node (lf 17593863946260) (lf 34088551759894) (lf 51682885550102) (lf 3211529)) (node (lf 53330676293661) (lf 68723570810909) (lf 9371954918371161194702) (lf 3178833)))) (node (node (node (node (lf 4630814725) (lf 3244399) (lf 4630814725) (lf 4630814725)) (lf 123705863905425) (lf 139100905906333) (lf 1876069)) (node (node (lf 9961593105864873598982) (lf 100067638165556) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 101716168335525) (lf 9445602264933595480224) (lf 140203773452495)) (node (lf 17044108140563) (lf 35737416572945) (lf 7449862223) (lf 1153060609606910140)) (node (lf 120407194820755) (lf 136901614297241) (lf 16980386011) (lf 3211559))) (node (node (node (lf 4764917767) (lf 1179664) (lf 4764917767) (lf 4764917767)) (lf 10773132750418941878276) (lf 69823216705591) (lf 61029808365607)) (node (node (lf 114910844690577) (lf 125357211287616) (lf 114910844690577) (lf 114910844690577)) (lf 163831125229612) (lf 1468220762757849094) (lf 2056419)) (node (lf 84023517546408279781031942) (lf 3959873587) (lf 53331750395921) (lf 9445881521099197104318)) (node (lf 6936696433977169445004) (lf 9150449853405299277976) (lf 69825498701911) (lf 3195187))) (node (node (node (lf 22541666164743) (lf 86871887822876) (lf 22541666164743) (lf 22541666164743)) (lf 30239321546759) (lf 106115691307167) (lf 9076870067985174806694)) (node (node (lf 12013723795) (lf 139653010145376) (lf 12013723795) (lf 12013723795)) (lf 12684992677) (lf 127557309087940) (lf 16577650871)) (node (lf 118209782145159) (lf 101716973625493) (lf 14430134419) (lf 1157564758855778496)) (node (lf 53328528793629) (lf 68723839311931) (lf 140202833862871) (lf 3293509))) (node (node (node (lf 92919001391241) (lf 105563719991326) (lf 92919001391241) (lf 92919001391241)) (lf 127005875298439) (lf 35738154827808) (lf 1941613)) (node (lf 10268876947) (lf 11879702695) (lf 7315497029) (lf 16980599003)) (node (lf 88520954929301) (lf 105015642742935) (lf 999917328870719638) (lf 3162383)) (node (lf 53330676293649) (lf 95509714816837451367415836) (lf 6510329936) (lf 3293521))))) (node (node (node (node (node (lf 1106053) (lf 3162463) (lf 1106053) (lf 1106053)) (lf 106113677910169) (lf 139100906021045) (lf 6510215200)) (node (node (lf 9887797121270329483268) (lf 1294366) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1035927981531652230) (lf 106115691323553) (lf 139104127590605)) (node (lf 99516339658901) (lf 11745419407) (lf 15906480325) (lf 1144052860663316666)) (node (lf 720660063086346376) (lf 9076653869361651826838) (lf 6376087635) (lf 3277077))) (node (node (node (lf 13221568645) (lf 3187075) (lf 13221568645) (lf 13221568645)) (lf 8265006124671624773784) (lf 1564735) (lf 486445941139456036)) (node (node (lf 113811198713999) (lf 105565330604086) (lf 113811198713999) (lf 113811198713999)) (lf 97318121808009) (lf 1679557) (lf 1007715)) (node (lf 47830836387863) (lf 106114751783057) (lf 16040730831) (lf 69827176546366)) (node (lf 33537319477269) (lf 136901614280873) (lf 1843357) (lf 3195179))) (node (node (node (lf 13355786375) (lf 98966247473176) (lf 13355786375) (lf 13355786375)) (lf 125906229469349) (lf 96111964126363120197550110) (lf 468430992672604198)) (node (node (lf 7674638256168252850312) (lf 139650862661696) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1417261) (lf 15503909063) (lf 1728691)) (node (lf 100615985504407) (lf 12148170899) (lf 14027432081) (lf 141304359002305)) (node (lf 105014166282391) (lf 8254906427) (lf 69825364451415) (lf 3244349))) (node (node (node (lf 84122371432583) (lf 117658213859356) (lf 84122371432583) (lf 84122371432583)) (lf 10846928735012546469894) (lf 140200551866527) (lf 66527500738601)) (node (node (lf 15944596496403) (lf 139653278580836) (lf 15944596496403) (lf 15944596496403)) (lf 8707709976289488437388) (lf 745549) (lf 1153058410315186360)) (node (lf 7896026205551489900678) (lf 846777897163456660) (lf 1613973) (lf 3227907)) (node (lf 53328528793617) (lf 35738221977629) (lf 140202699612375) (lf 3342663)))) (node (node (node (node (lf 1089541) (lf 3318163) (lf 1089541) (lf 1089541)) (lf 123708011454623) (lf 139101174472885) (lf 17248821457)) (node (node (lf 95118293082253) (lf 100066832859176) (lf 95118293082253) (lf 95118293082253)) (lf 26940786663433) (lf 141300197728433) (lf 138554371571884)) (node (lf 12147957909) (lf 8781505959783715618958) (lf 1695823) (lf 68727664902204)) (node (lf 828750302635262088) (lf 101717107974297) (lf 1794259) (lf 3277083))) (node (node (node (lf 13221798021) (lf 86871082516496) (lf 13221798021) (lf 13221798021)) (lf 29140078370853) (lf 35738356211759) (lf 1062977070778040516)) (node (node (lf 1187857) (lf 126456051843126) (lf 1187857) (lf 1187857)) (lf 6789194545579406164104) (lf 1613957) (lf 811059)) (node (lf 30238650327059) (lf 864788446912544912) (lf 13893165199) (lf 141304358953199)) (node (lf 270233571774595084) (lf 136902151184537) (lf 2072733) (lf 3326251))) (node (node (node (lf 11208417415) (lf 123155503644696) (lf 11208417415) (lf 11208417415)) (lf 810742502202318980) (lf 96114251522628260181950494) (lf 127008828350631)) (node (node (lf 3422724115) (lf 1753174) (lf 3422724115) (lf 3422724115)) (lf 4094009381) (lf 127008023044231) (lf 16712130775)) (node (lf 118209782161559) (lf 837769598330101906) (lf 6107619411) (lf 141304224751841)) (node (lf 8191210140627843104910) (lf 16845889723) (lf 52232641437727) (lf 3244351))) (node (node (node (lf 11342520455) (lf 1277980) (lf 11342520455) (lf 11342520455)) (lf 96218610196615) (lf 140200551768223) (lf 136904835915945)) (node (node (lf 29139004497941) (lf 139653412798566) (lf 29139004497941) (lf 29139004497941)) (lf 7449485359) (lf 1794253) (lf 2056315)) (node (lf 13745439023113) (lf 34088551858214) (lf 51682885648454) (lf 3326211)) (node (lf 53328528777241) (lf 68723839311901) (lf 122609976598687) (lf 3260747)))) (node (node (node (node (lf 1409392645) (lf 3342701) (lf 1409392645) (lf 1409392645)) (lf 106113677893777) (lf 103915996946589) (lf 194620404039779)) (node (node (lf 918828892453732493) (lf 1376296) (lf 918828892453732493) (lf 918828892453732493)) (lf 468400752277372936) (lf 7121298999747529801888) (lf 1648386740300070990)) (node (lf 12147925125) (lf 35737416605737) (lf 6375989319) (lf 17249050861)) (node (lf 102815008792731) (lf 136902151184567) (lf 16846151899) (lf 3227941))) (node (node (node (lf 2617319431) (lf 117657408552976) (lf 2617319431) (lf 2617319431)) (lf 55528088969221) (lf 69823350956079) (lf 1892455)) (node (node (lf 2951623176328392572936) (lf 139650191573046) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 8560118009301034123400) (lf 1630279) (lf 2023651)) (node (lf 47832446984199) (lf 3691421747) (lf 8781650092566125265038) (lf 9445881521099734106334)) (node (lf 12684861595) (lf 9150449853405433594008) (lf 69825498701915) (lf 3260721))) (node (node (node (lf 1122313) (lf 136349643374616) (lf 1122313) (lf 1122313)) (lf 1368103) (lf 106115691372719) (lf 8781695141208057757862)) (node (node (lf 10403094675) (lf 126458870415456) (lf 10403094675) (lf 10403094675)) (lf 12685025453) (lf 15638077639) (lf 17114783927)) (node (lf 100615985488007) (lf 32988906012692) (lf 1794259) (lf 1157564759124410592)) (node (lf 18144022470681) (lf 1548349) (lf 140202833862875) (lf 3350935))) (node (node (node (lf 92919001325701) (lf 92369580261406) (lf 92919001325701) (lf 92919001325701)) (lf 127004935774343) (lf 35738289143856) (lf 15638241449)) (node (node (lf 10182836931262867980292) (lf 138555109113976) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 4228243471) (lf 5436448837) (lf 8523833435)) (node (lf 13745371906056) (lf 101717107957927) (lf 118211661586583) (lf 3227913)) (node (lf 35736342700049) (lf 68723570745373) (lf 8265145767599913156766) (lf 3211601)))) (node (node (node (node (lf 2508919334607006007301) (lf 3285391) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 123708011454617) (lf 7084401006900703232156) (lf 59930162520133)) (node (node (lf 87420906365063) (lf 105565196386356) (lf 87420906365063) (lf 87420906365063)) (lf 92919941079177) (lf 9445602264933327044768) (lf 140203773452463)) (node (lf 30238247673875) (lf 11215841098488869093392) (lf 7449731087) (lf 2089087)) (node (lf 981886983952629915) (lf 106115288703145) (lf 2072795) (lf 3227943))) (node (node (node (lf 4765048839) (lf 138548129792016) (lf 4765048839) (lf 4765048839)) (lf 10773348923201055662084) (lf 69823216705567) (lf 56631493189671)) (node (node (lf 6493974569610265067656) (lf 126456722931776) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1433773) (lf 1468229558850871302) (lf 2056403)) (node (lf 87421443301523) (lf 3691405331) (lf 1513254010252525584) (lf 9445881518900173848766)) (node (lf 1302559) (lf 1531963) (lf 53332690001951) (lf 3227955))) (node (node (node (lf 13745036271621) (lf 92369446043676) (lf 13745036271621) (lf 13745036271621)) (lf 56628540153895) (lf 140200686117039) (lf 1908841)) (node (node (lf 14161207443) (lf 126459138850916) (lf 14161207443) (lf 14161207443)) (lf 11611185293) (lf 114362498449544) (lf 2039929)) (node (lf 6715326495144419672198) (lf 846777897163571364) (lf 14698569875) (lf 1157563659344150720)) (node (lf 18144022437905) (lf 33539064504349) (lf 123710025162911) (lf 3342661))) (node (node (node (lf 10268844169) (lf 117658348077086) (lf 10268844169) (lf 10268844169)) (lf 819750800968704134) (lf 106115691421873) (lf 68726792429645)) (node (lf 99516339626131) (lf 12819243183) (lf 14027432133) (lf 16980598971)) (node (lf 88520954929289) (lf 7010591510958326464662) (lf 1108007568553951382) (lf 3211535)) (node (lf 88521357631641) (lf 106115557187765) (lf 53332622835744) (lf 3342673))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x76c47ec43108f1 0xdfc35d838691ff 0xe1e1a1838286ff 0x446088824506cd) (w 0x1114480c6f10e51 0x115422f82c49207 0x2416354872888ab 0x241e03680790019)) (q (w 0xd82484c5bf0ae9 0x2436206890b8742 0x243e36a85ed0af5 0x12488c5c51205) (w 0xdba489c05d00c2 0x8fc15e844304b2 0x1d8c3b487930f52 0x245600287610ece))) (q (q (w 0x195248bc30d0155 0x1cda48cc6bb0d8a 0xdc248dc6b90d7e 0x247e394891d8d56) (w 0x15c2490c5d909e5 0x40400649238d62 0x249e19b8370924b 0x1b542bf4929826a)) (q (w 0x1bc4388492b8292 0x24be0a2800c925b 0x1ae42c14931827e 0x176c260857d8afa) (w 0x24d625785689267 0x3bc1ab4937822e 0xd2c1a481a09273 0x242609389089277)))) (q (q (q (w 0x114e229845d0589 0x23d222ec2070319 0x231249ec6e90d96 0x1faa49fc74b0e86) (w 0x1b3437549419052 0x1d0c37249438cda 0x251e236837e928b 0xe0a4a4c6790dd9)) (q (w 0x18ba4a5c6d708da 0xe64453494d8cee 0xeac447494f9122 0x19624a7c94f072a) (w 0x131c2c04951898e 0x2556354872492a7 0x1bec38e49578ade 0x17c4264858292b3))) (q (q (w 0x13242be45838daa 0x2576219872892b7 0x21924afc3a71291 0x25860c6845d03fe) (w 0x21f44b1c21310b9 0x4e24b0c18d12c2 0x90416241398f16 0x259e087886092cb)) (q (w 0xb124b4c6bb06c1 0xbcc1b7496b8652 0xcdc1ac42f385ee 0x25b6087889c85ef) (w 0x22924b7c6c10e39 0x43c4514971821e 0x1eb440787f092e7 0x1ba24bac2bd09d6))))) (q (q (q (q (w 0x9cc1c249778d9e 0x25ee36886e892f3 0x40c4bec34706c1 0x2606081800c92ff) (w 0x146e28d851f12ad 0x3228fc6790dd5 0x9041b349578992 0xaf43b887ae9307)) (q (w 0x261636b83828f5f 0x11644c3c27306fd 0x90422a84989313 0x1abc314498b881e) (w 0x24ae2f8892a931b 0x259a4c7c1ff030d 0x16b427949678212 0x22724c9c5a11323))) (q (q (w 0x223a446c88d0732 0x223644683a5071e 0x265627084ff09c5 0x16024cbc2d50589) (w 0xd2c00649998992 0x2676136837e9337 0x1b9a232c4650589 0x1ca24cfc6cb0e86)) (q (w 0x1b1c1c249a18dee 0x1eb415e49a38d72 0x269636586e88f5b 0x269e3388277056d) (w 0x26a619482410571 0x324d5c9050ae1 0x63a4d6c14d0286 0xe124d7c213020e)))) (q (q (q (w 0x50400649b18dba 0x1c424dac14b1367 0x45c4c049b787ea 0x139401283649373) (w 0x129c2d585010846 0x155c2ac84f3001a 0x164436449bb8d8e 0x342798347137b)) (q (w 0x26ec2b484af094e 0x131c46749bb9372 0x129c28084e4937f 0x155c2ac84f3120e) (w 0x16443a0875a9383 0x129c279858d0b3e 0x324e0c9c10ad2 0x271608689c381fa))) (q (q (w 0x1fc0c349c19382 0x272603f818c938f 0x211e42383911091 0x211c1ce83a91139) (w 0x272e38a86c8908f 0x63a4e6c43306dd 0x16642fa49cf820a 0x14c26189c08beb)) (q (w 0x9fc18286510c96 0x274625686329383 0x26ea4e9c7050d91 0x9fc15f82c31326) (w 0x27561fa83549377 0xe8c1d383911375 0x7a442249bb8dd6 0x13ac4a0881a93af)))))) (q (q (q (q (q (w 0x8b414949d98d32 0x2776355895c93b7 0x1cda4efc5bd139a 0x20943b349e18df6) (w 0x279600287a913c7 0x18bc31982e10d1d 0x101c20c82c493cf 0x278e4f187ec93d3)) (q (w 0x24ea4f5c4eb000a 0xe0c0e881d30402 0x27be25a89e693db 0x13aa4f8c33706a9) (w 0x16f42b749e393c6 0x27d6343862e93e7 0xb124fbc33706dd 0x18a2204c409083a))) (q (q (w 0x1dc43b7441d846a 0x1dc61a380e28edf 0xd8423182dd0589 0x27e61a1838706c6) (w 0xa4a4bec0ff12f9 0xd2416249fb846a 0x27fe21989f693fb 0xb12500c6fd0d91)) (q (w 0x4b42ba4a038e06 0x5e2503c5bd140b 0x28144534a09824e 0x282e36686e4940b) (w 0x10442294a0d8c96 0x283e10184a1093e 0x28463b487670009 0x208a509c06302f1)))) (q (q (q (w 0x46c0ba4a158f5e 0x286627e870c942f 0x286e13d89fd0705 0xb1250ec34306bd) (w 0x279415e4a1f84e2 0x1ea63d482bc93cb 0x1892510c6af06dd 0x1fb42754a238d4e)) (q (w 0x28961ff82c48fdb 0x101620b84050589 0x289e472874311cd 0x23d4514c74311e5) (w 0x28b616e83609457 0x2872070c0e1069d 0x1d9c4894a2f8722 0xe441c347678ed2))) (q (q (w 0x28c634486308ed3 0x2192519c12506e9 0x1ca251ac1fb03de 0x1d840024a378d56) (w 0x111451947618ec6 0x28e622c84968ec7 0x15d251dc1ef0c01 0xa6c24b4a3d8236)) (q (w 0x28fe09481788537 0x5d2520c1e31411 0x1bec39c4a4381ca 0x1a642168a14948b) (w 0x291e392872905f2 0xdca524c5bd11e9 0x16f44df4a4b866e 0x27cc2a689ca937f))))) (q (q (q (q (w 0x1bac1bb84c7119e 0x193c32586cd096e 0x277c4584377941a 0x131c46784b7140a) (w 0xddc3a889bf04ae 0x1c245158855141a 0x130c4dd4377941a 0x193c32580530d9a)) (q (w 0x15cc35883729377 0x272e3588572937f 0x1d024efc3910dd5 0x3c40bd4a0588da) (w 0x131c50388ce949b 0x293e45884b710aa 0xd5c528c6ab0e21 0x295619a835694a7))) (q (q (w 0x295e2ab87010d92 0x24e443784c31325 0x2154458833707d2 0x28ae4608a4f1456) (w 0x293c515874b11e9 0x293e19a83829457 0x192c36683970dd5 0x23ca52cc8c11456)) (q (w 0x6cc0e8437786ee 0x16f444d41b383a6 0xd2c3644a5b9126 0x6540714a5d8ab2) (w 0x228a530c10114bf 0x1b3437289bb1456 0x26ec4514a2b8c96 0x296c4f189129377)))) (q (q (q (w 0x139425384f314ae 0x162427d85390b76 0x181c30080570242 0x5ec0ba81ad035e) (w 0x131c32780ef119e 0x21540fd8a2b0736 0x130c3728a5907d2 0x26ec32586cd0dd6)) (q (w 0xddc261899310de 0x6be03880c0835b 0x1b341bbc39d0dd5 0x2702327c1ad0c96) (w 0x1bac37283b1075e 0x17ec32580530d9a 0x72a0d6c64f035a 0x10c44fb464b81ae))) (q (q (w 0x203c3fe853e8c9f 0x26ee0ee86009227 0x1b224e0c5550afd 0x20221e9c3d307a2) (w 0x25062e984eb1282 0x2aa0d7c08b035d 0x20c0c740ab860e 0x11f2515c3b113c7)) (q (w 0xfd44324a57863a 0x298e354856e94b3 0x228a532c3a90dd5 0x102c5124a678752) (w 0x29a616e8422944b 0x108621082c10849 0x18c2212c3910dcd 0xfa423e46e78a0e))))))) (q (q (q (q (q (q (w 0x29b601284e494d7 0x11f2537c5550ad1 0x2362538c3ef03da 0x6b450688f50e92) (w 0x174421c8728941b 0x29d6357862694e7 0x1ab43214a7786b2 0xc9c5124a798ae6)) (q (w 0xd7a53dc49f0936 0x1ad435d871d0c5a 0xd7a53ec6ed0dd2 0xb6c38e86c105aa) (w 0x2a0630c865894ff 0x582541c6cd0cd2 0x25da542c009000e 0x176c2bd4a878eaa))) (q (q (w 0x156c2ea857a9513 0x5542ae85809517 0x5540064a8d8dba 0x116c2ee873a951f) (w 0x10441624a918dba 0x179439d44118802 0x1f6641487d89527 0x9441af4a958fee)) (q (w 0xe1254bc2c1068a 0x1a9254cc05100a6 0x1a544ba4a9b8a5a 0x103424b4a9d8d26) (w 0x2a863568646953f 0xa0a551c6190ca9 0x268c1c18aa5860a 0x2a645524aa78d8e)))) (q (q (q (w 0x53c2c083850706 0x63c0128362954b 0x17444814aa98216 0x273e03c89ce9557) (w 0x2ab634884b70cb9 0x95c557c11b0709 0x63401181889563 0x1b3433486ea9567)) (q (w 0xd841e48a68956b 0xbf424f4a6986c6 0x2ade2058a2508a6 0x126c250832b08a5) (w 0xc9c051830e9573 0x102c5128ab708a6 0x9ec1c0430f9572 0x2aee2a68572956f))) (q (q (w 0xb12550caa10ae5 0x65c1ea4abd88a2 0x1b5c22d8380957f 0x2a463a68a909583) (w 0x265a561c04f04fd 0x11c32c499785fe 0xd9c1a28996958b 0x15a24cbc4a106c2)) (q (w 0x1b141b14ac7821e 0x2b2e2aa8ac69593 0x23823b7c76f0009 0x4d44434acd8cce) (w 0x27c0634acf9162 0x11c61e4847095a3 0x108a232c46b08c9 0x9341b14ad38586))))) (q (q (q (q (w 0x2b5e184838095ab 0x1b5c37d846b0e72 0xe1c182838495b3 0x185432243058686) (w 0x2ade36d8ab695b7 0x11c256ec6db070d 0x138a238c387060a 0x28b41b14adf8996)) (q (w 0x240038168945b 0x2b8618e883c8013 0x11a41bf830703a1 0xbf617e837e860f) (w 0x11c2571c6150c8d 0xd0c1b0830513f2 0x116c36b838688e3 0x2b96052853693f3))) (q (q (w 0x2b661a18ad913d1 0x15a4573c4ad04a1 0x1d544bd4ae986c6 0x59c005816295d7) (w 0x83c229849e82c7 0x2bb6027838082cf 0x2bbe20984030589 0x2bc657783031489)) (q (w 0x127a579c6c10e71 0x15a217ec45705fa 0x1bc43934af5804e 0x29ce3788a7295ef) (w 0x218a57cc4b709bd 0x1cea57dc8b507de 0x1aac3778371084e 0xd0c0a3894a95fb)))) (q (q (q (w 0xb14233873a95ff 0x265c24d4b019406 0x1ad439f4997881e 0xd1c0b4473d8e7a) (w 0x174448041698686 0xac16f82508e7f 0xb7e29a89168057 0x1da2055c04b0155)) (q (w 0x1b3c37247698da2 0x3861e880e0922f 0x1baa1e8c6d10849 0xe2c4fc44258d9e) (w 0x2bfe1c78afe93f3 0x2622486c1071219 0x5642c1498982ae 0x26be1d089ae8b07))) (q (q (w 0x26a24d3c06f134d 0x8440d749a9873e 0x2bae1d18aea835f 0x286a53fc41914fd) (w 0x82c55c4a1b8db6 0x2a9e35c8aa69573 0x2bc228dc5cd0a35 0x82c1874af1891e)) (q (w 0x1db63b68004861f 0x123b2c7650009 0x1e9415e40058ed6 0x1e963d382bc8ed7) (w 0xd0215ec7ab0579 0x1f041a047a78f7e 0xd063de83408f57 0x13aa3dec7e909d5)))))) (q (q (q (q (q (w 0x1fbc27547bf8fd6 0x1fa63f884ea8f83 0x154a275c7f309d5 0x20142a947eb9006) (w 0x154e40085528fdf 0x1f2a30bc8110c2d 0x209c3be47cb904e 0x1e6e413879a8efb)) (q (w 0x201a3f0c8270fc1 0x209c40c47f1904e 0x1dae413876a8fe7 0x154a3dec8270f79) (w 0x20a43bc4553904e 0x1e5641487948ef3 0x20523e2c8290f89 0x20a43b248019052))) (q (q (w 0x1e9641487a48ecb 0x1efa1a0c8290681 0x20943bb47bf9052 0x1e1641287848eef) (w 0x1e7a3cbc8250f2d 0x20943ed479f904a 0x1f8e41287e28fb7 0x1eda3d3c8250f4d)) (q (w 0x207c3fd47b7903e 0x1640f80048ff7 0x1f0215ec81f0579 0x203c3c447c1903e) (w 0x1e4640787908f13 0x1f923eec80f0fb9 0x203c3fe47e5901e 0x200e407880c8ffb)))) (q (q (q (w 0x1fa23b6c80f0ed9 0x1f5c3ea47e9901e 0x1e063eb87808fab 0x1dea3d1c7d70f45) (w 0x1f5c3dd477b8fae 0x1f5e1c989888f77 0x2bc2402ca1b06fd 0xe7c4c5447f88fe)) (q (w 0x203636e8aa4900f 0x18d2407c23514ed 0x15a436187130cfa 0x205621889289023) (w 0xd5240cc2350c55 0x21ca40fc235131a 0x2792412c3e707d2 0x8cc413c33b0672))) (q (q (w 0x942414c35b06ae 0x26261b18a2d004a 0x262e218813506e1 0x9d44c6c6db0cb1) (w 0x175c2f084f29437 0x28b4211836094ef 0xd5a211c6c10e06 0xd1c1b14aa5866e)) (q (w 0x2c0e232898495e3 0x11f2582c43908f1 0x4340064b0787ce 0x2c2e1f38b049613) (w 0x18a416684fd12e9 0x17243f44b0d8c4e 0x10c445b45c98b9e 0x205445845cf8872))))) (q (q (q (q (w 0x2c3e0a5800c902b 0xd0c588c24506c5 0x2c5633088e89627 0x2c5e1f483ef10c1) (w 0x2c664d182730019 0x127a58dc3e711fd 0x11fe577847f08be 0x126c193832b1579)) (q (w 0x115c24f4abd8942 0x11fe23f849a963b 0xd1458fc02d06bd 0xbfc1628a97952e) (w 0x265c250849b14fe 0x189c353870c94ff 0x2c8e170868c9643 0x1c741af8b258a12))) (q (q (w 0x1cea593c6b50d76 0x103c53f4b298df6 0xd1454b836094ff 0xcac19382c4952f) (w 0xa6402b80c8864f 0x2cae144822d0056 0x1eb2596c11f1421 0xdb421e82930462)) (q (w 0x16dc4d04b2f8886 0x2cc635f85809343 0x2b6a599c0ed02f5 0xd1455f4b3584be) (w 0x5e41b68296966f 0x15740a980e29673 0x3fc0ca83471677 0x2cfe1938832967b)))) (q (q (q (w 0x17408f876d165d 0x2cbe59c817500c2 0x218a5a0c0050f19 0xdc25a1c833042e) (w 0x2d1e08f8b45867e 0x56c5a4c4590705 0x2d2e36e83430716 0x285a5a6c2590f51)) (q (w 0x16dc3004b4f83aa 0xa4c558817496a3 0x2d4e36a8b289563 0x112622482bb0899) (w 0x113645b846110f5 0x113422c845b1115 0x2d561c58a1c889b 0x2d5e38e85090d19))) (q (q (w 0xdc25acc5e709e5 0x2940624b5b8d62 0x2d7e15e87c896bb 0x11845a94b6187fa) (w 0x1e1a5b1c7470be2 0x5640064787800a 0x1aec1a3857f16cb 0xb5616a825096cf)) (q (w 0x16cc5b383651656 0xa242b484af0c02 0x8dc2524b2b8aaa 0x2ac25b3c6250c4e) (w 0x28741b0822d01ca 0x2ac636e83430716 0x5d25b4c0e70355 0x1ea25b5c11f01ce)))))))) (q (q (q (q (q (q (q (w 0x10a42178b390ece 0x2dac23e83eb08f6 0x2ce61698b608ecf 0x18545b6c25f0c8d) (w 0x11142e2872a96df 0x2dce26284de96e3 0x13ca487c4c1121d 0x2dde2f78b758bd2)) (q (w 0xdba5bcc0e70ed9 0x9741b94b7b8d56 0x22c03a80c896fb 0x2e063a3849c96ff) (w 0x1b545c1c7471651 0x23bc2f888ef117e 0x2dbe25b84c716de 0x125a568c06915a1))) (q (q (w 0xe2c1c14b858716 0x28d45a58862970f 0x11645c24b8983de 0x10fe21f8728970b) (w 0x2e142268b81116d 0x48c0bc4b81837e 0x4a45964b8580ba 0x5da5c5c373165b)) (q (w 0x2e2c1b5833f01ee 0xdae3c28295046e 0x2dbc263846111dd 0x1b225b7c5550af6) (w 0x57c37d861b068e 0x15fc26384c911de 0x2dbc0afc5550af6 0x2dbe1b4816b166a)))) (q (q (q (w 0x15ec48784c70d45 0x1d1c4f08b2908be 0x2dbe2aa8b6f11ce 0x2dbc5c5c5b30c01) (w 0x239c59a88ee96df 0x2dbe5b786d50db2 0x256a5c6c12506e1 0x2e2442e495b82b2)) (q (w 0xfe25c4c1ef03c6 0xf145c7c76b0f86 0x125c22d87569723 0xdac1b74b938942) (w 0x189c148828b0f52 0xdae35586a70dea 0x2e5622582bd0fa1 0x18541354b978782))) (q (q (w 0x1c4c5c8870c9733 0x1c4437989409723 0xf043934b9b925a 0x2e763f489410f5a) (w 0x12924ccc1591331 0x15f25cfc62b00c2 0x13242798ba18bde 0x1c420acc00d02b2)) (q (w 0x2e961f18ba38dea 0x2d925d3c6d50e81 0x5745474b6582a6 0xbb41778726951f) (w 0xbb4177872a9753 0x2eb63a389589757 0xeea5d7c12313d5 0x2ec61b383650686))))) (q (q (q (q (w 0x1740bc803b0529 0x1a1440087b29767 0x2ed616684f90642 0x204e3de88130d09) (w 0x21ba5dbc2cd09f2 0x2eee0f78bb98b5e 0x2dec5d44bbd91e6 0x1ec25bdc2ed05d6)) (q (w 0x2f061908bbf8ed6 0x1fd25e1c01b0c55 0xdba5e2c53f0f7a 0xb241458bc1087a) (w 0x13dc312862b0d5e 0xa2c1b74bc7978a 0x2f26312862b0d5e 0x22c45bd8bb5178d))) (q (q (w 0x15ea5dacb4b08e6 0x22145e5c6d9098e 0x2f1427b86250c2a 0x16dc5da8555176e) (w 0x2ed628985b30b8a 0x2dba342c2cd0d09 0x2d9c30a869708e6 0x1f6440087f30d0a)) (q (w 0x2e0429f87f70fea 0xc825b7c311081e 0x202c16482ed0f6e 0x13e42e9862b1792) (w 0x2e045b784e709ee 0x103c23985130622 0x82c41e47b7837e 0x1b540af47b78f6e)))) (q (q (q (w 0x2d9c2dc86151116 0x1f644008685178a 0x144c2d9853f0fee 0x8b45cf817a9017) (w 0xd8450e868501ca 0xd0c1c587d91002 0x5ac29f880b0fee 0x57a405c40f0a26)) (q (w 0x3941b286bb0686 0x1854116829102f6 0x13dc27c86250c56 0x5ac5da87b71016) (w 0x13ca0afc40f0b66 0x202e2cf87b78982 0x1f7a5b7c5ab0afa 0x2e0600d84a50ede))) (q (q (w 0x2e04315823713d5 0x2e7e06681291026 0x2ed61a1838b06c1 0x21d25cfc5b7173d) (w 0x46c5b74bcd8b5e 0x2f460318bcf82f2 0x181c30085b302be 0x2f4e36e89c082bf)) (q (w 0x13e43158291179d 0x16dc5e88bc509ee 0x2ca25e7c5130b66 0x56c4e04bd188da) (w 0x22c44438bd58dba 0x144c2d98bc50b72 0x1b7408d89c097af 0x18ac14888b102f2)))))) (q (q (q (q (q (w 0x16cc5eb84f709f2 0x5e4147837297af 0x18ac00d817a97b3 0x4a43b2823700c2) (w 0x2d9c3578bd9023e 0x1fdc3ec88010d0a 0x20242e947d98a7e 0x4a409288018eca)) (q (w 0x1abc11b8bd9023e 0x13dc27c86250c56 0x144c5eb87d909ce 0x2d9e36a89c09013) (w 0xc740bc88c70236 0x57c5e7880900c6 0x2ef430085b30c0e 0x5ec5cf817882bf))) (q (q (w 0x2f1c03183190a7a 0x22d45bd85b70a26 0x171444484731696 0xc6628985b7176e) (w 0x20264448bd51169 0x10cc5e484f70fb1 0xc64462831d1012 0x16cc2e285b7176e)) (q (w 0x1abc32343198a26 0x2f64476828f0fb3 0x46c25b84c702f2 0xa3e2aa89c10af6) (w 0x2704404c937151d 0x2ebc4a04b9f8aaa 0x1b545cf88b4975f 0x1b5414785b311f6)))) (q (q (q (w 0x16cc0af831911f6 0x57e5de86070c02 0x19fc19087bb09d5 0x17043868ba90596) (w 0xa3e378892d0b6e 0x103424b838b1161 0x2e244608319889a 0x1eee0f181fb03aa)) (q (w 0x2e2617682eb06e9 0x5b4094801f1421 0x22430f862102e2 0xf0c3bc86b306e2) (w 0x2f045a387b30f6a 0x7e1668b970642 0x4a400282370529 0x2d1c1ba87c902e2))) (q (q (w 0xaec17682eb07f2 0x2e6c3798587003e 0x226166867f1282 0xa2c30fc2ed06dd) (w 0x2c8416586ab06d6 0x154a1b5c7130e1a 0x1c4400f8b97168e 0xc845e087b10dea)) (q (w 0x1f1a00fc67f059a 0x1c4411b83f91422 0x5c409486ab052a 0xbac5a3837506de) (w 0x7c0b8c2bb05da 0xdac166808909d2 0x78c0fc828f0f76 0xc441a881ef03f6))))) (q (q (q (q (w 0x181c2898bc48113 0x1bc4386867f0b6e 0x25d41f180f686d7 0x1e0c3c6813d0002) (w 0x5e406687bd0f82 0xd441b5806302f6 0x16dc2e286070a26 0x19fc49682cb1752)) (q (w 0x25d2000c6f10e1a 0xb2c3788ba907ba 0x1a6430a86b286d7 0x20844ba8b9d067a) (w 0x3343e087eb0fd2 0xa3c031817b02f2 0xb2c33f800106d6 0x17142db870d1752))) (q (q (w 0x181c28986f1125a 0xa3e16587128003 0xf745d1436b8d02 0x1c3433f853e8f8f) (w 0x2f043dc86f50ffa 0x181c289836b0642 0x1fdc1a086b29043 0xa5406686210a7e)) (q (w 0xd061a8817b02f2 0x1d940438b6907f1 0x14fc3fb87790f8a 0x14fa3bcc06100ba) (w 0x8dc0948a110ff2 0x5e414a8341023e 0x161c2c4870d0ef2 0xd444a08b9b0de6)))) (q (q (q (w 0x16e45e243418a26 0x181c28983411283 0x13dc511870c8683 0xbac1a04a238cfe) (w 0x288c1b588210576 0x1eb21a0c0890c0e 0x181c51185131226 0x2a5429f48218f8e)) (q (w 0xd0418988209227 0x2e021a0c08906d6 0x1aca311c6231766 0x1e1c07b46218c42) (w 0x1e1e36c89c081ef 0x2eba410cb6711de 0x18a435982370b0e 0x188c1e188210c2a))) (q (q (w 0x16cc37a870d0e22 0x1882311c0cd0236 0x28440948bb30f56 0x2e6c38683f901da) (w 0x1f0c2e986f30b0e 0x1dac15e87a91006 0x3341a886230f5a 0xa545cc86288c43)) (q (w 0x1fa45d787a1046e 0x16e409281231702 0x5ec0bc80cd0c42 0xd04031831d062a) (w 0x181c28980011446 0x60af836b0112 0x24045d583c11781 0x17c44634089925a))))))) (q (q (q (q (q (q (w 0x8b45d8431590fa 0x14fc274801e8683 0xc845c887b90ffa 0xdac0b8401f86d6) (w 0x78c0fd81ef003e 0x2243dd8a2303f2 0x18042fe81fb03f2 0xd440af836b0002)) (q (w 0xf432340018622 0xbbc1758ada803f 0x22630a8626807b 0x190a0afca2506cd) (w 0x7a0b8c5170a3a 0x4940bc401f8076 0xdae50887b48643 0x1292310c5f11111))) (q (q (w 0x188447d462389ee 0x1eae213836e8c43 0x18923dac461110d 0x8dc5e147b98c2a) (w 0xe2c2078a1c8f77 0x200c4fc88fa9007 0x13a4273853e9043 0x205e3d7881689d3)) (q (w 0x1be439446858d0a 0x2da63a388c0952b 0x2e664798b9191ea 0x7a5cec4c70ca5) (w 0x17c44434bab8c2a 0x2ede21487a89767 0x18145dec5150e49 0x10b423c4bc38b82)))) (q (q (q (w 0x2e1e1a18b86978f 0x325e4c0cd01ed 0x10ac23c4bcf805e 0x17451f4bd787ba) (w 0x600088e0947f 0x2e7a404c5551011 0x6414a4b9f8dba 0xa3e166828e97b3)) (q (w 0x2f6e43a81151761 0x2f7611b80610531 0xdca5efc5f117a9 0xec5e44be1851a) (w 0x2f8e14b817902f6 0x13ca5f2c6dd170d 0x2f9e2c089c10a56 0x5ec14c80e50681))) (q (q (w 0x2fa64ad800c8683 0xd06144816b0681 0x16dc08f8b67116d 0x46c2d987bf0eca) (w 0xa5c1fb8b4c97d7 0x14fc2dc80631736 0x2dac50887f90fda 0x181c3008513147e)) (q (w 0x27405a47f9974a 0x2d362e08728816b 0x5d45b5c0e51761 0x8b45ed8b670236) (w 0x1e9421b82f10526 0x11ec3e383d707da 0x16cc144816b08fa 0xf5c5954b678c02))))) (q (q (q (q (w 0x21945cd8201022a 0x45b3883510fa 0x288c29f87f70a72 0x2cae30386010a26) (w 0x1de25b3c3ef08f9 0x2e6c3df83f70b12 0xd445958ba516ce 0x18c29f87f70002)) (q (w 0x181c30085131446 0x2cae21a847a8ef3 0x144c03189410ef1 0x1de63038a230c02) (w 0x25065cd83d70681 0x25042e285b9175d 0x2f740bc817b019a 0x181c51186010a26))) (q (q (w 0x244a3bcc0010ef2 0x2ce2489c62309ee 0xf04149862b05e2 0x174c21b8b609283) (w 0x1f243f887fb09d2 0x250411883fd0f86 0x9aa1fec3c10a26 0x1ea430a879f0ece)) (q (w 0x11ec149862905e2 0x14fc3bd87fe8ecf 0x1e3a043c4fb010e 0x34c2c48193000a) (w 0x3940ba80870356 0xfac3b3822d1762 0x174031891307fa 0x11ec1eb83c10682)))) (q (q (q (w 0xa241a8816b08fa 0x181c300851317ba 0x13045b2857c810f 0x16ac2cf84f3126e) (w 0x21c43e88c50aaa 0x1d9a043c6010b66 0x8b4315894105a6 0x18c07289131762)) (q (w 0xf5c0e1834102ea 0x5ac23e847b0856 0x144c5ee828906a2 0x404388c1170a) (w 0x21e3bc86010c0e 0x24b438886f30ba5 0xf045a3826a81a7 0x18541fc87650576))) (q (q (w 0xa4c59086290d02 0xc620e1c7c517ba 0xdd44318b3f1686 0xf043df8beb0b6e) (w 0x8c414683f9077e 0x11cc5ee83510386 0x70e3e2806300ba 0x8c614982591161)) (q (w 0x1fe42248b510f7d 0xaee30086070a26 0xbec34b8b510f79 0x8c41468ae30576) (w 0x70c5d283f70f4a 0x12f406983d71562 0x1f843f887f30136 0x1fd43e5877d0f36)))))) (q (q (q (q (q (w 0x18c489853f0fee 0x18042898bdd00ba 0x26e3038a2308e6 0x2d2069c35117c5) (w 0x1fdc09e853f04b2 0x6a43b2877f0f16 0xec06680d31736 0x26c0bc817b052e)) (q (w 0x288c300851317ba 0x18c5e2409b8c0e 0x5e408e8bae816b 0x26c2e285b9016a) (w 0x18042898bdd1446 0x2d4c479409b8c0e 0x22c41b8842711ea 0x16dc0ba8b99019e))) (q (q (w 0x16cc3b287bf17d6 0x33e289853f0fee 0x5bc08f8b2f1001 0x1abc146837306de) (w 0x139c27c86250c56 0x18c489805d019e 0x22c4067cbdd0a26 0x22d2069cab108e6)) (q (w 0x34c2078b9f019e 0x1c9a067c4730b66 0x1aec4e040d38df2 0x3940bc811b06ca) (w 0x4f614c822d02f6 0x270412f86d911d9 0x4f42078b9f116a 0x33c0bc82970236)))) (q (q (q (w 0x4941b940cf8b66 0x4f45cf88b0827b 0x189431586af051a 0x18c48980b509f2) (w 0x8b441088b0816b 0x5e414c811b024a 0x33c2e285b9016a 0x144c2d98bdd0136)) (q (w 0x404386070c02 0x15a428285b08003 0x26e0a9800c810f 0x137a05ac93702b1) (w 0x155405a40cf80d2 0x21bc2d085ad167a 0x2d60f181ef110e 0x56641685af107d))) (q (q (w 0x1a62000c0b50001 0x447040b59046 0xf745e34001959a 0xc4c18b87ac82df) (w 0x70e21b847a8353 0x113a000c001119d 0x1af43a042318fa2 0x40c5168ae88577)) (q (w 0x160218cc937068e 0xd0636e84c902ba 0x2ed21dfc9dd06e1 0x1c321fcc40d022a) (w 0x146432343fd8cfe 0x97c30a8663166a 0x113e25385688893 0x15f2273c5551795))))) (q (q (q (q (w 0x23c2282c11b096e 0xfbc38840018002 0x17042db87e88b13 0x174e3a189588b6f) (w 0xc3c53d830b1449 0x181a187c20b1572 0xc3c41e46978a7a 0x1d9e2d084f2861f)) (q (w 0x155408a8569094e 0x1de62aa890f10de 0x17ec3bc8bcd0eb5 0x1c7c5dc875a8ef3) (w 0x11e23bcc5fb0ef2 0x1df6514877b87de 0x131c27387310cb5 0x1df6218877c8eff))) (q (q (w 0x1e2e1c888b11182 0x49447a85c5077d 0x22c446083bf8862 0x1de444383910f16) (w 0x155449b478b8002 0x151c25584e48f1f 0x27043c7809a8f37 0x15ea3e1c5f10b06)) (q (w 0x1eda3e2c4c10bde 0x27042c08599094e 0x40c0a980e30ad2 0x322ccc555068e) (w 0x15543c785991332 0x1f2603484e28b33 0x42ccc6cf0b31 0x1e3c006478b8f16)))) (q (q (q (w 0x194c184827e8f97 0x1d43cd47d18cb2 0x138c4ca854a8f37 0x138c01384dc8fc3) (w 0x1fce12f87628fe3 0x23023fcc43308f5 0x2a3400647fb863a 0x134c4c085688fff)) (q (w 0x15541a087ff1003 0x1e2c37588b10f1e 0x323ffc0010d9e 0x15541a088218632) (w 0x244e14488b10f1e 0x221a410c9991041 0x33c006477d8efa 0xc642a384a7019f))) (q (q (w 0x179c3be883509e6 0x1e3c36782890af6 0x20024a0c555121e 0x1bac3bc89410992) (w 0x16643c785550d9e 0x23041df88869003 0x25060818568877f 0xefe2cc8801077d)) (q (w 0x16643bc877d1181 0x222c218847a8ef3 0x1fec3bc88c10ff2 0x1e2c3ff8599077e) (w 0x2c7c1b043bf8002 0x10c412f83748ef3 0x19b444388e9024a 0x22c436787c31182))))))))) (q (q (q (q (q (q (q (q (w 0x1b3c37286e90722 0x1e2e18586a28efb 0x174a3e1cb5313c2 0x10c26f47ff8a12) (w 0x41df877c9003 0x23a43f988868efb 0x16644eec8f50fe7 0xe443be866d1162)) (q (w 0x1b3c1df86e50dd2 0x164438343bf8002 0xefc1d189128e0f 0x20844ee477d8002) (w 0x20863c785550512 0x2082489c6f10e49 0x1bac33686e90e96 0xefc3be86cf0746))) (q (q (w 0x166444343bf8002 0x600083bf03c6 0xefe08a840506c1 0x233a2ccc5270d49) (w 0xf423d40018002 0x5c60b886048efb 0xdba410c0570565 0xdca4eec42f04c6)) (q (w 0x1db45968a2384ca 0x190a53dc7ad0f52 0x5c60b885150a22 0x15ea558c26d0701) (w 0xb4411e4ae98bce 0x194c5068654847b 0x1c3a506c6cb0e3e 0x166c2794b1f87d2)))) (q (q (q (w 0x8404c4b2f8b46 0x184a010c0c5018e 0x2d0e2f18b398a82 0x2625a9c7491349) (w 0xb64014850b0376 0x63a0ddc0c1018e 0x11fa5b2c0790216 0x2b1223fc45b0dae)) (q (w 0x1d2c4d24ac5808a 0xe14022818a934b 0x2e162e289ba96cf 0x291223fc74708fd) (w 0x1c40c74b9b8e8e 0x2ebe3a886e8973f 0x6325e3c6730dd5 0x19c1028bcb828a))) (q (q (w 0x624021818e80cf 0x2b9e2578ae697b7 0x2f8e1b18a2d04a1 0x24b25f5c32b092d) (w 0x6b432a4bed87ae 0x186431741ad8ca6 0xc2c56b4bef8cd2 0x2fc60ab800c95af)) (q (w 0x15542c04bf382a2 0x2fde13e8a8297eb 0xd0c3688aed0ed1 0x2bb602180c28ed3) (w 0x283a5fcc04f0505 0x6b2200c401064e 0x283e36686690c32 0x137228dc51b0a41))))) (q (q (q (q (w 0x100455c4521898e 0x82c19384968803 0x2ff63a5873a97f7 0x18025ffc15d17e9) (w 0xa3c23e4c018b6a 0x4b42b9428f87da 0x301630c86c89807 0xd9c1b08347179d)) (q (w 0x30260778174980f 0x7ec0ba4c0b83de 0x1cf418681d0981b 0x26ee2df89ba981f) (w 0x1b4c34e84c30ca5 0x24ae2aa892a9823 0xed25cec6d91739 0x304e0c381890106))) (q (q (w 0x2b1a60ac5e10e79 0x305e1b08c070d8e 0x15a260cc6d90b01 0xb841274c1b895a) (w 0x20462568810983b 0x307e1d580830315 0x13824a9c6d912a5 0x104c38e4c21898e)) (q (w 0x1602611c6890df6 0x8144e34c258982 0x30a61d18360984f 0x282a615c3371719) (w 0x1ecc18f4c2d8cda 0x30c618e847a985f 0x2572619c6910c85 0x19a4505495d8de2)))) (q (q (q (w 0x30ae2228c2a9417 0x15fa106c20d0c25 0x11ea61ac57b00a2 0x13ca61bc43103d2) (w 0x16042be85250ab6 0x13c36784e3132a 0x160261cc659008a 0x1e2c39d4c3b809e)) (q (w 0x16f44ae478b8e6e 0x30fe0728356987b 0xd5a620c28100a9 0x311619b8c4387ce) (w 0x311e0c384950315 0x256a624c4c91329 0x78c3004c4b8bde 0x313e0f8847a989b))) (q (q (w 0x256a628c4cb09c1 0x15544a94c538bbe 0x315e2ac8c1a98ab 0xdc262cc43308ed) (w 0x83262dc3370866 0x19bc375420d8bca 0x317e2ae895298bb 0x131c3678c390fa1)) (q (w 0x318630c8c398cda 0x24e24c4c0831311 0x12b426e4c63866e 0x319e26184e298cb) (w 0x137a634c1f508f1 0x5342be806d0a4a 0x31b62df860098d7 0xe22637c555121d)))))) (q (q (q (q (q (w 0x156c2bf4c71884e 0x18cc60e862e98e7 0xf9c23c4c1d8d86 0x31de07e8c5698eb) (w 0x52c63cc06d0319 0x2d9e0a58b6698f7 0xe1263ec45b06fd 0x1b441bb4c7f84ea)) (q (w 0x2c2e0ed8b0a9903 0xdde368867306ed 0x62a641c0830319 0x1e7c13549899312) (w 0x281636b8a0484d7 0x321636b846d0711 0x11e2643c38d06c1 0x1d426f4c8987d2))) (q (q (w 0x323649183729917 0x1a9259bc467166d 0xd141af4c8f8606 0xc8c4b54c91848e) (w 0x324e36d838092d7 0x1394296804709a1 0x110c4ba4c9589ba 0xbc1274c97887a)) (q (w 0x106e20d88649933 0x190c32382f504cd 0x2b962a18ae49937 0x32760fe81e9105d) (w 0x1dc24ebc1fb13ad 0x192a64fc5590206 0x1514279464b81aa 0x248c1b84ca18a82)))) (q (q (q (w 0x3bc5dc4ca3825a 0x329e0eb8c08994b 0x2ba2413c82706ad 0x263a574c6d50ab6) (w 0x1bc44db498f828a 0x32ae1f987109953 0x199447484c71501 0x25aa540c65f159a)) (q (w 0x1af4101849d157e 0x2df411f4abf8d8a 0x1ea43b68797026e 0xb443894cad8f5a) (w 0xc3429a86a2995f 0xfcc6578354861b 0xdcc01f8572995f 0x144425f4cb1826e))) (q (q (w 0x10cc2de89aa9967 0x174421c89aa996b 0x32e622b8ab0996f 0x25e2588c1171621) (w 0x76c23c497982ba 0x49c65b4cbb87de 0x9cc06d8160996f 0x58613d8aa281b7)) (q (w 0x15c2551c5551835 0x18c0bd495592aa 0x32fe35c8c1a997b 0x126a518c2491461) (w 0xea44bb4cc1840e 0x331635f857e9987 0x331e37885bd0e49 0x332610f810f13c5))))) (q (q (q (q (w 0x324218cc5590631 0x5ea648c39f07fe 0xeac4f14ccb83d6 0x333e0fc8600999b) (w 0x1392668c1e318d9 0x140c3174cd38a06 0x335e1a4838099ab 0x3366368839b0dd5)) (q (w 0x61a660c3ab1981 0x7ec3004cdb8106 0x1b6c0b04cdd8b7a 0x337e16d868c82c3) (w 0x33861d58077031d 0x24d262fc14318bd 0xe443b44ce38aaa 0x308e3a38c228ed3))) (q (q (w 0x2b8a589c38d1625 0x198456d4ae38cc2 0x2eae3308baa95b7 0x2ff20d6c6cd0359) (w 0x1b346024bfd8d96 0x2ffe36e8bfe980b 0x108a4bcc6dd12f1 0x198404444238df6)) (q (w 0x201e3a388068113 0x1dfa3e1c6d50f85 0xafc199477f8db2 0x1adc32d43318662) (w 0x198c59a43338cae 0x196e11a82f68caf 0x2a3436e8b190b01 0x200e12088029633)))) (q (q (q (w 0x2de220ec6150839 0x198420e4b3581da 0x33400f89e496f3 0xd641aa82ed0782) (w 0xcdc4fb83730526 0xb2c1aa4ce584be 0x97c19b8ce50526 0x3394008835899cb)) (q (w 0x13f42524ce5866e 0x339414a44a5802a 0x8d430a825f0cc6 0x185e30b86b299cb) (w 0x278211dc23b06b1 0x97c1b949e18e8a 0x25ee1c8897a99cf 0x33a62a881210ae5))) (q (q (w 0xc7a5e8c6d717a1 0xf0c1b7436b86d6 0x28843224ceb8782 0x5da510c2ef05da) (w 0x1b5c3644ced825a 0x4842b84cef8df6 0x4c419f837299e3 0x2e7e0858b9e99e7)) (q (w 0x3ee0a180fb0311 0x24da67ac21f031d 0xe8467bcb110d8e 0x33ee285809699f3) (w 0x13ca67ec96b093d 0x234a67fc5f30bd6 0x222a680c5c50b7e 0x3406680887f0b7a))))))) (q (q (q (q (q (q (w 0x1cbe397872d0d91 0x26aa681c69f0e81 0x174609a85d1088a 0x32682c26f055d) (w 0xa9c0c74d07827e 0x20c15b42a7891a 0xa9e08783a1054e 0x21c27884d10fc1)) (q (w 0xb142ac814304e2 0x34141624271801a 0xd1c006806b12d6 0xd9c1b1840b07fe) (w 0x341667c83a1021e 0x33e420783ff04e1 0x86c4d782a10482 0xa7c0c5804f031e))) (q (q (w 0x9c61d0810f1a0a 0xd846038acb02d1 0x62c103804f04e2 0xe84087829f031e) (w 0x16fc44341699a0a 0x233c14fc60104e3 0x81c0ea88d90543 0xffe0c5814d17b6)) (q (w 0xd841a3800d00d6 0x26be0878cf90742 0x26bc15382ab07fd 0xe840878d0502d2) (w 0x340a182a087ff 0x62c0ea820707fe 0x26bc15382ab031e 0x33e446c8d0502d2)))) (q (q (q (w 0x21720b4c3a1021e 0x20b2150c82f03e6 0xa8615081dd03ce 0xa9e1c982751581) (w 0x321a155c5870fd5 0xec09d43ff8686 0x15f22c3c37106de 0x2a2a3f5c043008e)) (q (w 0xdd24d7c6d9098e 0x322a643c445026a 0x171c3924c8b895e 0x1f9c25f4cf98dee) (w 0x171c2e689749a0b 0x49c0f081789a13 0x343633a8cd89a17 0x25d43fb831b0a7d))) (q (q (w 0x16bc43647bf8f7e 0x343e25784e08fef 0x34463b687a104d1 0x344e4568661115d) (w 0x17e268ac08310a9 0x16042958d178b1a 0x346e33c8cd89a33 0x11e268ec6790849)) (q (w 0x336268fc43903d2 0xdec199466f8cde 0x19b44a18c55098e 0x1943b0877299b3) (w 0x8fc3b687988ee7 0x1ea43cf82669a43 0x11f421481a884cf 0x7d43004d2388f2))))) (q (q (q (q (w 0xdcc35786449a4b 0x98c22189f69a4f 0x1b740aa857e9a53 0x8d41ac4d2b8aba) (w 0x34be28084de9a5b 0x34c6253844f0046 0xc12699c07b0019 0x53c5e94305871e)) (q (w 0xd5c00c8d2097a7 0xb6c24e4d2186aa 0xe845b24d3585c6 0x1bc41ab88a49a6f) (w 0x4e269cc7110d56 0xb0c20f41398eca 0xe3450e441f857e 0x16ec2da87ec9a77))) (q (q (w 0x34fe17786989a7b 0xdfc581826d13f9 0x42c1c78ad49a83 0x351623287409a87) (w 0x31fa6a3c2e5012d 0xe345884c7f8db6 0xcdc09683709a93 0x43c5ed8c169a97)) (q (w 0x1fb43f184be982f 0x63406a818e9a9b 0x354612f89f69a9f 0x2a72519c25f1465) (w 0x77c0bc4d538b96 0x35563678bc683bf 0xa5a6abc6730dd9 0x2fe41c14d5984be)))) (q (q (q (w 0x1c8c1ba4bf98702 0x35760868cf49ab7 0x4340c74d5f80f2 0x5a666481689ac3) (w 0x3412664c12d1919 0x1bc43864d058ede 0xe2425b8a3c9ac7 0xdcc3588c02947b)) (q (w 0x18c464c862e9acb 0x359e09885709933 0x6225cdc6d31735 0x3f40c54d6981fa) (w 0x16f42ba4d6b8286 0x35be51b836e9adb 0x2d6e0968b5b1805 0x189a6b8c56d06e9))) (q (q (w 0x27ea6b9c2cf05a6 0x27326bac66304be 0xe223ecc25f0fb2 0x2a826bbc4270236) (w 0x11ea550c4bb026e 0x11b45494d7983f6 0x1aec1af4a938dae 0x1f646b88d6e9af7)) (q (w 0x2ffa6b8c25f0866 0x2ffe141828100a6 0x1c3a61dc0531875 0x16dc3944d7d8de2) (w 0xf8424b87ad084e 0x16f42fe4d7f87ae 0x360e08481889b03 0x29ea6c2c23506a9)))))) (q (q (q (q (q (w 0x1ea26c3c0f101d2 0x8f43124d89965a 0x47c48a423d8c52 0xce41aa4d8b8252) (w 0x170434987249b1b 0xd2c0a88a608b83 0x12ec5714a618ab2 0x9745084d8f84c2)) (q (w 0x97c6464d918f52 0x484095876e9b27 0x365e0fd8c889b2b 0x4b401c80371ac9) (w 0x9a43d2879c9b33 0x10dc21687ac9b37 0x367e12b83749b3b 0x262a6d0c6a70c89))) (q (q (w 0x262e2df81351246 0x28426d1c5b512e9 0x9945504da5826e 0xbc417c86449543) (w 0x36a6086818a9b4f 0x11dc4fb828b06a9 0x161e5a085868517 0x360a5a0c53909bd)) (q (w 0xd2c52f4d838426 0x36b60fe8c309b57 0x36be02e812b02ed 0x7846d8c12702e9) (w 0x21d4642885c9b67 0x146434d4db590c6 0x32cc2b74db795c6 0x36e6340870e9967)))) (q (q (q (w 0xa5220dc40f0835 0x1b5c4774dbb807e 0xd6a6dec3850db6 0xfea6dfc23507ce) (w 0x2d7e16583fb96be 0x31f26dcc3ed1b71 0x9ac3d44c7d872a 0x22c457f888684d7)) (q (w 0xf161e286b29b83 0x370e1ca845b0705 0xb126e2c27d0cb1 0xe0c6e3c45108ae) (w 0x2f660088bd89b93 0x372e00880190531 0x13aa21fc6f9087d 0x116424d4dcd8dee))) (q (q (w 0xcdc11789149b9f 0x27c02a4915846a 0x1be41e087289ba3 0x370e36b8dc29ba7) (w 0x229a6eac6d70711 0x6226ebc863082a 0xf846c64dd9872a 0x10ac21a87a89b1b)) (q (w 0x3776355870c9bb7 0x57a6efc3a106cd 0x1bf4279415f8742 0x36ee01c8dba8dfb) (w 0xa526f0cbd1110d 0x36ec2b9803b006a 0x1b5c22d8b829b77 0x229c5e8887c9bc7))))) (q (q (q (q (w 0x8bc1f8835a9bcb 0x97c39086169bcf 0x192230bc37306e2 0x4c45a2472184be) (w 0x7400a8294968b 0x12fa00accf30ede 0xcf41e2401d84be 0x37a625f8572878b)) (q (w 0x1eb26f5c15706fd 0x2b5c6a24ded885e 0x37be2a084f295af 0x37c62ce85a909e5) (w 0x37ce460820310dd 0x11526fac74d11b1 0x37de24f84a10816 0xca451284550935))) (q (q (w 0x11526fbcdf70646 0x37e624d84a10652 0x37ee229896b092d 0xd84403834512d5) (w 0x33f26fec40f06ce 0x37e4209840308aa 0x81c4b14df98e8e 0x126c228896a92c7)) (q (w 0x25ac58e4dff8942 0x2c766ff840315de 0x380636b84650e75 0xf541c081c501b5) (w 0x1b5c6a082c50692 0x7161f4871281b7 0x2102701c6ab06a9 0xfbc42f4e0583fa)))) (q (q (q (w 0x382670187109c0f 0x742705c6150c51 0x119c39e8e0d861a 0x119e58082c50da6) (w 0x1cf2607c46f181d 0x1b5c56b4e0f88de 0x11bc6814ad78df6 0x303c2334d038da6)) (q (w 0x7fc102882c88cf 0x2174108882e981f 0xf7423c4c0f981e 0x2ac62328ab09c23) (w 0x5e205fc0a3017d 0x52c4c34e1380b2 0x38560938ca6930f 0x258e4b181ff10f9))) (q (q (w 0x385e09381d702e9 0xb1269dc2471a75 0x36a231c46908c6 0x116c24c83230652) (w 0x386602b8b4081b7 0x1344295852d0e6d 0x291429885f69c37 0x11946a045f79652)) (q (w 0xf9411c83549a83 0x387e1a18c7e9c3b 0x2d14710c2f104d1 0x9d46494e2399e6) (w 0x37ee0cb8dfa9c4b 0x125c285832d0129 0x2566fd8453037a 0x9b42348bf306fd)))))))) (q (q (q (q (q (q (q (w 0x2c4e58983ff13d2 0xae26f5c2731bd5 0x91c648867712d6 0x389e19484529bf7) (w 0x59a660ccc10942 0x59e209840312d6 0x11da714c5e309e5 0x14e43024e2b9752)) (q (w 0x51c10481889c5b 0x38c654d86549c5f 0x12ae2a284ab09bd 0xbe42a2c2d3171d) (w 0xd0c65c8a24971f 0x4444c180949c67 0x280c59b4095881a 0x4b40ba4983858a))) (q (q (w 0x41c2028366966f 0x38d65088d3c820f 0x259262ec6cd18b9 0x25961b08367068a) (w 0x11845fe4e37880a 0x218420a889e9c73 0x38f635087409c77 0x1b9271fc0371a21)) (q (w 0x2782720c6cb0e92 0x23d24f0c69d0da6 0x38aa721c8d916a6 0x148c2684e2b886e) (w 0xcca722c4e109ca 0xc343a04e478d22 0x1adc319430d83a2 0x392e0fe853e9c93)))) (q (q (q (w 0x137a54cca990019 0xbc45cb4e4d8a5e 0x205c3414e4f86e6 0x25ac2448cd68d07) (w 0x205e65985fc8913 0xe12659c4690711 0xec44a44cd78282 0x394e1678b969ca3)) (q (w 0x27ae25d84b913d5 0x391a72ac26513c9 0x2940634e47896e 0x28e61968a389caf) (w 0x33f26f6c4291bd9 0x3304209840308a6 0x1a244ac4cc1840e 0x3966009835a99fb))) (q (q (w 0x36a1fdc2cf07f5 0x36e1c98b1d0df6 0x126a72dc0810571 0x83c0b384a11c4e) (w 0x2456119891482cf 0x389e30a82350c4d 0x2ca272ecc2308a9 0x397e37d87390a62)) (q (w 0x2d5a730c1f91425 0x1274193832b0dfe 0x398e0fc8cbc96af 0x2d5a6f3cde71051) (w 0x19cc3724e6588c2 0x27a467e8b009ccf 0x373a67ecb2908de 0x9343194dcf840e))))) (q (q (q (q (w 0x2b3444b4e698962 0x39b64b582b69cd7 0x17da5cdc69f1735 0x3974594cb290b1a) (w 0x51c17e4e6f8da6 0x130c1994e71840e 0x104c22a8b9a9ce7 0x15c26f4b9b95de)) (q (w 0x200e4018dc69ceb 0x27d273bc2e91bcd 0x10cc23c49f58952 0x391e12b8e469cf3) (w 0x22c4368839d0dd1 0x150c0604e7b90aa 0x29163518a449cfb 0x63273fc53b0c09))) (q (q (w 0x3782740c39d028e 0x2f426f0c5b30b7e 0x24541aa4cff99fe 0x3a1602e81789d07) (w 0x32ca522ce5f1489 0x1a7c0b04cb384f6 0x51c7068a049d0f 0x8bc1aa4e0d88da)) (q (w 0x32ce36d8cb29d13 0x3522286c50d1a8d 0xd0c6a14d478686 0x261e1cc89869a87) (w 0x258a6a4c38d1c3d 0x198c20e49638346 0x5a61d08168883b 0x320a6fec39f1bf9)))) (q (q (q (w 0xb343424e1f8762 0x35663328d588d0b 0x38ca6a2c6d71a89 0xe7c6fd4e33873e) (w 0x260e20289829bf7 0x37da6ffc3931bfd 0xeac6604df7873e 0x2c761c98b1c9983)) (q (w 0x2b5a04ac39f0129 0x124c2444ad7857e 0x28861318a208913 0x389a711c0031c45) (w 0x1d1c06d4e278cc6 0x3a2e1ca847e81b7 0x252589c38d1625 0x1d4c0b340958406))) (q (q (w 0x80e3a78c2c82cf 0x1282746c2091685 0x2b92250c71d19be 0x5d266fc5f30d3a) (w 0x97c4744e8f83da 0x101e2038a969d23 0x38f62f9846f1c79 0x283273ec0a51cf9)) (q (w 0x3a4e30c86690d3a 0x25924a2c6cb1289 0x199444b4e9593d2 0x35bc723872a9d2f) (w 0x313a74cc5bd13e6 0xe0a627c83d15c2 0x3274dc6b70d8a 0x19844774e9d8996)))))) (q (q (q (q (q (w 0x109c3954e9f91ce 0xccc36286910712 0x15c425b811b0cb2 0x3a862de86db13e6) (w 0x3a6e0a383991d35 0x23c2751cb1511c1 0xd62752c6db0dca 0x36746bc4ea78676)) (q (w 0xd6c1ec83e50352 0x5ec6d780610eda 0x3a9e0fd82351d4e 0x2382754c12102e9) (w 0x297a753c8f51d4e 0x3a9c44b4eab8ab2 0x3a9445188f10e86 0x23643a786e49d4b))) (q (q (w 0x3a9675286db11e2 0x2154752866d11e1 0x1c5c3174ea59162 0x3ab625686e51d4f) (w 0x3a9433486cd0c32 0x16ac2794ea591e2 0x3742758c59f1d5f 0x1d444604dd180d2)) (q (w 0x3a94366866d0dca 0x3ace1cb8bae9d4b 0x23c275ac45b1cbd 0x378447a4ea59d4a) (w 0x3ae666e86011d6f 0xa4623e829106b5 0xf9c75dc5af10c5 0x3ae444e817b0522)))) (q (q (q (w 0x226c2d98bd08523 0x36cc43b8cdd0c02 0x3ada148c291111e 0x2bba44dc6010b7a) (w 0x2ae41eb8dd71cee 0xee47318daf1066 0x21ec453888f113a 0x1b7c1488db11136)) (q (w 0x1d02148cbbb1d4a 0x21d42d9846d0d3a 0x21942798cdd0c02 0x24ec0e6488f8db6) (w 0x180408d85b30706 0x294279489b82ea 0x17ec44d822b13da 0x16cc0ba811b0db6))) (q (q (w 0x31d4452489b8c02 0x27b6213846d118e 0x167c2de888f1136 0x1c5430085ab0b5e) (w 0x3a9414886df077a 0x293a1decdb1110e 0x1c5623c8357084e 0x180444dc5bd1731)) (q (w 0xef42398a4f8e12 0x3742148c8b10522 0xe221dec27d0996 0x2eec1484ab9866a) (w 0x371c13d8ab88523 0xf5c2098aef06ae 0x36ec09c4ab98db6 0xa46148885498eb))))) (q (q (q (q (w 0x2362407c667101d 0x16bc4344daf8b4a 0xa461488dae9ba3 0x27426ebc5171a09) (w 0x31a4e8c6190cd6 0x39de05281d10a4a 0x23c2118c2bd0461 0xaca15ec2910cde)) (q (w 0xbfc1624c8f991e 0xaf615e88b085ff 0x371c38e82e10561 0x31fc1bf86c1090e) (w 0x121e58e82750726 0x16bc4348cdd10e9 0x3a3c6bb847898ff 0xc444104d7783da))) (q (q (w 0x2172410c47d02f6 0x167c4348a35111e 0x1bec4ac85090b5e 0x223e6d983e718fe) (w 0x35dc41081fb1ba1 0xd5c1ad8335045a 0x223e13a86db111e 0x32cc159807317e5)) (q (w 0x220441c8409064a 0x20840fd81f710d2 0xd6c19a822d1aee 0x36cc44783d706ae) (w 0x230445182750db6 0xf9c52a8d7680e7 0x246434e8eb083ef 0x16bc6da432584ea)))) (q (q (q (w 0x46c38f8275064a 0x9d40fb81fb02ea 0x36cc0fb8dd10db6 0x1d7445182750db6) (w 0xa4415e80730dbe 0xccc48c8a3c83ef 0x241439284270d22 0x1b6c2de8ea10d52)) (q (w 0x22ec13a8b91057b 0x1ce148807303ee 0x286c116852d191d 0xcd4362891906b2) (w 0x2b1469941f784ea 0x1b6c362834b03ee 0xc966d9888683ef 0xa42039c5a500e5))) (q (q (w 0xfac3d644098ce2 0x1024039482187b6 0x153c37b858a80e7 0xfc43d644098b8e) (w 0x2ae4243458b87be 0x2c740ea81750236 0x121c6d88878890f 0x2c740ea839302ce)) (q (w 0x2abc0bb41678ea6 0x122415b805703ee 0x9d436d84870e8e 0x2e6c06d41f78726) (w 0x228415e88a481b7 0x36c0b3827503ee 0xa442b580730ce2 0xd5a039c8551162))))))) (q (q (q (q (q (q (w 0x1b1464940db8672 0x12dc34884270cba 0x15c42ba8955120a 0xf046cd41678db6) (w 0x2a941788d99059e 0xbdc6a5837319da 0x25520fbc12d066e 0xa465038c8d1c8e)) (q (w 0xcdc17b8be103ed 0x18dc67688a3025a 0xb2423e407380e6 0xa42243c3e506b6) (w 0x352a148c5bd025a 0x1cc42a44898862 0x16f44828e9880e7 0xdcc01f85748def))) (q (q (w 0x3294039488f826e 0x22860fd847880e7 0x3a12039c0731145 0x4b465a49198256) (w 0x8d41178cac9437 0x28f62d78864845f 0x2aea117c337045d 0x15c2557c11b096e)) (q (w 0x1cc42a4ab98a9e 0x1d843c180f49577 0x2e462a88d66963b 0x2f86221825913ed) (w 0x24143958aad0add 0x2ab604f80c08adf 0x31164378c451161 0x13fe27f852709e5)))) (q (q (q (w 0x2e4430b82f10f5d 0x15440988cf3168a 0xb3c19b865b122a 0x2df230bc2f7154a) (w 0xcdc30b8b7d826e 0x8d453a8d848c2f 0x2d63d780b494eb 0x162c07580f30ed9)) (q (w 0x31fe19b8d848b17 0x8ea647c6d71d69 0x116c594423b81e6 0xcec5c04b298dae) (w 0x2eb41eb835506b6 0x2246c7867d09fa 0x364a656cb79046a 0x16fc36b88b1159e))) (q (q (w 0x17ec2b588870bee 0x119c2f98eae8bef 0xcdc12f83730236 0x17dc1038e8b1162) (w 0x238472e8c230b3e 0x385442a45f7995a 0x32ce0778b36995b 0x32cc45885ab19fd)) (q (w 0x21bc0f78cad110e 0x366a656c8550b5e 0xcdc6734cb58882 0x1ae4363838099db) (w 0x35de09a8d929acf 0x5d4077812b1bcd 0x4d42ba4d8f81de 0x36c60968cec9b27))))) (q (q (q (q (w 0x21d417481ef1b1d 0x363e1eb841515de 0x39dc0e485f503a1 0x16cc2ff45f58146) (w 0x1a443ef873d0c46 0x18945508657002a 0x198412f8089046e 0x75444b80158c2a)) (q (w 0x1a345938d35073e 0x23a433e840f0c3a 0x81c42a45ff8da6 0x349c08d812d08ce) (w 0x324444b8e9704be 0x17fc4708c23058a 0x1b4c34886a111d2 0x17cc72f88b10e7a))) (q (q (w 0x167c2d584f319fe 0x1184451840f175a 0x195e0968e608bff 0x81c1d0810f132d) (w 0x229c1f38862932f 0xbdc5be858a9543 0x242a611c33717c2 0x117c60a490b821e)) (q (w 0x20763cf881c9923 0x35920afc10f02bd 0x359612f8cff825a 0x1cf2648c6a11921) (w 0xe5c37446a38d46 0x17844f04db58da2 0x3746251823c93c3 0x1db26f3c43d0f59)))) (q (q (q (w 0xcec00d81a91b76 0x207c1ad86b10672 0x391e33382351b0a 0x2e4458e8b5f1b95) (w 0x16f45f08c231ba6 0x2c1a5afc33716fa 0x308e0fa83e71c8e 0x180466881dd1085)) (q (w 0x348e4108d229cef 0x10bc742c31308f5 0x16f43004d239a46 0x21140f7885c9d17) (w 0x4d44d54e999cee 0x7a463649ab888a 0x11f46d388209d43 0x1fa45e2831d1b5a))) (q (q (w 0x13e43124ea583ea 0x199c30a8ea509ee 0x10de21b8e849d4b 0x2df45c8843d1d05) (w 0x2a5448a4e83866e 0x2e44741835516fa 0x103c4604915866e 0x18040ee8876952b)) (q (w 0x1a8439e85b30be6 0x29c010445f88be 0x7cc29c8831064e 0x296c30085fd03aa) (w 0x100c2098aef08be 0x15ac4488eb110be 0x1cf222fc5ab0b5e 0x2bbc22a88318d42)))))) (q (q (q (q (q (w 0x13cc47a8a5b8826 0x361419b8de49d07 0x3a0c45e889f118e 0xf5c2d985bd0b7e) (w 0xa8419380209bcb 0x75452d85f30a66 0x31d2201c4130806 0xcdc19d892301e6)) (q (w 0x36140ee835b0d62 0x363c43a8a5b846a 0x13cc20188e7114a 0x28d452d440387ae) (w 0x227e45e889f10ca 0x6c6dd81c10271 0x28dc19d892302da 0x8d46c2835b0d62))) (q (q (w 0x238400dc915103e 0x14e444f84031146 0xf5c6f286010bfa 0x167c2d5845f152a) (w 0x2cda09cce6b0b5e 0x1fc064416d83de 0x116c23083b90542 0x1a3416d82e51a6a)) (q (w 0x75437d89590942 0x18042fe853911ea 0x34f43ed86228383 0x203c40c87bb09ee) (w 0x1184103849c8807 0x220c201887888bf 0xee424c46238b7e 0xb6c311846108be)))) (q (q (q (w 0x25646f1867d0d1a 0x23d42d98e6b0dbe 0x196c0d38a748c47 0x1134441887910ba) (w 0xee416d8d3508be 0x378c250867d0d1a 0x39ac36f86fb12b2 0x69c6c2445f83aa)) (q (w 0x2d5c22683370cb6 0x21d445281f31082 0x181c0ea845f11ce 0x7042df85b30c46) (w 0x225c2d585af0dbe 0x21d473281588383 0x3a6442a81ef03f2 0x18040ea8a7f0742))) (q (q (w 0x1ed2226c5af0e12 0x159c64a445f8b7e 0x1aec36983650cf6 0x1b7c2b5873d1706) (w 0x16ac4ac868d05c2 0x16cc303853908be 0x34d4230885c88bf 0x215422f81d503de)) (q (w 0x1a3417082bf02be 0x16fc2d585af12b2 0x230447a81c1089a 0x22c42e8888682bf) (w 0x113669a868c8383 0x2c459f8b5f0cb5 0x16f400d82350532 0x1bfc45188e10622))))) (q (q (q (q (w 0x126c1ca844d0e3a 0x5ac0ea8709093a 0x189c11a88a28163 0x1a9c38e867d11c2) (w 0xa662de87290dde 0x2c443781ef10a9 0x18042fe8299084e 0x7cc41540b18b7a)) (q (w 0x7e40ac42999086 0x3ac20acc29903de 0x1c7417280c5014a 0x120c22987290dde) (w 0x3a640ac8b57084e 0x75429c8a7f0742 0x16ac05886010bfa 0x225c73587090b5e))) (q (q (w 0x230409c815f0b7a 0x238472388a28163 0x13cc41889e88273 0x16cc44b813911ea) (w 0x11f423c8601084e 0x7d4437413987ae 0x16bc2cf85ab0272 0x7d45dc41398162)) (q (w 0x4e40afce8b02b3 0x1b4c47441398162 0x6aa00ac73b002a 0x13ec102819316d6) (w 0x20844ba80c50f22 0x2d1418983db014a 0x109c23d8479189e 0x100c45888a3002a)))) (q (q (q (w 0x16cc2da8eb70a72 0xb84172850f110e 0x181c43782c705b6 0x1a342798ea10c02) (w 0x19f428485af0b3e 0x238447a86fb12b2 0x225c73584730dbe 0x4e40ac8e8b02b2)) (q (w 0x17dc47440158162 0x103c5cd88a3195a 0x39c2058c8c111ea 0x106c71d4139872a) (w 0x2c605888968327 0x349a0d5cb911639 0x74474b825f0236 0x1a4429a88e9040e))) (q (q (w 0x32cc39e86d310aa 0x221c4588e5d1cbe 0xa66460886f09e6 0xa62010c2050041) (w 0x18042d985bf1c02 0x46c67342998df6 0x119c19b82c791d2 0x221c45886d30be6)) (q (w 0x39740ee8c8f1cbe 0x754460886f09e6 0x1a1c34488970532 0x167c2d7801512b2) (w 0x35dc47442998162 0x221c73788b10b7e 0x230427985ff191e 0x256434388970ad6)))))))))) (q (q (q (q (q (w 0xa64058859f002a 0x21544cb888a8163 0x16bc43a81ef03ba 0x23d214cc8c7114a) (w 0x31ec00640b18162 0x215409c888685b7 0x22c457781ef03ba 0x16f448a841510de)) (q (w 0x103c44b88a307ae 0x4e646080b11d16 0xa82201ce8b0161 0xe5455e8dcf0b5e) (w 0x69c5dc441b83aa 0x16f448a8dd30c2e 0x265c451444d912e 0x22c44d5844d110e))) (q (q (w 0x215220dc5bd0836 0x2c420d844d9776 0x2c646084030272 0x10a407580f3045d) (w 0xc4c23c8c4506aa 0x21bc458833708fa 0x27a43508e0e8273 0x16ac27981391146)) (q (w 0x3adc44385af0b3e 0x2c430085b30b7e 0x4e647a889707ae 0x228c55d8db111d1) (w 0x56409c422f90aa 0x4e6058815f0162 0xc4457080a50041 0x25cc65f8cfc8043)))) (q (q (q (w 0x7d40108b071146 0x25a2010c53910de 0x8bc0b68cfd01ca 0x22c401088550776) (w 0x180444385b31d6e 0x11cc36f86071d42 0x167c2798689112e 0x21bc0fa89590d0e)) (q (w 0x4e474588f50b5e 0x2c40ac80b1002a 0x124c0c7401591b2 0x32010c0c70376) (w 0x2c61008b7f15a2 0x1aac27c8bbd1025 0x4e61f88d2d101e 0x4e2117c5bd1475))) (q (q (w 0x69c0d285fd0812 0x14e45ae401b8036 0x17f427983270056 0x167c2d5840706ce) (w 0x228c4b9840f0742 0x2e6441e88870036 0x5438488e11182 0x75473588970bf6)) (q (w 0x226c30081dd03e6 0x2ee42fd80150e12 0x2e6411788548037 0x69e0308b328273) (w 0x4e2117c0611499 0x17ec00a8bb90e12 0x2ee4692801b8036 0x100e6e088a28273))))) (q (q (q (q (w 0x37a2203c1f50c0d 0x1ab46138b7d0236 0x20f43128ea50d5e 0x1fa429e84f909ee) (w 0x25cc2018d230fca 0x199c61181f5110e 0x5436f875d080e 0x225c00d84730bf6)) (q (w 0x4e42df85b50b76 0x398429f41399772 0x13ac3fa8d950c0e 0x46c1de44078f7a) (w 0x101e0d38406877b 0x16d42dd81f510aa 0xef4458441b9a4a 0x45c0b68e8f001a))) (q (q (w 0x27a45d880e50206 0x20f43158d03045a 0x14f427c84f711d2 0x3a9442a88871146) (w 0x16fc20d8c230c0e 0x34942d985bb0b6a 0x1b7c0fa875d0df6 0x6c23985fb002a)) (q (w 0x6e09c88970cce 0x4e63008e4b0bf9 0x11f200dc01b1771 0x23821dec3eb062e) (w 0xbe434c401b8036 0x1aa4482841b8e4a 0x119e33584e488bf 0x120e2fd8a4f0029)))) (q (q (q (w 0x23a425686191d4d 0x14e405280208927 0x1fc2d585fd09e6 0x7cc0ee883d110e) (w 0x1c245cc85bd03aa 0x544608bb90b3e 0x13ca010c4830bf6 0x1132250c5470a86)) (q (w 0x124a010c4830042 0x197c2fd80151d2e 0x27b40a381d0889b 0x8146918dc11162) (w 0x13cc41e87e9014a 0x120e2398897110e 0xc746918b070805 0x100e44b84830fd2))) (q (q (w 0x137c6138aaf0ad1 0x1fc10280a50376 0x14e4201853d107a 0x221c2d5860709e6) (w 0x16cc256859f1802 0x18042df85bb0b7a 0x1d72201c01b0042 0x5436f840308e6)) (w 0x100e5dc80210bf6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8412530502476195242009),(2,220453289377796),(4,963870386419851397),(10,9445872499601592754263),(13,9335079414379171291223),(14,98530332310453589293457414),(15,468430992672219143),(16,9334809172561395114048),(21,125355601207437),(30,468430992873758767),(51,828749752879423623),(57,9335092931777203462169),(67,9298167939327006572692),(68,544994935452770340),(74,7121258456903845126292),(77,968361341193601156),(85,113260906021007),(88,7674638255619302375569),(90,4095636594410358423596),(95,53199193144132843315757192),(103,7674737355151331434628),(105,69826370846779),(109,32989308690452),(112,100067639189659),(123,1918587496001439842308),(125,7932928713543084351635),(131,6789217066326187810969),(136,6936804533563372576901),(156,12396648918378955243585),(158,247725469846462489),(172,139094731005985),(175,1139480531223371841),(176,8781695141208258961583),(177,963870386419859607),(179,571983915489803958286568579094),(180,106115020169369),(182,3579060193705750372372),(183,572025876515348512),(184,3837386691975785865248),(201,1139514613868953628),(211,184665178854596613),(212,1819489987478298665),(213,232759023551496071958751133700),(214,9187550532977523703905),(215,7674552683927042113669),(217,8191210140077953040526),(221,7674566192526900969608),(224,100066162368599),(225,571992890025566240),(226,68726725025845),(239,139625333820366856),(251,30830818381368988665061396),(257,139104932913377),(262,9445881507353287975057),(279,238713322386694149),(280,38083487868852574695555102),(285,454892702778236933),(286,722988418740655753939327975428),(307,17531416839961858464342022),(309,30829748465705265861550086),(312,86867928932439),(325,19647332235249081842548777),(327,68723839180832),(328,70126220505421030774726681),(332,633902076238280237881636585505),(333,477902286077393007963029151904),(335,86867928866848),(336,711654512695975969),(339,9408879915220948369577),(341,1801492083522560018),(349,9408947493957323702462),(350,70126220757660545743331415),(355,1035910931114508329),(362,1026918033095172228),(365,6789226065828122869892),(367,131401304367238),(377,30239925592079),(379,30240126828564),(382,77378373727311667563593878),(383,105015844151468),(386,9076622342514455814294),(387,67102172214685994126139542),(390,5172633493308243056721180897829014),(391,9445602261634590695440),(394,8228216236355917185054),(396,101167217836179),(400,247715573772001288),(402,711616574242627604),(403,106115355779217),(408,105564995911824),(409,1071984270166769830),(416,118211594346631),(437,121332028120386467543837097988),(443,136904567087257),(447,855785096552431766),(451,9076653869361651949718),(478,292758717542432797),(479,828761849185288349),(482,441397847553171511),(488,1153058409375260853),(489,1108009767241474203),(508,106115154485405),(509,37479061866046405432614940),(510,68727664844877),(511,846777347407683732),(512,9445602261633114284177),(513,76470756885751331660947488),(514,103915996954781),(515,1967616587058298010562162273263641),(516,69825095983130),(520,106115557081245),(525,110621398517228527652814911),(526,463926291520200745),(527,864795044384989340),(528,1135012671898681500),(529,77078282130749907755303060),(530,136904768676024),(539,571992889958408224),(543,69825297080351),(548,463926292258414633),(550,76473007456082319173754967),(551,14094540948),(553,106115691282591),(554,140200686117036),(558,7121271962204766388360),(559,13503588675189469765710),(561,105015642783903),(562,140200551833772),(563,1040457421964214408),(568,628947895979257966596365402260),(575,9408978994412817670304),(579,292763115857379348),(580,3210026233041367851033),(592,14631444625),(594,178128199131145),(597,1013422629388877957),(627,15503966423),(628,184724061036560),(629,224306412503116),(639,131406270963909),(642,122060219670551),(646,130302598054029),(653,38387453479846891496267846),(655,136905707946153),(656,1044962121573073092),(674,32945590042491546430193692),(681,1751949738842415122),(695,609136323133165828765366542398),(702,122060220711062),(705,140202162249863),(707,1744440747103489872843257378029572),(708,68727664549917),(709,2250741493063529701382),(716,139654017458350),(731,1824027674583752780),(736,572024229798355023),(740,1824010081726464031),(743,1144014365272825887),(744,69824827285535),(745,1148557009912430780),(762,345764107516461582118808967110381446242440),(783,247725470584791078),(784,9298163434072474353694),(805,8191075032088595030158),(807,292764215905927199),(811,3579060193706555678737),(823,136904701305001),(833,4021840609816753848364),(834,4575283464424686755886),(843,53331481591825),(849,77380661330763832964399278),(883,8560320698774472663204),(891,70126220505421030774784055),(894,139105066926284),(899,139654890217658),(906,4989928379746658507590548987314196),(912,4058752127206894788649),(919,9482775003198496850098),(926,1153061708313116862),(927,572025877991768095),(944,213856219611140),(945,571987391796207641),(946,216055242866692),(947,13826097309),(948,1121500773102297223),(949,213858904293420),(950,222652312633348),(951,224851335888900),(952,7748447747163028619411),(953,1475820599486753849348),(955,3252489),(956,846777897163571333),(957,562985691710226461),(958,31435871794158843363450912),(959,9482774999350541738150),(960,3350799),(962,3252501),(963,127008492937366),(964,3318037),(965,77380661420849021262217422),(967,14429888645),(968,3318043),(970,3219749),(971,3252517),(973,127557107327109),(975,3252519),(977,3350823),(978,216057927548972),(979,14646976032994075500562),(980,217707194990636),(981,105007051849766),(982,222105241501740),(983,224854020571180),(987,119861197504711),(988,486445941273698372),(991,222853690697250030531020988462),(992,220458121805900),(993,77380661434351023514378446),(994,1108003719927685279),(995,8389140539),(996,1044949476047986823),(997,118209647886470),(1000,609136625549358428175966994566),(1002,3350847),(1003,869295344739147911),(1004,38387232159441056772317225),(1006,3318085),(1008,8560298169780749336712),(1009,3252551),(1010,3318087),(1012,222657145061452),(1013,122060220211335),(1014,217709342736460),(1015,1837518131762454546),(1016,127557309087877),(1017,8486213912470197968921),(1019,139103656787996),(1020,571992890495336480),(1021,105556404936721),(1022,3318097),(1023,1148557009912176828),(1024,936857587298787463),(1025,9334921801040758481065),(1026,8523251547150365327510),(1027,77078355922228152618000549),(1028,118209782390935),(1029,139102650990791),(1030,569517405582540486678446145689),(1032,1031414484554457148),(1034,819702965299748895),(1035,98531217871284161227669510),(1038,3006759),(1040,1819489987679600669),(1042,1134992872366907445),(1043,18135842856281024290144260),(1044,18135842856281025699545094),(1059,1121498015665127448),(1094,833250047327371304),(1095,423386197420032007),(1104,436884902144081945),(1150,292766964819165215),(1151,292766964819157021),(1152,69827377741886),(1153,572025878461472799),(1155,10268852361),(1156,436896997308620825),(1157,869298094323679385),(1158,869294245831483545),(1159,140202162667727),(1160,572025878662799391),(1161,69827377872990),(1163,140754200363223),(1164,391835709717291015),(1165,1153061708313116883),(1166,67624126308374),(1167,572008833883758614),(1168,1013432525530955935),(1169,51682885394454),(1170,86321663099012),(1171,34088551882774),(1172,391847256133115935),(1173,140202162249881),(1174,8523849788),(1175,716156463526068356),(1176,87421443301508),(1177,123709488226454),(1178,14094073989),(1179,14094344325),(1180,270245118056046617),(1181,981885336094474395),(1182,140754199969918),(1183,1157565308677881920),(1184,115461875736723),(1185,16711999672),(1186,140204713124072),(1187,9408668240539762811030),(1188,140754199969961),(1189,9408668240540568117398),(1190,1062975421309026473),(1191,833250047998476328),(1192,9076843046387410722982),(1193,127008023134358),(1194,572017632124526614),(1195,118210855846020),(1197,122060220391559),(1198,572025878461554743),(1199,140754199945385),(1200,55616233081574212350754844),(1201,725165861937610782),(1202,6936804533563708219540),(1203,84122639171612),(1205,106115355779241),(1206,819739254820618292),(1207,1153060608666992819),(1208,1143998427991883828),(1209,10268876852),(1210,3320765255823988736044),(1211,140754200223928),(1212,7932928714643804070023),(1213,140754199961781),(1214,846777897163399315),(1215,103366442524819),(1216,99515802632324),(1217,9408654724793481027741),(1218,9408695262688423854230),(1219,855784545856987271),(1220,68915560935102387431063700),(1221,436896996973273119),(1222,8560329705973257527462),(1223,5866771764703707332743),(1224,14631420061),(1225,1687709),(1226,127557107761288),(1228,1108003719927292039),(1229,100617327526020),(1230,7010591510958125162646),(1231,1148557009912398008),(1232,69825498669118),(1233,950360688727212182),(1234,140204444229816),(1235,1040432680804884615),(1236,8560158544446727987336),(1238,118207768879236),(1239,127008694296791),(1240,7932928714643804045462),(1241,824242854582861956),(1242,100615582834820),(1243,68727664451613),(1244,12147925126),(1245,53332152672285),(1246,1108009767845642418),(1247,391851654179504150),(1248,135254830145686),(1249,84122639843460),(1250,10268876934),(1251,720660063086346385),(1252,828750302635278481),(1253,47833453846550),(1254,571992890495352870),(1255,828750302903738501),(1256,15504023716),(1257,9076816018191502762162),(1258,562979093835186205),(1259,711652310518341665),(1260,4095636601008770613294),(1261,743151116342337574),(1262,463906499438460975),(1263,1121531562716225717),(1264,1148557008704381135),(1265,828755250907390100),(1266,2140029502323630850052),(1267,9298203974172413624516),(1268,139100905971886),(1269,31133160660864922755940356),(1271,9298203974172413624453),(1272,32989040255012),(1273,572010484829143110),(1274,1139538264443338957),(1275,34088551882790),(1276,1148524020133961878),(1277,3837377660034230853670),(1278,100617327853740),(1279,571992890495377446),(1280,9335160511064878760114),(1281,140204578291884),(1282,9408965508355497320607),(1283,4685909891719534927897),(1284,391830761847857160),(1285,140754200355045),(1286,9408961004756541432034),(1287,1121527164602982497),(1288,218254266122244),(1289,184665178586136593),(1290,201764276387884),(1291,83015275585556),(1292,68727664648261),(1293,4685909891719199383577),(1294,846777897297813668),(1295,1040433780048076967),(1296,468430989786751023),(1297,463901001544548359),(1298,106115557138606),(1299,9482747975546707083364),(1300,141304358969468),(1301,1121489226686472340),(1302,828761849185280148),(1303,1121499673590669476),(1304,9335097462319832539309),(1305,3800308532600386084889),(1306,864776896871931929),(1307,69825297104947),(1308,477901681466904744458668204177),(1309,53332622417945),(1310,139101106339868),(1311,247720521641435143),(1312,436896994691325960),(1313,81915763957782),(1314,77380661434359820144066734),(1315,38387896237737305700835372),(1316,139644487065687),(1317,30240126844950),(1318,238708374114467845),(1320,8389099571),(1321,68723503702036),(1322,98410317651988),(1323,292766963879641105),(1324,7084252354570109820981),(1326,1126035161940942995),(1327,63475173286816934754680979),(1328,100615985537171),(1329,67626274054214),(1330,1121531562716209305),(1331,136901614051380),(1332,623979815286658158755778363540),(1333,562985691106377760),(1334,1044949475913932933),(1335,14430011540),(1336,562985690770677785),(1337,572025877991792671),(1339,140202833862860),(1340,4058752127208035762198),(1341,2089231806845254059076751080964100),(1342,77380587629359778128920757),(1344,9076766449452570189865),(1345,1121523316177813670),(1346,963857191877664901),(1347,1121520016703365304),(1348,9076811512392852299974),(1349,1108009218089869510),(1350,118210789040275),(1351,118209782145156),(1352,9408965501208202059959),(1353,9445881521098324369567),(1355,8412562077158187901096),(1356,74356280539203979342659716),(1357,139654017376430),(1358,38387490413869084560539692),(1359,58337681387915716360143005),(1360,7084369465202650300469),(1361,15369691284),(1362,32989040254996),(1363,69521019982603231002017926),(1364,6789217068524942598277),(1365,572025877991710751),(1366,62870046294216368882516103),(1368,631423775762676315618001911977),(1369,828750302635278469),(1370,136904701681848),(1371,8523251547150365376687),(1372,51683154124822),(1373,1139537711398584407),(1375,633893913775676830700539207837),(1376,9408708773487305965734),(1377,819750800968704151),(1378,9076843046387410083975),(1379,115461875736729),(1380,1022418282630906004),(1381,118210654806169),(1382,125352446599209),(1383,100066162040855),(1385,9298023808193663434908),(1386,8449437547608159715461),(1387,77078356052834191549022383),(1388,77380661434328480975610037),(1389,544996034964398118),(1390,8523251547150365401238),(1391,1044962121102721159),(1392,79169199677481),(1393,544992186539229222),(1394,8781650092015765151889),(1395,108313439436965),(1396,140202431144134),(1397,1121520015226888373),(1398,62870636553997930703454343),(1399,139101174472878),(1400,828761848245551251),(1401,9445881518900173586611),(1402,115458654150789),(1403,69827377872958),(1404,114362363740231),(1405,9297978754048064987190),(1406,77380661402821421431185430),(1407,1148518522441425049),(1408,77380661402821424854696095),(1409,9408668240540568223894),(1410,571992890830749727),(1411,292763116058705949),(1412,84122639941766),(1413,571992890360979485),(1414,2109620692289712716710386317246500),(1415,824242854582960260),(1416,828761849185247365),(1417,9334876759545986932884),(1418,126451958227045),(1419,810733703222796349),(1420,64987068543702455215636612),(1421,292764215905869853),(1422,1033125766064871882756),(1423,563017030878896181),(1424,563009334029361188),(1425,130307430383781),(1426,15906668709),(1427,77380587620352029118365877),(1428,633902378470176558632500912286),(1429,292760367212527647),(1430,1787959290313760772),(1431,1843406),(1432,1130538760830238870),(1434,1823973793681547270),(1435,391843406298685460),(1436,1153045214564835488),(1437,7932901679850289528979),(1438,968373436358566035),(1440,108864805601361),(1441,1153045213557817503),(1442,47832917008403),(1443,34088551653395),(1444,74356059178275094828146838),(1445,968380035039142047),(1446,572024229395554366),(1447,88520819679252),(1448,69825498669088),(1449,140204444491960),(1450,869298094457921700),(1452,1148540514956067020),(1453,391851654649405465),(1456,37478951172067865758367772),(1457,1148557007630377119),(1458,828761847977156741),(1459,74355727132375417971966087),(1460,141304359002176),(1462,3837386691973973729321),(1463,139103120842902),(1464,572017632325591071),(1465,936862535100989575),(1466,1004420928229703839),(1467,122609976574111),(1468,4464575992129231691817),(1469,69822679752751),(1470,391843407506776071),(1471,7674638256169058181253),(1472,342311506240749574),(1474,69825498177565),(1475,9076667383459068944534),(1476,30239858483222),(1477,14966071328),(1478,279253416822431769),(1479,274855634311405921422960656412),(1480,51682885427219),(1481,5111781306086673683860640257933472),(1482,38083524784860919274766366),(1483,38083524784862568542208030),(1484,141295700901952),(1486,1071984270166999255),(1487,6789217058628868120709),(1488,968387732626989206),(1489,8389099579),(1490,8389091357),(1491,9408965508355497582782),(1492,69827176046639),(1493,544992186538844167),(1494,1148557009039663292),(1495,1139547611432755384),(1497,140202699579422),(1498,869298094457921684),(1499,14610114074992051601452),(1500,2072604),(1503,167679415926828),(1504,2361444477154332344336),(1505,572024229395554336),(1506,405368501919383568),(1507,136905708314808),(1508,1918587497101152796676),(1509,6789122482486937452679),(1510,139654956302364),(1511,108312969494662),(1512,9445881522747390484639),(1513,122060220588185),(1514,122060220588191),(1515,562985691508899871),(1516,468396903785209861),(1517,828750302635262087),(1518,3837377657284981891077),(1519,140202162446495),(1520,571987392802971689),(1521,68915560935102388437680260),(1522,7932969250889076744342),(1523,9076779987195460681878),(1524,999917325447741572),(1525,58337681405931763935740049),(1526,12684615805),(1527,1121526065091354820),(1528,824246153117843588),(1529,100615985488004),(1530,135254360244374),(1531,9187519006128649724039),(1532,609136019573626447386241253544),(1533,58337681405932864185557137),(1534,9408965514402811355326),(1535,1035946123473518759),(1536,53332421566496),(1537,391858252256043033),(1538,9224493560170953719986),(1539,7268863942938726662278),(1540,238708374383042582),(1541,436878302859436054),(1542,436884899660742676),(1543,725163654659670032),(1544,1148545463832297679),(1545,614076294640315697284754096276),(1546,9445881514501254799550),(1547,846777897163423897),(1548,1040449725517054102),(1549,15369650324),(1550,70126147096801536703266948),(1551,869287647083937940),(1552,1044962121572974728),(1554,1108003719927685270),(1555,716156463458975889),(1556,9187347846801680384148),(1557,571987392802840601),(1558,17181909223),(1559,14462468055461750177808),(1560,292768063391268881),(1561,1076417492459208774),(1562,1108007568553951367),(1563,436884901674221599),(1564,9187519004480523124904),(1565,1108003719927357575),(1566,4686035998007800373303),(1567,81917643235378),(1568,4665444488107986224187216522969223),(1569,292763116192899092),(1571,9482495732737499103368),(1572,1044953324808372359),(1573,118211392823431),(1574,53332622434329),(1576,1044962120297414791),(1577,123709487833223),(1578,15503909014),(1579,15369142419),(1580,571992890830938160),(1581,571992890495377430),(1582,136904701313193),(1583,127008022667411),(1584,9187519006129790566568),(1585,270246217769000985),(1586,127558718456006),(1587,1044962121103302792),(1588,436884902144081949),(1589,7933032305682778628231),(1590,53332152680479),(1591,17114521807),(1592,9076622340864584368191),(1593,1108007568822427798),(1595,15369183379),(1596,828750302635278471),(1597,828762947488784519),(1598,9408708772936409096342),(1599,454896551404675113),(1600,136904768413849),(1601,828755250907390102),(1602,9408663734191356371094),(1603,572004985123160095),(1604,562985691710398496),(1605,114362498031749),(1606,423386197419933718),(1607,9445881522746383933623),(1608,9445881507353221144751),(1609,8523251547150365376678),(1611,38386715538020300621275180),(1612,71335183677961894102401192),(1613,727940178971584252433408524294),(1614,711647912471830561),(1615,99516138307731),(1616,15101280465),(1617,423386197889835033),(1618,139091777888277),(1619,238707824627228694),(1620,69827377405981),(1621,68727664451629),(1622,77380661434308134171238453),(1623,68723033915437),(1624,391858251249369095),(1625,3209981195944173215769),(1626,2068961777548874065597864459100166),(1627,572004985794191385),(1628,74356059178275094828277929),(1629,562985691710218269),(1630,184665178586120209),(1632,9445872482559229943961),(1633,1153058408234393753),(1634,1130538761300140182),(1635,572025879535558743),(1636,423386197419933721),(1637,130618134431408136),(1638,869287647553724564),(1639,53332622385169),(1640,53332152672281),(1641,1067480668794552456),(1642,8560320698774741164228),(1643,74355727132375418844422291),(1644,1121527164602867895),(1645,761196308224721044),(1646,572010484829003801),(1647,9408879922918536241297),(1648,7121204408760111628421),(1649,14429618309),(1650,463926290647785513),(1651,463901001544704022),(1652,47833453633555),(1653,33539064520742),(1654,463901001746030614),(1655,9408979012556504359090),(1656,423386199231766547),(1657,47832447107091),(1658,8301904129062719357064),(1659,101167217844357),(1660,69826371084375),(1661,94568470151309),(1663,391851654179504153),(1664,1144031963700273247),(1665,9408965504507206557855),(1666,3763487110841554223108),(1667,716156463525970052),(1668,38386900045993434027507756),(1669,391848903789715464),(1670,136904567087273),(1671,127556637491333),(1672,30829305680793252013326340),(1673,8486529194685113376822),(1674,11342520344),(1675,1144037465621381278),(1676,628947897160025245293376422038),(1677,16711606441),(1678,136903627571369),(1679,572010483352567839),(1680,247606143699950350403966746630),(1681,14905261975772418277405),(1682,53332622712861),(1684,572013781216305199),(1685,122060220588179),(1686,454892702778335252),(1687,112713231007880),(1688,115462479855749),(1689,92918531563654),(1691,869294244623491205),(1692,1144013269787705364),(1693,1031427681043259561),(1694,1783478785128718412),(1695,1648378493358686257),(1696,9408668240540165546134),(1697,1031424932129742981),(1698,9408965508355497320620),(1699,100617462030469),(1700,1040432131384615062),(1701,391847256133115929),(1702,3763541157889266212870),(1703,828750302635253896),(1704,463904850171043881),(1705,314470321470438058718078009375),(1706,136904567349432),(1707,140754200338616),(1708,4464575966839121977352),(1709,4685972946511357853718),(1710,8301904129062719258757),(1711,1013416031379726469),(1712,828750302635163781),(1713,8523849836),(1714,3800421130838347161625),(1715,950363987329343654),(1716,828750302635278483),(1717,968375085223272584),(1718,572010484829044758),(1719,572008833883758630),(1720,38387232159450402621153321),(1721,468429893160902701),(1722,3800484172986658979881),(1723,3800452665381587591199),(1724,436884902143983641),(1725,1112492474403037348),(1726,69827377856572),(1727,17631415408447654716592887725795045160654182137900),(1728,69825498636368),(1729,869295893689606294),(1730,454896551270432809),(1731,2089231806845364757556692634509333),(1732,17531453733450004876681220),(1733,21103522817663573781386730943732178948),(1734,68723436593188),(1736,143617668984422448746939432964),(1737,423386198426705951),(1739,4612122903329531928601),(1740,391843405828792327),(1741,30829748429675369062522886),(1742,1819524072808636460),(1743,91813382119446),(1744,554003234286264358),(1745,240189082819664412155060797484),(1746,14647106637931078631428),(1747,468430992672546863),(1748,828746454143139973),(1749,63475357754257671850197139),(1750,436884902143926289),(1751,2072672),(1752,3800421122591875735577),(1753,391848903789715476),(1754,140754200043703),(1755,906210194384828244073138995238),(1756,563017030409134125),(1758,55617340012335922936791142),(1759,3726535066004918345748),(1761,9408708772937214402710),(1762,74357498236005667501957255),(1763,106115691372716),(1764,74356059178275094828253334),(1765,468400752277233669),(1766,1837538475210555468),(1768,723016526376655785801453731844),(1769,69825297096763),(1770,9408695262138332397718),(1771,3763563672035219521540),(1772,7121267459154894831764),(1773,1783461190794838047),(1774,8389492787),(1775,7121289988698641997972),(1776,77380661434325176601534551),(1777,1148557008100139191),(1779,14905541203348301398060),(1781,7010591510957722427527),(1782,1819489987813892140),(1783,123709689569484),(1784,16980385998),(1785,88521356869660),(1786,141304358510688),(1787,9445881489759290073248),(1788,9408978994412817555616),(1789,1031430429688012936),(1790,9408978994412616229012),(1791,9445602263833748250784),(1793,67623992074276),(1794,9371594577066536214561),(1795,6198808639032118452264),(1796,68723503702052),(1797,468430992873914404),(1798,631424986385772028161695146137),(1800,562985691710447648),(1801,144128933447737351),(1802,391842306719981593),(1803,391830211957825556),(1804,108864805150729),(1805,633902378359595182179548192902),(1806,454899300049502253),(1807,1121489226686472342),(1808,10847144917140509089798),(1809,10847144930335655264275),(1810,8523251547150365376681),(1811,486445391383273513),(1812,1013432526336262303),(1813,572024227247915055),(1814,114905475432480),(1815,8301863596116719902868),(1816,628947897455209185316324098214),(1817,9076667382909313130665),(1818,29319956398883712532529156),(1819,6789217066326523355284),(1820,9408965514402811355295),(1822,9408965512752537133215),(1823,30829305680793252013350916),(1824,140204444549345),(1825,136901546721376),(1826,8560325195776425787526),(1828,1112516666678870180),(1830,936862535101046920),(1831,2555742085427971411525413065965590),(1832,140754199847065),(1833,38083524784862568542150686),(1834,255033179546521786635035754500),(1835,62871780364728738858016904),(1836,270245116042616837),(1837,8560118009301034107025),(1839,9445881522749001294014),(1840,436871705521209361),(1841,436871705521192977),(1843,140754200477925),(1844,1044961022799421573),(1845,125355600846953),(1846,70124818818631641123307656),(1849,1071984270166843558),(1850,114362498449417),(1851,5756068751473363312671),(1852,571992890830938144),(1853,140754198904856),(1854,7637672709877039988872),(1855,436900846203306001),(1856,9187302795410767290504),(1859,9408884439714383716527),(1860,270245118056177705),(1861,69825498636320),(1862,1153045213557809305),(1863,292749920375586836),(1864,126447528517671),(1865,1148554809681158351),(1866,9334881263145949929620),(1869,8375677594009993470105),(1870,127006948868228),(1871,9371981942711529709673),(1873,126459139006569),(1875,9482765992151152869572),(1876,391830761445163027),(1877,6567757048903082606739),(1878,9335174032859749720290),(1880,2072782),(1881,1139547611432755383),(1885,139100435169308)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2728043,get4 s2728043 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2728043 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12dc2b68e7502f1 0x120e42a801b095a 0x95c0e9893b1909 0x1a4453c86490236) (w 0x3594458846d140a 0x167c27980a50906 0x16fc44385b30346 0x1b7c239875d0df6)) (q (w 0x14f441e853909ea 0x225c42a84070c0e 0x100c3008c010b76 0x74e2fd80150042) (w 0x23a430c866b1d4d 0x17ec00a84ad03a6 0x840ac8bb90036 0x54226801a802b))) (q (q (w 0x21d40ee888a802b 0x7541d58cc11bf2 0x6e00a85af0c02 0x6a010c10d125d) (w 0x6e23987091732 0x20f46a780671611 0x70468a81f313c6 0x18040ea816b10de)) (q (w 0x542d783690756 0x2ca447a401b8036 0x2e642fd8cc11162 0x54239856b0e12) (w 0x17d457784968383 0x51c22c832d00fa 0x7740f98887107a 0xeac2fd886f1162)))) (q (q (q (w 0x43449841d383aa 0x20c4f1887b031a 0x100e0ea886303ba 0x542b581d30c01) (w 0x6c0e0871f0b5e 0x7061d28e948037 0x3aec1cc81471905 0x101e2d7885c83a7)) (q (w 0x7020e9c1f503a6 0x2302226c8a312e6 0x180400d8bb903ea 0x12b433b84e48037) (w 0x100a241c16b1a2a 0x353c086810905b6 0x100e0ea808313c6 0x3302098c1311b49))) (q (q (w 0x702249c7091732 0x23020e0c879021e 0x10a43d244938926 0x21ec6f1887c89ef) (w 0x14fe3a38cc089f7 0x21e40e0834315ad 0x706144888d10f6 0x6a2b6c6bd0cb9)) (q (w 0x16f4249827184e2 0x30ba249c0150036 0xb243df87a50a7a 0x11e41aa842f0852) (w 0x2ee419b8b0707ce 0x16ec00a82890c0e 0x564249801b0b6a 0x1aec58841598926))))) (q (q (q (q (w 0x4fc0a28e3d001a 0x167c2d5818b09e6 0x228c4b9844d074a 0x5444380830df6) (w 0x5660ac801b0b7e 0x11746a7802113c5 0x8604183ab040e 0x6c2de815911e9)) (q (w 0x2974584818a82b3 0x1b5c0a389871d36 0x14fc453808308da 0x1bec144894f09f6) (w 0x62c0728714889b 0x22c41cc86d7028e 0x9c45dc808307ce 0x16cc2df8159089a))) (q (q (w 0x74a138c0150036 0x11b44c341d383aa 0x43407e896d001a 0x2b1c3638b1088bb) (w 0x24c40a384af113a 0x704041845d0316 0x11340e98271111a 0x16fc2d980150512)) (q (w 0x261a0e0c1590036 0xf9c0068479084e 0x21d408680fd12e2 0x16bc46384030316) (w 0x20c0108399028e 0x5640e08d01116e 0x542b5801b0b7a 0x1c245cc8cac8037)))) (q (q (q (w 0x7bc20340218e3e 0x6c0104159908a 0x180434b8d3c8043 0x28443b2877500ca) (w 0x21820e0c01101ce 0x70451e8dfd0b5e 0x5d40bc80e51b32 0x20b20e9c12d0512)) (q (w 0x1d1c2d7849d065a 0x64c0ac8a3d08c2 0x7540f781e303f2 0x54010885503a6) (w 0x6c42a40218036 0x64e2a18e5682b3 0x5e400a82890381 0x30340bc8d991772))) (q (q (w 0x74e0108159025a 0x7ec0fa85af1085 0x6e00d802103a6 0x16f4010c1c11799) (w 0x5d40bc8d990c02 0x541448159025a 0x3c40fb41d38036 0xfc28c86411a0a)) (q (w 0x9c44aa88f484e3 0x15d45c880150512 0x2e6414c4271825a 0x207413442998e12) (w 0x255428c864108be 0x5414482710532 0x4b42ba803f0ae2 0xa6608a809484e3)))))) (q (q (q (q (q (w 0x9c2201c7e50f41 0x6c6518c8d05e2 0x9c60ac81d3025a 0x7bc13885bd1799) (w 0x74e00d81d302b2 0x286c0bc8d990041 0x5640fd812d181a 0x54144801b03a6)) (q (w 0x106455889e88037 0x8636b8343071a 0x34ca0e9c01b1161 0x154407b427180de) (w 0x15d400880390382 0x7060bc81750ae2 0x6c5b48de11161 0x113630085bd11ea))) (q (q (w 0x4ac059801306d5 0x5ec24382ed0676 0x22841ad835702ea 0x2ee458383e701de) (w 0x113400a82890c0e 0x33ba059c8a302b2 0xd8469d85630c36 0x22c41c683430042)) (q (w 0x109c4ce89e88677 0xdae1c683d71142 0x351c58987d71301 0xcec68088b7118e) (w 0x90450b8b028677 0x841ff8a1d01ca 0x74c010c38d0686 0x11360ac80150166)))) (q (q (q (w 0x90400684631bd5 0xdac1ff8a1d0206 0x22dc1c68d4717e6 0x16f419d844d1a02) (w 0x6c00a856b0c02 0x6e31b80b302b2 0x23a46a4811b0381 0x6c0ac83510512)) (q (w 0x70600a80b303a6 0x34044778bf31a91 0x351c0e085bd0042 0x56400a856b03a6) (w 0x20f200dc01b0166 0x10541c988871472 0x5446081d510de 0x7e40f181ef03f6))) (q (q (w 0x560e981590036 0x181a00dca490c01 0x18ec2ba40218a72 0x198445e40b3991a) (w 0x39640bd4159917e 0x2cd4754876c8383 0x11e423e842d0352 0x5446c41d383da)) (q (w 0xcee59a8820802b 0xdae272804709b9 0x288a00ac5a50029 0x37b43d4876d0262) (w 0x12ec2ba43ff8852 0x154467844158256 0x29e43918574889b 0x5e222ec12d16b6))))) (q (q (q (q (w 0x2c7222fc12703ae 0x12d431a4493819a 0x162c6c2449d849a 0xf9c1aa44fb9a5a) (w 0x17d65df831e8a7f 0x17de0fa81fd1059 0x341a2ffc1f5160d 0x27140c7818900e2)) (q (w 0x1ca230bc20500ce 0x254a311c6f9087a 0x17742bd4625829e 0x18ae36e8a910d7e) (w 0x18ee26386710cb1 0x36a2324c3971349 0x45c56a465b80f2 0x1ffc3168b228cbb))) (q (q (w 0xf4456c8a2f0ba6 0x174e2aa857a87a3 0x194a316c3971691 0x4c14946878cda) (w 0x1a3612c8d908d13 0x22c44438b1b10dd 0x9fa34cc39d14ce 0x1bee32a865300a6)) (q (w 0x1f0a38ac6b713cd 0xdec32a471d8e8a 0x1d161c9899c8e47 0x1dd62ed84c10af5) (w 0x77a3d0c5db1671 0x1e846f841df80c6 0x1ad635a8b308f6b 0x1eee3d08b4f1265)))) (q (q (q (w 0x1ef61f783f7172d 0x15f42c085950bf1 0x17e61fa8c628b2b 0x460bc801102e9) (w 0x12ee13284bb19fd 0x1efe14787c70f51 0x1b3430c86690ca5 0x15a42c785b08f87)) (q (w 0x1e4683882e8faf 0x63c0c48bdb00fe 0x1fd61f98e888fb7 0x1802407c6c7089d) (w 0xe432341f383e6 0x204e5d58179006e 0x15741a5815501c5 0x20765c4847a9033))) (q (q (w 0x5e419e803713c9 0x20741b883750022 0x259c1b0481f968e 0x20ae1a883d707de) (w 0x18ca418c3e71a3d 0xfa468f48618cd2 0x22361f4835490f3 0x226e1cf8a2512c9)) (q (w 0x291244ec0011125 0x24b244fc6cb0e86 0x10f406948a5962e 0x10f61d6894881a7) (w 0x3a44f248e78eaa 0x1b6431d490581e2 0x137c2d98e2c8c77 0x1d0c48b49158af6))))))) (q (q (q (q (q (q (w 0x194c18486a4925f 0x1d2c4bb493b8cb2 0x256633687d0929f 0x279a4b2c08f0379) (w 0x1b344ac49698ce6 0x25b63aa86e892b3 0x2fe233ac67513cd 0x30d24b8c2c3079e)) (q (w 0x175461a49818bb6 0x137466a89e6930f 0x26760868568932f 0xe2c4fc804f1581) (w 0x43c1b0404f8686 0x1d960748764821f 0x18546d3803d08e9 0x2d146a580f6807b))) (q (q (w 0x18546d3877c88eb 0x26ae0348aac8efb 0x295a4f2ca511b09 0x2a8c00049ed83fa) (w 0x306c2568c1c945f 0x29162f48c729473 0x1554017802d0ad1 0x27f64fe8dc8805f)) (q (w 0x1b6432985310af5 0x14b4298857c8ca7 0x1b642668a889493 0xb4c166847c949f) (w 0x296e680860094af 0x29d607783f506b5 0x1a324a0c5591281 0x1fd407480f107c2)))) (q (q (q (w 0xcdc1b982f713e2 0x29fe28b8d4c94f3 0xc7a544c3371119 0x1db43d9812b1c26) (w 0x11e417687ad0f4a 0x393c1b8412b88fa 0xfbc0f8847c952b 0x17562ea8c72955f)) (q (w 0x2672430c61910c1 0x119c268499d895e 0x39e2233c00700f2 0x16944794ab187de) (w 0x2b460f28c30957b 0x2b5627684f10b61 0x25a256bc67318c9 0x2b6635b85a3095a))) (q (q (w 0x24b2082c105030d 0x39340d74aef87de 0x2f9a0d7c0790a86 0x15542d589c10bd2) (w 0x16f44804b0782b6 0x2c4e33686ec9613 0x23fa2cbc5970d91 0x27c0e54b17962e)) (q (w 0x2c762198726813f 0x17c05b801702f5 0x2de36785d2802f 0x6ce29481b315a9) (w 0x306c25686c312d1 0x25a629180b68a53 0x2c8e2228125123d 0x137200fc01f1445))))) (q (q (q (q (w 0x288e2d584ad0f6e 0x2c72594c149184d 0x15241064b31923a 0x1c762ee871c841b) (w 0x39f2599c32716fd 0x2c8a59fc0750116 0x2fac4024b238b8a 0x106e20d8728900b)) (q (w 0xf043868b8f1225 0x2d263788901125a 0xe125a7c4cf1831 0x2d5e36e834b02aa) (w 0x2d2257ac10d15e9 0x17146264b5d83de 0x18040fd8b5c96bf 0x25d41f6844696bb))) (q (q (w 0x1ca448982f91ba6 0x2dae3f487d30de2 0x11ea450c4331141 0x10cc40f88a10596) (w 0x1c043c54b8383f6 0x2e3e18586a49713 0x2e6e2578a8f18a9 0x2eae44c83b110b1)) (q (w 0xaa432c84d510c1 0x1b3430c8673054a 0x1d9607887648553 0x1b5c3a086c10701) (w 0xf2416b82fe9763 0x3c400982f685af 0x151c4d542ff949a 0x374c17c8a148793)))) (q (q (q (w 0x171c67c89010836 0x544794a158de2 0x10d4215876a949b 0x2ef62af89bc9777) (w 0x1dc24e9c55f13a5 0x2efe1a1836106f6 0x9ec0b0830b0711 0x141c34741618db6)) (q (w 0x2632185c6330c62 0x15643648a031c62 0xb0c36d86190686 0xd741854be78582) (w 0x2f9c5df80d515ba 0xf4c37f83cb079e 0x1b6c16085590d92 0xd92160c3430c32))) (q (q (w 0x18c4171830b8206 0x186413d82c50492 0x2e3a13dc2c10686 0x3641c486c90e6a) (w 0x2634296834301aa 0x1b6c30c827b0caa 0x18c4171836481b3 0x27d437e42e38492)) (q (w 0x58406f86c90e0e 0x36417182c51d0e 0x9ec4c686550a5a 0xd0c30c86db0582) (w 0x9ee734800c81b3 0x186436d865504fa 0x159431942c181b2 0x1194364824905c6)))))) (q (q (q (q (q (w 0x5841c48a9b0e6a 0x9ec13e898d00a2 0x1b6c06c83430c32 0x133c6e240d98582) (w 0x156c50041618db6 0x934259863484fb 0xe3c66b8a988583 0x362171c3431a86)) (q (w 0x7b43bd40d98cd6 0x28941248b5486bb 0x2c0c23843cb9b8e 0x23121e7c343145a) (w 0x22021e9c82514b2 0x24b2238c83903ca 0xc7455744cf87d2 0x119e233824e8acb))) (q (q (w 0x25d2319c50913cd 0x11e438982ed09f2 0x195614787c708fa 0x151638883c10a89) (w 0x15c417886a90e1a 0x1bf60968ca31992 0xe601c8037137d 0x100e25f84031c41)) (q (w 0x284237fc0ef1995 0xdd239ac1a71232 0xfc23a498d888a 0x2d6c59b83750022) (w 0x38841b94475825a 0xe4c65c49bf86e2 0x1d342ee86a29403 0x1b74500845b054e)))) (q (q (q (w 0x1a9c6198740854f 0xb3438746a38dde 0x244a23bc3ed08ee 0x3a02353c90105f2) (w 0x65c0e7470f8412 0x1d1e3a38c8e9403 0x3aca3a6c74d1921 0xe8c5434a998da2)) (q (w 0x177e2ef8bd4950f 0x18b23a2c4570e89 0x1b34343462d8da2 0x156e2ad89868d0f) (w 0xf421e5c4570795 0x133432943d18e86 0x25c61a489708ca7 0x100a4b4c52512d1))) (q (q (w 0x14940d94403807e 0x261e2df8e768367 0x204a40ec42f1039 0xc0405648138cc2) (w 0x1cea180c0c90182 0x1022557cdf508aa 0x171c20d41918322 0x171e6e6882309d6)) (q (w 0xfcc6be82d113e1 0x2b4e15f8ad29607 0x2cde36783a70a3d 0x189a5aac6f30e21) (w 0x187c1494b8f8592 0xbe428a80b48c3f 0x240448985fd153a 0x24e61fa8938977f))))) (q (q (q (q (w 0xf0e1e183c106e1 0x1b6430c866b12a1 0x18ce30c863292a3 0x30d21e4c0910791) (w 0x15c25eac6d50bba 0x29fe0968c0314fe 0x300c2b885bb0805 0xe9c62e4be7825a)) (q (w 0x1454289891297d7 0x2fe61968e5a8a2b 0x228c60cc3a90dd1 0x14042cd8dee983b) (w 0x30be28086129847 0xa5a082c0790209 0x1b044a54c3180c6 0x2a4e3a48a929867))) (q (q (w 0x1aca106c7490419 0xcf40688b47078e 0x8f43c9876b0ec2 0x382c3dc801905a2) (w 0x19ec14480d18c2a 0x15c26f84e30946 0x18dc0ba81791812 0x16f43208954878f)) (q (w 0xffa22ec12d08ba 0x17ac39d43ff93ba 0x1b2c3ad45eb8e02 0x2bd43638aa88ec3) (w 0x2bd65ed800c8f27 0xbda01cc0350071 0x5d2604c9f10b16 0x6540434c4583c6)))) (q (q (q (w 0x6762ac8771033a 0x26c2626c14d18f1 0x111448f49b18686 0x2cd408f8174923f) (w 0x7b40d38d230eda 0x5ec02f831e989f 0x1db459a87b118cb 0x1fe45bd88210ed6)) (q (w 0xf6c1f58129023e 0x313c0fd88a11706 0x34fa1f5cb830252 0x9a613487a31046) (w 0x11f23d1c6610f71 0x63a450c31707da 0x35cc6be4b838212 0x6945a44c4f8d02))) (q (q (w 0x16f42048601125a 0x10262de86a6834b 0x1f22353c21b1391 0x19b429047c98996) (w 0x27264e583708a43 0x119a4e5c07b09c9 0x279c4cb82e10a06 0x31a2233c86117de)) (q (w 0x295c6be49978866 0x1bc42a28d629693 0x22962d388a48a8b 0xfbc32ac6550c0d) (w 0x31e600889ea98eb 0x32162fe84f90e19 0x2424093844d18f1 0xa9a484c5bf03c6)))))))) (q (q (q (q (q (q (q (w 0x2a4431586c10982 0x18ae217876a854f 0xdd2548c5110bf9 0x97c33287d90a0a) (w 0x13c45c445058866 0x4b46ad8cc889e3 0x6f40cb8bfa8fb3 0x2e260f48600837b)) (q (w 0x2a9230fc2590c3d 0x103c4514bfb87ea 0x47e08f8a7a98f3 0x156e2ad898109e5) (w 0x28ba4c0cbd901ed 0x5d40728a2f8ad6 0x1b4c380873a94f7 0x323e12f8ae28e03))) (q (q (w 0x324635c838f079d 0x61c0c4807d0769 0x2d142178bb6992b 0x1e643cb878901ea) (w 0x11f23c4c019047e 0x114c5004b4583f6 0x2d62193c3270656 0x2e6c270432b8bda)) (q (w 0x110471f4453898e 0x108e21188a29403 0x26923c9c17f0f25 0x109c4fb4bb7875e) (w 0x35d41eb83110932 0x225c474825f18fe 0x355c728866d11c2 0x35fa24cc3af0dda)))) (q (q (q (w 0x34a418882cd0cfe 0x1bc46ba8e2718fe 0x328c4a188e89947 0x8d44ea886f0426) (w 0x1d5446c8337075e 0x22c424c875111e6 0x81c488888693ab 0x23cc3aa8cad91b2)) (q (w 0x2edc47a84990ea2 0x32fe084886e9973 0x275444b8a2b1952 0x23d424c875111e6) (w 0x27564588cb9176e 0x297a515c06d1795 0x28ac00680f9027e 0x3e64e78911110e))) (q (q (w 0x1aec07c8ca910dd 0x27544708bc70d72 0x1d4446c88f31972 0x22c41d784990eaa) (w 0x341a07ccbb711ea 0xebc60b413f9456 0x2c9a24cc8a317da 0x2ebc207875114fa)) (q (w 0x2edc24c88f493ab 0x3e445189d511e6 0x87c6564499875e 0x228c4ea88f30932) (w 0x23d41d788b101f2 0x5f41c340f9976e 0xd0c24584911852 0x122e36883af12f6))))) (q (q (q (q (w 0x21bc2458ca91145 0x23cc5db88f50426 0xa0a245c0f91532 0xe0c1c284571286) (w 0x387c559800d0696 0x3e42458c7b0da2 0x27140c74457875e 0x50400680790933)) (q (w 0x122c63d845713ab 0x1ca207cc3af01f2 0x18b421388870b8a 0x2bac46c8343170e) (w 0x1b4454c88f30de2 0x115e1d189a511ea 0x7bc0ae815714b5 0x45408b886f001a))) (q (q (w 0x1c42245c8550206 0x122c5da8a5f87ae 0x23cc46c86f108ae 0x269454c8aeb11ea) (w 0x221a22bc3a301f2 0x122e08d81270c5a 0x2cdc6aa8001112d 0x97c664462d8ad6)) (q (w 0x2bae3208a0694fb 0xa64593ca3b10dd 0x17444438a7d112e 0x23a431688cf0b7a) (w 0xe8c4d288f51286 0x2d0c64388868533 0x97c2d1859b09e6 0x239c3aa88cf112e)))) (q (q (q (w 0x23d414c88d9150e 0x22c44a189a511d2 0x228c1d1845710aa 0x30b4474462d81f2) (w 0x2a1e42a8db114fb 0x2a1c59bcdb51161 0x225c3aa80f90c5a 0x1d546da4b4391ce)) (q (w 0x29dc59c84f2975f 0x1d543d08b2e9673 0x13c25a1cb43119e 0x331471c4bb58bce) (w 0xdcc443811b0be2 0x1b3c19b825f027a 0x2cde44b8b37176f 0x2f025e5c39712ed))) (q (q (w 0xb4c14a8be100c6 0x389c63f8d7519d6 0x2f2c458825f05a7 0x11cc3318b3711ea) (w 0x10f453e8897046a 0x2cde3678e6711c2 0x4b419b8ce7112d 0x36d44588a7d1797)) (q (w 0x10f442a8b37119e 0xa447488cc8887b 0x264a53ec8970b7a 0x2f862aa8b378f8a) (w 0x8d46968d8d1209 0x9644748c6111c2 0xcdc3fa825f04ba 0x221a3fac8971162)))))) (q (q (q (q (q (w 0x21bc3fa876317c2 0x29f446786f1136e 0x1b8c1cb86e11162 0x1d44479874b11ea) (w 0x1b8e08989248dc3 0x338a383c9710e0d 0x1c1c52e800d0226 0x2f1c30d85550682)) (q (w 0x24d2383c9430da2 0x128c20e47f58226 0x122c49149058ad2 0x24140728d2d066a) (w 0x2f1c470894311d2 0x3e442a88970da2 0x23d438388cf0b7a 0x15342458570920b))) (q (q (w 0x233c2de89050d8e 0x23d407c88550e0e 0x12b42d687148917 0x328c4708673178e) (w 0x23cc47a848b1162 0x23a43a58751112e 0x236421e86e11286 0x18b407c88551686)) (q (w 0x1d2c47a8ca910de 0x3e421e875111e6 0xcb40c9448b8c5a 0x3a2c0fc883d0102) (w 0x23d42e888871326 0x109446741938e96 0xeb44588193084b 0x1b4437541938cf2)))) (q (q (q (w 0x64e0c98679075a 0x21bc0f78e8b0849 0x122c1d686790326 0x236421e874b11ea) (w 0x18b407c88551686 0x8d433182d28327 0xa6446c42d384be 0xa6442a442591ce)) (q (w 0x2c4c3f9893c8533 0xa6446c8755041e 0x21540c98425112e 0x22c214cc3a301f2) (w 0x6a14cc29908ae 0x10960c981d50c92 0xe5c212896d11b1 0x29d443744258da2))) (q (q (w 0x225c11a894f0e0e 0x35544708a9911e6 0x1094467851f072e 0x3e442a83970da2) (w 0x3472212c2991146 0x1d2c00d443d875a 0x10f4467894903aa 0x6e47383ad11b2)) (q (w 0x21540398bcb11d1 0x1424317443d9146 0x2f1c25686b70e2a 0x23d416988e10ce6) (w 0x10f44a189a511d2 0x22c400d889708e6 0x215414c88a3084a 0x225a21ec19301f2))))) (q (q (q (q (w 0x228a22bc01b150e 0x115a245c8551966 0x1094458843d092a 0x64c07c82991146) (w 0x355424a8e66887b 0x125461644578d9e 0x1256367866d0dd6 0x23a45db82d311e9)) (q (w 0x233c22b88e1092a 0x22c400d8897087a 0x215414c88a3084a 0x6e23980f90326) (w 0x2d8c6f9893911e5 0x1c543e2419388e6 0x155425689930b5a 0xb4e2d388d88533))) (q (q (w 0x233c09680b30b7a 0x23a432f8ea30532 0x24e4615888710de 0x21ba059c8f3066e) (w 0x109649c82998b4e 0x321464b443d866e 0x115e3788b031202 0x6544e086bb1675)) (q (w 0x3224ac1530202 0x256c24a851f8fea 0x117466444958aaa 0x7e4274445d8b7a) (w 0x1eb43fe85fd0c02 0x12542d9862308ae 0x23642e0845d119e 0x1bc46948b03087a)))) (q (q (q (w 0x24e44378c2b110e 0x23a447980b3066e 0x288417d40b391ea 0x110c179869504c6) (w 0x117600a88ce88af 0xd5a274cca505ed 0x233a316c337194a 0xf042d98d4b092a)) (q (w 0x11cc43783fb1ba6 0x115c61588870e12 0x18b4274833711d2 0x125600a88f08783) (w 0x7bc60582ff1659 0x16a43dd84f28c5f 0x1ea22cec7530b3a 0x23641e083df0c5e))) (q (q (w 0xd4c24a88cf0b3a 0x115c274862d059e 0x5d21e0c8e9066e 0xf7c0f782ff1b16) (w 0x115e1a982cf066e 0x1a541318b7b05f5 0x34a179c44305e6 0xbcc1fd8ceb0c72)) (q (w 0xcdc274862d08ae 0xf0458a8daf0e12 0x23c423988f50166 0x1c72059c01b11d2) (w 0x311446c42fb8f76 0x4942398b6905f6 0x544678b63110e 0x243c4c942fb994a))))))) (q (q (q (q (q (q (w 0x264c43743c18aaa 0x1554487893908af 0xbec2cec33711e6 0x18be21e88d88b53) (w 0x3c422583e11549 0x1fa44f589090fa6 0x1aa42a784b9190a 0x352c2b8844d0aea)) (q (w 0xcdc096837304c6 0x1b861f08ba28c93 0x1d943e6844b8896 0xbdc7298aa48e0f) (w 0x99432485bf0e0e 0x18bc6a5837304c6 0x23cc2d488cf025a 0x23a4059871f05f6))) (q (q (w 0xcdc00d88f108e6 0x1c446578b968167 0x1aa4688888f0b7e 0x7dc5f380e901e2) (w 0xcdc096837305e2 0x274447042fb9a96 0xbec53c822d046a 0xbee4798637025a)) (q (w 0x233a2d4c11b18a9 0xbee38f82fb0b3a 0x329444381251889 0xbec03988cf16c6) (w 0x2cc0b5835108e6 0x16764f08df085f7 0x23642ce843d11e5 0x23ca17dc0b305f6)))) (q (q (q (w 0x109619b85a5084a 0xdc41e182f107f5 0x16a40ba81ef06e6 0x13a431688cf06a6) (w 0xcdc1a8870900e6 0x3154467435382d6 0x233a1e1c11b025a 0x19c455f82910c76)) (q (w 0xd441b4849b0772 0x32a46f9886f02d6 0x95c591888711e6 0xf0c1b8842706e6) (w 0x297c19b847306a6 0xd4c47987570de2 0xbec47a842511b2 0x2ce00d84730166))) (q (q (w 0x23ca17dc0e51549 0x279444b4353925a 0x33841e1c8e10773 0x5344e2800d1546) (w 0x336c1e143fb8286 0x160426489c51546 0x155436a88f307f6 0xfee60f88968787)) (q (w 0x271455188e113ca 0x10962aa85810992 0xc415782d919f5 0x38241b9822d04ae) (w 0x238425783b9066e 0x5340c08aa3001a 0x46c0bf817d0286 0xf0c10d8213084a))))) (q (q (q (q (w 0x21ba0bec6d511e6 0x81c10988871376 0x279444b83ab13c6 0x39440888e111e6) (w 0x233c4f88357045a 0xcdc1a988f502fa 0x5f647980b310aa 0x5fe3f285c9102d)) (q (w 0x16840c0c50f09e5 0x1d021a9c5b70836 0x1a742f984c30ada 0x16841b784f304ae) (w 0x11cc4438b9708c2 0x5fa1e1c8f50da6 0x5fe19b8b7d0a9e 0x25d40bf8c6f119d))) (q (q (w 0xf0c4c987ad0a1e 0x1c2c33f835311ea 0x339441188e91642 0x8d430f87ad0f5e) (w 0x23c419b861d1cd6 0x16b41f983e10036 0x84c0848ccd112e 0x23cc0be83f510de)) (q (w 0xb1a0bfc0b310aa 0x241c4f381870cd6 0x12b460d8c570d86 0xb1c0bf88e0858f) (w 0x4242d68ccd112e 0xfd44378213066e 0x2cc42a88f302fa 0xdcc1788e5482fb)))) (q (q (q (w 0x320bfc337124e 0x5340a189c519c6 0x128c20e83fa858f 0x23a45518a6f11c2) (w 0x13ca1a9c2c718aa 0x159c2cf84df0a4a 0x271403684c90afa 0x233c2d582c706a6)) (q (w 0x31ca1a9c855002a 0x5f21e1c6d50bce 0x2cc00d88f106a6 0xd4e2d184f282fb) (w 0xfee2d389b710dd 0x106e2d1859b1671 0x2aac47944259bea 0x37d42d18b38887b))) (q (q (w 0x169421e44e991b2 0x1e8474688cf110e 0x1bc41fd88f2887b 0x87c21e875311e6) (w 0x166c27488f506a6 0x21540be88d9043e 0x3134006417d8166 0x2bd207dcb6501f6)) (q (w 0x2d944b981690632 0xd4e45183a1043e 0xd94601802515f1 0x23d4378871107ae) (w 0x155c27984e90a82 0x12bc2d186c70a9a 0x23cc2fd8117126e 0x32c453f43fb802a)))))) (q (q (q (q (q (w 0x18a450a86af0d5a 0x8b433f8e6b1c16 0x25fc1b28d63073e 0x1bc438883d707ee) (w 0x13cc43788f50a1e 0x169c25188e109d2 0x250462b859b0b46 0xfec0068103068e)) (q (w 0x17ec451801511e6 0x23c40be835310aa 0x2e946a943fb8036 0x19fc22287270e52) (w 0x1bc43d188870d02 0x24cc47a88e902a6 0x238427984e9149e 0x23cc437859b0946))) (q (q (w 0x40c4a08c570b46 0x15742fd85a50b4e 0x13a63a987b4887b 0xfec467843d0f95) (w 0x6c478817d1146 0x98c12f80d087f7 0x238475184a3131a 0x4940728aa314de)) (q (w 0xff454e443d91d2 0x172c6fd88e1189e 0x18f419e889700ae 0x5cc48187270c72) (w 0x4943b183711466 0x15b6378844503ae 0xcc45188e9087a 0x168c36c855a8b3b)))) (q (q (q (w 0x15545ea88f50b3a 0x23cc44385a710de 0xd4c42a84e918a6 0x10962fd842489d3) (w 0x10c47084ad09bd 0x109c64b81d10cfe 0x1a441fb872719f2 0x14dc3888d6310de)) (q (w 0x13142f180a90b4e 0x1bc42798ca10a1e 0x5447985d1110e 0x109447a85a30b36) (w 0x5f41fd84e9119e 0x28b21fdc01b11e2 0x2abc39d8563090a 0x23d46fa85a314ee))) (q (q (w 0x1b1c2aa88cf0ba2 0x221c2fd86b90d7e 0x284c44b44e9841e 0x385a2cec89b0ab7) (w 0x243c467859d01ca 0x7542cd84f30e9a 0x83c443821910de 0x16762d18221107a)) (q (w 0x23a421e82651319 0x233c092860b09ce 0x15b447442658ba2 0x864437860b09ce) (w 0x174446785a511e6 0x494274859d11ea 0x23d4132820f110e 0x49445184e90b3a))))) (q (q (q (q (w 0xd4c42a820f110e 0x6c478817d07f6 0x65457681648433 0x73c0e88327036a) (w 0x11844c98543014a 0x1bf42d985bd11ea 0x233c1b4847310de 0x1ef2052c20b10aa)) (q (w 0x1c4c48e837305e2 0x2f1427c870d1bba 0x181c60085bb0b7a 0x20f405281ef1476) (w 0x23cc42a812d02fa 0x6c47888cf002a 0x2960df821911b2 0x21bc51d80e71c69))) (q (q (w 0x4444b8d99012a 0x195c34b817902ea 0x5f445180a503f2 0x23644678855025a) (w 0x5b443740958432 0x221a052c0e5022a 0x2154052809519a2 0x2364467817d1146)) (q (w 0x2a446a640958432 0x223c354854f190a 0x15c42ba89231aee 0xda44438acf0b7e) (w 0x4fa052c01511e6 0x29410381891a6e 0xe844b98169112e 0x6c47888cf012a)))) (q (q (q (w 0x86446c817d1146 0xe8410380fa812b 0x4fe5ae88f2814b 0x17a447a84f30b56) (w 0x256c2c185b30bde 0x1e3c0528855001a 0x103c0ce416d9146 0x5b4081897f02a6)) (q (w 0x5f404a88a311b2 0x3864303416d8432 0x340f784c902f6 0x39408a810310de) (w 0x43c78a2f095a 0x15ac0b6839f112e 0x5f445180a510aa 0x29610c88d9012a))) (q (q (w 0x264c4878b2311e9 0xe8407d416d8aaa 0x6766038a6e81f7 0x5b607d816d10a9) (w 0x170c50886970fd9 0x5e4300805900be 0x103c06585b10b0a 0x15540ce800d089e)) (q (w 0x3ec42a81250f1e 0x99646c816d03ce 0x23a475184d9078d 0x238426489a71cda) (w 0xb0c174832304de 0x226c5378c1b04ca 0x39444b805700b2 0x5d40ef81790aaa))))))))) (q (q (q (q (q (q (q (q (w 0x79c07d8855024a 0x23c446c816d10de 0xe7c730889682db 0x215409288d902da) (w 0x1634279416d81f6 0x5d40728aa283bf 0x3ec42a81e3024a 0x23640528887012a)) (q (w 0x79e0be88a30432 0x125c09e83d714a1 0x26a415b845504ae 0x23d46fb8b99073e) (w 0x21ba132c4731646 0x2d1c0738427153e 0x23a430a88130ee6 0x5d400882650ce2))) (q (q (w 0x5e41cf832d0102 0x79c4708001112e 0x4940b681e3107a 0x6c47880fb10aa) (w 0x86446c817d1146 0x29444380950ad6 0x1854409877282db 0x5d447480ed01ce)) (q (w 0x79e144867102f2 0x181c35583fd1789 0x18042e185b9027a 0xadc403825711e6) (w 0x2c8c47a81e717f2 0x21bc6fd812511c2 0x86c10b808110aa 0x236400d88f1015e)))) (q (q (q (w 0x75405288870432 0x5f4451839f02da 0x115450183d48103 0x45444d40af858a) (w 0x9c400682b704de 0x894206811112fa 0x21520f3c39f02d6 0x29410c81e702d2)) (q (w 0x2040be88a302da 0x344251891483cf 0x38dc1b082e90d8e 0x3407286d50992) (w 0x5d44be805911ea 0x5e4591840d0222 0x5a442a8225024a 0xa240ea888711b2))) (q (q (w 0x34641e88a3073e 0x34402b83211a29 0x19dc33888e111d2 0x5f404081e70cbe) (w 0x29444380950432 0x2ba040c16d03aa 0x2c8c44d88f50362 0xd140b48855044a)) (q (w 0xc8c4b58329065a 0x5f44518081091a 0x294443821911b2 0x49453d408182da) (w 0x2a8a057c1d5112e 0x2364057885512e6 0x2c941b340d19146 0x21a088c40f175a))))) (q (q (q (q (w 0xd8436382c70786 0x1a7c22488e882d3 0x1bcc3d7873909d6 0xba4340867f0dde) (w 0x289424087130e22 0x2e940b483d70922 0x21bc1d0811111e6 0x25cc36a88e10426)) (q (w 0x315447441119146 0xdbc1b8825f0236 0x23d422285c5146e 0x2bc42a80d10222) (w 0x221c0b68081112e 0x86446c8095014a 0x242a040c17d1146 0x53c36e8b870902))) (q (q (w 0x233a04ac8a30686 0x75404a80a598da 0xf2c4048be4812b 0x16fc1fc8b26815f) (w 0x2be42a80af119e 0x228a068c38b12fd 0x44604088b11a8e 0x340447a8015027d)) (q (w 0xe2c4bc804f119e 0x32027c8a30686 0x25442a804f0222 0x20445888d9037e) (w 0x296a027c01b11e2 0x34471986dd0dae 0x75445181bf009e 0x13e04088b111b2)))) (q (q (q (w 0x1842a88a3b01ed 0x28242b88c4500ba 0x225c00085bf024e 0x25442a80af009e) (w 0x236404088b11146 0xfd4528404f83aa 0x2de4474405d9272 0x2e045518c5511c2)) (q (w 0x47409180e5119e 0x398c34b811b024e 0x21bc10b883d1cc2 0x225c0ea88f300ba) (w 0x378a04ac01b11e2 0x23d2068c1d51716 0x254068811196be 0x215402780811162))) (q (q (w 0x30fc408409591b2 0x1c4411688e10d56 0x23cc1fa8e0913ca 0x20341a0899a81a3) (w 0x53c2aa8c550cb6 0x21bc0688015119e 0x225c04a8213072a 0x204458801b11e2)) (q (w 0x16fc0f94095809e 0x32068c8d9119e 0x15546b5865b0682 0x20f443780d1029e) (w 0xe4c10d82130106 0x1b745c589c081a3 0x3bc50b80811162 0x47646c885503aa)))))) (q (q (q (q (q (w 0x2a342d681990f6d 0x21bc28f81011032 0x22c42aa8341023a 0x13c04a80d10102) (w 0x75405280811162 0xf04467404f91b2 0x23cc02e886f19a2 0x378a04ac8d90222)) (q (w 0x1802052c74716b2 0x16ac05288f50b8a 0x78c04a8015119e 0x23c446c80811162) (w 0x157440640958036 0x2acc006834b18be 0x2960a78c4d1906 0x21bc6c189cf1369))) (q (q (w 0x3461ca88d9170a 0x4461ca814b13a9 0x370c1a5865b05b5 0xe5406888f50222) (w 0x204458809510aa 0x28944854095809e 0x233c00a875705fa 0xd0c1c588f101f6)) (q (w 0x25ac5c940d193f2 0x225c71984511006 0x233c00086dd17ca 0x2e4a07dc38b11b2) (w 0xd7c3bc8dff05aa 0x543ab82fd144a 0x34442a80af01f6 0x23641c5834313f2)))) (q (q (q (w 0x261c46740af91e2 0x28ea068c3f902aa 0x5743e540fb8b7e 0x215406880fb119e) (w 0x20445883f910de 0x50469b800c81a3 0x228c05780d10296 0x22c400d804f012a)) (q (w 0x3762027c8d90102 0x51c04acc7b138a 0x1d5c17e40af840e 0x31545ef8b0717fe) (w 0x34622c837f0dba 0x126c51d841110dd 0x23d43ab85bd05fa 0x3ee47888d9002a))) (q (q (w 0x2aa088c5f31325 0xc3434e8411100a 0x444502830703a2 0x228c360805d10de) (w 0x3ec36b89f91296 0x344467801511e6 0x11641bf88f110aa 0x2d8c46740ab815e)) (q (w 0xcd449c88f3002a 0x3464fc894b1146 0x233c00a85bd027d 0x1bfc088c8a31696) (w 0x20f403180d111ea 0x225c0558df30416 0x23c4057885508e6 0x1b7458340ab91b2))))) (q (q (q (q (w 0x23cc00a88cf01a3 0x11cc6f988b11952 0x23c447a8111110e 0x2932088c8871162) (w 0x64c1ab88cf07ea 0x252c451833501de 0x11cc6f9811113f2 0x44647888b1110e)) (q (w 0x104408ec05d10dd 0x350447983291726 0x1d5a091c74508fe 0xca424b849f0826) (w 0x3ec46786dd13fa 0x35ea07dc7450246 0x228c1c38a250536 0x2ac3a2811101f6))) (q (q (w 0x215422c88d906fe 0x2ae4588887015e 0x2fa07dc3431621 0xd8c512848f0056) (w 0x1d408b865d0ef2 0x225c730883d061e 0xae42a834301f6 0x6f4208848f017d)) (q (w 0x22e20080750116 0x28442758d3d1cfd 0x5e407480590ede 0x7e434b8c0102ea) (w 0x21bc089808b107a 0x116401588a300ba 0x54479800f10aa 0x3ec2ad402b91e2)))) (q (q (q (w 0x82c41e805d1146 0x23cc01581d51be6 0x544467800d002a 0x2ac08d815b02ae) (w 0x23c423980af10aa 0xae44388d91162 0x82c0778e631079 0x115a02cc4731be6)) (q (w 0x2c1c045c8f300ba 0x1b740ad8555184a 0x228c1ca8855119e 0x13c443802b0716) (w 0x2ae00d80811162 0x215400a808b1145 0xe541c580ab11e2 0x6c04088b10056))) (q (q (w 0x14cc0e4408b809e 0x33471a40af839a 0x1a5c73189190c02 0x20f205fc1f91cc2) (w 0x3e00780bf1666 0x74441e85b3199d 0x3c00680a91356 0x2bc0cb81b50366)) (q (w 0xe4c44b805908b2 0x23cc02e886f14c2 0x23c442a80151146 0x3e46c83950716) (w 0x39840068b3f1079 0x22c007811b02ae 0x23cc02e886f14c2 0x215402c80ab002a))))))) (q (q (q (q (q (q (w 0xe4c1ca88a3112e 0x13c443802b0716 0x22c400d88f111b2 0xfd469c400f8102) (w 0x2ada015c8a301de 0x28b433d8a251b8e 0xd0c08b865d0ef2 0x1394212802b0716)) (q (w 0x23cc2a4822100ea 0x21bc25782890b4a 0x2b74553404f8b4e 0x221c08d893708b2) (w 0x1bfc22f81791146 0x228a02cc1eb000e 0x18c37f80590716 0x169c437804f107a))) (q (q (w 0x1094015404f8512 0x23cc70a8887041e 0xae2d282991146 0x28942ec8a970341) (w 0x12c13c81d10392 0x1164107815706fe 0x2f8c0728e17110e 0xd0c1c582890c3a)) (q (w 0x12e00683f910de 0x14e029804509bd 0xdfc021805109bd 0x166c2568ca100a6) (w 0x3402588e10796 0xac144838b0632 0x2cba015c8b1009e 0x233c36e85550eea)))) (q (q (q (w 0x2402015c8b10056 0x34ac1c185b3084e 0x2c64264800d0696 0xa9c36e8a8f11ea) (w 0x12e1c985a511e6 0x116c443873f11e9 0x13e479842708b2 0x66c4b58bed092d)) (q (w 0x2bc49081cc80b3 0x1662d1820f00b2 0x404045cca710dd 0x156464f80e31146) (w 0x169c04588a28157 0x49c05580d71136 0x261447a8059110e 0xdfc139800d0696))) (q (q (w 0x13c1c988f30e8a 0x1662d2804b119e 0x2cd44a087991ba1 0x385c45188130022) (w 0x169c4378e1503ae 0x23a44708ea30c2a 0x37c06a8e251836 0x233c02783930696)) (q (w 0x16408d85a50096 0x1e6411e408b912e 0x23a40768b350c2a 0x197c3388e151c2e) (w 0x166c2518ca109c6 0x225c60d856911c2 0x21ba055c2990066 0x2ac07285a71c2e))))) (q (q (q (q (w 0x9c413980511ace 0x13c1c9808b001a 0x1642d2804b119e 0x2fcc443404b912e) (w 0x12e44b80590096 0x21bc027cca911e9 0x3ec45185a7084a 0x83c1c985a511e6)) (q (w 0x22e2608b2e80b3 0x12ac27985db0ba5 0x22c36e807b1516 0x169c70a886e8117) (w 0x22c46780fb1146 0xe4c0258059110e 0x22c4478802b112e 0x2546af89b28057))) (q (q (w 0x12e10f839518f6 0x3c025802b10a9 0xae00d80811162 0x12e26085db0a6d) (w 0x166022804306fd 0x55454685d50f6d 0x171448040818dba 0x50407e8dd88117)) (q (w 0x2ae1fc88a2812b 0xfcc6be82d106b5 0x6946428bbe815f 0x1bc449683f707c6) (w 0x35e011800c817f 0x232a06fc0151191 0x129470540ed802a 0x1f3422340fb8112)))) (q (q (q (w 0x18cc5f741118f4a 0x13ca089c669095a 0x14245f7412393a6 0x19a430c89ef096a) (w 0x3474e8bf6824f 0x1cb4366812714ba 0x1d6c3348619035a 0x49e23985fb1416)) (q (w 0x326209fc68f1931 0x194c35282bf0e2e 0x36468689170aaa 0x233a0a8c6190cd2) (w 0x5a606c81271576 0x32040b4892f02a1 0x49c3348619035a 0x157460241279162))) (q (q (w 0x18640b08bcf0696 0x49c46041518cd2 0x22c41cb8ab4824f 0xbc1274127824e) (w 0x3645f7886105c2 0x2a6c15f813e805f 0x15dc279872f04fa 0xde41bd8a83099a)) (q (w 0x18643668a0b156a 0x2ad439180d90cd2 0x18643668a8f0966 0x2e720b0c02f0cd2) (w 0x2a6a0b4c6190cd2 0x54415f86b50e5a 0x19a430c86311932 0x2a6a0a8ca0b01b2)))))) (q (q (q (q (q (w 0x390409f893b057e 0x54428388d90e9e 0x5840b48a0b1492 0x19a430c86cd005e) (w 0xbe458812701b2 0x279a0a8c6ab163d 0x94334861919a6 0x3645f782e1049e)) (q (w 0x1d3c464416190c2 0x12b40b041699576 0x19a46408a0b02d2 0x175c38040d981b2) (w 0x49c01780d882c3 0x163c602402f9162 0x343401740d98e0a 0x19bc458402f9162))) (q (q (w 0x5a61f687ae824f 0x221a0b6c15106ad 0x250a0bec83d0c2e 0xac46041938722) (w 0x163429884f2832f 0x131c2738cd91a62 0x2a3c4a941998aaa 0xee20ccc5550332)) (q (w 0x27920cdc8c107d2 0x30444c941a187d2 0x1cc0cd88f2834b 0xe5c42a8199119e) (w 0x64c4518943073a 0x22c4093802f11c2 0x1ce00088a2805f 0x3a02093c6c312a5)))) (q (q (q (w 0x218a0c9c07f040a 0x166427141999a4a 0x2a0c4ac8309008a 0x66e30c802f06d2) (w 0xeca0d8cb5518e9 0xd1c18541b38036 0x1d4034800c836b 0x6f62da8ab880eb)) (q (w 0x5e20e4c3ad18b9 0x10bc1b98d11006e 0xcdc0fd812d1a96 0xa2446080f101d2) (w 0x2a9201bc637005e 0xdc60641d787d2 0xde460802f025a 0x38420f3cbeb1145))) (q (q (w 0xdc0f341eb8852 0x3d2007c5fb001e 0x13fc27141e79c46 0x85e1d888548417) (w 0x37b409b80190ed9 0x33cc1aa83571c3a 0x86619b89f706e6 0x25b210bc2171285)) (q (w 0x1b3442a88d9075e 0x1bec54d819a8443 0x186401783690d9a 0x10cc46042258cd2) (w 0x305211ec02f11ea 0x179444342658d3a 0x82461784f284df 0x2304218826f110e))))) (q (q (q (q (w 0xbc3a4816104ca 0x215411e88d9084e 0xcdc14541618442 0x23cc017823d87d2) (w 0x225c0b088d90b4a 0xea44a14161842e 0x230442a81611146 0x2df427d41618442)) (q (w 0x88611a83370c3e 0x119a0cec19d1145 0x1864366866d14ca 0x2e82137ce93095a) (w 0x6c46042718292 0xa2e2618cde84fb 0x2b7a14dc6e710c1 0x8b41aa42a7958a))) (q (q (w 0x228c19b83e913a2 0x9f401786cd14ca 0x31fc470866910aa 0xfa410b8897005e) (w 0x9f44a183a91146 0x46c6cf42d190aa 0x30e216ac5810666 0x49e0178369024e)) (q (w 0xbc1b48c6111c1 0x251413742db842e 0x30b2137c669042e 0xb4416d826f144e) (w 0x364279426f8e3e 0x27a416287ff068a 0x267c34f83b31462 0x18643348a0f1d26)))) (q (q (q (w 0xda4137885110b2 0x11cc0b08217005e 0x1d6a06cc2d104fa 0x66c29684f313ea) (w 0x85c30c8a0f1416 0x9f423981610bf6 0x36606c88e10cda 0x13bc2568ead13cd)) (q (w 0x19a430c80d90d9a 0x16bc43340d991c2 0x8d429f8bb882c3 0xcdc13e8217112e) (w 0x215453288a3005e 0x23cc06c86cd0cda 0x11bc0e740d985a2 0x10144b240a38146))) (q (q (w 0x3fc0ca80a31306 0x19b40cd87c28147 0x65665087f081ff 0x1a443788b1d1181) (w 0x9fa0e7c3330337 0x66c1998537014e 0xbc1b480850c12 0x30b45f580d902d6)) (q (w 0x23cc36686eb0746 0x138c72088f50406 0x216261866d0a82 0x138c0428045039d) (w 0x24dc59785410986 0x23cc36686eb0746 0x19b472088f50406 0x13ca042c8a3005e)))))))) (q (q (q (q (q (q (w 0xa9c4ac85a30986 0x21436185571942 0x2fac01783690d9a 0x221a042c66d1146) (w 0x74446c88cf1482 0x15c399873105be 0x1d6c11584e5141a 0x13cc2d5879b0a02)) (q (w 0x25640b284c31326 0x5ac0178369001a 0xe8c6168beb01b2 0x1b0c366866d0dd6) (w 0x15842ac85550aae 0x132c56284e0814f 0x22ec57788688337 0x66c05341cf91e6))) (q (q (w 0x1b3433686c30ac2 0x66e4dc8568814f 0x23d43a084271391 0x46c01786cd1ada) (w 0x236406c8beb113a 0x16442c9864d193e 0xd1c2798bbd0b1a 0x66c25384ad001a)) (q (w 0x12dc26184c70996 0x66e05389370d9a 0x13cc218853105a9 0x139c0a9858d10ee) (w 0x44488893024e 0xe8c5f580d9005e 0x129c366866d0dd6 0xcca0a9c941095a)))) (q (q (q (w 0x1a742f98d031586 0x80e703889883a3 0x85e47983ef10dd 0x11f2137c1fb08f2) (w 0x420d4c8970352 0xbc06c812d03f6 0x3640fd891884fb 0x3640fd81a90eda)) (q (w 0xbc214827d112e 0x13cc2d0826f042e 0x3a2c47a874303a2 0x32c3368c2d03f6) (w 0x256435e8941094e 0x5ac0b18beb0016 0x15ac017836901b2 0x1bac1d188c08197))) (q (q (w 0x32e06586cd0cda 0x9fc0da82bf15cd 0x1a740438333036e 0x13cc14888f50e86) (w 0x54c06587710b26 0x250408184a711b2 0x36401783690016 0x29c3368c2d17d6)) (q (w 0x8427140cb8336 0x1a74199804502a7 0x1040e588868353 0x14e43e484e30456) (w 0x164c460898b0c0e 0x113c27985a10b1a 0xa4447a81a902d6 0x6de017866d01b2))))) (q (q (q (q (w 0x138428080690a95 0x10c0a941d189ba 0x6a40e88567036e 0xbc14888f5001a) (w 0x24dc37583a301b2 0x19b4366819b014e 0x54e45180850196 0x44498c3b0efd)) (q (w 0x3643a1800d0226 0x1b343368c2d17d6 0x82c6104113926e 0x30ec021858d0666) (w 0x224c006812709ce 0x36408980ff0002 0x19b4366893717d6 0x13cc2a187c88003))) (q (q (w 0x342d085ad106a 0x54c0fd8a3503f2 0x1bac1d180d90002 0x29c49b86cd0cda) (w 0x228c04280cb0336 0x5ca000c08511b2 0xb9c5804085825a 0x32e1018890814f)) (q (w 0x88a07fc1ed10dd 0x184c29b80a10152 0x30416c80988153 0x186414d4099818e) (w 0x1ffc0ef40c18cd2 0x49e1f38c628227 0x21ba0a9c3d91b35 0x40b9c5af024e)))) (q (q (q (w 0x6c460802f01b2 0x66c25686748337 0x282c3a583b30c32 0x41a8802f06d2) (w 0x6a606c816b156a 0x6a42548cd317dd 0xda43a583b30552 0xd4406c816b005e)) (q (w 0x282c55a866d0002 0x140c536824e8353 0x4fc64c84a90182 0x1d6c0e48225057e) (w 0x66c00083510352 0x30650586190cda 0x2202091c34d0245 0xbc46488bb0912))) (q (q (w 0x219a09fc00101b2 0x234445c887f162e 0x2e40e5813f006e 0x168421082e70176) (w 0x138c3f080e101ba 0x287c3a5872f15d2 0x1cc414e82a50546 0x1a1c32c893b0fa2)) (q (w 0xbc000835106d2 0x1b34375819b01b2 0x157c0058c2d0cda 0x233c00788d88017) (w 0xda405cc3b3006f 0xbc000835102d6 0x2cc36686eb01b2 0x4345800b098e)))))) (q (q (q (q (w 0x3040cd80d9005e 0x13cc36681230cda 0x2ee2ab89bc8017 0x406c80b3005d) (w 0x2f40e6813e8183 0x152c46782b3001e 0x23d2007c0d90ca2 0x3c50681ad039e)) (q (w 0xf343fa858d005a 0x155c2b480e1069e 0x13cc25780bb09ca 0x132c0b2800d00f6) (w 0xecc005819b098e 0xd4401783690182 0x19b436686eb0002 0x32007c0d902d6))) (q (q (w 0x196413b82a51a1e 0x2c06083b3001e 0x3640b5802f06d2 0x1b34375800106a2) (w 0xa9c3e8400b8cda 0x1d6c34381c90a4e 0x30b40058c110986 0x66c01783690d9a)) (q (w 0xa940d9400b8cda 0x14c4292833309c6 0x41a8816b06d2 0x19b437580d9005e) (w 0x3e36684c70af6 0x1b34263857b03be 0x1d2c05c402d8d86 0x1b34375802f06d2)))) (q (q (q (w 0x5ac0168c2d0cda 0x2c000835101b2 0x2c00d875a8017 0x362005cc2d0336) (w 0xecc375402d806e 0x129c2808520806f 0x2e005802d0173 0xbc1b486cd006d)) (q (w 0x41a880d902d6 0x2e00d800b0cda 0x23042198d4b119d 0x3640178e4111ea) (w 0x6000800b0cda 0x2e42aa800f09e5 0x6c000800b135e 0x2e6eb85708003))) (w 0x228a007c6791c81 0x2d874e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2040039),(2,220453289377796),(4,963870386419851397),(5,252566065176379990021716885508),(7,140204444491945),(8,17593863946245),(10,16979533911),(11,2951623180726640427013),(13,2040001),(14,98530332310453589293457414),(15,3837386691972967055367),(16,14026547232),(21,193),(22,136901614182452),(28,47832446869511),(30,31435871794158843229233184),(37,8781663607213365256334),(39,139646365769757),(41,114362363994247),(44,855785096552194183),(46,68723033743385),(51,828749752879423623),(57,8412152194057900466201),(58,9799082121),(64,1013428127350055059),(66,3209981184398831288328),(67,9298167939327006572692),(68,544994935452770340),(69,572025878662856735),(74,869295344135118995),(76,515044717463179285298995593348),(77,968361341193601156),(79,67101286662872519467475079),(81,631416522096974570162698215569),(82,968375087236645017),(83,348491517859463768079117787753790211088524),(84,348488692824007456904563504325883384234119),(85,106115154288692),(87,572025875709927444),(88,7674638255619302375569),(89,106106563502105),(90,4095636594410358423596),(91,136904097587398),(95,314474552489441283483764162589),(101,9298023796647515365416),(103,7674737355151331434628),(104,139102650818719),(105,69826370822199),(107,81923415285894),(109,32989308690452),(111,1139533865389334624),(118,1139536064412590180),(123,1918587496001439842308),(124,16711688345),(125,97927455969281793736343561),(127,85766269313049),(130,720662262310944901),(131,6789217066326187810969),(135,846777897163571353),(136,19345137664825822487609374),(137,9408979025201760682172),(142,85770296008729),(143,2089231806845254059076751081005060),(147,292764215905853465),(149,14456672959355533238530143528209760260),(152,1787976884513071108),(156,12396648918378955243585),(158,247725469846462489),(168,563009331411722291),(169,2068966730215651793863039443591174),(172,8486529200182671515712),(175,1139480531223371841),(176,139102582915100),(177,963870386419859607),(179,571983915489803958286568579094),(180,15089999637986056552494),(182,4612172442925298786324),(183,572025876515348512),(184,3837386691975785865248),(185,1139446443544059929),(190,101165337657360),(191,255033179546553311831286497284),(192,14631403599),(200,698236568909426505989973311506),(201,1121496923200757905),(202,1044958823239434373),(203,64),(204,6715317457704769298486),(206,7932946729590055813172),(208,563005483121025065),(210,1148545463832297629),(211,184665178854596613),(213,232759023551496071958751133700),(215,7637834838364650610821),(216,37782510882623970452176925),(218,103366241058963),(221,7674566192526900969608),(222,53332421566486),(224,2213847997219260760069),(225,571992890025566240),(226,68726725025845),(233,2576081440877856162699231914672132),(235,562985691240636436),(243,48854727042712330370368120658547875844),(245,562985691509088288),(249,53332622417937),(251,30830818381368988665061396),(262,1148554809277931665),(268,30528586971505176942649382),(272,31435797944126655579889693),(279,238713322386694149),(280,38083487868852574695555102),(285,454892702778236933),(286,4611978786491718869033),(306,9445881510652964102334),(307,17531416839961858464342022),(308,274853519207667371243443904518),(309,30829748465705265861550086),(312,968387732626989209),(317,8560320698772861632646),(325,1148544912465322129),(327,68723839180832),(332,1843228),(335,86867928866848),(336,711654512695975969),(341,1801492083522560018),(349,9408947493957323702462),(350,70126220757660545743331415),(352,8707894651364148945029),(355,14429659287),(361,1286240),(363,12819341489),(369,74357387411402396527804569),(377,572013781216280623),(379,30240126828564),(381,81917643251765),(383,247727118711201797),(384,515045321926098099812703469702),(386,9076622342514455814294),(394,8228216236355917185054),(402,711616574242627604),(405,140202699579596),(408,105564995911824),(413,19647295278696244109811718),(416,118211594346631),(430,562985691710201881),(437,127557309071495),(443,136904567087257),(447,855785096552431766),(478,292758717542432797),(479,828761849185288349),(480,17114521757),(482,441397847553171511),(484,7563885733583007129735),(487,74356022284786947610296468),(488,9408979025199143248053),(489,1135012669683114037),(501,4685909879623900176409),(511,2089303610390326816050881071562756),(513,3763487110844574400551),(515,139098824359964),(516,572025878663061551),(522,463922444504342535),(525,140754602959008),(526,463926291520200745),(527,864795044384989340),(528,1135012671898681500),(529,77078282130749906077515828),(530,140202833617056),(539,571992889958408224),(543,69825297080351),(549,787367950760793999096559288350),(550,51682885181459),(551,14094540948),(553,1044962121572868232),(558,16980295801),(561,105015642783903),(562,140200551833772),(568,8264852992934283845665),(570,3210012722241076428825),(571,563017027993190445),(577,125908041408665),(579,292763115857379348),(581,6641512461511245955101),(585,1033125767164584837124),(586,16980574295),(588,828750302635163782),(590,1062975421308903557),(592,14631444625),(605,463918594066161671),(615,69827377504309),(627,15503966423),(629,224306412503116),(632,9445881518899636977883),(635,14499433610549794291756),(642,549710361891531115279700910121),(646,130302598054029),(650,69827377635407),(653,38387453479846891496267846),(660,1135044010664624276),(671,292763116192956445),(674,38388006747047917942849564),(681,1751949738842415122),(690,562985690300915729),(695,609136323133165828765366542398),(702,122060220711062),(707,1744440747103489872843257378029572),(708,68727664549917),(709,2250741493063529701382),(714,628947897159989211547749826710),(715,9076816020391130185906),(736,572024229798355023),(739,15053115177380602298444),(743,1144014365272825887),(744,69824827285535),(745,135254830145734),(746,1108009218089869462),(751,123709488029855),(757,9445881518898898518175),(762,2140043014223769698320),(763,702640713217089569),(764,562980193548083225),(767,436884901540003869),(779,101165741318289),(783,3837170492802037260324),(784,9298163434072474353694),(785,69825297080375),(786,1040449725516931225),(789,14351859657960319279148),(805,8191075032088595030158),(807,292764215905927199),(810,37782510936674313141977120),(813,101165338640517),(814,1031425481885761669),(833,4021840609816753848364),(834,4575283464424686755886),(836,3837138962656239099909),(838,17531453724441157293981700),(843,53331481591825),(844,9187311801510309077057),(849,631423777164660360175984369734),(851,869295893421146257),(880,8389091381),(881,10537312390),(891,70126220505421030774784055),(903,9187491959239500570760),(906,9298271529816292950212),(912,4058752127206894788649),(922,119989097514885949906165778),(926,1153061708313116862),(934,1148541613930717359),(944,9482761497898582278336),(947,13826097309),(948,1121500773102297223),(949,213858904293420),(950,222652312633348),(951,224851335888900),(954,1108009217821393103),(955,3252489),(956,846777897163571333),(957,562985691710226461),(958,3837386693622905561120),(960,3350799),(962,3252501),(963,127008492937366),(964,16617114677895795567237251366784270357),(965,77380661420849021262217422),(967,14429888645),(968,3318043),(969,6789217054780443140229),(970,3219749),(971,3252517),(975,3252519),(977,544994935452770372),(978,216057927548972),(979,14646976032994075500562),(980,217707194990636),(981,105007051849766),(982,222105241501740),(983,224854020571180),(987,119861197504711),(988,486445941273698372),(991,1783494176277905440),(992,220458121805900),(995,8389140539),(1002,3350847),(1003,9298167931629485654164),(1004,4685972942113311342617),(1005,6789122479188066156560),(1006,3318085),(1009,3252551),(1010,3318087),(1012,222657145061452),(1013,122060220211335),(1014,217709342736460),(1015,1837518131762454546),(1016,127557309087877),(1019,139103656787996),(1020,571992890495336480),(1021,105556404936721),(1022,3318097),(1024,936857587298787463),(1029,139102650990791),(1031,13758783636),(1033,36573806527539157284364295),(1034,819702965299748895),(1038,292764215503224854),(1039,19647332212725034982252566),(1040,1819489987679600669),(1042,1134992872366907445),(1043,18135842856281024290144260),(1044,18135842856281025699545094),(1045,55617266225352479594782781),(1048,4685909879623765975069),(1059,1121498015665127448),(1084,4686035998006323879967),(1094,562985691106394148),(1095,423386197420032007),(1103,9408979025202230313134),(1104,562985690569449504),(1106,1013408880728711233),(1139,136904298733737),(1150,292766964819165215),(1151,292766964819157021),(1152,69827377741886),(1155,10268852361),(1158,869294245831483545),(1160,572025878662799391),(1161,69827377872990),(1164,391835709717291015),(1165,1153061708313116883),(1167,572008833413799958),(1171,34088551882774),(1172,391847256133115935),(1173,140202162249881),(1174,8523849788),(1176,87421443301508),(1177,123709488226454),(1183,1157565308677881920),(1184,13154820243),(1186,140204713124072),(1187,9408668240539762811030),(1190,1062975421309026473),(1192,127008962699430),(1193,127008023134358),(1194,572017632124526614),(1195,118210855846020),(1197,122060220391559),(1198,572025878461554743),(1199,140754199945385),(1200,55616233081574212350754844),(1201,725165861937610782),(1203,84122639171612),(1204,136903627776207),(1207,1153060608666992819),(1209,10268876852),(1210,3320765255823988736044),(1211,140754200223928),(1213,140754199961781),(1215,103366442524819),(1216,257507245719818253582884552710),(1217,9408654724793481027741),(1220,68915560935102387431063700),(1221,436896996973273119),(1223,5866771764703707332743),(1224,14631420061),(1225,1687709),(1226,127557107761288),(1227,4685909879624235933725),(1228,1108003719927292039),(1230,14094114949),(1232,69825498669118),(1233,950360688727212182),(1234,140204444229816),(1238,118207768879236),(1239,127008694296791),(1240,7932928714644005372054),(1242,100615582834820),(1243,68727664451613),(1244,12147925126),(1245,53332152672285),(1247,88859811125191751070040070),(1248,135254830145686),(1249,84122639843460),(1250,10268876934),(1251,720660063086346385),(1253,1044949475913965701),(1254,571992890495352870),(1255,828750302903738501),(1259,711652310518341665),(1260,4095636601008770613294),(1261,743151116342337574),(1262,463906499438460975),(1263,1121531562716225717),(1266,563005482785480745),(1268,139100905971886),(1269,31133160660864922755940356),(1270,436884902009708561),(1272,32989040255012),(1273,572010484829143110),(1274,1139538264443338957),(1275,34088551882790),(1277,3837377660034230853670),(1279,571992890495377446),(1280,2068961776641626276041733942878212),(1283,4685909891719534927897),(1288,218254266122244),(1292,68727664648261),(1293,4685909891719199383577),(1294,846777897297813668),(1297,9335097462319295946960),(1300,141304358969468),(1301,828750303037956231),(1302,828761849185280148),(1307,69825297104947),(1308,8560320673483221794948),(1310,139101106339868),(1311,247720521641435143),(1313,81915763957782),(1314,1108005919286091926),(1315,38387896237737305700835372),(1317,30240126844950),(1318,8322490455),(1319,1040455223410835663),(1321,68723503702036),(1322,98410317651988),(1323,59927746158624),(1324,7084252354570109820981),(1326,1126035161940942995),(1328,100615985537171),(1329,67626274054214),(1330,1121531562716209305),(1331,136901614051380),(1332,623979815286658158755778363540),(1333,562985691106377760),(1335,14430011540),(1336,562985690770677785),(1337,572025877991792671),(1338,562979092895604761),(1344,9076766449452570189865),(1346,963857191877664901),(1348,562985691240636452),(1351,118209782145156),(1353,9408965514403012599967),(1354,311980234963780165804189007894),(1358,38387490413869084560539692),(1360,7084369465202650300469),(1361,15369691284),(1362,32989040254996),(1364,6789217068524942598277),(1365,572025877991710751),(1366,62870046294216368882516103),(1368,4686035980413466574877),(1374,1843324),(1376,9408708773487305965734),(1379,115461875736729),(1380,1022418282630906004),(1381,118210654806169),(1382,125352446599209),(1384,292768063391260689),(1385,1135012671898640540),(1386,138553499181212),(1387,136904567292102),(1388,1135044011872788705),(1389,544996034964398118),(1392,79169199677481),(1393,544992186539229222),(1394,8781650092015765151889),(1397,314470321470447071964445335577),(1399,69827377504285),(1400,828761848245551251),(1401,9445881518900173586611),(1403,69827377872958),(1405,9297978754048064987190),(1406,77380661402821421431185430),(1407,1148518522441425049),(1409,572025875844210733),(1410,571992890830749727),(1412,572025878663061566),(1413,571992890360979485),(1414,2109620692289712716710386317246500),(1415,824242854582960260),(1419,54407417829795001482338333),(1421,292764215905869853),(1422,572024230267854903),(1423,563017030878896181),(1425,572010482681241625),(1428,968361341327933585),(1429,292760367212527647),(1430,1787959290313760772),(1431,1843406),(1432,4685968426419525967894),(1434,1823973793681547270),(1435,1108003719927292061),(1438,968373436358566035),(1440,108864805601361),(1442,436884902009765913),(1443,34088551653395),(1444,4686035980413802225696),(1446,572024229395554366),(1447,1040449725516660871),(1448,69825498669088),(1449,140204444491960),(1450,8389353532),(1451,968375087236694163),(1453,391851654649405465),(1455,69825498177561),(1456,37478951172067865758367772),(1458,828761847977156741),(1459,74355727132375417971966087),(1461,2576175533086661015109635490103326),(1462,3837386691973973729321),(1463,139103120842902),(1464,572017632325591071),(1465,936862535100989575),(1466,1004420928229703839),(1467,122609976574111),(1469,69822679752751),(1471,7674638256169058181253),(1473,828750302903738504),(1476,53332622712863),(1477,14966071328),(1478,279253416822431769),(1479,3984965149814423953453),(1480,51682885427219),(1482,38083524784860919274766366),(1485,127008023027895),(1487,6789217058628868120709),(1490,8389091357),(1491,9408965508355497582782),(1492,69827176046639),(1493,9298280511169976664088),(1495,136904298733751),(1496,77077802650515278864507046),(1497,140202699579422),(1498,9445881518899636953303),(1500,2072604),(1501,1751935993403244575),(1502,1108009767845380243),(1504,2361444477154332344336),(1505,572024229395554336),(1507,136905708314808),(1508,1918587497101152796676),(1510,139654956302364),(1512,9445881522747390484639),(1513,122060220588185),(1515,562985691508899871),(1516,468396903785209861),(1517,828750302635262087),(1518,3837377657284981891077),(1519,140202162446495),(1524,999917325447741572),(1526,12684615805),(1528,824246153117843588),(1529,100615985488004),(1530,135254360244374),(1533,562980193548083220),(1534,9408965514402811355326),(1536,53332421566496),(1537,391858252256043033),(1539,7268863942938726662278),(1540,2029380564179484909574),(1541,436878302859436054),(1542,436884899660742676),(1543,725163654659670032),(1544,1148545463832297679),(1545,614076294640315697284754096276),(1548,1153058410314768537),(1549,15369650324),(1550,1153058410314539060),(1553,1843409),(1554,1108003719927685270),(1555,716156463458975889),(1560,3837138962656239230993),(1561,9408969982265693298838),(1562,1108007568553951367),(1563,436884901674221599),(1566,4686035998007800373303),(1568,4665444488107986224187216522969223),(1569,292763116192899092),(1571,9482495732737499103368),(1572,1044953324808372359),(1573,118211392823431),(1575,4686036001857030864941),(1576,1044962120297414791),(1578,15503909014),(1579,15369142419),(1580,571992890830938160),(1581,571992890495377430),(1583,127008022667411),(1586,6165973851538228195355205413535749),(1587,1044962121103302792),(1588,436884902144081949),(1589,7933032305682778628231),(1590,53332152680479),(1591,17114521807),(1592,9076622340864584368191),(1595,15369183379),(1596,139101174472756),(1598,9408708772936409096342),(1599,454896551404675113),(1602,563017030140936269),(1604,562985691710398496),(1605,114362498031749),(1606,423386197419933718),(1607,4464575992129365925929),(1608,63777921358654241313570964),(1609,8523251547150365376678),(1610,5030513005693466192156705556693137),(1611,38386715538020300621275180),(1613,727940178971584252433408524294),(1614,711647912471830561),(1615,99516138307731),(1616,15101280465),(1620,69827377405981),(1621,68727664451629),(1623,68723033915437),(1624,391858251249369095),(1625,3209981195944173215769),(1626,2068961777548874065597864459100166),(1627,572004985794191385),(1629,562985691710218269),(1630,184665178586120209),(1631,10268876828),(1633,1153058408234393753),(1635,572025879535558743),(1640,53332152672281),(1646,572010484829003801),(1650,463926290647785513),(1652,47833453633555),(1653,33539064520742),(1654,463901001746030614),(1657,47832447107091),(1658,8301904129062719357064),(1659,101167217844357),(1664,1144031963700273247),(1668,38386900045993434027507756),(1669,391848903789715464),(1672,30829305680793252013326340),(1673,8486529194685113376822),(1675,1144037465621381278),(1676,628947897160025245293376422038),(1677,16711606441),(1680,247606143699950350403966746630),(1681,14905261975772418277405),(1682,53332622712861),(1685,122060220588179),(1686,454892702778335252),(1687,112713231007880),(1691,869294244623491205),(1693,1031427681043259561),(1698,9408965508355497320620),(1701,391847256133115929),(1703,828750302635253896),(1704,463904850171043881),(1708,4464575966839121977352),(1710,8301904129062719258757),(1712,828750302635163781),(1713,8523849836),(1714,3800421130838347161625),(1716,828750302635278483),(1717,968375085223272584),(1719,572008833883758630),(1720,38387232159450402621153321),(1724,436884902143983641),(1728,69825498636368),(1731,2089231806845364757556692634509333),(1732,17531453733450004876681220),(1734,68723436593188),(1737,423386198426705951),(1739,4612122903329531928601),(1740,391843405828792327),(1741,30829748429675369062522886),(1742,1819524072808636460),(1744,554003234286264358),(1745,240189082819664412155060797484),(1749,63475357754257671850197139),(1750,436884902143926289),(1753,391848903789715476),(1754,140754200043703),(1755,906210194384828244073138995238),(1756,563017030409134125),(1758,55617340012335922936791142),(1759,3726535066004918345748),(1761,9408708772937214402710),(1763,106115691372716),(1765,468400752277233669),(1770,9408695262138332397718),(1773,1783461190794838047),(1775,7121289988698641997972),(1779,14905541203348301398060),(1782,1819489987813892140),(1793,67623992074276),(1794,9371594577066536214561),(1796,68723503702052),(1797,468430992873914404),(1798,631424986385772028161695146137),(1802,391842306719981593),(1805,633902378359595182179548192902),(1806,454899300049502253),(1812,1013432526336262303),(1813,572024227247915055),(1815,8301863596116719902868),(1822,9408965512752537133215),(1824,140204444549345),(1825,136901546721376),(1826,8560325195776425787526),(1828,1112516666678870180),(1839,9445881522749001294014),(1840,436871705521209361),(1841,436871705521192977),(1843,140754200477925),(1849,1071984270166843558),(1853,140754198904856),(1855,436900846203306001),(1861,69825498636320),(1863,292749920375586836),(1871,9371981942711529709673),(1873,126459139006569),(1876,391830761445163027),(1877,6567757048903082606739),(1880,2072782)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2728043 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2bc2007c00f11e9 0x2302017c3a70206 0xde473800f114a 0x264143832f056d) (w 0xbc26a8ad305ba 0x26e40068569180e 0x401b83a719ee 0x1c2468d88e70cf2)) (q (w 0x14bc26285410b4e 0xbe2d1859b09e6 0x228c01bc4cf1181 0x3c017861112be) (w 0x2fb44bf402f91ce 0x3401b88a3074e 0x19e427187f100de 0x15844e5800c806f))) (q (q (w 0xdc262802f0ab2 0x168c2cd84f30a82 0x2af433c800f11ce 0xbe214862a801f) (w 0x299472280071471 0x42b486b9120e 0xde63b84ad0ce6 0x228a04cc4af1c89)) (q (w 0x15543ba40b9881a 0x175c27840bb8d9e 0x1fb205ec0010d96 0x32c45088d210cfe) (w 0x1aa437980eb01e6 0x32bc3888aa50e26 0x298a060c33707ea 0xfd406087110a22)))) (q (q (q (w 0x3763bc88a281b3 0x1eb2070c6bf0ad1 0x11144934123966a 0x5962608270827f) (w 0x2daa04dc09b0af9 0x31aa0cdc901192e 0x26bc0ca41a98982 0x6b62e28b88832b)) (q (w 0x2cc20d9cb491b39 0x45445141b78866 0x7263a48c18822b 0x228a058c4a10161) (w 0x1aac1ab41cd868e 0x17aa0e7c3e70b12 0xe8445141d188da 0x7b4077848683bf))) (q (q (w 0x2c7c1648e0283f3 0x80e1f28a5708fa 0x228a105c14d18a9 0x9044514217882e) (w 0x8ae1af88a2844b 0x228a120c3631145 0xe44451424f86c2 0x9c620588a284df)) (q (w 0x228a13bc3651145 0xd4408c427d86ce 0x40e08188a28233 0x228a085c10b1145) (w 0xe944514117822e 0x91612288a284ff 0x228a143c38d1145 0xd0c4514291871e))))) (q (q (q (q (w 0xa761a288a28537 0x228a123c2471145 0x93445142498492 0xa8e1a883b2849b) (w 0xed2152c351076d 0xd4412942a786a2 0x9561a8825484a7 0x228a154c3510841)) (q (w 0x287445142bf8832 0xb5657f88a285a3 0x228a16ccac71145 0x28b445142db9596) (w 0xb7e53488a285bb 0x228a170c9e91145 0x2b2445142e79552 0xbf659e88a285d3))) (q (q (w 0x228a183c3bf1145 0x1da445143099372 0xc365b288a28617 0x228a187ccc31145) (w 0x327c45143199312 0xc9e3c788a28643 0x228a196cb9f1145 0xc14451432f9a6e)) (q (w 0xcce1a8841e860b 0x228a1a1c90d1145 0x34ec45143459306 0x41e08388a2868f) (w 0x228a1a6c49d1145 0xf44451434f9056 0xd7e4bd88a286a7 0x304a1b0cddf1145)))) (q (q (q (w 0x43c451436386a2 0xd964a088a2821f 0x228a1b3c97f1145 0xb044514379879e) (w 0x9ee13d88a28583 0x228a171c2e31145 0xd4458b437b8cba 0xe1e4d888a28707)) (q (w 0x228a1c5c3510915 0x3244451438d93be 0xd461a88c94871f 0x228a0dac1b51145) (w 0x28c45143918f26 0x7260e488a28147 0x4ec21d84410f59 0x16002876d0f1a))) (q (q (w 0x3042dd80d90bf9 0x1c2429488f08183 0x3206cc5a3157a 0x12bc26d80e300aa) (w 0x3842968535033e 0x1cf435f86c10e06 0x1d34242828117fa 0x1b94374800f0002)) (q (w 0x169c2a086130d96 0x168c05e84f30bc2 0xa7436440558e92 0x1a84620413b8e06) (w 0xc8400680a90142 0x134c26d813b033e 0x169c11184af0ac2 0x2a62f085410c26)))))) (q (q (q (q (q (w 0x246c2968c8b019d 0x2a42b48365019f 0x58c02a82a30446 0x1b94374800f0002) (w 0x150430980bb0d96 0x2f427985e10b4e 0x30c202ac7490b46 0x22c441e87fb04be)) (q (w 0x83c106889711d2 0x3c000861b00aa 0x184c36586e50cbe 0x2f427985e10a82) (w 0x29a02ac5a30e92 0x12bc350809304a6 0x2a4c23680e10e7a 0x1b2c00782230662))) (q (q (w 0x17842d385410c26 0x2ebc2d180bd09e6 0x23a2049c74906be 0x128c44b88e1083a) (w 0x15a42ac80ce814f 0xd7c1548093014e 0x15042d38055175e 0x3c05e84f30bc2)) (q (w 0x1a2c47880010e92 0x1c2442a85a301b2 0x1b0c60d400f957a 0x1394023830904f6) (w 0x5a202ac36509ba 0x2cd4754409387ba 0x36743d489191422 0xef421b81a7085a)))) (q (q (q (w 0x2fd2053c1f518d2 0x8b470540a99002 0x230205ec4a3036a 0xf5c05e8c5b0166) (w 0x23cc47086f10e22 0x23c44588ea311ea 0x2a8c2b4885511d2 0x293c08d80d50286)) (q (w 0x13cc05d8c6f1266 0x166c2d285550102 0x1fac06b40818b46 0x65a059c56709be) (w 0x31bc45888f5036e 0x34024804b0d22 0x1b740598569095e 0x24cc2ed87750236))) (q (q (w 0x15542798ca10f6e 0x12604085a30b36 0x12e1b786af16d9 0x25a040c2cd171d) (w 0x86c138850d0582 0xd8401882e90426 0x93419780790962 0xfd4704409783be)) (q (w 0x23442ef88b48167 0x90205dc8db1112 0x4cc1b940bd8d76 0x14f400b40cf84ba) (w 0x234200bc31f013a 0x2761f483e702c2 0x27fa06ac3e90e21 0x1b1c60d40d784be))))) (q (q (q (q (w 0x22e40ef8973049e 0x14469787d681b3 0x34483818b19ea 0x31e42568c77012e) (w 0x25cc0ef80d90172 0xbe44fb40979172 0x73475540b985ea 0x4ee38d868e81b3)) (q (w 0xa9a0b0c1091835 0x63a0b1c18b188e 0x2423081c7054e 0xb94018400982c6) (w 0x220b1c24b0c6a 0x2670d87411a8a 0x18d41168e0911e5 0x5a646780150d1e))) (q (q (w 0x236a04ec09d1171 0x6d61f488250b4e 0x23142d380b310c9 0x18d411681b51176) (w 0x27400a89f30d1e 0x153447888f502d2 0x58c00484ed096e 0x14ac4e2800d0d86)) (q (w 0x19cc335852d098a 0x120c25684df09ca 0x1afc2aa8c77120e 0x9da004c02b0d72) (w 0x24126834d0276 0x13144e2800d02c6 0x137c36186c709da 0x262568c77120e)))) (q (q (q (w 0x217c30085bb0361 0x27644988950196 0xfbc2dd8b550fd1 0x236443786011a46) (w 0x230404e88cf1162 0x62c47981d503be 0x168c2d685ab030e 0x120c35c82e312e6)) (q (w 0x14c2ab84f309ea 0x155400484d100a2 0x12b426f84e50cd6 0x11e204ecc77120e) (w 0x20941538389084e 0x62c0ea819708e6 0x158c2d685ab030e 0x14c33986c70d72))) (q (q (w 0x19ac2aa84d100a2 0x241c25684df09ca 0x155c00484f3013a 0x16c2004c48318ee) (w 0x19cc47840538a02 0x32e29184f2813b 0x8b470483e9032d 0x58c347863511e6)) (q (w 0x12b43618563120e 0x4ee0048c770a02 0x65c44b83e913d9 0x20bc2df85fc82c7) (w 0x23cc46c8163106e 0x150c09d800d131e 0x158c280805309e6 0x328429c89070aaa))))))) (q (q (q (q (q (q (w 0x4ee63b85570012 0x21bc0b1c3f514a5 0x32a0d8c8f302d3 0x19dc4a684e10a06) (w 0x241c2ab86c3095a 0x32a0dac00918ee 0x32e36184e113ea 0x19cc2aa845d11e1)) (q (w 0x241c256813b0196 0x6d463b85570012 0x360470288c68197 0x14c1a188d90c0e) (w 0x4ee4678539002a 0x37c4498dad106d 0x71e239875f002a 0x5402983430ebd))) (q (q (w 0x1d0421381c7012e 0x1494478813b0e6e 0xdc27985270a86 0x6d406589730a02) (w 0x155c2aa80091942 0x2635c86bf0d8e 0x14042a5845d15a9 0x219c0b188d0806f)) (q (w 0x131475881b0812f 0x13ca01bc03709be 0x166c2d18ca116e6 0x31dc006806d095a) (w 0x2dca065c009133a 0x58c42e413b8a86 0x81430085bf1112 0x1340dd41b183aa)))) (q (q (q (w 0x51404f41b589be 0x164c2df81691112 0x14e402985fd0b1a 0x25c46c81b1036a) (w 0x39401b813b1d62 0x19ac628403780da 0x3ac42c68052812f 0x13240d4857d09be)) (q (w 0xb6401b806d029a 0x31dc00680cb1836 0x12b40048161133a 0x23dc65488f8806f) (w 0x27e73384f110e2 0x516438816311ed 0x72c0a28699032d 0x27a0a2c0e50306))) (q (q (w 0x5145e386a70ebe 0x13cc38a858d0b26 0x1440268eb10a96 0x306c16c84d70a46) (w 0x34065806d012e 0x12b40b0899d18ee 0x1360048501006e 0x1b4026809d09c1)) (q (w 0x267463b800d006e 0x1392026c4ad0012 0x1b401b804d013a 0x26742568c77001a) (w 0x169406f40098012 0x17cc35b82ba806f 0x1460f78cb2809b 0x4ea04bc10118ad))))) (q (q (q (q (w 0x40c006409d80d2 0x255204fcaa3064e 0x9bc1a940df8b7a 0x2fe2de80be8203) (w 0x111a09dc1b308f1 0x153c3ea8571025a 0x9da0a2c9d90b8e 0x171421f41618492)) (q (w 0x60e368838c82d3 0x27c201fc03f04cd 0xec49341a98592 0x1aac657403b93ee) (w 0x6ce1d588968363 0x249c3ce842f09ed 0xcdc00180cd137e 0x33621d89288007))) (q (q (w 0x236447981fb14d5 0x146a0dac8c110aa 0x6ee28a86930b9a 0x225a0e3c02314dd) (w 0x2c0c6f341cb868e 0x1840bd41df8886 0x24c5d481c2841f 0x2d443f484eb0276)) (q (w 0x24e37881fd0d2e 0x225a09dc2b9112d 0x1b1c12741c3848e 0x91e62f800c8447) (w 0x62c02382230b01 0x76441c4047829a 0x766150888110d2 0x225a111c2071455)))) (q (q (q (w 0x24456406b80d6 0x92e15a88968493 0x94e21784291b11 0x2d212ec5ab1015) (w 0x1aac51b8b1d0a3a 0x7e4176882684cf 0x5d423e803508f2 0x7e607783e702f6)) (q (w 0xec138c0190925 0x2d4a140c92704f7 0xe444da429d84de 0x22040f0884e8553) (w 0x7ec46c42b593ae 0x7d40f4885c8573 0x7c4038882e8577 0x20b2160c85d001a))) (q (q (w 0x76c0f2800d00e2 0x2f6c0c781410582 0xa444b981d50312 0xb044b98e2e8583) (w 0xb7423142c18522 0x62202cc29b00b2 0x42414882cd83aa 0x63c14882a90582)) (q (w 0xa44160810903aa 0xb0664e84708553 0x52c0a0800d065a 0xaa414881d5028e) (w 0x20e40f8886885b3 0x2f418281070bee 0x42c0c28071004a 0xb64154829103aa)))))) (q (q (q (q (q (w 0x1646d5800c804b 0xa440848185071e 0x1c603f818480b3 0x21a40f888390522) (w 0x75416c802500b2 0x22044b982a908e6 0x7d44b340258552 0xa4416c8025059a)) (q (w 0x21a40848070804b 0x6fc0ed81e90582 0xa4415482d9004a 0xae442a402583aa) (w 0x215407f85a7004a 0x544334025804a 0x155412e857a80b3 0x2f600a88a880e3))) (q (q (w 0x74207fc6dd18e1 0x444f41078dae 0x61610083c88217 0xd3a0e8c6d51769) (w 0x68c1c141db87d2 0x5b61f4816c8553 0x6ea15cc6f11c55 0x185440941bb8972)) (q (w 0xb361d888968583 0xca444b42d98dda 0x90e121889685c7 0x225a112c225112d) (w 0x19e444b42e58646 0xc1633b889685d3 0x225a190c671112d 0xeb444b43238736)))) (q (q (q (w 0xcb61c988968653 0x225a156c2ad112d 0x20c44b407d80fa 0x1de03b88968107) (w 0x225a037c06f112d 0xe6444b4245848a 0xa1e1438896865f 0x225a136c26d112d)) (q (w 0x1ec44b427584ea 0x9ce139889680f7 0x225a13fc27f112d 0xac444b402d805a) (w 0xabe15788968563 0x225a15bc2b7112d 0xa2414242b38566 0xa0e1448282850b))) (q (q (w 0xeea128c28904a1 0xa2433d43318512 0xa8e14482a28687 0x207a144c289054d) (w 0xa9e23d84790596 0x22f21a3c08309c1 0x1b5c47a434d8012 0x5460a8888c869f)) (q (w 0xd4e36b8af30701 0x2e605c82630c89 0x98e14d8291021d 0x1efa057c0af0221) (w 0x8bc41480e91422 0x17d2088c3e91232 0xbd4133422f9752 0x99e1b88375067a))))) (q (q (q (q (w 0x181c2898b550ca9 0x188c28c8144867b 0x10246638a07190a 0x1bc42de8c3d1612) (w 0x36e413341458ba2 0x99e3788433163a 0x3c40bb801306b1 0x5de03d8a8e8027)) (q (w 0x92c64982431b8d 0x7040fc4243865a 0x7060f680ef07ce 0x2b02003c0070131) (w 0x31204cc275065a 0x3572020c0c90082 0x2c3c0c640c580ee 0x1b142b740c99a9e))) (q (q (w 0x46c1bf8385084e 0x59e36d827502ce 0x7e6064806b0019 0x36341ab8019047d) (w 0x1e543d283e10672 0x2b616180ac8673 0x46c0a7813f1155 0xc9c1b2800c827f)) (q (w 0xd2c2cb87b68587 0x15fc0068bf50c36 0x12bc2538a8f1736 0xd7e2aa83410dba) (w 0xb7c56982830701 0xa4414d826316ce 0xd864b9802b0dae 0x1a4435787ab174d)))) (q (q (q (w 0xdbe12f872116da 0x52e0a5827318f9 0x2fd21b8c32108a5 0x1baa1bac4c90086) (w 0xb0a1c1c2e9005a 0x4fc44042c386be 0x88e1118498827f 0x95416283490485)) (q (w 0xadc12582e305ca 0x268a121c32104ea 0xcbc0a7862504ea 0x14142d98d6e8497) (w 0x3584064425584be 0xb8e17486ea858b 0x15541a0809f0585 0xb9619182e28587))) (q (q (w 0xb92013c027038d 0xd2c6e141c78da2 0x36e1f080da8647 0xd262b985170ae1) (w 0xac2191c1410645 0x189a158c38105ae 0x10521afc6810472 0x16c5e043898b7a)) (q (w 0x3ac34689fb052a 0x187c1f883df1812 0x8ec63f82351a5a 0x8b4157405b866e) (w 0xe3618e8d58852b 0x23b442985f910d9 0x22242228d50871f 0xe4647d88ed116a)))))))) (q (q (q (q (q (q (q (w 0x2541ca80c503f1 0x166c7144095843e 0x7e66118612818b 0x1ae03580770019) (w 0xe1a1c9c22505a1 0x576143827302ba 0xafe14382bf0725 0xe1e2188125054d)) (q (w 0x30ca1c9c487023d 0xe562f28e0d028e 0x13ca1c3c1e1070d 0x10406380910142) (w 0x24610483948083 0x5b2050c11b02fd 0x542063c0db0d06 0x376c3418797047e))) (q (q (w 0x3520a8c20317ae 0x3c40a882310dea 0x1ecc18f8697018e 0x2d1423c82ed0672) (w 0x31e1f481fb0406 0x20c19789cf0191 0x19fc0e240c9842a 0x5463d8831e81ab)) (q (w 0x2a2419b8caf0f11 0x12f464d416d83ae 0x2e0a11fc6150582 0x856041827f042a) (w 0xabe1be82d7055d 0x11e401d82cb02a5 0x7a42188c3705d6 0x1ec00641538c9e)))) (q (q (q (w 0xbc3c1407b80de 0xc00c80f50502 0x3a450040038472 0x1afc25b836e805f) (w 0x46c36a857f0afa 0x78c42540f599da 0x85c0b042d7862a 0x8cc5ec82f682c3)) (q (w 0x33b412f812f000a 0x1619b80cf1aa2 0xdb40988689052d 0x4c601588a6819f) (w 0x39fa088c3130221 0x33c0de87e90b76 0xf742178ded0f52 0xc744f68dad0d2e))) (q (q (w 0x672067c1fd1142 0x11e4b98719008e 0x1c20cec2811511 0x1c636a85ab0656) (w 0x50c006810d01c1 0x1b544e08c350f16 0x74427984a70aaa 0x2b4061410d98de)) (q (w 0xd8c156819f0452 0x13242bc8d6b01c6 0xc426f84e512ae 0x8b4407850b00a6) (w 0x1b7c55289f101ca 0x129c16d80830aaa 0x4342d683d30b5a 0x13cc25382db1162))))) (q (q (q (q (w 0x31bc038875f03a2 0x3032018c6df1256 0x7ec19b89dd0726 0x30e0ce81d6815b) (w 0x1e2c08d8a4301c1 0x13cc25386d51382 0x137a071cc6f03a2 0x14c4ab800d00de)) (q (w 0x129c19383651326 0xe1c5d9410d89e6 0x38e0fd88b101c6 0x22ac09383c110d1) (w 0x1c43af885501c6 0x74408688c10dbe 0xc463780710ebe 0x58c42140318dbe))) (q (q (w 0xc040ec817510b2 0xa4072822700a6 0x2a3c0708993004e 0x27045e9878b0236) (w 0x15541a08bdf0daa 0x1d7c0e884f3094e 0xa663786df00e2 0x196c2c08d6b12ad)) (q (w 0x1554197814f0106 0x38c15a860081c7 0x58c16b860082c7 0x16cc36a80e30e3e) (w 0x1d7c0e8810d0052 0x1c45ef8c6f0dbe 0x3492014c8d90062 0x21a2018c3ef067a)))) (q (q (q (w 0xf64056410d8552 0x2b60fd82ff154a 0x21620b1c05d10c5 0xa20cec8731816) (w 0xa627380490056 0x1eda018c1f50061 0x23fa0cfc5a10b5a 0x23144448873104a)) (q (w 0xaec47e41d1916a 0x2194431885d07d2 0x22bc47f8884842f 0x11e421387110d46) (w 0x5fa113c3f50576 0x3cc0758caf174a 0x229c45f8337154a 0x5fe10b83f5044e))) (q (q (w 0x22ac45d810d1101 0x2122086c1d102fe 0x2ef4043416382c6 0x6760ce88da82ff) (w 0x1c40cf802b0219 0x12dc08d82851502 0x24ac2e9857f186a 0x43601485550daa)) (q (w 0x6740b180f5071d 0x46c142819f1502 0x1c44e08c350af6 0xa42aa86d5021a) (w 0x1c4479402989ce 0x67c08e885481eb 0x2f4c2aa86d50af6 0x23ca014c0f50052)))))) (q (q (q (q (q (w 0x155436a857b04ba 0x73430d817e81eb 0x255c04f819f0612 0x139c1938c350af6) (w 0x3d438485550daa 0x113a014c0490052 0x231207ac55512e6 0x4360f481dd147a)) (q (w 0x5420b1c5ab10b1 0x38c0e841519776 0x1b540b185ad0b56 0x17b42f384f30be2) (w 0x179c4c841638052 0x22c20bfc0290bda 0x1b5407182170552 0x215446080290be2))) (q (q (w 0x17c4443816302fe 0x189a0b1c02b0052 0x11f421a842b0d0a 0x1894476861508f2) (w 0x2094333823503a2 0x24462862111ca 0x155438f85ad0b56 0x179c27984f50be2)) (q (w 0x29620bfc0290bda 0x1a0c0e2419d87d2 0x11f421a842b062e 0x17c40d0888308f2) (w 0x16b40ce800909ea 0xa42f685e709e6 0x8d4059419f82fe 0x16b40cf834d10ca)))) (q (q (q (w 0xa42f685e709e6 0xac0b1885502fe 0x61c04689c28167 0x137c26485790602) (w 0x16b4150807f0a8e 0x179c27985f1094e 0x2360ea80290bda 0x21140ee89931085)) (q (w 0x17b42f880b3011a 0x14c054408d8052 0xd9408a830912ae 0xc9c2d584a7089e) (w 0x17742aa86d5011a 0xa42f685e709e6 0x2365c5802880a7 0x129c263850109b9))) (q (q (w 0x78c2d6885c8153 0x179c27985f103de 0xa4029808d0bda 0xa601485dd11b2) (w 0x14e0b78093045d 0x23619a80ff146d 0xb92049c275128d 0xbbc05a40b38dba)) (q (w 0x58e16682e281ff 0x214a0bfcbab05c5 0x271a0cfc86d0212 0x12446c41c58422) (w 0x58e367816283a3 0x1ea20eec2e90dd9 0x2cda0f7c3e107e6 0x13ca10bc5550dba))))) (q (q (q (q (w 0x183c2724227948a 0x24cc2ea84f2845f 0x65626381948467 0x161a12ec0fd00d5) (w 0x3ce19b80eb01e6 0x4be099812f1421 0x32099c43915a1 0x177c44142819896)) (q (w 0x8f6219823c850b 0x221a14bc3e7132d 0x2da150c86f1062 0x3ac451187b70a4a) (w 0x23ca154c5ab0b3e 0x23d40cb84cf02e6 0x2cc458417390aa 0x772059c8f102e6))) (q (q (w 0x73a0b9c3290e96 0x23cc1e0886f01de 0x25140b988c110aa 0x2ce47882e90166) (w 0x264c371896906d5 0x23141cb88b482e7 0x2a8c3398172839f 0x35444744173895a)) (q (w 0x77600088f50866 0x399c33982a90eb5 0xaa623985fb0d9e 0xa8606885af0541) (w 0x29d4443821710dd 0x8d415088f310f2 0x22c442a82a911c2 0x65c47880b303ba)))) (q (q (q (w 0x23ca0eec1d111ea 0x5cc072882514a6 0x1b3c73387431546 0x27944704173832e) (w 0x1c447983e90543 0x2cc0ee819702e6 0x5ce00480b391e2 0x8f429f8bb911e5)) (q (w 0x21ba0eec235066e 0x64c0ff8ae10bfe 0x20f20c9c39d014a 0x20c443782110266) (w 0xe740528193110e 0x58c0cb81dd1162 0x2cc47a88e103a2 0x23ca052c17311e2))) (q (q (w 0x58c0cb80710342 0x2cc0b980a511c2 0xa1446a407191e2 0x2ce43c887a814b) (w 0x4ce196807b0485 0x1db204cc0990696 0x19c24c405f80be 0x58e25781ae80cf)) (q (w 0xb120b9c69d1ce5 0xcbc1048e2f04ba 0x5060a0806a8327 0xcbc0a380930121) (w 0x24e0f88ab08123 0x6be1aa858b06b1 0x19e03e82cd00cd 0x22c20eec071119d))))))) (q (q (q (q (q (q (w 0x7c60cb88f5052e 0x22c211ec1f5032d 0x5fa121c16b0716 0x5fe36582e9128a) (w 0x399c32f822111c1 0x1b2c4798a29128a 0x90c45888f102fe 0x5fe0ee81f1047a)) (q (w 0x23d20f8c1c711e1 0x65c1f381f1014e 0x214c00488de814f 0x185c4f6883c83e3) (w 0x2154418839d110e 0x71c0cb83e711ea 0x2692053c8f1014e 0x44a0e7c8c5039e))) (q (q (w 0x2f440858e5f0666 0x385443e810b88da 0x73c49f86d11b6a 0x44e05388f106d2) (w 0x28a470a810b110d 0x44c23986d111e6 0x39ea085c8f1014e 0x23c4053810b1452)) (q (w 0x29e0ee817f06d2 0x22c2085c2e905b1 0xb34375405180a2 0x23c436582e910aa) (w 0x24470411380a2 0x23a4458885519ca 0x29c02780510226 0x13e478800103ba)))) (q (q (q (w 0xddc47089e5038d 0xfd4478805d10aa 0x2364437804f014e 0x230407c8854809f) (w 0x87403e82c480a3 0x11452a838480fb 0x51c71780e5138a 0x390c53988870e1e)) (q (w 0xe7436883e70bf6 0x29e55e804e808b 0x215207ccad91ccd 0x20f40ea81ed00ce) (w 0x2c6c0498ab1110e 0x13c4588e4111ea 0x23c41748197014e 0x1baa033c8f1038e))) (q (q (w 0x19cc0658ad90546 0x238412f82188127 0x24c47488cf1162 0x13c478800100e2) (w 0x11cc05383f50e12 0x462049c067032e 0x13cc29780230c96 0x168c56b84e50a52)) (q (w 0x3e465086090c22 0x8e339859b095a 0x8c065cdbf11c1 0x1c2447a8a73110e) (w 0x32a011c85501de 0x3bc011874901f2 0x233c384804510aa 0x29c0cb80670126))))) (q (q (q (q (w 0x21bc02788f100e2 0x167c04e84f28047 0x181c29c836a808b 0x13e25685290dc6) (w 0x23ca033c1c71161 0x27aa049c0230b5e 0x4b45038013037a 0x4e2de844d066e)) (q (w 0x138472284c51325 0x4256809700f6 0x38744ba409785d2 0x13cc28780d5066e) (w 0x7ac21785a10b5a 0x23840fd8d4b1802 0x71c04b81971162 0x23c403888cf11b2))) (q (q (w 0x13a038c0930046 0x8c15086730b5a 0x24c1f488f10e12 0x1c446c819703f6) (w 0x42c3b082e2809f 0x2447089e5059a 0x14442a847307d2 0x24c38488f1009e)) (q (w 0x3232011c0230b4e 0x13e2de80df15d6 0x21ca028c03b1b35 0xfc322405980b2) (w 0x9b41c0403f8c86 0x22a401488b680e3 0x23bc01488cc8127 0x23ec01488d0812f)))) (q (q (q (w 0x21fc014888a813b 0x231c01488b8814f 0x232401488dc8197 0x3be19b8d8681bf) (w 0x3e619b89dd023d 0xbda05ec0bd1169 0x3162085caa5059e 0x27c2089c3e50352)) (q (w 0x316c57781d704f6 0x5ea08cc3e90866 0x4ca01ac175006a 0x1444ff411f96ae) (w 0x78459540518866 0x51e01488f48267 0x2a4279417f919e 0x2a627385ef0bd2))) (q (q (w 0x65c0fd8b8b09cd 0x6a646781d111d2 0x69619086190349 0x136608869d0099) (w 0x6a60118a4d0351 0x5de62a817706e1 0x21720a3c1470045 0x71e43180d116be)) (q (w 0x44c23c83d901f1 0xbfc5e6843318b6 0x8c01481fb024e 0x18540b8823e81f3) (w 0x3e42d781c6824f 0x3e60d481970382 0xa407c81c11799 0x8a07cc1970046)))))) (q (q (q (q (q (w 0x3ba07cc0f908ba 0xcdc4ee83e507b2 0xb2421480ee8353 0x6a423e847913e2) (w 0xcdc4ee81fb015a 0x326c34984bc815b 0x1e743d687e5007e 0x3e40e840ef8f4a)) (q (w 0xd4090805e81f3 0x117201ac17502f6 0x17e479802301f2 0x1a5412d8da10e49) (w 0x7e42d180c481f3 0x1020d4c759018b 0x1065bf800d00d2 0x2ba034c3210151))) (q (q (w 0x133c0cb40a981b6 0xa443340af80be 0x1a446740db90ea 0x8c05780a7012e) (w 0x5d4017817880d3 0x49409e8b8d05fe 0xbe19b806903c6 0xcb413a8951023d)) (q (w 0x234c0d2809880d3 0x32c017809300d2 0x17405780db012e 0x5e2017c02300be) (w 0x15c6cb82ff04a6 0x8b418882c90276 0xda454482a5168a 0xfa423980230dbe)))) (q (q (q (w 0x233a034c1fb00be 0xbc034809302ee 0x2bc01180970642 0x10a4074812a805f) (w 0x365c1f481f705fe 0xaca034c1fb0406 0x22dc13a8a6100f6 0x1ee19088751116)) (q (w 0x1d9a04bc11d00bd 0x25c2d68887009a 0x8b4474832100f6 0xc4403482311b1a) (w 0x80c21382ed19a2 0xfa40fd8d97168a 0x174057802f032e 0x1984093402f80be))) (q (q (w 0x1e943f2879d018e 0xbb426786e10f5a 0x365c5a28203015a 0x17c0cb83e903f6) (w 0x24b2026c023005e 0x2a40788a1103de 0x11344808c850026 0x10242de84cf19a2)) (q (w 0x32aa009c6f10712 0x1b84118405d8362 0x80c66880ad05da 0xfa40fd8d97168a) (w 0xbc0268013032e 0x19fc3dc401380be 0x70414c402f9432 0x4c0cb88d9009b))))) (q (q (q (q (w 0x1a602488ce8027 0x1ee01180af02fd 0x65a04bc17f0045 0xc5c088404d809a) (w 0x11cc46c81b503f6 0x1ec009805f0e12 0x102009c197009a 0x4bc3d440418942)) (q (w 0x17bc625809a809b 0x167c75884af0f6e 0xaf202fc5550ad2 0x4c42a407b84ea) (w 0x26612588ce8027 0x4a04dc1d1119d 0x3cc62140a98012 0xcdc009816b1616))) (q (q (w 0x4fa056c4330076 0x221a057c0130292 0x23cc0c980c794e6 0x26c46c80151162) (w 0x2302074c0230026 0x4c46c88b1012a 0x11cc0d440e981d2 0x824011871f0dbe)) (q (w 0x2aac44381970026 0x26c46c801511e6 0xa52074c02301d2 0xcd41a5835500d6) (w 0x11e418884270702 0x221c41e81e508fa 0xcbc13a809100fa 0x23cc45886d307d2)))) (q (q (q (w 0xbea035c01311ea 0x54048c8f307d2 0x12bc11740f18046 0x24c4078818681e7) (w 0x236410480c501e6 0xc8400980830136 0x1ac1b48815110e 0x26c46c80e9002a)) (q (w 0x87c212406b8046 0x1ae03581968137 0x4c0c4825d0319 0x4245fd8864818b) (w 0x23a2074c01301ca 0x264454406b80d6 0x12bc12340998026 0xc84263820b068e))) (q (q (w 0xd4204cc0130132 0x2092078c833040a 0xc440b9847d1326 0xb1415b81d511ea) (w 0x54458832f04ea 0x4c04180230132 0x133c05e40f38642 0x15ac19080f300f6)) (q (w 0x8c31b806b0132 0x5ac060816c80f7 0x3040eb80030026 0x1ac009816b1512) (w 0x2660a9806a8007 0x5ac1aa827106ad 0x16bc02c40bd8026 0x16cc3c388d10046))))))))) (q (q (q (q (q (q (q (q (w 0xf6402882f50e56 0x44c4e6803b017a 0x1ac493811b052e 0x1ec21983370c6e) (w 0xc4794051899e 0x25c00a807b0c6e 0x1bdc02880598046 0x1ec19080590866)) (q (w 0x79a028c63700d6 0x2f202cc7850f3e 0x6aa03dc337026e 0x64009816b111e) (w 0x3ce19b835706aa 0xbc407985bf0895 0x1f3c03d89271496 0xd541ab801900b2))) (q (q (w 0x30419b801302d6 0x32d4525405980d6 0x16fc44781351252 0xd8a03dc06b066e) (w 0x1ec54a89630236 0xda436f886501d2 0x1ac0608013066e 0x8c02c83e107e6)) (q (w 0x2a5408d89608223 0x1ee19b801300f6 0x1ea08ec2131705 0xfcc1f081110366) (w 0x20c03580c100b2 0x16600a88f30026 0x14601580511181 0x89a03dc2070445)))) (q (q (q (w 0x1fa2088c14902ca 0x37b42dd85b501aa 0x38741f480c301e6 0xcdc009816b02da) (w 0x16fc6c940c38182 0x23b400188be81ab 0x1b845ca400380a2 0x258c1b1811b124e)) (q (w 0x4c01183690dbe 0x1aa4642411f81d2 0x15c40de84b909d6 0x16fc09a80d50f5e) (w 0x2e41af811f019a 0x5641a688650c2a 0x30c01180130012 0x5400180510182))) (q (q (w 0x1f1c05040b98046 0x1b7c0ea836300ba 0x2a9407583690026 0xffa02ec3e90046) (w 0x17423e8c890592 0x27c400c829901d6 0xfa419b8091154a 0x8c00a80031182)) (q (w 0x5447980b911b2 0x16401140198046 0x1aa4642897480b3 0x6f421d84b906be) (w 0x24a406a84410ae2 0x198430a85bf026a 0x8c060886b10ba 0x87c21288f480bb))))) (q (q (q (q (w 0x28600c801311b2 0x164050805d11e5 0x11cc0d9807b023a 0x2401180150032) (w 0x8c0bf80130106 0xb140a080c48033 0x6445840598026 0x2861f4865480bb)) (q (w 0x181429d8151181d 0x80c17680a10b76 0xc46008a6b08f2 0xcbc02c81d507d2) (w 0x18345d840a18026 0x12e4323825706a6 0x1ebc34888230d36 0x2f5c18d8615007e))) (q (q (w 0x221c41e88e111ea 0x11f421382ed03aa 0xfa4004801908f2 0x1f4035805903aa) (w 0x28446c8193065e 0x3a8c009805d1182 0x4c004802300a2 0x1765268022807f)) (q (w 0x8c00a803f11e5 0x26c4dd88d8807f 0x4c45b887b10c6 0x181c2688b4080d7) (w 0xc8c00684af15aa 0x20c08e80510296 0x1640ea809511b2 0x210203ec0130366)))) (q (q (q (w 0x1f4680887503e6 0x236402c821b002a 0x1ec08e806b012a 0xfc00c80830366) (w 0x6604b80230026 0x17040cd87910321 0x2e44079862303be 0x1ca40018aab1606)) (q (w 0x229a001c5bd0de2 0x26dc6428003099e 0x8c37880150b7a 0x21f410481a88007) (w 0x5438f86df099e 0x23640118aab0026 0xac45880190006 0xe011801511e6))) (q (q (w 0xcbc02c81d51d15 0x674496403f8026 0x6401f88d90192 0x17401580130006) (w 0x133c45f4003919e 0xfe0ff83628033 0xd8a02cc1470005 0x219443e89630292)) (q (w 0x1760748ca91222 0x21ca035cb7716dd 0x1b7c0488889007e 0x46c2b580ad0026) (w 0x164011800318b6 0xc6c07280f0807f 0x8c36f8013090e 0x271401980ee80f7)))))) (q (q (q (q (q (w 0x1b7c02e80128067 0x1aa02ec8a70046 0x26742d5887d135a 0x13448f406b8aaa) (w 0x8e403585c502d2 0x16bc432823b1812 0x185400f805d118a 0x229c1a6833705e6)) (q (w 0x1440018013117e 0x464458401f80b2 0x16400f801302d6 0x27142f4895a809b) (w 0x21740b2805f09e6 0x13401f85af0b56 0x16400f856b015a 0x180a01fc0030026))) (q (q (w 0x1e943d9831f0a7a 0x17145b882f3153a 0xfc0868099186e 0xec4d080bd07b2) (w 0x10cc056811318b6 0x15ac02c801f066e 0x17a01dc04d0006 0x26b4216807b0066)) (q (w 0x31a401e847d10f6 0x218c55081f51062 0x16bc2d5899d0c2a 0xec45788b50492) (w 0x1442b5801f009a 0x16400185550026 0x21aa00fc00303a2 0x4c47980090b5e)))) (q (q (q (w 0x23b2019c0230cc2 0xa5c02880330fee 0x7440014033803e 0x344a019c0330077) (w 0x8c00f803f8012 0xce019801300a2 0x13645f86610699 0xcc009802300a2)) (q (w 0x18e457b4033803e 0xd8c00940598866 0x7fc03dc0230dbe 0x2214436819f0292) (w 0x27fc43c829700b2 0x144001801302d6 0xfc01d8033003e 0x7c01180510026))) (q (q (w 0x1440118013009a 0x2474f4033803e 0x144009801f0066 0xac01180030052) (w 0x4c36e80e2803f 0x21a2001c003003e 0x21b200fc8bb1616 0xc431886501ae)) (q (w 0x2a8402d834c8067 0xee001801307ce 0x2a941ad82350491 0x4c08480330076) (w 0xa240c580e50006 0x4c00180230dbe 0x29c0ff80da8077 0xcdc08580051886))))) (q (q (q (q (w 0xec47780930196 0x634014856b02d6 0x1b7c144818b01ca 0x315400980030046) (w 0x22fc67688a6800b 0x16bc1c8403b8006 0x21ec585887910c6 0x8c001802918b6)) (q (w 0xfe00981490236 0xfc4778ced0125 0xc014856b0076 0x345a01dc11b0046) (w 0x139c25784df0a4a 0x524006803b098e 0x4c0028143029a 0x2ca002c0230052))) (q (q (w 0xe4400c805d01ae 0xa400181ff0b5e 0x3f403d8c5f0046 0x20ca00cc0130286) (w 0xc14b83e713da 0xec03588c48077 0xcc1148ca9037e 0x317c07e807b0032)) (q (w 0x3403f80130286 0x4c002807900da 0x32c1c688408033 0x317c00c88ef0126) (w 0x1fc03c806d001a 0x15ac009800500ae 0x1601180030052 0x35c0578c5511ad)))) (q (q (q (w 0x1445580df1176 0x1601180030ad6 0x20fa00ccd1717a5 0x20944f6883b0342) (w 0x6406882171652 0xc0048341138a 0x155461280230052 0x1436e8013029e)) (q (w 0x2340d788648067 0x6412b8261042e 0x22fc11a8ae301f2 0xc0148c55069a) (w 0x16cc2aa8c250046 0x1b745fa84b717a6 0xcc0098005029e 0x20e408481c48033))) (q (q (w 0x220421c801f15a2 0xc0098005029e 0x2ea00fc0191176 0x2406880a50342) (w 0xda42b580030026 0x22ec002801f037e 0x1602481470032 0x7c200cc06d0025)) (q (w 0x138c29285950db2 0xa40b584c90afa 0x8c33286670cbe 0x64009814d0006) (w 0x15545a781f0803f 0x8c332866702d6 0xce009814d0006 0x3400985551339))))))) (q (q (q (q (q (q (w 0xcc009818b0286 0xc01186df0512 0x317c0f8403b800a 0x4c0b58079001a) (w 0xc01186650cce 0x14019803b007f 0x13603c82468077 0x1401989c50075)) (q (w 0x65412340338026 0x8c33288e88077 0x14942ca40518006 0x144263878709c6) (w 0x8c014801f007e 0x64624401f8cbe 0xec47440198cbe 0x199432f82330032))) (q (q (w 0x53c36e80030046 0x131c4ca403b8026 0x44400c8051009a 0x1b7432f803b003e) (w 0xcc0028013029e 0x16ac02f40058056 0x6622e88f28027 0x2382002c023000a)) (q (w 0x1400181a10152 0x303c3ed4003832e 0x7e2d98504800b 0xc3c53386cf008d) (w 0x1bc27040238006 0x12b404f83050992 0x23cc22e80338006 0xc1472482b08077)))) (q (q (q (w 0xa1c14d81c3095a 0x215201fc0030396 0x398c41740098012 0x39475880451896) (w 0x2a8c2d584ad013e 0x11e0cb83870006 0x312c41c81d91979 0x39408a8eb1008a)) (q (w 0x2a8c2d584ad013e 0x2402380030092 0x22c201dc03b11e6 0xc2aa809f0682) (w 0x138200cc0190076 0x27c264867306ea 0xee00186cf095a 0xec00cc01911e1))) (q (q (w 0x11650d81968077 0xc02281831161 0x242d288d90ce6 0x23cc00c803b119e) (w 0x19cc4a288f48077 0x6600c88f30076 0xee2cd8ca100a9 0x11600184ad060a)) (q (w 0x9da023c00301b1 0x27341498335045a 0xf7407f80b504b2 0x35c4496847707ae) (w 0xc21986f115ee 0xce01988ce8093 0x1360e681030481 0x11dc5a680531af1))))) (q (q (q (q (w 0x146378843303f6 0x2364096804f0289 0x392457e404f8032 0x23d43af84ad060a) (w 0x16cc201863f0d66 0x33cc2268ce90692 0x366407b833f0aa2 0x30340bc801108ea)) (q (w 0x70c38481fb0062 0xcc027812d0032 0xac0cb80030012 0x132019c04511b2) (w 0x45455140458006 0x10cc23c83ef10de 0xc00c817f119e 0x13e14c88d8809b))) (q (q (w 0x134029c1fb03da 0xd2400e404d8012 0x28442a88cf319d2 0x1ea400ec12d0fc6) (w 0x7ac00889191142 0x640968057903a 0xcc004804d00a6 0xc4c04033832e)) (q (w 0xce01988f0809b 0x24b201fc273007d 0x1c24098809315f6 0x16601988b080a7) (w 0xdec022803f0019 0xc0e1829b050e 0xc16188ce807f 0x55c6ea404580b2)))) (q (q (q (w 0x16e001829b04f2 0x2d1418880b115c1 0x34126827707ae 0x23d41a2810700b6) (w 0x221c66e8a6108c6 0xc08a829b02c2 0x1c242fd875f19a2 0xfc02280190156)) (q (w 0xb4c001800900b2 0xc4437405b832e 0x36cc5eb812280bb 0x17c3e3823080bf) (w 0xfbc0d3831303a6 0x2464437835d14e2 0xfc01280191142 0x16402d81970006))) (q (q (w 0x6602280090066 0xc17e82811325 0x12b4339803a8067 0xee46c80030032) (w 0x12b4339802100a9 0x240fd80030032 0x2402004c1970076 0x95200cc433003e)) (q (w 0xc0c1a2401f8866 0x13cc04784c515ca 0x28c03a8185155a 0x8aa010c0030402) (w 0xc120403b8006 0x116001824e807f 0x9f202ac00304ed 0xc08a40598006)))))) (q (q (q (q (q (w 0x1ae001810280b7 0xa6a037c003022d 0xc4b940758006 0x1ee00182d080f3) (w 0xb5203ec003108d 0xc16d408d8006 0x24600182dc811f 0xb82049c00305bd)) (q (w 0xc17340958006 0x2660018422812f 0x2d8204dc0030f4d 0xc07b409f8006) (w 0x2960018bc88143 0xc1a039c00300e5 0xc18540a78006 0x2ae001830c8153))) (q (q (w 0xc62056c00301b9 0xc19340af8006 0x2ce00183088163 0x43a05ac0030201) (w 0xc1b340b98006 0x2f600183788177 0x2fa060c0030a89 0xc60e40bf8006)) (q (w 0x31600182908187 0x722064c00304dd 0xc53340cb8006 0x28e00180a2819b) (w 0x9fa016c0030059 0xc12240d58006 0x96001802481af 0xa1a06cc0030539)))) (q (q (q (w 0xc11240db8006 0x37e001826281bb 0xafa071c0030429 0xc1c140e98006) (w 0x3be001836081d7 0x3d2078c00302b9 0x1b2c06540038006 0x12e12f804a8197)) (q (w 0x2ac4988d690019 0x3ce10480ab9456 0x22a07acad30505 0x2e2045c71f0b9e) (w 0x7c1eb896f01aa 0x2404582867d11e6 0xb1c62a88e90f46 0x23c0f485c50946))) (q (q (w 0x1d7442a88870866 0x238445888c111e2 0x236446780090e3e 0x222459188b4803f) (w 0x22c028887a811f 0x21ec1f584068117 0x2c8c43e40b9835a 0x2e404740f7914e)) (q (w 0x3dc00480730116 0x2fa200fc8d9003e 0x35442a408b8162 0x254c019886c811f) (w 0x640a485550162 0x1bc42c4808f0662 0x1e4009401991e6 0x22c6258b74811f))))) (q (q (q (q (w 0x4c2d5806b0166 0x2ba00cc0190027 0xc0a481110d76 0xca045c00900f2) (w 0x162442180af8162 0x22c00988f30de2 0x9c0c340198032 0x23cc02981ff0066)) (q (w 0x212403c8149011e 0x198c02540198032 0x1e1c2be88eb096e 0x5240458b7701aa) (w 0x238c42b84330006 0x233c00480191166 0x12dc64788be8033 0x2ddc2be80d50f0e))) (q (q (w 0x212c00181490116 0x22f409888c31172 0x23ca001c0090032 0x4c004807300a2) (w 0x1ec419d8c648033 0x1ea43b58129165a 0x2dec16583db103e 0x9e21987f908f2)) (q (w 0x4c43180311169 0x7c0018019015e 0x1dbc00b87c08027 0x1fbc15587b10f02) (w 0x240fd80730aa6 0xf1430a8268802f 0x34c3118bc3002e 0xb2c04f86f919d6)))) (q (q (q (w 0x2d1c5bd89a10252 0x35e401382a708f2 0x22a4465843300a2 0x6fc03981fb0026) (w 0x2304004801f0006 0x3464695400391b2 0x2c41a0800d02aa 0x4e2aa871f0dba)) (q (w 0x5e05d80ad0019 0x85c4cc80b3010d 0x56c36e8a4501a2 0xfa009c0130aaa) (w 0x2f200cc06f01ae 0x64547800d00d6 0xa00fc0db01e2 0x7a001c8cf0026))) (q (q (w 0x162009c6dd00ea 0x2ec059800d01ae 0xe0158002803f 0x2ca013c07310a9) (w 0x1b3c075403384e6 0x23ca025c003119e 0x1cc425807d12ba 0x25da028c009019a)) (q (w 0x16cc02880538eb6 0x12c38f87b7016e 0x16c22785a10b5e 0x210a028c0030aaa) (w 0x1cc42588f315de 0x1c7c0298009019a 0x9a029c0030096 0x14402580530046)))))))) (q (q (q (q (q (q (q (w 0x236400480030036 0x12544794003919e 0x4e2013c0030047 0x313c6428d9d0ffa) (w 0x185448089130d26 0x12e37885bd0cc2 0x36c136846906fd 0x9cc04a801e80a3)) (q (w 0xa00fc0db04da 0x7fc055405399ba 0x1ae0dc89ce80b3 0x16842d68181148d) (w 0x16f4456804b1b72 0x6640048c3d0de2 0x16f461e8e8b004a 0x94745404b8006))) (q (q (w 0xc0258c3d1166 0x244c17c80c08097 0x16f40258901017e 0x2382013c0270006) (w 0x244128404b8012 0xc0af88f280df 0x1d6c73d407d9182 0xc2de871f12ba)) (q (w 0x14c03e8709004e 0x2392001c02b1182 0x9e00488e301da 0x2c32001c00311b1) (w 0x8dc5ee86b30a9e 0x12fa029c76d0136 0x4842a88ce90692 0x4400e407d9232)))) (q (q (q (w 0x24c200ec12d147e 0x1de0c4818f00ee 0x29c5308bf100a1 0xba028c0750032) (w 0x1a4001402f8cc2 0x82403c8076810f 0x99c3208b5a80ef 0x4b40db84330fb2)) (q (w 0xa045c04b010e 0x8b407d408f8b4e 0xcec03d87dd02f6 0x198401283d71042) (w 0x2cd401a831e812b 0x2043d287ad0f66 0x21c23c847d085a 0xb0430a80950096))) (q (q (w 0x12c33080250efa 0x25742e68048806b 0x126043804b0cce 0x6ec684844d00a5) (w 0x12c3338615005e 0x1eb43d480870de2 0x5ec39a804c805f 0x1f41358a1100c2)) (q (w 0x1ebc3d487e7005e 0x21c02586671232 0xfbc0d381d2805f 0x13410740539232) (w 0x9ac3f3807d1422 0x13648c87af0f52 0x9421b816f005d 0x22c02586f11b72))))) (q (q (q (q (w 0x14e0f68052805f 0x14c017808f10c5 0x358a017c0870116 0x1bc01f40538cfe) (w 0x1dc06340618012 0x1e4011804901aa 0x126043800311e2 0x1d406281db1259)) (q (w 0x21c01180491162 0xae468481668093 0xd41f7805311d2 0x1440b78db910de) (w 0x221c458802501b6 0x215465b802f0116 0x8c378804b0092 0xbe0cb808711e2))) (q (q (w 0x33455e80f3018d 0xd6001802f010e 0xd72024c5a50005 0xd442a82990866) (w 0xd6001804911e6 0x5a028c02f00ce 0x4054838101ea 0x5e36880c900ea)) (q (w 0x21bc00b84270ef5 0x12447984730b4e 0x22c4012802f0006 0xe0cb8051006a) (w 0xbe06a80831705 0xd6426802910b5 0x1260018db715b5 0x146001817f11e1)))) (q (q (q (w 0xc01a40538046 0x19e001817e806b 0x1be46c80e310a9 0x368a03ec00311e9) (w 0x5c434b8601051e 0x198430a81eb0efa 0x221c0ff802e810f 0xbe037898b10aa)) (q (w 0x7f4043406f80a2 0x35465f8005010f 0x164c580311086 0x22e2188cbb10dd) (w 0x215406a8077110d 0x1bc00288d90116 0x22c4025805100a6 0x1943bb87be800b))) (q (q (w 0x1df40bc8011010e 0x198425d812d03f6 0x7ac040812280cb 0x7b45388e8f007a) (w 0x13c330861507de 0x22c409684bb00ca 0x1440258053000a 0x26452e400591e2)) (q (w 0x2f201ec0b3001a 0x215403c89b5069e 0xc06d80750032 0xe02028c00508e6) (w 0x3a400f86d708ca 0x36c03a809d11a6 0xcc05e401f8006 0x1b5c06d8075070a)))))) (q (q (q (q (q (w 0x1a12019c00311f6 0x11e423e84fd0856 0x8b41eb80890c52 0x221c072803f008a) (w 0xcc08d8bf302ea 0x19843be801f002a 0x14401280270c2a 0x36c00c84730026)) (q (w 0x1c2009c00500ea 0x1b5c06d807508d6 0x9e36b803c803f 0xe0408d8a430125) (w 0x29c0138273070a 0x1c2403e86d7003e 0x186c23980190026 0x9406d80750c6e))) (q (q (w 0x4e0048051000a 0x119406e82af00f5 0x9cc1c283810086 0x1d400c80a7004e) (w 0x6600f86d701b6 0x186c002801311f2 0x2400184730c6e 0x4e017886e800b)) (q (w 0x54479808b1109 0x7c1908c66803f 0x166c03b84f31942 0x7e04180d50b46) (w 0x215400f803111b1 0x23cc00280130346 0x4e03388b1002a 0x33a467983490805)))) (q (q (q (w 0x11d401c80a10aa2 0x7ec60681790022 0x300a00fc04f025a 0x34441b986b10016) (w 0x207400880e70072 0x7c0f68e8f02f2 0x19c00288b1025a 0x23ba005c8f10026)) (q (w 0x24001861b0032 0xabc02180b28023 0x119406e803b007e 0x9d46de8c9300fa) (w 0x1d400284730022 0x16001800b01b6 0x2e01686cb05c5 0x460708e3d1325))) (q (q (w 0x65c002800b00f9 0x28a40618854800b 0x2e03e80530d96 0x1fc0068047105d) (w 0x16c082818700da 0x13ca009c1a3181e 0x16b441e893102c6 0x33c44380130b42)) (q (w 0x215446786671316 0x12c1e088f11182 0xd442b4013800a 0x7e02e88c08033) (w 0x1dea013c5650009 0x2362016c1f50862 0x1f40058013003e 0x4e458802b11b2))))) (q (q (q (q (w 0x2b84108807f1705 0x221c21881e908f6 0x5f200fc00500b2 0x7c437802d004e) (w 0x236442a80cd1162 0x2c009801b1182 0x2f40a788ce8017 0x1b5c0158079018a)) (q (w 0x1ac03040138032 0x6e00280790033 0xc400d8c6d10b9 0x1d406280df004a) (w 0x236400a88f3032e 0x2c03e808d0026 0xbc44ed401391e2 0x215200dc23100aa))) (q (q (w 0x6407740138026 0x2d442a807901be 0x1d400980010192 0x2e002807d0016) (w 0x1a009c029119d 0x309c14589310686 0x221c2b2883d00fe 0x22c443783ef11fe)) (q (w 0x4c00a88f31182 0x1e401585a309e6 0x1b7c00585a70b36 0x24002807d0052) (w 0x3bc3088264800f 0xdc597809708ca 0x1d406280610122 0x169c03c8029000e)))) (q (q (q (w 0x14005807d0bf6 0x1c06588f0800f 0x1e42a807d0016 0x1cc09681fb00ad) (w 0x30c2005c009000a 0x292009c005063a 0x398c730831d1b96 0x2c0114015800a)) (q (w 0x23640cb88b102fe 0x2e00180070dbe 0x66002800900e5 0x28c02080210019) (w 0x322c44382010be6 0x16b425084f31316 0x348c002400d8b42 0x7c59a8e8e803f))) (q (q (w 0x12dc41e800d10de 0x97c6b284bb0026 0x7ec09688e90cc6 0x23840cb88b10002) (w 0x1f4003801911e2 0x236400480050016 0x199c3be80488003 0xa3407d400b800a)) (q (w 0x2e00286670016 0x11f41eb83dd0035 0x80402083111af2 0x16c53085a1107a) (w 0x1744438919002a 0x33440fd88a10062 0x1cc0cb8acd0046 0x1b7c000807506d2))))))) (w 0x240018005000e 0x1b 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1835190),(1,127),(2,40),(3,24),(4,229),(5,906270036212863138318340325385),(6,15033376865),(7,1148541610239361144),(8,77078097681318619890557076),(11,76171513979065939705167913),(14,14647106637932286705689),(17,16644014167),(18,12281454625),(38,141574414060769911362591654660134188318745),(45,1286293),(47,20770952164720937586931483419030528006),(48,828760197904236585),(52,1843286),(57,1026874047126118425),(58,1499315),(62,254),(66,3209981184398831288328),(83,101167016558749),(90,140204713124023),(94,9076662876560906436756),(100,16711622839),(108,140204444491959),(153,292760367212519449),(203,64),(245,562985691509088288),(262,1148554809277931665),(280,38083487868852574695555102),(335,86867928866848),(402,711616574242627604),(525,140754602959008),(957,562985691710226461),(958,3837386693622905561120),(978,216057927548972),(980,217707194990636),(983,224854020571180),(1104,562985690569449504),(1164,391835709717291015),(1336,562985690770677785),(1346,963857191877664901),(1490,8389091357),(1515,562985691508899871),(1669,391848903789715464)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2728043 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (w 0x1ebc40d87df0015 0x4ca005c77d0f4a 0x2f5c005804d0626 0x1400388a11a16) (w 0x3600688d88017 0x4e47880b511e5 0x2f425780111509 0x1d402d80a700c2)) (q (w 0xa7a008c0050dae 0x324008801708da 0x7ec039856b11e2 0x1c24003816b08e6) (w 0x1f4000800d0026 0x65c46c8009000a 0x7ac00e87a88003 0x29c40f683170626))) (q (q (w 0x1b7c01185a710de 0x18c042400d800a 0xc92008c005107a 0x106c0ea8011041a) (w 0x23c4007874901ca 0x5ac4588069001a 0x65c000807d000e 0x14333800a801b)) (q (w 0x3e004886b0017 0x3c538831300bd 0x1400388a11232 0x3c0d1800a801f) (w 0xc4c5d282308017 0x169c437877b14e2 0x23c401188a10016 0x1c01288e100d2)))) (q (w 0x1f400680d906d2 0x2400280030002 0x32e 0x0) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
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
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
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
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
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
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2728043 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3697,(R u1 Z3 1),(R u1 Z3 1)⟩,Z805,Z1529,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨(R u100 Z186 100),Z3972,(R u100 Z186 100),(R u100 Z186 100)⟩,(R Z984 u81 81),Z1635,Z2771⟩,⟨(R u106 Z492 106),(R u85 Z1158 85),(R u110 (R u101 Z1933 101) 110),(R u121 Z3143 121)⟩,⟨Z597,Z1389,(R Z2220 u108 108),Z3390⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3824,(R u65 Z62 65),(R u65 Z62 65)⟩,Z823,Z1549,Z2548⟩,⟨⟨Z333,Z4041,Z333,Z333⟩,Z1019,Z1658,Z2852⟩,⟨Z516,(R Z1206 u56 56),(R Z1983 u167 167),Z3227⟩,⟨(R Z669 u69 69),Z1432,(R u110 (R u106 Z2362 106) 110),Z3505⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3917,(R u65 Z115 65),(R u65 Z115 65)⟩,Z920,Z1570,Z2613⟩,⟨⟨Z401,(R (R Z4075 u56 56) u120 120),Z401,Z401⟩,(R u85 Z1062 85),(R u100 Z1796 100),(R u121 Z2941 121)⟩,⟨Z541,(R Z1256 u17 17),(R u100 Z2042 100),Z3263⟩,⟨Z730,(R u21 Z1449 21),Z2390,Z3559⟩⟩,⟨⟨⟨Z155,Z3944,Z155,Z155⟩,Z946,Z1589,Z2649⟩,⟨⟨(R u65 Z449 65),(R (R Z4144 u56 56) u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1109 85),(R (R u100 Z1868 100) u108 108),Z3085⟩,⟨Z560,(R Z1337 u122 122),(R u110 (R u106 Z2148 106) 110),Z3317⟩,⟨Z783,Z1507,Z2416,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3752,(R u65 Z21 65),(R u65 Z21 65)⟩,Z810,Z1536,(R u110 Z2464 110)⟩,⟨⟨(R Z271 u5 5),Z3979,(R Z271 u5 5),(R Z271 u5 5)⟩,Z989,Z1641,Z2797⟩,⟨(R u106 Z498 106),(R u85 Z1168 85),(R u110 (R u101 Z1939 101) 110),Z3158⟩,⟨(R Z614 u108 108),Z1393,(R u37 Z2291 37),Z3418⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,(R u65 Z66 65),(R u65 Z66 65)⟩,Z827,Z1554,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z344,Z4055,Z344,Z344⟩,Z1029,(R u100 Z1750 100),(R u57 Z2924 57)⟩,⟨Z520,Z1219,(R u101 Z1988 101),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z688,Z1436,(R u110 Z2369 110),Z3521⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3924,(R u65 Z125 65),(R u65 Z125 65)⟩,Z927,Z1576,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z405,Z4124,Z405,Z405⟩,(R u21 Z1077 21),(R u100 Z1800 100),(R (R u121 Z2945 121) u122 122)⟩,⟨Z545,(R u121 Z1274 121),(R u100 Z2055 100),Z3296⟩,⟨Z771,(R u85 Z1475 85),Z2395,Z3602⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3952,(R u100 Z174 100),(R u100 Z174 100)⟩,(R Z959 u17 17),Z1596,Z2675⟩,⟨⟨Z462,(R (R Z4150 u56 56) u120 120),Z462,Z462⟩,Z1129,(R u37 Z1879 37),(R (R Z3101 u108 108) u122 122)⟩,⟨Z564,Z1341,(R (R (R u106 Z2167 106) u108 108) u122 122),Z3322⟩,⟨Z787,Z1513,Z2421,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3774,(R u1 Z37 1),(R u1 Z37 1)⟩,Z814,Z1540,(R u110 Z2477 110)⟩,⟨⟨Z288,Z4019,Z288,Z288⟩,Z1001,Z1648,Z2806⟩,⟨Z502,Z1182,(R u37 Z1959 37),(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R Z639 u5 5),Z1424,(R u110 (R u101 Z2310 101) 110),Z3447⟩⟩,⟨⟨⟨Z87,Z3900,Z87,Z87⟩,Z896,Z1559,(R Z2589 u122 122)⟩,⟨⟨Z371,(R (R Z4061 u56 56) u120 120),Z371,Z371⟩,Z1037,(R u100 Z1754 100),(R u57 Z2928 57)⟩,⟨Z528,(R Z1233 u120 120),(R u101 Z1998 101),Z3245⟩,⟨Z698,Z1440,(R u110 Z2379 110),Z3545⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3932,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z932 u81 81),Z1580,Z2639⟩,⟨⟨(R u1 Z415 1),Z4131,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u21 Z1083 21),(R Z1817 u97 97),(R u121 Z3029 121)⟩,⟨Z550,Z1288,(R u57 Z2080 57),Z3303⟩,⟨Z775,(R u85 Z1490 85),Z2401,Z3610⟩⟩,⟨⟨⟨Z178,Z3958,Z178,Z178⟩,Z969,Z1603,(R u100 Z2683 100)⟩,⟨⟨Z473,(R (R Z4162 u56 56) u120 120),Z473,Z473⟩,(R u21 Z1140 21),(R u101 Z1895 101),(R u57 Z3106 57)⟩,⟨Z570,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3328⟩,⟨Z791,Z1517,Z2427,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3818,(R u1 Z43 1),(R u1 Z43 1)⟩,Z819,Z1544,(R u121 Z2516 121)⟩,⟨⟨(R Z298 u69 69),Z4032,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R Z1015 u28 28) u148 148),Z1654,(R (R Z2829 u53 53) u56 56)⟩,⟨Z506,Z1194,(R u37 Z1970 37),(R u110 Z3200 110)⟩,⟨Z651,Z1428,(R u101 Z2317 101),Z3495⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3909,(R u1 Z92 1),(R u1 Z92 1)⟩,Z901,Z1563,Z2601⟩,⟨⟨Z383,Z4069,Z383,Z383⟩,Z1041,Z1782,(R u121 Z2937 121)⟩,⟨Z533,(R u57 Z1242 57),Z2011,Z3259⟩,⟨(R u110 Z713 110),Z1444,Z2386,Z3550⟩⟩,⟨⟨⟨Z146,Z3938,Z146,Z146⟩,Z941,Z1585,Z2644⟩,⟨⟨(R u65 Z441 65),(R (R Z4137 u56 56) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1105 85),(R u100 Z1856 100),(R u121 Z3039 121)⟩,⟨Z556,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u121 (R u106 Z2100 106) 121),(R Z3312 u120 120)⟩,⟨Z779,Z1501,Z2412,Z3633⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3964,(R u100 Z182 100),(R u100 Z182 100)⟩,Z979,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u100 Z2693 100)⟩,⟨⟨Z486,Z4166,Z486,Z486⟩,(R u21 Z1144 21),(R u37 Z1908 37),(R u57 Z3118 57)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1370,Z2214,Z3373⟩,⟨Z795,Z1521,Z2432,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3703,(R u1 Z9 1),(R u1 Z9 1)⟩,Z806,Z1530,(R (R (R Z2459 u46 46) u64 64) u176 176)⟩,⟨⟨(R u100 Z187 100),Z3973,(R u100 Z187 100),(R u100 Z187 100)⟩,(R Z985 u81 81),Z1637,(R (R Z2776 u53 53) u56 56)⟩,⟨(R u106 Z495 106),(R u85 Z1159 85),(R u101 Z1934 101),(R u121 Z3144 121)⟩,⟨Z603,Z1390,(R Z2221 u108 108),Z3412⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3825,(R u65 Z63 65),(R u65 Z63 65)⟩,Z824,Z1550,Z2560⟩,⟨⟨Z334,(R (R Z4046 u56 56) u120 120),Z334,Z334⟩,Z1020,Z1712,(R (R Z2855 u117 117) u120 120)⟩,⟨Z517,Z1213,(R u101 Z1985 101),Z3231⟩,⟨Z671,Z1433,(R u110 (R u106 Z2366 106) 110),Z3506⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3918,(R u65 Z116 65),(R u65 Z116 65)⟩,Z921,Z1571,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z402,Z4076,Z402,Z402⟩,(R u85 Z1066 85),(R u100 Z1797 100),(R u121 Z2942 121)⟩,⟨Z542,(R u121 Z1265 121),(R u100 Z2044 100),Z3291⟩,⟨Z743,(R u21 Z1452 21),Z2391,Z3598⟩⟩,⟨⟨⟨Z158,Z3945,Z158,Z158⟩,Z954,Z1591,Z2651⟩,⟨⟨Z455,Z4145,Z455,Z455⟩,(R u85 Z1111 85),(R (R u100 Z1869 100) u108 108),Z3096⟩,⟨Z561,(R Z1338 u122 122),(R u110 (R u106 Z2150 106) 110),Z3318⟩,⟨Z784,Z1510,Z2417,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3754,(R u65 Z25 65),(R u65 Z25 65)⟩,Z811,Z1537,(R u110 Z2465 110)⟩,⟨⟨Z284,Z3980,Z284,Z284⟩,Z990,Z1642,(R (R Z2800 u117 117) u120 120)⟩,⟨Z499,(R u85 Z1170 85),(R u110 (R u101 Z1940 101) 110),Z3167⟩,⟨(R Z615 u108 108),Z1421,(R (R Z2299 u46 46) u173 173),Z3424⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3895,(R u65 Z67 65),(R u65 Z67 65)⟩,Z829,Z1556,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R Z349 u69 69),Z4056,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1031,(R u100 Z1751 100),(R u57 Z2925 57)⟩,⟨Z521,Z1222,(R u101 Z1995 101),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R Z693 u46 46) u142 142),Z1437,(R u110 (R u106 Z2372 106) 110),Z3522⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3925,(R u65 Z126 65),(R u65 Z126 65)⟩,Z928,Z1577,Z2630⟩,⟨⟨Z406,Z4125,Z406,Z406⟩,(R u21 Z1078 21),(R u100 Z1801 100),(R u121 Z3026 121)⟩,⟨Z546,(R u121 Z1277 121),(R Z2061 u120 120),Z3297⟩,⟨Z772,(R u85 Z1482 85),Z2398,Z3606⟩⟩,⟨⟨⟨Z175,Z3953,Z175,Z175⟩,(R Z962 u17 17),Z1597,(R u100 Z2676 100)⟩,⟨⟨Z465,Z4151,Z465,Z465⟩,(R u21 Z1130 21),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z3102 u108 108) u122 122)⟩,⟨Z565,Z1353,Z2170,Z3323⟩,⟨Z788,Z1514,Z2424,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3810,(R u1 Z38 1),(R u1 Z38 1)⟩,Z815,Z1541,(R Z2486 u108 108)⟩,⟨⟨(R Z295 u69 69),Z4024,(R Z295 u69 69),(R Z295 u69 69)⟩,(R (R Z1011 u28 28) u148 148),Z1650,Z2823⟩,⟨(R u106 Z503 106),Z1187,(R u37 Z1960 37),(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R Z644 u5 5),Z1425,(R u110 (R u101 Z2311 101) 110),Z3488⟩⟩,⟨⟨⟨Z88,Z3902,Z88,Z88⟩,Z897,Z1560,(R Z2591 u122 122)⟩,⟨⟨Z372,Z4062,Z372,Z372⟩,Z1038,Z1757,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z529,(R Z1234 u120 120),(R u101 Z1999 101),Z3246⟩,⟨(R u110 Z701 110),Z1441,Z2382,Z3546⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3933,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z933 u81 81),Z1582,Z2641⟩,⟨⟨(R u1 Z417 1),Z4132,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u21 Z1085 21),(R u100 Z1847 100),(R u121 Z3036 121)⟩,⟨Z551,Z1305,(R (R Z2086 u33 33) u42 42),Z3306⟩,⟨Z776,(R u85 Z1493 85),Z2408,Z3611⟩⟩,⟨⟨⟨Z179,Z3959,Z179,Z179⟩,Z970,Z1606,(R u100 Z2687 100)⟩,⟨⟨Z476,(R (R Z4163 u56 56) u120 120),Z476,Z476⟩,(R u21 Z1141 21),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z3111 57)⟩,⟨(R (R Z586 u28 28) u140 140),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3351⟩,⟨Z792,Z1518,Z2428,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3820,(R u1 Z44 1),(R u1 Z44 1)⟩,Z820,Z1545,(R (R (R Z2537 u81 81) u97 97) u117 117)⟩,⟨⟨(R Z322 u5 5),Z4033,(R Z322 u5 5),(R Z322 u5 5)⟩,Z1016,Z1655,(R (R Z2830 u53 53) u56 56)⟩,⟨Z512,Z1196,(R u37 Z1971 37),(R u110 Z3204 110)⟩,⟨Z656,Z1429,(R u110 (R u106 Z2356 106) 110),Z3498⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3910,(R u1 Z102 1),(R u1 Z102 1)⟩,Z903,Z1565,Z2604⟩,⟨⟨Z394,Z4070,Z394,Z394⟩,(R u21 Z1050 21),Z1785,(R u121 Z2938 121)⟩,⟨Z534,(R u57 Z1245 57),Z2020,Z3260⟩,⟨(R u110 Z715 110),Z1445,Z2387,Z3551⟩⟩,⟨⟨⟨Z147,Z3939,Z147,Z147⟩,Z943,Z1586,Z2645⟩,⟨⟨(R u65 Z443 65),Z4139,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1106 85),(R u100 Z1860 100),(R u121 Z3040 121)⟩,⟨Z557,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u121 Z2102 121),(R Z3314 u120 120)⟩,⟨Z780,Z1503,Z2413,Z3635⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3965,(R u100 Z183 100),(R u100 Z183 100)⟩,Z980,(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2695 u120 120)⟩,⟨⟨Z488,Z4167,Z488,Z488⟩,(R Z1154 u151 151),(R u37 Z1909 37),(R u121 Z3132 121)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1375,(R Z2217 u108 108),Z3380⟩,⟨Z796,Z1524,Z2435,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3706,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z808,Z1532,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z188,Z3974,Z188,Z188⟩,(R Z986 u81 81),Z1638,(R (R Z2777 u53 53) u56 56)⟩,⟨Z496,(R u85 Z1166 85),(R u110 (R u101 Z1936 101) 110),(R u121 Z3150 121)⟩,⟨Z612,Z1391,Z2276,Z3415⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,(R u65 Z64 65),(R u65 Z64 65)⟩,Z825,Z1552,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z335,Z4049,Z335,Z335⟩,Z1023,(R (R (R Z1734 u33 33) u36 36) u42 42),(R (R Z2856 u117 117) u120 120)⟩,⟨Z518,Z1214,(R u101 Z1986 101),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z674,Z1434,(R u110 (R u106 Z2367 106) 110),Z3517⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3919,(R u65 Z117 65),(R u65 Z117 65)⟩,Z923,Z1572,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z403,Z4077,Z403,Z403⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u100 Z1798 100),(R u121 Z2943 121)⟩,⟨Z543,(R u121 Z1268 121),(R u100 Z2048 100),Z3293⟩,⟨Z751,(R u21 Z1456 21),Z2392,Z3599⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3946,(R Z164 u36 36),(R Z164 u36 36)⟩,Z956,Z1592,Z2656⟩,⟨⟨Z459,Z4146,Z459,Z459⟩,(R u85 Z1112 85),(R (R u100 Z1870 100) u108 108),(R (R Z3099 u108 108) u122 122)⟩,⟨Z562,(R Z1339 u122 122),(R u106 Z2152 106),Z3319⟩,⟨Z785,Z1511,Z2418,Z3649⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3755,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z812,Z1538,Z2471⟩,⟨⟨Z286,Z4017,Z286,Z286⟩,Z992,Z1646,(R (R Z2802 u117 117) u120 120)⟩,⟨(R u106 Z500 106),(R u85 Z1171 85),(R u101 Z1941 101),(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R Z616 u108 108),Z1422,(R u110 (R u101 Z2304 101) 110),Z3427⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3896,(R u65 Z69 65),(R u65 Z69 65)⟩,Z883,Z1557,Z2580⟩,⟨⟨(R Z352 u69 69),Z4057,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1033,(R u106 (R u100 Z1752 100) 106),(R u57 Z2926 57)⟩,⟨Z522,Z1225,(R u101 Z1996 101),Z3239⟩,⟨(R (R Z694 u46 46) u142 142),Z1438,(R u110 (R u106 Z2373 106) 110),Z3524⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3930,(R u65 Z127 65),(R u65 Z127 65)⟩,Z929,Z1578,Z2632⟩,⟨⟨(R u1 Z408 1),Z4126,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1080 21),Z1808,(R u121 Z3027 121)⟩,⟨Z547,(R u121 Z1280 121),Z2064,Z3300⟩,⟨Z773,(R u85 Z1484 85),Z2399,Z3608⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3954,(R u100 Z176 100),(R u100 Z176 100)⟩,Z967,Z1598,(R u100 Z2681 100)⟩,⟨⟨Z470,Z4152,Z470,Z470⟩,(R u21 Z1131 21),(R u101 Z1889 101),(R (R Z3104 u108 108) u122 122)⟩,⟨Z566,Z1358,Z2188,Z3325⟩,⟨Z789,Z1515,Z2425,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3811,(R u1 Z39 1),(R u1 Z39 1)⟩,Z816,Z1542,(R u57 Z2490 57)⟩,⟨⟨(R Z296 u69 69),Z4025,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R Z1013 u28 28) u148 148),Z1651,Z2824⟩,⟨(R u106 Z504 106),Z1188,(R u37 Z1961 37),(R u110 Z3187 110)⟩,⟨Z645,Z1426,(R u101 Z2313 101),Z3489⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3903,(R u1 Z90 1),(R u1 Z90 1)⟩,Z898,Z1561,(R Z2592 u122 122)⟩,⟨⟨(R Z374 u136 136),Z4063,(R Z374 u136 136),(R Z374 u136 136)⟩,Z1039,(R u106 Z1758 106),(R u121 Z2935 121)⟩,⟨Z531,Z1235,(R u101 Z2000 101),Z3252⟩,⟨(R u110 Z706 110),Z1442,Z2383,Z3547⟩⟩,⟨⟨⟨Z139,(R (R Z3936 u56 56) u120 120),Z139,Z139⟩,(R Z934 u81 81),Z1583,Z2642⟩,⟨⟨(R u65 Z434 65),Z4133,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1103 85),(R u100 Z1848 100),(R u121 Z3037 121)⟩,⟨Z554,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u121 (R u106 Z2093 106) 121),Z3309⟩,⟨Z777,Z1496,Z2409,Z3612⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3960,(R u100 Z180 100),(R u100 Z180 100)⟩,Z971,(R (R Z1627 u28 28) u160 160),Z2688⟩,⟨⟨(R Z481 u42 42),(R (R Z4164 u56 56) u120 120),(R Z481 u42 42),(R Z481 u42 42)⟩,(R u21 Z1142 21),Z1905,(R u57 Z3112 57)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3352⟩,⟨Z793,Z1519,Z2429,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3821,(R u1 Z45 1),(R u1 Z45 1)⟩,Z821,Z1546,Z2541⟩,⟨⟨(R Z326 u5 5),Z4034,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1017,Z1656,Z2849⟩,⟨Z513,Z1199,(R u37 Z1972 37),(R Z3206 u122 122)⟩,⟨Z657,Z1430,(R u110 Z2358 110),Z3500⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z3914 u56 56) u120 120),(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z904 u17 17),Z1566,Z2607⟩,⟨⟨Z399,Z4071,Z399,Z399⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R Z1787 u33 33) u36 36),(R u121 Z2939 121)⟩,⟨Z538,(R u57 Z1248 57),Z2026,Z3261⟩,⟨Z718,Z1446,Z2388,Z3555⟩⟩,⟨⟨⟨Z149,Z3940,Z149,Z149⟩,Z944,Z1587,Z2646⟩,⟨⟨(R u65 Z446 65),Z4140,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 Z1107 85),(R (R u100 Z1865 100) u108 108),(R u121 Z3041 121)⟩,⟨Z558,Z1328,(R u121 Z2106 121),(R Z3315 u120 120)⟩,⟨Z781,Z1504,Z2414,Z3639⟩⟩,⟨⟨⟨Z184,Z3966,Z184,Z184⟩,Z982,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2753⟩,⟨(R u106 Z489 106),(R u85 Z1156 85),(R u37 Z1911 37),(R u121 Z3137 121)⟩,⟨Z592,Z1384,(R Z2218 u108 108),Z3382⟩,⟨Z797,Z1525,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3750,(R u65 Z19 65),(R u65 Z19 65)⟩,Z809,Z1533,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨(R Z270 u5 5),(R (R Z3977 u56 56) u120 120),(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z988 u81 81),Z1640,Z2796⟩,⟨Z497,(R u85 Z1167 85),(R u101 Z1937 101),(R Z3155 u117 117)⟩,⟨(R Z613 u108 108),Z1392,(R u37 Z2287 37),Z3417⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,(R u65 Z65 65),(R u65 Z65 65)⟩,Z826,Z1553,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z336,Z4050,Z336,Z336⟩,Z1027,(R u106 (R u100 Z1749 100) 106),(R u57 Z2923 57)⟩,⟨Z519,Z1216,(R u101 Z1987 101),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z683,Z1435,(R u110 (R u106 Z2368 106) 110),Z3519⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3923,(R u65 Z118 65),(R u65 Z118 65)⟩,Z924,Z1574,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z404,Z4078,Z404,Z404⟩,Z1076,(R u100 Z1799 100),(R u121 Z2944 121)⟩,⟨Z544,(R u121 Z1271 121),(R u100 Z2050 100),Z3294⟩,⟨Z756,(R u21 Z1462 21),Z2394,Z3601⟩⟩,⟨⟨⟨Z172,Z3951,Z172,Z172⟩,(R Z957 u17 17),Z1595,Z2662⟩,⟨⟨Z460,Z4147,Z460,Z460⟩,Z1128,(R u37 Z1875 37),(R Z3100 u122 122)⟩,⟨Z563,(R Z1340 u122 122),(R u110 (R u106 Z2161 106) 110),Z3321⟩,⟨Z786,Z1512,Z2420,Z3651⟩⟩⟩,⟨⟨⟨⟨Z35,Z3756,Z35,Z35⟩,Z813,Z1539,(R u110 Z2475 110)⟩,⟨⟨Z287,Z4018,Z287,Z287⟩,Z995,Z1647,(R (R Z2803 u117 117) u120 120)⟩,⟨(R u106 Z501 106),Z1180,Z1958,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R Z617 u108 108),Z1423,(R u110 (R u101 Z2307 101) 110),Z3446⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3897,(R u65 Z71 65),(R u65 Z71 65)⟩,Z894,Z1558,(R Z2588 u122 122)⟩,⟨⟨Z353,Z4058,Z353,Z353⟩,Z1036,(R u106 (R u100 Z1753 100) 106),(R u57 Z2927 57)⟩,⟨Z524,(R Z1232 u120 120),(R u101 Z1997 101),Z3242⟩,⟨(R (R Z697 u46 46) u142 142),Z1439,(R u110 (R u106 Z2374 106) 110),Z3525⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3931,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z930 u81 81),Z1579,Z2636⟩,⟨⟨(R u1 Z414 1),(R (R Z4129 u56 56) u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u21 Z1081 21),Z1811,(R u121 Z3028 121)⟩,⟨Z548,(R Z1282 u81 81),(R u57 Z2076 57),Z3302⟩,⟨Z774,(R u85 Z1488 85),Z2400,Z3609⟩⟩,⟨⟨⟨(R u100 Z177 100),(R (R Z3957 u56 56) u120 120),(R u100 Z177 100),(R u100 Z177 100)⟩,Z968,Z1599,Z2682⟩,⟨⟨Z471,Z4153,Z471,Z471⟩,(R u21 Z1133 21),(R u101 Z1891 101),Z3105⟩,⟨Z567,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3327⟩,⟨Z790,Z1516,Z2426,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3817,(R u1 Z40 1),(R u1 Z40 1)⟩,Z817,Z1543,(R (R (R Z2511 u17 17) u33 33) u53 53)⟩,⟨⟨(R Z297 u69 69),(R (R Z4030 u56 56) u120 120),(R Z297 u69 69),(R Z297 u69 69)⟩,(R (R Z1014 u28 28) u148 148),Z1653,(R (R Z2827 u53 53) u56 56)⟩,⟨(R u106 Z505 106),Z1193,(R u37 Z1969 37),(R u110 Z3198 110)⟩,⟨Z647,Z1427,(R u101 Z2316 101),Z3491⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3908,(R u1 Z91 1),(R u1 Z91 1)⟩,Z899,Z1562,Z2594⟩,⟨⟨(R Z375 u136 136),Z4064,(R Z375 u136 136),(R Z375 u136 136)⟩,Z1040,Z1765,(R u121 Z2936 121)⟩,⟨Z532,(R u57 Z1239 57),Z2009,Z3258⟩,⟨(R u110 Z707 110),Z1443,Z2385,Z3548⟩⟩,⟨⟨⟨Z141,Z3937,Z141,Z141⟩,Z936,Z1584,Z2643⟩,⟨⟨(R u65 Z437 65),Z4134,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1104 85),(R u100 Z1850 100),(R u121 Z3038 121)⟩,⟨Z555,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u121 (R u106 Z2096 106) 121),(R Z3311 u120 120)⟩,⟨Z778,Z1500,Z2411,Z3613⟩⟩,⟨⟨⟨Z181,Z3963,Z181,Z181⟩,Z972,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u100 Z2689 100)⟩,⟨⟨(R Z484 u42 42),Z4165,(R Z484 u42 42),(R Z484 u42 42)⟩,(R u21 Z1143 21),(R u37 Z1906 37),(R u57 Z3117 57)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1369,Z2211,Z3353⟩,⟨Z794,Z1520,Z2430,Z3690⟩⟩⟩,⟨⟨⟨⟨(R Z61 u130 130),Z3823,(R Z61 u130 130),(R Z61 u130 130)⟩,Z822,Z1547,Z2547⟩,⟨⟨Z331,Z4035,Z331,Z331⟩,Z1018,Z1657,Z2850⟩,⟨Z515,(R Z1205 u56 56),(R u37 Z1974 37),Z3211⟩,⟨(R Z668 u69 69),Z1431,(R u110 (R u106 Z2361 106) 110),Z3501⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3916,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z906 u17 17),Z1569,Z2610⟩,⟨⟨Z400,Z4072,Z400,Z400⟩,(R u85 Z1060 85),(R (R Z1788 u33 33) u36 36),(R u121 Z2940 121)⟩,⟨Z539,(R u57 Z1251 57),(R (R Z2034 u36 36) u56 56),Z3262⟩,⟨Z724,Z1447,Z2389,Z3557⟩⟩,⟨⟨⟨Z152,Z3943,Z152,Z152⟩,Z945,Z1588,Z2647⟩,⟨⟨(R u65 Z447 65),Z4141,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1108 85),(R (R u100 Z1866 100) u108 108),Z3052⟩,⟨Z559,(R Z1336 u122 122),(R u121 Z2109 121),(R Z3316 u120 120)⟩,⟨Z782,Z1506,Z2415,Z3641⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3971,(R u100 Z185 100),(R u100 Z185 100)⟩,(R Z983 u81 81),Z1634,Z2770⟩,⟨Z491,(R u85 Z1157 85),(R u101 Z1932 101),(R u121 Z3138 121)⟩,⟨Z596,Z1388,(R Z2219 u108 108),Z3384⟩,⟨Z804,Z1527,(R (R (R Z2457 u44 44) u46 46) u176 176),Z3696⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
