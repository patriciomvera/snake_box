import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2728370 : Store4 := (node (node (node (node (node (node (lf 141838207991812) (lf 125354795368476) (lf 141838207991812) (lf 141838207991812)) (lf 100617059377319) (lf 125907840311429) (lf 17114718439)) (node (lf 927837190414786694) (lf 11879702695) (lf 14027448465) (lf 1121531563521933496)) (node (lf 118208171532423) (lf 105015642742935) (lf 1135030266232406172) (lf 3473689)) (node (lf 53328528793617) (lf 103915996946589) (lf 9003074085041039229092) (lf 3277145))) (node (node (node (lf 13221666949) (lf 117659019165736) (lf 13221666949) (lf 13221666949)) (lf 26940786647049) (lf 127557309087940) (lf 130857723101360)) (node (lf 14161207443) (lf 11215841098488869093392) (lf 119861130453138) (lf 17114816699)) (node (lf 720660063086346376) (lf 136901614297241) (lf 105784551419033653416149022) (lf 3457321)) (node (lf 88521357598865) (lf 69823216705591) (lf 8781695141208057757862) (lf 3424615))) (node (node (node (lf 13356032135) (lf 126456722931776) (lf 13356032135) (lf 13356032135)) (lf 8560118009301034123400) (lf 7315497029) (lf 2023635)) (node (lf 99516339658901) (lf 3691421747) (lf 53332287348761) (lf 2089087)) (node (lf 85837127663781805736230924) (lf 94905178124558541550665754) (lf 140202699514015) (lf 3359031)) (node (lf 7084274890716363292816) (lf 140200551833775) (lf 1908967) (lf 3187075))) (node (node (node (lf 92919001391241) (lf 126459138850916) (lf 92919001391241) (lf 92919001391241)) (lf 15906250925) (lf 7449731143) (lf 16712130791)) (node (lf 47830836371463) (lf 103916265447589) (lf 68725987057741) (lf 3260675)) (node (lf 105014166282391) (lf 68723839311917) (lf 1013431976714698912) (lf 3293509)) (node (lf 99517413499013) (lf 106115691389089) (lf 68726792429645) (lf 100065222246416)))) (node (node (node (node (lf 9798992004) (lf 100066161770526) (lf 9798992004) (lf 9798992004)) (lf 127005875314855) (lf 56630687883271) (lf 17114718383)) (node (lf 44532435656713) (lf 11745419407) (lf 15101206733) (lf 136905574121656)) (node (lf 7895918115861830975622) (lf 9076626847213796245654) (lf 53332690001999) (lf 3244315)) (node (lf 53328528777241) (lf 7084401006900703232156) (lf 9003074085041038983332) (lf 3375457))) (node (node (node (lf 4764803079) (lf 1474612) (lf 4764803079) (lf 4764803079)) (lf 10920940892388331929608) (lf 127557309087880) (lf 1007699)) (node (lf 15944596496403) (lf 106114751783057) (lf 12617996333166656897094) (lf 1711436586065690684)) (node (lf 828750302635262088) (lf 101716973658265) (lf 123710025162959) (lf 3244331)) (node (lf 123705863954577) (lf 106115691405471) (lf 66527500755045) (lf 3178857))) (node (node (node (lf 22541666230281) (lf 1835104) (lf 22541666230281) (lf 22541666230281)) (lf 1433773) (lf 15906513101) (lf 2056371)) (node (lf 810733704834072708) (lf 3691405331) (lf 1549304248486510616) (lf 1720444884026638398)) (node (lf 6936696433977169445004) (lf 16845889723) (lf 1843297) (lf 3506487)) (node (lf 29140078370853) (lf 9371810785588751548574) (lf 15638257833) (lf 3416479))) (node (node (node (lf 6198790635083801870468) (lf 139653412798566) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12684992653) (lf 14966989007) (lf 17114783959)) (node (lf 87421443301523) (lf 9002857885867424759956) (lf 12839366271999406604316) (lf 3416479)) (node (lf 8191075032088930599054) (lf 106115557187765) (lf 6913040483) (lf 3244363)) (node (lf 1026915284316102788) (lf 106115288670369) (lf 15906676941) (lf 138548129792016)))) (node (node (node (node (lf 2483200005) (lf 123155906297886) (lf 2483200005) (lf 2483200005)) (lf 127005875298439) (lf 14430036103) (lf 1144045712428351662)) (node (lf 7674638256168252850316) (lf 8781505959783715618958) (lf 1712273) (lf 8389615675)) (node (lf 48929945346069) (lf 101717107974313) (lf 69825498701855) (lf 3490079)) (node (lf 35736342700049) (lf 35738356244511) (lf 13208364209916567371846) (lf 3539297))) (node (node (node (lf 4764917767) (lf 125356540198966) (lf 4764917767) (lf 4764917767)) (lf 101716168335497) (lf 1794253) (lf 1666398938913718322)) (node (lf 29139004497941) (lf 106114751766673) (lf 122609976533143) (lf 139105067049149)) (node (lf 87421711769747) (lf 136902151184553) (lf 123710025097375) (lf 3178801)) (node (lf 123705863938201) (lf 140200686117047) (lf 1621361843598311524) (lf 3162479))) (node (node (node (lf 92919001325703) (lf 2064508) (lf 92919001325703) (lf 92919001325703)) (lf 1417261) (lf 15906611405) (lf 9224480056518695862450)) (node (lf 30238650343447) (lf 12550856883) (lf 14967070931) (lf 1148555359906676926)) (node (lf 1302559) (lf 1548349) (lf 12986944728738600517664) (lf 3408193)) (node (lf 55528894341157) (lf 11806208975238779502624) (lf 16712016101) (lf 3359103))) (node (node (lf 112711552966797) (lf 1433647) (lf 16040845519) (lf 16577650871)) (node (lf 100615985504407) (lf 1499191) (lf 139103053766813) (lf 3383707)) (node (lf 1318945) (lf 139100906021045) (lf 59930430971941) (lf 3211601)) (node (lf 30239724216359) (lf 869299194305052832) (lf 15906480301) (lf 117657945423896)))) (node (node (node (node (lf 13221568645) (lf 138549069316126) (lf 13221568645) (lf 13221568645)) (lf 1384489) (lf 1035945575865442438) (lf 16040927409)) (node (lf 1812111379) (lf 35737416605737) (lf 6107586579) (lf 17114833147)) (node (lf 10330573015638421454856) (lf 106115288719513) (lf 69825364418639) (lf 3309863)) (node (lf 88521357631641) (lf 69823350956087) (lf 127008828350631) (lf 3457381))) (node (node (node (lf 10134610055) (lf 139650191573046) (lf 10134610055) (lf 10134610055)) (lf 6789194545579406164104) (lf 5436448837) (lf 2007251)) (node (lf 86321931657363) (lf 11879653521) (lf 1108003719927611542) (lf 1139548161054572732)) (node (lf 120407194820755) (lf 9150449853405433594024) (lf 140202699612319) (lf 3424565)) (node (lf 106113677861009) (lf 105015911309471) (lf 136904835916005) (lf 3482023))) (node (node (node (lf 9731907717) (lf 139652339056726) (lf 9731907717) (lf 9731907717)) (lf 7315234853) (lf 6376005711) (lf 16980549861)) (node (lf 47832447000599) (lf 1387141674136125476) (lf 1810525) (lf 3187075)) (node (lf 86441664369572614550765582) (lf 35738221977645) (lf 123710025212065) (lf 3522881)) (node (lf 125905692598437) (lf 1441187618913386528) (lf 16712016041) (lf 3506559))) (node (node (lf 87420906365063) (lf 7449485359) (lf 15101206735) (lf 991320)) (node (lf 118209782161559) (lf 1396149973036613654) (lf 139103053652125) (lf 3277079)) (node (lf 18144022437905) (lf 139101174472885) (lf 130307766132933) (lf 3539287)) (node (lf 56628540203047) (lf 178125984538628) (lf 1957999) (lf 86871887822876))))) (node (node (node (node (node (lf 1106053) (lf 126454307012636) (lf 1106053) (lf 1106053)) (lf 96218610196615) (lf 125358017388676) (lf 16040911055)) (node (lf 927837191354310790) (lf 12819243183) (lf 15101206733) (lf 136905708437688)) (node (lf 118209782210711) (lf 7010591510958326464662) (lf 1826911) (lf 3490073)) (node (lf 53330676293663) (lf 139100905971885) (lf 8707908163813707907236) (lf 3178845))) (node (node (node (lf 13221798021) (lf 123156577386536) (lf 13221798021) (lf 13221798021)) (lf 57727649128485) (lf 114362498449544) (lf 130857454665904)) (node (lf 14161240211) (lf 11215908654132681342992) (lf 1761367) (lf 16846119099)) (node (lf 828750302635278484) (lf 106115288703145) (lf 123710025195735) (lf 3506473)) (node (lf 106113677910169) (lf 69823216672815) (lf 9076843046387410583718) (lf 3457383))) (node (node (node (lf 1122313) (lf 138551351017536) (lf 1122313) (lf 1122313)) (lf 8560118009301034107016) (lf 7315628109) (lf 2023603)) (node (lf 99516071190661) (lf 3959857203) (lf 66526426882073) (lf 1720444884832075870)) (node (lf 121506840682651) (lf 12819341499) (lf 8265145767599913156766) (lf 3408183)) (node (lf 8264866511433774596240) (lf 140200551833759) (lf 15638257833) (lf 3219847))) (node (node (node (lf 10268844169) (lf 138553766936676) (lf 10268844169) (lf 10268844169)) (lf 12684992677) (lf 7449862223) (lf 16712130775)) (node (lf 47832447049751) (lf 101716973625493) (lf 53332555702301) (lf 3293443)) (node (lf 122606352326807) (lf 68723839311901) (lf 123709957996704) (lf 3342661)) (node (lf 125906229502117) (lf 106115557171377) (lf 68726792429613) (lf 105562780467216)))) (node (node (node (node (lf 1089541) (lf 105563719991326) (lf 1089541) (lf 1089541)) (lf 127004935774343) (lf 14430101703) (lf 16040714415)) (node (lf 44533509398537) (lf 16040452263) (lf 123709085556881) (lf 2056315)) (node (lf 7896026205551422750854) (lf 9076653869361651826838) (lf 69825498701911) (lf 3277083)) (node (lf 35736342732817) (lf 9298010295745849426076) (lf 1892455) (lf 3408225))) (node (node (node (lf 1543626759) (lf 105565330604086) (lf 1543626759) (lf 1543626759)) (lf 10920940892388331913224) (lf 127557309071496) (lf 1007667)) (node (lf 29138736029715) (lf 12953460911) (lf 12617996333166656897046) (lf 1711436586065559612)) (node (lf 1269787) (lf 136901614280873) (lf 140202833862871) (lf 3260715)) (node (lf 123708011454623) (lf 140200686117051) (lf 57731273498665) (lf 3260777))) (node (node (node (lf 9739988966106397196292) (lf 1867876) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1532077) (lf 14832738501) (lf 1859795)) (node (lf 1237015) (lf 12282405043) (lf 6376104027) (lf 1148555360443678942)) (node (lf 8117288054694580748428) (lf 12550824091) (lf 53332690051105) (lf 3522871)) (node (lf 55528357437477) (lf 9371810785588751483038) (lf 16712016101) (lf 3441021))) (node (node (node (lf 95118293082253) (lf 139654620758136) (lf 95118293082253) (lf 95118293082253)) (lf 15906349229) (lf 16040730831) (lf 17114783927)) (node (lf 100615582834835) (lf 9002839869819446395028) (lf 12839492372788972978204) (lf 3449251)) (node (lf 8191210140627843104918) (lf 106115557187741) (lf 15504023779) (lf 3293515)) (node (lf 1026919682362613892) (lf 7121298999747529801888) (lf 15906676909) (lf 92369177608216)))) (node (node (node (node (lf 4630683653) (lf 125354929586206) (lf 4630683653) (lf 4630683653)) (lf 819750800968704134) (lf 15503777927) (lf 16040960233)) (node (lf 7674638256168252850312) (lf 1450033) (lf 15101206673) (lf 8523833435)) (node (lf 48929945329673) (lf 101717107974297) (lf 69825364451415) (lf 3522847)) (node (lf 53328528744465) (lf 69823350956091) (lf 13208364209916567371814) (lf 3375461))) (node (node (node (lf 10134560903) (lf 126456051843126) (lf 10134560903) (lf 10134560903)) (lf 101716705222821) (lf 1794255) (lf 2023669)) (node (lf 29138736029701) (lf 12953460909) (lf 1108007568553951430) (lf 139104127525053)) (node (lf 120407194837147) (lf 136902151184537) (lf 140202833862815) (lf 3244337)) (node (lf 106113677893777) (lf 106115691307167) (lf 1621361843598311464) (lf 3211631))) (node (node (node (lf 10268778631) (lf 2080894) (lf 10268778631) (lf 10268778631)) (lf 3288703013) (lf 15906480269) (lf 16980582645)) (node (lf 47830836387863) (lf 12282388627) (lf 14967070875) (lf 1148553160883421374)) (node (lf 86441664234464075638292494) (lf 35738222026805) (lf 12986944728738600452128) (lf 3440961)) (node (lf 10773348923201055662084) (lf 1441187619047702576) (lf 136904835899561) (lf 3383707))) (node (node (lf 918828892453732493) (lf 3288719399) (lf 1712209) (lf 2039929)) (node (lf 118208171548823) (lf 1396149973036711974) (lf 139103322218701) (lf 3178761)) (node (lf 18144022470681) (lf 139100906021021) (lf 13134568226422340206660) (lf 3359063)) (node (lf 56628003282983) (lf 869299194036617376) (lf 139104127590605) (lf 123155503644696)))) (node (node (node (node (lf 11074117765) (lf 139648580960286) (lf 11074117765) (lf 11074117765)) (lf 26940786663461) (lf 13356277897) (lf 130857723298000)) (node (lf 10134659219) (lf 26941055115281) (lf 14698602707) (lf 16980599003)) (node (lf 10330573015638421438472) (lf 136902151184567) (lf 52232641437727) (lf 3375401)) (node (lf 88521357631633) (lf 35738356146207) (lf 131407143297191) (lf 3539301))) (node (node (node (lf 11208351879) (lf 1572928) (lf 11208351879) (lf 11208351879)) (lf 8560118009301034123428) (lf 6241787981) (lf 2007219)) (node (lf 99516071190675) (lf 12953460881) (lf 1108007568553853078) (lf 1139548160517701820)) (node (lf 120409073901723) (lf 9150449853405433495704) (lf 140202699579599) (lf 3473717)) (node (lf 123705863905425) (lf 140200551866551) (lf 15638257893) (lf 3539315))) (node (node (node (lf 92919001325701) (lf 125359358771296) (lf 92919001325701) (lf 92919001325701)) (lf 7315365933) (lf 7449747535) (lf 16980549813)) (node (lf 30238650327059) (lf 1387141674136125460) (lf 68725987057755) (lf 3195139)) (node (lf 88521357615255) (lf 35738221977629) (lf 123709958095056) (lf 3547567)) (node (lf 99517145063557) (lf 106115691421881) (lf 1908905) (lf 3539327))) (node (node (lf 96217938927759) (lf 7449468967) (lf 1712335) (lf 8121024600)) (node (lf 100615985488019) (lf 105015777091751) (lf 1008927827197264028) (lf 3375385)) (node (lf 35736342749209) (lf 106115557073053) (lf 130307766132901) (lf 3178841)) (node (lf 56628540137479) (lf 15369609413) (lf 69826438291535) (lf 98966515908636))))) (node (node (node (node (node (lf 1204357) (lf 136349911810076) (lf 1204357) (lf 1204357)) (lf 127005338443943) (lf 1630279) (lf 16040911023)) (node (lf 26939175854089) (lf 16040468655) (lf 1712333) (lf 1121531563521933496)) (node (lf 118209782145159) (lf 9076653869361651925158) (lf 53332690034775) (lf 3522841)) (node (lf 18143888220177) (lf 139100905971869) (lf 9003056068993060733092) (lf 3211615))) (node (node (node (lf 7231862348606289805445) (lf 125355600674856) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10920940892388331929636) (lf 1044949476048404616) (lf 129757943038128)) (node (lf 7748434236364146507923) (lf 106114751783081) (lf 52232775720983) (lf 2072701)) (node (lf 828746454143238280) (lf 106115288703129) (lf 140202833862875) (lf 3522857)) (node (lf 123705863954585) (lf 69823216672799) (lf 9076870068535266164902) (lf 3506535))) (node (node (node (lf 22541666164743) (lf 139650862661696) (lf 22541666164743) (lf 22541666164743)) (lf 385069) (lf 14027432133) (lf 2056419)) (node (lf 99516339626117) (lf 3557187603) (lf 66526963769369) (lf 1720444884832075838)) (node (lf 121506840682645) (lf 16845873339) (lf 9371954918371161129118) (lf 3424567)) (node (lf 8265006124671624773776) (lf 140200551768223) (lf 16712016103) (lf 3375485))) (node (node (node (lf 11342585993) (lf 139653278580836) (lf 11342585993) (lf 11342585993)) (lf 11611185293) (lf 7449731087) (lf 16712130743)) (node (lf 47832446984199) (lf 6936804533563976614036) (lf 68725987057693) (lf 3326211)) (node (lf 105014031999119) (lf 68723570810925) (lf 123709823778976) (lf 3162443)) (node (lf 125906229436549) (lf 106115557171361) (lf 1639370194458083372) (lf 1179664)))) (node (node (node (node (lf 1409359877) (lf 1294366) (lf 1409359877) (lf 1409359877)) (lf 100617059360903) (lf 15503843527) (lf 140203773452495)) (node (lf 7674566190327676371080) (lf 12819226767) (lf 1843409) (lf 8523849851)) (node (lf 1253401) (lf 9076653868811560468630) (lf 53332690001951) (lf 3490077)) (node (lf 53328528777233) (lf 1564735) (lf 61029942616103) (lf 3490145))) (node (node (node (lf 4764852231) (lf 1490998) (lf 4764852231) (lf 4764852231)) (lf 97318121824421) (lf 181425459019852) (lf 811059)) (node (lf 29139004465171) (lf 11879702673) (lf 12617996333166656798742) (lf 14020088513050138345532)) (node (lf 10404368998033204142098) (lf 136901614280857) (lf 123710025162911) (lf 3309867)) (node (lf 88521223381137) (lf 106115691372719) (lf 66527500754985) (lf 3309933))) (node (node (node (lf 9740061023700435124228) (lf 1884262) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1532079) (lf 15906480325) (lf 1859763)) (node (lf 30238247673875) (lf 12550840499) (lf 14967087323) (lf 1148555360443678910)) (node (lf 8117414157133615939732) (lf 16845856923) (lf 53332555800609) (lf 3359035)) (node (lf 29139809902597) (lf 9371810785588483047582) (lf 1908965) (lf 3506557))) (node (node (node (lf 112710479126669) (lf 139654889193596) (lf 112710479126669) (lf 112710479126669)) (lf 15906218125) (lf 14966972615) (lf 16577781975)) (node (lf 118207768879251) (lf 9002857884217955877012) (lf 139103322218715) (lf 3514795)) (node (lf 8191210140627843072142) (lf 139101174472891) (lf 15436906723) (lf 3342667)) (node (lf 1026919682631049348) (lf 869299194305118384) (lf 16980484301) (lf 100065759117336)))) (node (node (node (node (lf 10000343173) (lf 126454441230366) (lf 10000343173) (lf 10000343173)) (lf 1035923583082487942) (lf 127008023109831) (lf 16040960209)) (node (lf 7674638256168252833928) (lf 35737416622121) (lf 6107619411) (lf 8523833403)) (node (lf 10330320810210796666888) (lf 136901614297269) (lf 52232909938719) (lf 3178789)) (node (lf 53330676293657) (lf 35738356211759) (lf 13208337187768711561254) (lf 3391845))) (node (node (node (lf 11208302727) (lf 136351656640566) (lf 11208302727) (lf 11208302727)) (lf 101716168319113) (lf 14631420108) (lf 2056437)) (node (lf 29139004465157) (lf 11879686289) (lf 999917328870719638) (lf 1139548161054703836)) (node (lf 120407060603027) (lf 136901614182553) (lf 140202699612375) (lf 3375413)) (node (lf 123705863938193) (lf 140200686117039) (lf 1621361843598295080) (lf 3244399))) (node (node (node (lf 11342520455) (lf 125358687682646) (lf 11342520455) (lf 11342520455)) (lf 4094042157) (lf 8707854109071898083468) (lf 16712114405)) (node (lf 30238247673863) (lf 12550824083) (lf 14698569883) (lf 9408965512754617893054)) (node (lf 86441664369572614550798358) (lf 68723839311931) (lf 12986944728738332016672) (lf 3473729)) (node (lf 99517413531813) (lf 1441187619047702560) (lf 15638241449) (lf 3408255))) (node (node (lf 918828892453707908) (lf 4228259887) (lf 53331750395921) (lf 8121024600)) (node (lf 100615582834823) (lf 1396149973036711958) (lf 123709890863261) (lf 3244303)) (node (lf 35736342749213) (lf 106115557138605) (lf 13134568226422340206628) (lf 3424599)) (node (lf 56628540153895) (lf 869298094524989600) (lf 139104127590573) (lf 126454038577176)))) (node (node (node (node (lf 13221601413) (lf 100066832859176) (lf 13221601413) (lf 13221601413)) (lf 57727112241189) (lf 14027382921) (lf 130857723297968)) (node (lf 14161191059) (lf 35737416605713) (lf 14430134419) (lf 16980598971)) (node (lf 88520954929301) (lf 101717107875993) (lf 69825364418591) (lf 3408169)) (node (lf 106113677910173) (lf 69823350956079) (lf 9076870068535266394310) (lf 3359079))) (node (node (node (lf 11208417415) (lf 117660629778496) (lf 11208417415) (lf 11208417415)) (lf 8560081976655523119240) (lf 7315529805) (lf 2056439)) (node (lf 99516339626131) (lf 7084346957107568115856) (lf 9076798001593970114710) (lf 9335178535360133824700)) (node (lf 33537051025429) (lf 4228358203) (lf 122609976598687) (lf 3506485)) (node (lf 123708011454617) (lf 140200551866527) (lf 128108608659625) (lf 3252619))) (node (node (node (lf 10268778629) (lf 126458870415456) (lf 10268778629) (lf 10268778629)) (lf 11879686309) (lf 5436465167) (lf 16443547829)) (node (lf 47832446984211) (lf 1387137825643986964) (lf 53332555816989) (lf 3227907)) (node (lf 122606352326811) (lf 68723839311925) (lf 1013431976714698912) (lf 3178821)) (node (lf 125906229469349) (lf 106115691421857) (lf 16712016041) (lf 85771570872336))) (node (node (lf 113810124972175) (lf 7449600047) (lf 15101206735) (lf 8121024600)) (node (lf 118208171532435) (lf 105015777091735) (lf 1135030266232520860) (lf 3408153)) (node (lf 53328528793625) (lf 139101174472877) (lf 130307497435301) (lf 3211609)) (node (lf 10846928735012546469894) (lf 13758931077) (lf 69826438291503) (lf 1277980))))) (node (node (node (node (node (lf 1204359) (lf 138548935098396) (lf 1204359) (lf 1204359)) (lf 100616656707719) (lf 56630687948871) (lf 17114718415)) (node (lf 26940249612297) (lf 12819226791) (lf 14027432081) (lf 136905708339384)) (node (lf 6715326495144419672198) (lf 9076653869361651925142) (lf 69825498701915) (lf 3162395)) (node (lf 35736342732825) (lf 139100905906333) (lf 9003074083391570215076) (lf 3318163))) (node (node (node (lf 1543577607) (lf 126455112319016) (lf 1543577607) (lf 1543577607)) (lf 10920940888539839889416) (lf 127556637982856) (lf 1007715)) (node (lf 1220629) (lf 11879702697) (lf 48934106488855) (lf 1711436586065690716)) (node (lf 828750302635278472) (lf 136902151184565) (lf 123710025195679) (lf 3162411)) (node (lf 106113677910161) (lf 106115691405495) (lf 1908841) (lf 3539303))) (node (node (node (lf 22541666164741) (lf 1753174) (lf 22541666164741) (lf 22541666164741)) (lf 163831125229612) (lf 14832771277) (lf 2056403)) (node (lf 702645114753925252) (lf 3959873587) (lf 1549291054346977304) (lf 1720444884831944766)) (node (lf 121506840682637) (lf 12819325107) (lf 9371950412022486253726) (lf 3473719)) (node (lf 1351717) (lf 7084410014100092207262) (lf 136904835915945) (lf 3391869))) (node (node (node (lf 11342651529) (lf 138553901154406) (lf 11342651529) (lf 11342651529)) (lf 15906218149) (lf 14027448519) (lf 17114783975)) (node (lf 84023517438318590189256710) (lf 9002857885867424759972) (lf 68725718491165) (lf 3350935)) (node (lf 122608365592719) (lf 68723570810909) (lf 1859683) (lf 3195211)) (node (lf 810742502202318980) (lf 106115557105825) (lf 16980484325) (lf 125353990062096)))) (node (node (node (node (lf 4630585349) (lf 117658348077086) (lf 4630585349) (lf 4630585349)) (lf 127005875364007) (lf 15503909063) (lf 140203773452463)) (node (lf 7674638247921714299016) (lf 16040583343) (lf 15101206673) (lf 8389615707)) (node (lf 18143619768341) (lf 106115288719541) (lf 69825498701903) (lf 3359007)) (node (lf 53330676293661) (lf 35738356244535) (lf 61029808136231) (lf 3514795))) (node (node (node (lf 2617434119) (lf 123157516910646) (lf 2617434119) (lf 2617434119)) (lf 101716705222823) (lf 1695949) (lf 679987)) (node (lf 15944596496389) (lf 11879686313) (lf 12617996332616565440534) (lf 1711436585126035516)) (node (lf 10404369013426366930962) (lf 106115288604825) (lf 140202833862863) (lf 3326251)) (node (lf 106113677893785) (lf 106115691372703) (lf 66527500738601) (lf 3342701))) (node (node (node (lf 9731907719) (lf 2031736) (lf 9731907719) (lf 9731907719)) (lf 12483674284) (lf 13758931085) (lf 1728691)) (node (lf 47830433718291) (lf 12148170899) (lf 14832853147) (lf 1148555360443547838)) (node (lf 8117414155484147122316) (lf 9224227824150620029082) (lf 12986944728738600517712) (lf 3375425)) (node (lf 55528894308389) (lf 1581121) (lf 15638241449) (lf 3539325))) (node (node (lf 112710479093893) (lf 8707709976289488437388) (lf 16040714439) (lf 16577781943)) (node (lf 87421443301511) (lf 9002857885867424645268) (lf 123709890977949) (lf 3547567)) (node (lf 8191210140077751713934) (lf 103916399665309) (lf 1876069) (lf 3178833)) (node (lf 1368103) (lf 869299194305118368) (lf 16980484269) (lf 1245208)))) (node (node (node (node (lf 11074084997) (lf 136350046027806) (lf 11074084997) (lf 11074084997)) (lf 1035927981531652230) (lf 127008023044231) (lf 16040960177)) (node (lf 1543675923) (lf 35737416622097) (lf 5839151123) (lf 8255135803)) (node (lf 10330573015638421454868) (lf 106115288719529) (lf 69825364451359) (lf 3195173)) (node (lf 53330676293649) (lf 35738356211743) (lf 128108608413863) (lf 3424613))) (node (node (node (lf 13355786375) (lf 138550679928886) (lf 13355786375) (lf 13355786375)) (lf 101716705222793) (lf 1679437) (lf 2007267)) (node (lf 10182728842672787832836) (lf 12953460905) (lf 1108007568553951382) (lf 1139548161054703804)) (node (lf 120409073885339) (lf 7084382990303170461848) (lf 122610245099679) (lf 3391797)) (node (lf 123708011454621) (lf 140200686117023) (lf 15638257893) (lf 3285391))) (node (node (node (lf 92918464454789) (lf 126458199326806) (lf 92918464454789) (lf 92918464454789)) (lf 7315267629) (lf 5436465223) (lf 16712114357)) (node (lf 47830433718279) (lf 1482805) (lf 9224371956933029675162) (lf 3162371)) (node (lf 86441664369572614550798350) (lf 68723570860085) (lf 12986944727638820388896) (lf 3506497)) (node (lf 95119098552453) (lf 1441187619047604256) (lf 2040041) (lf 3441023))) (node (node (lf 9961593105863934074886) (lf 3288719375) (lf 1513254010252525584) (lf 991336)) (node (lf 118207768879239) (lf 1396146124410372118) (lf 139103322218653) (lf 3178773)) (node (lf 53328528793629) (lf 106115557138589) (lf 13134550210374361710628) (lf 3490135)) (node (lf 56627600613383) (lf 1613893) (lf 1135037413527748780) (lf 136349643374616)))) (node (node (node (node (lf 11074183301) (lf 1376296) (lf 11074183301) (lf 11074183301)) (lf 57727649128487) (lf 15637995657) (lf 1071986469257216176)) (node (lf 10403111059) (lf 35737416572945) (lf 14698569875) (lf 17114816731)) (node (lf 101715631349911) (lf 136901614297257) (lf 69825364353055) (lf 3424553)) (node (lf 123705863954589) (lf 69823350956063) (lf 9076870068535266394278) (lf 3408231))) (node (node (node (lf 13355901063) (lf 125357211287616) (lf 13355901063) (lf 13355901063)) (lf 8560118005452542083208) (lf 5436448781) (lf 2023651)) (node (lf 86321931657349) (lf 1466419) (lf 66526963769431) (lf 1139544861982818492)) (node (lf 51129237069845) (lf 4094124083) (lf 140202699579551) (lf 3522869)) (node (lf 123708011454609) (lf 105015642808479) (lf 16712016103) (lf 3449251))) (node (node (node (lf 11342520453) (lf 136354475212896) (lf 11342520453) (lf 11342520453)) (lf 12685025453) (lf 6375989319) (lf 17114800375)) (node (lf 30238650327047) (lf 1387141674136010772) (lf 68725718605853) (lf 3252619)) (node (lf 88521357582479) (lf 35738221912093) (lf 123709958095008) (lf 3227973)) (node (lf 125905424130181) (lf 106115691389105) (lf 1941613) (lf 86871082516496))) (node (node (lf 927828394321764486) (lf 7449468943) (lf 123709085573265) (lf 136905708437736)) (node (lf 118209782145171) (lf 101717107859607) (lf 1135028616763637916) (lf 3424537)) (node (lf 35736342749201) (lf 139101174472861) (lf 9003074085041039229124) (lf 3227993)) (node (lf 10847144907794660253702) (lf 15369543813) (lf 1648378493358686254) (lf 123155772080156))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21be0ba839707a9 0x21c620385090951 0x21ce42384bf1091 0xc0e18186430615) (w 0xb96172863b05dd 0x1b1a185c2cb060d 0x21de1d288758d1a 0xeae1d583b5049d)) (q (w 0x221dac6290d8d 0x1e5243cc05300ba 0x1dcc25647958f92 0x46443dc6fb0de2) (w 0x1afc31a86ba90fb 0x143426084ac8d77 0x19a429d84b28d7f 0x22063e9877290ff))) (q (q (w 0x1bec441c7d30e81 0xb0408b82f5110b 0x22262888876910f 0x1e2c445c7c90f8d) (w 0x113c225814e911b 0x160c31b8588911f 0x190c326859e8b07 0x190432386ca8b13)) (q (w 0x12ac44086fa9123 0x1b1c31582f49127 0x1bac37687d70e92 0x10d23bac7750eee) (w 0x18bc25548958a4e 0x38c16082f4912f 0x226e34c86b49133 0x3cc44ec669096d)))) (q (q (q (w 0x22863e987d0913f 0x147435586c70f8a 0x3bc00448a38d1a 0x190425d48a581d2) (w 0x14a420584b5896a 0x22a605882da914f 0x1afa455c62f06b6 0x194c44d46bf81a6)) (q (w 0x21442f3884a9137 0x22be31e86b4915b 0x93a458c1a5024d 0x49a1d4c3a90766) (w 0x1a6435c48b38346 0x22de3e48750916b 0x1a2634486330d0d 0x156a45cc7c30ecd))) (q (q (w 0x1f4c3c448bb891a 0x93a45fc7d1117b 0x1efc39c48c1878a 0x231644187349187) (w 0x177434448c785e6 0x19ac1e183069193 0x23362ea857e9197 0x1cd245ec8bd0ee5)) (q (w 0x1e3c3c648cf8de2 0x1cda469c75711a3 0x23442a948d5916e 0x236620784b891af) (w 0x12da46dc6530d05 0x18a436148dd8a5a 0x238634c86b691bf 0x19a429f84110975))))) (q (q (q (q (w 0x238e20884b48977 0x2322472c3990d8d 0x1f4c3a748e78656 0x23ae441874e91d3) (w 0xba2476c5d70d11 0xadc1fa48ef8c86 0x23ce0cc816891e3 0x159247ac74105e5)) (q (w 0xb0416e48f7891a 0x23ee2f386ba91f3 0x213a386c6ed0e19 0x196c41448fd8ca6) (w 0x1cb43c3876a91ff 0x1a0a480c247085a 0xadc1f649038cc6 0x241e2088008920b))) (q (q (w 0x242632d83790d71 0x242e0d183b707e5 0x1cbe12386e70e5d 0x12e2463c8c711f1) (w 0xb0446348f98c72 0x24363358306918f 0x1ae2487c62d0aed 0x93a488c3850cb6)) (q (w 0xe341eb49138bde 0x227e29f889e922b 0x10a248bc0c11051 0x93a48cc427088a) (w 0x1f2439b491b84ba 0x247e2f686ba923b 0x1e3c39e492189f2 0x249620884b89247)))) (q (q (q (w 0xc0a493c2d30011 0xeec12749298402 0x23a647487d08777 0x90a495c32b0d01) (w 0x193c25c492d856e 0x6c40cc8810925f 0x24ce2ef86ba9263 0x1b1a49ac7d30f39)) (q (w 0x179c30d49378d26 0x190432783089273 0x24ee279855a8c83 0x91a49ec66b0611) (w 0x197c341472d8e5a 0x6942998562927f 0x172410582409283 0x244627b89109287))) (q (q (w 0x186a4a2c46f0c21 0x249c1844947889a 0x249e104866f0826 0x11b4266844b0869) (w 0x12aa4a4c5630aca 0x1dcc3e8894b876a 0x1ba43a147738de2 0x224a6c73705ea)) (q (w 0x5024a7c0f701da 0x2294406414189ca 0x254e338830892a3 0x255607a80eb0011) (w 0x176c4abc2b70481 0x6bc1bf83f492b3 0x257647583d492b7 0x1d0417b495f85ee)))))) (q (q (q (q (q (w 0x230c3e549618de2 0xd9c35582db12c7 0x1f2a4b2c0b109ca 0x258c35549678f7e) (w 0x211a4b5c2df12d3 0x18c090496d881e 0xa4c0b883d892df 0x25ce44187c492e3)) (q (w 0x1f141ea854d0d55 0xbcc3a087d30e9e 0xbca2a6c68d0732 0x1a341cc86ab12e6) (w 0x25ce19688288e83 0xc8441649758fde 0xe6417949778fde 0x2fc05c800892f3))) (q (q (w 0xe644ae82f292f7 0x22de45b87c692fb 0xd742a6497f87aa 0x1b34160883b10a6) (w 0x194c1098851050e 0xccc19083350c6a 0x1a2433f897712ea 0x4a22a6c7ef03de)) (q (w 0x1efc3a94977817e 0x19842a649818e3e 0x13042cd85970082 0x1a8c328454d92da) (w 0x260e242842a92db 0x1eca4b4c96905b1 0x1ece2ff842d1172 0x1b2a4c2c39f07ad)))) (q (q (q (w 0x1efc3a249878d32 0x1b1c17987458fae 0x262e3de86dc9313 0x93a4c6c0010e52) (w 0x1efc38f498f8706 0x263e1b8898e8e3f 0x10b4000898b0ed1 0x223644686aa9317)) (q (w 0x12a24c8c2c105b1 0x13c426b44a98a16 0xb0417949938266 0xdcc1c3824e932b) (w 0x265e0e7857686e7 0x1b9245fc8bf0d8d 0xb3c05246e58dce 0xee4131824e8dcf))) (q (q (w 0xb2c18582eb05d2 0x266e16886509333 0x1d243bbc78f0eed 0x267e0e78224933b) (w 0x26524d0c2d1049d 0x1a6c32849a38732 0x269e34686aa934b 0x1a3428883a51311)) (q (w 0x26ae1d383ee9353 0x26b62a888d307a9 0xf524d7c97f0d55 0x26ce16d89b191aa) (w 0x187423385f10869 0x22342a844678c46 0x188c130861a911b 0x26de19883c6936b))))) (q (q (q (q (w 0x1b344dcc6350cfd 0xb041ae895e9377 0x20b4414883b01a2 0xbec109832b0662) (w 0x1a244dd838d050e 0x257e02081ef02fa 0x18724dec99d0959 0xd1c32886550bee)) (q (w 0xcc411783c70496 0x26d42fb4347850e 0xd1c34449bf8c36 0x11b42a1843109a2) (w 0x10414382130d96 0x1a844db8680868f 0xa1c10983470c6a 0x8bc23343478082))) (q (q (w 0x18d434f824f0d02 0x93a4dbc0410426 0x8bc34449c188ce 0x26dc36585391382) (w 0xa1c1098347077a 0x128c35280410a92 0xa041178212868f 0xd1e1a389ba845f)) (q (w 0xd1c4dd82fb0d11 0x16642cd85970cc2 0x14fc4af880c868f 0x166631a86cb108e) (w 0x19fa4afc6a1049d 0x165c33083470b32 0x1aa21a3c7ef0b36 0xd741ec8599916e)))) (q (q (q (w 0x6541ae897c936f 0x267417b49c18582 0x267606c82c1095a 0x165c4e1c6610cfd) (w 0x20a44e0883a938b 0x8241958331105a 0x1bbc38249c183de 0x1aa42ef861c8e0b)) (q (w 0xb6439c86eb0f96 0x1ff40ce83f106a2 0xb044d48965101a 0x84c41682870502) (w 0x73c34681ef0636 0x12443f2419d903e 0x18742ef89b7053e 0x211a375c68d0c46))) (q (q (w 0x1554281850b096e 0x186c37684730f1a 0x26dc1ec85df0eae 0xd7417f86eb0526) (w 0x67441d8337032a 0x212c34689c1103e 0x195c32a882910a6 0x10433089c50c72)) (q (w 0x1fbc2a6859b0b2e 0x165c344419d868e 0x195c495419d833a 0x1b7c36e8000868f) (w 0x153637888f488e7 0xfb236ec6550afd 0x17da36fc2870502 0x1bae30e86230892))))))) (q (q (q (q (q (q (w 0x187a376c0490231 0x268418346f18bbe 0xb9a3c6c20f0e73 0x1bbc39247cb8596) (w 0x1d2e377874a8e4b 0x91a377c6ef0e7d 0x1ca4123473f931a 0x23d631682f28e53)) (q (w 0x93a3b4c7690859 0xdbc127492b86d2 0x4cc26b43818702 0x1cdc3e486fc92cb) (w 0x263613182e88f93 0x16024e0c62b11c9 0x34417c49c78bea 0x272e31586c69393))) (q (q (w 0x1b5e36c86d70001 0xf6236cc3a51391 0x1ee439049c98ea2 0x1542380c7010e43) (w 0x1efc37f49cd8312 0x273e168834e8dff 0x1b324e8c39705f1 0x194c4e249d38d32)) (q (w 0x1a341cc89ae93ab 0x2766059811a93af 0x6764ea819d10a1 0x26524b0c0d112c1) (w 0x18ac35549d592ba 0x1f1c4eec2db13b7 0x1c1a374c6e90e6e 0xd744ea47078f82)))) (q (q (q (w 0x1bc614986f08e6f 0x1f1e381892305b5 0x248e25688bd0aa9 0x1b524eac2b50121) (w 0x1cf44ee49df877a 0x194c42847cd8f9a 0x27863e9871a93bb 0x27124f1c3350d11)) (q (w 0xe5c4ca49c593ba 0x26c64d882d893cb 0xd2e1a6834b0ca1 0xd3621688b90f09) (w 0xf623c2c6a113bd 0xdd449548b9853e 0x84c19a86869257 0x6742cb80410cc2))) (q (q (w 0x1984190868693bf 0x1baa0cec19d0b2e 0xa04352867f0caa 0x27140ce89df0492) (w 0x6762cd85970cc2 0x10410982871375 0x277e46282da938b 0x279e1eb88eb05f1)) (q (w 0x194c32a824b0dd5 0x1b34299867f078e 0x81419889b90d96 0x19842cb822f138a) (w 0x67442480410b36 0x8bc17d89ba845f 0x1a1c2cd85970cc2 0x8be42985970cc2))))) (q (q (q (q (w 0x165e32b83150d01 0x8922cdc52d0ab9 0x61c1ec46878e4a 0xe7c36346eb86c6) (w 0x18b42ba49b98a3a 0x112430e49bb85ba 0xa2404144498c46 0x192412e82e6938b)) (q (w 0x422130c2610d6e 0x20a24f4c0050006 0x183c12749eb8cae 0x1e5e4b387968c1f) (w 0x12ca4b3c5290965 0x12e24f6c49b0a46 0x19c407f89ef893a 0x27ce07f800893e3))) (q (q (w 0x27d61fa825d05c9 0x19c41d8852b0d9d 0xdac1bd824e93ef 0xdee29986ce86d7) (w 0x92c16681e905cd 0xfc020830893f3 0x17ec2fe890093f7 0x27fe2b5859e93fb)) (q (w 0x49a500c5c50d09 0x5c1754a03806a 0x21da502c0c30252 0xaac1f94a078a3a) (w 0xfd41d6836a9413 0xdac4d54a0b87e6 0x282c15982ab049e 0x13cc24185649357)))) (q (q (q (w 0x1ab43cb8574941b 0x1f42356c5e30396 0x177c35b4797919e 0xfd415983a88fa3) (w 0x1ee43d148cf87de 0x283e23e85628f47 0x158a508c52d0ac5 0x1592509c47d0a52)) (q (w 0x27843ce4a1589ea 0x25de02e89768f3b 0x1a123ccc7b90f31 0x16fc34447b98caa) (w 0xeb4159824e93c3 0x285e1f783f5074e 0xc1250cc3a7049d 0xb9250dc66b0762))) (q (q (w 0x84a00ac015002e 0xc061438301007a 0x246a50ec5e70d6d 0xdc2d1491b8506) (w 0xbbc166891a943f 0x1b32177c3f505d2 0x19341734a218c8a 0x19341754a238c6e)) (q (w 0xa143664a258c6e 0x17342468622944f 0x1b9637280009453 0x168a515c52b0969) (w 0x28b62b585b70cda 0x24aa517c2ab1255 0x28c61fa83f3075a 0x8521e5c3430795)))))) (q (q (q (q (q (w 0x1b3418286090c02 0xf041dd4a338cd6 0x28d614583048777 0xb2c18582870611) (w 0x28e62b48592946f 0xf2a51dc66f0615 0x10a21e5c30b146e 0x26341754a3d8826)) (q (w 0x2276295889c931b 0x42e00280030215 0xc0a3acc75b0eb1 0x26641e54a3f8502) (w 0xf2e16582e9146e 0xc2e1d8866b0615 0x10a24ccc95f0d99 0xfca520c48d0b82))) (q (q (w 0x1e82521c1ab0752 0xfec2bf47a18f7e 0xdb412747bf8bd2 0x9341c54a4586fa) (w 0x15ac2ce438b8492 0xeb451f83f2948f 0x1c4e3ad8712947f 0x29023adc68d0d89)) (q (w 0x1a344dc4a498826 0x1b3c304895e9373 0x1e144608a4b8da6 0x285a460c6670c02) (w 0xfd2518ca31145e 0x161a526c3750566 0x1b3a527c6b50c8a 0xef64af824f077a)))) (q (q (q (w 0xbbe1bc82ef07dd 0x1b46368863d0da5 0x165a01dc03b1389 0xc3c18545978cca) (w 0x12ee08084ba8617 0x271a369c0551285 0x198450049438cb2 0x271607189d092bf)) (q (w 0x9824e3c659149d 0x19bc3c642618706 0x1b8e37180008f1b 0x236dc6db0001) (w 0x1c9c12340018dc2 0x91e39582468dc3 0x10b21a0c74d0681 0x1d9c21647278eca))) (q (q (w 0x1d363b5842c8e57 0x18c2216c76d0859 0x1f4c38746318f76 0xd063e983408e1f) (w 0x1c42381c78f0e05 0x1f043d847118f1e 0x1b863e086e08ecb 0x1c5a393c7c10e4d)) (q (w 0x1f0c36d47178f86 0x1cae3e1872a8db7 0x1dfa3afc7bd0ebd 0x1edc3d547678f7a) (w 0x63db80008ed7 0x1d82123c7b7048d 0x1e1c37147618f0e 0x1d363c3874c8dc7))))) (q (q (q (q (w 0xc0a130c65b04c1 0x73c4dd476d8f1a 0x73c48782d88eff 0x1e360298a488f0f) (w 0x1e3e1ad835d100d 0x73416282c30e7d 0x1e1a3d5c2df05b6 0x10aa3c3c91d0f2a)) (q (w 0x1ec62e6848d07fe 0x1ede1cb80e305e9 0x8243ddc66f0b45 0x1f6c3a582f48f7b) (w 0xb041d28a070f83 0x122430d47c381c6 0x9740f647d38bd2 0x82c2e486d3047e))) (q (q (w 0x243e1dd890c8da7 0x26ee24685db0851 0x15dc12b84411201 0xa3c1e349d18aea) (w 0x280634c89870d9e 0x281e1cf83971071 0x22527c2c10f6d 0xd8c3fd4a5181ea)) (q (w 0x11f42ad47fb86ba 0xb044ef889894a7 0xac450c4a55872e 0xac61fa83ef0552) (w 0xaa450cc3ad07e5 0xb9a154c2b1148a 0x27e416682b1803e 0x984141824f13f3)))) (q (q (q (w 0xbbe17783f507de 0x7ce0f981f70e7d 0xbba52bc6990d9d 0x7a2177c3790cb6) (w 0xb9c174801f04ce 0x296635d86b90c92 0x27e616689f905d1 0x24da52dc0cd08e5)) (q (w 0x191c25c49378a0e 0x297e057811a94bb 0x264a530c1f51471 0x264e34d85370936) (w 0xb3c24e80fd0149 0x1be2531c0bd0262 0xebc18346f98002 0x19c4165830f0206))) (q (q (w 0x299e3348a5694cb 0x1ae2534c30f0f95 0x9740f44a6b8d3a 0x29be227807494db) (w 0x21fa538c4510d71 0x14dc21a4a738816 0x29de05486e294eb 0x296a53cc30f060d)) (q (w 0x34417a40d581aa 0x238e08088e294b7 0x12d2080c1011249 0x1a4435549258a7a) (w 0x29f607e800894f7 0x1cc253fc10513e5 0x1dba151c2a30dc2 0x12ca398c4770e4e)))))))) (q (q (q (q (q (q (q (w 0x1d8a3b7c66d081e 0x4c3b1c3f90dca 0xb2c18782e89503 0x2a161e18a569507) (w 0xec41f683751495 0x9543574a87861e 0x29ee1aa8a7a9513 0x1652545c4c50cf9)) (q (w 0x9cc51c40318062 0x118c2c8427384f2 0xde4541445f88be 0xbc0184a838cb6) (w 0x1cce23987328063 0x188a546c43907f1 0xde43e54a8f8c02 0x1eba548c30f0cb6))) (q (q (w 0x103c2ce472f8e5e 0x2a4e30085c10f5f 0x143c2aa845b0d85 0x29e61658a78952b) (w 0x2254bc0230011 0xe441ea40c5818a 0x441134a9986aa 0x2a2612b8a889537)) (q (w 0x8aa54ec67114f1 0x169254fc11b0e02 0xc32550c6690c02 0x34417b4aa38206) (w 0x2a9e3038986954b 0xe0c554c5ef11c1 0x1eb42f24aab8cb6 0x16bc4254aad8e9a)))) (q (q (q (w 0xa643964aaf9516 0x83c2cf4ab1852a 0xacc5254ab38c0a 0x2a1e33583b1150e) (w 0x180425e864b0b39 0x8a255ac5c1081e 0x1b524c0c3d71302 0x2ad42ce83010c8a)) (q (w 0x103c33686011542 0x104408284b88603 0x2abc42746d58ce2 0x2abe3a983d49543) (w 0x56255ac8e90d91 0x270417a4ab78e22 0x292a4e0c8831142 0xeac4cc4ab98756))) (q (q (w 0x1b1a4ccc2b30556 0x17041804abb9142 0xaec0d383f08603 0x29842308594834f) (w 0x11860fa85690b56 0x26642e086010891 0x103c2144abd8c02 0x10d2560c5c1157f)) (q (w 0x2b1623d8ac3890a 0x1b6636c87451111 0x1ada444c97f134d 0xa3c1de497f8d3a) (w 0x299e5558a67130e 0x188a555c5ef0d6d 0x2232563c5f90526 0x19142ce4ac98d1a))))) (q (q (q (q (w 0xf145254acb8d96 0x13941b189ae959b 0x16662cc83d4935f 0x2b3e28785070e99) (w 0x141e28785070ed1 0x20322a6c54d0e35 0x1542568c8530a7e 0x1c0c08a48d391a6)) (q (w 0x232e08188ca95a7 0x93a380c7010231 0x1bea56ac2b30556 0x102c21a496192c2) (w 0x1d3c44182f495af 0xe5c28889c095b3 0x2b761fe842a95b7 0x22dc1ec4adf890e))) (q (q (w 0x2b8e20784b495c3 0x2b96205853d0965 0x2b9e48c8403084d 0x84a4e0c3991381) (w 0x2ba62d1859d0516 0x10a256fc05915bd 0x1082575c04f0922 0x1082576c4290032)) (q (w 0x126c21a4aef8806 0x2bce0fa89e695e3 0x1a124c0c1f51301 0xac41744af58bae) (w 0x1f461a887d08563 0x2bde33185d70cfd 0x12d2550caa10cae 0x2257cc411020a)))) (q (q (q (w 0x1a343614afb893a 0x232e16588ca95fb 0x1b3257fc607137d 0x1ec0484b018c12) (w 0xf14366407b855a 0x2a8442340918c12 0x2c0e32f867e9543 0x2c16068839705e9)) (q (w 0xbda22fc45f0aa9 0x1ca437180d503f6 0x115c2c84b078e5a 0x12ca22fc45f08b6) (w 0x19a45494b098a6a 0x1674117859e9527 0x1aa2117c65f0d82 0x10c427e4b0b86ba))) (q (q (w 0x14c450744fd8a02 0x5a414680808a03 0x5a6219852702d6 0xf261e4824d0799) (w 0x4a21e6c46d0831 0x27d2586c05d0186 0x274a4fac3ab06ea 0x179c35a4b0f8cd6)) (q (w 0x291456a8a189623 0x266250bca1706da 0x2372589c6670c02 0xd450f4b1581e6) (w 0x2c5e2f48582943f 0x49258cc5e90c49 0x12aa58dc309006a 0x22f42554b1d8c52)))))) (q (q (q (q (q (w 0x3e425b48bd8aa2 0x3e432084b8963f 0x2c862e887b88c83 0xfba077c0ef024d) (w 0x4a2591ca4d0756 0x22f2592c1230066 0x1602593c88d0c52 0x167a594c5eb03c6)) (q (w 0x1602595c59d033a 0xa3c51a4b2d8ad6 0x2cbe01e8214946b 0x85245fc8bf0aa1) (w 0x12343124b318502 0xaa60df82a89667 0x136c28284951179 0xd8454483d8917b))) (q (q (w 0x2cd62948a529513 0x23c259bc48d0ac5 0x6242ab4b398646 0x2cf605881169677) (w 0x1dd259fc195022d 0x1b425a0c50b0732 0x124c2b04b438c12 0x2d16206859c8927)) (q (w 0x1b2a306c6670c1a 0x1eba5a3c6670c02 0x19c19c4b498cda 0x1b425a5c1210246) (w 0x1aea5a6c6070a5e 0x19c0924b4f86fe 0x236633688d896a3 0x2d4e207848d15d9)))) (q (q (q (w 0x2d5630385410da1 0x17b4577caed15dd 0x1e6a5abcb33091a 0x1a6404846878d0e) (w 0x11fe23f856296b3 0x12e25adc6ef0f35 0x6844b74b5d8816 0x25be19682e88343)) (q (w 0x296a5afc5d71605 0x17144e14a5b8582 0x2d8e56c83d496c3 0x24625b2c29f07ad) (w 0x25ba5b3c40f0b8a 0x1a34472496f8cae 0x2da6199868891cb 0x296a2dcc5b91385))) (q (q (w 0x6a42b149c3874a 0x12cc01f84b696d7 0x2dbe388874896db 0x194c5b8c6630cfd) (w 0x12d42348af096e7 0x198c21489190972 0x1602578c035007a 0x2bc42d14b758bce)) (q (w 0x2dde01e84b895e3 0x18dc32a8a1f15cd 0xc2e284130cfe 0x140c2ad4b798cc2) (w 0x2df6244843496f7 0x1e9e3d3874b12f1 0x24625bfc2c105b5 0x185c1f84b818822))))) (q (q (q (q (w 0x2e1629e88e29707 0xbd25c3c6591621 0xf525b7c15516de 0x257452d4b89830e) (w 0x2e3629688e29717 0xf525c7c52b166d 0x14ac2ad4b9182f6 0x2e562d486749727)) (q (w 0x18824bfc5e712fd 0x1743d84b978506 0x287632c8a1c9733 0x1b425cdc39907a5) (w 0x16925cec46908d6 0xbd25cfc66d081e 0x2daa5d0c2c10732 0x171c3424b6b8a66))) (q (q (w 0x2e9624e88d89747 0x103c3318af115d1 0xe1447d4af18b8a 0x1a641c28a1c974f) (w 0x2eae23d86229753 0x2eb6312846b0c39 0xf525d7c2c11151 0x11a42114bb1831e)) (q (w 0x2ece07b84b500a6 0x1ee25cecb9d0c41 0x126c25b4bb58642 0x2ee6246842a976f) (w 0x3d45ddc053024d 0x2c6e07a8b1a977b 0x2c425dfc6710619 0xc22588c6590d32)))) (q (q (q (w 0x840924bc18412 0x10c42a240198032 0x19942e88bb49787 0xb2c32e82ea976b) (w 0x2a9e2978aa6978b 0x29624f81350149 0x100a5e3c35d07a9 0x2f262108aed089a)) (q (w 0x2bfe217847d15fd 0x225e5c89705ed 0x2bea5e6c0bb0186 0x19b425a84b7082e) (w 0x1d042a5898895f7 0x152e1cc868d12fa 0x10625e7c66f0609 0x1084215846f006e))) (q (q (w 0x2f4e010840297a3 0x266a5eac6670b39 0x199c2d2499b8cde 0x8c0f34bd78c02) (w 0x165413d81fc97b3 0xc7c46441fd8b22 0x2f7623c8b7c97b7 0xbd2587c3bb161d)) (q (w 0x220444180d9112e 0x2f861a1824e97bf 0x2f8e35c86b504d6 0x2c220b9c1731679) (w 0x1aaa584c6690936 0xdfc35b4b3d86ca 0x252a5f2c6370c8a 0x19e25f3c3990a16))))))) (q (q (q (q (q (q (w 0x5d41ea4be98986 0x27fe10789fe97d7 0x12aa516c40f1459 0x15ac54948df91be) (w 0x2fbe247842a97db 0x19e25f8c4c50cf1 0x15ac3d74bf3897e 0x195c19689028f5f)) (q (w 0x2fde3a286c497eb 0x2fe6346850b0d85 0x2822193c32711d9 0x2c8c526892b0756) (w 0x2eae3038baa9647 0x8ba5fdc1d70485 0xb44182422f8c02 0x199418f868497fb))) (q (q (w 0x24ce1a8893297ff 0x2912600c4f70d71 0x11a42b24c038c12 0x301e1cf83d4980b) (w 0x12a2275c43b09d5 0x115e54a84570c52 0x8ba254c66f13fd 0x25c42b2422f8b7e)) (q (w 0x3b45d246299666 0x1894235861092e3 0x122431249ff8c3a 0x112c5e94a958bda) (w 0x302632988e097a7 0x2372595c6611655 0x197c36748dd8cc6 0x25fe32c897e9817)))) (q (q (q (w 0x28c2320c6710c81 0xc3694a31861e 0x26be0c789ae8da7 0x296255ec6671579) (w 0x18fc2d24a598cb6 0x16ac53045a18b42 0x1b4e02a86d28b4b 0x2b9a530c66914cd)) (q (w 0x2182533c4270042 0x27ba606c5ad0b5e 0x75454849ef8136 0x265e2b48996981f) (w 0x2e9a057c0af14ed 0xc439f4a7789ee 0xb6413a833d012e 0x265417b822505ba))) (q (q (w 0xb043a587250dde 0x95416c473f83ea 0x1c94377873f044a 0x89212ac1f50582) (w 0x16ac139827d0a9a 0x1b8a139c5a503ea 0xbdc0098031012e 0x1e5444182dd0aee)) (q (w 0xb0438e871b123a 0x7d42d581cf0ad2 0x95400682dc84fb 0xfe212ac2c10dde) (w 0x15dc2ba800f0882 0x9f411382550f36 0x7d42d5872d0ec2 0x73c16082730ad2))))) (q (q (q (q (w 0x1a5c24c863084e7 0x1da43af83f884fb 0x1d8a2a6c4410933 0x95c139854d04fa) (w 0x1e6c2bb85750882 0xa4112846104aa 0x7d42d58595044e 0x11411340298ad2)) (q (w 0x113435d41f783ee 0x220c4408bca84ab 0x1106196868884fb 0x15da230c5d917fd) (w 0x2a122a6c2dd16b6 0x1ccc15045778cd6 0xcf419f82f28543 0xcfe47a8592867b))) (q (q (w 0xe0e2f783830d75 0x3222cac0cf0955 0x12f2064c0070006 0xbda318c6690936) (w 0x48a06ec0dd0592 0x2162164c0ed0176 0x206a34bc5110a1a 0x1a5e34b880f0a16)) (q (w 0x1cce3ef818d0ff1 0x1ccc0bb81810fb9 0xb041ae854a82ef 0x152e602855e8303) (w 0x1cce24484f50ac1 0xf4a39fc7950efd 0x1d7e1cc82c115b2 0x534146826917c1)))) (q (q (q (w 0x52e0b588f30296 0xbd4179802f01cd 0xcc01b84b481cf 0x14b407e8afa84d3) (w 0x103c4f64761800a 0x144c36147638cda 0x5ec08c45138d26 0x10ec2a847dd81a6)) (q (w 0xe7c5c8443b8aaa 0x216608188dc901f 0x24043b8829d08ed 0x60c4d9429d8e56) (w 0x11de1cf85111396 0x1634371871903fd 0x268c04b80df04f6 0x7fe44185111382))) (q (q (w 0x1dc6416831d0fdd 0x19c09280f910e5 0x1dc42a487ef105a 0x213c33c867703fe) (w 0x86405385110d92 0x11dc1ea874f0022 0x213a0ffc183073e 0x7fe0ff877197e2)) (q (w 0x5540ab802b0dc9 0x13ac05a813f015a 0x116c21687270f06 0x1c3c2a885550876) (w 0x13ae3ab88d10e9e 0x272c0ff88c305b1 0x60c557839f0a22 0x13342a241ff873e)))))) (q (q (q (q (q (w 0x212c33787ae9187 0x20b42a4884d10e6 0x169c2d6821d132a 0x1eba10ec1cf0cee) (w 0x87442747af8b76 0x17e40c184eb103e 0x144449b88750d92 0xb643a78883073e)) (q (w 0x7fc1ea8751123a 0xe7c28889cb0306 0x118441641ff88ee 0x72440f88510ca6) (w 0x4bc13f870b048e 0x44452d815502b2 0x14441cf80ab0162 0x1dac3c0421d8306))) (q (q (w 0x1fb2123c4c90b6a 0x2ed43f54461866a 0x1a223f6c825103a 0x1fb42ec8bff08c2) (w 0x2640aa44618ca6 0x1c1c37b4099812e 0x1182383c0b7025e 0x1a5437081d10392)) (q (w 0x60c0ac827f0d8e 0x1186288839f0d92 0x1da3f6c6730991 0x11cc37a876908ea) (w 0x1dec3f684af005a 0x1c1c09f855308c2 0x5540ac827f08ca 0x220400883b515b6)))) (q (q (q (w 0x87442881830132 0x1b2449b870f1106 0x144443a86c70d2a 0x16d40fe4077873e) (w 0x1ca42ff81d10392 0x16c411441598f6a 0x1ea438a81d383a6 0x73c2d9857283fb)) (q (w 0x9e413d81fd0453 0x12c0ac82450bfa 0x2a343b4843d08ea 0x1ea43ae86f308b6) (w 0x1da423281568097 0x12c2a984e3027e 0x38423986e30e32 0x1b244e587b7094e))) (q (q (w 0x1b1c34a8627126e 0x60c04c86f7016e 0x1324008839f0a22 0x1a5410e86730ef6) (w 0x1b2443a89370d8e 0x74a025c39f0a22 0x9142fe82790452 0x724123803082b3)) (q (w 0x56439485ff03a2 0x1e043b387170ed6 0x10f421c84c90efa 0x4fc2a9845b0e4e) (w 0x9c01581570e0e 0x1d9436b80e1005e 0x19cc31380770096 0x60c04c89350022))))) (q (q (q (q (w 0x24dc3878883043a 0x21d436386950d92 0x1c7c468839f0a22 0x1d443a987570f2a) (w 0xe7c0c183d50e9e 0x272c4d881ff08ee 0x9e1cf85110306 0x11dc01384eb07a9)) (q (w 0x1b240c18875126e 0xf52013c511073e 0x9c015c7db0eb2 0x187a013c183073e) (w 0x1bca025c26704ba 0x261a026c04d0dae 0x121430d40778cbe 0x2fdc4ca40998bda))) (q (q (w 0x3860fc85fd0746 0x127433880ff096d 0x55e2258254827f 0x1adc35d869b09f5) (w 0x74e0e782dc82b3 0x220fecc0313a5 0x5c11d41ff80be 0x2c43fe421d8482)) (q (w 0x91e1898a368453 0x956393878309d1 0xe2213dc3251619 0x1f2a13fc249049a) (w 0x8044d043898622 0x1ca1dac303121e 0x23ac437443984da 0x2f0222dc39705ea)))) (q (q (q (w 0x36417a44618cde 0x3e418442f58582 0x49c04d812888cb 0x11de0fa899488eb) (w 0x1b1443a851713f9 0x12be3318b20894f 0xb7a264c65f0d99 0x96c13944e9839e)) (q (w 0xb0423b82d90742 0x1c6c49a8883123a 0x73c38e87950aea 0xc1a12dc5ab0ad2) (w 0x15d2275c305165e 0x1c0c0b945538d0e 0x89612d82248ae7 0x15fa2d8c0d90959))) (q (q (w 0x48a2d9c58117b2 0xf450145b581d2 0x17fe07c81268bfb 0x1a1e2858b410959) (w 0x1a560d6897b0241 0xf4a379c0f11161 0x18ec18246f591aa 0x7d40e782248e0f)) (q (w 0x18c21442258b56 0xb0c16281f28e1f 0x1c56248861a83e7 0xdea38bc19507ad) (w 0x12d238cc66b0786 0x190c173471b81e6 0x1045bb42e78c66 0x267c3ce8a388e3f))))))))) (q (q (q (q (q (q (q (q (w 0x1d964ae82f48e4f 0x1a123b3c68d0d51 0x1f04364476b8cc6 0x3641cc8b41112e) (w 0x26223bdc50b0982 0x2d0434388970b1e 0xe643bd84c10a16 0x234c1ec458f81b2)) (q (w 0x1e0644b87c08d0f 0x36447287838eea 0x73c16c479d8732 0x1ed61cc89808f53) (w 0xb622d8c50b0b61 0x17ec36147c18586 0x1b8c558450f8a1e 0x72c14c822a8f97))) (q (q (w 0x33c06b86e48397 0x20760ca8bc68fdb 0x1cb2469c4e51399 0x2d3a46ac39d0726) (w 0x106c2c148f389ee 0x18e425b441f883e 0x189e313859291eb 0x143407188970f6d)) (q (w 0x265410d82d8926f 0x1d643a586ef07a6 0x39e37c80e68437 0x12e438f840f0429) (w 0x25760cb8b648df3 0x10d24c0c5e30d51 0x2736277899f89ea 0x2a0c548801f018d)))) (q (q (q (w 0x27b61bc8a58818f 0x280e0e7835b05bd 0x10824c0c3611301 0x28e62e08a37891a) (w 0x2a162f385cd0c49 0xc1a49ec3131279 0x168a546c3190762 0xeb41274aaf8422)) (q (w 0x2b6e1838ad9874e 0x24f254dc00d1535 0x17045eb493d8596 0x18042b58bd4965f) (w 0x19ac5464b4f8b6e 0x2d960d888f6951b 0x160a5bbc66b0619 0x1f025c8c5e70b9a))) (q (q (w 0xc9417247c186ae 0x2d9627b8b64974f 0x15fa3fcc1a50ff1 0x27d41f74bb58b6e) (w 0x2ed24fac325037a 0xe543964bb58ad6 0x22c603188b09783 0x2ee25e5c4790869)) (q (w 0x16025eac0670bb6 0x173c0ec8bd78bd6 0x19ac1dd8a4a97b3 0x291415b8a1897c3) (w 0xf145a14a1991e2 0x2fde2b48574878b 0x2ffe32182cd1401 0x252477c63311dd))))) (q (q (q (q (w 0xd643964c038922 0x19c4dd435386a6 0x24c43fc87fe980b 0x1ffe2ed8b328ff3) (w 0x24c615c85db0481 0x304615382af049d 0x5ca609c5db047a 0x7741c4417381a6)) (q (w 0xee412743898cba 0x11bc3654c15877e 0xed260bc41908da 0x182431143b58776) (w 0x1894142898e9833 0x17b424280990d6e 0x98c35d4c1b8cb6 0x4c6098814a983b))) (q (q (w 0x245205ec0bd0189 0x176c31140c58526 0x74416c414b891a 0x19343de491586b2) (w 0x24b2230c5c908c2 0x4c23dec1dd0baa 0x11f42b040e981d2 0x8740f6823a8263)) (q (w 0x118649384608ac3 0xdaa493cad507e1 0xa964788a0b054a 0x108a478c0fb0011) (w 0x2402505c48307fa 0x1944984c1f84a2 0x3086302859e9263 0x5a2098c5310261)))) (q (q (q (w 0x182c31041698272 0x179c2e785809847 0x309e2fa824e984b 0x30a62e4841314cd) (w 0x306060838105c9 0x302a1c0c6611745 0x2b341de4ba3876e 0xa960db82a4959b)) (q (w 0x160a00cc10b0031 0x13ea085c5e907f6 0x7741734c0b899a 0x556095815485cf) (w 0x30ae27684f30869 0x45a616c5f90b41 0x30c616f8c2f8f92 0x85a4fdc9fb0011))) (q (q (w 0x174c3dc4c338502 0x1cbe39785e48ba7 0x1234602894917a9 0x2f5624286248f73) (w 0x10d2152c3170549 0xcd44644c058a4a 0x30de0bd8116986b 0x1a2261ccbc91665)) (q (w 0x101c4c54c3b8b8e 0x14cc59b498b8812 0x10146164c3d833e 0xb443078588985b) (w 0xe3c5e04589979e 0x2f06610824e8c1f 0xadc2f78ad907d9 0x2a542014c3f862e)))))) (q (q (q (q (q (w 0x108411a8237184a 0x8d624689bb15da 0xa2612c0d3186d 0x1e6c3c98725126a) (w 0xb042b481cf0aea 0x64e0c986ec8f27 0x1dfa376c5f91655 0x19fa3bfc2df1266)) (q (w 0x180c2d049338ba2 0x31062018424986f 0x1612621c6030c45 0x168a622c3ff03ca) (w 0x2eb421a4c47807a 0x15fc34d8ad507f6 0x2dd632c8b74975b 0x28744bf86451759))) (q (q (w 0x1db25d6c5e70cb2 0x28fa624cad901d6 0x2eb2078c1a301e2 0x303c56c4a3f8b9a) (w 0x2a162468a84975b 0x158618b82010ac1 0x2b523e4c7c905bd 0x103461b4c4b92fe)) (q (w 0x310e23d8c42986f 0x135a614c0551851 0x4de31c8635026e 0x18725a2c6031689) (w 0x18245874c4d8502 0x2fda1c3c373070e 0x182c30d4bf78b56 0x31361458c4c8c17)))) (q (q (q (w 0x1602627c8e91395 0x18fc50e85b304c6 0x172c2f386590c7a 0x1a6c27886bc98a3) (w 0x30b60f78c2c8d7b 0x1b1c361839313f9 0x1a74559824e8d87 0x30540b64c538c8a)) (q (w 0x2cb62db8b2c82db 0x1a0e33283210d05 0x2a7e0248191153d 0x2022613c69d184d) (w 0x11408c4a07940e 0x315e0d8856498ab 0xdcc35c8c270d75 0x17d460e8942984f))) (q (q (w 0x250e27b8c268beb 0xb62602cc050abd 0x7c2c241c98392 0x7e02e83ff0242) (w 0x26ca4e5c8a11395 0x13542504c1d989e 0xb444cd834f0146 0x128600e8a6e8147)) (q (w 0x18c221cc4530871 0x19b43d744d58a6a 0x42e2e6810a8c63 0x16e23d7c5c1186d) (w 0x16ac4cb45b98caa 0x6ee0dd8492932f 0x24ca4cdc6531801 0x197462249338caa))))) (q (q (q (q (w 0x2ace3378ab294df 0x29825a2c5c11689 0x13042d84a618a7e 0x1ef619187bc8b63) (w 0x5a24d5c1b71355 0xc5c50c4169800e 0x250e32c89429433 0x2d5a5ffc2cb17fd)) (q (w 0x16ac3934b57950a 0x1e4e2d587928e4f 0x3122014c1cf0051 0x2e40744c018632) (w 0x19f6261867c81d3 0x2d8211ac5db0469 0x13dc52c4c278ca6 0x1a744894385870a))) (q (q (w 0xdcc489c6b90d76 0x177c5e8861a986f 0x11da622cbf707ee 0x1c840144c49918a) (w 0xc6c46d4c4f926a 0x29c44704c598cca 0x310c140821291c3 0x285a538c5c10f5e)) (q (w 0x2f4c2114c5b8632 0x152c6024bd38252 0x30ac2978a0e980b 0x30741ea452f980a) (w 0xa0c26686d0941f 0x173460d861d09f6 0x18245d48b870bce 0x2ea634c8a1d131e)))) (q (q (q (w 0x1c5e38b8bdf0e9d 0x2e825efc6531605 0x16a44134c058e96 0x2172412cc0d104a) (w 0x1fd2411c8230b5a 0x186a3f5c7eb0b5a 0x2874246898f0c12 0x1fd62f386991752)) (q (w 0x209e31f864d060d 0x15ac59682630b65 0x4ee09d84d684c7 0x196c4c78a6b049d) (w 0x191431b86b890bb 0x2ea60d880c894d7 0x207a60dc4f10869 0x34c44944e989d2))) (q (q (w 0x1e543bf4c1d984a 0x45a3bfc1cf123a 0x30bc16e48939126 0x224a16ec2c5019e) (w 0x45a449c497019e 0x247439f487b90f6 0x23f45b0884e8e7f 0x1cfe2d7873e984b)) (q (w 0x1592612cbe91849 0x30943f7448b8916 0xa0e141824e985f 0x189262ec39f141d) (w 0x1ff262fc2b7187e 0x30b446f44f789ee 0xf622d8c5b104fa 0x94e1ac82df04a6))))))) (q (q (q (q (q (q (w 0x36444088a10b61 0x10dc48045b18a16 0x30b606b8c5491bf 0x2f9e06c84c117cd) (w 0xf641ea83931561 0x1de2a0807698ab 0x150621784310a85 0x2da24ac4950955)) (q (w 0x265205bc6d70dee 0x2320f8c3a303e2 0x11ac21a407980f2 0x1964596408d888a) (w 0x111637a87a88747 0x1ea2255c1b10ff9 0x73c2a946d78582 0x18942f78ad88aa7))) (q (q (w 0xb1454046f587da 0x2d401442c585be 0x247439087a303a6 0x1bde16087430e8e) (w 0x307437e891d1155 0x150a0b9c0b102e6 0x19c4ac4543973a 0x1f1c08b48ab865e)) (q (w 0xb0406c81890162 0x220444b82da8313 0x45c37e86fb123a 0x179c2db82628f8f) (w 0x1f1e05887c684c7 0x38c17a85730e91 0x38c4de87b68ae7 0xc8c1f647b78582)))) (q (q (q (w 0x3640c949bd856e 0x220c4408936965b 0xdf41d581fc926f 0xeac2f78c0883fb) (w 0x18825cec65f03fa 0x23a60ec5ef04be 0x92c1e34c6180ea 0x181c03b424b8492)) (q (w 0x1bbc54d81d280ef 0x1e4c5fb879b0e4a 0x7d416085ab039e 0x1e4e18d88ec878f) (w 0x1ea254dc6451439 0x1f4616083c70fa2 0x2c0a3e4c7c90235 0x2c43bf4c638b96))) (q (q (w 0x2d6e5ad82de98cb 0x308a633c4710c41 0xdb61b68a4515aa 0x23a5a3c525168d) (w 0x291448944a18942 0x176c23d86f49227 0x176c2b046f5856e 0xb9a2b0c249056e)) (q (w 0xbd2173c3790646 0x184431049df93be 0x31a60de8c5a9847 0xdb21c1c38310b9) (w 0x17b421a485d88fa 0x1f4662487d098d7 0xf5a3dcc1bd0f71 0x177c5fb43d7852a))))) (q (q (q (q (w 0x1dd43c0894a9893 0x310a3bac3a501c6 0xe741eb47818b82 0x252e156824e87af) (w 0x3c2621c0a705bd 0x8445e740f18632 0x1ea416287868423 0x11c3f642c5839e)) (q (w 0x297e0238a5e979f 0x74a4ecc04713b1 0xa641ec4c6d9502 0xa4c312435f86be) (w 0x2cc05586e498df 0xde45d689bc98e3 0x21042d4883e975b 0x6e00d81e698e7))) (q (q (w 0x108263ac0d91741 0x1dd263bc42b006e 0xd6c5f547758a3a 0x147407189c097d7) (w 0x31ee055889298f3 0x12b263ec0b30dc5 0x165263fc0d70812 0x6d42494497892e)) (q (w 0x16561498b9a8927 0x2da4e7c3a7139d 0xf1c4324097812e 0x102443e4c8190d2) (w 0x2c72022c0d7008a 0x130406c858f1682 0x1e1c4e444098a16 0x272629584b28b1f)))) (q (q (q (w 0x2c7620785c90b45 0x1b3a5a0c35d0b31 0x14ac3448c8385fa 0x180c5234c858ce2) (w 0x321e31c84b2948f 0x2d060bd839f1681 0x1672644caed0011 0xc6c3444c8b8b8a)) (q (w 0x13941b3888c991b 0x1214308804a991f 0x2da025c249085e 0x3246239876909be) (w 0x29344678a2f1485 0x28be27688ba919f 0x290e2d48b871095 0x1f7a526c3171251))) (q (q (w 0x1f8a3efc19102f6 0x1f7e3ef880b02f2 0x1c1a3f1c523145d 0x15ec0f647078c66) (w 0x15822bdc2410472 0x18cc35c8a45170e 0x158634d84ed1212 0xb4c2bd80550211)) (q (w 0x804494830513d2 0xdf41ee83e7148a 0x15ee48486b90d6a 0x19f46178a431099) (w 0x242647e87ef108e 0x6f43f1869b09da 0x290e3f1884693d3 0x213440f85ad0cf9)))))) (q (q (q (q (q (w 0x324e4278c2f0fde 0x13b44f4857b1486 0x6f40d587e30d36 0x6f4649457b98b2) (w 0x31642bd8561108e 0x242435c45618fc6 0x13b40de856107ca 0x23da2b0c69b0fc6)) (q (w 0x1fba276c56109da 0x15ee423856197d2 0xbbe50c830f05dd 0x15862b08c59109d) (w 0x1ae650e85e710b9 0x78c56c8c4b07d9 0x21761878a9106f2 0x1564423813f018d))) (q (q (w 0x2174177838513da 0x852177c561061e 0x2b6c184824911b2 0x1c338849d01fe) (w 0xe162b0884705a6 0x2b6c18482490df1 0x2c44d587fc8df3 0x1c8e3918703022a)) (q (w 0x30ac42ec40b0965 0x2b642f786bb0ab2 0x7bc50b870707ba 0x20340bc8723044e) (w 0x73c37c80cb0206 0x207c42585af0092 0x23fc42387ef0fca 0x18cc31c863b11fa)))) (q (q (q (w 0x213237cc2a90ac2 0x74c61581f30f5e 0x45437e891d0efe 0xa6c4d587fd0162) (w 0x1f9402487230456 0x7bc2d781cf0552 0x5e40058723044e 0x40c082880d0012)) (q (w 0xaa43f280490196 0x1ff2005c5af039e 0x229c4d58c2b18ca 0x2b6214dc5af0e3a) (w 0xc0c32483dd1556 0x89c0f78a170612 0x213c2d7800b0536 0x19c44818049039e))) (q (q (w 0x1f9440f884b1052 0xbbc2b088470fde 0x2e37c83850552 0x10d450683e5123d) (w 0x1cfc37e429b966a 0x1adc02485df022a 0xf9432386390fca 0x32c2598171037e)) (q (w 0x11e4453840b0ac6 0x13dc61580b10a52 0x20a442786710536 0x211c3f7881f1096) (w 0x1584177800b0636 0xdf400d400b89da 0x17cc22a86bb138e 0x10d200dc48307f6))))) (q (q (q (q (w 0x1ae200dc01b166a 0x14a420584b30c8e 0x19c4276801b1856 0x2c2b082ef108e) (w 0x55c37a84348017 0x7fa00dc31709da 0x11e4205842315f2 0x1aea0ffc529027e)) (q (w 0x6c0ff8c2b187e 0x45402189588037 0xafc16d873d0e06 0x80449483050196) (w 0x6c1a883dd148a 0x1ff433888290162 0xc5c50c8171054a 0x31c07f8ada8037))) (q (q (w 0xa9400d82cb181e 0xc5c42387ef0ce2 0x2912005c5610016 0x6e18b83dd1252) (w 0x3222063c52910b9 0x11e42058af9027e 0x31a400541ff8a52 0xa6e33489868017)) (q (w 0x22ba154c52908fd 0x18cc64342bf8c66 0xc1633489c885df 0x284c3f18a0d0869) (w 0x1f8c21a4385837a 0x10a42e6840287bb 0x10d429482690846 0x1f8c56b800917ba)))) (q (q (q (w 0x270c3bf874284d3 0x20343fe884b0162 0x1fbc414881f105a 0xf9c0f6823910a6) (w 0xfec1be83e506f2 0x246421185a702ae 0xe140058033007a 0x6dc0d5848309e6)) (q (w 0x29720abc411141a 0x23e435a41ed8c7a 0x17b40f6c1ed057e 0x24279841102ae) (w 0xc083415784d2 0x12e426885448473 0xd9c5d74269896a 0xf9e262884e857f))) (q (q (w 0x72223fc3191355 0xa5c39841c986ca 0x134655d874e852f 0x9a276c35b004d) (w 0xc84476456186ba 0x2c6c5d485fc8be7 0xc1c1848287042a 0x199461a86830c76)) (q (w 0x64445c42878642 0x1ae616089de8d07 0x19b44b8871f1911 0x195463146f5881e) (w 0xe8e2f383a28df3 0x148212ac44304a9 0xccc476434d869a 0x1cd4627873a8a43)))))))) (q (q (q (q (q (q (q (w 0xcc446447078582 0x1cfe0d58a108e47 0x2c722afc4470abd 0xd745b1477f8cda) (w 0x246c1fa485d8582 0x14a45b643ef87de 0x23e62918b6c915f 0x286a481c0d10325)) (q (w 0xb2c187830b007a 0x13e02780789213 0x1e62e2840d15dd 0x247444589db0f51) (w 0x22e60cb88b89253 0x117e2b485ab08bd 0x271e05581cf05b9 0x291a380c7010455))) (q (q (w 0x99c4ff49c9882a 0x2c824edc24904ba 0x2eda4efc6650636 0xd744d849e98a6e) (w 0x26864d08ada93db 0x259a521cc4715d1 0x256220ac66d082a 0xd9c16f4959862e)) (q (w 0x66407449678162 0x256030809481d3 0x291e1b1818b07b1 0x28e252ec523176d) (w 0x175c5b94a39881e 0x61c05889b29557 0x118c3624abb8582 0xbc4508c9111ca)))) (q (q (q (w 0x139c3a78011015a 0xf544f689b316c6 0x1a34160897d13ae 0x2b6e1b183991576) (w 0x18d431c8c851139 0x17c45ea4b1b9606 0x17a42e78624963b 0x2ebe07684b89753)) (q (w 0x482564c50b1591 0xe7c44440bf817e 0x2f56147824e8243 0x7bc202892f0619) (w 0x1d3a202c5930b22 0x1e8419f45919382 0x18dc117433f8e96 0x5ec4c2459396c2))) (q (q (w 0x26161988c3a925f 0x1894311826b17a9 0xaac30849c18686 0x2884595461b8c36) (w 0x186c3124a218cbe 0x1f6c19f87d68c37 0x18dc342433f8d8a 0x21d25eac6611656)) (q (w 0x121458c47838f06 0xaac5228c4a9633 0x272633689c8981f 0x12f261dc5e91769) (w 0x2c7a61fc1030ce2 0x224443f4b1f8ce2 0x22461cc86c490ff 0x311e33180f3176d))))) (q (q (q (q (w 0x28fa438c8711201 0x3cc0d04c4b948a 0x318e54b8426989f 0x11525e1c42f1785) (w 0xa6a037c3fd00de 0x272214dc6070a76 0x19a455c49c98b6e 0xb4c07f83089573)) (q (w 0xdac1f54c658ce2 0x2f8c147898687d7 0x20a4c3c6990d9e 0xe644ae428d851a) (w 0x2f8e3468c8e92bb 0x23c04981ad00e9 0x2354221874c8127 0x1b1435486ab0a32))) (q (q (w 0x22843e7851315fa 0x6b634687350dde 0x188c36586a11821 0x25c42078c628a27) (w 0x1a8607988b28a33 0x1554450888108ad 0x97c14144578a16 0x121c027425f8686)) (q (w 0xa0e00783f8809f 0xe461cd83910dc1 0xe6e3378413155d 0x1b9a1fcc49f12d9) (w 0x155616582e905fe 0x83c254828f0619 0x1efc21a428f8cde 0x15ac3dd846f88de)))) (q (q (q (w 0xba2254c49f0cba 0xd0e165834305f6 0x16042268b450869 0x28ec17086cb8b0a) (w 0x19742b5866f0146 0x127c050849d0c8e 0xd0c254859e8143 0x15ac337809d0142)) (q (w 0x11bc2cf409d8cba 0x27432886a30f76 0x1974337856b0596 0x28ec17186ca8143) (w 0xd2405085550136 0x19441a583450d46 0xb2c2b5866f013a 0xd8c3fe409d8cba))) (q (q (w 0x2ca412740a19076 0x27432e856b041e 0x93c1718bd68147 0xb2c04d828f0612) (w 0x15ac051809d0cba 0x9ac176428f8cde 0x2f0432e81e30b02 0x19bc04e80a3051e)) (q (w 0xe6a04ec2cb0ad6 0x29bc04e80090ad6 0x1974594409d8ad6 0x19bc20b8aae8147) (w 0xa3e24d89a484d7 0x19740f284010b0d 0x2762dd809c85c3 0x2b6449581e314d1)))))) (q (q (q (q (q (w 0x243c1e542e38cba 0x1eca1a1c2cb131a 0x118c26582790886 0x1b141e989a71616) (w 0x22843a887cf0d8e 0x1a3439a891d0dde 0xb4448d427986ba 0xd2e14f8a468693)) (q (w 0x1abc13a843d1201 0x2a2453d83d907aa 0x6fe0df82a88797 0xaa652f8c2d08e5) (w 0xd8c1e988b7134d 0x14dc62344178732 0x127e1d68a4c88df 0x23e2254c6611915))) (q (q (w 0x173458c45558936 0x194624e8bae8b0f 0xb8a357c6711545 0x196413142e3875a) (w 0x1b2e12f89c084c7 0x2cb2370c53b10fd 0xb0401446e78982 0x1efe31e8c528053)) (q (w 0x1e23fac5cd0fe9 0xa7c54f4079885e 0xb7605582dc90ff 0xb122d8c4c10b61) (w 0xa5c14e42c5923a 0xa763388404852f 0x101640a85a91025 0x30ea459c1bd166d)))) (q (q (q (w 0x1a7c5a348b787f6 0x29616980a491f3 0x6f445984cd11ed 0x25b61dd8bfc9237) (w 0x2a3a4d2c947137d 0x139445149c19626 0x1d8c1fd84349147 0x207a51dca391392)) (q (w 0x19da523c84d0b5a 0x132c3554a4d8b5a 0x16446034a698d1e 0x26e4474880e8b23) (w 0x1c42f8845494f7 0x22a61b388a880e3 0x16ee2dd83ff0b09 0x13a544c0c3174d))) (q (q (w 0x2784143404f80da 0x342a642878642 0x26441138707001e 0x15a416081f504b6) (w 0x14ac5b6400d839e 0xac448454d8cd2 0x2dc254fc1870732 0x157c5084aa38b96)) (q (w 0x1344603455f8a5a 0x4145df4aaf873e 0x2b4e569873c9633 0x2bba05fc05d017d) (w 0xa2594c4210896 0x1d0c48e81d30166 0x2cb63a387a30e42 0x25245dc4b4785ee))))) (q (q (q (q (w 0x2ebe3998ad696db 0x4ce09984ef09ad 0x2fea393c1f50e4d 0x1e4422b4bc180be) (w 0x90a5ebc6fb0e0a 0xe2c36f4bfb83be 0x1b7e3008a208717 0x14e634f85390d9d)) (q (w 0x106222ac4d908a9 0x30fc5214a218b82 0x126c3368537097a 0x30c05d89fa9487) (w 0x3dc5dd49fb8596 0x254e16589529777 0x2ff6076849d1139 0x255a5e9c5cd17a5))) (q (q (w 0x2f3c08d4c078412 0x12344a04bcf822e 0x9b422985f69283 0x1304285879c84db) (w 0xd541638b6288a7 0xd5651a84ea858f 0x252a275c2370ffd 0x67c50a479d856a)) (q (w 0x11442758bb89297 0x195455144eb8896 0xffc02f842a942b 0x2a8e02f8adc946b) (w 0x1a5256ec435158a 0x260234ac41100c6 0xd861b0829915c2 0x1d3c3ab88d108ad)))) (q (q (q (w 0x26061cc8bb088af 0x2cea4eac06b13a9 0x10f43534ae189ca 0x2fea21ec4e10a9e) (w 0x27e456a454f80be 0xadc1bc865b181e 0x23ee47d8a588d4f 0x2c8a1b6c36d0d6d)) (q (w 0x18645e849f9864a 0x19ac18c83f31332 0x303c54246198762 0x14be506852e9333) (w 0x20a24fcc9f91051 0x17044e04a599256 0xde441449c1891a 0x155445784349677))) (q (q (w 0x12660098498915f 0x28e2b585b70145 0x2fee3fe84e510a1 0x4406d80df016d) (w 0xb044f689b316c6 0xd1412740b7872e 0x1b142318aac81bf 0x14c077434590ea)) (q (w 0xde435383f481df 0xc9e1938828955b 0x103c31b831b15d1 0x17145bc8b6113c2) (w 0xa8a607c6630e46 0x14344064c118092 0x1c9e393882c9877 0x7f44e98b831811))))))) (q (q (q (q (q (q (w 0x7d442641fd973a 0x142c06c827d0b62 0x7243d4872e84fb 0x1cd43c486a9087a) (w 0x1e0c1d0827d0f8a 0xdac42882710d1a 0xd440c487fd06fe 0x211c28580d90582)) (q (w 0x69c0c987e48313 0x9f41c6880d0df6 0x142c06c87830eea 0x9c60fa8b46834f) (w 0x30bc51f884d1096 0xb040c481a710a2 0x7f20c4c84701b2 0x221437341fd8cbe))) (q (q (w 0xaec0fa87e505ee 0x36436f83f1109a 0x52403587e484fb 0x1ff40958193014e) (w 0x15cc5b78703022e 0x20343a4817d0a1a 0xe341d583b705ea 0x1c8c40f85d704fa)) (q (w 0x3062035c0d90582 0x1ff43f2836b0922 0x247438188a90326 0x7d417b87430e92) (w 0xf8c1ed86df109a 0x214c0fe885100d6 0x20b416080d90312 0x1c8c2eb8847103e)))) (q (q (q (w 0x148419388ed0636 0x7c419e8c1080d7 0x2cb4006822704ae 0x16ac1e3822504b6) (w 0x4ae0fa82c1039e 0x52641683cf1096 0x240a0c9c2930e4d 0x204c16081f512c2)) (q (w 0xaec0c988310fce 0x64c56186248327 0x132429a853f0bf2 0x29cc31a89330d9e) (w 0x198c2eb867f0c72 0xb0459684768327 0x64c1c6884b105a 0x7c633189330636))) (q (q (w 0x177c42583c71059 0x24cc0a4885303e2 0x2134476831b0cc6 0x175c33f863715e2) (w 0x1c8c476831b0cc6 0x7c629f8ba28293 0x1c8c0358149103d 0x17ac4ff406b864e)) (q (w 0x5261ef83a90766 0x20320fec0d50a0d 0x7c40fa8b2d154a 0x18d440f884d108e) (w 0x95e1608b5f0b26 0x18dc4268af1108d 0x19fc331885684fb 0x214a13ec27d16c2))))) (q (q (q (q (w 0x9f41e782570256 0x13042eb881f191a 0xcf650a884a84af 0x95c416436b908e) (w 0x175c3918c8d06d6 0x1ae193806b0982 0x7260e489631679 0x1ae290806b0fdd)) (q (w 0x2ee21b5c4510c35 0x12344a483cd006e 0x19545818852806f 0xece2c988528743) (w 0xe845948b37006e 0xe862eb848d0aca 0x2cdc1d0852b10a5 0x10d21d0c06b1092))) (q (q (w 0xdae5098c0f06d6 0xd3a1dbc7931059 0x190c388817902aa 0x24cc3a487e50c7a) (w 0xf7c15d83e315aa 0x188c4df83a51386 0x10d42808471101a 0x133428188ed0bae)) (q (w 0x36459b848d0aca 0xdc6288aee82ab 0x55447e8c270cfe 0x1c8c2eb82d70ce6) (w 0x22a20aacb37091a 0x1ff4058818515a6 0x189402182bb0fca 0x112c22888511772)))) (q (q (q (w 0x3640aa8a0d09ea 0x12342b282c10bae 0x1594266836b108e 0x175c360848d166e) (w 0x1ac3f783b71092 0x1ae1d08521064e 0x30bc06c82711099 0x207c423884b0582)) (q (w 0x55662c8aab105a 0x314451f83e511b5 0x211a0aac2d702aa 0xe9435c41798cc6) (w 0x1ff440680b106ce 0x20b442981b70356 0x69c42941859092 0x5e40c284c1105a))) (q (q (w 0x214440f865f0bae 0x5e64ef83e51266 0x614416818910a5 0x6262eb806b0a42) (w 0x1ac0aa817911d9 0x1b7c42441798a42 0x175c42688531382 0x212437387e4834f)) (q (w 0x22a43fe81b70366 0x6ce16086fb0e6a 0x1b040c282570311 0xbdc1c681f5034e) (w 0x212c0d9888305ea 0x214442382c101b2 0x1ac0bc852102aa 0x64c4294185905a)))))) (q (q (q (q (q (w 0x95c1e3812b0bbe 0x23b41f0884b079e 0x6262eb84a304fa 0x2a9459981f11021) (w 0x4ac59685df10a6 0x19fc31a83cf078e 0x7d416085d70cc6 0x22a44628aa48257)) (q (w 0x6dc0d588011026 0x9f40fa812b10b6 0x23b41f484a30312 0x20b442882c10bae) (w 0x14840358155030a 0x18dc578406b82f2 0x3234035881e8257 0x14843f787230bae))) (q (q (w 0x149c099406b864e 0x270c3a288768267 0x19a429a8bb682ab 0x2ec0768b5082f3) (w 0x62603387bc830b 0x64e02080350845 0x153c5518bc10bed 0xc5c15b85db1666)) (q (w 0x2f820d3c48d0016 0xe2c4d041b38a56 0x2b643388a9d0606 0x95e2d3867683e3) (w 0x9c62e0840f15d9 0xd5213ec8250ced 0x14ac4fb86d10c92 0x19da17ac6710762)))) (q (q (q (w 0x9c40d38327948e 0x8a43f741a7891a 0xe2e114882886d7 0x211a1d0c2b31639) (w 0x288450543b78cfa 0x10bc001805d1772 0x130c42343c787fa 0x15ea1efc67907b7)) (q (w 0x15921e3c1a7078e 0x15ea1f1c563099a 0x6f42bd43e59236 0x169c1db87ee87d3) (w 0x11b427f8aed08fe 0x10d41f485630aca 0xf1c005848d07ca 0x13fc47b41a7834e))) (q (q (w 0x2c0de847f1236 0x28c441443b78af6 0xd40198302878f 0xfa652e843487cb) (w 0x10f633881ff14fe 0x3fc4f88a5d15ad 0x229c21a44778ce2 0x11fe33881050aaa)) (q (w 0x11de23f84770011 0xeda23fc5231175 0x308a1dbc1a708ee 0x2b641d68ad50be2) (w 0x7c223bc42f074e 0x176c15283a114fe 0x1842152c00b062e 0x17c42e0862105ea))))) (q (q (q (q (w 0x7c412482b3163a 0x10bc246800b1356 0x79c085827c83e3 0x7c418782570742) (w 0xd45df41f1854a 0x2b044f8864f0012 0x2b640f8840f11b2 0x29fc24682570742)) (q (w 0xa96075857a83e3 0x240198a491099 0x291c33d42a5854a 0x256417ac3db0b16) (w 0x3d401e80330fde 0x2ea45e487fe8987 0x1fbc17a82b70bb6 0x130c004841901d6))) (q (q (w 0x10bc24682a50b16 0xe841da8610854b 0x176c230849f0296 0xbd62178317056e) (w 0x151c2258abd0c31 0x1fbc0de88b311ee 0x10c4217848d07be 0xacc6008214876b)) (q (w 0x3c41f983030012 0xebc17a8319177a 0xa941da857b0356 0x3c60d383b703e2) (w 0xc3c5d6837911f5 0x7c618b8904834f 0xd943b3825905bd 0xa962d78a8a84b3)))) (q (q (q (w 0x19d217ac4e50ff9 0x25c410a4365897e 0xed65e6800916a2 0x2be40c98bc30805) (w 0x3e41848247076a 0x2a220c9c2cb0ce2 0x11ec13441e183c2 0x91c1da81930822)) (q (w 0xb2c33880f90612 0x268449582e303c2 0x3e4532824714f2 0x64e360830f0ce2) (w 0x64c0f0c8730cf1 0x2fc407888290fde 0x2cc20c9c0f11092 0x91e1f689bd1626))) (q (q (w 0x23c2a0805913e5 0x18842e6826d0bee 0x2232136c4910c46 0x214407c887305ea) (w 0x9b40e142e382e2 0x140c0b1868b05c6 0x2c8c543830b1466 0xddc1a882cb061e)) (q (w 0xda456a837515b2 0xa2c144820d0402 0x58e42488531256 0xb2c1878a1b10a5) (w 0x91c50d416382c6 0x58c42983b11212 0xb2c18780f10326 0x170423b41639052)))))))))) (q (q (q (q (q (q (w 0x64e1d88485163a 0x5140f485ef02b2 0x69c1588a3f07da 0x2a445418aad0d4e) (w 0x58c32d8bad06f2 0x3c4414830f0596 0x151423d8c66828b 0x69e56b84bc82c7)) (q (w 0x203434b817d117d 0x1fbc439884910a6 0xe3418c82fd034e 0x2514211417d875e) (w 0x2b1421a86210f02 0x9bc0f580170046 0x58c0be8a17028e 0x191c345869b02b2))) (q (q (w 0x312c1d786b70c7a 0xe9c56a8193075a 0x2b642f786bb09b2 0x302c58f81e0828f) (w 0x1fba0acc31912b6 0x5f633c8163898a 0x64c078884902b2 0x18e41d38ad515b2)) (q (w 0x51416b80f1028e 0x51e56c85ef0d76 0x10743dd8be50385 0x1244603820900ce) (w 0x176c50c8c5f13fe 0x2b542f78147062e 0xebc1d380f115b2 0x51e1d68a45075a)))) (q (q (q (w 0x28fc0a381f104f9 0x1db407c81e082b3 0x64e18c83ed0566 0x1aec53586170b39) (w 0x70c0848143081e 0x273c04f821102b6 0xacc56a876d05a2 0x170450b83ed0576)) (q (w 0x2d24423415b8cde 0x69e61785c10c2e 0x12f4269815d0a89 0x211c20785a305fe) (w 0x18e45a281a707e2 0x170448986bb14d6 0x64c0ad8c2f0cde 0x212c2d7855282bb))) (q (q (w 0x16842b381ef103e 0xfc41498617034e 0x7c451f84fb0286 0x103c26781930b82) (w 0x23620a1c5ed0bbe 0x18dc31c85a305fe 0x170420781430d6e 0x211c0c9815b0cde)) (q (w 0x64c61789cf02ba 0x5bc08188468287 0x13ec60581c3099e 0x12441cd80811836) (w 0x1aec35b86250c6e 0x93c3c085ef0742 0x30bc0a18ad5124e 0x10d2040c5c10326))))) (q (q (q (q (w 0x1a6c3df8b450742 0x170433780810c8a 0x51c0a280f102b2 0xe4248807e8103) (w 0xa44311830d02be 0x181410787810c9a 0x1fe2e0866f1566 0x1fc441082a510a9)) (q (w 0x131442441439092 0x1fcc0b1867482b3 0x249c03f827c82b7 0x7c404082ab049a) (w 0x50a040ca3f028e 0x168462d840f185e 0x1704302820f00fe 0x3c4522827d0556))) (q (q (w 0x212203fc081028e 0x2fc43f8414397e6 0x30c20a1c8490286 0x56a0aec2d70716) (w 0x5dc411415b8fd6 0x56c0ac815d0cf6 0x241ff8b91038e 0x50c3578b1901fe)) (q (w 0xd5418683190196 0x187431f864d0922 0x98c2d98c4d0c4a 0x1fc2e686590bce) (w 0x51c0a282d701e2 0xaac1bf837d06a2 0x70a03fc081148a 0x24c410e805511e2)))) (q (q (q (w 0x6c10089571156 0x1fc18b85db1432 0x2041bf8a450556 0xd4c62a401b81e2) (w 0xfe421a407f87ae 0x3fe2f987ee8103 0x10d20a1c2ff0971 0x29ec40641478802)) (q (w 0x56e3f7884710a6 0x125c154415f9076 0x4ae095895e82df 0x2f8a0bbcaa11051) (w 0x17e4378418d831a 0x1f3c0d686eb1616 0x247437783610ea2 0xd740588a03030e))) (q (q (w 0x252c21a41938d1a 0x424099c133034f 0x1ebc13886350c72 0xc002848d16c2) (w 0x4264f082ff0642 0x20ec42581930ff9 0x1234138884701fe 0x20a44f0831b0212)) (q (w 0x4262df85b90b2e 0x20b20c9c48d16d9 0x309c42841098212 0xc7c40f41098212) (w 0x20b44768109035b 0x1fec0ad41098766 0x3ec4e681c39076 0x165c2ad80090d82)))))) (q (q (q (w 0xfc246831b0642 0x1a40da81c283d3 0x10c41f184030856 0x7a400480fb0a8e) (w 0xc842cb86c1091a 0x27cc01f831f0636 0x167c428803f0c06 0x16e431b86530f76)) (q (w 0x16fc1d981090cc2 0x20b44768b6105fe 0x177c314403f9092 0x1f3c4d38b0b09b2) (w 0x123448e86ef0ea2 0x56a07dc35d0d1a 0x20a41ae838b0266 0x20a41ae80fb09d2))) (q (q (w 0x123403c883b091a 0x309c42885b90b7e 0x2d8431c86350b26 0x164c42985b91096) (w 0x21242cb803f050e 0x23b418f831b0b7e 0x4260bd8c5c80f3 0xe7c3a789cb13d9)) (q (w 0x20340e7817b101e 0xd7440f88531096 0x12dc46e883b0a06 0x2c6c5b9863910a2) (w 0xfc2dc807916e2 0x21242cb88290cc2 0x23b418f831b0b7e 0x1fc82d01fe))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289377796),(5,139103321989303),(6,314468205850280745918492221481),(10,846777897163235461),(12,64684800195310100008870021),(13,1144053406526529657),(15,604184865318429909888865058949),(19,4685909879624235917343),(20,886454532439467932373360123908),(21,1724914395572043808),(24,13208337187768711176199),(27,70126184053354924594487456),(29,113260906135695),(31,136904700592182),(34,255044061096568073097423560711),(37,9371990951015598104741),(38,1475820599486753849348),(39,7563885733583007129735),(53,2040001),(55,8707854109071897763973),(56,8117504253867792375965),(59,1148557009912193183),(61,7674633752569565028492),(63,122113314269277611119419424),(64,609140252142259762632718696595),(70,131406270963909),(72,1148555360443162783),(73,4219246330294658315468693994274948),(74,62870636635070971071570060),(75,1033125767164584837124),(76,139104194724045),(78,127008962437301),(80,105563586273341),(81,127008962420909),(82,8080498149338322731155),(87,1823973793681547270),(91,2535462150797482577205063485456408),(94,99516339626118),(95,720662262310944901),(96,6789217066326187810969),(98,1441256895997812768),(99,1108009217821393103),(100,98966516703367),(106,1787959290313760772),(110,1396163716931960851),(111,138001394286764),(112,4686022490505305563183),(115,51509329277412593564895366843241381892),(116,8191345248066774179987),(119,828750303037956231),(120,123708011634809),(125,93398079867860048513867829),(127,16711606296),(128,1108003719927292039),(132,314465182133594508309005803540),(133,15369609380),(144,38388006873149807557607455),(149,9187518998431128797352),(152,1013430876330262687),(155,9039904516195933970589),(157,75566055071195379099197599),(159,122060220588179),(160,703187724824897537175839735820),(161,74356870952116175167217831),(162,106115153993780),(163,1031444175261311109),(164,628943666141044532477641040031),(165,130856984641705),(170,38388006882151508784439321),(171,76776124611458376238514308),(172,123153423212569),(173,76774685463644812679323708),(174,386263890838918167029124112406),(175,76774685616770500357234748),(177,83571004678233),(180,68010157747890537482051728),(182,67102135271650004401569934),(183,65969876568185734067729105738065485849),(185,232759326963709245463258701849),(187,8412152194057900466201),(188,140202431144086),(190,10201538657),(192,38388006895667805359087654),(194,7932928713543688331411),(196,1031430429688012953),(198,314474552489441284032781590545),(201,1044958821964054664),(206,1121523314164293729),(208,716156463458975889),(211,8302016732251100012701),(214,136901614297128),(217,1148541614467506348),(221,1013431976714248337),(223,1013428127551463569),(228,37783433282871452972195881),(229,89464348029149190027550728),(233,11363649242107862130708),(240,15034138745),(246,9335115471769801638038),(249,31131795439656287464644612),(251,89464348038143194538647559),(254,314466089934835922396606816260),(255,1044958823038181559),(269,1072075721353374567144484126761),(274,38387195256937462955900969),(276,85765463941141),(279,140204444541154),(282,76473561119670489694281897),(284,6715326495144419672197),(293,864796144030818462),(297,96725429056282854917668884),(298,4021822604766240948252),(299,1908857),(300,114859316629765052390809620),(301,89767428043307229095829545),(303,12819341489),(304,1139511872942645421),(308,628947897159989211547749826710),(309,8560329705974398378119),(312,127008023117957),(313,886396201694690895436865437737),(316,93394205601230858849075253),(317,869294244623491205),(319,864795044384989340),(321,178125984538633),(326,927846537203146886),(327,76473634987712128990503090),(331,27203819665191654117556273),(333,140204712845519),(334,7261635009754919340917610303512674),(336,121332028120386467543837097988),(337,2361444477154332344336),(351,11363757329598631878681),(354,1032473428561901739074327486470),(355,37781330218942360132517910),(356,7932928713543084351635),(366,26599578003701240913141779),(368,8707894651364148945029),(370,846777897163456660),(371,9335165016312028504233),(375,134705074331846),(384,1148544913472413864),(385,855785096552431766),(386,1148541614467727558),(403,15436415097),(414,16711868516),(415,314473646274736963220564008998),(416,124826092160020613624643610),(417,609140250887782074883392061588),(418,63473212974271282773984560858452705324),(419,1121531562716209321),(420,860288146155643045),(421,11806479192864413949969),(422,29017724957496355706208286),(431,11806208965891655467037),(432,37783433323410446352719904),(434,66527433597015),(437,85772107948053),(438,76473782561670215486791873),(441,139100905914525),(445,9408965512753745215647),(448,1121530463137497257),(449,139102986346670),(450,1139534415212847257),(451,1148557005885464733),(452,1031427681043259561),(453,98966515687445),(456,1751935993403244575),(461,1044962122311065735),(464,127557107720365),(465,139103724937380),(468,106115691282591),(469,140200686117036),(473,16711999614),(477,140200551833772),(478,9408947485157673500831),(482,140202632143007),(483,106115154313268),(484,1144019871287656606),(485,63144820480369490933441471402379542560),(486,1035950524204638342),(491,11806488200064071442464),(493,117655865073689),(494,1139534415212953804),(495,14362288153),(497,123709756670112),(498,855785096552194183),(499,136345952133145),(500,9076811512392583839894),(501,58337681387912967446855837),(503,7121289991448763343008),(514,8486529181490973843486),(516,38387195238940657437827097),(522,1040455223410835663),(523,38388006873149807222194205),(527,1062975419496824969),(534,224306412503116),(540,130302598054029),(541,12986944728738331992096),(542,8560302678328582004868),(544,136904768397465),(546,250083535267882063511752671273),(548,130857454641328),(553,38388006895679900658098201),(554,8707800064226497757277),(555,97020982933966261701959712),(557,19647258425752038611853334),(559,7261974179028521453763783190454304),(562,74356870835014338048475289),(563,8781695134059420057773),(567,1121516718168203417),(569,218254266122244),(570,828750302635253896),(575,123709823869143),(581,1013430876196044945),(585,1013431976714281105),(586,12617996334815991488534),(588,405366852517666837),(592,515042602433362833698198765704),(595,63473212974271282552515530188510298143),(596,1121527164602958022),(597,123705863905308),(599,136904567349432),(602,122060220711062),(605,140202162249863),(616,1445725307562344510),(618,1148538315932745878),(629,8560302681627184013481),(630,4685909879623765975069),(635,139103322218524),(638,138553499295900),(640,123708950970527),(647,14093884496543895789647),(649,77078097870501144549785769),(652,70126220901775185808523398),(656,16711688345),(663,140204712927392),(668,1148553159608090783),(672,1008928926440464542),(673,42373970163505269163197417732135321758),(677,123709823770784),(678,1148541614467727495),(682,1108009218089869447),(687,1013428127416975519),(688,4686035998006323879967),(699,1148557008100057247),(701,14362542201),(705,1062977070777794724),(707,15369609392),(708,631419546256333135841051639974),(711,2109620683221846651329439890481184),(712,314465182133594509408584589334),(713,17114800359),(714,11806713414131508543543),(715,136904768413877),(716,37783433354935644885319712),(717,8302025743298779676831),(720,1071984270166769830),(722,13208364209366676987945),(730,6789122482486937550995),(732,16711999717),(733,9003051565393433100421),(745,1121531562514907305),(761,16711606425),(762,9335097462319832858797),(766,828754151395762311),(767,7932928714642595979400),(773,1062977069368598703),(774,1148545463832297679),(775,1819489987813892140),(781,76775497453693314849685697),(787,13208422760010325221414),(792,130857387729111),(800,7932991765588678590617),(808,1108003719121936531),(833,11806208974137992618001),(835,240188780772721979183956623392),(836,16712007864),(842,7932996254342885589137),(848,7932969247588931018888),(854,2535603289261842429467074712936489),(855,7932955736241568268447),(860,26296424243129542303227924),(861,139104060407996),(862,9335151509363181977757),(863,12618009843414641926169),(865,7748194942240954539450896461865004),(869,127557309030589),(872,140203706269886),(873,8523422683936004055175),(874,118211594346631),(875,11363649245956488470569),(876,38388006895662306659917849),(877,216055242866692),(878,9187541525778134745284),(880,1148548761293283526),(881,222652312633348),(882,224851335888900),(884,15385147558008749203476),(886,9187523510829667180641),(887,3547445),(889,8301863596116719902856),(890,70126220901799928511389849),(891,93997782959210404992327709),(892,17114800357),(895,3449113),(896,2109588490735310581555671108599816),(897,3514649),(898,3547417),(899,93393320049403090404974596),(902,3514653),(903,1044949476048052369),(905,3547423),(906,130857723297937),(907,1967626490881175740373296046538777),(908,1148555359033942175),(909,999917328065093785),(911,1108003719927357575),(912,3481897),(913,16711688361),(914,3547433),(916,217707194990636),(917,216060075294796),(918,222105241501740),(920,405368501919383568),(921,1013431975707672733),(923,37781330218940160975093792),(924,74355948497810652302508182),(927,1013428127618572447),(928,314474552304843223513463930918),(930,3137847),(933,3547447),(934,222657145061452),(940,3547457),(941,1720444885033402430),(943,38385793119740276307787798),(944,1040455223410417811),(945,127008694296791),(946,215421214167891416914290016281),(948,217709342736460),(949,1121530463204860088),(951,127008492937426),(952,16643792921),(953,124826276771591933837950998),(954,572005537026596895),(955,3514711),(957,38387453493357689371549721),(959,1040455773166313638),(962,9408947493956987871391),(963,126034354072493372836585513),(966,127008693756039),(967,1134992872366907445),(970,3416421),(971,3137845),(972,3481957),(974,12483698833),(976,3449191),(977,3481959),(979,13245334237813953413158),(980,11363649245956354228265),(981,762589200042650530363560067078),(983,15503843494),(984,125909181988997),(985,4095636601008770613294),(986,2576123542324171682469133957726216),(987,232759326963731770060076130335),(988,123708011520153),(990,1031430429688012936),(992,1387177408666705956),(993,4686035992508094652447),(995,1906764406486521671394827945844758),(996,217895582757038166813528195080),(997,19647184611749197334495236),(998,15790975927630359339028),(1000,5132068673491790788065318878486569),(1001,1071984270032773325),(1006,84628054391829918900232200),(1007,864777999537676313),(1009,139103322202327),(1014,1842020078028251140),(1018,140204712960181),(1020,725163659088871452),(1031,11806488200064943775769),(1038,96718677692073663508422681),(1042,1035953269896061033),(1043,1022421581367271574),(1068,9187491976835109413023),(1070,37781330218940160975044630),(1079,11806208974138932191261),(1080,465523393725906136170621633382547324256300),(1081,123159664599129),(1082,1720444885033271358),(1084,10268852361),(1085,232759326963731751916120752148),(1086,232759326963731751916120752136),(1087,257518126937652015980712460305),(1088,3383639),(1089,3383607),(1091,217896187293811511616619069460),(1092,38388006873149807692054560),(1093,3416445),(1094,309521885637935054162676383776),(1095,7564052382712138514580),(1096,14093884496544365289527),(1097,28413003779731519931842579),(1098,1013432525530955935),(1099,12617996333166656643094),(1100,11437373172956055117855),(1101,1148557009912430812),(1102,1148541614467727510),(1103,1148536116573626521),(1104,3383679),(1105,314474552489409744542208614429),(1106,87421443301508),(1107,123709488226454),(1110,15905816676),(1111,9076811512392852275335),(1112,8301863582922177691793),(1113,123709957873817),(1114,1148557009576755388),(1115,134155922612429),(1116,11806353092076122742801),(1117,15101313244),(1118,37782510941183411803652118),(1120,1148544913472061599),(1121,9371954918371362455710),(1122,2548021),(1123,2287643992259098345492),(1124,16711614633),(1125,9408807852679108141215),(1126,9003074083391570215081),(1127,8301904129064598503583),(1128,3514721),(1129,106390084249006641569308697),(1130,1819524072808636460),(1131,15827743316089871400992),(1132,127008023134358),(1135,7563570437072225681452),(1136,9408979025752925774012),(1137,122060220391559),(1138,14093884498192558989367),(1139,16711590057),(1140,3137857),(1141,2629943),(1142,2039992),(1143,1112492474403037332),(1145,1139540463197888669),(1146,1108020213407473814),(1147,15101296800),(1148,140203236532443),(1150,16980549752),(1151,16980549684),(1152,3320765255823988736044),(1154,869299194305118377),(1155,118210855846020),(1157,9408708773486836048025),(1158,9408695262688423854230),(1159,9408668240540568223894),(1160,1139548159779184797),(1162,11363649248705133297709),(1163,86321931657268),(1164,127557107761288),(1165,123709756547225),(1166,3416373),(1167,139102986543292),(1168,139101979771037),(1169,240188780625143531241661005846),(1170,968387732626989206),(1172,126035128835757662777286697),(1174,8560158546095726952584),(1175,11806488200064138469401),(1177,16712122597),(1178,3383655),(1179,124825169939925362268364831),(1180,1139541563179573456),(1181,1139534415682732237),(1182,9408663735840623763606),(1183,140204444647608),(1184,140202833338521),(1185,1139536614907035805),(1186,1144045712428294318),(1187,1071984268623323333),(1188,1013424278723928224),(1189,1013424279126270109),(1190,1391646373409341462),(1191,118207768879236),(1192,84122774044702),(1193,7932928714644005372054),(1194,100615582834820),(1198,96718751479049957876768785),(1199,136905574113464),(1202,75566055071195379098968221),(1203,11363757328497979400217),(1204,37783433282875301464260644),(1205,37783433282875301464145940),(1206,77078097640791172657283238),(1207,9187325324955051303060),(1208,127008022667411),(1209,136901614051380),(1210,136901613223960),(1211,828750302903738501),(1212,11437553318590417354790),(1213,86321931657350),(1214,38385793119740276106379296),(1215,139103590383803),(1216,96718751479049958212427805),(1217,127557107744904),(1218,136904701386921),(1219,9408979023553902657756),(1220,38387896201690914952200230),(1221,31133160660864922755940356),(1222,9002839869819446468756),(1223,139100905971886),(1224,1387141674270367780),(1225,1139531116677685405),(1226,1396149973036736550),(1227,13134545706772720951337),(1228,139103590686913),(1229,9335178538108174434461),(1230,232759326963731764562383650841),(1231,1013431426824650909),(1232,74356059178275094559817878),(1233,11437553318590417379366),(1234,9298230997419579539653),(1235,1711437685778513980),(1236,38388006895662307465281567),(1238,240188780772721979184090939424),(1239,4612235510912603635741),(1240,19647332235247982129479712),(1241,19647332235247982129446932),(1242,130857454665901),(1243,37783433354935644281241632),(1244,14093884498192089227295),(1245,123708347064456),(1247,9298230997419579539660),(1248,140203236532417),(1249,11437553313092724842521),(1250,11437373174605322436639),(1251,250090487513650519519315304467),(1252,127008962699471),(1254,123709890871453),(1256,59152755433121046056936124568792580132),(1258,7674624745370176069774),(1259,38388006873149807557795872),(1260,84628054238694337497210885),(1261,1144041864137384101),(1262,16712114300),(1264,16711999672),(1265,136904768299161),(1266,11437274089915827929119),(1267,19647332212727234408218646),(1268,1108005919286091926),(1269,16712114228),(1270,37781330218939061262123040),(1271,1108003719121903763),(1272,118210789040275),(1274,77077322904563873509220500),(1276,1148524018590228532),(1277,74356280539203979544043669),(1278,38387490413869084560539692),(1279,9372008966515296960686),(1280,631425893670432554441829171358),(1281,93091014645392451370721300),(1282,73751264213560904599675013),(1283,9371765731442414837814),(1284,869299194036609184),(1287,314465182133603519358027694100),(1288,1013428127618302111),(1289,123709488226464),(1290,16711983319),(1294,139105000005820),(1295,9076843046387410083975),(1297,1022420481855627428),(1298,1022418282630906004),(1299,9408965512751396298927),(1300,130857253478576),(1301,1148541614467629206),(1302,127008962699430),(1303,139103322226907),(1306,1044961021591363717),(1307,127558449938628),(1308,127008694264004),(1309,127008962781399),(1310,1044962121102721159),(1312,127008694124680),(1313,574474002033413920233933308063),(1315,126455112474729),(1317,1148553159809417388),(1318,8121016361),(1319,11437373174605322559519),(1320,824242854582960260),(1321,123709958095055),(1322,26296534923593984560586772),(1323,1148557009710989502),(1324,106115557081140),(1325,11437260579116945760281),(1326,1108009218089869462),(1327,84628054184646193965113349),(1328,1148557007630278815),(1329,968373436358566035),(1331,1044960471164297352),(1332,1711436584253612092),(1334,1026918033095172228),(1335,1044961022799421573),(1336,1040445325591249030),(1337,140202162667727),(1338,1004420928229703839),(1339,1139536614907093149),(1341,38388006850631809420746777),(1342,968361341193601156),(1343,118209782145156),(1344,342311506240749574),(1346,139103590686896),(1350,9408708772937214402710),(1351,1148545463832150192),(1353,140203236540631),(1354,1139538264174731440),(1355,108312969494662),(1356,11806479192865621934111),(1357,139103590703292),(1359,314473646274561299195126587417),(1363,1148557009711014095),(1364,1148557009576493229),(1365,16980582615),(1367,38387896201692564555038751),(1368,1819489987478298665),(1370,1445725306757038142),(1371,129660762420795607546511374),(1372,1148539965200146604),(1373,19647332235249081842376729),(1375,1044962121573073032),(1378,1786065),(1379,127557308375089),(1380,314474552489432276835808804896),(1381,77078097870501145153880262),(1382,1148553159809269919),(1383,1824027674583752780),(1384,122609975935006),(1386,12953534641),(1387,119861197504711),(1388,106115691372716),(1389,38388006751547119590703133),(1390,1044954974143193221),(1391,127557107327109),(1392,106390084249003342497554457),(1393,127008492937366),(1394,1108003719927685279),(1395,1044960471164190852),(1396,609136625549358428175966994566),(1397,127556637565063),(1398,127557309087877),(1399,1044960471835836614),(1400,9187519004480523124904),(1401,255035295425001063863829135382),(1402,136905708437688),(1403,16712106199),(1405,1040453574142902404),(1406,1720444885033402462),(1407,9408974512256620175567),(1408,1148555360443285679),(1409,140204444647656),(1410,11437274089915626545177),(1411,51509674068472335329081600336944316420),(1412,140202431144134),(1413,14020088513050138124341),(1414,828761847977156741),(1415,1148557009173799084),(1416,140204712960220),(1418,9076811512392851906713),(1419,1044961021390258340),(1421,9408961001457536655543),(1423,999917328870596761),(1424,136905708314808),(1426,828750302635262087),(1427,2535541389237231524984684995149846),(1428,1044960472708284614),(1429,9187550532977523703905),(1431,140203236311206),(1433,129757943177392),(1434,123709823836367),(1435,15101313184),(1436,869298094323605664),(1437,139101174472756),(1439,84628386437726844896854036),(1440,314474553411841525468658655257),(1441,140202632265903),(1442,135255434215631),(1445,614076294640315697284754096276),(1446,140202833731774),(1447,140203236565190),(1449,1044962122244219013),(1450,140201625632927),(1451,1139538264174674096),(1452,1148557009710604447),(1453,1607818055877165076),(1454,1108003719927685270),(1455,17114800372),(1456,16712106215),(1457,19647332235249081641074710),(1458,139103321694361),(1459,1121523315238346888),(1460,136904768495769),(1461,1148541613997547665),(1463,232751467765222564116929134614),(1464,136905574121687),(1465,139104932921559),(1466,1139538264443338916),(1467,9408695262138332397718),(1468,16711999623),(1469,123709823778911),(1470,123709689569486),(1471,1387141674270367764),(1472,1044953324808372359),(1474,118211392823431),(1475,139105000005852),(1476,11806208975238779346969),(1477,160950945671160478452951539737),(1478,123709487833223),(1479,140202833797280),(1481,1148541614803312848),(1482,66527366520920),(1483,1071986467646464175),(1484,125909182128261),(1485,11806488200064943972400),(1487,1071984270166909094),(1488,11437553318590417379350),(1490,127008022642835),(1491,7121289988698641997972),(1493,140203303493808),(1495,68010268689594547740868765),(1496,11806353092076257116189),(1497,7933032305682778628231),(1498,1099008066954502340),(1499,1108007568822427798),(1500,127558449922184),(1501,968375085693083783),(1503,7932955736241568268438),(1505,1144037465621373086),(1506,8449437548707872800916),(1507,11806479192865823432736),(1508,1067480670338154694),(1509,123709689569484),(1510,99516071190662),(1511,1012719580189832881592311422996),(1512,8818588628804915822788),(1513,576946859133258264920095662216),(1514,9187550532977523359841),(1515,84931724737819969954897952),(1516,1099004218327802025),(1517,16711606441),(1518,15101280465),(1519,140204713124072),(1520,140202632208556),(1521,314474552489441284032781615133),(1523,945889557857517472536567668761),(1524,8120885273),(1525,11806208975238309601309),(1526,140203236565207),(1527,1044958821762605192),(1528,8120967193),(1529,8120967255),(1530,136903627546777),(1531,13134568225872583925796),(1532,14093884498193632993367),(1533,138548934877277),(1534,1148541614467260563),(1535,77078356052838589461323934),(1537,792721505079361672),(1538,15975452360722967076886),(1542,1035953266741813289),(1545,837762450564874376),(1546,105015642783903),(1547,77078245480481431196590214),(1550,1139541561568633005),(1551,6382978816356022435886),(1552,9076843046387410395302),(1554,139103723773977),(1555,16980582631),(1556,1040456869590769799),(1557,139103322218702),(1558,84628054391816724827807751),(1559,139103724306519),(1561,1035927981732978822),(1562,16711491737),(1563,1139544860908699805),(1564,8560316194625290813616),(1565,86867928932439),(1566,140202833338525),(1568,70126110189806989656260740),(1569,1387190602873348132),(1570,59155351900973906808691540013978296356),(1572,13135149190224514719780),(1574,129757942767783),(1575,968361341327933585),(1576,9335174033409303806120),(1579,1013430876397346969),(1584,4219246330294658328979492876386436),(1586,968375087236694163),(1589,139104127500494),(1590,6247232244784786599469680049668102),(1591,129757943038001),(1592,1842001386330562566),(1593,8486529200182671515712),(1594,93696436884977388666396697),(1595,127557309071495),(1596,15237582609869884022815),(1597,28413003779743065273737235),(1598,14942101404230292226054),(1599,103366958029716727928135687),(1600,628943061603883831368224251945),(1601,77078245480477031203790999)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2728370,get4 s2728370 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2728370 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16fc416831f0d11 0x30b463e82de80f3 0x1d6438286ef00fe 0xd740e787db138e) (w 0x207c2608bf9032a 0x212c42988471076 0x21444f0831b01fe 0x20b42cb88290b72)) (q (w 0x17e4117865300f2 0x16fc01f86371656 0x19840ce814280f3 0x2072099c82d007e) (w 0xe3407f8853156a 0x50e25b830d0a06 0x214c0cec5611019 0x20ec0a181030387))) (q (q (w 0x19844f0831b0266 0x18e441685971052 0x2cac2fc822f0c76 0x1e42df803f0c6e) (w 0x10d201fc65310a2 0x2d8203cc4f109f2 0x2f43fe403f807e 0x20744748874817b)) (q (w 0x50e53f88d88267 0x12520f4c06b066d 0xcc41c041eb8a0a 0x8361ae8b7e83e3) (w 0xd02107c38f058d 0x10a2096c12d0d22 0x23621385a1011a 0x171c34483350fdd)))) (q (q (q (w 0x39400886e28423 0xb6416d89150c1e 0x1bbc4ca82f701ba 0x2d8a06ec2c10e96) (w 0x2da43f740e5872e 0xe6441d421d8b7e 0x8742c9803f10a6 0x86e160821a845f)) (q (w 0x91414a84450bc9 0x118c3a687b30f5a 0x239436284cb0886 0x1f3c3ed89a70d52) (w 0xd74160868d0436 0x309c42883b3048b 0x207c2c5803f045e 0xcb44af42118422))) (q (q (w 0x1fbc10888290cae 0x2492108c21d1076 0x1ac41d421d81e6 0x9161cc8244845f) (w 0x20a2123ca1f1479 0x73c4f6424d92de 0xecc229883a84c7 0x9be5ee8aec84db)) (q (w 0x9f6414865716c1 0xa1e2098a1f084d 0xf6019803d0119 0x2242046c1b50915) (w 0xe644d742898e8a 0x114c42342918d1a 0xaa61ad8aba854b 0x202155c1ab0abd))))) (q (q (q (q (w 0x1dec41d408185aa 0x84401f8853108e 0x212437682b18b26 0xaee15888488567) (w 0xbc44c28b7915d1 0xb1e2e28661007e 0xa1e0018403050d 0xb562d182310d11)) (q (w 0xbc42dc828715d2 0xb8e2e28661007e 0x23642598537020d 0x1421a82bb05eb) (w 0x11ac16382e315ce 0xbc42548aef0bf2 0x18e4108810d007e 0x17142dc8b61050e))) (q (q (w 0x171415942878cc2 0xaee59588488567 0xaec2fc83cf0561 0x103c424822f0b8a) (w 0x8640f44287850e 0x9f416b810d05e2 0x207a0f4c211007e 0x9b442441f183e2)) (q (w 0x84401f81e903e2 0x21442e286610d0a 0x7a631b8847184e 0x14dc42981551019) (w 0xfc42884351612 0x140c613827d0422 0x103c2598aef08d2 0x16e42e2866103d2)))) (q (q (q (w 0x15120f4c2870c96 0xbbc02f859314fa 0xacc46c840f16ce 0xe0436986370c72) (w 0x10bc2dc827d05ae 0x7c603581e90862 0xacc3bf823116cd 0x7c403581e90c6e)) (q (w 0xa245d041e996c2 0x17e415841f18d1a 0x1ac19b812b17aa 0x43417881e91092) (w 0x84401f827d05ae 0x52c40f412b8b8a 0x7c43af85f90526 0x9141ae821101b2))) (q (q (w 0xfc13e8c2710a2 0xecc09588470b16 0xb5457841e99076 0x9bc5738b610c6e) (w 0x7a420785b90ec6 0x171401f82f10cc2 0x217201fc06b0256 0x10411e412b872e)) (q (w 0x2f445e4841b182e 0x71c149814b1666 0x24743a782d907a2 0x293c1cb87431106) (w 0x123425182c102f6 0xe2c1c686b88297 0x52c4068c3d06f6 0x2c0c428863506ba)))))) (q (q (q (q (q (w 0xfc41d893317be 0x1ac32f83471052 0x19415c8c608297 0x7041258083000a) (w 0x22744e68161020e 0x13ac30486cf0a9a 0x144c31a863915fe 0x28542468b370ab6)) (q (w 0x197c41e852b1606 0x20e18f806b13c6 0xe34065894d16fd 0x2734367889d0716) (w 0x22ec31a863915fe 0x211c2958b03142a 0x2f7c428808306ba 0xd1c41482c10296))) (q (q (w 0x1fbc18f882d0cbe 0x20e2ee88c913c6 0x100a0a5c32b1051 0x1ad45c38bb90bda) (w 0x10642ac800300aa 0x18fc11a846d006e 0x194c5b9867f0c7a 0x58647685d9007e)) (q (w 0x57a0f4c68d136d 0x15f4609834f06a2 0x2dc40b08851186a 0x2ee433f86430c7a) (w 0x1544dd80410bb2 0x1ac0418bdb0792 0x1894119858082bf 0x10d429384d302be)))) (q (q (q (w 0x18fc24688ed0806 0x1545dc80030cfe 0xa144a2415f8bb2 0xfec22689a50c4a) (w 0x1545dc89bb02be 0x58424685d9007e 0xd740ad415f8106 0x21444738829186a)) (q (w 0x17645b8808302c2 0x113421a85271076 0x26ec21082371666 0x1ac01f815f079a) (w 0x17645b888ed091a 0x26ec11b8a2882b7 0x10bc236847115de 0x23b40ad815f891a))) (q (q (w 0x2b5c01b415b8bb2 0x15941f184eb1652 0x17dc5994037891a 0x26fc4a282850492) (w 0x281a108c48d15de 0x8c634685990732 0x21445ed835d10a6 0x239c414808302c2)) (q (w 0x56c32a803702e2 0x20ec01f85d911da 0x177c2268bd10a5a 0x8444a282851666) (w 0x1ac0b0815b0caa 0x12342ec803f0106 0x269411b8bb8806f 0x30e211ac48d0c46))))) (q (q (q (q (w 0x8d43088285006e 0xfc0af815b0caa 0x58424688ed0bb2 0x30d43f740378106) (w 0x57e041885282b7 0x123410884eb0ab5 0x5862ee803f1192 0x8d624e80fd096d)) (q (w 0x1d9211bc39910b9 0x8dc42884f706b6 0x156c416839901b2 0x2cdc2468bdb02e2) (w 0x1c8c41d88e71052 0x9b6329867e8493 0x1774136893302c1 0x20c12488470cc6))) (q (q (w 0xde0af815b006e 0x20e16083991365 0x4ea046c4f50119 0x20a209dc49b0a6e) (w 0x23d433f415b86ee 0x102c10e415f8cc6 0x8762e08b9e82c3 0x92652d88c5057d)) (q (w 0xf2a13ec40b1765 0x2e5c366428794d2 0x14fc56642898c12 0xb0c13a88708563) (w 0x136c40e83d90c5e 0x22043ab82db04a6 0x1bec381891d0dd2 0x13040ca835d0dfa)))) (q (q (q (w 0x9d427086e884eb 0xb3c41442758dfa 0x1a3c26d888c8567 0xafe1e185388577) (w 0x212c161c5af0ced 0x19e44398999058f 0x1fba167c4a3103e 0xb5643983db0f72)) (q (w 0x20a2171c3251051 0xbac41441d583aa 0xba6174882885d7 0x20a217bc3151051) (w 0xdd441442fd86d2 0xbb6176882885ff 0x20a2172c2e51051 0x30c41440bb8176))) (q (q (w 0xc2e32e88288187 0x20a2186c3231051 0x76c414430f8652 0xc46188882883b7) (w 0x20a2189c3131051 0xb3441442cb8596 0xc561b78828859b 0x20a218cc3711051)) (q (w 0x78c41441dd83ba 0x7960f2882883c7 0xce218dc2d7066d 0xb5c0f3431f85ae) (w 0xc8e2cb882883cf 0x20a200ac0151051 0x2634414426184c2 0xca64c78828864b))))))) (q (q (q (q (q (q (w 0x20a2195ca051051 0x2894414432d9446 0xcde53188288663 0x20a219cca611051) (w 0x2c3441443419222 0xd3e4658828868f 0x20a21a9cb391051 0x2f34414435597ea)) (q (w 0xdbe5e2882886d3 0x20a21b8ca771051 0xb5c06442c98592 0x9ee13d88288193) (w 0x20a213fc2d704fd 0x24f4414437593ea 0xde65ff882886ef 0x20a21bec7bd1051))) (q (q (w 0x23bc414437f8712 0x30606088288703 0x31421c4c4411051 0x29bc414438b85ae) (w 0xb9e1738828874f 0x20a21d6c7f51051 0x233c41443838706 0xec65d38828875f)) (q (w 0x20a216bc2d71695 0xb8441443438686 0x27604e882885c3 0x20a21d9c9531051) (w 0x2f441443b593f6 0x6160c28828817b 0x20a20c4c1891051 0xfc42640a38146)))) (q (q (q (w 0x4aa1e4c84f076f 0x59414643cb81c6 0x23dc5e9842882cb 0x16ea146c1bd091a) (w 0x191436e43cd8ad6 0xfc62e58a1d0bce 0xc56166831505d9 0x9ea1f9c53f0e35)) (q (w 0x1bfc0b743f9837a 0x5be3a787531102 0x5bc5d8835f11a9 0x142c0c7874d0ed2) (w 0x5be27184dd0982 0x30b423980af1125 0x297c1c988d50e52 0x2f5c5d8835f07ae))) (q (q (w 0x142c0c7816f08ae 0x2a444940af8982 0x5be1cb82a88153 0x12e2154c09b020d) (w 0x22bc0838a5d15ae 0x9261d2824886bf 0x1df21ebc68d094d 0x2845c444018db6)) (q (w 0x284220ec3cf0ffa 0x2132220c48d033e 0x17044278445949a 0xcf2225c81f0bae) (w 0x293449a884f0b4a 0x1f942fc834b0e9e 0xef45b5884d136a 0x14b433483c50602))))) (q (q (q (q (w 0x110440f87fd091a 0x132c1a6433d8896 0x21d423189d709ce 0x107454f874f1142) (w 0xcf442983990d1a 0x128c0a885490142 0x11043fe8187079e 0x12414f87b4867b)) (q (w 0x1f94429884d148e 0x10d40d4829b14e2 0x28bc49d8563109e 0x61c19e88511556) (w 0x1ff45c6848d0a5a 0x6a6178881f0882 0x1fbc19ec1a5166d 0x1cfa0d4c52d0352))) (q (q (w 0xc9c427434d891a 0x12dc207863915ee 0x20b43388103096a 0xd3441d852d0352) (w 0xfec2f488cc8353 0x18fc33b85a91096 0x2424e84b70c66 0x213c2ed8ad715ba)) (q (w 0x103c42688a7006e 0x2543f743bd896a 0x5c40c3829302d2 0x135c26c89d7082e) (w 0x10c409c8bd900ea 0xef4319863d0c7e 0x2424e80fd096e 0x110451a87fd0142)))) (q (q (q (w 0x291c425848d171a 0xf3c29685a70b52 0x23b204ac6770b16 0x1bdc4d143bd92e6) (w 0x2d945af87fd10a6 0xccc41d881f03ea 0x213c47e8c3511da 0xe2c2e5826c8667)) (q (w 0xe2c199884a8717 0x213c1de884f186a 0x1fbc3dc82ce8667 0x211c42683c9184a) (w 0x41c12b82468717 0x12d4259864b093a 0xf7c336840f0906 0xf24086884d05e2))) (q (q (w 0x91e4f58af6820f 0x76c004841115cd 0xef62d4867684af 0x148442783c59096) (w 0x10e41708072883b 0xcc40d781b905fe 0x1741ff83b1004a 0x9617181e504f6)) (q (w 0x275a039c41f0965 0xbb426b835109b2 0x148c52e809b013e 0x192c063835f086a) (w 0x42c31f86450c9a 0xbc418581dd0b02 0x2542ef83c50bb6 0x193c159835e8137)))))) (q (q (q (q (q (w 0x1544dd41b98c86 0x6e417680bd0822 0x212c18581dd0216 0x8c41a88363077a) (w 0x212404a880d02f6 0x434339867907ce 0x26c1ef86c105e2 0x21240bd83df021a)) (q (w 0x27bc004409b97e2 0x19b451d840f1852 0xf7c04d884d04e2 0x8c65f88849091a) (w 0xd44050809f111d 0x140c24e859111b2 0x2bbc02a81070012 0x28ec2078abf1472))) (q (q (w 0x26c118884d04e2 0x5ec1e783df0bb6 0x2fc4424848d01a2 0x28ec193409b901a) (w 0x26c40f82c31096 0x26e1ef8bf11092 0x103c45b8a430869 0x16dc2b589c90616)) (q (w 0x6a44244107909a 0x2934122810702ee 0x41e1ef84a3103e 0x15400480fd1749) (w 0x103c33b85a715ce 0x21220d4c84d07be 0x6a451d823182fa 0x6a61ef884d021a)))) (q (q (q (w 0x10a4562849b05e9 0x1724002800300be 0x19b4178810d0352 0x41c42683df081e) (w 0x344095809a820f 0x41c04dc80d02f6 0x26c04a8230820f 0x2561ef810d020e)) (q (w 0x43c239843b0ed1 0x13fc2a5409b8166 0x15fa083c42f0866 0x43e1fd85e90b9a) (w 0x4ae160835b16c5 0x27420d4c1f50301 0x3c4cb42318f82 0x1e9c313400f844e))) (q (q (w 0x9c61cc833f0c56 0x9ee43788eb13c9 0x74c4cb80130051 0x245c09440138582) (w 0x74e34f84348053 0x1ba20d5c1ab075d 0x2412170c36709ca 0xeec36642f58756)) (q (w 0xd7e3058328867f 0xebe5e78c2d18e1 0x4aa04dc09b05b5 0xaa1dec39701c6) (w 0x261a015c9b9073e 0x794176441f8cbe 0x11641ae82868863 0x10d424286f4850f))))) (q (q (q (q (w 0x2cbc549853b0c96 0x170420783011612 0x248414483728603 0x1b82219c4850bda) (w 0xf6221ccad70c0e 0x247a044c0890116 0x24ec21a444189e6 0x1234429852b0536)) (q (w 0x1ac427444b8fc6 0x112c230c3df08b3 0x1fbc0de852e8897 0xcca225c44b10a6) (w 0x211c1c587b9059e 0x156425942cf8fde 0x1adc35d863d0c8e 0xb3c1c287ee8717))) (q (q (w 0x108c2ed8068859f 0x6fc0ab8403000e 0xf7423c840b1792 0x160028238870b) (w 0x8e644189c31019 0x10a402181150df6 0xb9e17385d50452 0x1a421185790851)) (q (w 0x1c24e80c705ce 0x6dc0028157070a 0x6fc39f80cb02e2 0x102c23c88a71426) (w 0x1b0417885ed07ba 0x16167810d0896 0xbbc1c586b106d9 0x11e42948a13166a)))) (q (q (q (w 0x1cd2034c0050816 0x2cec1148b7f0472 0xaac27986bb06a2 0x14479806907ba) (w 0xb3a002c2cf0896 0x1622c800507be 0x10d2034c32f103d 0x5d41de40c78a46)) (q (w 0x2764371807e82af 0x8e61bf881e837f 0x2c5a155c32f1259 0xc120a3c435028e) (w 0xd9c35542cf881e 0x160432286b685cf 0x207a177c5e70b96 0x11c3e44037806e))) (q (q (w 0x7dc0df40478166 0x6fe3ac87050e4a 0x21220fbc243103d 0xb24004424387f2) (w 0x211c42482e3037a 0x77440f42438486 0xb8c0de8bba83bb 0x90e42382431092)) (q (w 0xbaa164c9710011 0xc2c159c0bb0566 0x14c16488250012 0x291a175c2e300ba) (w 0xbac00b80530592 0x213200bc8470cee 0x240618025083a 0x9642380f701da)))))))) (q (q (q (q (q (q (q (w 0x19b457485190661 0x2406185c1081e 0xb8c07680f7004a 0x964238017028a) (w 0x192c1808b4504d1 0x1524336840f11b2 0xb8c3508025064e 0x5e00b8243108e)) (q (w 0x176c155837d04ad 0x211c171818500ce 0x211c1aa884f002e 0x30c02e8124802f) (w 0x68c5928008804b 0xb8c0d185b505c6 0x61400a8128830b 0xba200ac2e30346))) (q (q (w 0xbd20c2c6350c92 0x19d42d7881f03aa 0x128c439884b05c6 0xec41ba8243802e) (w 0x95e17182e90616 0xeac1278a2707d9 0x18ec171893e8557 0x936126884e85d7)) (q (w 0x93612682eb109d 0xe0415581e30485 0xec41ba82e3030a 0x78e1268257059a) (w 0x207a121cc3b1091 0x784427424d8ba6 0x20343ba882c84af 0x78c4298017002a)))) (q (q (q (w 0x540a2884e802b 0x12fc42740158a42 0x217a0a2c521002e 0x128c00a814510e6) (w 0x29b200ac521002e 0xb34174830b07f2 0x6f41f783f506a6 0x5617183b1002a)) (q (w 0x27e4083c1070a8d 0x56c59d80170946 0x6ac48d88b3037a 0x150a0a2c01505c6) (w 0x2c042a0869f0bee 0x197c5908b430c12 0x128c52c83ab04ae 0x5459d82ff002e))) (q (q (w 0x2b54171890b028a 0x19d20f1c01505fa 0xea4504425790e6 0xbfc17181a314b2) (w 0x5140f042ab802a 0x228a166c0170946 0x20d4402886b074a 0x5c166881710be)) (q (w 0x2cec428815b06a2 0xaac0f18145002a 0x3fc427401580d6 0xb3400a810d01ff) (w 0x5160de83c6802b 0x6ac459891b020d 0x245c25182e30d82 0x5144168005037a))))) (q (q (q (q (w 0x214a083c015002e 0x41e0de810713f2 0x213c4248a4706c9 0x41c2c580170a42) (w 0x212c16a8b94820f 0x62400b84a3109e 0x207a083c1070a42 0x1e340f0405180a2)) (q (w 0x128c1b483c9109a 0x560838015002e 0x112200bc23f103d 0x872062c6cd018a) (w 0x2adc3a441078c0a 0x516286889901c6 0x10d204bc011012d 0x173449c415b93d2))) (q (q (w 0x1a644704189891a 0x78e2ed881e8357 0x4ea01cc03902c9 0x19ac15f413b8d46) (w 0x13e0cd804e82cb 0xed211fc653083d 0x19a415842ab8626 0xafe335833e8563)) (q (w 0x2d02166c4c10e2d 0x16ac00642d58d1a 0xb8e359835e801b 0x18d419280df0309) (w 0xcd440f40df8c92 0x207a174c689030b 0xabc40f42eb8bb2 0x75e0eb881e855f)))) (q (q (q (w 0x207a0eac1d5103d 0x173c40f42b7856e 0xbf62de881e85eb 0x207a17fc5c3103d) (w 0xc3440f4301862e 0xae615c881e860b 0x207a116c22d103d 0x18440f42a7854e)) (q (w 0x196032881e80c3 0x207a033c067103d 0x15c40f405b80b6 0x15602a881e80af) (w 0x207a0edc1db103d 0xc4440f430d863a 0x806100881e8623 0x207a101c203103d))) (q (q (w 0x82c40f4205840a 0x826104881e8417 0x207a0ecc1d9103d 0x17c40f41df83be) (w 0x8ce119881e80bf 0x207a103c207103d 0x52c40f430f861e 0x8ee11d881e8297)) (q (w 0x207a120c241103d 0x864109423d847a 0x85610c82148427 0xaf20f3c21903cd) (w 0x86419d42bd8432 0xc5e10c831a8627 0x9d210cc219063d 0x99c0f3427586ba)))))) (q (q (q (q (q (w 0x90218dc5850afe 0x1954581431d856e 0xc960338426863f 0xc9e03381e3084d) (w 0x6be0d78ad907d5 0xcbe0c282eb0d11 0xc7219ac65f0d01 0x19c00b433b8602)) (q (w 0x123455f433f861a 0x19c4186846486a7 0x4e4293816a86bf 0xdb6103800886cf) (w 0x1ac4218aab1079 0xabc153824e86eb 0x1044103864086fb 0x3e4092837f92f6))) (q (q (w 0x10a21c0c30d00ce 0x4521c2c06703c6 0x14a406340318062 0x8dc0b88b36818f) (w 0x2394281815f0196 0xbac5b889eb13ba 0x211c296880c8717 0x11d452881268753)) (q (w 0xec6617884c8757 0xed61d580510011 0x319448683c10429 0x14c004897105a6) (w 0x3e4092805d00ce 0x2b5c23d8384877b 0xf1e1be861e8783 0x1e5439087a30025)))) (q (q (q (w 0xf763a18747123a 0xfae209820b0b41 0x10ac01d844f011d 0x10bc0f182b90482) (w 0xae40fb408f890e 0xfbe38f821687db 0x79a1fac2b703ed 0xb441be404b8096)) (q (w 0xd7e186835f0482 0xfe61fd85cd1305 0x2c2c0658c050f9d 0x30c0ed82e48827) (w 0x107e1758684883b 0x107a211c49d120d 0x4445b1441f835a 0x44616083990106))) (q (q (w 0x59e60a816713a9 0x112e0fb8c33002d 0xc0c18483490481 0xc0c100824e8693) (w 0xb4648783bb05a2 0xdba181c2af03ed 0xb4c546436f83ba 0x19ac4b6444f81d6)) (q (w 0x118e1a4801688b3 0xcd2232c20700aa 0x15c1f6433585d6 0x178c0e8857480af) (w 0x13042858c7e83a3 0xca4223828887db 0x1a642f681ab0d6a 0x4dc4c341ab91fe))))) (q (q (q (q (w 0x14d427889931402 0x75c11e41378cd2 0x14d424d8b1e888f 0xcc2f58c4088d7) (w 0x10d429a84d51572 0x184c0038003120e 0x81c19d40078c2a 0xfaa019c05503c6)) (q (w 0x7da1f5c1e30c02 0x80c01a824f03aa 0xbfc1028c20806b 0x11ce153861088db) (w 0x184460e82bd0c41 0x14005882c88eb 0x2a6c5ba40059076 0x2e17a81dd05c6))) (q (q (w 0x17d4171c02303cd 0x17ac157862488ef 0x7742c1447985ea 0x47c225448785ea) (w 0xff427f846b176e 0x10444838bb9152e 0x14ac0f1838500ce 0x6c45fe848d0cd2)) (q (w 0x122e2db87d288d7 0x14ac5a681d30d9d 0xd411d41d38cd2 0x2a3c2248bca806b) (w 0x180447c82ff056e 0x12242f886208893 0x15942288434892b 0x8ea228ca1307c6)))) (q (q (q (w 0x1c0e9821707c2 0x14ac55c83a104ce 0x18245d58b331382 0x78c24682b70c46) (w 0x74e078882c800f 0x22133c40f1791 0xf8602883a180b6 0x75e1a481d706d9)) (q (w 0xd0a1a4c2d307c1 0xed21f0c0eb0176 0xcae165830f0656 0xd0c1bb80c306d9) (w 0x30e187866b07c2 0xc4410381050765 0xae403081f6820b 0xf8408e832a8687))) (q (q (w 0x19ac185836f0186 0x6ac21a40c3861a 0xcae188834e823b 0xa9c01a83a103ed) (w 0xbd448b80c1062a 0x774187830b0566 0xd3e18685fe862b 0x75e16881d703ed)) (q (w 0xa6c09b84330869 0xdfc1de41378d32 0x1944004436d861a 0x160c1fd83ff15ae) (w 0x4da1bbc66903b2 0x5e421a41378cd2 0x166a1bfc16101e6 0xa6c61543a1891a))))))) (q (q (q (q (q (q (w 0x123423585628767 0xed629588bb0766 0xd6c42881370ff9 0xdda09bc83b06ba) (w 0x5e416884650bd6 0x78c334830d01f2 0x212c424882d02fa 0x5e41e0843486ef)) (q (w 0x60c1cb8b630196 0x19c1fc837f101a 0xb0409b867902c6 0x16a4425837705e2) (w 0x213441d88490cee 0x20341c68b8a826f 0x6cc1588a4b105a 0x19dc2d4884b08f2))) (q (q (w 0xecc0b8885106ba 0xed45c98b8f0fde 0x213409b852b091a 0xeaa09bc6691076) (w 0x6c4033830d12ee 0xdfe4aa82d086ef 0x2c4449c86071855 0x8cc11684588757)) (q (w 0x10d42c3810b06fa 0xeec5f08b4d0a4a 0xf2a116c48d08f2 0xe14406819302e2) (w 0xf6c3f780671282 0x2144116882d0cf2 0x212c0f0848d0756 0x211c33b85a70b52)))) (q (q (q (w 0x4de09b883b109a 0x10d429a8379051d 0xa6c1d681ab0ada 0x6ae334833911fe) (w 0x30c1de82ab14cd 0x8b6188866900ce 0x108a119c1d50605 0x3cc1f9889f004a)) (q (w 0x10a42778bae804b 0x123c0328493036a 0x13bc21c8434851f 0xaae29588bb09ea) (w 0x7040ea80570011 0xcac0d98311027e 0xa202bc52b020a 0xaa417640298362))) (q (q (w 0x13fc365855502f2 0x42c1588a4b0372 0x19a40ee830b08f2 0x14ac45d82ab091a) (w 0x5c101844a82f3 0x306033830f0182 0x253a0d9c2a703ed 0x245c060812503b6)) (q (w 0x5f4033830f06da 0x2eea060c13703c6 0x7dc22582b9038a 0x19c1878025045a) (w 0x774060817d03c6 0x212433b85a91096 0xf12012c137109a 0xaac5c7805702f2))))) (q (q (q (q (w 0x78c0d58025076a 0xa2012c84d026e 0xdfa014c067061e 0x15e18781d503b6) (w 0x112a060c02503c1 0xf120bcc0170082 0x12341c2817903ba 0x19c0f1884d0182)) (q (w 0xe12060c137061e 0x37c12b848d182e 0x3d42d482a706d2 0x15c168884b03ee) (w 0x8cc060866b0186 0x213409b8067061e 0x942bd81e3004a 0x17ac03981f6804b))) (q (q (w 0x14d424d8ab903b2 0xadc5d58587086a 0x85a02bc66903c6 0x1ce0fb823b00aa) (w 0x19c22780f903ad 0xc9a060c3010cd6 0x19c22781f7152e 0xc0415b803303c6)) (q (w 0x1e0038b8e8187 0x9403480570789 0x784424817d109a 0x6f40c9828c80af) (w 0x37e0f1806700d2 0x9402b80070af6 0x30420c80c2800f 0x3c44248bf10fde)))) (q (q (q (w 0xadc5d580070066 0xb22003c02503c6 0x103c17f832507fe 0x1622012ca2d0416) (w 0xcfc120825d0776 0x82417f8067061a 0x127401e80088067 0x103c1678a2b04de)) (q (w 0x2c24562403d8ec6 0x180410e82ff0dea 0x15e549864b081e 0x22060c2ff0079) (w 0x2b2a02ac05500be 0x81412040c38cce 0x2209bc2ff054e 0x11b4306824f0102))) (q (q (w 0x77418588b7079a 0xbfc333856b0146 0x2a9c08e408187d6 0x15e02b8162823b) (w 0x1c424867910e6 0x306060800682c7 0x3041ed80330fdd 0xdf42334033800e)) (q (w 0x14cc3c288c10186 0x23e417f86010cce 0xe1425581928183 0x1fbc246806702ae) (w 0x19e401983db105a 0x211c41d80c1101a 0x58c17f803d0892 0x15c33c4033800e)))))) (q (q (q (q (q (w 0x1c17f803d1092 0x4744d2842a807b 0x2043f7848d00ce 0x19e443983db11f2) (w 0xcc30082ff007a 0x852019c0070cce 0x315a01ecb770516 0x79a02bc7fd09ee)) (q (w 0xd744b4408184ba 0x30e1ae821a8183 0x2fb408ecbf3108d 0x16b442685af1096) (w 0x10d20b1c0330cee 0x5f630088f90916 0x10340be81631091 0x16bc426884b169e))) (q (q (w 0xce01986770b5a 0x7da0b1c06f03cd 0x17c0bec2f503be 0x6e60f1842a8357) (w 0x5b20eac1d903ed 0x120403e89d50a7a 0x49a03ec19b0206 0x1840b6c19901e6)) (q (w 0x1f943f7880d030a 0x1860cb81950306 0x226c11f853518d5 0x2aac42741978536) (w 0x2de1ae80b683af 0x7f2072c0d101c9 0x20c11b81330166 0x7660ca835d0732)))) (q (q (q (w 0x1a220efc2c101c9 0x7f641681e1835a 0x35458387090259 0x33400881f91106) (w 0x27b439b89b30e9e 0x77c1608bc710ba 0x1b3c128838d06ba 0x77c4068ad10562)) (q (w 0x1a243f781ad105a 0x1845af82e90c6a 0x75c5fd83c910a6 0xd7427282eb0cc6) (w 0x4ca030c84f09b6 0x12dc1838503071a 0x107c08186390c76 0x198c0ec882d035a))) (q (q (w 0x5b2066c561101a 0x3343f7818500ce 0x1842b08bfb101a 0x18642781d709c2) (w 0xf1a066cc150e71 0x305424285f1128a 0xc1c21a83bf0772 0x18ec25c8b5d13d2)) (q (w 0x6b420f81030c72 0x3561758663007e 0x1860eb806110a1 0x4b60e78b5b132d) (w 0xfdc2268c6f0b1d 0x198c641815e83af 0x182410a415f8d12 0xeec15f84b1177e))))) (q (q (q (q (w 0x12140eb80710842 0x1b540af8535086a 0x18d431c863b14e6 0xd742d585d716be) (w 0x1be442541f9807e 0x77c429882d03f2 0x1a945fd835d0ac2 0xc5a0efc4d9032a)) (q (w 0x2d7c31a868902be 0x20341e7853f0bae 0x1f5c3d0829c83f3 0x15a41b086c313fa) (w 0x58a101c68d0b56 0x42c2f4807180e2 0x1214101884b07f6 0x4cc21a838d0726))) (q (q (w 0x40c0ca85030a7a 0x7a20b1c1d9105a 0x1bc3f285df053e 0x2456b8adf158a) (w 0x58c4718235096a 0x20b408189e90bae 0x20340fc885303b2 0x6545fd83c903be)) (q (w 0x213c33186a5021a 0x136403084e109b6 0x58e0c180b680df 0xfcc07480bf120d) (w 0x2034568819901e6 0x20b40d4885302c6 0x2fec1e487ef01fe 0x136435284e500de)))) (q (q (q (w 0x1af421a406180c2 0xfec038810a80df 0x3a6555885080e3 0x19145ba82e30afd) (w 0x3a442740ff970e 0x179c07f406180c2 0x24ba07fc6530b96 0x8ac42987210eaa)) (q (w 0x1f9414f8b930092 0x12244a5808d101a 0x73c2d5847f086a 0x1fbc50a8b351096) (w 0x2df20b1c3c91092 0x2cd462b81d988fe 0x34411b41df9092 0x2e4c40687df10a6))) (q (q (w 0x12244a5808d105a 0x11fc3448435035a 0xbac42487ef166a 0x21441e781df02c6) (w 0x23603084d91556 0x4fc16981670d5d 0x13c03d82150012 0x66c21a806d15be)) (q (w 0x40c4f4849100fa 0x1b62eb8663007e 0x21d203dc4d107a9 0x214c28183a9073e) (w 0x1cd45c9855b1142 0x212c21a8a030912 0x128c50a8b3508fe 0x2e4c56d885280fb))))))))) (q (q (q (q (q (q (q (q (w 0x10d40d68489105a 0xbac59a847f0d12 0x1fbc0c3822900fa 0x1f607488490ffa) (w 0x93c308879d0929 0x1ad413f84750d3a 0x10d42f684890882 0x65c329803f166a)) (q (w 0x294c0ec40d18fc6 0x1f20b1c52b0ab6 0x1f6046806109b2 0xea2068c3cf01a1) (w 0x140c0b8807b073e 0x10d4244855b0aca 0x1a342518b3508fe 0x212406888510f1e))) (q (q (w 0xcbc424816310a6 0x18426c808d00fa 0x22843ad4061909e 0x213c030822e80fb) (w 0x236290883a80c3 0x275a068c05f088d 0xa1c2ab416386ba 0x222c3ab87910aa2)) (q (w 0x59e37e87030e0a 0x2ee20cbc8a707d1 0x2b5c5ab419b952e 0x7520ecc7e3152a) (w 0x2d407341d585ea 0x834056c2c1015a 0x1f3c0fd874b0dde 0x2b6c4d3874102ea)))) (q (q (q (w 0x2d6160835b0732 0x18442f882af0c3d 0xc341af8201019a 0x58407981e300ce) (w 0x17402540cd8ce2 0x12e2e683f90216 0x39e23d840b0709 0x77e0fa83970e6d)) (q (w 0x20b20f4c1ad0499 0x1f3c4d341f98be6 0x30e1cc835d0186 0x77a101c35b1301) (w 0x1945f741df8306 0x1e7c34882728417 0x21241c581fc841b 0x269c3e288a105d6))) (q (q (w 0x20341ae80e483fb 0x856160819510a2 0x214a10bc22f109d 0x2aac428819502c6) (w 0x70e0e1885082c7 0x2aac0b1882d01aa 0xd740fe885281ab 0x35655580d510a2)) (q (w 0x884111862d0061 0xdac4b582db0f56 0xf643f2829900da 0x1c1437789350d06) (w 0x1f3c3e2839d0eb2 0x214c4d3868d1112 0x65406a80e906ba 0x58c416803f109a))))) (q (q (q (q (w 0x2032018caab0386 0x269c3e78759101e 0xc5c42c885306ba 0x212457b88ed0c72) (w 0x85c06a803110a2 0x213c0358aab00c2 0xabc06840318fde 0x8d41f783170012)) (q (w 0x14fc25d809102be 0x1ac331803f0562 0x18e431a85d70d12 0xe3401e406d96be) (w 0x108440e80c50962 0x16ac49481d70ea2 0x1214428835d1096 0x1b540af8535086a))) (q (q (w 0x213410a882d035a 0xfc0308217032a 0x18d418f8aab0cc6 0x29cc2eb86890c76) (w 0xc40368b5f0c72 0x1284105403d909e 0xe412580650572 0x227436781c1062e)) (q (w 0x12342958b8f1636 0x1a2403586630556 0x18e453986350bae 0x212201cc06d16be) (w 0x213c0188039007a 0x4c41f40318fde 0x1e5439087a30b96 0x1d0c3a38b73123a)))) (q (q (q (w 0xe944d482f31086 0xfc42082c103ea 0xe5c0c182628073 0x219c40a88610582) (w 0xf744f2403d9066 0x1b60fa881910c6 0x2d40ce816d0ff9 0x434251885310a2)) (q (w 0x19c555803f109a 0x2460fc808d030a 0x22c3d28acf11ad 0x89c139872d010e) (w 0x89412d83570546 0x20fc0e785ab001a 0x11bc21a84370096 0x3840e4880b02c2))) (q (q (w 0x244160803903ea 0x2114346803f1082 0x20ac25183750a42 0x253a006c5f30a42) (w 0x1c3c215869507fe 0x1fa440380630922 0x4c4ae820310c6 0x1e5439087a30e9e)) (q (w 0x1d0c3a38883123a 0x219c43681f51346 0x24a410680c08027 0x320443285e3039e) (w 0x58423784350096 0x30c43481df1036 0xfc160801306ba 0x24400685d71556)))))) (q (q (q (q (q (w 0x313c0e78c428027 0x22e402587e11062 0x11bc3ac86ef086a 0x1aac40487cf02c2) (w 0x20dc346856106ba 0x17cc00680131072 0x36555803f0122 0x2aac42880c310a5)) (q (w 0xf5a009c32f011a 0x20243e086ad073e 0x73c2d585690faa 0x3ec4948437162a) (w 0x1a3410886391062 0x20e44198af7142a 0xcbc2f98013105e 0x34428808d06ba))) (q (q (w 0x175c5558663007e 0x1b40ef880c801b 0x10ac0eb84348027 0x1b3c03184910a6a) (w 0xf5445c838d0fc2 0x16ac49481830ea2 0x20dc418880906ba 0x2272009c03d0026)) (q (w 0x4c4248b8f023e 0x18e4539889f1076 0x1be419783210c6a 0x175c00688ed16be) (w 0x198c01885211556 0x36030884f007e 0x1f1a009c275022d 0xc60ca84c106b6)))) (q (q (q (w 0x31fc44b85e118d9 0x1e54440899717ee 0x73c37e86fb123a 0x4e0ca80128073) (w 0x2c427281670235 0x954354403d832a 0x1f2a030c68d134e 0x10fc398406d8726)) (q (w 0x1d440a08ae10112 0x1f34374870d11a2 0x141428484e5007a 0xf6058835b0982) (w 0x265a043c7590111 0x1e6c1f6843b1502 0x16ac0df87790f22 0x65426080ab039e))) (q (q (w 0xc241a484628113 0xc3433782ff0412 0xae0ba802a8117 0x2461e988e90eb5) (w 0x1b2023c1cd008d 0x1b64d6868701ae 0x7a2046c08d0fdd 0x117c21640c18cca)) (q (w 0x1bf43c5879f075e 0x7e43f740c58982 0x35637c885281a3 0x3442340e19096) (w 0x45e06c888681d3 0x212208dc00510a1 0x1d2c3bb87db17ce 0x3a410b8c750e92))))) (q (q (q (q (w 0x1a7c46f8434823f 0x292c367860704a2 0x140c28285090da2 0x21ec1c6838f072a) (w 0x3a406c8195022e 0x2e1c3228b748283 0x140c21d890082bf 0x1e4452b81eb04a6)) (q (w 0xe5448e88810eae 0x1c14203838d071e 0x45c37e86fb0e06 0x3a406c8b3f0282) (w 0x45e427865f032a 0x1dc5ac8079186d 0x4620a0c65f0ca6 0xb413b82a1010a))) (q (q (w 0xb3437d83590f6e 0xe5c49b80e5028a 0x8a40a0880d0486 0x65408b80b30156) (w 0xf24428884910a6 0x47c06c82c1042e 0x292a016c84f01d2 0x2162818509183e)) (q (w 0x7ec3bc80870099 0x2674256887d1246 0x10d421b898b010a 0xe341ca8b550a72) (w 0x83c45e80b30156 0x654009865f10ba 0x21344248853042a 0x85c01686a506ba)))) (q (q (q (w 0xfc074811f01b2 0x1304424402d909e 0x134016882c809b 0x10460b402d81d2) (w 0x266c3fe4041847a 0xb045b1812b06a2 0x61c27b8564810b 0x12341cc808502e2)) (q (w 0x9b45ef863d10a6 0x213c10b82eb10a2 0x21607480d9005a 0x29541c6837b1019) (w 0x106c02040878d72 0x2ccc3118bc917a2 0x26441e881c70526 0x1d0c441891d0e9e))) (q (q (w 0x30f44068b05072e 0x1be431a80870452 0x8dc429865f1606 0x213c01f82eb001a) (w 0x2141ae80d90582 0xb4074848d042e 0x2034298899e8083 0x2cdc2b283e30ffa)) (q (w 0x1040b8818702f6 0x20b40168217091a 0xb642782eb03c2 0x1f641ec850f052d) (w 0x12b43bc87770eb2 0x2cc055898b1246 0x138415d868d0026 0x4cc1c9835d1592))))))) (q (q (q (q (q (q (w 0x23b442740138a16 0x216204882c8083 0x4341e783170081 0x1fa020c02d042e) (w 0x21e21686e308ae 0x73c16e80390231 0x2bc023806c8073 0x6541ad80310152)) (q (w 0x21a018c50b0982 0x33c06b84e10fda 0x4c56482bb008e 0x142c260819506ba) (w 0x1a1c26c80fe8027 0x214446a8ab104a2 0x213c01f884d0026 0x1304016850b032a))) (q (q (w 0x1b610b839301d2 0x234431586930135 0x115c03d8773123a 0x1b43a787510eae) (w 0x31ec02386e300fe 0x213c01f884d008a 0x13042858217032a 0x79a036c0e9005a)) (q (w 0xfc417783ff13b6 0x175c360806d06a2 0x213400988510ca6 0x3a410b802d007e) (w 0xab461b406d909e 0x124426c85df0c4a 0x1e6c3f2855117ee 0x2240df887f0f22)))) (q (q (q (w 0x1b442581cf0b56 0x1ff4428865318f6 0x21342eb80310026 0x13042858217032a) (w 0x3a4016884f007e 0x1600288488027 0x259c406894b0ff9 0x73c1ae80fb14f6)) (q (w 0x9b4108884b10a2 0x175c424848d1266 0x199401680e9007e 0x4c360884f0082) (w 0x1642124013842e 0xfec15a841903ce 0x10d42c3804f0216 0x341e18b5502ca))) (q (q (w 0x175c020802d007e 0x1ea2018c491109e 0x1c9437781cb03e6 0x1660098852809f) (w 0xf4170878b11a5 0xaea01ec1950162 0x2a64097406d8a0a 0x11743ac871302a6)) (q (w 0x1c2c35f89230ef2 0x1384000898b085a 0x136414986868003 0x17b41ad889b0c4a) (w 0x10d428187fd090a 0x5942bb814100ee 0x16410b81950082 0x2c3a03bc84f0bae))))) (q (q (q (q (w 0x22d455480790c0e 0x90c0b987fd070e 0x85c3298077101a 0x1642a480e90082) (w 0xa2415e4077909e 0x43c2f4825d0c8a 0x195401885870216 0x85c1e78665005a)) (q (w 0xf0c5aa8435090a 0xc6020884f02ca 0x114284849905bd 0x31448e82c50f0e) (w 0xc442581cf0b56 0x5945aa8435086e 0x16402083b70786 0x6541ae806d109e))) (q (q (w 0x1dc428803d0ffa 0xc6074802d042e 0x31ec59386e50001 0x203412180d3008a) (w 0x1b4023803d0062 0x65403b885106ba 0xedc10b802d0a92 0x8c2000c0e9109e)) (q (w 0x145414a891d0f2a 0xe438086fd0a36 0x15a42d581cf0fba 0x2522018c17b01a6) (w 0x2ee421487e5036a 0x57401880430092 0xd7440680d302f6 0x73c31a88510e32)))) (q (q (q (w 0x1234070867f17be 0x442985d71092 0x199401680e9076e 0x85c009884f0082) (w 0x1c6431a8b5e8003 0x1d741c883d48063 0x74408a85e10506 0x1e64381875117ee)) (q (w 0xb7c39d873d123a 0x16ac0e7817b025a 0x1e1a01cc35d0ad2 0x123401f8795188a) (w 0xedc07085ab039e 0x134428835d005a 0x214c2eb8bdf001a 0x213c00980e90002))) (q (q (w 0x1e6c624403d842e 0x89c149804f1666 0x44c01e871d0456 0xd7406980390166) (w 0x214440681cf0b56 0xc42eb8bdf01c2 0x402683b710a6 0xb40208013042e)) (q (w 0x1fba000c84f01d2 0x4e000884f065e 0x22b43f285f90e29 0x1f6c3e8895d0d92) (w 0x1d2c34586530e9e 0x25e44c488511106 0x214c28583990352 0x7d4160800d108e)))))) (q (q (q (q (q (w 0xfc426800101a2 0x1c84007402d909e 0x37439d87070f36 0x73c2d5835d1322) (w 0x1be45ef884b10a2 0x175c06881f5005a 0x1ac009883b109a 0x4423884f007e)) (q (w 0x2314527400f801a 0x13645bd89888027 0xb041cc80c30d1a 0x1b5c009880c805b) (w 0xb442980e11282 0x7d4428835d091a 0x1fbc068832f0666 0x3c424884d011a))) (q (q (w 0x4423884f007e 0x31dc20c4001801a 0x19e4000400d8842 0x4e0198852801f) (w 0x19ec000402d8002 0xe613580088063 0x11da01ec5f90fa5 0x179c32c8bb51856)) (q (w 0x27242b585b70746 0x10e08d88488083 0x12d2022c001098a 0x20b4406840f0206) (w 0x131442483db0752 0x2643028372808f 0x3f40e040498882 0x1542b2804903da)))) (q (q (q (w 0x2ca45778bc900ca 0x103c24683531476 0x4262884905fe 0x214400083db079e) (w 0xc60188045109a 0x5bc1a8888f0ff9 0x20340888435013e 0x64420a88d9105a)) (q (w 0x12744f789f10ec2 0x2afc03280550fca 0x103c3b18a37091a 0x2124022884d0cda) (w 0x169c000800f098a 0xc6423802d0062 0xc601883b110a1 0x1164268c2f108d))) (q (q (w 0x21242d780411095 0x433c8677098a 0x1144288031109a 0x1065f480008063) (w 0x2018c03110a1 0x19dc000404597e2 0x7fc23989388093 0x212c416848d03b2)) (q (w 0xd6c0c380831092 0x1b0402280430b16 0x402485a90b4e 0x250a021c0b10062) (w 0x1ff442581d9054e 0x169c02288490086 0xc400080490b52 0x2021c00107be))))) (q (q (q (q (w 0xc4021804d949a 0x2032018c851005a 0x212441d8043869a 0x45f48045108e) (w 0x1660e9883a809f 0x20ec036c2b70c45 0x1d2c3ed875b0bf2 0x12340f183a51386)) (q (w 0xc4000884900b2 0x4009804f008a 0x145c28f8060809f 0x1d4403d80619116) (w 0xd740bd880f073e 0x65a03bc68d0162 0x19c40cf81030e66 0x211c1d4880d105a))) (q (q (w 0x403cc0950ffa 0x13c02080770162 0x40098031008a 0x1d4203fc0451092) (w 0xd74407810900c2 0x21e000807900c3 0xb7c12c85710689 0x145c450891d1116)) (q (w 0x4843a787510886 0xb541cf81090cee 0x1a34000835d101e 0xff40dc4089830e) (w 0x15400481970906 0x19c409f88e30206 0x20b442383a9101a 0x2241ae81870106)))) (q (q (q (w 0x1fc0208045010e 0x1144248031009e 0x92402c4045805a 0x11c026884c809f) (w 0x20c0448001001e 0x3e1ae80b1030e 0x3c03c807700c1 0x211a007c5490002)) (q (w 0x10e007883b0086 0x11e0078001009e 0x10e01880430089 0x136000800f00b1) (w 0x1340aa8503166d 0x11c41d87fd036e 0xc40228043001e 0xc60ac8678801f))) (q (q (w 0xb40208001001e 0xfe4063400f8fde 0x1060f18065051e 0x532021c2850c21) (w 0xd4a022c0b9026a 0x1652023c2ff00ce 0x1362208a9506a2 0x21344238047001d)) (q (w 0x66c00b404f9092 0x255407a80eb00b6 0xbfc18682090116 0x1560078849105a) (w 0x29c2b8841305ad 0x19dc5bf8991034a 0x1f0c1ae8279101a 0xbc400786730d1a)))))))) (q (q (q (q (q (q (w 0x1661cc83cf0002 0x64c0ab81a51019 0x19c2468a4100ae 0x3c424805910a2) (w 0x20ea02bc2ff009e 0x212c02b805981be 0x4c007884900aa 0x2e644aa40558002)) (q (w 0x15e416800f0116 0x6943fe81571019 0x2902030c00f0362 0x18417e80670326) (w 0x3c424805500ae 0x3c4248059009e 0x25c16d4055909a 0x15e007810d05b2))) (q (q (w 0x1d3c01788830159 0x80c095897d0106 0x4340c7835b09da 0xbe1cc82c1001e) (w 0x15202ccbf30001 0x196000858b023a 0x13b41a8814f0ff9 0x134c406883b004e)) (q (w 0x23643b780f31186 0x15240738ac50936 0x24645778a670066 0x940338ae7003a) (w 0xbfc007840f064a 0x42c5805500ca 0x8c1fa401d805a 0xbfc207832515ce)))) (q (q (q (w 0x1a4032802500ce 0x56a00ec00f003a 0x2122011c0f302c2 0x1c429405581be) (w 0x1ff2032c001003a 0x25241c2407796ca 0x1242d3848d1772 0x20ec02c884900c2)) (q (w 0x1860078067105a 0x184007805900a9 0x2e644aa812480c3 0x16a4507884b014e) (w 0x19dc1cf81750a3a 0x1bcc3fe880d06b6 0x164424806706ee 0x74000884d1076))) (q (q (w 0x1940078061061a 0x1e600e884c80b3 0x1f9203fc3650001 0x63403a81711806) (w 0x1ff4319810f17c6 0x2b640d789a1104e 0x212c0d581d512aa 0xcec100807f0b52)) (q (w 0x142c15b806703c6 0x3c030830d097e 0x16403c80650002 0x164078806080cb) (w 0x19600080651092 0x164032801b10a1 0x400e800700c2 0x1dc4244007908e))))) (q (q (q (q (w 0xfe4073806e8037 0x1ff442588ad0cb2 0x1c007806710a2 0x213402cc0010b52) (w 0x9e00e802706a2 0x264c0b083f90869 0x203442887fd1096 0x400785a900ce)) (q (w 0x1c251802f004e 0x2e4483891880c3 0x58405f82d7086a 0x3cc0cc899300ce) (w 0x18443388151006 0x19cc007802f004e 0x400384a3003a 0x2142013c0490b4e))) (q (q (w 0x6e00780270036 0x20c0088401098d 0x5d44d881fb01b6 0xd6c33c827b08b6) (w 0xb04007810d0036 0x128c013804f0732 0xcf2008c001000e 0x2124251880d0752)) (q (w 0x9c0088007001e 0x15a008c83b105a 0x16340f8875b0f2e 0xe64160835d03f6) (w 0x128c0c0802f109a 0x44024801d000e 0x5fc02087e48037 0x43405b87fd1096)))) (q (q (q (w 0x16a44248007001e 0x1c2518001009e 0x1d3c2c6807c804f 0xd740138beb04f6) (w 0x1c251804f0732 0x5844e683a0804f 0x1c3fc880d0ffa 0x2d2017c849001e)) (q (w 0x20340d283a109b2 0x3c0868849005e 0x9c00384a3009e 0x20b400880490036) (w 0x401988531076 0x2dbc09e80588023 0x26440b880cb06a2 0x29c48e8129024a))) (q (q (w 0x71c4ca88c70e86 0xadc12081f703de 0x19c2d382c100d2 0x213428883a5001e) (w 0x3134120401b803a 0x10142f382b713fe 0x19c350801b1032 0x40038033003a)) (q (w 0x1242d3800f00d2 0x7bc18e401b8022 0xb0400780691352 0x203400086770b4e) (w 0x3c03480670d42 0xb4008801b000e 0x6c02a800e8037 0x332008c82d0022)))))) (q (q (q (q (w 0x6e3388023090a 0x440038381001d 0x5f40ea8092804f 0xae4248803b005b) (w 0x13b463983f901ce 0x40a887fd038a 0x118c1a78027003a 0x3c07c830d00ce)) (q (w 0x1242d380070ce2 0x23c016402f8022 0x71420282b90922 0x74073801b0076) (w 0xd3c01380010066 0x3e4186806708c6 0x169c0038671001e 0x212401780110092))) (q (q (w 0x8044a289468037 0x123423189190856 0xcc00e8067032e 0x3c07c85a7061a) (w 0x400380110ce2 0xcc42980490036 0x276c4d0401b8002 0x78c1af81f70402)) (q (w 0xc340338671056e 0x400e803301f2 0x6c0038011001e 0x46029800e800f) (w 0x11a4134866d1099 0xcc20884b50852 0x1c00085ad0b4e 0x6e008800f01ee)))) (q (q (w 0x49406481b10332 0x3c07b8011024e 0x109c1ff884a803b 0x169c426840f004f) (w 0x1c00085ad0b5e 0x25c4426402d8092 0x16b4007805d0012 0xb22017c0070002)) (w 0xb4164403b80ba 0x742d6802f109a 0x1c00086730432 0xec00f0092))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,983093),(2,16979329088),(3,434216),(5,76473007694820935024934952),(6,8560325195777231667396),(7,1245237),(8,9195020341),(9,1032313),(10,12953264180),(11,8560118003803140194344),(12,64684800195310100008870021),(13,8265109705812242931765),(14,118210386378805),(15,604184865318429909888865058949),(17,1108003719524638873),(18,1040457422433624104),(19,1044943974329000036),(20,1013396238089224232),(21,38388006850631809420746781),(23,968349245424607285),(24,15033376793),(25,2089081),(26,574460400068223070638363279400),(27,16711950376),(28,70126220951342271513641092),(29,1040449721691349126),(30,1044961022732509295),(31,2040039),(33,1144045712428351665),(34,66499000599473590805667987),(35,1040455223410368552),(36,852021),(37,76775276079239883865366569),(38,792358098261036674056595185719),(40,84121834545192),(45,84121834528808),(47,9195003944),(51,10268778536),(53,2040001),(54,1071984268623224872),(56,584376917663376681137812709417),(57,574473698252265859756737200168),(61,38387896201692564689485856),(64,797227852612673577),(66,55010810729384443447353369),(72,38388006954214600984723504),(74,4686036011200463429657),(78,127008962437172),(80,105563586273341),(81,127008962355252),(82,8080498149338322731155),(93,84122639949876),(94,81922609283100),(96,136904567087144),(106,16711983230),(112,16711139428),(115,118211392774184),(119,828750303037956231),(120,123708011634809),(128,1108003719927292039),(130,968374534258720808),(131,127008022847654),(133,15369609380),(135,134155788370125),(141,15100510272),(142,14362288225),(152,1013430876330262687),(155,1040432680737505320),(157,990912328974688415),(161,1040449725516931204),(163,8560320694376492990597),(164,628943666141044532477641040031),(165,136901613223976),(175,1139538264443289764),(176,118211392823449),(180,68010157747890537482051728),(187,8412152194057900466201),(188,574473698805677192465142054952),(196,139104194699489),(203,1108009217821343894),(208,716156463458975889),(211,8302016732251100012701),(217,8560118008750942519336),(221,1013431976714248337),(237,90718635196456),(238,125905154768936),(241,1908776),(242,125905155432500),(243,774709854475821097),(251,8560118009300698333224),(258,127005338427432),(259,100616522227752),(260,127005875298344),(264,76776087749503674897670348),(265,819750800901324841),(284,1031427681042202664),(285,8560118009300832780328),(290,38388006918185803495940137),(291,16711868468),(303,12819341489),(304,1139511872674177076),(307,8744801653060773011664),(308,628947897159989211547749826710),(312,38387453524891682856165414),(318,968387732492722311),(328,4686035998006323896349),(338,64682217385380667170676761),(339,11879702568),(345,9002839860471919697972),(347,12953460776),(348,11879456808),(353,8120999977),(355,15301812265),(356,1040449721691324548),(357,12282388532),(370,846777896022474804),(371,14020088513049064284189),(373,16712015912),(378,15638241320),(379,136901614297140),(386,106115287646248),(389,16443547700),(391,101715093651496),(392,101717106917416),(393,9150449853405433364521),(394,1031410636598706216),(396,139100906020916),(397,604184865318429929678664278057),(401,136904768413748),(404,139100905914420),(406,1022420481855488052),(408,1022418281489924148),(410,1148554810553204776),(411,968361341596360756),(415,8560113500203512963112),(416,1139548159778988084),(417,8560118002702890442792),(419,828750302635139124),(421,11806479192864413949969),(426,136903627317300),(435,68010157882999076662984851),(436,84122639843380),(439,8449437548705657290792),(440,1139536614906896436),(446,12483698728),(449,139102986289204),(450,114362498097192),(452,136904768167988),(461,1044962122311065735),(465,139103724937380),(467,1044961022799028276),(470,140204712960052),(484,983142),(495,14362288153),(498,855785096552194183),(499,136345952133145),(508,15369609352),(516,38387195238940657437827097),(523,38388006873149807222194205),(526,6936804518167793008680),(536,73752924452052735045443636),(542,8560302678328582004868),(546,15436029993),(549,574473698252265853157117050920),(552,1067476821175042208),(553,38388006895679900658098201),(554,8707800064226497757277),(560,14362877977),(579,1062975419294580776),(599,136904567349432),(602,122060220711062),(638,138553499295900),(640,123708950970527),(652,70126220901775185808523398),(712,314465182133594509408584589334),(716,37783433354935644885319712),(766,828754151395762311),(781,76775497453693314849685697),(792,130857387729111),(848,7932969247588931018888),(876,38388006895662306659917849),(884,15385147558008749203476),(917,216060075294796),(933,3547447),(940,3547457),(941,1720444885033402430),(949,1121530463204860088),(952,16643792921),(966,127008693756039),(983,15503843494),(984,125909181988997),(993,4686035992508094652447),(1084,10268852361),(1093,3416445),(1098,1013432525530955935),(1106,87421443301508),(1112,8301863582922177691793),(1113,123709957873817),(1115,134155922612429),(1137,122060220391559),(1138,14093884498192558989367),(1142,2039992),(1147,15101296800),(1164,127557107761288),(1165,123709756547225),(1192,84122774044702),(1194,100615582834820),(1202,75566055071195379098968221),(1208,127008022667411),(1210,136901613223960),(1213,86321931657350),(1215,139103590383803),(1234,9298230997419579539653),(1250,11437373174605322436639),(1254,123709890871453),(1259,38388006873149807557795872),(1267,19647332212727234408218646),(1269,16712114228),(1272,118210789040275),(1290,16711983319),(1309,127008962781399),(1318,8121016361),(1331,1044960471164297352),(1338,1004420928229703839),(1346,139103590686896),(1367,38387896201692564555038751),(1379,127557308375089),(1393,127008492937366),(1394,1108003719927685279),(1397,127556637565063),(1401,255035295425001063863829135382),(1402,136905708437688),(1405,1040453574142902404),(1406,1720444885033402462),(1424,136905708314808),(1428,1044960472708284614),(1433,129757943177392),(1435,15101313184),(1442,135255434215631),(1449,1044962122244219013),(1455,17114800372),(1466,1139538264443338916),(1472,1044953324808372359),(1474,118211392823431),(1484,125909182128261),(1485,11806488200064943972400),(1505,1144037465621373086),(1524,8120885273),(1529,8120967255),(1533,138548934877277),(1542,1035953266741813289),(1557,139103322218702),(1596,15237582609869884022815)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2728370 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x2132016cb530591 0x1c00080418b5a 0x10a42348268809f 0xbc027840f15c6) (w 0x169c00080330036 0x169c0088b808037 0xbe0258c0c8023 0xcc0cb8011005a)) (q (w 0x19c400380010b4e 0x3a027c00f01f2 0xbe0038001005e 0xbc01d840f1231) (w 0x13c00d80230022 0x19c42d380010066 0x74024800f01f2 0x9f431884028023))) (q (q (w 0x2bec1348bc308e2 0x103c336800301ee 0x1c02080488007 0xec013401b8002) (w 0x25c420780030012 0x169c00780330036 0x400380490b5e 0x186c3c6802c8037)) (q (w 0x22cc246852908a2 0x1242d3801b037a 0x440008033001e 0x5ac0a486a08037) (w 0x2418d81390836 0x14dc00f88e3096a 0x8c21a86330c7e 0xcc003804b0b9a)))) (q (q (q (w 0x440d180f30002 0x3034007801b02c2 0x2462008c001000e 0x25c4207802310f2) (w 0x6c2d380110cda 0x211c008c049001e 0x10d401e8afc8037 0x22cc28085cd0a06)) (q (w 0xcc429800f1236 0x14040d3401d8002 0x7e007891b091a 0x9e00080110239) (w 0x2e641d180811509 0x214442680271092 0x402485ad001e 0x1214038402d800e))) (q (q (w 0xb9a017c4350bd2 0x1f543fe84d91116 0x203400e801f11ee 0x211c41d87c3037a) (w 0x20b4429868d048a 0x3c01680271092 0x1c02485ad0022 0x16bc42580010066)) (q (w 0x4600080070092 0x25ec4e680a5005d 0x244aa866f168a 0x442b5839b1732) (w 0x3c0138849109a 0x169c00380010b5a 0x99422a401d8092 0x42c44581e70d56))))) (q (q (q (q (w 0x10d43a885e907f6 0x1a343f281690696 0x25543378b45091a 0x15ac1cd8b990012) (w 0x6942d385ad109a 0x743fe802b101a 0x20ec1ae803310a6 0x1c024801101e2)) (q (w 0x2124000801b005a 0x1d6a00fc00f004e 0x167c37485f90faa 0x6ec1c682fb09b2) (w 0x29c21a852706ce 0x18c45881a107f2 0xac40681a5003e 0x2554004801d0ffa))) (q (q (w 0xe6c00d8b99168a 0x20ec2b5866f06ba 0x2124429884d01e2 0x169c007802d004e) (w 0xcc00380490b5a 0x16bc42580110002 0x600080070092 0x40ee82f502bd)) (q (w 0x418c897e800f 0x4600a883a801f 0x8ec00b825f07c9 0x6e00082070622) (w 0x1fba00ec511155d 0x1fba00fc001061e 0xa9c01a80090176 0xcc419483190042)))) (q (q (q (w 0x179c5ba8487065a 0x8600082f503ba 0xdf42fe813b0389 0x5c225843515d6) (w 0x19c085817903ee 0xbd40ee80e7004a 0x112a012c001062a 0x92013c00900b6)) (q (w 0x15241e7831509fa 0x7c01087ef0002 0xcc4274021908e 0x8c0018008804b) (w 0x19b445b8971074e 0x42e6830b0ad6 0x844278549088a 0x443f78847004a))) (q (q (w 0xca2008c7ef0002 0x9c19680510366 0xacc17a83a316ea 0x8600081dd0616) (w 0x464278bf30021 0x4600883e70cf1 0x213a011c4310011 0xe243f740118022)) (q (w 0xb62e880258002 0x2e1453a402f8022 0x43c1d3800911c6 0x214a019c0010616) (w 0x28541d688470812 0x19cc1e4883b10a2 0x259201ac00100d6 0x240f281470a6e)))))) (q (q (q (q (q (w 0x1914325810115ca 0x13645fd83370066 0xd4416403b8002 0x214a01ac02f0022) (w 0x52c19a84af054a 0x8a01ec0010616 0x19343258101017a 0xcdc4eb803306a2)) (q (w 0x1ff440686630076 0x114c14886d9108e 0x65435285cb0616 0x19cc1e4803d03ea) (w 0x1ac41d80d50002 0xd4008802f105a 0x1fbc52683148023 0x129426340238002))) (q (q (w 0x279c03d86790efa 0x137c273818b0e56 0x24420b87e50bf6 0x5c14982b903de) (w 0x14434680a103ee 0x84159802710a2 0xc2c0ee82f5061e 0x20ec00983990b16)) (q (w 0x8c3fe87ef002a 0x5e52680010022 0x16640c583430fc9 0x1ff405085df0d1a) (w 0x8418a858110a2 0x20ec18581dd061e 0x213c00987ef002a 0x622010c001005a)))) (q (q (q (w 0x2144007824f0c0a 0x112011c0010146 0x1ebc5cd843506a2 0x9e0d881ef043e) (w 0x271440681311129 0x1f6c3ac874b004e 0x2428186c70cee 0x1e3445b88470aba)) (q (w 0xc2c51d8b99091a 0x1a3400a883b0732 0x442481b10026 0x188a013c011109a) (w 0x1e343d782130502 0x13bc21a860308fa 0x44424802709ea 0x4c2013c84d0b6e))) (q (q (w 0x6840b4843509fe 0xac4068951034a 0x22dc42383690012 0x28451d8b990f1a) (w 0x8c35280270ffa 0x21342b585b70042 0x213c00980170732 0x212400a883b005a)) (q (w 0x4008830b0fde 0x8600082e4802f 0x27aa011c0010175 0x416540278002) (w 0xb600089748057 0x982017c0010645 0x419440338002 0xee0008176806b))))) (q (q (q (q (w 0xd0201ec001068d 0x41b840418002 0x1260008382808b 0xda2025c0010139) (w 0x417b404f8002 0x14e000824680a3 0x52a02ac00106a9 0x40ee40578002)) (q (w 0x56000801480b3 0xc1202dc001061d 0x40ed405d8002 0x18e000831080c3) (w 0xdba032c0010471 0x420e40698002 0xa6000802880df 0x412005c0010015))) (q (q (w 0x8c09140018002 0x3bc01e88a50012 0x4600888488047 0x1c615847d0015) (w 0x2e008800790a2 0x285400b8095109d 0x4c427400b8016 0x2e50a800b007b)) (q (w 0x2a140198285049d 0x213a007c00f0312 0x219a019ca15149a 0xc4c0198a3b001e) (w 0x25408683cf142a 0x213c00b80110016 0x28544278013142a 0x2c1ef80168017)))) (q (q (q (w 0xe641498af2801f 0x1c1e480e1150a 0x1ff442780d9030e 0x15bc4288045108e) (w 0x3c01b884e800f 0xa4c4f340138022 0x17e459b862302e2 0x1f6c472875b0a06)) (q (w 0x7d406c82f90e96 0x12341cc83c9108e 0x2c00780070b9a 0x1e00980170022) (w 0x1c2b780e1109d 0xa2c11d4007801e 0x17415b806d00e6 0x16451d848d1076))) (q (q (w 0x2e008800705ea 0x2c0088a3b0889 0x20ea005ca15109e 0x5c003800b08c2) (w 0x9c408d4007905a 0x3e0d280228017 0x1fbc02782f50035 0x18c034806500b2)) (q (w 0x17c3d84011800e 0x164003810b087a 0x213a009c03105ea 0x1c00980178182) (w 0x4c1ef80168027 0x12c2228011000e 0x2c82008c84f000e 0x1c00880510cca))))))) (q (q (q (q (q (w 0x4600a87ee800f 0x213403780030591 0x16bc2d4835100b6 0x1b043468677003a) (w 0x212440681831096 0x1c1634013800e 0x146401a8020802f 0x21340018137009e)) (q (w 0x19c0f186770b52 0x4c428801700b6 0x20ec423884f0fde 0x1dc400386c11096) (w 0x104402740039092 0x19c0f1812514ce 0x5c003805b0027 0x211c42787ef01e6))) (q (q (w 0xe42480030ee2 0x492009c0070025 0x18c07c8067009e 0xc400840018002) (w 0x18400440038006 0x4610281068013 0x212a001c003109d 0x15c3b5401b800e)) (q (w 0x211c001802705d6 0x7401d802c803b 0x9c57a80070006 0x211c42480030cc6) (w 0xc5f9884e8007 0x2554030833e803b 0xbc04240218612 0x19cc1e485d7004a)))) (q (q (q (w 0xe41d8003003a 0x2124001806b0039 0x5e407680088007 0x78c03380130822) (w 0x2602d848d070a 0x103c0088b290091 0x11c0044011891a 0x5c42380030002)) (q (w 0x15442740018fde 0x2402987f68013 0x2132000c001108e 0x169c2d488510022) (w 0x1c00d80030cee 0x2004c01b0586 0xe2000c009012a 0x103c0a189f10c96))) (q (q (w 0x20b442685c116a6 0x6c33b85a90006 0x99c42640018002 0xc003848d1666) (w 0x16bc41d82b70b4e 0x400d86770b52 0x211c029884f108e 0x2602888ec8003)) (q (w 0x100c1b1804d10a1 0x10ac2c8874f0032 0x5d428e8c7901c6 0x1ff4406848d00ce) (w 0xa42d384a305e2 0x82008c0070006 0x20b433782090056 0x3c2d38011109a))))) (q (q (q (w 0x1fbc00a883b0006 0x6c00f86770b52 0x2007c84f0002 0xb0c427800f17d2) (w 0xdc007c84f0036 0xb447640118006 0x2b1c4f34013801e 0x2c06c8399030e)) (q (w 0x1043fe85ab03ea 0x6c428884d105a 0x4c008803f0002 0x175c33f863d091a) (w 0x2e0078003004e 0x11344d280431665 0x36108842f001a 0x12342eb800b0d4a))) (q (q (w 0xfc00084a30d82 0x2e0038003001e 0x1b0424685d70019 0x140038003007e) (w 0x128c00185490016 0x3c004800f0002 0x214c0138b5e8003 0x1007a)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h36 h42 h56 h58 h59 h64 h100 h106 h108 h120 h128 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3995 u42 42) u106 106)
  have u81 := (R (R Z3996 u42 42) u106 106)
  have u33 := (R (R Z4081 u42 42) u106 106)
  have u97 := (R (R Z4082 u42 42) u106 106)
  have u53 := (R (R Z4118 u42 42) u106 106)
  have u117 := (R (R Z4119 u42 42) u106 106)
  have good : Claims4 f s2728370 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3953,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z967,Z1757,(R u120 Z2837 120)⟩,⟨(R Z349 u69 69),(R u85 Z1156 85),(R u120 Z2047 120),(R Z3100 u128 128)⟩,⟨Z556,Z1384,(R Z2381 u106 106),Z3436⟩,⟨Z786,Z1543,Z2589,Z3729⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4024,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1001,(R (R u100 Z1865 100) u108 108),(R (R u120 Z2909 120) u128 128)⟩,⟨(R u65 Z447 65),(R Z1205 u56 56),(R (R Z2112 u97 97) u106 106),(R u121 Z3144 121)⟩,⟨(R Z613 u108 108),Z1430,Z2404,Z3512⟩,⟨Z808,Z1566,Z2643,Z3787⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4072,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1040,(R u37 Z1911 37),(R u121 Z2937 121)⟩,⟨Z497,(R u57 Z1239 57),Z2230,Z3211⟩,⟨Z697,Z1470,Z2428,Z3572⟩,⟨Z824,Z1597,(R u120 (R u100 Z2679 100) 120),Z3866⟩⟩,⟨⟨⟨Z184,Z4141,Z184,Z184⟩,(R u85 Z1106 85),(R u37 Z1970 37),(R u121 Z3027 121)⟩,⟨Z530,Z1325,Z2343,Z3323⟩,⟨Z756,Z1515,(R Z2485 u128 128),Z3639⟩,⟨Z926,Z1638,Z2770,Z3902⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3965,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z971,Z1785,(R u120 Z2841 120)⟩,⟨Z371,(R u85 Z1167 85),(R u120 Z2051 120),(R (R Z3104 u108 108) u128 128)⟩,⟨Z560,Z1391,Z2387,Z3445⟩,⟨Z790,Z1547,Z2593,Z3758⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4039 u42 42) u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1014 u28 28),(R (R u100 Z1869 100) u108 108),(R u57 Z2924 57)⟩,⟨Z460,Z1216,(R Z2191 u59 59),(R (R Z3180 u58 58) u64 64)⟩,⟨(R Z617 u108 108),Z1434,Z2413,Z3521⟩,⟨Z812,Z1582,Z2649,Z3793⟩⟩,⟨⟨⟨Z158,(R (R Z4115 u42 42) u106 106),Z158,Z158⟩,(R u85 Z1060 85),(R u101 Z1934 101),(R u121 Z2941 121)⟩,⟨(R Z510 u106 106),(R u57 Z1251 57),(R (R Z2247 u36 36) u42 42),(R (R Z3236 u59 59) u64 64)⟩,⟨Z718,(R u85 Z1488 85),Z2435,Z3578⟩,⟨Z894,Z1602,(R u100 Z2683 100),Z3875⟩⟩,⟨⟨⟨Z188,Z4153,Z188,Z188⟩,(R u85 Z1110 85),(R u101 Z1986 101),(R u121 Z3037 121)⟩,⟨Z539,Z1337,(R Z2351 u42 42),Z3331⟩,⟨Z772,Z1527,(R u57 Z2490 57),Z3665⟩,⟨(R Z932 u81 81),Z1649,(R u120 Z2791 120),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3972,(R u1 Z43 1),(R u1 Z43 1)⟩,Z982,(R u100 Z1800 100),(R Z2858 u117 117)⟩,⟨Z403,Z1180,(R u120 (R u100 Z2056 100) 120),(R u57 Z3112 57)⟩,⟨Z569,Z1422,Z2392,Z3465⟩,⟨Z794,Z1556,(R Z2615 u59 59),Z3764⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4057,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1023,(R u101 Z1891 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨Z471,Z1222,Z2214,Z3194⟩,⟨Z645,Z1438,Z2417,Z3545⟩,⟨Z816,Z1586,(R (R Z2668 u36 36) u56 56),Z3818⟩⟩,⟨⟨⟨Z175,(R (R Z4122 u42 42) u106 106),Z175,Z175⟩,Z1076,(R u101 Z1939 101),(R u121 Z2945 121)⟩,⟨Z518,(R u121 Z1274 121),(R u101 Z2313 101),(R Z3261 u128 128)⟩,⟨Z724,Z1500,(R Z2458 u64 64),Z3615⟩,⟨Z901,(R Z1627 u28 28),(R u100 Z2687 100),Z3880⟩⟩,⟨⟨Z293,Z1129,(R u101 Z1998 101),(R u121 Z3041 121)⟩,⟨Z544,Z1341,Z2365,Z3341⟩,⟨Z777,Z1533,Z2554,Z3690⟩,⟨Z941,(R Z1656 u128 128),(R u120 Z2795 120),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3979,(R u65 Z65 65),(R u65 Z65 65)⟩,Z989,(R Z1817 u97 97),(R u120 Z2892 120)⟩,⟨(R u1 Z411 1),Z1193,(R u57 Z2083 57),(R u121 Z3132 121)⟩,⟨(R Z590 u28 28),Z1426,Z2399,Z3505⟩,⟨Z804,Z1560,Z2636,Z3780⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4064,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1036,(R u37 Z1906 37),(R u121 Z2933 121)⟩,⟨Z486,(R u120 Z1227 120),(R Z2220 u108 108),(R Z3207 u128 128)⟩,⟨Z657,Z1442,Z2424,Z3566⟩,⟨Z820,Z1591,Z2675,Z3830⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4132,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u21 Z1083 21),(R u37 Z1960 37),(R u121 Z2977 121)⟩,⟨Z522,(R (R Z1310 u28 28) u58 58),Z2329,Z3318⟩,⟨Z749,Z1511,Z2465,Z3619⟩,⟨Z922,(R (R Z1632 u28 28) u64 64),(R u120 Z2691 120),Z3885⟩⟩,⟨⟨Z331,(R u21 Z1133 21),(R u100 Z2042 100),(R (R (R (R (R Z3075 u28 28) u58 58) u59 59) u64 64) u188 188)⟩,⟨Z548,(R (R Z1366 u28 28) u59 59),Z2375,Z3427⟩,⟨Z782,Z1539,Z2579,Z3724⟩,⟨Z954,(R (R (R Z1734 u33 33) u36 36) u42 42),Z2806,Z3940⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3954,(R u65 Z19 65),(R u65 Z19 65)⟩,Z968,(R (R Z1763 u97 97) u106 106),(R u120 Z2838 120)⟩,⟨(R Z352 u69 69),(R u85 Z1157 85),(R u100 Z2048 100),(R (R Z3101 u108 108) u128 128)⟩,⟨Z557,Z1388,Z2382,Z3437⟩,⟨Z787,Z1544,Z2590,Z3742⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4025,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1002,(R (R u100 Z1866 100) u108 108),(R (R u120 Z2910 120) u128 128)⟩,⟨(R u65 Z450 65),(R Z1206 u56 56),Z2170,(R u121 Z3150 121)⟩,⟨(R Z614 u108 108),Z1431,Z2409,Z3514⟩,⟨Z809,Z1571,Z2644,Z3789⟩⟩,⟨⟨⟨Z141,Z4077,Z141,Z141⟩,Z1041,(R u37 Z1913 37),(R u121 Z2938 121)⟩,⟨Z499,(R u57 Z1242 57),Z2233,(R (R Z3232 u59 59) u64 64)⟩,⟨Z701,(R u85 Z1475 85),Z2430,Z3574⟩,⟨Z825,Z1598,(R u120 Z2680 120),Z3868⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4146,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u85 Z1107 85),(R u37 Z1972 37),(R u121 Z3028 121)⟩,⟨Z531,Z1328,Z2344,Z3325⟩,⟨Z757,Z1516,(R (R Z2486 u108 108) u128 128),Z3641⟩,⟨Z927,Z1643,Z2771,Z3903⟩⟩⟩,⟨⟨⟨⟨Z35,Z3966,Z35,Z35⟩,Z972,(R u100 Z1796 100),(R u120 Z2842 120)⟩,⟨Z372,(R u85 Z1168 85),Z2052,Z3105⟩,⟨Z564,Z1392,Z2388,Z3446⟩,⟨Z791,Z1551,Z2594,Z3759⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4050,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1015 u28 28),(R (R u100 Z1870 100) u108 108),(R u57 Z2925 57)⟩,⟨Z462,(R u120 Z1217 120),(R Z2193 u59 59),(R (R Z3181 u58 58) u64 64)⟩,⟨Z618,Z1435,Z2414,Z3522⟩,⟨Z813,Z1583,Z2651,Z3797⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4116 u42 42) u106 106),(R Z163 u36 36),(R Z163 u36 36)⟩,(R u85 Z1062 85),(R u101 Z1936 101),(R u121 Z2942 121)⟩,⟨Z512,(R u121 Z1265 121),(R u37 Z2278 37),(R Z3258 u128 128)⟩,⟨Z719,(R u85 Z1490 85),Z2439,Z3579⟩,⟨Z896,Z1603,(R u120 Z2684 120),Z3876⟩⟩,⟨⟨⟨Z287,Z4166,Z287,Z287⟩,(R u85 Z1111 85),(R u101 Z1987 101),(R u121 Z3038 121)⟩,⟨Z541,Z1338,(R Z2354 u42 42),Z3333⟩,⟨Z773,Z1529,(R u121 Z2516 121),Z3668⟩,⟨(R Z933 u81 81),Z1653,(R u120 Z2792 120),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3973,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z983 u81 81),(R u100 Z1801 100),(R u120 Z2886 120)⟩,⟨Z404,Z1182,(R u120 Z2057 120),(R u57 Z3117 57)⟩,⟨Z580,Z1423,Z2394,Z3467⟩,⟨Z795,Z1557,(R Z2616 u59 59),Z3775⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4058,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1026,(R u101 Z1895 101),(R u121 Z2930 121)⟩,⟨Z473,(R u120 Z1223 120),(R Z2217 u108 108),Z3204⟩,⟨Z648,Z1439,Z2418,Z3547⟩,⟨Z817,Z1587,(R (R Z2672 u36 36) u56 56),Z3820⟩⟩,⟨⟨⟨(R u100 Z176 100),(R (R Z4123 u42 42) u106 106),(R u100 Z176 100),(R u100 Z176 100)⟩,(R u21 Z1077 21),(R u101 Z1941 101),(R u121 Z2973 121)⟩,⟨Z519,(R u121 Z1277 121),(R u101 Z2317 101),(R Z3262 u128 128)⟩,⟨Z746,Z1501,(R Z2459 u64 64),Z3616⟩,⟨(R Z906 u17 17),(R (R Z1628 u28 28) u64 64),Z2688,Z3881⟩⟩,⟨⟨(R Z297 u69 69),(R u21 Z1130 21),Z2011,Z3052⟩,⟨Z545,(R (R Z1363 u28 28) u59 59),Z2369,Z3351⟩,⟨Z778,Z1536,(R Z2562 u58 58),Z3716⟩,⟨Z943,(R Z1657 u128 128),Z2796,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3980,(R u65 Z67 65),(R u65 Z67 65)⟩,Z990,(R u100 Z1848 100),(R (R u120 Z2906 120) u128 128)⟩,⟨(R u65 Z434 65),Z1194,(R u121 Z2102 121),(R u121 Z3137 121)⟩,⟨(R Z591 u28 28),Z1427,Z2400,Z3508⟩,⟨Z805,Z1561,Z2639,Z3783⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4068 u42 42) u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1037,(R u37 Z1907 37),(R u121 Z2934 121)⟩,⟨Z488,(R u120 Z1228 120),(R Z2221 u108 108),(R Z3208 u128 128)⟩,⟨Z660,Z1445,Z2425,Z3568⟩,⟨Z821,Z1592,(R u100 Z2676 100),Z3841⟩⟩,⟨⟨⟨Z181,Z4133,Z181,Z181⟩,(R u21 Z1085 21),(R u37 Z1961 37),(R u121 Z2979 121)⟩,⟨Z524,(R (R Z1311 u28 28) u58 58),Z2332,Z3319⟩,⟨Z751,Z1512,(R (R Z2482 u108 108) u128 128),Z3620⟩,⟨Z923,Z1633,(R u120 (R u100 Z2692 100) 120),Z3886⟩⟩,⟨⟨Z334,(R u21 Z1142 21),(R u120 (R u100 Z2043 100) 120),(R (R (R (R Z3076 u28 28) u58 58) u59 59) u188 188)⟩,⟨Z550,Z1372,(R Z2377 u106 106),Z3432⟩,⟨Z783,Z1540,Z2580,Z3725⟩,⟨Z956,(R u100 Z1750 100),Z2823,Z3944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3958,(R u65 Z21 65),(R u65 Z21 65)⟩,Z969,Z1765,(R u120 Z2839 120)⟩,⟨Z359,(R u85 Z1159 85),(R u120 (R u100 Z2049 100) 120),(R Z3102 u108 108)⟩,⟨Z558,Z1389,Z2383,Z3439⟩,⟨Z788,Z1545,Z2591,Z3752⟩⟩,⟨⟨⟨Z87,Z4026,Z87,Z87⟩,(R Z1011 u28 28),(R u100 Z1867 100),(R (R u120 Z2911 120) u128 128)⟩,⟨Z455,Z1213,Z2177,Z3158⟩,⟨(R Z615 u108 108),Z1432,Z2411,Z3515⟩,⟨Z810,Z1572,Z2645,Z3791⟩⟩,⟨⟨⟨Z149,Z4078,Z149,Z149⟩,(R u21 Z1044 21),(R u101 Z1932 101),(R u121 Z2939 121)⟩,⟨Z502,(R u57 Z1245 57),Z2242,(R (R Z3233 u59 59) u64 64)⟩,⟨Z710,(R u85 Z1482 85),Z2432,Z3575⟩,⟨Z827,Z1599,(R u100 Z2681 100),Z3873⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4147,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1108 85),(R u37 Z1974 37),(R u121 Z3029 121)⟩,⟨Z532,Z1335,Z2345,Z3327⟩,⟨Z767,Z1518,(R (R Z2487 u108 108) u128 128),Z3661⟩,⟨Z929,Z1644,(R (R Z2776 u53 53) u56 56),(R (R Z3907 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z3970 u42 42) u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,Z979,(R u100 Z1797 100),Z2849⟩,⟨Z401,(R u85 Z1169 85),(R u120 (R u100 Z2054 100) 120),(R u57 Z3106 57)⟩,⟨Z565,Z1393,Z2389,Z3456⟩,⟨Z792,Z1553,Z2601,Z3762⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4054 u42 42) u106 106),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1016,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z2927 57)⟩,⟨Z465,(R u120 Z1218 120),(R Z2195 u59 59),(R Z3183 u58 58)⟩,⟨(R Z640 u5 5),Z1436,Z2415,Z3524⟩,⟨Z814,Z1584,Z2656,Z3816⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4117 u42 42) u106 106),(R Z164 u36 36),(R Z164 u36 36)⟩,(R u85 Z1066 85),(R u101 Z1937 101),(R u121 Z2943 121)⟩,⟨Z515,(R u121 Z1268 121),(R u101 Z2304 101),(R Z3259 u128 128)⟩,⟨Z720,(R u85 Z1493 85),Z2448,Z3589⟩,⟨Z897,Z1604,(R u120 (R u100 Z2685 100) 120),Z3878⟩⟩,⟨⟨⟨Z288,Z4167,Z288,Z288⟩,(R u85 Z1112 85),(R u101 Z1995 101),(R u121 Z3039 121)⟩,⟨Z542,Z1339,Z2358,Z3337⟩,⟨Z775,Z1530,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3670⟩,⟨(R Z934 u81 81),(R Z1654 u128 128),(R u120 Z2793 120),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3974,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z985 u81 81),Z1808,(R u120 Z2888 120)⟩,⟨Z405,Z1187,(R u57 Z2076 57),(R u57 Z3118 57)⟩,⟨(R Z586 u28 28),Z1424,Z2395,Z3488⟩,⟨Z796,Z1558,(R Z2618 u59 59),Z3776⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4062,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1029,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z2931 121)⟩,⟨Z476,(R u120 Z1224 120),(R Z2218 u108 108),(R Z3205 u128 128)⟩,⟨Z651,Z1440,Z2420,Z3563⟩,⟨Z818,Z1588,(R (R Z2673 u36 36) u56 56),Z3821⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4125,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u21 Z1078 21),Z1957,(R u121 Z2974 121)⟩,⟨Z520,(R u121 Z1280 121),(R u101 Z2320 101),Z3263⟩,⟨Z747,Z1504,(R Z2460 u64 64),Z3617⟩,⟨Z920,(R (R Z1629 u28 28) u64 64),(R u100 Z2689 100),Z3882⟩⟩,⟨⟨(R Z298 u69 69),(R u21 Z1131 21),Z2026,(R (R (R (R Z3073 u58 58) u59 59) u64 64) u188 188)⟩,⟨Z546,(R (R Z1364 u28 28) u59 59),Z2370,Z3385⟩,⟨Z780,Z1537,(R Z2563 u58 58),Z3719⟩,⟨Z945,(R Z1658 u128 128),Z2797,Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4018,(R u65 Z68 65),(R u65 Z68 65)⟩,Z993,(R u100 Z1851 100),(R (R u120 Z2907 120) u128 128)⟩,⟨(R u65 Z441 65),Z1196,(R u121 Z2106 121),(R u121 Z3138 121)⟩,⟨Z592,Z1428,Z2401,Z3509⟩,⟨Z806,Z1562,Z2641,Z3784⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4069,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1038,(R u37 Z1908 37),(R u121 Z2935 121)⟩,⟨Z491,Z1229,Z2222,Z3209⟩,⟨Z677,(R u21 Z1449 21),Z2426,Z3569⟩,⟨Z822,Z1595,Z2677,Z3854⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4134,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u85 Z1103 85),(R u37 Z1962 37),(R u121 Z2981 121)⟩,⟨Z528,(R (R Z1312 u28 28) u58 58),Z2333,Z3321⟩,⟨Z754,Z1513,(R Z2483 u108 108),Z3632⟩,⟨Z924,Z1635,(R u100 Z2693 100),Z3896⟩⟩,⟨⟨Z335,(R u21 Z1144 21),(R u120 Z2045 120),(R (R (R (R Z3077 u28 28) u59 59) u64 64) u188 188)⟩,⟨Z551,Z1373,(R Z2378 u106 106),Z3433⟩,⟨Z784,Z1541,Z2586,Z3726⟩,⟨(R Z957 u17 17),(R u100 Z1751 100),Z2824,(R (R Z3950 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3959,(R u65 Z25 65),(R u65 Z25 65)⟩,Z970,Z1782,(R u120 Z2840 120)⟩,⟨Z370,(R u85 Z1166 85),(R u100 Z2050 100),(R (R Z3103 u108 108) u128 128)⟩,⟨Z559,Z1390,Z2385,Z3441⟩,⟨Z789,Z1546,Z2592,Z3756⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4027,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1013 u28 28),(R (R u100 Z1868 100) u108 108),(R u57 Z2923 57)⟩,⟨Z459,(R u120 Z1215 120),Z2179,(R (R Z3179 u58 58) u64 64)⟩,⟨(R Z616 u108 108),Z1433,Z2412,Z3517⟩,⟨Z811,Z1580,Z2647,Z3792⟩⟩,⟨⟨⟨Z155,(R (R Z4114 u42 42) u106 106),Z155,Z155⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1933 101),(R u121 Z2940 121)⟩,⟨(R Z507 u106 106),(R u57 Z1248 57),(R (R Z2245 u36 36) u42 42),(R (R Z3234 u59 59) u64 64)⟩,⟨Z712,(R u85 Z1484 85),Z2434,Z3577⟩,⟨Z883,Z1600,Z2682,Z3874⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4152,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u85 Z1109 85),(R u101 Z1985 101),(R u121 Z3036 121)⟩,⟨Z534,Z1336,Z2349,Z3328⟩,⟨Z770,Z1519,Z2488,Z3663⟩,⟨(R Z930 u81 81),Z1646,(R u120 Z2790 120),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3971,(R u1 Z39 1),(R u1 Z39 1)⟩,Z980,(R u100 Z1799 100),Z2850⟩,⟨Z402,(R u85 Z1170 85),(R u100 Z2055 100),(R u57 Z3111 57)⟩,⟨Z566,Z1421,Z2390,Z3460⟩,⟨Z793,Z1554,Z2613,Z3763⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4056,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1020,(R u101 Z1889 101),(R u57 Z2928 57)⟩,⟨Z470,(R u120 Z1221 120),(R Z2196 u59 59),(R (R Z3184 u58 58) u64 64)⟩,⟨(R Z643 u5 5),Z1437,Z2416,Z3525⟩,⟨Z815,Z1585,Z2662,Z3817⟩⟩,⟨⟨⟨(R u100 Z174 100),(R (R Z4121 u42 42) u106 106),(R u100 Z174 100),(R u100 Z174 100)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1938 101),(R u121 Z2944 121)⟩,⟨Z516,(R u121 Z1271 121),(R u101 Z2311 101),(R Z3260 u128 128)⟩,⟨Z722,Z1496,(R Z2456 u64 64),Z3614⟩,⟨Z898,Z1606,(R u120 Z2686 120),Z3879⟩⟩,⟨⟨Z291,Z1128,(R u101 Z1996 101),(R u121 Z3040 121)⟩,⟨Z543,Z1340,Z2359,Z3339⟩,⟨Z776,Z1532,Z2541,Z3689⟩,⟨Z936,(R Z1655 u128 128),(R u120 Z2794 120),(R (R Z3929 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3978,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z988 u81 81),Z1811,(R u120 Z2889 120)⟩,⟨(R u1 Z408 1),Z1190,(R u57 Z2080 57),(R u57 Z3124 57)⟩,⟨(R Z588 u28 28),Z1425,Z2398,Z3489⟩,⟨Z797,Z1559,Z2630,Z3778⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4063,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1032,Z1905,(R u121 Z2932 121)⟩,⟨(R Z481 u42 42),(R u120 Z1226 120),(R Z2219 u108 108),(R Z3206 u128 128)⟩,⟨Z654,Z1441,Z2421,Z3564⟩,⟨Z819,Z1589,(R u120 Z2674 120),Z3823⟩⟩,⟨⟨⟨Z179,Z4126,Z179,Z179⟩,(R u21 Z1080 21),(R u37 Z1959 37),(R u121 Z2976 121)⟩,⟨Z521,Z1288,Z2325,Z3317⟩,⟨Z748,Z1507,(R Z2461 u64 64),Z3618⟩,⟨Z921,(R (R Z1631 u28 28) u64 64),(R u120 (R u100 Z2690 100) 120),Z3883⟩⟩,⟨⟨(R Z323 u5 5),(R u21 Z1132 21),(R (R Z2034 u36 36) u56 56),(R (R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64) u188 188)⟩,⟨Z547,(R (R Z1365 u28 28) u59 59),Z2371,Z3412⟩,⟨Z781,Z1538,(R Z2565 u58 58),Z3722⟩,⟨Z946,Z1712,(R Z2804 u117 117),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),(R (R Z4023 u42 42) u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,Z996,(R u100 Z1854 100),(R u120 Z2908 120)⟩,⟨(R u65 Z443 65),Z1199,(R u121 Z2109 121),(R u121 Z3143 121)⟩,⟨Z597,Z1429,Z2402,Z3510⟩,⟨Z807,Z1563,Z2642,Z3786⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4071,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1039,(R u37 Z1909 37),(R u121 Z2936 121)⟩,⟨Z496,Z1235,Z2229,(R Z3210 u128 128)⟩,⟨Z678,(R u21 Z1452 21),Z2427,Z3570⟩,⟨Z823,Z1596,(R u120 Z2678 120),Z3861⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4138,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1104 85),(R u37 Z1969 37),(R u121 Z3026 121)⟩,⟨Z529,(R (R Z1314 u28 28) u58 58),Z2339,Z3322⟩,⟨Z755,Z1514,(R (R Z2484 u108 108) u128 128),Z3635⟩,⟨Z925,Z1637,Z2753,Z3897⟩⟩,⟨⟨(R Z348 u69 69),(R u21 Z1145 21),Z2046,(R (R Z3099 u108 108) u128 128)⟩,⟨Z554,Z1375,(R Z2380 u106 106),Z3434⟩,⟨Z785,Z1542,Z2588,Z3727⟩,⟨(R Z959 u17 17),(R u100 Z1754 100),(R (R Z2829 u53 53) u56 56),Z3952⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
