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
private def s2728370 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126455112319016) (lf 57349) (lf 57349)) (lf 123705863905425) (lf 140200686117039) (lf 16712016041)) (node (lf 11342651529) (lf 1433773) (lf 5436448781) (lf 68726792364093)) (node (lf 17044108140551) (lf 3959873587) (lf 66526963769369) (lf 3244331)) (node (lf 51131384569869) (lf 35738222026781) (lf 122609976598687) (lf 3244397))) (node (node (node (lf 2508919334607006007301) (lf 1572928) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 10773348927599370608644) (lf 106115691421857) (lf 69826438291535)) (node (lf 113810124972175) (lf 15906218149) (lf 7449747535) (lf 69827176415294)) (node (lf 118207768879251) (lf 34638307680279) (lf 53332555816989) (lf 3277117)) (node (lf 3468267126628559306766) (lf 95509714830349899919622172) (lf 1013431976714698912) (lf 86871082516496))) (node (node (node (lf 2617434119) (lf 126458870415456) (lf 2617434119) (lf 2617434119)) (lf 56627600613383) (lf 125358017388676) (lf 1071986469257216176)) (node (lf 5570207763) (lf 11745419407) (lf 53331750395921) (lf 3260685)) (node (lf 144128933447761928) (lf 106115288719529) (lf 1135030266232520860) (lf 3211591)) (node (lf 53328528793625) (lf 139100905971885) (lf 129757943210148) (lf 125354526933016))) (node (node (lf 22541666164741) (lf 22542605918217) (lf 1044949476048404616) (lf 2089175)) (node (lf 29139004465157) (lf 106114751783081) (lf 1712273) (lf 3244315)) (node (lf 10404369013426501148690) (lf 9150449853405433594024) (lf 69825364418639) (lf 3162451)) (node (lf 88521357631633) (lf 69823216705567) (lf 1908841) (lf 92369580261406)))) (node (node (node (node (lf 1106053) (lf 117659824472116) (lf 1106053) (lf 1106053)) (lf 8265006124671624773776) (lf 105015642808479) (lf 59930162339885)) (node (lf 9887797121271134789636) (lf 1417261) (lf 6241755149) (lf 68726725247036)) (node (lf 47830433718279) (lf 1482805) (lf 8255152219) (lf 3178801)) (node (lf 86322065875085) (lf 68723570860061) (lf 9371954918371161129118) (lf 3162479))) (node (node (node (lf 13221568645) (lf 1753174) (lf 13221568645) (lf 13221568645)) (lf 125906229469349) (lf 7121298999747529801888) (lf 1648386740299874350)) (node (lf 44533509398541) (lf 4228259887) (lf 5302181903) (lf 3187075)) (node (lf 100615582834823) (lf 34088551858198) (lf 68725987057693) (lf 3211583)) (node (lf 7010483411371519295630) (lf 106115557187741) (lf 123709823778976) (lf 117657408552976))) (node (node (node (lf 11208302727) (lf 138553766936676) (lf 11208302727) (lf 11208302727)) (lf 10847144907794660253702) (lf 1468220762757849094) (lf 1007715)) (node (lf 3025491222364862709779) (lf 8781505959783715618958) (lf 14027448465) (lf 3326223)) (node (lf 396334361072533512) (lf 136901614297257) (lf 53332690034775) (lf 3162443)) (node (lf 18143888220177) (lf 1564735) (lf 1892455) (lf 86871887822876))) (node (node (lf 9731907719) (lf 468396903785332744) (lf 647245) (lf 1761463)) (node (lf 99516071190675) (lf 11879702673) (lf 1522266157846519826) (lf 3178789)) (node (lf 120407194820755) (lf 1531963) (lf 105785658223678075989245982) (lf 3244381)) (node (lf 106113677910169) (lf 96111964126363120197550110) (lf 66527500738601) (lf 1294366)))) (node (node (node (node (lf 1089541) (lf 139650057355316) (lf 1089541) (lf 1089541)) (lf 29139809902597) (lf 35738356260913) (lf 15906676941)) (node (lf 112710479093893) (lf 4094009381) (lf 15906480325) (lf 139104060407996)) (node (lf 30238650327047) (lf 29140413874196) (lf 6376087579) (lf 3309873)) (node (lf 8117288054694580748428) (lf 35738221912093) (lf 53332690051105) (lf 3309935))) (node (node (node (lf 13221798021) (lf 2031736) (lf 13221798021) (lf 13221798021)) (lf 125906229436549) (lf 869299194036617376) (lf 17114718415)) (node (lf 6493974569610265067656) (lf 3154436111) (lf 14966989007) (lf 3260675)) (node (lf 100615985488007) (lf 12819308727) (lf 139103322218715) (lf 3350935)) (node (lf 8191210140627843072142) (lf 139100906021021) (lf 59930162520133) (lf 139647641436176))) (node (node (node (lf 11208417415) (lf 139654620758136) (lf 11208417415) (lf 11208417415)) (lf 100616656707719) (lf 15503909063) (lf 811059)) (node (lf 84672462880915) (lf 35737416622097) (lf 15101206733) (lf 3277077)) (node (lf 828746454143238280) (lf 136902151184565) (lf 69825498701911) (lf 3293515)) (node (lf 53328528777233) (lf 35738356211759) (lf 61029808365639) (lf 1277980))) (node (node (lf 84122371432581) (lf 8560081976655523119240) (lf 1695949) (lf 8389615707)) (node (lf 99516071190661) (lf 12953460909) (lf 423386749323591750) (lf 3162407)) (node (lf 18143888236565) (lf 8254890043) (lf 123710025162959) (lf 3162463)) (node (lf 123708011454623) (lf 96114251522628260181950494) (lf 15638257833) (lf 126454441230366)))) (node (node (node (node (lf 1409392645) (lf 123157516910646) (lf 1409392645) (lf 1409392645)) (lf 55528357404677) (lf 35738289143856) (lf 15906480301)) (node (lf 9961593097067841052678) (lf 12685025453) (lf 8707854109071898083468) (lf 69827243532351)) (node (lf 84023517438318590189256710) (lf 103366442524820) (lf 14967070875) (lf 3277107)) (node (lf 1302559) (lf 68723570810925) (lf 436900847076114464) (lf 3219847))) (node (node (node (lf 2617319431) (lf 126458199326806) (lf 2617319431) (lf 2617319431)) (lf 30239724216359) (lf 15369609413) (lf 15906709713)) (node (lf 7674638256168252833928) (lf 4058562945784431820814) (lf 14966972559) (lf 3350935)) (node (lf 1253401) (lf 106115288719541) (lf 123709890863261) (lf 3260741)) (node (lf 35736342749213) (lf 106115557073053) (lf 468429893160960036) (lf 100065759117336))) (node (node (lf 22541129293831) (lf 1035923583082487942) (lf 1035945575865442438) (lf 2040039)) (node (lf 29139004465171) (lf 35737416572945) (lf 123709085556881) (lf 3227927)) (node (lf 10404224882845128286226) (lf 106115288604825) (lf 69825498701855) (lf 3244369)) (node (lf 53330676293657) (lf 69823350956079) (lf 495453140528414758) (lf 126454307012636))) (node (node (lf 11342520453) (lf 385069) (lf 1679437) (lf 13946306041455445753914)) (node (lf 1237015) (lf 12953460881) (lf 122060220711062) (lf 3309863)) (node (lf 51131384602653) (lf 12819341499) (lf 123710025097375) (lf 3318163)) (node (lf 106113677893777) (lf 106115691372719) (lf 15638241449) (lf 1376296))))) (node (node (node (node (node (lf 155653) (lf 139649252048936) (lf 155653) (lf 155653)) (lf 123708011454617) (lf 140200686117023) (lf 1941613)) (node (lf 6198790635083801870468) (lf 1532077) (lf 6241755205) (lf 68727664902236)) (node (lf 30238650343447) (lf 3691405331) (lf 1794139) (lf 3260715)) (node (lf 2213753419977885646860) (lf 68723839311931) (lf 140202699579551) (lf 3260781))) (node (node (node (lf 9463472261) (lf 126456722931776) (lf 9463472261) (lf 9463472261)) (lf 99517413531813) (lf 106115691389105) (lf 69826438291503)) (node (lf 113811198828687) (lf 15906218125) (lf 5436465167) (lf 69826371108926)) (node (lf 87421443301511) (lf 30239992635415) (lf 68725718605853) (lf 3309885)) (node (lf 3468267126628559273998) (lf 95509714816837451367415836) (lf 123709958095008) (lf 100065222246416))) (node (node (node (lf 4764917767) (lf 136354475212896) (lf 4764917767) (lf 4764917767)) (lf 56628540203047) (lf 1630279) (lf 130857723101360)) (node (lf 1812127763) (lf 16040452263) (lf 1513254010252525584) (lf 3326221)) (node (lf 396334361072549908) (lf 106115288719513) (lf 1135028616763637916) (lf 3227975)) (node (lf 35736342749201) (lf 139100905971869) (lf 1062977070777794724) (lf 126454038577176))) (node (node (lf 22541666230281) (lf 26940786663433) (lf 127556637982856) (lf 2089143)) (node (lf 10182728842672787832836) (lf 11879702697) (lf 15101206673) (lf 3277083)) (node (lf 87421711769747) (lf 9150418326558640242840) (lf 69825364418591) (lf 3277139)) (node (lf 106113677910173) (lf 34638307647519) (lf 66527500755045) (lf 98966650126366)))) (node (node (node (node (lf 1204357) (lf 123157382692916) (lf 1204357) (lf 1204357)) (lf 1351717) (lf 140200551833759) (lf 1639370194458083372)) (node (lf 86321394720901) (lf 3288703013) (lf 14027432133) (lf 16980476124)) (node (lf 47832447000599) (lf 33538661720085) (lf 6241869851) (lf 3211569)) (node (lf 103914386186381) (lf 35738221977645) (lf 9371950412022486253726) (lf 3211631))) (node (node (node (lf 10000375941) (lf 1835104) (lf 10000375941) (lf 10000375941)) (lf 125905424130181) (lf 869299194305118384) (lf 17114718439)) (node (lf 1771031555610981269512) (lf 3288719375) (lf 7449862223) (lf 3195139)) (node (lf 118207768879239) (lf 30239925518358) (lf 68725718491165) (lf 3277119)) (node (lf 8191075032088930599054) (lf 139101174472891) (lf 6913040483) (lf 123154966773776))) (node (node (node (lf 13355786375) (lf 139653278580836) (lf 13355786375) (lf 13355786375)) (lf 10847144912193109417990) (lf 1468229558850871302) (lf 1007699)) (node (lf 10134659219) (lf 1450033) (lf 15101206735) (lf 3178773)) (node (lf 6789122479188201341064) (lf 136901614297241) (lf 69825498701915) (lf 3195211)) (node (lf 35736342732825) (lf 35738356244535) (lf 61029942616135) (lf 92369446043676))) (node (node (lf 92919001325703) (lf 468400752277372936) (lf 745549) (lf 2039929)) (node (lf 99516339626131) (lf 106114751766697) (lf 1761367) (lf 3195173)) (node (lf 120409073901723) (lf 4228358203) (lf 123710025195735) (lf 3277149)) (node (lf 123705863954585) (lf 96114251527134608856891422) (lf 15638257893) (lf 117658348077086)))) (node (node (node (node (lf 1409359877) (lf 105565330604086) (lf 1409359877) (lf 1409359877)) (lf 55528894308389) (lf 35738356260897) (lf 15906676909)) (node (lf 112711552966797) (lf 7315234853) (lf 13758931085) (lf 139104060407996)) (node (lf 47832447049751) (lf 32988905898004) (lf 4501428942933745877018) (lf 3326257)) (node (lf 8117414157133615939732) (lf 68723839311917) (lf 53332555735073) (lf 3342703))) (node (node (node (lf 7231862348606289805445) (lf 2064508) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 810742502202318980) (lf 869298094524989600) (lf 17114718383)) (node (lf 7674566190327676371080) (lf 7449468967) (lf 16040730831) (lf 3293443)) (node (lf 118208171532423) (lf 12416639127) (lf 123709890977949) (lf 3178821)) (node (lf 1318945) (lf 106115557138605) (lf 59930162520101) (lf 85772107743256))) (node (node (node (lf 13356032135) (lf 139654889193596) (lf 13356032135) (lf 13356032135)) (lf 127005875314855) (lf 14430036103) (lf 679987)) (node (lf 1220629) (lf 35737416605737) (lf 1712333) (lf 3293461)) (node (lf 828750302635278472) (lf 101716973658265) (lf 53332690001951) (lf 3342667)) (node (lf 53330676293661) (lf 35738356211743) (lf 56631493189671) (lf 117658213859356))) (node (node (lf 9731907717) (lf 8560118005452542083208) (lf 1794253) (lf 8389615675)) (node (lf 99516339626117) (lf 11879686289) (lf 423386749323591702) (lf 3211559)) (node (lf 33537319477275) (lf 4228341811) (lf 140202833862871) (lf 3211615)) (node (lf 88521223381137) (lf 106115691405495) (lf 1908965) (lf 136350046027806)))) (node (node (node (node (lf 2483200005) (lf 126456051843126) (lf 2483200005) (lf 2483200005)) (lf 55528894275589) (lf 35738289143840) (lf 139104127590605)) (node (lf 9961593105864873598982) (lf 15906250925) (lf 1695823) (lf 69826438225983)) (node (lf 84023517546408279781031942) (lf 101167217803412) (lf 122060556427418) (lf 3178813)) (node (lf 52229017165847) (lf 68723570810909) (lf 436900846807679008) (lf 3342715))) (node (node (node (lf 4764803079) (lf 136353804124246) (lf 4764803079) (lf 4764803079)) (lf 56628003282983) (lf 13758931077) (lf 15638077617)) (node (lf 1543675923) (lf 11879702695) (lf 8781650092566125265038) (lf 3178761)) (node (lf 18143619768341) (lf 101717107974313) (lf 139103322218653) (lf 3293509)) (node (lf 53328528793629) (lf 139101174472877) (lf 486445941139210276) (lf 1245208))) (node (node (lf 22541666164743) (lf 1035927981531652230) (lf 13356277897) (lf 2040023)) (node (lf 15944596496389) (lf 11215908654132681343016) (lf 14027432081) (lf 3277079)) (node (lf 10404368998033204142098) (lf 136902151184553) (lf 69825364451415) (lf 3260753)) (node (lf 53330676293649) (lf 69823350956063) (lf 468430992672604198) (lf 136349911810076))) (node (node (lf 92919001391241) (lf 483373) (lf 5436448837) (lf 2072701)) (node (lf 17044108140563) (lf 3691421747) (lf 66526963769431) (lf 3326247)) (node (lf 33537050976269) (lf 104466222637210) (lf 140202833862815) (lf 3342691)) (node (lf 123705863938193) (lf 106115691372703) (lf 2040041) (lf 117659019165736))))) (node (node (node (node (node (lf 155655) (lf 105565196386356) (lf 155655) (lf 155655)) (lf 123708011454609) (lf 105015911309471) (lf 68726792429645)) (node (lf 9887797121270329483268) (lf 1532079) (lf 7315497029) (lf 68727664902204)) (node (lf 47830836387863) (lf 3959840787) (lf 6376104027) (lf 3309867)) (node (lf 3394345040695296950284) (lf 33539064504349) (lf 140202699514015) (lf 3309933))) (node (node (node (lf 10000343173) (lf 138551351017536) (lf 10000343173) (lf 10000343173)) (lf 95119098552453) (lf 106115691323553) (lf 1648386740300070990)) (node (lf 927828394321764486) (lf 1433647) (lf 6375989319) (lf 140203706269886)) (node (lf 100615985504407) (lf 34638307581975) (lf 68725987057741) (lf 3326269)) (node (lf 87421577519247) (lf 95509714830349899516968988) (lf 1013431976714698912) (lf 105562780467216))) (node (node (node (lf 4765048839) (lf 139653010145376) (lf 4765048839) (lf 4765048839)) (lf 56628540137479) (lf 56630687948871) (lf 130857454665904)) (node (lf 3422740499) (lf 12819226767) (lf 15101206735) (lf 3162383)) (node (lf 396330512580509704) (lf 136902151184567) (lf 1135030266232406172) (lf 3293511)) (node (lf 53328528793617) (lf 139100905906333) (lf 127558718357668) (lf 136349643374616))) (node (node (lf 9740061023700435124228) (lf 26940786647049) (lf 127557309087880) (lf 1892567)) (node (lf 10182836931262867980292) (lf 106114751783057) (lf 6107619411) (lf 3293467)) (node (lf 102815008792731) (lf 9150449853405433495704) (lf 105784551419033653416149022) (lf 3342675)) (node (lf 123705863954589) (lf 69823216672815) (lf 57731273498665) (lf 100066161770526)))) (node (node (node (node (lf 1204359) (lf 126455917625396) (lf 1204359) (lf 1204359)) (lf 29140078370853) (lf 140200551768223) (lf 1639378441399271468)) (node (lf 95118293082253) (lf 4094042157) (lf 15906513101) (lf 16980476092)) (node (lf 30238650327059) (lf 32988906012708) (lf 6376087635) (lf 3244337)) (node (lf 121506572230797) (lf 35738221977629) (lf 1843297) (lf 3244399))) (node (node (node (lf 11074183301) (lf 1867876) (lf 11074183301) (lf 11074183301)) (lf 99517413499013) (lf 869299194305118368) (lf 16040911055)) (node (lf 2951623176328392572936) (lf 7449485359) (lf 7449731087) (lf 3227907)) (node (lf 100615985488019) (lf 34088551759894) (lf 12839366271999406604316) (lf 3309887)) (node (lf 8191210140627843104918) (lf 103916399665309) (lf 194620404039779) (lf 136349106503696))) (node (node (node (lf 10134610055) (lf 138553901154406) (lf 10134610055) (lf 10134610055)) (lf 100617059377319) (lf 14430101703) (lf 1007667)) (node (lf 10403094675) (lf 35737416622121) (lf 123709085573265) (lf 3195157)) (node (lf 720660063086346376) (lf 106115288703145) (lf 53332690034719) (lf 3244363)) (node (lf 53328528777241) (lf 35738356244511) (lf 61029942616103) (lf 100066027552796))) (node (node (lf 10268778631) (lf 468400752277356552) (lf 745551) (lf 16712007864)) (node (lf 86321931657349) (lf 11879686313) (lf 47834326425623) (lf 3227941)) (node (lf 981871590655615122) (lf 4094124083) (lf 140202833862875) (lf 3293533)) (node (lf 106113677910161) (lf 96114251527134608856825886) (lf 1908967) (lf 123155906297886)))) (node (node (node (node (lf 2483101701) (lf 1490998) (lf 2483101701) (lf 2483101701)) (lf 55528088969221) (lf 35738356162593) (lf 16980484301)) (node (lf 918828891648401540) (lf 7315365933) (lf 15906611405) (lf 2089087)) (node (lf 47832446984199) (lf 846777897163456660) (lf 14967087323) (lf 3195187)) (node (lf 8117414157133615939724) (lf 68723839311901) (lf 436900847076180048) (lf 3252619))) (node (node (node (lf 1105927) (lf 2080894) (lf 1105927) (lf 1105927)) (lf 1026915284316102788) (lf 1613893) (lf 16040714415)) (node (lf 7674638256168252850316) (lf 4228243471) (lf 14966972615) (lf 3318163)) (node (lf 118209782210711) (lf 12819292327) (lf 139103053766813) (lf 3195205)) (node (lf 18144022470681) (lf 106115557138589) (lf 486445941139456068) (lf 86871619387416))) (node (node (lf 1122313) (lf 127005875364007) (lf 15503777927) (lf 67076786634802)) (node (lf 15944596496403) (lf 26941055115281) (lf 14027432081) (lf 3162391)) (node (lf 828750302635262088) (lf 136901614280873) (lf 69825498701903) (lf 3178833)) (node (lf 35736342700049) (lf 69823350956087) (lf 61029808136231) (lf 123155772080156))) (node (node (lf 92919001325701) (lf 8560118009301034123400) (lf 1794255) (lf 8523833435)) (node (lf 702645114753925252) (lf 12953460905) (lf 396364601467912214) (lf 3227943)) (node (lf 51131384569883) (lf 8254906427) (lf 123710025162911) (lf 3244383)) (node (lf 106113677893785) (lf 106115691405471) (lf 15638241449) (lf 138549069316126)))) (node (node (node (node (lf 4630683653) (lf 138550679928886) (lf 4630683653) (lf 4630683653)) (lf 10773132750418941878276) (lf 35738289045536) (lf 1135037413527748780)) (node (lf 87420906365063) (lf 12684992677) (lf 5436465223) (lf 69827176546398)) (node (lf 87421443301523) (lf 103366241058964) (lf 1810525) (lf 3195197)) (node (lf 52231030431767) (lf 68723570745373) (lf 436899747296051232) (lf 83572547584016))) (node (node (node (lf 1543626759) (lf 139652339056726) (lf 1543626759) (lf 1543626759)) (lf 30239321546759) (lf 15369543813) (lf 130857723298000)) (node (lf 1812111379) (lf 12819243183) (lf 1712209) (lf 3178765)) (node (lf 13745439023113) (lf 101717107974297) (lf 139103053652125) (lf 3342661)) (node (lf 18144022437905) (lf 139101174472861) (lf 130307766132933) (lf 117657945423896))) (node (node (lf 13745036271621) (lf 1384489) (lf 127557309087940) (lf 2039991)) (node (lf 29139004497941) (lf 11215841098488869093392) (lf 1843409) (lf 3293463)) (node (lf 10404369013426501156891) (lf 136902151184537) (lf 52232909938719) (lf 3293521)) (node (lf 87046201075363972919820304) (lf 34638576148511) (lf 495453140528185382) (lf 138548935098396))) (node (node (lf 10268844169) (lf 483375) (lf 6241787981) (lf 68727732019261)) (node (lf 30238247673875) (lf 3959857203) (lf 53332287348761) (lf 3162411)) (node (lf 51129237020685) (lf 1548349) (lf 122610245099679) (lf 3178861)) (node (lf 123708011454621) (lf 140200686117047) (lf 16712016041) (lf 123156577386536))))) (node (node (node (node (node (lf 141838207991812) (lf 1474612) (lf 141838207991812) (lf 141838207991812)) (lf 8264866511433774596240) (lf 140200551866527) (lf 68726792429613)) (node (lf 9887797121271134814221) (lf 12483674284) (lf 7315628109) (lf 68727664771132)) (node (lf 30238247673863) (lf 11289668611578937106450) (lf 6241869907) (lf 3326251)) (node (lf 3394471143134332141580) (lf 68723570860085) (lf 9371954918371161194702) (lf 3342701))) (node (node (node (lf 11074084997) (lf 139650862661696) (lf 11074084997) (lf 11074084997)) (lf 99517145063557) (lf 106115288670369) (lf 1648378493358686254)) (node (lf 927837190414786694) (lf 3288719399) (lf 7449731143) (lf 3162371)) (node (lf 118208171548823) (lf 34088551858214) (lf 53332555702301) (lf 3162431)) (node (lf 105014032031887) (lf 106115557187765) (lf 123709957996704) (lf 1179664))) (node (node (node (lf 10134560903) (lf 126459138850916) (lf 10134560903) (lf 10134560903)) (lf 10846928735012546469894) (lf 56630687883271) (lf 129757943038128)) (node (lf 5570224147) (lf 16040452239) (lf 1712335) (lf 3211535)) (node (lf 396334361072549896) (lf 101717107875993) (lf 1826911) (lf 3342663)) (node (lf 53330676293663) (lf 9298023808194401632412) (lf 129757741613220) (lf 139648178307096))) (node (node (lf 84122371432583) (lf 468400752277372964) (lf 127557309071496) (lf 1892535)) (node (lf 86321931657363) (lf 12953460911) (lf 5839151123) (lf 3326241)) (node (lf 120407194837147) (lf 9150449853405299277976) (lf 105785658228184424664121374) (lf 3178845)) (node (lf 88521357598865) (lf 69823216672799) (lf 66527500754985) (lf 105563719991326)))) (node (node (node (node (lf 9798992004) (lf 136351522422836) (lf 9798992004) (lf 9798992004)) (lf 55528357437477) (lf 1581121) (lf 16980484325)) (node (lf 112710479126669) (lf 7315267629) (lf 14832738501) (lf 16980345020)) (node (lf 47832446984211) (lf 32988906012692) (lf 8255168603) (lf 3260721)) (node (lf 6936696433977169445004) (lf 68723839311925) (lf 53332690051153) (lf 3285391))) (node (node (node (lf 13221666949) (lf 1884262) (lf 13221666949) (lf 13221666949)) (lf 125906229502117) (lf 869299194305052832) (lf 16040911023)) (node (lf 2951695233922430500872) (lf 4228243495) (lf 4058707078566841466894) (lf 3252619)) (node (lf 118208171532435) (lf 105015777091735) (lf 12839492372788972978204) (lf 3326271)) (node (lf 8191210140627843104910) (lf 139100906021045) (lf 1876069) (lf 138548129792016))) (node (node (node (lf 11208351879) (lf 139653412798566) (lf 11208351879) (lf 11208351879)) (lf 96218610196615) (lf 15503843527) (lf 811091)) (node (lf 10403111059) (lf 26941189333009) (lf 14027448465) (lf 3227925)) (node (lf 828750302635278484) (lf 106115288703129) (lf 53332690001999) (lf 3260747)) (node (lf 35736342732817) (lf 69823350956091) (lf 57731273252903) (lf 105563585773596))) (node (node (lf 11342520455) (lf 8560118009301034123428) (lf 181425459019852) (lf 8523849851)) (node (lf 99516339658901) (lf 106114751766673) (lf 52232641372183) (lf 3309861)) (node (lf 1286173) (lf 4094124059) (lf 123710025195679) (lf 3342685)) (node (lf 123705863954577) (lf 96114251527134608588390430) (lf 15638257833) (lf 125354929586206)))) (node (node (node (node (lf 4630585349) (lf 117659958689846) (lf 4630585349) (lf 4630585349)) (lf 55528894341157) (lf 292768064666468384) (lf 16980484269)) (node (lf 918828892453732493) (lf 11879686309) (lf 15906480269) (lf 69827243663423)) (node (lf 84022336846697872777953286) (lf 103366442524836) (lf 14832853147) (lf 3227955)) (node (lf 8117414157133615890572) (lf 33538661785629) (lf 436900847076180000) (lf 3187075))) (node (node (node (lf 1543577607) (lf 125358687682646) (lf 1543577607) (lf 1543577607)) (lf 1368103) (lf 178125984538628) (lf 1144045712428351662)) (node (lf 7674638256168252850312) (lf 7449600047) (lf 16040714439) (lf 3326211)) (node (lf 6715326495144419672198) (lf 855785096552431766) (lf 139103322218701) (lf 3227973)) (node (lf 18144022470673) (lf 139101174472885) (lf 486445941139456036) (lf 92369177608216))) (node (node (lf 13745036271623) (lf 819750800968704134) (lf 118211393151111) (lf 2089209)) (node (lf 29138736029715) (lf 35737416605713) (lf 15101206733) (lf 3211543)) (node (lf 32437673631771) (lf 136901614280857) (lf 53332689936415) (lf 3211601)) (node (lf 53328528744465) (lf 35738356146207) (lf 495453140528414790) (lf 125354795368476))) (node (node (lf 10268778629) (lf 8560118009301034107016) (lf 14631420108) (lf 8523833403)) (node (lf 810733704834072708) (lf 11879653521) (lf 423386749323493398) (lf 3260711)) (node (lf 51129505521685) (lf 4501284810151336230938) (lf 140202833862863) (lf 3293535)) (node (lf 123705863938201) (lf 140200686117051) (lf 16712016101) (lf 139648580960286)))) (node (node (node (node (lf 4630814725) (lf 139650191573046) (lf 4630814725) (lf 4630814725)) (lf 10773348923201055662084) (lf 35738154827808) (lf 1957999)) (node (lf 96217938927759) (lf 11611185293) (lf 6376005711) (lf 69827176546366)) (node (lf 100615582834835) (lf 1499191) (lf 68725987057755) (lf 3244349)) (node (lf 3468132018089646800910) (lf 95507501207548606221221916) (lf 123709958095056) (lf 85771570872336))) (node (node (node (lf 2617368583) (lf 125359358771296) (lf 2617368583) (lf 2617368583)) (lf 56628540153895) (lf 125907840311429) (lf 130857723297968)) (node (lf 3422724115) (lf 16040468655) (lf 53331750412305) (lf 3195149)) (node (lf 18143619768329) (lf 136901614297269) (lf 1008927827197264028) (lf 3162439)) (node (lf 35736342749209) (lf 103915996946589) (lf 129757943210180) (lf 123155503644696))) (node (node (lf 22541129293829) (lf 26940786663461) (lf 114362498449544) (lf 2089191)) (node (lf 29138736029701) (lf 11215908654132681342992) (lf 15101206673) (lf 3326231)) (node (lf 10404369013426366930962) (lf 136901614182553) (lf 69825364451359) (lf 3342673)) (node (lf 88521357631641) (lf 69823216705591) (lf 1071984270166769830) (lf 139648446742556))) (node (node (lf 11342585993) (lf 163831125229612) (lf 7315529805) (lf 68727731888189)) (node (lf 47830433718291) (lf 3557187603) (lf 66526426882073) (lf 3195179)) (node (lf 51131384569877) (lf 35738222026805) (lf 140202699612319) (lf 3195245)) (node (lf 106113677861009) (lf 106115691307167) (lf 1908905) (lf 125355600674856))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x215641484fb1055 0x3cc11683bf0629 0x215e33786a0845b 0x1004143485987ce) (w 0x192c35043f787ee 0x154c27e84f690b7 0x176c328832a90bb 0x21862ac885890bf)) (q (w 0x218e02d8061000d 0x9fc1f28239064d 0x1abc3748701043e 0x1c35386ad0d52) (w 0x219e326832890cb 0x15bc23b48698d42 0x13ca436c57910d7 0xbec194486f8ca6))) (q (q (w 0x1a1a439c11310e3 0x48c00748758cde 0x113427c411d823a 0x37418748778ae2) (w 0x2176082885c90f3 0x20b237bc78f0ded 0x54a43dc8330c1e 0xffc143487d83d6)) (q (w 0x7a40a943f587ea 0x22062d585d690ff 0x1e0a441c7990e95 0x167a3c1c76b0f1e) (w 0xedc347488589ba 0x222627d859a910f 0x19b2445c40d050d 0x183c2df46018c02)))) (q (q (q (w 0x223e325869c911b 0x114c27c489189e2 0x22561ea86a09127 0x1f221aac3550c01) (w 0x1b5c08b489783ea 0x226e0ef81a89133 0x46244ec5fb0cd9 0xac4193489f8dae)) (q (w 0xbd421942b1856a 0x228626e85a8856b 0x1a4a451c2fb0621 0x1ad436e48a58c1e) (w 0x1b7643d86928d6b 0x11bc38287790ea1 0x12b444848a784fe 0xbd421544ad8952))) (q (q (w 0x22a6229800e9123 0x22ae0f484030861 0x60c28e837d0d1d 0x1ae43834183830a) (w 0x19442dc470784fe 0x22be1e1868e915b 0x201a36cc7950db1 0x22ce3e888b181de)) (q (w 0x122e231848b08c9 0x45c36fc6b90dbd 0x22de14b8286916b 0x14f445cc6150d25) (w 0x22f61e183189177 0x208245fc24d066d 0x9da460c82b0406 0x77c3f648c385ea))))) (q (q (q (q (w 0x180c34948c583ee 0x232633a86a0918f 0x6a2465c60f0c79 0x1c1413f40cd819a) (w 0x7ac2bd85a68e0b 0x233e29d88ae919b 0x18f225bc4b70c6d 0x123c23b48d18922)) (q (w 0x169c2d484b50a2a 0x234e17a8430896b 0x55246ac85b09e5 0x1fa246bc1f501de) (w 0x47c00748d9823a 0x13ec27b48db8252 0x237e17a827491bb 0xe6c34348e18bfe))) (q (q (w 0x532472c52911c7 0x1f40a948e780fa 0x23ae1ea832691d3 0x1eec476c357100d) (w 0x3b4073800e91df 0x23ce076815491e3 0x119a2c3c5190b0d 0x220c3c548f589a6)) (q (w 0x23e631388f788de 0x1c0447dc7950d59 0xf0414348fd800e 0x23ec3a648ff875e) (w 0x165247dc46f000e 0xbec18649018906 0x24162a884f09207 0x241e0b385350a35)))) (q (q (q (w 0xa1a484c2fb064d 0x16e21d8c3b1078a 0x1ae435b43c58426 0x1af43cb87488d6f) (w 0xc6235cc08908de 0x84c133490b81d6 0x243e07988bc921b 0x10b2488c3d51211)) (q (w 0xdf4217491387e6 0x191414d863c922b 0x246617d832a922f 0x245e31e89170c39) (w 0x13da48dc38f083d 0xee41fa491d8216 0x247e0f184330862 0x248635786ad000d))) (q (q (w 0x18fc322848d0c39 0x24960b281ac9247 0x1e4a493c063028d 0x121434149298e0e) (w 0x23f647e827e9257 0xc9a380c70104fd 0x19242da492d8ca2 0x1d363a6846e925f)) (q (w 0xa1a498c3a7050d 0xc62499c3bf075a 0x193444a4935853a 0x1abc3568862926f) (w 0x1abe081832c8d5b 0x1a431c64d0d41 0x51a353c6a90d4e 0xf4c19646a9820e)))))) (q (q (q (q (q (w 0x189c1e789289273 0x24ee34e86a1056e 0x24f627a86530655 0x2d249fc0df0291) (w 0x19343434941811a 0x251617980b49287 0x251e3fd85511005 0x24224a4c4a10c4d)) (q (w 0x1d74261494b87a6 0x220c3b9494d8ef2 0x253e2b4888388de 0x107a4a8c2c1014d) (w 0x192c278495385b2 0x24c61d9893092ab 0x16824abc1130fd1 0xf6c35049598aea))) (q (q (w 0x19442db495b8ac6 0x123431f495d8622 0x193c2eb495f8c8a 0xa6c346496189ea) (w 0x258e04f80b68537 0xa1a4b2c1050fd1 0x1cd21d4c3a90772 0x259e3ab87358f32)) (q (w 0x25a61418235062d 0x25ae3108623114d 0x54a4b6c64f0bb5 0x158c42c496f8092) (w 0x25ce173843092e3 0x10c421983f90751 0xa1c1d4891292eb 0x244e4ba82f105ce)))) (q (q (q (w 0x14dc4bbc4d10b51 0x10cc17883f492f3 0x132c2d3497b885a 0x25fe2ba85a692fb) (w 0x260626585710b4d 0x168a4c1c5390b51 0x23ca4c2c56b0a66 0x940a748f380ee)) (q (w 0x27c164498782a6 0xfe417882868593 0x2626216843307e6 0xdea4b6c96d09e9) (w 0x9c18a498b82ca 0x183c3464025804a 0x22de15e88b6931b 0x1912246c48d0b51))) (q (q (w 0x1a4c7c5f309ba 0x15cc27c46b78d6e 0x264617389308ae7 0x10cc21883f91261) (w 0x265604f81b09327 0xc6a4cbc09d016d 0x16ac2ec49998462 0x24d649a831a9337)) (q (w 0x267611b83c9066d 0x102419b82c10361 0x267e15d83368583 0x12ea4d0c5ab0bb5) (w 0x17b423244bb8142 0xfd421849a389ba 0xeac14349a583e2 0x267c21849a78776))))) (q (q (q (q (w 0xfec19b499f87f2 0x26ae337869e9353 0x256a22ac4551345 0x26444c449ad8cde) (w 0xbc421949939326 0xedc18c49af8766 0x26ce2b188569363 0x235a027c04f12a1)) (q (w 0x44c49c48d7869e 0xa6e1e0829a9273 0x12b24a8c67b0db9 0x1acc00344ad8ac2) (w 0x1aae35580068d67 0x9fa003c6b1000d 0x1bfc13f46b18dfa 0x9fe381827e8dfb))) (q (q (w 0xc1a37fc717060d 0x1c5418347038e32 0x1c563a4846e860f 0x11ba38bc74b08dd) (w 0x1d4423747198e9e 0x11be3a9846e8e93 0x13a23a5c76309d1 0x1d84274474f8eca)) (q (w 0x16b63bd85ac89d3 0x1c9a33cc79b0cf1 0x1e5c36247278f2e 0x1b563cb86d48d8b) (w 0x1cfa378c7970de1 0x1e5c3b8473f8f2e 0x1d4e3cb87888ea3 0x1c52358c7970d61)))) (q (q (q (w 0x1e5c27447158f2e 0x1afe3cc86be89d3 0x1baa366c7990d99 0x1e6438e46eb8f32) (w 0x1d863cc877e8e3b 0x1bf2355c7990d55 0x1e6418346fd8f32 0x1c5e3cc8716860f)) (q (w 0x1bb2367c7950d9d 0x1e5437a46ed8f2a 0x1cde3ca87368deb 0x1bfa3a1c7950e85) (w 0x1e3c39c46ff8f2a 0x1b063c786c08e73 0x1d6a387c78f0e1d 0x1e3c003475b8f1e))) (q (q (w 0x9fe3c7827e800f 0x1b4a38cc78f0e31 0x1de437246d38ef2 0x1cee3bc873a8dcb) (w 0x1d723a2c7790e89 0x1de43b6475d8ef2 0x1d963bc87768ec7 0x1d22359c7790d65)) (q (w 0x1cc439747498ef2 0x1b2639886c88e5f 0x1c9237dc7310df5 0x1cc436147258e62) (w 0x1b9e39886e68d87 0x2572389c7310e25 0x22b418647318426 0xf6c20e476d8426))))))) (q (q (q (q (q (q (w 0x115603684548ee3 0x1dde17f82fd11f9 0x1de6189830f0422 0xc6c49a80270469) (w 0x137421e84668ef7 0x44c194477f8be6 0x135c31e478987a6 0xf9c439478f8c22)) (q (w 0x1e5e17d830e8f2b 0x107a3ccc3db0835 0x17fc232479b871a 0xe343cc48ad89ba) (w 0x26d624288a692bb 0x26de2db85b9051e 0x26e61ed83d3103d 0x3a4ddc2fb0f11))) (q (q (w 0x89c18d49bd8252 0x167e265859e937f 0x1a7a4e0c3f90861 0xb418b49c38c3e) (w 0xa1c4b4c969138b 0x10cc216829b057a 0x192434149b19362 0x90447e49c78b6e)) (q (w 0xedc4d849c98476 0x25a64b483189363 0xb9617782e5050d 0x1fa2177c0fd1241) (w 0x83c38249cb87ce 0xf9419283df04ce 0x23262a588c8939b 0x266a4e7c0db0291)))) (q (q (q (w 0x15342cb49d1847e 0x51c192826a93a7 0x275e07e88fa93ab 0x27661f3810310d1) (w 0x276e2ca851d0d1d 0x342483c57d120d 0x27760758163025e 0x2732172c2e50f45)) (q (w 0x18402d80fd0d66 0x1b6a4e6c9d50286 0x278608d89df800e 0x278e3d181f90f99) (w 0x3f44f2c3030651 0x27a611c870093cf 0xfba4f5c54b0b2d 0x1f921f5c3eb04fa))) (q (q (w 0x1fda1f7c81f0806 0xfbe1f783fb07fa 0xc5a1fec0fb0285 0x194c19449ed8672) (w 0x27c613f872093df 0x2740d849f38746 0x27de00386d093eb 0x10da4f5c52113d5)) (q (w 0x27e62da85b7042a 0x3540c249fb8c92 0x3f406a814293fb 0x2754356870093ff) (w 0xe4420e83cb07a2 0x27ca356c9ff083e 0x8fc2ed4a01852a 0x125624a868e9407))))) (q (q (q (q (w 0xc9a502c0d50d65 0x8f41954a078c9a 0x22c03980b89413 0x283603489969417) (w 0x10a2507c403085d 0x2340584a118672 0x73433487cc8163 0x28461fd8a109427)) (q (w 0x51a50ac3e10d41 0x1e8a50bc05b0202 0xbba50cc1ed0cd2 0x286e19582ef820e) (w 0xc8418180e50289 0x1b3c13482151436 0x1b3e08183288643 0xe7a099c1331125))) (q (q (w 0xdc4449c6b10e36 0x1c041908326943b 0x19cc2db826504be 0x1caa50fc64d0c92) (w 0xdac510c3ed04fe 0x28962d5824a9447 0x28763448a1d0d05 0x21d43438671129d)) (q (w 0x1c141b5869e944f 0x10da514c749129e 0x28ae13685bb00c2 0x1a1a2c0c58109f1) (w 0x28be1c48a2d8ce6 0x28c65058a0d001d 0x1a7a097c12f001d 0x1a8a519c2a9055a)))) (q (q (q (w 0x28c251ac2a9055a 0xfd2518c9dd09c2 0x187c3214a378c2e 0x28ee08088fa9473) (w 0x16c0a3804104d1 0x1fd451887ae947b 0x7340e081d70fba 0x78c50747af8366)) (q (w 0x18343b0870a947f 0xa3c23f8a4185be 0x1c543be860c9487 0x291e147847f148b) (w 0x1a32524c06104d1 0xfd42174a4b876e 0x292c1db87e90c2e 0x2082525c1c10366))) (q (q (w 0x1ebc5258a4d83b2 0x292e1478a448f5f 0xaa41538a071465 0x293e313869c940f) (w 0x1c22528c6490b56 0x295616f8a538d62 0x1eba52bc01d0b75 0x185c34647af8596)) (q (w 0x296e21783f514b3 0x297626187150ea9 0x16ec328825f064d 0xb2c52d4a5f8b6a) (w 0x298e1ef8a5494c3 0x11ec2dd8a5f0516 0x28645038a4314ba 0x1fa41db840f14c2)))))) (q (q (q (q (q (w 0x298624f85590a96 0x20d2532c28f0c19 0x299e16583b7141e 0x299c0f686610f61) (w 0x29742a687e894cf 0x34c18e4a69893e 0x16ec10582650292 0x299c534847b08fe)) (q (w 0x29861db850114c2 0x299e21b86b70e79 0x85447d4a69803a 0x41c5228a690b76) (w 0xce418c4a6b8176 0x29ae2a58a6a94db 0x29be1db86030d19 0x1444365818701c9))) (q (q (w 0x854511894f0d4e 0x29bc53485bb14be 0x2054083810314d6 0x51c06980bb14da) (w 0xb5416784c10292 0xedc53080630152 0x165c24f8309081e 0xb22054c5010b3a)) (q (w 0x18bc12a87e90812 0x61e3d3882f050e 0x20544758a6314bd 0xc741e083af030e) (w 0x97c519814901a6 0x16ac105828b04ca 0x16d42dd86510c92 0xb2c52e847b08fe)))) (q (q (q (w 0x297e16c88208593 0x14042ac854b0592 0x199440d42c9893e 0x16ac531c66914c3) (w 0x1d8453289f914d7 0x127c26187570e6a 0x11fc53585b494df 0xcaa535ca6f08f6)) (q (w 0x522537c14704c6 0x1842dd8a71803a 0x3f408386ab042a 0x29944fc865114de) (w 0x130c3ab87350ec2 0x1aac3b9856894e7 0x3f4083810314eb 0x16ec328821514de))) (q (q (w 0x11ac23d847f0b6a 0x127c2808a6b14e6 0x167405482c914be 0x2a628087af0b2e) (w 0xedc3f28a1914b5 0x1ebe330881e8593 0x28f408d86df08dd 0xdcc37f87009433)) (q (w 0x29ae330882694b7 0x176a53bc6270d3d 0x28ec4a74a798ca2 0x2a605488329477) (w 0x181416f871308dd 0x15543418a33051a 0x29ee33788750a96 0xce440f8a0f0fc9))))) (q (q (q (q (w 0xfbe1f783b50852 0x282c53ec09d001d 0x102c4ee81b109c2 0x1e944138813026a) (w 0x6cc50983ef0fce 0x4d60eb81c103b2 0x1e9615482a70659 0x4ec08380211241)) (q (w 0x21c2d885b3027e 0xdb435f86550652 0x29544f3870b0e1a 0x861478a2305be) (w 0x41c003821504d1 0x279c1968721027e 0x9f415482a7073e 0x289c338850d0042))) (q (q (w 0x21e1478605129e 0x97c2d8c2a9064d 0x271c146864d143e 0x13a250fc6890d06) (w 0x1a1c0108a2313ce 0xb7c52a87090ce6 0x1c7a010c605051e 0x1a1c10a839f1242)) (q (w 0x4fc083864d04d2 0xa9c4f3832d064e 0x8438fc27d0552 0x287c147808708da) (w 0x7040eb8a7b026a 0xb2c18481cd03b2 0x2972043c5470a02 0x18142a5859d093e)))) (q (q (q (w 0x287e280866f0d06 0x4453838901c9 0x1c6436586db0236 0x5240a380bb0e2a) (w 0x127c1848a1f00c6 0x28cc2a585590b3a 0x1a0c3028875051a 0x1a7a50fc5010cde)) (q (w 0x19bc16584111472 0x189c2d586549473 0x229c514830114ff 0x1c643a587490f22) (w 0x18c0a481470176 0x181450f8a3914f6 0x1a0c519828d0c06 0x19bc43a85590a96))) (q (q (w 0x14042ce849f097a 0x28a61468688943f 0xe0c5164a398c0e 0x1a0c30284c294f7) (w 0x295438886730eba 0x167424f8a3905be 0xc1c32a4a818a02 0x2ec2d984c30eae)) (q (w 0xc240a4814704d2 0x2144fe839e860f 0x1d5c35f871d0d56 0x1afe030805b0986) (w 0x41c49087590985 0x9a418380fd042a 0x144434186bf028e 0x253c51386710a1a)))))))) (q (q (q (q (q (q (q (w 0x283a183c49f0612 0x153452e46bf83da 0x14042ce849f060e 0x11ec4978682860f) (w 0xa9c183492f8c0a 0x24bc51c8a8104fa 0xc1e28080870b3a 0x24bc24f894d0e09)) (q (w 0x25362808a7b0b3a 0x25324b3c9670985 0x21c51c8307059a 0x25362d98654860f) (w 0x20d24fbc9f701c9 0x27f63f487d1147e 0x19cc517868706fa 0x28f4381894c941f))) (q (q (w 0xe7c06d8921020e 0x19c42868a270d06 0x1c043b2871b0ad2 0x283c38286b104fe) (w 0x16e2381c0bb0612 0x1be410a8269144a 0x40453487491476 0x297c381854d0206)) (q (w 0xb3c0a481470176 0x24bc183806305b2 0x21c2ce849f143e 0x14040548a390596) (w 0x28d41b58a54810f 0x209a167c87510ae 0x4d41f787e70b06 0x7040ec81b31426)))) (q (q (q (w 0xc1e105831c826b 0x1d74261846d0041 0x28e416f8a1d0e22 0x8451c871e8043) (w 0x75c0e081d9039a 0x75c1678135125e 0x21c2cb859503b2 0x140418480a91472)) (q (w 0x10c2ed40218596 0xab4153899a810f 0x1aac0838a6e8153 0xb7c52a870b0602) (w 0xb3e2d585b6826b 0x1c0e19c89310629 0x1c4625284ab0bad 0x1ada38fc06114e1))) (q (q (w 0x8540a481470176 0xed43ee476584ca 0xedc53647dd876e 0x21e02080868fcf) (w 0x73441087dd13f9 0x194452185b68fbb 0x51c53787a504ca 0x27f62c187f4929b)) (q (w 0x2992507c47b086d 0x283c2dd8a1d88fe 0x248435b87810e7a 0x27f64fe8852943f) (w 0x16d2512c665109d 0x57c0d04a398b56 0x295e10a8a5682bf 0x1e1c35387651491))))) (q (q (q (q (w 0x23fc18e4a498efa 0x283a381c703104a 0xedc18b48258e6a 0x34c3814a5f8672) (w 0x198c42947038292 0x11ac2614a7194be 0x149c0724a8188da 0xb7c38586cd0e2e)) (q (w 0x51c0a482a50176 0xa2c13282150e06 0x16ea381c3090416 0x14ba541c483090e) (w 0x24843b58a8581aa 0x1a7a543c74d0e32 0xb7c313827b07d2 0x1cac38987911466))) (q (q (w 0x1c6423787490c92 0x2a0c52582cf0b6e 0x14142c885010e06 0x5f435c47038aaa) (w 0x278401e80ad0912 0x286235cc0bb042a 0x52405d86b91506 0x1c0c03182d5028e)) (q (w 0x163c28285590aaa 0x13a235cc5010b22 0x2902381c5070182 0x1cd421b4713851e) (w 0x296c2508a7e9433 0x1d4c38186a10d3a 0x52438486770176 0x99416f8a55028e)))) (q (q (q (w 0x290651a83090516 0x128431388250f15 0x16ec324871f0d3a 0x290c52082cf0b6e) (w 0x2096280859b146a 0x290608380fd0d55 0x85416f81470e16 0x29ba53fc28b04ca)) (q (w 0x16ec328871f13ae 0x28f45418a4b0b6e 0x12240be808893af 0x1b1c35e809b015a) (w 0x41c07e86ab0d4e 0x85453f81470292 0x15544eb828b04ca 0x16442c785050ab2))) (q (q (w 0x994190832c82fb 0xa2c16f870d04be 0x85416f870b1482 0x28643c543218516) (w 0x1ce421b44898c4e 0x1224236852f0ed6 0xcac131814514ae 0x4fc19282688913)) (q (w 0x1924350869d0912 0xb3c2db85bb0ca2 0x75c1908a830e26 0x4fe2808a07039a) (w 0x248434e878d1291 0x28f407e86490e3e 0x253416785b70b76 0xc865038a4314fe)))))) (q (q (q (q (q (w 0x1e4c50e8a5113f1 0x97c3b28a490e7a 0xc94464448988fa 0x1226244826913ae) (w 0x207440983b713b5 0x1404184813f0cd2 0x4fe01085910b26 0x204a0beca0702f9)) (q (w 0x5f435c881d110e 0x20920bec5010a3a 0xc86280859b0642 0x204c2c9c3b70639) (w 0x5240698669103a 0x295c50f46b980c6 0x1ac41f0811a8d7b 0x291c3be88c90daa))) (q (q (w 0x82c51e86bd143a 0x2ec25f82d50d72 0xb5603181470292 0x2ec16a81070911) (w 0x18c25f81470292 0x5f451a859b0642 0x4fe09f85010042 0x3920bec4871495)) (q (w 0x229c13f85270da2 0xc741be841b079e 0x51c0a480d30176 0xc241058265042a) (w 0x141416982cd03b2 0x1e2c53b42d58aaa 0x19244538717079e 0xc8654185b7059e)))) (q (q (q (w 0x14142aa817d05aa 0xb4c16685010042 0x1c1c3c342d5827e 0x39235cca650913) (w 0x192434e46bd8a42 0x1af445384a113f2 0x9fc38386d10e7a 0xdf420d83cf0d72)) (q (w 0x52406980bb063a 0x82c1328215028e 0x11f416982cd0612 0x1c3628081d90b36) (w 0x1ae40be83cf1191 0xb3c324893a8e27 0x16da389c7130b6e 0x1a741e786490d72))) (q (q (w 0x11f438984a10d46 0x1ce639d84368e27 0xb542cd870d0e25 0xb340ec85010042) (w 0x1a8209fc13f05a6 0x1c361e782d58cee 0x40436587510ad1 0x11a429389f701ca)) (q (w 0x28ea389c0bb0a0a 0x2ec282817d14ae 0x2a1c1fe86b682fb 0x1d96282894f08de) (w 0x4fc16581c10fb9 0x204e33487ae8fbb 0x1af4237852713ed 0x41c35b80070da2))))) (q (q (q (q (w 0x14040a3814901fa 0x27f431586a4904b 0x2742315c853109a 0x100c31586a50c3e) (w 0x164c42987f513fa 0x52408180d314d6 0x82c1328813028e 0x1da429745938a02)) (q (w 0x29a421b80d50e6e 0xc0c53485b88ed3 0x28f453781430ca2 0x1c941d2493b9506) (w 0x299435c878706ee 0x36c2858509051e 0x2a0c41289d714ae 0xc8c19282a70292))) (q (q (w 0xc8e280893b04d2 0x1e045328a690b75 0x3f45418a3d1242 0x14ba1d2c1491276) (w 0x295c06d8a650f06 0x524191846d074a 0xc8e2808a830612 0xaa41f6827b0269)) (q (w 0x29942db8651064e 0x98c0038a490e56 0x40c191806100c6 0x28f4541893b01fa) (w 0x14043ee85931026 0x52209ac021027e 0x21a0bec14702fa 0x102c3fa43238b56)))) (q (q (q (w 0x61a1d2c8530c56 0xe9418e83c1075e 0x155c4f0832314c2 0x4fc01082cb02fa) (w 0x34c10a820b05b2 0x9940a381490176 0x5f6280813503b2 0x1d5c36686bd0e2d)) (q (w 0xc8c53141878986 0xc240c3450b93c2 0x52405d821505b2 0x14040ec8265028e) (w 0x106c1b781a0830f 0x285c4908701079a 0x61c251850b0343 0xb34010817d0b36))) (q (q (w 0x52405d821505a6 0x4d40ec8265028e 0x1c4c2cd417d8a02 0x51c0a4817d08fa) (w 0x841848265042a 0x140409a81d9027e 0x61e541876482fb 0x1d8421b8a650b75)) (q (w 0xdbe26187570e6a 0x2a0c51e81870b36 0x142e280814700c2 0x1e1452487631509) (w 0x11b43b485bb14ca 0x50c03082630a16 0x14045418a3d028e 0xdbe541836e8a17))))))) (q (q (q (q (q (q (w 0x29942c9c2cf0495 0x1adc35587870de6 0x18ae13481490176 0x61e0c3836f0b35) (w 0x17b422884e108c1 0x10d4330884f0f62 0xe9434586030b76 0x155c25289a114c2)) (q (w 0x2684531436f8a3a 0x61c1b7859b093a 0x28f4315805504c6 0xb3428585011506) (w 0x92a0c3c1d905b2 0x29942d5877d0de2 0x1c7c13485bb0b72 0x28f4541818700c2))) (q (q (w 0x76409f802102fa 0x5f62808135059a 0x106c0c3c3cb0e01 0x34c490831506fa) (w 0x51c0a480fd020e 0xb341058265042a 0x299c2dd426385a6 0x2a0c35b878714ca)) (q (w 0x1414539859a86df 0x1e143b1852f08da 0x5242dd80db14ca 0x3f41b780610e3e) (w 0x98c51e8a830a16 0x4e40be831f06ca 0x103c09f802104ba 0x140409a82d903b2)))) (q (q (q (w 0x1c0c0638144826b 0x1a142d9865509d2 0x1c2452a837306d6 0x75c2c882df10ae) (w 0x14043378a330a3e 0x12fc52740c78516 0x22416f80ad0b1e 0x1b443a986c10e1e)) (q (w 0x39401e83230d96 0x51c0a480bb13ee 0xa2c1328215018e 0x19bc51985290a4a) (w 0xce440a403d8a02 0xf2441083b50852 0x6cc2c88a1310ae 0xf8442b40c78596))) (q (q (w 0x1bf435a85550236 0x92c37986f90e2e 0x295c2dc828f0b56 0x52405d89f70e3e) (w 0x19bc5198269028e 0x1a7209fc501147a 0x5f62aa859b0942 0x98e303828d0d09)) (q (w 0x31c52a83df10ad 0x19bc51981d70b22 0x8fc1928a76818f 0x18c1348147027e) (w 0x1c5c384878b05be 0xf4063817d0e2a 0x14a428f85250612 0x140433782631466))))) (q (q (q (q (w 0x39438a86ca807b 0x8540a381490176 0xf3c20d40c784ca 0xc84453868101cb) (w 0xf40ec817d018e 0x14a428f85250612 0x140433782631466 0x31e05d89f6807b)) (q (w 0x20d209fc0f3001d 0xf3420d42638cc2 0x128c0cf42df8706 0xb7c45385570b36) (w 0x4d401e8262833f 0xaac0af40218042 0x86010882c807b 0x1aa209ac6170469))) (q (q (w 0x6c134415f80b6 0xc861478a288557 0xd962aa819d07e1 0x5f41f880fb0341) (w 0x166c2518a2b042a 0x1bf4399872906ca 0x10741b588a70d62 0x98a0d0c501083e)) (q (w 0x10740d0836587b2 0x1ca40be83f08343 0xd9445386fd033e 0x18402d89f7017a) (w 0xc240d081470286 0x107c1c9841d06d6 0x14a4340867f0a02 0x2f620f85250a3e)))) (q (q (q (w 0xa541338a3d0b25 0x1cac37e86f7041e 0x27ec0be419f8e52 0x148429387490c1a) (w 0x1c6c399877d0746 0x67c1f886b10e0a 0x140420e841f06d6 0x92c37d873c833f)) (q (w 0x28f40d0c2cf1456 0x83c14a82671506 0x67e280841f033e 0xdbe10a806104d9) (w 0x1acc1d180d507f9 0xdce35887050e36 0xa541338a830341 0x67c50b8373041e))) (q (q (w 0xdbc20f841d06d6 0x2a042cd419f8a02 0x15a42cd41a18a0a 0x684297846908fa) (w 0x1c8c3a8875b0ec6 0xdce1d1871b0e42 0x5fc0ba81831065 0x9ac03183730302)) (q (w 0x9e41ec83d7055e 0x107c20e836b0612 0xc2405e819f0a02 0x5d6130832a817b) (w 0x1acc515830301fa 0xdbc35887050e66 0x5fe29286810726 0x50c3ab81a10ed1)))))) (q (q (q (q (q (w 0x2a0c51583250e6a 0x83c14a82670b76 0xdca0c0c15f06de 0x18c0bf81810d5a) (w 0x27541e883d507a6 0xdac18480bd02be 0x84280841f083a 0x52402080c6817b)) (q (w 0x2052063c26b028e 0x124c220417f8cd2 0x11440cb8a0b08c2 0x7e427082f90bda) (w 0xcac11f87a7105e 0x50c06989f70606 0x6061da815f0612 0x23c3a6849b08ed))) (q (q (w 0x64c0cb87a702ce 0x265a0c1c1e3076a 0x1e9c00784e105f2 0x78c4ee818301e6) (w 0x40c07e87e91242 0x1543e8815f0302 0xdbc063882100c6 0x29f20c0c51d0612)) (q (w 0x14a40c0418393ba 0x60628085250a3e 0x60441088871065 0x2f428e802102fe) (w 0x9b40698306817b 0x60c05b41818292 0x1e9c27082f91416 0x1cc00741838fa2)))) (q (q (q (w 0x1f444ee87a700d2 0x6cc52687e90306 0x2f40eb81c1039a 0x2f62a384f880e7) (w 0x60e35580fd1029 0x289c135839d13d1 0x1d34261854d00c6 0x57c4ff89210eb2)) (q (w 0x28bc2ce8597093e 0x110c05e415f8a02 0x26c05540bd81f2 0x67e2aa86a08157) (w 0x29ec1c983650df9 0x84410841f083a 0x127c49784c30eae 0x1404039859d0b2e))) (q (q (w 0x1b6408d41a180c6 0x29ec4ea82af0e02 0x2ec1358041083a 0x9e641081470292) (w 0x9e42ac854d1475 0x52413680bb041e 0x165c24f836f028e 0x684280859d125e)) (q (w 0x259a0d0c0730042 0x280213cca0f08f6 0xdac13385bb055e 0x15a41ec89f2860f) (w 0x1c843a8875b1502 0xc1c10783a30e36 0x92a1b2c36b093e 0x1c042d586f50d5a))))) (q (q (q (q (w 0x107413385b9055e 0x130c361875e86e7 0x1b8a042c481010a 0x30c2888161000e) (w 0x34c0a18085030a 0xe441b9820b063a 0x16c031827906ca 0x10741be836b0302)) (q (w 0x127c1b78309083e 0x2084280859d0b2e 0xc1c14a8372810b 0x9e418e820b0b76) (w 0x6040a1806301a6 0x10741e6837d033a 0x127c1b78309083e 0x2144108501142e))) (q (q (w 0x14042cb859d0042 0x15a2042c1a100e6 0x30e43a86870ce2 0x9f41b589e70495) (w 0x181c2d5839f0d56 0xdbc13389c70b72 0x278c1f741618e3a 0x152c19687cd05ca)) (q (w 0xda41b587170306 0x5841078261073e 0x16c207836f0612 0x28920b0c71d00c6) (w 0x19f434f81858cc2 0x271c157823b0566 0x27ac38b419d84ce 0x167424f815f07d6)))) (q (q (q (w 0x1c520afc5010b2e 0x57c15c862513d6 0x1bf40ce82611342 0x19a40b08a2f073a) (w 0x1d4c04c84490186 0x1b14378873f0ea2 0x130c3ab87550e4e 0xdbc02d806304f2)) (q (w 0x24bc2078597093e 0x31a04cc5010b3a 0x8e405540c38612 0x1b5c3ab811b0986) (w 0x289c0bd86ab0d8e 0x9ac02080bb0186 0xdbc04c81470292 0x16744978597093e))) (q (q (w 0x18c52e40998a02 0x51c07d8a3a8157 0x2642ac854d0156 0x165c24f836f125e) (w 0x61204cc5010b3a 0x50c05f86550b56 0x60c2a5850d0a1e 0x1d5c28086ab0e2e)) (q (w 0x29d2061c49f0986 0xc9c09e80fd139a 0x16ec32882610656 0x30c235847f0b6a) (w 0x18c13c805b0a02 0xb22061c36f093e 0x30c40e87a305f2 0x20ca061c66900c6))))))))) (q (q (q (q (q (q (q (q (w 0x19dc34f40c7876e 0x30c063818081f7 0x40c19540c38a02 0x298452f8832818f) (w 0x16ac1058261018e 0x11fc2da85bb0ca2 0x2ae03182790156 0x40c1058a710f5d)) (q (w 0x1534055814704da 0xdbc04c80c30ab2 0x14042ce8597093e 0x860398021010a) (w 0x82039c3c114b1 0x133c05a4085949a 0x7043f440998142 0x6cc17c8a308157))) (q (q (w 0x31e0eb87a68187 0x2ac06380c30fa1 0x20b40108085039a 0x1d243c2860a8043) (w 0x2ae3c98626810b 0x8601085e91059 0x30e2178a370c8d 0x1c12063c38301c9)) (q (w 0x1072072c2cd05a6 0x84414415f87b2 0x58639583f08043 0x229a010c0211061) (w 0x24dc194417b8e1a 0x60e30286828303 0x61617c81ed085d 0xbe427081ed0185)))) (q (q (q (w 0x274425385da8187 0x67611f85ab0bca 0x13e20d0c7470891 0x119213cc0f90886) (w 0x23fc52c427d88a2 0xb2c32242c9850e 0x152c3a642e58c3e 0x160c3f443078aaa)) (q (w 0x13042ce4365906a 0xdce294859686d3 0xe7e17882e7050d 0x11da1d1c07307ed) (w 0xba405a43a5889a 0xfae21d846687c3 0xfbe245844108c5 0x11920c0c3d50301))) (q (q (w 0x1172034c06909c2 0x1172014c4650052 0xf5420e43f18882 0x11ae4e2831887fb) (w 0x120627c80f90659 0x1662010c65b0041 0x19bc34e4493897a 0x142e31889168947)) (q (w 0x1446174809f0169 0xc5a010c0211051 0x4d6346846b026a 0x166a2a6c0a90839) (w 0x11422445578e22 0xf4412183268ad3 0x163e122832a8b07 0x1c1438086b305de))))) (q (q (q (q (w 0x128424e85d68b27 0x2d22abc5570b67 0x107a011c0b70046 0xa4c10e40b585ae) (w 0x185e32586868b77 0x1502312c38f0d09 0x182a2a0c54508e6 0x15e44be45458efa)) (q (w 0x6ac16280a68c57 0x29e23a856f035a 0xb1603b80f102a9 0x1a2a33fc5470d41) (w 0xe7c4e046a98c1e 0x1ab64c483ab134e 0x13ca35ec6110c8d 0x1c40aa46c38c96))) (q (q (w 0x54a363c0ed0d8b 0xfdc21646cd8246 0x11c0aa46d1935e 0x23405c46d7829e) (w 0x184c11785c08db3 0x71c2a9859a8dc7 0x12b625684ae8de3 0x962257c669128d)) (q (w 0x191a37bc3370576 0x15242cb470389ba 0xc8420f47118a3e 0x15c42cf43218726) (w 0x1c4e26e85a68b3f 0xad238dc10b09e9 0x7342ce471d869a 0x1c8606e81428e3f)))) (q (q (q (w 0x18cc3524723839a 0x1a9416381b08e4b 0x28e05181b0858f 0x5340a7808106c1) (w 0x1cae0f4814e8e4f 0x5b60fa81e902d9 0x54239ac3bd0d25 0x15e4051473f8102)) (q (w 0x1d462bd86a48147 0x1d4e31885850d49 0x18541f8c02907e1 0x169a3aac70309ba) (w 0x79c4734759899a 0x1d6e17d86ce83cf 0x22523afc2d90839 0xf9c3ad47618cde))) (q (q (w 0x1d960fe85a48eb7 0x107222bc45709f1 0x17023b4c3d3038e 0x7942d147838c1e) (w 0x1f7626b84768f5f 0x10a2409c38d061d 0x7042cb482587ea 0x12362468692912b)) (q (w 0x4ca473c1cb0835 0xd3c07b492f8aea 0x106a07bc153029a 0x24ee1e98937837e) (w 0x115e2b8812b08ad 0x5323bfc0770efd 0xf5420c494780aa 0x253610189769293)))))) (q (q (q (q (q (w 0xbec4a7c3d50651 0x25de040877a92cf 0x136e26d808f0171 0x26324c4c3c31149) (w 0x131c32249978786 0x271617d88789343 0x117a4e3c1d30835 0x4ac27c806d0962)) (q (w 0x2756036814c939b 0x119a4ebc5530b2d 0x1b40a949db89ba 0x1e6a4f1c12913c3) (w 0x11cc2c449e985b2 0x25760dc895c93f3 0x92a4bbc97702a1 0xe3c20d424b8dea))) (q (q (w 0xa4248844093f7 0x132c28549fd88ba 0x21bc195450b88e2 0x24cc203898a93ff) (w 0xbcc1748a01850e 0x3a4078800e9427 0x14e40478190942f 0x286601784408323)) (q (w 0x28761ef83e5114d 0x91a018c0310465 0x287e2eb85db0566 0x12ea1a4c3490c01) (w 0x71c3d044bb8992 0xec43484a2583b6 0x1f7626287dc944f 0x42c514c86f0651)))) (q (q (q (w 0x28c627d85969457 0x29251dc1b50e41 0xd0c19b804d024a 0x1ddc18740a5809e) (w 0x28f633788e48eef 0x1bb408a8a09043d 0x290638287010d66 0x1a2233cc50f0cf1)) (q (w 0x290e1cc830d0526 0x454195804509e9 0xf542a888d4948f 0x13fc1ed88d49493) (w 0x6e420d4a4b8ac6 0x292a527c395149b 0x180c2db4a4b820a 0x295e3a1878c94a3))) (q (q (w 0x522447c88f09e5 0x7a42164a6180c6 0x8a42fc85c094c7 0x187c2a386a494cb) (w 0x19bc2a8869c94cf 0xd461a8889c94d7 0x26bc49883f712e5 0x18c44d046d18da2)) (q (w 0x89611282769343 0x298a463c37d118d 0x12c42d44a6386b2 0x29c623e852e94df) (w 0x29ce2a881d91461 0x5f424e864b1209 0x191c259863694eb 0x135c32344b38c7e))))) (q (q (q (q (w 0x14dc2464a778c2a 0x29f61de88ba891b 0x29fe0fd84df1415 0x266a50cc48f1431) (w 0x178c1914a818bc6 0x1afe17c86be8647 0xb3a0c8c1fb0321 0xce44c94a858bc6)) (q (w 0x60e23e81829327 0xfba4e8c5e513a1 0x211a017c463005e 0x228a231c5e70bd2) (w 0x88c52f48478426 0xf162d583c4950f 0x2622502c0db1409 0x178c1e249898a76))) (q (q (w 0x2ec04388fc9513 0xc4418682a906d6 0xbec484832b04ce 0xa341864a8b847e) (w 0x8fc17d8a8b04ce 0x2a2c00983109517 0x121421b4a8b85f6 0x9a2547c017151b)) (q (w 0x16ac11f85e51516 0x1cdc21b4a8b8426 0x1952549c74d1523 0x86c18845ad8b5a) (w 0x90402d8268952b 0x22be29a88ae952f 0x16a254cc75d0f09 0xd5c33644df89be)))) (q (q (q (w 0x139c07f84f486af 0xdac1b683269537 0x24b649685d8953b 0x51254fc2ad0552) (w 0x2ec5344aa18216 0x13ca551c149028e 0xc0c1954aa581fe 0x3c43624aa7821e)) (q (w 0x484074814e8d8b 0x15642a9883c9553 0x1fac2a887f69557 0xf9c46a4aab9556) (w 0x13ca556c1130ac6 0x7443e44aaf89f6 0x7143cf4ab18f42 0x168a558cab10376))) (q (q (w 0x14e42d24a6f94de 0x14343a544d789ae 0x2d60ea80b48a1b 0xca419380410231) (w 0x11c02584f88e97 0x19d42ad869c9567 0x4142b1888e956b 0x4142ae84f2956f)) (q (w 0x219e433869e8abb 0x229a55cc7470895 0x11da55dc55b0ac2 0x165a266c4d9099a) (w 0x191a55ec59b08fa 0x24da55fc2cb097a 0xb5c261493787b6 0xb5e38b88a70eae))))))) (q (q (q (q (q (q (w 0x1be635986f90491 0x29c438bc7190ed5 0xf6c0e3841a8eaf 0x2b0628a858894e3) (w 0x2b0e41b82130ff5 0x1902562c4850c19 0x1aea563c2a1052e 0x1bba032c0650d4e)) (q (w 0xf235dc21f0d66 0x1acc49087050dc2 0x1c0437a8246807b 0x2b2e2a886a29593) (w 0x2b3630a84d30c79 0x106c20f83cb01c9 0xdce0e98372959f 0x10ba568c4fb1209))) (q (q (w 0x19442ec41f983f2 0xf944844ad38656 0x84c1884ad58486 0x9d4013826e95af) (w 0x2b6e06e87d095b3 0x1d9e38a87670a59 0xc34187801b0d75 0x2b7e1a782c495bb)) (q (w 0x1934337830f1021 0x1aac44c4ae18d0e 0x2b8e19d83169133 0x2b962a785490e99) (w 0x25a573c2ad0c4d 0x42c19442a38546 0x1d0c2254ae985f6 0x32c0aa4aeb8e9a)))) (q (q (q (w 0x8fc4844aed82a6 0x1abe11f86ae95df 0x51a2afc55f12d5 0x8fc13541bd837a) (w 0x2bce06b8a6895e3 0xcb257ac2130625 0x110c2ef4af78d36 0x2bee08589fe95f3)) (q (w 0x1a0a55cc6b71571 0x194c38d4afd8cde 0xc42df4aff8656 0x139c32a40318b82) (w 0x2c0e076814a9603 0x25ba582c10f09e5 0x6fc3b8496f80a2 0x2c264318326960f))) (q (q (w 0x27be08589ef0e35 0xcb243ec12510f9 0xa542db4b0b89de 0xe2c3834b0d8522) (w 0x1f42324b0f86fe 0xbf417f89c89623 0x8fc53c88ea9393 0x112435b874694f3)) (q (w 0xc0c355889e9627 0x111c08a896c913f 0x2c560ec841c92db 0x2c5e10e86ed0e01) (w 0xf5453c8b0b1611 0x24a43144b0b847e 0x2c6e33786849633 0x2c761ea85510d41))))) (q (q (q (q (w 0xc3258fc51f12d5 0x35c2c94b218426 0xbbc3804b2381be 0x24762a8891c964b) (w 0x16d2593c6b70e9d 0xc322ddc5b90b76 0xc041934b2985fa 0x1554310869c9657)) (q (w 0x2cbe19186b2965b 0x2cc610782d304d9 0x2482599c3cf01f5 0x1ada59ac701047a) (w 0x1a1259bc0ff0212 0x27ea59cc673070e 0xd042184b3b83b2 0xec01c8afe967b))) (q (q (w 0x1bf43794b3f8216 0xf3c3824b418492 0xfec59e4b4387b2 0x2d1604a8196967b) (w 0xcb25a3c53b0e69 0x138c3214b49846e 0x2d3632485d89697 0x1e225a7c4a1114d)) (q (w 0x1e262a9811310de 0x24821b4c52506d1 0x9144b64b51822a 0xabc15b85d892db) (w 0x242412f830c96a7 0x277c3a54b558832 0x277e0ed875e8e97 0x2d5e02d81090289)))) (q (q (q (w 0x128a284c5090ca9 0x15842788b59894e 0x2d76303868496b7 0x2d7e299853908ed) (w 0x1a125b0c04504d1 0x7f43f64b638ce6 0x17541964b6583c6 0x84c1c6831296cf)) (q (w 0xe864f883a096d3 0x85c18949f1851a 0xe4c5ae4b6b8716 0x183c2f9864696bb) (w 0x3bc19e88bc96db 0x2d8e1c18b6296df 0x1c025b8c3b70865 0xdc432a424b8496))) (q (q (w 0xfcc1fc828696e7 0xaae00982aa96eb 0x2dde009801b04d9 0x2de60f582010f41) (w 0x2dc61a7820316e1 0x11ba50ac6771429 0x1a842538b7b8cea 0x8344324b7d8d46)) (q (w 0x1a82432c21305f6 0x99a5bfc67706d6 0x7dc4504b81851a 0x2e161a1814e9707) (w 0x1c02594c3871651 0xc525c3c3cd07ae 0x14ec5c14b89869e 0x2e2e0f587c89707)))))) (q (q (q (q (q (w 0x9a25b0c03b16c1 0x2d8427a8041006e 0x8341cb831296c3 0x32608780c8971b) (w 0xca411f86990b59 0x8fc2ee45ad8656 0x2e3e2f585be8bbb 0x20324f2c10f13c9)) (q (w 0x2dca406c8110cbe 0x2ec44c4b738602 0x82c16582669133 0x2e4e09883369723) (w 0x2cf25cac3d10e09 0x187c3224b3d85ea 0x26925cbc4dd0bfe 0x276a5ccc2f5135e))) (q (q (w 0x1f225cdc0810bfe 0x2d965b287d503e2 0xfda5cec24d1261 0x2e7e216843305d6) (w 0x22425d0c6130b81 0xfdc4694ba38746 0x2e8a5cfcb9f0776 0x80c5cf4ba3876e)) (q (w 0x225e0f48896974b 0x27025d3c3b70e39 0x270615a89a705ea 0x287a5d4c40d0e49) (w 0xe3c3444bab810e 0x2ebe326830c975b 0x2ec61bf838b0e09 0x16e25d9c0811159)))) (q (q (q (w 0x10341634bb58b56 0x23145c587d4858f 0x2e2e2ff8702918b 0x2ede17b85ff04e9) (w 0x51a5dcc3830835 0x41451d4bbb80ae 0x2e7e1ac8b9e9477 0x1f925dec6e9043d)) (q (w 0x6d40a14bbf83e2 0x8a45714bc1820a 0x1024202828695c7 0x191c15f88fe9787) (w 0x18542698acd0d1a 0x4fe075813e959b 0x2f1626e85ff0c89 0x2f1e1c582170619))) (q (q (w 0x9225e4c09f0165 0x82c5284bcb855e 0x2efe5df881894a3 0x230a5e6c2511725) (w 0xfd25e7c2290bf2 0xbae531843305d6 0xbac1dd82f51349 0x2f46098800e94c7)) (q (w 0x102445f4bd3825a 0x298e0f58a6297ab 0x10625ebc2930619 0x16925ecc69f15ce) (w 0x24941434bdb8996 0x28cc20c49259786 0x2f7e20288b697bb 0xea25f0c39f085d))))) (q (q (q (q (w 0xad615a897505c2 0xb8609281eb029d 0x117a4bac12d001d 0x224a268c4d10876) (w 0x3d2449c2b7052a 0x3d606580090252 0x2eda5f1c45908c1 0x42c0a14bb780fe)) (q (w 0x2f6e2bc8bda97cb 0x190a053c169014d 0x24cc18a4be78c6a 0x193434f4be981de) (w 0xad60fe82b497d7 0x170e30884390b85 0xc5a5f6c5150a7d 0x14dc23b4bef8452))) (q (q (w 0xf645ee4bf18a62 0x2fce30f85de97bb 0x130a5fac163001d 0xaec12d4bf783b6) (w 0xcac1578a2297f3 0x12243054bfb95d2 0x2ecc25a8b9a8913 0xd0415a4b9b89ba)) (q (w 0x15b62b68476856b 0x1eba5d9c35f0c01 0x111447d47af8af6 0x91447e48fb888e) (w 0x2fce2218bf297fb 0x2e525ffc2d10839 0xfd44694b958796 0x234e0f482eb0776)))) (q (q (q (w 0xe82600c0150625 0x30161b58c038522 0x16da432c21110c9 0x1a3a603c5ab0426) (w 0x75c4934c09877a 0x29860eb8a60924f 0x1cc2605cb8d0ef1 0x177a463c313118e)) (q (w 0x11042304c0d8c5a 0x28dc2154c0f8092 0x18b43224c118d1a 0x2c0e03b8b029827) (w 0x171260ac06d0295 0x267a60bc43d0462 0x2dd24cfc1e9024a 0x13745b64a87950e))) (q (q (w 0x30362278c0c96db 0xa1a609c4c71825 0xba44b14c19880e 0xb3e2f282ce92c7) (w 0x2fca60dc5350d21 0x101c4454bf3846e 0x222e2f585c0880f 0x2ca60ec12503cd)) (q (w 0x12fc2cd44c98992 0x30863598bb0983f 0xc324dcc9b90fc9 0x16c0a34c2390ca) (w 0x168c4bc886c984b 0x16a2613c62b17e2 0xec43474c2983ee 0x23c24c4c2b8a76)))))))) (q (q (q (q (q (q (q (w 0x186c21c853d09aa 0x15b62b685a289ab 0x171230dc20d0619 0x1dc21e814d005a) (w 0xa8e24b82a2805b 0x303224bc5f30b85 0x17941e245c38bda 0x2e8e1a68ba2878b)) (q (w 0x157235cc28f0d71 0x13fc550455d89ca 0x2bc62f38af09543 0x32248ec4fd1239) (w 0xd345e740c98606 0x244e0fe8912979f 0x234a053c00d014d 0xd044e048d386b2))) (q (q (w 0x2e661a68b989383 0x1d52175c1e905d5 0x90c54f475596da 0x30362f28c06953f) (w 0x322616c3c31215 0xd6453140c989ce 0x2e660f88b9894c7 0x28ea175c35905d5)) (q (w 0x7ac3154a3b89fe 0x131c31a8644985f 0x30ce1e48aee9863 0x2492446c5f31119) (w 0x189a4cacbc3132a 0x12543464a5794ae 0x30d60b5837a892b 0x6b261bc1cb0285)))) (q (q (q (w 0x8441884c3982ce 0x304c15d82569877 0x1ab261ec5ed0b86 0x286422f46ad8686) (w 0x29bc2b64a1982aa 0x2fc42bb897c8adb 0x30f423b456d8ada 0x187c4e845778012)) (q (w 0xaf428a86a492fb 0x17cc566863f0a7e 0x18cc4cb86a90c1e 0x132229fc98d11fe) (w 0x187c2ee44c98142 0x265e0f285a48bbb 0x118c3ff85e31001 0x2c245f986a288c7))) (q (q (w 0x18f2566c551120a 0x263426e88ff0c66 0xc229fc60f0a7e 0x146a14ec88b053a) (w 0x7ac5cd4c3f82d6 0x310e47f868e9883 0x231a622c53508ed 0xbfc18848c78426)) (q (w 0x312607f8142988f 0x2dac189821b0eed 0x313608484f29897 0x2032627cb430835) (w 0x197c41a480d8aa2 0x314e333881498a3 0x1cc262ac2cd02bd 0x13340594c578bd2))))) (q (q (q (q (w 0x6c20d2c167034a 0x16e262cc5790142 0x12c405b4c5b886e 0x20c262ec0a10362) (w 0x9fc0b04c5f8cba 0x9fe15e828682c3 0x1f4215ec61f111d 0x318e4508c618a76)) (q (w 0x69604581e50349 0x31961c083910e09 0x156c27286750a25 0xe141cb87048a27) (w 0xc4c10b877698cf 0x31ae00b85b898d3 0x27ba636c2fd061d 0x42c433861f15f2))) (q (q (w 0x2be60858b4909fe 0x2d025a4c4e70df1 0xabc59f829106d6 0x2ba41958aa10f2e) (w 0x13fc08582fb1146 0x2fce5f9888e967f 0x2034637c91d13fe 0x6cc3f18c271016)) (q (w 0x42c2e48143155a 0x5d459f47e389fe 0x5d608582fb1146 0x2a840ba85ed0fc5) (w 0x197c40847e38b92 0x172455081750fc6 0xf945a4417598a6 0x42c51589ff09e6)))) (q (q (q (w 0xc4c145841e8fc7 0x42c637480b8716 0x5d4418480d8aa2 0xeac1cf41758cb2) (w 0x5d60ba87ba9023 0x28ae2a8885b1599 0x454195804511b9 0x2d260ec841a959b)) (q (w 0x2672613ca6f08ed 0x424612499d81f2 0x42c4b38820984b 0xf542f68af898df) (w 0x31bc407880518e3 0x31842d1480598a6 0x13dc0d985471056 0xe40228147123a))) (q (q (w 0xcac27f825d0df2 0x2ba41f282fb0216 0x84c1068a40901f 0xef418687cb1483) (w 0x2032637c2fb06fa 0x31bc2168b650bda 0x1e541e483e507be 0x13fc407836315d2)) (q (w 0x374629831f0b92 0x20140ba80d701be 0x11427b41759062 0xd8e08589ff0fc6) (w 0x5d632c8175100d 0x107c20d83cf01c9 0x201617d8a408fc7 0x13ca0bac17518a1)))))) (q (q (q (q (q (w 0x29062ad880f89ca 0x2d9635386cb01c5 0x13ca582c4e71609 0x22665b2889909ce) (w 0x31be1f282391211 0x1eea639c527114d 0x3643594c7582ea 0x31e604e80b298ef)) (q (w 0x2c142d682af0e0d 0x139c0878aa713ca 0xa4417d884710ca 0x28222d6c8a30f2e) (w 0xbec2d68847822a 0x2ae38380aa8b5b 0x319c06c80e10d65 0x12346308c269413))) (q (q (w 0x2c82246c37d071a 0x38454a4c2785f6 0xc4c17f8a6898cf 0x288e1cb8a2298f7) (w 0x31f617d823f0655 0x238263fc2131509 0x1c8a640c3590102 0x17ac14e4c838216)) (q (w 0x32160858c7c853b 0x31740d485870361 0xd342154587813e 0x42c4934c5d85ea) (w 0xbd41a68c10990f 0xd1444e4c11876e 0x269c1cf8be69913 0x16145d443ab8756)))) (q (q (q (w 0x322e27f8bc097cf 0x1d4a646c9a70d1d 0x42c57f4c8f8806 0xedc1a68bee95ff) (w 0x32461e48a2897df 0xeaa649c2030d59 0xd645d24c958996 0x2e6e1018b9a974b)) (q (w 0x306264bc3df0e09 0x299a3a9c75317ce 0x27c45bb4be78792 0x319456749f196ca) (w 0xf44166841c959f 0x97c5404acf959e 0x295c2254b77859e 0x2b442ea82b3094e))) (q (q (w 0x216c3518863064e 0x154452483d5022a 0x29261c880b4822b 0x304a52bc0611661) (w 0xf7c6114b318bda 0x304e17d8847160a 0xc3442382d510c9 0xb5617d8b051826)) (q (w 0x267a609c2e9050d 0x2c145b2499f8686 0x26a609289a89833 0x14ba611c23f15a5) (w 0x31ec3b6452f8e2e 0x2cda38bc2131642 0x1844e74b3780c2 0x31ee030893e939f))))) (q (q (q (q (w 0x2fde5188bf70b29 0x32661c882d3083d 0x326e34e82b70c4d 0x2baa64ec64b10b6) (w 0x2bae27884f30086 0x327e2a485211461 0x1e5a174c2e90b0d 0x2d420bcc17902ee)) (q (w 0x2afc20f4587821e 0x2d461e586fc957f 0x1ada650c10b0e41 0x31aa651c0df01ae) (w 0x1aca635c93f0436 0x2a1c62e4ca5927e 0x4543e34a87876e 0x13da08ac4fb0f72))) (q (q (w 0x1aea2e7c9ff0b9e 0x202c18982ff0212 0xe3406e830f0286 0x1ee660081488d77) (w 0x1aee1c680dd0d76 0x2814600cc490d65 0x106c20f83cf01ca 0x259a653c4ff0396)) (q (w 0x28146324ca98216 0x119c025845c9957 0x119e27f8be48097 0x602526c38d1499) (w 0x13da0c0c5630226 0x2a922b1c109088e 0x72c35d4aa589ce 0x1a6c27b46bb89fe)))) (q (q (q (w 0x13fc08589ef12c2 0x258616589488d37 0xdea439c3c910e5 0xf5457c43f387e6) (w 0x32b61ec841897cb 0x2c82657c0bb16c9 0xb72658cad71412 0x1b0c58e4a5394a6)) (q (w 0x1b0e2a884fd0216 0x2c7633b83df0d41 0x11c42698637158d 0x8e459a4ac78502) (w 0x55e0ab8376966b 0x32ce17d88050619 0x16cc24f864f09e1 0x37c59a8a1a8b67))) (q (q (w 0x269250dc2fb01ae 0x26464d7897b1322 0x22fa4d2c5311109 0x73c4f449af8682) (w 0x15ae2b589a493d3 0x1eec3f48a3b0fa1 0x2d1c3e84a3b900e 0x231c54280dd0c06)) (q (w 0x31d4403882f0426 0x32d63dd85e9110e 0xb2c1b789c91219 0x20bc1fd837d085e) (w 0x28ec1898311171a 0xc2410980dd18ea 0x27263dd87f90bd2 0x26c64e083391361))))))) (q (q (q (q (q (q (w 0x32d429d89c918c1 0x201c3fc882d18be 0x32524d8c9c11362 0x26c45f8898d0c1e) (w 0x317a4d8c9b10d52 0x1eec3f380d31916 0x7f43e881f10fd2 0x13fc39047e79362)) (q (w 0x1f9c403865d1062 0x4140fe87d10366 0x1eec4d881f10fd2 0x26c61db898c8fcf) (w 0x1f9c4e4c6691051 0x108445f89a68fcf 0x2d3434f44218682 0x64c01580949917))) (q (q (w 0x18c0de402b832a 0x1f9e64987e6837b 0x11da3acc5710eb1 0x80c4c0856b12f2) (w 0x32562b584769927 0x117c23285f30881 0x1f7423b85711566 0x15c62b583a5001e)) (q (w 0x1a2a3eec75b0fd1 0x15c62b885370c2a 0x271209bc009026d 0x4c0a14ab38736) (w 0x111c57f4cb5828e 0x8642db4245848a 0xc8453d870095ff 0x138417980b8996f)))) (q (q (q (w 0x32e628088308173 0xfd265dc205016d 0xd0c4894cbd8776 0x186e1cc861a997f) (w 0x11ba44ccc191131 0xec2ed4cc18a3e 0xc8e19181470072 0x1072168c2d114b9)) (q (w 0xe447e45db8f4a 0xcb465a81470602 0x1e964f385db0652 0xc624d2c56f1349) (w 0xc241be83951166 0xd2e1a5889c9987 0x229a59ec1f11679 0xe3c1864cc58552))) (q (q (w 0xb3c1478266998f 0x314589420f841e 0x2bc419683270076 0x31611f8a9f16a6) (w 0x1d9a445c60f1115 0x220c2b24b13890e 0x33261ea88669107 0x220a665c51d0d11)) (q (w 0x129445348838c42 0x333e1ae889c999b 0x175a668c3df01f5 0x18022b4c5d90ad2) (w 0x7c44bf435b86b6 0x334e3018afc8c03 0x1acc272855b1899 0x37c06e80d70a5a))))) (q (q (q (q (w 0x1d0c2b447638ec6 0x3356046818e989b 0xde41408401078d 0x335e5ca841c878f) (w 0x105a66cc0d70d55 0x2a62d58b530152 0x26dc132828b162d 0x2a420f841b06ea)) (q (w 0x266a054c5ab0006 0x1ba410e82610c52 0x1c1c358866f0f26 0x9961b8800313e6) (w 0x105e2d58b530a99 0x27cc132867d0b6d 0x2a41b88b0d082e 0x35c05f86550a1e))) (q (q (w 0x2a62d581470286 0x254a05fc9431641 0xa3c20f426583b6 0xd04470450f852a) (w 0x3741cd83128a9b 0x250e17d8cc68cfb 0x1ccc35883050d4d 0xbd41374305886e)) (q (w 0xe541ea841a8e67 0x266e0e1875e92a7 0x2c5e30885f50c8d 0x137a66dc0ed0299) (w 0xea42174cdd8402 0x25ec17383a899bf 0x215a48fc91f03c6 0x134c35e4ce18aa2)))) (q (q (q (w 0xb9c4d3898c8d7b 0x2e3e3088b8e99c7 0x522672c3d50d3d 0x6602e80ad0032) (w 0x163a056c23f1611 0xf6c351458f810e 0x6ec2cb4ce78ab2 0x7042cd4ce98ab2)) (q (w 0x15644ec4ceb8ab2 0x27e623889f899db 0x24621d80910931 0x1a820fcc2f903f1) (w 0x224c2514c9b9936 0x215c43a836b0d06 0xbe45a548938cde 0x33be0dc87989697))) (q (q (w 0x2252678c1cd1125 0x76467848958ab2 0xfa2678c5010b2e 0xadc5bf88a70726) (w 0x1cb433786a10946 0xf545a44b7f8e92 0x2d24146841c9693 0x764679c3d50f4a)) (q (w 0x33de1ea89de99eb 0x33624eac12b13a9 0x49c43f4cd981be 0x16ce24e85b290ff) (w 0x29d62a88a750b35 0x9fe1bc829904fd 0x24fc06f80151145 0x1ef406e87d28533)))))) (q (q (q (q (q (w 0x5c21b43799012 0x13c43278baa802f 0xf34358480989ee 0xe543e843cd87ae) (w 0x10fc2e343d79042 0x8bc4f6443f8462 0x1fb22e3cb751262 0x23e249fc7ab0386)) (q (w 0x1a7c15684ab0a0a 0x189424384190d42 0x27b61c788750cde 0x1a24154847f114d) (w 0xc8453d841f0836 0xec01c893c8643 0x106c1c887a4927b 0x11da53dc1cb07aa))) (q (q (w 0xf0c0f28bdb1176 0x29ec4d287d118c2 0x42c27f8a4b0fd2 0x10ba53dc13918ea) (w 0x168c17385471922 0xedc08584ff1886 0x170c2278c0e9757 0x30f42f6898d0aee)) (q (w 0x14dc5f885310996 0xedc18f8ba71756 0x1fa2227c13918ea 0x113c0f88577955a) (w 0x113e27f865f106a 0x113c4108a7b18a1 0x1d661028758889f 0x29ee4e78c251241)))) (q (q (q (w 0xcb25d5c64d11d5 0x121c47b4c0f87ce 0x19bc43a868517b2 0x12ac33786870a0a) (w 0x106a47bc9ab10ae 0x2f2c1954bd98276 0x281c4944bcb8652 0xa3c342492995ce)) (q (w 0x128a61ec3930832 0x26ba621c857056e 0x7bc62c49af87f2 0x1af62f986bc98b3) (w 0x321a2e3c3f90b8d 0x7844ca4c8789fa 0x14fe2f9853e932b 0x83a511c38d1445))) (q (q (w 0x35c623420f8bca 0x11f623e8756988f 0x20322edc3d10bb5 0xb4416b475789fa) (w 0xb5e2f1832285a3 0x2e3a191c2030e25 0x23142d0480d8872 0x145445048c58b1a)) (q (w 0x265a5c7c2030646 0x1e924cbc5330ade 0x145c0d64c918726 0x33ee1c980b499f3) (w 0x144a468c8d1122d 0x156c64d415982b2 0x2dee5bd879308de 0xe6458d82931205))))) (q (q (q (q (w 0x33fe294887499fb 0x340641785e70ff1 0x141633885050d0d 0x24e04986190931) (w 0x99a24cc28b0b6d 0x128405545b18b62 0x128c2ca896b056e 0xe6c43c461990ae)) (q (w 0xdb41b5832890f3 0x270e4e186409a07 0xf823afc1cf0ebd 0x7ec26f43e189c6) (w 0x137e2528b5883f7 0x1286250849f0945 0x2d662bf81df1871 0xfc261cc07719b5))) (q (q (w 0x276a247c45d091e 0xcec4df44b5896a 0x279c1ba8654937f 0x1ac435383010182) (w 0x6c14985bb0dd2 0x336e2d58bb51472 0x146a682c4d70749 0x1cca683c1670a66)) (q (w 0x223a399c34d0452 0x1a6c2a88d098baa 0x19e2685c4fd0216 0xf2c3d2467986ea) (w 0x1e41124d0d84f6 0x2e604680b8844b 0x1162115c22b04ed 0xdc49e4d0f8bda)))) (q (q (q (w 0x240c50488a2927b 0x2c462288b109a23 0x2782689c3db1335 0xf9c43449e18256) (w 0x34561e9899a90d3 0x1acc50280fd0285 0x2b3e0e589cf159e 0x345e0a4805d05b9)) (q (w 0x1ac43598a050e12 0x3f41fe8a0718ca 0x33d41c08391020e 0xe4628081d91692) (w 0xe4268cc2991841 0x140467a8107159e 0x1bec3c98ae68723 0x2ccc0cf82498492))) (q (q (w 0x1bee4f98371153a 0x26ac1c1819f1251 0x1bec14683d50cde 0x33d40838d19051a) (w 0xf544f383fd140e 0xe4428081d91692 0x24a62f18a388df7 0x237a50cc5f31431)) (q (w 0x2cdc0a4425384a6 0x13744664acf8286 0x181c5868b1a95cf 0x21d40b98892966f) (w 0x13ec28f85130b2e 0x154462141738aa2 0x224e0ff88e88a27 0x2a8c567873d002d)))))))))) (q (q (q (q (q (q (w 0x1d8239ecc2514d2 0xbcc60948e98aa2 0x260e0f289829547 0x271a1f5c07907d5) (w 0x143c58d4acf87aa 0x251604689449827 0x334a38fc5290e3d 0xc842ce4cd38a3a)) (q (w 0x346665a88fa8643 0x14942ca847f0d05 0x4145528d189a37 0x34662a981c110ba) (w 0x283617c84e11419 0x1ac2115c0790455 0x9e41964d1d87a2 0xf5411f85e714f2))) (q (q (w 0x40c0df8c9084f3 0x2bdc57d493b9276 0x25a41cf4af78216 0x2dc45d3896999c6) (w 0x2dc6101834f076e 0x25a617a83b712d1 0x2af42cd828d169d 0x339c51a88c9142a)) (q (w 0xf6c0e3841d0f32 0x16c611c85b0946b 0x1b421d5c3ab0d19 0x338c5b64b4f869e) (w 0x15b64bc856c974f 0x1af2648cb4f100d 0x201a5c8c4971722 0x12942eb49319262)))) (q (q (q (w 0x163c08686b299cf 0x1bbc35883010652 0xa2c00f821d0dd2 0x8762d585b70b6a) (w 0x24aa2dac3b7100d 0x2eac34f46e98906 0x164a495c3d5047e 0x121439e4bab81fa)) (q (w 0x27da39ec5b90b6e 0x745494d1f8556 0x348e2f586e29a43 0x19dc18083df06ed) (w 0x1abe1f386ae9a4b 0x349e3e885291065 0xdd434c87070cf1 0x6bc0c5851086eb))) (q (q (w 0x61a0c5c09f03c2 0x1b4c07189e507a2 0x6c10f86ef0dda 0x19e65668898830f) (w 0x1b3234cc1d9083d 0x25a421946cd80da 0x175448e4433876e 0xd461a888068da7)) (q (w 0x20ba377c5530fd1 0x42c4ff8757047e 0x2c8424449698aa2 0x25a441449e58c36) (w 0x34ae32b88349a53 0x17ec3fc88151a52 0x196c44e834506b6 0xffc30984b2868b))))) (q (q (q (q (w 0x20a2211c42307ea 0xd1427e8d298cb6 0x20521a2cccf0f76 0x18ac3ee4c899912) (w 0x13742d4851508ee 0x21e43e847dd8e26 0x1f744bc85391066 0x20ac26e85a905f6)) (q (w 0xd441a287bb1912 0x2ba21a2cd2b199e 0x20d40f887e907ce 0x20d23eec82b102a) (w 0x1f7427e881512d2 0x1fe432b85fb1a52 0x1eec1ad83450cba 0x9a21a2c351199e))) (q (q (w 0x41c43288a3027a 0x242463e83df01fa 0x15bc683413d847e 0x215c68d8a1c86a3) (w 0x2bea2b7c66f19fa 0xae23eec5511a16 0xac43118243153e 0xa64177496987ca)) (q (w 0x90c50382b892f3 0xac61f282b10c46 0x37c1f683870f2d 0x1d2447d8d190e5a) (w 0x192c27284451a36 0x2ba42798aa511ba 0xbec085832b0486 0xcac1578bfc8487)))) (q (q (q (w 0x1cfa15cc2fb10e2 0x1cca1f6c0e90242 0x346455c472d973a 0x166c55e849d0076) (w 0x51c2a9871110ba 0xee0e08501196a 0x1c462378ae5183d 0x12e60d684b90351)) (q (w 0x84c35384870a89 0x2d5c5708b8d1636 0x201c06e839b0cfa 0xbfc580454589fe) (w 0xd042f882528d4f 0xfac112861c84a7 0xbd42ff87030456 0x89626e87e70682))) (q (q (w 0x1eea115c39b1635 0x37439843eb95b6 0x1f1c3ef88031096 0x1cc656d88068be3) (w 0x1cce3fc80630f4d 0x1cfe21d802713b5 0x1fe4416839b15e9 0x217618487310fa2)) (q (w 0x21742f9873f092d 0x14e40fe88a08e7f 0x1f9c41983410e7e 0x1e41298be2953f) (w 0x10ec23880090bfe 0x2a7c489873e80f3 0x19a441984dd00f2 0x343c26842538fce)))))) (q (q (w 0x11c4004807713b6 0x6f43d3443b8876 0x13464b287f90fd2 0x20a239fc4ff1051) (w 0x2a7e39f896589a2 0x201c4c981f1040a 0x137403c87bb04a6 0x1bda03cc6690876)) (q (w 0x21aa129c425084e 0x10960f885a70c56 0x109e2d385150b51 0x1cfc213820512c9) (w 0x109e26e8b8f0f76 0x80c1028a9f0f75 0x877 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(11,178125984538633),(12,26599319654702568483962885),(16,8412530502476195242009),(17,7674638256168252850309),(18,846777897163235461),(20,127557309087877),(21,544755279439118145865691381904),(22,8560320662487098900613),(23,1044960471164297352),(24,8707908163810620702888),(29,309521583406448591768658296850),(30,1048257536285724293920558600276517646350991364),(37,127557309071495),(39,113260906021007),(50,1475820599486753849348),(52,127556637565063),(57,16980025517),(60,8301958177208063271033),(66,4021840617514677665836),(67,468430992672219143),(72,8707854109071897763973),(73,8117504253867792375965),(76,7637744768021773295756),(81,68009715161149554038136982),(82,62266801009150399167463567),(83,68010157747890537482051728),(84,9500909268518455898979916481582458147531940610067),(85,4095636594410358423596),(86,4685936917165052977193),(88,53199119357155448965939336),(90,292766964148019217),(92,779210707002597512),(94,118203875909655),(95,4612140932571314167849),(97,9335097442526072922257),(98,164713947643010271641226181265045783388164),(99,572025876515348512),(100,391843405895991315),(102,57429880105953286979477646),(114,1819489987478298665),(122,824244503850426503),(123,477893217953014655491589079172),(125,69826370846779),(138,628928551690120832570972708888),(142,87421443301508),(151,968361341193601156),(153,122060220391559),(154,9335079425378516115624),(155,6715326495144419672197),(158,38387232159432809629687833),(159,99516339626118),(171,36874525164759746403885085),(172,5719953972808401096545890828779538),(175,571992890025566240),(176,38083487868852574695555102),(182,8043649699386536173714),(185,314474553374898512021271609396),(186,9335092931777203462169),(188,418865005472260125),(189,314465183056012789434441646124),(190,4686022487208985485344),(191,1761334),(192,572004985794387999),(193,563017030409265229),(194,869299194304913553),(195,16617114677895795567237251366784270357),(197,549708248595942827329437540497),(200,8301958157414907936913),(206,463926292258414633),(207,572024229395554366),(208,1837515932202229766),(210,557121078272726585324201902213),(222,3246811621601711407121),(243,716156463458975889),(252,869299194304897169),(253,123709823361169),(263,463926289976598566),(270,147019264563128891926962860473386021486623),(274,1013416031312748677),(277,572025879400980509),(278,828761848849604741),(289,1405117108797552491773291263347833457166688281),(290,3800425643783823237127),(292,274853519207667371243443904518),(293,30829748465705265861550086),(297,569510755494376892792799674502),(305,1761406),(306,436884902009708561),(316,549710361891531115279700910121),(318,1044962121573073032),(319,12819341489),(332,3246874684091592286213),(333,139100369068205),(334,8707903660211597377704),(337,130302598054029),(341,468396903785209861),(344,572013781216280623),(346,1013416031312748701),(348,255033179546553311831286497284),(350,8818115676068794523670),(352,67102172214685994126139542),(354,828761847977156741),(355,9408839372927153725590),(356,139100704645294),(359,486445391383175204),(360,27203819665191654117556273),(362,314465182982266336739485720617),(363,299612623073600807260307791879),(367,562985691508899871),(368,8301863596116719902868),(370,127557308375089),(372,42207532655818064186526380050776989832),(373,869298093518217369),(375,1787959290313760772),(386,22972136453068998953713668),(387,1783495277937418316),(400,2535541388632694828196128103039008),(401,123709957873817),(418,2040001),(420,16711606441),(421,16711606425),(424,123709756268701),(426,16711590057),(427,136904768397465),(429,16711688361),(433,2576118587844780141161545656901636),(434,122609975935006),(436,4612122915974922108945),(439,3837377657284981891077),(441,4612122919274195460125),(442,4575346525265165926444),(444,7896017197252722999317),(456,38387859321715215682478105),(463,12953534641),(464,37479061866046405432672284),(465,1148557006153965749),(466,119861197504711),(468,106115557081245),(469,1139540462057152705),(472,139100905914525),(482,463926291520200745),(483,9408974489714014150812),(486,1751935993403244575),(491,105563586273341),(496,8301823051074750234764),(501,85772107948053),(502,7932928713543688331411),(503,1044960471164190852),(504,1044960471835836614),(505,869298094726373530),(506,106115691282591),(507,140200686117036),(510,571992890495336480),(515,140200551743647),(523,3837386693622905561120),(528,76471679385118693416771734),(529,628943666141044532477641040031),(530,1013424279059439775),(531,68010157991103610265780345),(537,1139516820946329760),(541,68009973429073536630374521),(543,1062975419899617413),(551,76473081499763791563776025),(554,127008693756039),(555,1013428127551135879),(561,1035953269896061033),(563,4464503909244010176532),(565,103366442524805),(567,224306412503116),(574,4575211414528773963804),(576,8191322751502737924134),(580,4021840609816753848364),(581,127557107761288),(582,76472860107331148657958965),(583,1044960472708284614),(585,941305654743367712),(586,16980222140),(587,15369609380),(588,3984965149814423953453),(592,69827377635407),(593,69827377872990),(598,314470018906910242585411444806),(599,9371770240541748092968),(601,9372008966515296960686),(602,8560302674479955574920),(603,1144045712428294318),(604,7637807818416556556438),(605,8781650092015765151889),(612,7637672709877039988872),(614,123709689569425),(616,6198817656678277373977),(618,1139536613564719249),(619,1013431975707672733),(621,7563957791726800871560),(623,69827377619015),(628,1751949738842415122),(642,68725852823612),(644,441403896880578610),(645,9408974512256620175567),(646,1801492083522560018),(647,59927746158624),(648,7674633752569565028492),(649,572025878663061551),(663,4575211414528572620828),(671,140204712960181),(672,138553499295900),(674,345756794997754180732728387194445820477444),(678,869295344739205256),(683,31435871780665638412476448),(686,409875950441062425),(687,314470321470438058718078009375),(689,3800452665933490757639),(692,98531513050719486512644174),(693,139103322202327),(694,140204712927392),(695,2576175533993503007822990786617397),(696,1139534415212462212),(697,1148541614467629206),(699,711638566019194935),(704,968387732626989206),(705,463906499438460975),(707,1787976884513071108),(711,3837386691972967055367),(713,2089231806845254059076751080964100),(719,123709823836367),(726,314463369556512819510197428244),(728,3837170492802037260324),(729,3837386686477556654159),(730,139101174472756),(733,722988418740655753939327975428),(737,15503843494),(739,1031430430359216309),(743,31738103217549949327040534),(749,292764215503224854),(750,8818012098223959105577),(760,5152296590766078913669798386532405),(768,1013428127618572447),(779,68725651431484),(780,21104029974474776713881929517030129708),(781,562979093835259945),(786,563017030878896181),(789,123708950970527),(828,1349327129689682042122809008945349451734753284),(830,562979092895604761),(831,122604070322238),(844,436884902009765913),(845,314473343821916618283572191257),(851,549493036447866899),(852,16980418780),(853,216055242866692),(854,1139516820879048857),(855,4685936895723166752793),(856,213858904293420),(857,222652312633348),(858,3318039),(859,224851335888900),(860,4575283464424686755886),(861,299611715862578624195939508249),(862,15369609392),(863,1148524020469325969),(864,3285261),(865,4685909891719199383577),(866,6789217058628868120709),(867,6789122481387425898629),(868,3350799),(870,828750303037956231),(871,279253416822431769),(872,1148524020201070752),(873,314470321470447071964445335577),(874,3186967),(875,828750302635262087),(876,62870636653085369849487496),(878,1139531664621273188),(879,3350807),(881,127558718234797),(882,3318043),(883,3350817),(884,68727664648261),(885,3219749),(886,3252517),(887,86867928932439),(888,3579064714900986667039),(890,3252519),(892,30829305680793252013326340),(893,314473343748102608295335100441),(894,216057927548972),(895,14646976032994075500562),(896,217707194990636),(897,129757943177392),(898,222105241501740),(899,224854020571180),(902,69825297129531),(903,3285297),(904,8276203596120767490100824901943313),(905,15101313184),(906,213861052039244),(907,31435797894589808457883654),(908,220458121805900),(909,3247018815225137127449),(910,869298094323605664),(911,4612122915975123410969),(912,3246865665347264126998),(913,3579064696205866115094),(914,140202632265903),(915,614076294640315697284754096276),(917,7121271962204766388372),(918,70126147015732895321333929),(919,3350847),(920,98966515687445),(921,92368640614409),(922,1139540462862344349),(923,3252549),(924,222656205463556),(925,3318085),(926,17282012711236722444346502381637410834),(927,117655865073689),(929,3252551),(930,3318087),(932,222657145061452),(933,1744440747103489872843257378029572),(934,217709342736460),(935,1837518131762454546),(936,1148548761964232863),(937,140201625485471),(938,1139538264174674096),(939,70126220505421030774726681),(940,1013428127551463569),(941,571987392802840601),(942,3318097),(943,292768063391244305),(944,572025878461554743),(945,67294743390343628143016938562010685461),(946,8302034753246813757597),(947,3542193746400837730332),(948,436884901674221599),(950,3837377668281373466665),(952,571992890025443359),(955,18135842856281024290144260),(956,18135842856281025699545094),(957,8412544059460069523593),(959,125909182128261),(961,139103792046244),(964,3579064714899979952159),(967,1071984270032773325),(970,572004985123282975),(971,32989040254996),(972,571992890830749727),(973,292763116058705949),(978,217897094246439653417228115990),(983,1148541614802854045),(988,26598581879519061104295941),(1006,2576165632589140982024917416861721),(1009,14905541204448148529184),(1011,139103321989303),(1026,1764713253186938012756388855562244),(1028,5963285946135070703064830202789928),(1029,292763115857379348),(1030,15504023757),(1031,423388398658183190),(1032,139101174472881),(1033,292763116192899092),(1042,58337607600936672474431647),(1059,391843407506776071),(1066,123159664599129),(1067,69827377741886),(1068,572025878461472799),(1069,69825297276990),(1070,8412471988119249788953),(1071,3837386676579804168214),(1072,572025878662799391),(1073,69825297104947),(1074,314454301432251563378183651334),(1075,572017629976780822),(1076,572008833413799958),(1077,1013432525530955935),(1078,123710025072799),(1079,423386749323337750),(1080,34088551882774),(1081,860235361274994719),(1082,69827377725500),(1083,123709488226454),(1084,562979093835128857),(1085,15905816676),(1086,8301863596116719902856),(1087,7932969247588931018888),(1088,495453140528439366),(1089,2576140873485865556092630396928030),(1090,15101313244),(1091,139102986444981),(1092,4464548966684452061216),(1093,139103724937380),(1094,16980418756),(1095,4685968442364189663254),(1096,869299194305118377),(1097,869295893421146257),(1098,4685909894469521760281),(1099,869283249036443676),(1100,1906764406485414754156016104947716),(1101,57429843203460139597349006),(1102,2039992),(1103,212942311368808125136680042500),(1104,15101296800),(1105,30240126828564),(1106,139103590645948),(1107,3320765255823988736044),(1108,118210855846020),(1109,9408708773486836048025),(1110,123708347064456),(1111,139102919237789),(1112,86321931657268),(1113,84122639171612),(1114,123614657439076978249580550),(1115,105015844151461),(1116,139102986543292),(1117,139101979771037),(1118,1139511872942481556),(1119,7010591510958125162646),(1120,88520954478656),(1121,8560158546095726952584),(1122,68010268698597895616839708),(1123,76472675126447617643716628),(1124,69825498669118),(1125,1139541563179573456),(1126,1148541613997547673),(1127,139103321890973),(1128,9298230997419579539653),(1129,1139516819939516569),(1130,4685896381471549538326),(1131,869294244422164616),(1132,84122774044702),(1133,100615582834820),(1134,4464548966684451979286),(1135,8560158546095726968968),(1136,869295894495019144),(1137,563017029805056029),(1138,563017030140600349),(1139,292768064666312729),(1140,4686035998007800373303),(1141,571992890495352870),(1142,136901614051380),(1143,136901613223960),(1144,86321931657350),(1145,828750302903738501),(1146,127557107744904),(1147,4686036000755103023164),(1148,4095636601008770613294),(1149,31133160660864922755940356),(1150,2140029502323630850052),(1151,139100905971886),(1152,3579091737048506802245),(1153,32989040255012),(1154,4685909892270431813702),(1155,1139531116677685405),(1156,34088551882790),(1157,846777897163399315),(1158,3837377660034230853670),(1159,1139511872942481541),(1160,571992890495377446),(1161,1013416031379972253),(1162,869299193499615293),(1163,9298230997419579539660),(1164,30240126844950),(1165,562985691106377760),(1166,4685909891719534927897),(1167,106115221414045),(1168,218254266122244),(1169,9298230997419579277484),(1170,549700692219197856098387468438),(1171,3579064689608527888401),(1172,544994935452770372),(1173,4685968447310448222249),(1174,4058752127206357917734),(1175,123709487833223),(1176,106115557081140),(1177,103915996954781),(1178,101167217877140),(1179,571992890830741529),(1180,391848905400434719),(1181,37782178782682198921437209),(1182,396364599655473159),(1183,8264852992934283845665),(1184,62870636653085369849487502),(1185,562985691240636452),(1186,7674624745370176069774),(1187,720660063086346249),(1188,571992890830938160),(1189,292764215905927199),(1190,1013430876196315289),(1191,571992890495352854),(1192,139102986403940),(1193,4686035980413466574877),(1194,553994437119369286),(1195,86867257516055),(1196,8302025743298779676831),(1197,572024228724351007),(1198,571992890360979485),(1199,130857454641328),(1200,797206957395509303),(1201,7674633752569565028488),(1203,571992890495377430),(1204,4685941425712012869679),(1205,38387490413869084560539692),(1206,3837386686477556441095),(1207,828754151395762311),(1208,572025877991710751),(1209,869299194036609184),(1210,824246153117745284),(1211,8412544059459062907028),(1212,119989134471436037181874199),(1213,869298094524858527),(1214,1076416942568824873),(1215,1013428127618302111),(1216,123709488226464),(1217,1013424279126270109),(1218,1013430327111319709),(1219,828750302635278469),(1220,1139536614907093149),(1221,855787295844065437),(1222,16980418748),(1223,130857253478576),(1224,8301904129064598503583),(1225,106115154485408),(1226,67102135271649454511538321),(1227,1013430326641549469),(1228,1031425481885515909),(1229,292768063391260689),(1230,828762940978290711),(1231,869295345141801113),(1232,140203303493808),(1233,127008694124680),(1234,139103322202271),(1235,139101174472878),(1236,7121271975399778410649),(1237,69827377872958),(1238,572025877991792671),(1239,869295345141883030),(1240,139103590424757),(1241,572025877991768095),(1242,32946549349750620708782124),(1243,2109620692289712716710386317246500),(1244,9371765731442414837814),(1245,391848905400557599),(1246,824242854582960260),(1247,824258248953725061),(1248,1139516820879122592),(1249,71335183583358810579746878),(1250,270246217769000985),(1251,436884902144081949),(1252,1499222),(1253,86869941936183),(1254,7933032305682778628231),(1255,3246811622151735681029),(1256,495452590638030889),(1257,3579082731499056005151),(1258,968361891083747463),(1259,3579082729849721454623),(1260,572008833413799961),(1261,127558449922184),(1262,968373436358566035),(1263,436884902143926289),(1264,968375085693083783),(1265,828762947488784519),(1266,2535571094356827459098052686889001),(1267,34088551653395),(1268,292763115588919313),(1269,4685909893919765954589),(1270,4686036000755103023157),(1271,3247018808627530489881),(1272,1382787770408599082056113748656015446624059398),(1273,37478951172067865758367772),(1274,67102393472023290447011975),(1275,1918587496001439842308),(1276,1144037465621373086),(1277,562985691710398496),(1278,1067480670338154694),(1279,3468384250457051414550),(1280,9408654724793481027741),(1281,3837386691973973729321),(1282,1823973793681547270),(1283,69822679752751),(1284,2250741493063529701382),(1285,7674638256169058181253),(1286,869282699684225159),(1287,178126320082948),(1288,58337607596435821894566047),(1289,9408654726441876037777),(1290,69825297080351),(1291,99516071190662),(1292,576946859133258264920095662216),(1293,982941922646356913473246666773),(1294,38386715538020300621275180),(1295,727940178971584252433408524294),(1296,38083524784860919274766366),(1297,38083487882362823821738013),(1298,711647912471830561),(1299,1139540462862188701),(1300,3468384250457521315862),(1301,574473998380409084658464571447),(1302,68725651243067),(1303,68725651234845),(1304,4464548966684787662880),(1305,69827176046639),(1306,4685909895569033666591),(1307,1139541010806202527),(1308,486445941273698372),(1309,6641539521048671625303),(1310,572025878662783005),(1311,9408708775685859303581),(1312,572007186361409558),(1313,563000534513369133),(1314,4575283472122610548780),(1315,3247018815224130453511),(1316,292758716737069073),(1317,4686017978110256078873),(1318,292768064196567069),(1319,562985691710218269),(1320,1067443828376248418),(1321,2140043014223769698320),(1322,2361444477154332344336),(1323,31435797845041965414162437),(1324,16980082861),(1325,19042574141505591390339090),(1326,405368501919383568),(1327,1139516820879220900),(1328,3579064689608527872017),(1329,9335065917327406260377),(1330,129757741490345),(1331,140200484135007),(1332,342311506240749574),(1333,572025879535558743),(1334,869298094457921684),(1335,123709823770784),(1336,572010483352567839),(1337,38387859321730061237231641),(1338,4685909892270431789088),(1339,1139538264174731440),(1340,38387232159441056772317225),(1341,982950990770541594116064747538),(1342,139101979811997),(1343,1013406683718885509),(1344,544996034964398118),(1345,468429892825489444),(1346,544994935452770340),(1347,1139516820879220905),(1348,4464575992129231691817),(1349,463926290647785513),(1350,178128199131140),(1351,178128199131145),(1352,218258158952452),(1353,405366852517666820),(1354,454892702778163205),(1355,3837386660635610390535),(1356,2990417),(1357,396364600662237203),(1358,33539064520742),(1360,4464503909243540373512),(1361,12483698833),(1362,423386749323124755),(1363,47832447107091),(1364,7932928713543084351635),(1365,1144031963700273247),(1366,572005537026596895),(1367,4464548966684452077590),(1368,711654512695975969),(1369,562980193548083225),(1370,69826371084375),(1371,4685968439065587212313),(1373,38386900045993434027507756),(1374,436900846807654432),(1375,8707908082439041810464),(1376,9371954918371362455710),(1377,8412679160296561352741),(1378,1639378441399214124),(1379,9371990951015598104741),(1380,17531416839961858464342022),(1381,572017632325853246),(1382,36573585135079029607907335),(1383,4685909879624235933725),(1384,4686017983609291030598),(1385,4058752127205888016406),(1386,572013781216305199),(1387,454892702778335252),(1388,8560118009301034123397),(1389,85765463941141),(1390,247606143699950350403966746630),(1391,869294244623491205),(1393,1031427681043259561),(1395,140202833338521),(1396,391847256133115929),(1397,252568181091788817734214205516),(1398,828750302635253896),(1399,463904850171043881),(1400,4464575966839121977352),(1401,2804215876716876439558),(1403,38387490346313439473090585),(1404,574473998380517170498087870489),(1405,3468384250457051414553),(1406,69827377856604),(1407,3984965149814423920645),(1409,6789122481387425939589),(1410,423386749323370515),(1411,571992890025435161),(1412,572008833883758630),(1413,38387232159450402621153321),(1414,468429893160902701),(1415,1842007985816510510),(1416,8560329699926614417553),(1417,4021822604766240948252),(1418,436884902143983641),(1419,1031438677635891369),(1420,4649079449018291306540),(1421,69827377856572),(1422,69825297080375),(1423,2576175538225075449395465706487852),(1424,454896551270432809),(1425,2089231806845364757556692634509333),(1426,17531453733450004876681220),(1427,3320801288466613714948),(1428,68723436593188),(1429,34088820334630),(1430,572024229798355023),(1431,122408203811973330150506500),(1432,15503843504),(1433,69826370871355),(1434,17531453724441157293981700),(1435,4686036001857030864941),(1436,68726724976693),(1437,4612122903329531928601),(1438,1013416031312748703),(1439,299612320325443395514253123604),(1440,30829748429675369062522886),(1441,1819524072808636460),(1442,4462635249165255850931743397904516),(1443,1139540463197888669),(1444,4685909879624235933721),(1445,1071986468787331217),(1446,554003234286264358),(1447,1148524019999572121),(1448,14499433610549794291756),(1449,468430992672546863),(1450,19647332235249081842548777),(1451,3247018792682128572423),(1452,77077101530108245583274134),(1453,4686035993059998187599),(1454,563017030409134125),(1455,123709890871453),(1456,31435318328795581733175303),(1457,68726725025851),(1458,1033125766064871882756),(1459,4095641094161963606038),(1460,3726535066004918345748),(1461,454899300049461268),(1462,139103590686896),(1463,1139511323186667673),(1464,1139534413736353945),(1465,441397847553171511),(1466,106115691372716),(1467,36574064813484140019458089),(1468,1013398437112299536),(1469,15053115177380602298444),(1470,15053115172981817532478),(1471,2576175533086661015109635490103326),(1472,3837197511650619736100),(1473,139103321694361),(1474,7121267459154894831764),(1475,1783461190794838047),(1476,7121289988698641997972),(1477,129757473013929),(1478,238715522013962260),(1479,123709756547225),(1480,1031437021589348390),(1481,7010591510957521100935),(1482,1819489987813892140),(1483,123706870669423),(1484,1013416031178530975),(1485,123708011520153),(1487,9408978994411810848921),(1488,127558718169252),(1489,1148557006153883817),(1490,9408979012005607579801),(1491,139103590686913),(1492,140202632143007),(1493,2089231806845254059076751081005060),(1494,563009333223759925),(1495,67623992074276),(1496,1819489987679658030),(1497,16711491737),(1498,468430992873914404),(1499,101166412513425),(1500,562985691710447648),(1501,3246771085906328821767),(1502,14315123785353289572356),(1503,7121262956101197283358),(1504,3247018787184838909972),(1505,105015642783903),(1506,130856984641705),(1507,454899300049502253),(1508,62870599701049876713406600),(1509,88859811125191751070040070),(1510,7010591510957722427527),(1511,1031430429688012936),(1512,824246153117843588),(1513,100615985488004),(1514,6789226074075533926550),(1515,490925348289396781),(1516,2398355985746165424149),(1517,1013430876330262687),(1518,572024227247915055),(1519,860288146021327007),(1520,869299194305134752),(1522,574473998380517170498289197081),(1523,140195182403647),(1524,6789217066326187810969),(1525,69826370846771),(1526,1008928926910218396),(1527,1139536612759609513),(1528,139103322218702),(1529,4706090994732200541057700115832854),(1530,716158662817661060),(1531,55830030234717289286803185428972798017),(1532,1035927981732978822),(1533,171516769580832406488843954350690505269270),(1535,292768063793922065),(1536,1002758031399067142268909568004),(1537,37479061866046405432614940),(1538,37479061875055253954797596),(1539,3984965150914136940585),(1540,139102986444957),(1541,18135842856279375626797062),(1542,486445391383273513),(1543,571987391796207638),(1544,1139516820744904863),(1545,4686035980413802225696),(1546,6789122479188201341063),(1547,127558718234757),(1548,1906764406486337091359701582528516),(1549,1139540462795194525),(1550,824246153252077713),(1552,19647295310230786880356356),(1553,4058752127205888040982),(1554,3247018792682598375431),(1555,454896551404675113),(1556,1013430876397346969),(1557,139103321833629),(1558,1139511872942481555),(1559,123708950962329),(1560,127557241798831),(1561,860244157368016937),(1562,986392784616775839),(1563,3246919706893256671252),(1564,720662262310944901),(1565,238718270792957957),(1566,563017027993190445),(1567,999920078253678751),(1568,123706400825497),(1569,69827377741871),(1570,1139532215585702045),(1571,29139474259987),(1572,3247018787734326247443),(1573,30527775292244086690578438),(1574,119989946348879154363678798),(1575,14905541204448148553760),(1576,1892478),(1577,1892406),(1578,571992889958408224),(1579,4464598510126361813012),(1580,8301967182756440096913),(1581,97926828766469738272686084),(1582,869299194305093801),(1583,1499256),(1584,139103322218524),(1585,139103321718812),(1586,1819489987679600669),(1587,454892702778236933),(1588,30527590793274302167826436),(1589,257522057164262550919165714437),(1590,32989308690452),(1591,571987392802971689),(1592,69820152100722945095557145),(1593,240188478467435059386320781341),(1594,1139537711398584407),(1595,14942101406429315383300),(1596,62870046294216368882516103),(1597,3246865670295267778565),(1598,463901001746030614),(1599,4464598511229094764585),(1600,106114214838425),(1601,29319698144455138075713561),(1602,3800421122591875735577),(1603,3579060193706555678737),(1605,4685968447862754230310),(1606,139102986444974),(1607,140201625657503),(1608,1148524018590228532),(1609,1139534415212847257),(1610,1139534415212953804),(1611,14905541203348301398060),(1612,292758717542432797),(1613,13503588686185123004494),(1614,13503588675189469765710),(1615,4464548965035184226333),(1616,26599578012717786016751641),(1617,1842001386330562566),(1618,1002758030144688545256525856774),(1619,21103948820068795428488092630357426180),(1620,4685864843627626668057),(1621,19647295278696244109811718),(1622,571992890830880815),(1623,1033125767164584837124),(1624,30527332525346472761466886),(1625,1764718205853863337492701610393604),(1626,396334361072549893),(1627,14610384306913283522592),(1628,136345952133145),(1629,68009752068149049088393352),(1630,1139516821416157343),(1631,1013416031312650393),(1632,15053106167432971141196),(1633,6789217054778697719869),(1634,27203708975712865310089260),(1635,562985691106394148),(1636,572017630178107414),(1637,121504424362044),(1638,28715308972093318854197292),(1639,16711688345),(1640,69826370822199),(1641,130306959990909),(1642,56825896815999337094086801),(1643,14905261975772888137760),(1644,1769943792292634630),(1645,141574580498247878031437686015967061254150),(1646,123709823328401),(1647,7121298993149788815517),(1648,572025878663061566),(1649,139103590424753),(1650,572024230267854903),(1651,4058752127208774164559),(1652,4685909894469521760285),(1653,4685909892269961633817),(1654,572010482681241625),(1655,571992890830741533),(1656,314474553374898513670874497049),(1657,314466089676531965769241796630),(1658,38386973837467280977633302),(1659,4685909879623900274705),(1660,67103537435885281555505302),(1661,562985690569318417),(1662,572025875844210733),(1663,572025878662840349),(1664,126455112474729),(1665,33539064520726),(1666,68010268689594547740868765),(1668,314467903286725916983751401494),(1670,26598766373994040817557526),(1672,2029380564179484909574),(1673,571992889555673105),(1674,292764215100563473),(1675,50512448813203952637728450889788850181),(1676,255044967864724289255490445337),(1677,4612235510914550005837),(1678,14351859657960319279148),(1679,257507245719818253582884552710),(1680,405366852517666837),(1681,127008962420909),(1682,571990141984759834),(1683,138548934877277),(1684,2039894),(1685,2039934)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2728370,get4 s2728370 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2728370 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20a426882f91415 0x150c65f87bb0e7e 0x1094213843b0b52 0x8963f384dd044a) (w 0xbd45e2861f156d 0x109641484d10fd2 0x201c43c82ff0a89 0x19a403c8224884f)) (q (w 0xbc45e9892480f3 0x1a1c1be842f05ce 0x11dc2bc87650a3a 0x19bc4cb81f107f6) (w 0x13743f38833106a 0x19f41088426844b 0x89441487f90fa2 0x2cf441a87e71066))) (q (q (w 0x8960f88993100e 0x32fc5c785431141 0x7c411287bb084f 0x80c21342258fce) (w 0x2f043f444278fce 0x109228ac7311052 0x1f4428a8993040a 0x1872212c8350e7e)) (q (w 0x10bc5a5898f0772 0x26cc55b83c90c3e 0x20a426887e905f2 0x89421281fd056a) (w 0x1cfc3f38833106a 0x89633184270f76 0xcda15ac993100d 0x8921dcc049008e)))) (q (q (q (w 0x1092112c66900f2 0x20ba212c43b09ae 0x6f43d444278cce 0x1cfc26887eb0ff6) (w 0x10ee17c8cba837b 0x1eec21d854d0379 0x4c4028804d008e 0x11e07c84dd0252)) (q (w 0x264c35e885d100d 0x6f410282f90322 0x2e2a026c7e71066 0xbd42ff8b1713fa) (w 0x33c06587bb009a 0x3c22c811f025a 0x137421385c9008e 0x18da023c0f908e2))) (q (q (w 0x199c4d78bc50cc6 0x1092026c47105ea 0x198c23984710b16 0x162a028c047009a) (w 0x1443dd83230cc6 0x962028c47308e2 0x278c4cf83370cce 0x7c41fd804d0686)) (q (w 0x190c30f84a28197 0x2c6c2d386030a8e 0x198c217883506fa 0x33e3f3883309ba) (w 0x125c42e83a91315 0xb9c178839f0466 0x201c06587bb019e 0x1441fd81f11326))))) (q (q (q (q (w 0x11c3f38833009a 0x11e03c82250cd2 0x191a026c2c9100d 0x1462f5860f19c6) (w 0xc4a03cc3411121 0xe6458d80cb8526 0x6462808894819f 0x6f60e685010b2d)) (q (w 0xc1a102c72d15c5 0xe741c4896b189a 0x178c2ce88750306 0x19bc41c88370b56) (w 0x19a42aa854b0aa2 0x14042ff8667040a 0x2a643054183839a 0x2984102c47f0986))) (q (q (w 0x29b40698afd0b3a 0x1a1c2d7837d073a 0x15540c184af0042 0x201c0e681bd0aa2) (w 0x60e33785010d2a 0xe7c3d0898b0f3d 0x16740d9842905f2 0x2bf45308295040a)) (q (w 0xdf453680d30b8e 0x12bc01086870b5e 0x19bc28086950672 0x6f62aa85510ab2) (w 0x19a450883b50fa5 0x8963348aaa840b 0x19a410281e30fa5 0x15440de82f5044a)))) (q (q (q (w 0x78c50841bd8d2a 0x262c1cf4205876a 0x8161fd83b5040a 0x201c0c181bd19e1) (w 0x6f629487d08307 0x60e40382050306 0xec0a180c1155d 0xee08281c10a02)) (q (w 0x60c3f489c90ab2 0x346c30c41059066 0x21d41ce838902e6 0x5ce294866f09f6) (w 0x6cc55880ef1709 0x19a442a859681df 0x2e140fa87d08307 0x3bc0c185291166))) (q (q (w 0x19a455583391126 0x3be34a88070f76 0xce45c289e3142d 0x201c3dd80ef03d2) (w 0x6f42cb40ef808e 0x7d434a8aab10aa 0x60e09286690366 0x47c0948adf001d)) (q (w 0x20cc3dd80ef0306 0x20ac4038047020a 0x198c41a40ef808e 0x8d2077c0ef020b) (w 0x297c235898d14b2 0xce40778a87076e 0x29645ba40ef900e 0x81644a87e88307)))))) (q (q (q (q (q (w 0x60a112c5010f75 0x1f020c1c3f9134e 0x1fe211ac7b7181a 0x2544149ca850426) (w 0xb2628e86930c06 0x1e72102c5010409 0x6cc0e2842f05f2 0xbc4112859685e3)) (q (w 0xb2410287b50ab2 0x20bc0c1807901de 0x81641a80471056 0x2bca164cabd0a5d) (w 0x140453082f1890a 0x1ea41e28a97059e 0x1fec41b8ac30f7a 0x75c623873c8673))) (q (q (w 0x1eec3d385ab0426 0xce427d882d0ff2 0xce6231882f1056 0xc06f811b0289) (w 0x1b5439d8437002e 0x2c34306877d0f0a 0x2a5c16784850e2e 0xe2d58213078a)) (q (w 0x19ec28087f9105a 0x2f8200bc19908c6 0xe760f183899316 0x20ac3dd8017105d) (w 0x8140c2833909d6 0x1e40778047063e 0x94a00bc98d0306 0x145c0b6800d023e)))) (q (q (q (w 0x10ac1cf83f3191a 0x1e400b83430d5a 0x315a00bc6670306 0xc243fd883706f2) (w 0x1fbc00187f082db 0xe23188950fc2 0x1ff441f8c071081 0x81623185f10006)) (q (w 0x814129c5011055 0x28ec28e867b063e 0x8d43e143798612 0xd0c0238379046b) (w 0x894674437981de 0x1efc3e387b50f66 0x121418243f38a3a 0xb5c4e78b8d0622))) (q (q (w 0x16ac1098a8901ba 0x200c425884f0fbe 0xfcc41585010006 0x7b40fc8a3b06f2) (w 0x19ec1848047063e 0xd0c0d982a501de 0x1e417386670856 0x20d2182c51d0306)) (q (w 0x19ec41585010006 0x1f0463f87c286f3 0x190c30183790f6e 0x29f462284c70c6a) (w 0x13ac28e82e7040e 0x1ccc0a443798672 0x1cc4415850107e7 0xc141bc839d0f76))))) (q (q (q (q (w 0x3bc1848047063e 0x199c21583430366 0x5c173828517c2 0xc164c6818300f2) (w 0x8140c2873107e5 0x11c18f85970aa2 0x17c40d9867b0612 0xc1434986030a02)) (q (w 0xa145f0866708c6 0xb9c2158343131a 0x3bc0c18079002e 0x7c2ab8a92840b) (w 0x16ac51c85270a42 0x20043ff87cb150a 0x3743ec437988c6 0x254410988c7150a))) (q (q (w 0x3bc280820506f2 0x2f8433384630366 0x60c03c8017050a 0xc143498603131a) (w 0x1c02102c0471056 0x15642418a151522 0x85c40187e10006 0x2a1451c8c6b0426)) (q (w 0x20bc23185010b56 0xc7c41584eb0cf6 0x7e41ce833912a2 0x1a4c3018235040a) (w 0x6cc1a18667060a 0xa941738be10856 0x1e44c68017050a 0xe0c180ef008e)))) (q (q (q (w 0x1c840a480371815 0x1f5c28081cd01ba 0x29a200bc83f0ffe 0x16dc3ec8485152e) (w 0xc4c32882ff01ba 0x1e61098b210eda 0x37416b8c6b18d1 0x20043e585ab039a)) (q (w 0x5c415850100f2 0xa941de837d08c6 0x11440b64017934e 0x31d431f85df0c06) (w 0x5c2f6862f04aa 0xb9c1de83090272 0xa4c4164017934e 0x99a03cc667105e))) (q (q (w 0xbf438b86b90482 0x84c3b68b21090a 0x118c3db87c10f86 0x12f442a859a82db) (w 0x2c82102c82b0c86 0x20f43fd869d0c9a 0x13ec4478834846b 0xcdc41680f9046a)) (q (w 0x2aac102861f0586 0x1ab433481b31056 0x180c0b68343133e 0x11c00b866700f2) (w 0xa941be81830cf6 0x3bc00189a705ce 0x17cc3078030802f 0xeec0778309002e))))))) (q (q (q (q (q (q (w 0x25d410340178006 0x32045db8ad900de 0x2704210824d11be 0xb9c00b83410bfe) (w 0x11c00183bd134e 0x2a145478bb48007 0xc62928b1e802f 0x1e637e872907d1)) (q (w 0x5b662a8bb10fc5 0x18920c1c34b0f75 0xe4c38342058c9a 0x906102830e846b) (w 0x11da010c021100d 0x137425a42559306 0xa4e1b987cc850b 0xc1629a853d08ed))) (q (q (w 0x203a09fc13f0fa1 0xe3c3cb43398a92 0xe761e58bb886f3 0xe3c1f9c2fb16a9) (w 0x16c44238cb087f3 0x1602210c21305f6 0xd144104425824e 0xfe61ea83f88877)) (q (w 0x103604f840d035d 0x1034500893319a9 0x2802231c0eb02c6 0x11ce206818f011a) (w 0x2712241c8e91051 0xdfc5a044af871a 0x130e1778870896b 0x1a12268c3d313f5)))) (q (q (q (w 0xc3a28ac39917ae 0xbec4a9887502ee 0x18743814517872a 0x245c25b82bf0502) (w 0x26e2140c4dd07e2 0x1eea1f8c41b07aa 0x32a440a44b79766 0x20841aa88070692)) (q (w 0x34ac25b8d2906b6 0xd561e58d1c8693 0x30fa011caa30045 0xed4403435b8afa) (w 0x2b74302874c876b 0x3640708a471242 0x1e5c344864b0ce2 0xbec1cd8a430d0e))) (q (q (w 0x14a40dd89d6896f 0x12744aa452f89f6 0x12761cd84b70d0e 0x201a29ac1270e55) (w 0x1134212446b88d6 0x10c4408842c884b 0x215c50e8b7e885b 0x151622689cc8a7b)) (q (w 0x2d0a2a4c5591469 0x154c01d454d9826 0x154e1e9893a8077 0x14522aac51f0b2d) (w 0x255c40a45798ca6 0xf245ba83f511aa 0x172464e8aea8b03 0x7c50745a78aa2))))) (q (q (q (q (w 0x21ec2d58a390b6e 0x19ec3a687370c06 0x169c2d4c68b105e 0x2af44f587490f22) (w 0x10c40d98a750b36 0x1f444d382e70aa2 0x16a2218c4fb077a 0x166c55e89eb0a3a)) (q (w 0xef43e88a750b2e 0x1fe22d3c4fb0aa2 0x267c469881505aa 0x6ec0e687e90f76) (w 0x1f444d3837d0aa2 0x13ec1db8807077a 0x205421087f885ab 0x10c41a18359105a))) (q (q (w 0x147425e8c7500a2 0xb542cb859b0b4e 0xedc3e888070b02 0x154427d83bd0776) (w 0x1d243c88c9c80a3 0x29d455e89eb15d6 0x11da16ac55109f6 0x323428182e71862)) (q (w 0x165c2cd851d08fa 0x17b43e888bb14ea 0x154427d867b05aa 0xe2216ac5c900a2) (w 0x2ab43f48a2b0792 0x6cc02884fb0bda 0x1ab463a438985aa 0x30c3d343bb9326)))) (q (q (q (w 0x17b40dd81d10fd2 0xeec40a83890fa2 0x30e02882d50366 0x6143fc83c90159) (w 0x1fa43dd87a705d6 0x15440dd81cd03a2 0x16b41558898815b 0xd3c3fc8807047e)) (q (w 0x25b458e87bb05d6 0x13ec3f4891f0fba 0x2b43e88aad0aa2 0x201a056c4fb00a2) (w 0x2d3c0fc87f91866 0x7143dd87a7173e 0x2b441a83bd0382 0x323c182868e83f3))) (q (q (w 0x20d41de81f90fd2 0x2e4441641f9815a 0x2ea42bf842108ee 0x1fe440389a7047e) (w 0x323c4698b4f0d7e 0x7443f487bb0f4e 0x7e43e881bb039a 0xb1a056c0ad106a)) (q (w 0x349407c88350af6 0x1fe411f8cb30656 0x6ee17d82a514c6 0x20d411f8ba50ff1) (w 0x1fa408987950656 0x36407087bb0376 0xbec3cb873102e2 0xdf44d383b7100e)))))) (q (q (q (q (q (w 0x21cc21741bb82de 0x1e9c5b882f9100e 0x7460da81b70f76 0x20b41e48ce3085d) (w 0x201c3fc842115de 0x1a6a0fccb7114c6 0x20d41e4886716ce 0x7243d386bf030a)) (q (w 0x1fa40fc87bb0216 0x30bc5f8418583a2 0x20bc22787bb1142 0x6160e887e9030a) (w 0x2f146928cb30ff1 0x5c406c80e1106a 0x20bc3cb865f0c5e 0x6ec15282e7100e))) (q (q (w 0x6141be89a7076e 0x338c2ee864282e3 0x20b443d84bd09de 0x2a2c2cb859d0656) (w 0xbec33d80ad047e 0x3142056c80709f6 0x1474056882f0186 0x21ec14e898c815b)) (q (w 0x19ec68085e9105a 0x2e9c41641858ff2 0x2b44158c610842 0x2b63fc8807030a) (w 0x2bdc3148a7b0f19 0x2b4c553832d056e 0x20bc680823f02e2 0x2fc4630844f0936)))) (q (q (q (w 0x1eec08584ff0ff2 0x6160568433069e 0x20d4329855109e5 0x10bc1e483a30652) (w 0x20ac64387a705f2 0x1eec27f810b030a 0x2b41db8433069e 0x26c440340ad8ff2)) (q (w 0x1cfc5cd87ba830b 0x2bdc4e841bb90aa 0x201c60887f9047e 0x318c41681711942) (w 0x1f7441581f1174e 0x20bc27f8aad0fd2 0x7262ea8af682e3 0x1a6c0b888211992))) (q (q (w 0x5c6417810b09fe 0x137431e861f1991 0x74608586c31056 0x2e9c41585510b9d) (w 0x20b443d81d11042 0x20bc0b885e10bc6 0x5c608584ff0cf6 0x1d5c0e8c44f1055)) (q (w 0x7420fcc1710bc2 0x7e463888210186 0x2b4450417182e2 0x2b6207882b1182) (w 0x2a2c0e8c34f100d 0x1fa441681e912f6 0x30c556898d105e 0x1eec05684fb00a2))))) (q (q (q (q (w 0x28aa028c7f902e2 0x13ec585882f0bda 0x1d7c3d340c387aa 0x1fa20fcc3d519ba) (w 0x2fc4617829d8302 0x20ac5c187d103f2 0x1fe402888210186 0xa72028c1710f76)) (q (w 0x1440b887bb1882 0x216c2ea8ad08187 0x28ac584882f1596 0x30c41588550aa2) (w 0x1442ff84eb07aa 0x6ec46985768187 0x13ac02880c31042 0x202a028c1710f76))) (q (q (w 0x2eba061c1cb01ba 0x143c20f86250516 0x14441d841bb8716 0x265c23b88bb011e) (w 0x31840f784e317b6 0x2744a041ef82de 0x201a0fcc7d1027e 0x88c40342a5877e)) (q (w 0xade18b88068447 0x201a163c31b100d 0xc64403422d845a 0xbae19f880685ab) (w 0x201a18bc3a7100d 0xc7440343198766 0xc5618a88068637 0x201a079c0f3100d)))) (q (q (q (w 0x3a440340eb81d6 0x3c6078880681d3 0x201a18ec34d100d 0x89c403433f86a6) (w 0xcee19d8806844f 0x201a19ec33d100d 0xebc403434d875a 0x8a61148806869f)) (q (w 0x201a117c22f100d 0xc241b342318462 0xd86184836086a7 0x201a119c3090465) (w 0xf0440343678786 0xe9e45e88068713 0x201a1d6c8d7100d 0x24cc40343af921e))) (q (q (w 0x9601288068767 0x201a14dc29b100d 0x23fc40343b7926a 0xefe4cc88068777) (w 0x201a1e0c9dd100d 0x1cc40343c38ef6 0x1086443880680e7 0x201a218c8cf100d)) (q (w 0xb144034135826a 0x11f63688806858b 0x201a1d1c3a3100d 0x285c40344ef8e3a) (w 0x16064bb88068aef 0x201a2d3ca65100d 0x262440345a99426 0x171e45788068b5b)))))))) (q (q (q (q (q (q (q (w 0x201a2e7caa9100d 0x2b7c40345dd8d8a 0x17c65b788068bbf 0x201a30ccbcf100d) (w 0x242c403461d9402 0x18d657188068c53 0x201a31fcb99100d 0x2fa4403467d9746)) (q (w 0x1a6e61688068d13 0x201a1abc357100d 0x2fbc40346ad982e 0x5d618481748d73) (w 0x201a29fc53f100d 0x304440346bd98ba 0x1b1666188068d7f 0x31d2368c991100d))) (q (q (w 0x2e2440346d58612 0xc2618487268def 0x201a21fc43f100d 0x26fc40346e38dc6) (w 0x10ce21988068e3b 0x201a09fc13f100d 0x348c40343ed87da 0x118e23188068e43)) (q (w 0x201a239c473100d 0x196441741f983f2 0x286423247279062 0x1ca610184dd1142) (w 0x1c12395c2ef0289 0x1b6c08c83dd07c6 0xc4a003c0070d66 0x31bc59243dd841a)))) (q (q (q (w 0x21921f1c2fb0656 0x37c61d46db87be 0x24241ef83e28e5b 0x12da1f1c211041a) (w 0x165225bc52909f6 0x14a425b854f093a 0xf4c20e449d89f6 0xd361a6831a896f)) (q (w 0x8d22cac4fd1a31 0x10341d942358706 0x80c2ef440d88e6 0x24845028c4888e7) (w 0xf3c5a18701184a 0x271c64c8c55139e 0x5ea398c4fd03a6 0xbd45c54733957a))) (q (q (w 0x14c429b83a48e6f 0x1fa431f88208a63 0x239a31fc3e707aa 0x1cf620787d107ae) (w 0x3c2998d050051 0x79449783c112b2 0x20a40e489ee8053 0x215c2a3873d0052)) (q (w 0x26ac3f484dd0bfe 0x25fa014c63f1276 0x1c4a0e4c4dd03ca 0x1374300475f83d6) (w 0x215c29188828ecb 0x21d23bdc8751356 0x1dee1ca877b0a56 0x16343bd81c90fa1))))) (q (q (q (q (w 0x1e461ea84eb0332 0x20ba3cec1e509ad 0x1d5c27b888f0baa 0x42c3fc85ff13fe) (w 0x1ea641485510e7e 0x8fc41785ed0ead 0x154439f810b13fe 0x20ca3abc7a91052)) (q (w 0x2fcc27b47a982e2 0x30d423b47b393fe 0x2874316839f08f2 0xdf414a863d0c8e) (w 0x147457e86870c06 0x151c2b0855b0b4a 0xf2441081f10f66 0x42c2f68af917ca))) (q (q (w 0x19bc26e8aad0fd2 0x2b4a2d2c1711066 0x20bc680823f15ee 0x20a42d2825d0216) (w 0x16963ab882b0e7e 0x135c4cb8b3108ed 0x2acc0f882f50fa2 0x1ecc31f88210a8e)) (q (w 0x1fa40858af917ca 0x20a40b88833155a 0x20ac26e85ff0e7e 0x334c2d144d78eae) (w 0x32a401445a38e6e 0x2f142a382bc8c7b 0x20840f882f50b46 0x20ac26b882f0c7a)))) (q (q (q (w 0x2ab43f4810b0eae 0x1cfc41481711066 0x227215ec5a50ff2 0x244441a44d791da) (w 0x1fe411f86570b47 0x2ecc44e835d1042 0xd7641884d71062 0x135e19386511405)) (q (w 0x113c3dd8b9b0159 0x20a441787270b1a 0x18f6332882e889f 0x2ed44164737889e) (w 0x19a407f88288eaf 0x2054564836f0d66 0x2a23dac705064a 0x139c55281431956))) (q (q (w 0x178c20b84ff088a 0x183426f82628f6f 0x15a423484371252 0x1cec35987b71052) (w 0x1c1c3c387050e8a 0x2c34208836b0f6a 0x220402284170b56 0x4ba3dec5e31502)) (q (w 0x20d43f48573125e 0x332425b882b025f 0x32d4123873f1972 0x1ed43de801106de) (w 0x10441b587010dea 0x110c54080450cd6 0x178c58684171102 0x68c09742478b56)))))) (q (q (q (q (q (w 0x11a425284a916fa 0x13fc65c85691056 0x19ac0088cb50e7e 0x178c44084430b56) (w 0x97c2348c5a825f 0x279c3db8ac90ad2 0x1cec3a2812f0d66 0x2a0402287050e0e)) (q (w 0x16ac58684171102 0x4be2f18247083a 0x340c07d81051029 0x20a2097c247025e) (w 0x20d427681a38cc2 0xdc41b680fb0caa 0xd961b284f886d7 0xd9435184a50891))) (q (q (w 0x11408581031052 0x1d1407c84431502 0x91c097836b0e0a 0x178c58684171102) (w 0x26ac08243658b56 0x2ddc2dc84850c1a 0xd9440a8ac904be 0x4bc1b587070f0e)) (q (w 0x16ac5868247083a 0x105c4408a81008a 0xa3c24c41058bc6 0x156411b8b08825f) (w 0x91e20788c11902 0x33b44338b971055 0xf2412387bb0206 0x1af427787e9106a)))) (q (q (q (w 0x16d417a86bf0cfa 0x1cdc35787e8848f 0x1694010882b0eca 0x263441685e900a2) (w 0x2bec41440518b6a 0x187c35286610a8e 0x197c417823f13a2 0x20b402888350746)) (q (w 0x4d2028c5b5131a 0x1fe402887bb03a2 0x1462da898d048e 0x89c007845307dd) (w 0xbd42ff8277026b 0x91e0e8808107da 0x1fa42a3885904c5 0x1b4229887f09f2))) (q (q (w 0x3bc40a81d10256 0x160212fcccf1062 0x31458c43658242 0x83c517819d13a2) (w 0x1f4407c8c0f10be 0x23040fa8151037a 0x3c00885df00ee 0x15dc29a87e906ca)) (q (w 0x178c3fc823f04be 0x103c41682470b56 0x13ac077881503a2 0x25a062cccf1062) (w 0x7fc18c82a3087e 0x10f437b803303ea 0xce11885df00ee 0x2c6a04bc1ff1921))))) (q (q (q (q (w 0x8341cc8267051e 0xe4c018882a833b 0x1a140148ce516c6 0xada014cafd0cde) (w 0x180c0148821063a 0x26aa123c2290b4e 0x181c30288570abe 0x18fc30185a7105a)) (q (w 0x87212fc7910fd2 0x178c08287710c46 0x1bc4564105837e 0x8a418d813f08a6) (w 0xdf41ca8105105a 0x1e443f481bf07e2 0x19ac0148cb91056 0xaf434a831f04ba))) (q (q (w 0xe7415e825f07aa 0x18f4676882b037e 0x303a082c7e9057a 0x1fe4332882f047e) (w 0xaf43f48103020a 0x8d408381a0820b 0x188c1128b4919ea 0x215c4d584a51056)) (q (w 0x4e42f38a790f22 0x6861ea82bd09d6 0x87615e87f90c7a 0x1cf415e81c91055) (w 0x8741ea825d0df6 0x6fc26881048393 0x7260e481058fd2 0x2cec20d837d048d)))) (q (q (q (w 0x20ac3fc822503b2 0xaf409c87910342 0xa20d0c1c907aa 0xe4c1c7896b0c0a) (w 0x215c20d8bb90a96 0x20b411281d91356 0x1e440d0821d1056 0x4e41ea81c9020a)) (q (w 0x2af43a64029857a 0x41606f813b1242 0x20ac40a87e71041 0x6861ec83e51066) (w 0x72622185d50901 0xcaa10ec23f09ad 0x29ba088c23d0222 0x89623884750a86))) (q (q (w 0x10e430885f30b7d 0x26c2608018847b 0xe3420d401985ba 0x91e243860a8137) (w 0x97e1c786870c4a 0x229a151c23f1221 0xb9c215431b82fa 0x10b465e897a85cf)) (q (w 0xd961ea8c8a8657 0xb521b5c3551779 0x91a1b6c3671162 0x9ec5948b390426) (w 0x228c1788bb4848f 0x9ee2d585e30b6e 0x1a120f8c1f10da1 0x148463942f18c9a))))))) (q (q (q (q (q (q (w 0x2474684836286e3 0x37c2a8810b15f6 0xe762ea890486c7 0x1652168c2d1083d) (w 0x223a1d1c4fd0aba 0x15440b943f18aa2 0x10b62a6841a82e7 0x1cbc279810b07d1)) (q (w 0xfa647c8b7b09ca 0x6ec06b85931681 0x176c68682fb1232 0x16a40458098887f) (w 0x229c25f82dc88d3 0xb7c1e682a90e12 0x246c20d8abd0aaa 0xf360e386f10376))) (q (q (w 0x147c14780c70635 0x7645ee841f0a4a 0x19bc1c788750c4a 0x11d62a585548637) (w 0x26a240c5591429 0x114564409b87a6 0x12a61bf8c6c8933 0x12de04580f3032d)) (q (w 0x15a2145c28b1205 0x1a7c37e86490e82 0xa9c5a640fb81f6 0x10443844bf9466) (w 0xd9c34940419212 0x134629b88b88983 0x1e5a26bc3451061 0x30241be84ed95b6)))) (q (q (q (w 0x288a210c68f0842 0x21c448c8797055e 0x14456d8143036a 0x13fc085853b18c2) (w 0x108413184d71052 0x1eec101856c836b 0xd720dac1b5106a 0x113c2c68b9b015a)) (q (w 0x1eea056c7bb1052 0x20a056c0ad1926 0x1104006845f0bfe 0x11344fe87590ae2) (w 0x4da1aecc95098a 0x1540a0400b8016 0x1ae42fc8adb08ca 0x117c2de8464826f))) (q (q (w 0xd7400681370106 0x6cc0fe800b0ae2 0x26043ac860101f2 0x325422684c510ee) (w 0x2b409c831f0c2a 0x2c26283aa8017 0xdf427685b48107 0x20c64a85370d26)) (q (w 0x2e056800b168e 0x2b40da81711051 0x1fe2005c4d70016 0xf445a8408386b2) (w 0x2ec5e588710de6 0xae2002c2fb000a 0x2ba406b882f0796 0x2b609c81750216))))) (q (q (q (q (w 0x5b204dc1b90135 0x3a05dcc7b0d66 0x2f541d9862908d6 0x1c7209bc33b179a) (w 0x4de09b8bd301e6 0x128431085610959 0x6d631a87f882eb 0x325a1aec3d513d9)) (q (w 0x230a1d5c3e519fa 0x1474471435986b2 0x12e4027889a87a3 0xd243fc404f83be) (w 0xf9603081488693 0x57a210ca970175 0x11bc21682351466 0x76c1b484750e92))) (q (q (w 0x9dc3fc415f8cde 0x9de239882a846b 0x74410185cf001d 0x9de13b88291056) (w 0x1f7a114c2290ff1 0x10b63e487cd10b2 0x20ac0e8820313c1 0x20d213bc82904ee)) (q (w 0x14d2227c7e910c2 0x1b4330844f0aee 0x113e13b882903a2 0x5fa235c0e9058d) (w 0x20ba227c829089e 0x20a40788033018a 0x20a40958121001e 0x1192019c8290cca)))) (q (q (q (w 0x13e42f985470926 0x15dc4178453018a 0x6f443f88931562 0x19941d681d102a2) (w 0x113c13b88290066 0x2c2411f863c8067 0x1fa440a855907ce 0x20d43fc81e90cd2)) (q (w 0x3140e88432818b 0xcc41982771052 0x4d2019c8290cc2 0x2042ff83590c32) (w 0xcc41481d107da 0x31607482d48067 0x258c2d486d90c39 0x48e0918c14826b))) (q (q (w 0x165a13bc1d105a9 0x20ac42a8d271562 0x1bbc41543598cf6 0xfb61ac8830875b) (w 0x162a219c0ef1061 0x13ac6488225844a 0x80c1da85b50066 0x7440f88b8f0646)) (q (w 0x151c1f6444f84ee 0xfdc04b87250cae 0xed401984eb1262 0x9dc2da88330632) (w 0xe7c0e888ab089e 0x1eaa04bc277062e 0x2ac43f687d5036e 0x74403e8154836f)))))) (q (q (q (q (q (w 0xfd44b941ff83fe 0xc640e881e91262 0x2aac1ac431784ee 0xed418b81ff1056) (w 0xcc2758097089e 0x7fe13b85b51066 0x210c3ed8cff10a1 0x20cc1da837d03fe)) (q (w 0x25c22782770b6a 0x60c4184097868a 0x9de10182b483ff 0x7c41918b8f0449) (w 0x22c427581d10d2a 0x9dc40a800b0406 0x20d20e8c0970066 0x74610181d11922))) (q (q (w 0x20d20f8cccf0865 0x1fa40f48c9102e6 0x215402888330a5e 0x20c4459882b102a) (w 0x13ac2078ccf03e2 0xce0e880970066 0x2532035c06b0ff1 0x9cc3fc40978a72)) (q (w 0x8dc47087f882e7 0x7c608989fe83a3 0x107c1e782d30e0d 0x89662a8b0f0836) (w 0x6c40d6809d17e9 0x9ce25580aa8363 0x1934431827799ca 0x30c1548776856b)))) (q (q (q (w 0x50c20f80370836 0xc5e06e838d0292 0x1041acc01b195d 0x1e821f6c871073f) (w 0x20aa1fac1cf0372 0x1e82219c7bb03b2 0x1f2400781cf00e2 0x3c038879e889f)) (q (w 0x47c22781b90386 0x6cc0a786d702aa 0x19c1fa87d0889f 0x113c2bb80f502a6) (w 0x278a07ac33d0366 0xb821fac33d0366 0xcf407a83f50aee 0x22c419e82e081eb))) (q (q (w 0x70c3f442e181ea 0x6cc0a741c38f4e 0x3d4458833d07eb 0x236c03881c2889f) (w 0x6cc0aa82e1089e 0x3d619e80f51162 0x3c2ee8a25127d 0x6cc0928129023e)) (q (w 0x20aa08fc0f5067a 0x74c45940f581ea 0xcf408f80f507ea 0x6fc08fc7bb01eb) (w 0x9c5e441298fd2 0x3c3d384cd0116 0x3d40d987bb03aa 0x99a013c12d0262))))) (q (q (q (q (w 0x8dc2f38857082a 0xb0419b87f90a8e 0x2f0c01381b3117e 0xedc41983b30416) (w 0xd441d382d5058e 0x4a441a8667105e 0x4c409f40278cc6 0x62426c8c7882ab)) (q (w 0x12462c81a908ee 0x62604e8351066a 0xadc45b84cd03f1 0xcdc5e18405054a) (w 0x1eec0ea87a70312 0xd440138155027e 0x4a40b780f50366 0x940d2818e804f))) (q (q (w 0x3d421940258116 0x19744214027804e 0x62632e87c482ab 0x3d4013815503b2) (w 0x22c1e180b282ab 0x133409b80f3077e 0x102404f835117a6 0x3c07980248117)) (q (w 0x22c09681310766 0x1fcc0df87c4804b 0x6cc0aa8025113a 0x1f12012c0f5004e) (w 0x22e01380f5113a 0x22c0ea889d0f59 0x1e9a012c027004a 0x9c07a818903aa)))) (q (q (q (w 0x21b40478c788167 0x25145e189950772 0x11da079c4e3013a 0x9641a88511011e) (w 0x199c19b8c59026e 0x3a096c0f309c6 0x2f0c1d9822d0c52 0x1fcc079812d0812)) (q (w 0x2cc04581bf0cba 0x6cc0138155004a 0x9e0e587d0804b 0x9607a87bb004a) (w 0x9e07a80270f75 0x9a045c1ef0f4d 0x2d7c0ca40b38862 0xbcc4a28099034e))) (q (q (w 0x10245e183b3011a 0x1444143408d89c6 0x21b44a2898b011e 0x3c5e981b1013a) (w 0x23604684e3096e 0x27c1f0808f10d9 0x3ac0c9408f8316 0x11da046c08d02c6)) (q (w 0x23a04cc13118b2 0x138c15283b31786 0x6bc19781aa811f 0x264011800e813b) (w 0x2745e1816302ca 0x151c23b80a1128a 0x19bc343841310ae 0x14cc29c8833106a))))))))) (q (q (q (q (q (q (q (q (w 0x138c047808d0a3a 0x6cc01280270166 0x47c0ea87a70cc6 0x4a408f81d91056) (w 0x13742f988ca8047 0x20cc2a98814804b 0x2362828554804f 0x2832047c5ff0ff1)) (q (w 0x1004173409983da 0x27e1c786c4813b 0x902059c2ad097d 0x19bc5ee40eb871e) (w 0x3d60f0840c81e7 0x201208fc44502e9 0xa3c04241298422 0x4c62d582d6825b))) (q (q (w 0x1fe209bc35f0ff1 0xbb43fc41558bfa 0x5d611187f882cb 0x1fe20c4c2f50ff1) (w 0x17bc3fc418b8bea 0x6961a087f8831f 0x1fe20d4c31d0ff1 0xb8c3fc41ab85ee)) (q (w 0x1ee03d87f8835f 0x1fe203fc07f0ff1 0x1d43fc40818102 0x1be03787f880eb) (w 0x1fe20d8c2270ff1 0xcec3fc41c3868e 0x7e612687f883df 0x1fe2111c24f0ff1)))) (q (q (q (w 0xcfc3fc422784a2 0x93613787f88483 0x1fe2127c2750ff1 0x97412b425184e2) (w 0x8ce12e823284af 0xd8212cc25d06a5 0xa343d2425d84ba 0x274a137c41d0836)) (q (w 0xa8411942718a3e 0x331a13ac5c50b7e 0x14a45b24205840a 0x19b2060c0c10c2e) (w 0x16da09bc13702aa 0xc4418986510d02 0xa3e0fc83a882ab 0xa861be86031635))) (q (q (w 0xa960ea8cfb189d 0xc3438b865316c1 0xb5606780788583 0x1c4205dcc250175) (w 0x1c2c65b82dd0a4a 0x35c66c89210d6e 0xe3c0468c4b01be 0x2cec15484fd03b2)) (q (w 0xb5e5198a52811b 0xcb418082b30569 0x141419042b58652 0xcb2170c59d093e) (w 0x129c1f442e397ce 0x29ac48e8d1b163a 0x15444748ce10a26 0xad2173caad0cde))))) (q (q (q (q (w 0x19bc1ea8ce516ba 0x7c611b81f0856b 0x37c0a280150621 0x9f626e827c828b) (w 0x3741c687b9062d 0x6a421542ed8396 0x5940d7828685e7 0x204047846485eb)) (q (w 0xc5e043814085ef 0xc7641485750fd1 0x42c38d85d31231 0xaf441a43218c9e) (w 0x2bb44de8152865f 0xcd41dc800e866b 0xcfe035800e8677 0x2ca4187801b043d))) (q (q (w 0x1bac37e838705fa 0x190c4be808e8683 0x2fac36743478c8e 0x2b1c119435387ce) (w 0x10e42f988f486bf 0xe9e0868c2086c3 0x8fc13c85471611 0x8dc165824e8767)) (q (w 0x3c40d88314876f 0x8d45fc817281e3 0xb1e11482c6877f 0x23da160c2130581) (w 0x17a448643c387aa 0x7c00e88a287c3 0x1e5c1c38128803f 0xe1c63643f59146)))) (q (q (q (w 0x13d425284f28803 0x10364a3826a880b 0xb4c0728b951655 0x104e243848881cb) (w 0x10561ec86231355 0x22042518b531999 0x19bc2d5896b0d3e 0x13f42a885628867)) (q (w 0x9a402c8a54888b 0x344406c8b35121a 0x2b5c2d88397070a 0xbec6338c270426) (w 0x20bc611881484d3 0xfde0ba83f6872f 0x12414381750469 0x8fc496444f8446))) (q (q (w 0x11d616c8af088e7 0x208400587e71029 0x8740e484728017 0x8a43c141c987ce) (w 0x59432344738316 0x337a0b2c18b0c26 0x113c12641fd83fa 0x124e1f38aee889f)) (q (w 0x214c426881d0fea 0x12b64c084768957 0x26044c2809708ed 0x11c40a40978406) (w 0x114622889fc896f 0xada25fc075001d 0xe260f7838902ea 0x40e1e9810304dd)))))) (q (q (q (q (q (w 0x1ee0d5807b0469 0x131610f86ed0f01 0x1672266c4db08ed 0x263428e837d157e) (w 0x13660c586a90c1e 0x8d2271c5070a11 0xd340d7844f097e 0x11ac0c588b10d12)) (q (w 0x165a25fc2290482 0xb860de83d705c2 0x2e541b58b2f0571 0xe3c0dd841b0796) (w 0x6fc08142b99286 0x97e262825e8207 0xc52050c0a108ed 0x25e40a14315827e))) (q (q (w 0x131626e895886d7 0xae2276c6631029 0x122407542b981ae 0x87c10240eb8802) (w 0xb7c5c384890dda 0x97c59442058376 0x37c10281610ce6 0x1c2c16e836901d6)) (q (w 0x1a6420d82a90682 0x5861c781d90376 0x2040e188f30669 0x258c1d8420583ee) (w 0x1e9c3e887e909c2 0x6cc0ed81d3038e 0x204416898d09b2 0x89c478421f9066)))) (q (q (q (w 0x102c0ef814b066e 0x1a9a12fc1c3024a 0xfb444c8b6506ea 0x26ec3cb89030036) (w 0x32419c815c8553 0xbec54a86b30b0e 0x2b1454240c98dca 0x1e1c064830b0eae)) (q (w 0xdfc5d88b0f0e02 0x26ec2d585af0552 0xbec5e3896d0b06 0x319c63b8b948193) (w 0x3241c689c71026 0x205417d896d178e 0x20ac417821f0cc6 0x74c17040c98272))) (q (q (w 0x33120aec8210fa2 0x155416f841b0b66 0x1bc455e81bb1236 0x20ac3f483ad038e) (w 0x1644521421f871e 0x18145d642a98376 0xaa445381870a4a 0x22641e58339080a)) (q (w 0x6c1f683590182 0x250c1bc858312da 0x66412f881505f6 0xe3c0ae816f043e) (w 0x20bc09c80810192 0x198442a88211052 0x2d403240c19056 0x51c05680d70716))))) (q (q (q (q (w 0x42c4b684670532 0x764414882f09da 0x584098808c815b 0x2360ec891b0376) (w 0xde44b68299087d 0x2b4419808d0216 0x20ac06087bb03b2 0x20a4417869510aa)) (q (w 0x13b2046c6611042 0x137446687e91376 0x198441080ad9052 0x31843d740c1811a) (w 0x40c25787e90fa2 0x159a064c663102a 0x192c33884f3080a 0x33642c987730a2a))) (q (q (w 0x25b40a283cb01ae 0x2ba42a983790b06 0x20cc276810b05f6 0x1a5406087bb0192) (w 0x19844108829105e 0x1eea060c08d0b1a 0x234060873f015a 0x1e0a046c8210cc2)) (q (w 0x198c40a89030416 0xf32056c98d06fa 0xe3c41587e9075a 0x1eec040825e8183) (w 0x32634a881502c2 0xbec0c382a90cf1 0x5861bc89430036 0x6c0b081d90571)))) (q (q (q (w 0x664064894306f2 0x20cc0ae816f0182 0x20a442a882b015a 0x2fc2060c82d1042) (w 0x32635488cb0c62 0x1eec23b899715b5 0xde43f48ae70ea6 0x250c10584971376)) (q (w 0x20cc331881509ba 0x30426e81650192 0x2342f085e3105a 0x1984410882f1052) (w 0x5cc11183be811b 0x30604082410d12 0x27dc27380a91609 0x4c40858467196a))) (q (q (w 0x3260e98c9e8153 0x77c0d888d90295 0x90404088b10182 0x57441940c18fd2) (w 0x143c2428a4482bb 0xfba0c3ca850eae 0x204120817300a6 0x61c10583bf0012)) (q (w 0x136441685ab0aae 0x74c064815d0cf6 0x20bc3c480c10fa2 0x23c12080811052) (w 0x20ac4108815011a 0x572060c66110aa 0x178c416853f097e 0x23441588550182))))))) (q (q (q (q (q (q (w 0xefa060c661105e 0x2ed2029c17300a6 0x82c114882d0bc6 0x276c17b843500a6) (w 0x23c41780c109ba 0x198c04682410102 0x2a9c11b82508183 0x5bc1a689f705ea)) (q (w 0x34c02a893d0026 0x8a40a1814702ba 0x42c27f808f0a7e 0x1672009c82103b2) (w 0x3484054852708f6 0x24f466d83390aae 0x50c0a385e30b56 0x764009882d0bb6))) (q (q (w 0x4e08584ff1042 0xf5c28d86031995 0x1874143816b0b82 0x1d4c203872508ee) (w 0x9c24b87e90af6 0x14fc11481651066 0x20a427f808f1042 0x11da013c82b09ba)) (q (w 0x265c218879d0a16 0x319405a40a98af6 0x51c1378065172a 0x35406d8a050bb6) (w 0x2a43e881cb186e 0x9c12281030fd2 0x42c009882b09ba 0x13fc0478821102a)))) (q (q (q (w 0x3043dd86631052 0x4e046882f0cc2 0xeb40e08abd0745 0x96a013c82b0fd2) (w 0x19611a824d00de 0x1be0c4808f013a 0x93c3f483ad03e1 0x23604080831156)) (q (w 0x20cc39285470485 0x1a5451f83bd0752 0x27657483c9081e 0x9c04e8c830fa1) (w 0x20a442a808d0f76 0x624047882b0cc2 0x23640a882f0026 0x20c10182850e51))) (q (q (w 0x1f4204ec08f0102 0x2ba455983c903fa 0x20a4319809d0f76 0x2c33086451066) (w 0x103c40a808d09ba 0x198c0098189011e 0xbcc1fb806e811b 0x1be07781a90312)) (q (w 0x11dc270857f040d 0x248c4af8645131e 0x24c41e386330e4a 0x16d401989a108fa) (w 0x6a40378319076a 0x4c046808f0312 0x10414684b48027 0xf4c3b482a70836))))) (q (q (q (q (w 0x1b2a037c94b038e 0x6c07183ed06aa 0x1610b8005011b 0x228a054c65f0025) (w 0xe9c1f940c184c2 0x252c1e9823910e2 0x1e8a06ac2fb0222 0x36e12e87cd0d8e)) (q (w 0x38e17d85b11a21 0x1c10882ab1145 0x2bbc63e823f021a 0x23ea003c2fb0222) (w 0x4432584e71a36 0x236c19c84f309ee 0x261c19d410381f2 0x15fc0b380f482cb))) (q (q (w 0x1f446308c28830f 0x23644fa800e8377 0xa5c11941f18fd2 0x81e17d861a83fb) (w 0x84634382950d05 0x1c0210fc3871459 0x138458842238e56 0x91613287a68487)) (q (w 0x97e1698393083d 0x2a2c41685f30159 0x5ac23b40ad8152 0x101c3a9837b092a) (w 0x2b4039804d0776 0x1e243f4882f1752 0x2154414882b09da 0x2341bc40738cc2)))) (q (q (q (w 0x2366428943040e 0x1e9c16c805f15e1 0x23640d6816303e2 0xaac23387bb03be) (w 0x9963f4823f0022 0x1b62072c0e519ad 0x1e9c165807d09c2 0x1eec4ef841d03be)) (q (w 0x99423383c9080e 0x97c07286b30556 0x1fa44b6823f154e 0x1332132c0a90f12) (w 0x2c2038c46900e2 0x3c20381a700ce 0x3d40c3807103e2 0x1eec2d484631162))) (q (q (w 0x6cc0ed81d90f4e 0x5740b7808d04ca 0x2a9c20780731066 0x1e243f4882f047e) (w 0x20a4054882b09da 0x912033c66110aa 0xd1c1be834f1546 0x2b429f882d092a)) (q (w 0x134c41580a90c2a 0x147c2d9874880e3 0x97c518888901ca 0x1f409a4073847e) (w 0x23403981db0f4e 0x20cc0ae837303be 0x1eec23c84d300e2 0x15fc2c28afb08ee)))))) (q (q (q (q (q (w 0x2a9c3f480670a8e 0x2154276823f0f12 0x103c41786611052 0x19e32f882b0152) (w 0x20ba038c66110a9 0x24e40d140738cbe 0xf243a8408d847e 0x42c611832d0c3e)) (q (w 0x19844148ae70f76 0x19c11f808d0fd2 0x19e03984ed0152 0x2a403385e700e5) (w 0x1ce048823280cf 0xa1a046c69504c5 0x38c0b5820b1742 0x15fc3e88725035a))) (q (q (w 0x323c0f4847716b2 0x44c5c885f30fd2 0x31f41e4882d01f2 0x20840198aef1516) (w 0x2a411f85e700ce 0x308c2018a668123 0x1eec085802715f6 0x1984414896d0122)) (q (w 0x179c3318815047e 0x2a40338821105e 0x211c04840278cbe 0xcc04682fb1052) (w 0x23603380a91042 0x42c57d82e3072d 0x2343dd86611052 0x20bc2f38815047e)))) (q (q (q (w 0x9c41080470152 0x1c4013c65f00ce 0x24417d884680e3 0x20a439f87bb0066) (w 0x19c41080270cc2 0x208441784b70152 0x9e32f807100ce 0x2462033c12d0d09)) (q (w 0x404082407185de 0x7040a4814701ae 0x2461038006811b 0x2a64518c030f2d) (w 0x2b6063815f05ad 0x78426d80a1016d 0x20c0f4832a8143 0x28426784768163))) (q (q (w 0x10a2050c1ab09b6 0xc4205bc1f50106 0x46a072c30f180a 0x78405040f5810e) (w 0x40615680aa8143 0x1ca082c65b1061 0x306c23b40738126 0x10e403984968127)) (q (w 0x44e1cc83dc80e7 0x46e0f183ff085d 0x1c02096c1a51225 0x1d5209ac3870732) (w 0x5762b58a77074a 0x1d2a0b5c531091d 0x36617d80d901c2 0xd8424b807706bd))))) (q (q (q (q (w 0x113417b40778be6 0xd2c40a40e1898e 0x68e1c68ace830f 0x2fea0d2c43b1061) (w 0x164a0d3c10b05f6 0xbe421441ab8d4e 0x28e20480a28383 0x19bc43a8b130d09)) (q (w 0x7c602e86b283c3 0x1acc3808b4317fd 0x2d0a02ec05d1242 0x17205ac41b016a) (w 0x4a4186405780ae 0x17617d810f163a 0x592087c40905d1 0xfec5c280a5019a))) (q (q (w 0xc42052c1250686 0x165a066c30d1412 0x147c10f41658592 0x51419c88fa848b) (w 0x2a9417d810b123a 0x13da131c55109fa 0x61c3dd42658276 0x4160828828830f)) (q (w 0x13f41f886d313fd 0x2c41942978aa2 0x9444b1825a854f 0xaa6142846484b7) (w 0x34ac0828ca90349 0x13f441541a59062 0x6960d28814855b 0x1de215cc6c31029)))) (q (q (q (w 0x2c41542c981e6 0x20c432e81a48017 0x20c409b87ba834b 0x8fc2d14137834a) (w 0x196441781a5030e 0x4dc41086571062 0x116209bc831068a 0x2cfa025c45d0096)) (q (w 0x1c20c3c13706c6 0xc3a038c7011682 0xbbc37041a597b2 0xddc2a5887102b6) (w 0x33b433b8b1d07be 0x35c06e89030036 0x130a0adc2fb061e 0x87c52187011442))) (q (q (w 0x22c3f442df85f6 0x1004111408b8fa2 0x175c24c85d88447 0xb8e178830e85c3) (w 0x1e442b82731355 0x121c3b1878485d3 0x20d2123cb39048e 0xbce09b82f1804e)) (q (w 0x2c6a188c027103d 0x326a18cc3990c0e 0xba2183c78d060e 0x2102067c0cf0802) (w 0x87a19ac5130cce 0x1fda10fcb391626 0x9c413433b804e 0xd1e01388448683)))))))) (q (q (q (q (q (q (w 0x279c4648b2716e5 0xd361c3815a8697 0x1f421aac2fb1645 0x2c52096c815025a) (w 0x6921afc0b307b2 0xf544a780411842 0x35c06f82fb12d2 0xd8e5ed8476834b)) (q (w 0xda617d85831755 0x32e1cc80cb05c5 0xa463cb82911145 0xa2e1c5828b1291) (w 0xf7c594839f0651 0xe7c48142e385f6 0xf544b3851706f2 0x187c3c74373871e))) (q (q (w 0x19bc2bc8ad086eb 0xabc4d54377826e 0x4dc51983e10566 0xf3c209437b8cde) (w 0xbf41c2830e870f 0x50c01b814885fb 0xe66153882a872f 0x2821cfc0271095)) (q (w 0x314c41740a180fe 0x208400188148747 0xe9e0ea808a874b 0xea609b80270749) (w 0x18f441786d51051 0x31840fd43ad9066 0x29343e8882b0f4e 0x2a820fdc3db1336)))) (q (q (q (w 0x4dc08589190182 0x3f414c88fc8183 0x73417e8291020e 0x4dc28080dd0e46) (w 0x2a4072834a81fb 0x2a607e82fb0f2e 0x2a41aa830b02b5 0x163c13d82170436)) (q (w 0xbec15885e30b56 0x3f43e840a9826e 0x3961d682fb0562 0x46c2178a370965) (w 0xef44c687ef03c6 0x2084054808f0312 0x1d6c01385c901ca 0x9c41a8137075a))) (q (q (w 0xe92054c3a9026e 0x2a4013883502e2 0x4f441a40a9826e 0xea409b80270bce) (w 0xda2054c3ad0152 0x259c145841b06fe 0x140414c883507aa 0x39609b802703b2)) (q (w 0x5fa05acbb10169 0x3961d680a901ca 0x1e9c02a8ca50169 0x110c04780a108ca) (w 0x12f428184e5120a 0x29d4552859b02ca 0xd7c4148551088a 0x1fa417687d103b2))))) (q (q (q (q (w 0x3f609b85010a92 0x139455a85cb1209 0x20a42a88a7502ca 0x76428082ed01fa) (w 0x4dc07283ad0152 0x1082072c13705e2 0x3f609b85e7188e 0x84c41685f30f05)) (q (w 0x14040ec80fd0416 0x4dc07280a9075a 0x68464540a985e6 0x3962f386230476) (w 0x1ad402b80f50281 0x194417f8b4305ae 0xbf43cd841b0c9a 0x12bc061881312ba))) (q (q (w 0x15e06e838d0396 0x3ec351864919cd 0x2542061c3d519ca 0x1acc54a882b18c2) (w 0x279c020837d1762 0xf540d2879712d2 0x112207ac39905f6 0x1d141708a1f0c42)) (q (w 0x3ee37e86f30e0a 0x131207ec1bf074d 0xdf4452411b83ca 0x20b408d87e9126e) (w 0x15c4158c610fa2 0x24a209ec39909d6 0x11dc23c84370c1a 0x20ac630856b0b3e)))) (q (q (q (w 0x3ec39d87870002 0x12a45b587050e0e 0x16ac09b839909d6 0x2ed454685b68003) (w 0x16ac5d8830b0e76 0xfac08d87e881f7 0x3ec49b882b18c2 0x3d409e800101be)) (q (w 0x2a41cc84eb00ae 0x1d0c3ba4001875a 0x175c25285690aca 0x1a8c58386490cea) (w 0x188c05983d90d3e 0x2a41cc84eb0002 0x3fc0f84001875a 0x13fc0a18149072e))) (q (q (w 0x1acc0848bba80af 0x2d402b80df01ae 0x292c176808b01fa 0x20ac1cc882909fe) (w 0xe3407e40b5826e 0x2cc1ec8419083a 0x44158399016a 0x5fa000c3ad0152)) (q (w 0x2a41cc838d0f2e 0x6bc61540b381ba 0x2cc3e8815d016b 0x42f080a91056) (w 0x1f4405a8b6c8167 0x20ac41688290d76 0x4dc00085e30166 0x61d680a90732)))))) (q (q (q (q (q (w 0x302c328805b062d 0x3741c681cb1026 0x1f4202dc1370bce 0x31840fd87e90236) (w 0x4dc072805b1056 0x292c04540b38732 0x1072045c82b1052 0xb640a0826b133a)) (q (w 0x16c045806303aa 0xa8c059881501ca 0x22e09b83990bce 0x1cfc41480fd0175) (w 0x39402d808b01ae 0x4dc059882b0732 0x103c335800104b2 0x4dc1d680a90732))) (q (q (w 0x282c007400185e6 0x6000883280b7 0x188c11d8b4d0d39 0xbe404c805a8117) (w 0x5fc414405b83da 0x20bc33288288153 0x2d620082d48167 0x140426f826514e9)) (q (w 0x9141f440bb8aa2 0x346c05a80bb11f2 0x15442898a6b10ae 0x19bc059803b030e) (w 0xc6c09b85010002 0x2ce09b85010002 0xbca072c0270fbd 0x10403840b38166)))) (q (q (q (w 0x138402d40719442 0x264270825a80b7 0x1fa43d3818900fe 0x6cc0eb808f1042) (w 0x1c04451836b0416 0x218418f85c906aa 0xd3467e82fb0562 0x4dc17881370a02)) (q (w 0x1fe05980010152 0xbcc09b85010635 0x21d203fc00100fe 0x248423781350a3e) (w 0x98c05a80df1946 0xec55288571a36 0x2cb428985510636 0x4dc280866f088a))) (q (q (w 0x26609b82f10077 0x166a07ac5251981 0x1fa07dc54f0b66 0x1fe00080b30132) (w 0x208404cc7650fd1 0x1fc414882b0167 0x46e19a881881fb 0x20840238bbf0e25)) (q (w 0x33c62185470236 0x4dc1788137167e 0x4dc27582bc8237 0x20ac0968820826b) (w 0xb6c05781dc825b 0x1b0438786e70112 0x127c296876b0ede 0x1c4342821f090e))))) (q (q (q (q (w 0x192c27b8515034e 0x291c02281470a0e 0x1be401c803f05be 0x42c09a8919055e) (w 0x35c09682fb15d2 0x408d80df01ba 0x4dc07e84ff00fe 0xf7c0a281aa8073)) (q (w 0x42c1908ad519fa 0x4dc27f82fb15d2 0x12dc410403f8cde 0x1ba43028a3880e3) (w 0x4dc038882a8113 0x3f401c82f3007e 0x191201cc07f0002 0x1d6c038403f8312))) (q (q (w 0xe403f81371056 0x112a01cc13705e2 0x139452084f10212 0xe8a057c46d0ab6) (w 0x35e01c82f31952 0x140c15280a10f4d 0x1f443f481e10ec6 0x2c6c243811f135a)) (q (w 0x4dc27f838f10ea 0x158c3bb40a181ba 0x229c09b84ff0ab6 0x32c18984890436) (w 0x121c08f84150952 0x13fc1c788751636 0x35c17980a1026e 0x1fe000803900fe)))) (q (q (w 0x28609b80290151 0xbc4000803900fe 0x2644144039826e 0xf8a03fc0a11042) (w 0x204cc22304c2 0x284038407f80fe 0x403f875b026e 0x31bc04c88a280ff)) (w 0x26617d872d19fa 0x18e52e80630119 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,83571205644313),(1,1144053406526529657),(2,16949705630576475990890531720144289813),(3,2109625640421801014704750918361112),(5,16979329088),(9,140203168571432),(11,97927455969281793736343561),(12,1863716624540600491071390044178322314247068182133382103045),(15,37936842579973),(16,8412152194057900466201),(17,100609676443681),(18,139104194699489),(19,2089081),(20,4686036011200463429657),(21,544755279439118145865691381904),(22,8560320662487098900613),(23,1044960471164297352),(24,314474553005990655443782287404),(25,12953264180),(28,83566440808473),(29,38388006922706997456838681),(30,1048257536285724293920558600276517646350991364),(31,1071984268623224872),(32,34088551882759),(35,123708011634809),(37,8560325195777231667396),(38,139100704587828),(39,470467693448185180483509993616),(40,9334921762551475134516),(41,574473698805677192465142054952),(43,122408203739877803095654417),(45,869282149794201745),(46,2576098778687498228967131295588375),(49,132045178619909362844486414074570189561881),(50,574473698252265859756737200168),(51,309521885748597496509037510705),(52,127556637565063),(53,84121834545192),(55,30831187361287559513964575),(56,123703178821686),(57,584376917663376681137812709417),(58,84121834528808),(59,76775276079239883865366569),(60,19345137664825822487609374),(61,8560118002702890442792),(63,8301719450137418702873),(64,10268778536),(65,106115288473640),(66,4021840617514677665836),(67,468430992672219143),(68,4612235514763444789325),(69,4685941425714630090793),(71,1908776),(72,2535558723117643104875084035383320),(73,9335115464072481964189),(75,1013428126611644569),(76,314474552157224231078283386900),(77,292764215905869853),(78,123708011388968),(79,828746452464836669),(81,68009715129624356646543510),(82,62266800977612557794877584),(83,68010157747890537482051728),(84,704566),(85,4095636594410358423596),(86,172884214057965037362279594413807519465504),(87,98532140231004195641810969),(88,1139516819268378664),(89,123709487054878),(90,2576175524018721135720899916578836),(91,58337681405927364815429672),(92,779210707002597512),(93,314474553374898509821711163413),(94,118203875909655),(95,4612140932571314167849),(96,3209981195944777162772),(97,2576138397908276654106627203776556),(98,846777895284269108),(99,572025876515348512),(100,4464548965035184496669),(101,68723033874452),(102,1955580077085764591622),(103,2576175535503553315548024495390740),(106,2398324456701556940804),(108,1744440747103600553310448817184774),(109,337592013149264528660112318194820608917520),(112,118211392774184),(113,31434100690541789248200710),(114,85770363674652),(116,84122639949876),(117,309515235771033296773925142548),(119,106115153993780),(120,6936804518167793008680),(121,572025876515356719),(122,1837537373954220110),(123,477893217953014655491589079172),(125,31435871776157090915672096),(128,4095636594410358448172),(129,3712059812761838854341239092478039),(130,983126),(135,42207532655815948566342054449721254024),(136,247725470047789063),(137,562979093499682836),(138,628928551690120832570972708888),(142,87421443301508),(143,4686036001306402545743),(145,6789122482486937550983),(148,215419098289421144135301373970),(151,468429893160804397),(152,36573806527533659726225415),(153,122060220391559),(155,983093),(159,81922609283100),(170,37782769240639186508480532),(171,36874525164759746403885085),(172,5719953972808401096545890828779538),(175,38388006895680451286409233),(176,11419330872861255594058094492116860724041465692184),(178,307038449662293221140074856476),(181,76473118406819921463533776),(182,14905541204447678767136),(185,8560118003803140194344),(186,95118829191208),(188,418865005472260125),(189,314465183056012789434441646124),(190,4686022487208985485344),(191,1761334),(192,572004985794387999),(193,16711606296),(194,139103590424628),(196,12953460776),(197,15638241320),(199,15638257704),(200,4686017983609626157081),(206,38388006927186405009727526),(207,572024229395554366),(209,4685909879623900373021),(212,106115287646248),(216,90718635196456),(218,1031427681042202664),(219,1008893188419747873),(221,1139534414742757404),(222,85770296369245),(224,7121298999747529670801),(225,101717107744808),(228,549710361891454554085364408351),(232,869295892279394343),(240,38388006891177951170625564),(243,716156463458975889),(247,101717106917416),(252,100617059360808),(254,797227852612673577),(255,12281905176),(258,1013410532009648168),(259,562980193548214313),(263,463926289976598566),(264,68727664771117),(270,3837386676580274069545),(274,15090008645184774283296),(275,100616522227752),(276,125905154768936),(277,572025879400980509),(278,828757449729155124),(279,125905692565556),(280,125905155432500),(281,774709854475821097),(282,8560118009300698333224),(286,1876173),(288,101715093651496),(289,1044962121572622481),(291,172884213530612484147353894722907622547477),(292,274853519207667371243443904518),(293,30829748465705265861550086),(294,8560118009300832780328),(295,8560118009300832550952),(296,8560081975006121230376),(297,123153423212569),(298,8302016732251100012701),(299,819750800901324841),(302,9150449853405432553513),(303,562985690569449504),(308,31435797840543864150368285),(311,26598766387504839699669014),(312,4612122917624927748127),(313,4095636603756207259692),(314,8560320682276898119721),(315,2576168107864461350941290377101356),(316,549710361891531115279700910121),(318,1044962122244219016),(319,12819341489),(320,76776087749503674897670348),(322,1044958821964054664),(325,571992890495377453),(327,7121294493397982355496),(328,30240126902292),(329,450657327018966309875290218550),(331,38387195238940656766492694),(333,139100100599860),(334,711638565951905847),(336,130304812507261),(337,4685936901221664596009),(339,15100510272),(340,1044958822568034440),(341,468396903785209861),(342,123151275712537),(344,572013781216280623),(346,38388006918205595376345110),(347,103366442385460),(348,6715186853315105792025),(350,963840147366273049),(352,257522056795323178491610308649),(354,828750302635139124),(355,1031425479670136872),(356,2576175524320841905651567187623942),(359,486445391383175204),(360,222853690697250030531155279904),(369,314474551087313074802256969749),(370,127557308375089),(371,314474552673922235571041132569),(372,2576175535503553333562972760801310),(373,136901614297140),(374,396352504893513753),(375,1787959290313760772),(376,1032313),(377,1032245),(378,12483698728),(379,114362498097192),(386,139103053660317),(387,119688342164338246664437836),(388,614076294640225621443714646069),(392,100064014835766),(394,6936804524215174070300),(396,572025878931218477),(398,123710024106014),(401,123709957873817),(405,1139516820946157727),(407,1144031961216901145),(412,436899197540294678),(413,86869875302430),(414,101717107744820),(415,689131016531509288),(416,105561572974656),(418,2040001),(419,123153759019104),(420,2039848),(422,38388006895664506824204313),(423,139100906020916),(424,123709756268701),(425,572017629506822169),(427,136904768167988),(428,1365185175439756402694),(429,990912328974688415),(430,4686036000755102965813),(432,15369609352),(433,8302025744947778683039),(434,38387453524891682856165414),(435,139100905775156),(438,1139511871331835956),(439,3837377657284981891077),(440,29319882571365127322697757),(441,4686035980413466746904),(442,1044961022732509295),(443,38388006895679900993626157),(444,562985691240636436),(445,4686036000204541780009),(451,314469716896838773715000213548),(452,1139511322648936488),(456,38387859321715215682478105),(460,8322285632),(462,314470321470447072516348985383),(463,125352782274660),(464,37479061866046405432672284),(465,835638),(466,1144053401693716534),(469,14905541237433698803765),(471,1139511871331672116),(472,139100905914525),(473,532352604752062255020540092457),(474,106115556941876),(475,8560117987302747471911),(476,855785096552194183),(479,574473698252265853157117050920),(480,968361341596360756),(481,4686036000755103006775),(482,463926291520200745),(488,995364245313331229),(491,105563586273341),(498,3246811622151467204613),(503,1044960471164190852),(505,2398355985748178935849),(506,309511305987302251089151295506),(508,4686035980413466746921),(510,571992890495336480),(512,68723436593172),(514,396364601467985942),(518,396187059518611759569194786854),(521,4021840619162602684460),(522,572025879065534511),(523,3837386693622905561120),(529,628943666141044532477641040031),(530,118211392823449),(531,1499238),(534,76773504872026294291513372),(536,139103321694260),(537,2576175536109455283082613892792364),(551,574460400068223070638363279400),(552,8744801653060773011664),(554,127008693756039),(555,1013428127551135879),(565,828752501658509364),(569,139103589269544),(570,36573806365385931802943496),(576,69825498406943),(577,7895778489426350972983),(580,4021840609816753848364),(581,127557107761288),(582,76472860107331148657958965),(585,4685936895723972141087),(587,15369609380),(590,309521583406448604964677025821),(592,69827377635407),(593,69827377872990),(597,628949710769930917195077296169),(598,1013429777355866272),(604,7637807818416556556438),(605,8781650092015765151889),(607,1031410636598706216),(608,1139540462862049332),(612,7637672709877039988872),(616,139103322087612),(618,1139536613564719249),(619,1581176),(623,69827377619015),(625,53882311630898),(628,1751949738842415122),(646,1801492083522560018),(649,572025878663061551),(670,2576175533086661015109635490021406),(671,140204712960052),(672,138553499295900),(674,968387732492722311),(676,572010484896112671),(693,139103322202327),(695,2576175533993503007822990786617397),(699,84122639843380),(726,1139536614906896436),(730,139101174472756),(733,722988418740655753939327975428),(737,15503843494),(739,139102919041076),(743,7932928701997742448692),(760,1139511321576022068),(786,563017030878896181),(788,846777895552704564),(789,123708950970527),(798,1761382),(831,122604070322238),(845,1139511871331786804),(851,549493036447866899),(852,16980418780),(853,216055242866692),(854,127558717841460),(856,213858904293420),(857,222652312633348),(858,3318039),(859,224851335888900),(865,4685909891719199383577),(868,3350799),(870,828750303037956231),(875,828750302635262087),(877,314455812589526081664652034054),(878,1139531664621273188),(879,3350807),(881,127558718169140),(882,3318043),(886,3252517),(890,3252519),(894,216057927548972),(895,14646976032994075500562),(896,217707194990636),(897,129757943177392),(898,222105241501740),(899,224854020571180),(902,69825297129531),(905,15101313184),(906,213861052039244),(908,220458121805900),(911,4612122915975123410969),(912,127008962355252),(915,983142),(920,314466089639638480371205775385),(921,21103462059577025157950154283822710816),(922,1139540462862344349),(924,222656205463556),(925,3318085),(927,117655865073689),(929,3252551),(934,217709342736460),(935,1837518131762454546),(942,3318097),(943,123709957595289),(944,572025878461554743),(945,67294743390343628143016938562010685461),(946,123709488111775),(947,3542193746400837730332),(948,436884901674221599),(950,3837377668281373466665),(952,571992890025443359),(956,18135842856281025699545094),(957,2576175535806965506194185419735069),(959,125909182128261),(961,139103792046244),(964,3579064714899979952159),(970,572004985123282975),(971,32989040254996),(972,571992890830749727),(978,217897094246439653417228115990),(980,4686031507602312454169),(985,574473998380395573859582402582),(1028,5963285946135070703064830202789928),(1030,15504023757),(1033,292763116192899092),(1042,58337607600936672474431647),(1059,391843407506776071),(1066,123159664599129),(1067,69827377741886),(1068,572025878461472799),(1069,69825297276990),(1072,572025878662799391),(1074,314454301432251563378183651334),(1075,572017629976780822),(1076,572008833413799958),(1077,1013432525530955935),(1079,423386749323337750),(1082,69827377725500),(1085,15905816676),(1086,8301863596116719902856),(1087,7932969247588931018888),(1090,15101313244),(1092,4464548966684452061216),(1093,139103724937380),(1094,16980418756),(1097,869295893421146257),(1099,869283249036443676),(1102,2039992),(1103,212942311368808125136680042500),(1104,15101296800),(1105,30240126828564),(1106,139103590645948),(1107,3320765255823988736044),(1108,118210855846020),(1113,84122639171612),(1114,123614657439076978249580550),(1117,139101979771037),(1120,88520954478656),(1122,68010268698597895616839708),(1124,69825498669118),(1128,9298230997419579539653),(1132,84122774044702),(1134,4464548966684451979286),(1138,563017030140600349),(1140,4686035998007800373303),(1141,571992890495352870),(1143,136901613223960),(1144,86321931657350),(1145,828750302903738501),(1147,4686036000755103023164),(1148,4095636601008770613294),(1152,3579091737048506802245),(1153,32989040255012),(1154,4685909892270431813702),(1155,1139531116677685405),(1156,34088551882790),(1158,3837377660034230853670),(1160,571992890495377446),(1162,869299193499615293),(1168,218254266122244),(1171,3579064689608527888401),(1173,4685968447310448222249),(1176,106115557081140),(1185,562985691240636452),(1191,571992890495352854),(1197,572024228724351007),(1198,571992890360979485),(1200,797206957395509303),(1203,571992890495377430),(1205,38387490413869084560539692),(1207,828754151395762311),(1208,572025877991710751),(1219,828750302635278469),(1221,855787295844065437),(1222,16980418748),(1226,67102135271649454511538321),(1229,292768063391260689),(1233,127008694124680),(1234,139103322202271),(1236,7121271975399778410649),(1237,69827377872958),(1238,572025877991792671),(1242,32946549349750620708782124),(1243,2109620692289712716710386317246500),(1249,71335183583358810579746878),(1253,86869941936183),(1255,3246811622151735681029),(1258,968361891083747463),(1260,572008833413799961),(1264,968375085693083783),(1266,2535571094356827459098052686889001),(1267,34088551653395),(1268,292763115588919313),(1269,4685909893919765954589),(1271,3247018808627530489881),(1272,1382787770408599082056113748656015446624059398),(1273,37478951172067865758367772),(1276,1144037465621373086),(1282,1823973793681547270),(1283,69822679752751),(1293,982941922646356913473246666773),(1294,38386715538020300621275180),(1299,1139540462862188701),(1300,3468384250457521315862),(1301,574473998380409084658464571447),(1304,4464548966684787662880),(1308,486445941273698372),(1310,572025878662783005),(1312,572007186361409558),(1316,292758716737069073),(1317,4686017978110256078873),(1319,562985691710218269),(1320,1067443828376248418),(1323,31435797845041965414162437),(1325,19042574141505591390339090),(1326,405368501919383568),(1328,3579064689608527872017),(1333,572025879535558743),(1336,572010483352567839),(1337,38387859321730061237231641),(1338,4685909892270431789088),(1339,1139538264174731440),(1340,38387232159441056772317225),(1343,1013406683718885509),(1345,468429892825489444),(1348,4464575992129231691817),(1349,463926290647785513),(1357,396364600662237203),(1358,33539064520742),(1361,12483698833),(1362,423386749323124755),(1366,572005537026596895),(1370,69826371084375),(1373,38386900045993434027507756),(1374,436900846807654432),(1376,9371954918371362455710),(1382,36573585135079029607907335),(1384,4686017983609291030598),(1387,454892702778335252),(1399,463904850171043881),(1406,69827377856604),(1407,3984965149814423920645),(1409,6789122481387425939589),(1410,423386749323370515),(1412,572008833883758630),(1413,38387232159450402621153321),(1418,436884902143983641),(1421,69827377856572),(1422,69825297080375),(1428,68723436593188),(1430,572024229798355023),(1433,69826370871355),(1435,4686036001857030864941),(1441,1819524072808636460),(1442,4462635249165255850931743397904516),(1446,554003234286264358),(1451,3247018792682128572423),(1453,4686035993059998187599),(1454,563017030409134125),(1460,3726535066004918345748),(1462,139103590686896),(1465,441397847553171511),(1468,1013398437112299536),(1472,3837197511650619736100),(1473,139103321694361),(1479,123709756547225),(1481,7010591510957521100935),(1498,468430992873914404),(1505,105015642783903),(1512,824246153117843588),(1513,100615985488004),(1517,1013430876330262687),(1519,860288146021327007),(1522,574473998380517170498289197081),(1526,1008928926910218396),(1528,139103322218702),(1531,55830030234717289286803185428972798017),(1536,1002758031399067142268909568004),(1537,37479061866046405432614940),(1548,1906764406486337091359701582528516),(1549,1139540462795194525),(1550,824246153252077713),(1554,3247018792682598375431),(1559,123708950962329),(1564,720662262310944901),(1566,563017027993190445),(1577,1892406),(1578,571992889958408224),(1583,1499256),(1586,1819489987679600669),(1591,571987392802971689),(1609,1139534415212847257),(1612,292758717542432797),(1619,21103948820068795428488092630357426180),(1621,19647295278696244109811718),(1622,571992890830880815),(1628,136345952133145),(1636,572017630178107414),(1640,69826370822199),(1648,572025878663061566),(1650,572024230267854903),(1653,4685909892269961633817),(1654,572010482681241625),(1655,571992890830741533),(1657,314466089676531965769241796630),(1659,4685909879623900274705),(1660,67103537435885281555505302),(1662,572025875844210733),(1673,571992889555673105),(1674,292764215100563473),(1675,50512448813203952637728450889788850181),(1677,4612235510914550005837),(1679,257507245719818253582884552710),(1683,138548934877277),(1685,2039934)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2728370 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf1416788c91369 0x2ca41748079165a 0x19bc109837b0632 0x1c0450d809880f3) (w 0x31bc67e882b069a 0x18a046c13704a6 0x33ac292851f0942 0x2a2031c1910ab2)) (q (w 0x403f8039011a 0x18e031813680ff 0x3aa046c38f0591 0x32c04640998196) (w 0x23609b84ff16ae 0x194c5208b5b03c1 0x91c0b689e50276 0xbb4243808d0ec6))) (q (q (w 0xe3c43a862501e6 0x13fc2c6866f00e2 0x42758137057a 0x33a050c07f0072) (w 0x23441585130076 0x1d0c057408d8182 0x2ec68d830711f2 0x144c53585510076)) (q (w 0x20ac09b84ff0cde 0x18c415403b811a 0x28409b84ff0076 0x601c800100fe) (w 0x84c05f8a830581 0xbca01cc1370bd2 0x30a000c7bb0002 0xafc31b403b8516)))) (q (q (q (w 0x63c040827c80c7 0x257406c881280ff 0x10417d80010272 0xdf44b0408d87aa) (w 0x1fa2050c4d114ee 0x6ec142809b03d6 0x20cc04084dd1346 0x63c000882b06ba)) (q (w 0x2a404e88208153 0xbc4000882b18a6 0x26c3f440a9826e 0x40fb81eb0fa2) (w 0x2a6054882e8137 0x409c849d02c1 0x1409b84fb0f12 0x4e44a1849d06f2))) (q (q (w 0x1609b80a90002 0xc3a037c06f0151 0x409c830d06b2 0x4e45668c18815f) (w 0xc3c186801b0002 0x6e09b84fb05f6 0xf241be81890851 0x127442b801b112e)) (q (w 0x4dc27d8aad0aa2 0x208205dc0010106 0x20a205fc2f306ba 0x208441a83d51456) (w 0x2a42c68855031e 0x199409b80270b92 0xdf41e4842a8153 0x82c11b89031212))))) (q (q (q (q (w 0x20c0c48235049e 0x4040818f0002 0x208a054cc530152 0x16054884d000a) (w 0x1d9a04ec09d1055 0x121c2b0855b02f2 0x2c6c43a88570836 0x562060c3d5071e)) (q (w 0x2cb4018853d0dca 0x2c1400d8b1d0756 0x13ec002897119fa 0x19bc09b86a114d6) (w 0xa3c19b40058aa2 0x20d200dc1c3016e 0x2de09b80a90026 0x239468d80051029))) (q (q (w 0x19ec09b84fb0aa2 0x2082002c0b70cde 0x2dc00288150182 0x1a8c42d839c800b) (w 0x13ec2a880c39612 0x1f42065c3d5026e 0x34c40980cf9706 0x19ac4b380f90612)) (q (w 0x20ac04d800105f6 0x205441081370196 0x2a40028833105e 0x2ec40a4005816e) (w 0x404e80b7000a 0x2c43f4409b800a 0x20541cc84fb155a 0x14207809b1066)))) (q (q (q (w 0x1609b8001016e 0xcdc0b98bdf049d 0x77c478814a8137 0x222455e82d0813b) (w 0x74c4f5838d14ea 0x26c113809d0fa2 0x4943868081011e 0x13ec2a885490fd2)) (q (w 0x2dc00080050386 0x1fa204dc1371042 0x81443e87d112ba 0x208404d882b0102) (w 0x2dc00080050386 0x276054882e8137 0x28f4081801b0fa1 0x15440c48ce10792))) (q (q (w 0x4dc000800509f6 0x6e04d809d016e 0x20ac04d80470009 0x20ca00dc1370036) (w 0x1404d801b0006 0x20a409b80a90026 0x82c5da86dc8007 0x38400f8251060a)) (q (w 0xb2c01e837d011e 0x120408688330fa2 0x1da42ac81c714e2 0x13ac046808100de) (w 0x8dc46480410516 0x41ea89671222 0x11e44b540058006 0x241c1bf842508ee)))))) (q (q (q (q (q (w 0x43e880af0fd2 0x23417d82b10076 0x1044b3828b09d6 0x20bc00183d51192) (w 0x205405480051066 0x1609b8027106a 0x409c83731029 0x9c00288350027)) (q (w 0x1232002c821026e 0x20aa00dc0af0ad6 0x7dc00d401f819e 0xbec00087d11056) (w 0x144b3808d1066 0xc1ea804109d6 0x25745c187cc8037 0x15d4389403b8002))) (q (q (w 0xec01ec7e503d6 0x207400080031032 0x20d441080050036 0x2082002c137004e) (w 0x9c41a80050026 0x3840494005826e 0x1f44416887b06c2 0xc00080811066)) (q (w 0xdf441781370bc6 0x11da009c0a914e2 0x20b4483842506c2 0x2043f488330fa2) (w 0x4c09b80010bc6 0x122a00dc0030346 0xc2423b80e71152 0x241c04084251872)))) (q (q (q (w 0x1fc43ec812703be 0x68c009801b109a 0xc054866b0002 0x4e00285e1026e) (w 0x4009801f1065 0xc743af401b92ba 0x441584eb0fd2 0x2054009801b0006)) (q (w 0x17344d540139042 0x2a4488882f07aa 0x208440a8013000a 0x1609b8027106a) (w 0x20c1f381d11211 0x21fc3f480010102 0xc00080830102 0x19a440a82f3000a))) (q (q (w 0xa8c3ec40038006 0x1600187cd0f9e 0x20544108cf70f4d 0x54c00dc1f30027) (w 0x4dc335825d0002 0x68c410403b8006 0xec002806f902a 0xcec0ef80e48077)) (q (w 0xbec14880071026 0xec42783110682 0x54c01384eb0272 0x19ac12e815101a6) (w 0x19940008003026e 0x400d88f28077 0xc09b866b04ba 0x6c03787d08037))))) (q (q (q (q (w 0x1be06a833a8037 0x4400d83110682 0x4840958127001e 0x4dc00180010076) (w 0x1f400980028037 0x1ec201dc0010036 0x213c188834108ea 0x15403e86650076)) (q (w 0xc01380010036 0x6e334882b026e 0xee00182cd1959 0x259c06d8d130fc9) (w 0x4dc001866b0002 0x20c03783108107 0x484093800f0022 0x9740a786d701f2))) (q (q (w 0x5bc09b80030cd6 0x19a4000801b03ee 0x2784334825c80df 0x7dc09b80030cd6) (w 0x3b400d8001001e 0x6e000806f01ce 0x2052037c9e90005 0x13ac3328005011a)) (q (w 0x9c41a86690036 0x55a002c821026e 0x4344328677070a 0xf9c088832901c6) (w 0x18f200dc00305f6 0x1400181370bce 0x20e2f3882e800b 0xac301829f0b81)))) (q (q (q (w 0xc41be8afd032a 0x128c20081130ef2 0xef44c6402b8006 0x2754069802b0956) (w 0x1a401a800503ea 0x9c001808b0be6 0x114c09584f90a8e 0x349a015c1370002)) (q (w 0x2360db85990d52 0x31bc45188611805 0x1fc440d84810f2e 0x275406982f10056) (w 0x103c046816f03ea 0xc2a389f9000a 0x146456084bd00d2 0x17cc23284b10b12))) (q (q (w 0x13e409b802700da 0xae00084530256 0x210440c84930fd9 0x2360018137068e) (w 0x24543bc402b8056 0x12ac42b81130792 0x18ec31c8ac10e6a 0xfbc220845f0a8a)) (q (w 0x140fa89d501a6 0x27e403680350012 0x114c09584f90a8e 0x4dc01380030002) (w 0x1a2c69340358056 0x6cc25e86390b32 0x110407b8bed08be 0x14045803507de))))))) (q (q (q (q (q (q (w 0x240068003011a 0x13e44fc854700da 0x9c00084530256 0xc42004c02b026e) (w 0xc004839f1516 0x1f62004c02b026e 0x206c00d8c6f006a 0xc00487f1109e)) (q (w 0x2bba004c137004e 0x3640a80031396 0x8fc1068b811205 0x3419d8311000e) (w 0xc27580010272 0x1541364007826e 0x39c1d0814d051a 0x30e4432800f1206))) (q (q (w 0x10407c810d03ea 0xf9c63788690fb2 0x156424088610036 0x1c3f8884f1036) (w 0x14207808d0012 0x4dc00180270002 0xf4421640078cca 0x25c19185471142)) (q (w 0x1c1018137004e 0x12ac3378001000a 0x324c0018137004e 0x260028001000e) (w 0xcec42780910621 0x13ac09c84ab0012 0x324c09b8003004e 0x19940028001000e)))) (q (q (q (w 0x4dc00180830cd2 0x2a2c42440078cca 0x3a004c003109a 0xb409981ad02d2) (w 0x17cc1e484770afa 0x21340048aef00ee 0x49c09b80270006 0x1c212800503d2)) (q (w 0x15f467c40098002 0x183c21184770d16 0x9c00180770be6 0xcac2128127026e) (w 0x14000800703d2 0xc545882c801b 0x36006882f0037 0x116c0d6842310fd))) (q (q (w 0x13e4007827502d2 0x11dc2be802d0266 0x9c00180770be6 0x140f48127026e) (w 0xae0008007084a 0xbec0018ad71059 0x3c0b180d0805b 0x140f489d51872)) (q (w 0xd60008007024e 0x34c01a801b0fb1 0x340048a3d005a 0x20fa004c8150056) (w 0x2440c88411516 0x9c41a80030056 0x1c3b28665026e 0x224c0524009800a))))) (q (q (q (q (w 0x7a421280090686 0x140008007024e 0x228c06689f0800b 0x2c7458281291206) (w 0x4e442384fb0aa2 0x31bc17d81370002 0x22d407a40078006 0x21bc4828b5b0086)) (q (w 0xf3c4f2865305fe 0x154443a8b1b1a36 0x1524289866f19c2 0xe3c00180010272) (w 0x4e417184008013 0x137c2b7400d8002 0xaac192833911ba 0x2c1438083f51242))) (q (q (w 0x28f46708551001a 0x211c27d820718de 0x3609b800305f6 0x241200dc0051051) (w 0x1a8c42d80ab094e 0xa2c15183d5163a 0x31bc00d80070aa2 0x20540138003106a)) (q (w 0x4dc00288551056 0x6c0068834800f 0x2054013882b000e 0xe340674007826e) (w 0x20cc1cc83d507e6 0x163440a80030002 0x4dc0138007106a 0x11dc1ba84a2801b)))) (q (q (q (w 0xc8c31585f30a8e 0x9c41a8001171e 0x1fa4416802b826e 0x208400088c10f2a) (w 0x20d440a801b0182 0x1c2c6800d004e 0x18ac12a402d826e 0x1f440008b8f09ba)) (q (w 0x2304410802d04d2 0x6c3ca80c10fd2 0x1c2c68835001a 0x205401380030002) (w 0x6342644007826e 0x11dc5e18a270972 0x43c1d88c1b0172 0x9c00284d500fa))) (q (q (w 0x77c092860f026e 0x2f0c4c5400d8002 0x1f408780b9050e 0xb60008125000a) (w 0x23e41bb85d50339 0x12041388a75114e 0x346c5358513038a 0x13ec33780030aa2)) (q (w 0x122201ac1370036 0x2640bb8c99018e 0x8ac43a80f30a56 0x45a020c39b0006) (w 0x189c22385d10d4e 0x2ad419c867515a2 0x59435a879309ca 0x315453a816d044a)))))) (q (q (q (q (q (w 0x1f4400687a703b6 0x1fa42a88007063e 0x20ac00188550a92 0x409c8027106a) (w 0x4dc00d8833000a 0x29d41b88a30801b 0xe340e9803b1932 0x20ac2a8870d10aa)) (q (w 0x9c41a8003000a 0x3401dc1370036 0x1cec21b8a88801b 0x2af402f80590496) (w 0x9b44868c5502da 0xb43d382d903b6 0x1c18f837d0716 0x1f440ef85510e1a))) (q (q (w 0x21542a487e90076 0x401388351056 0x6c00280030426 0x11ec480402d826e) (w 0xc016876d0582 0x14415855110aa 0x6c09b8027106a 0xaa2006c00d105a)) (q (w 0x25743d38b7900fa 0x7c2f984dd00de 0x163401388350002 0xb60068833026e) (w 0x1e9c3f480d31839 0x7c037895d16d2 0x20d400180070002 0xb44168137004e)))) (q (q (q (w 0x36419800d0b1a 0x1441588550011 0x9c41a8007063e 0x2600681370036) (w 0x2f6c462807310d5 0x1474312860309ba 0x7ac1c7866f0d0e 0x20d400689ad0fd2)) (q (w 0x400d8003004e 0x10400481370fa2 0x9c41a800d0b5e 0x7439c4009826e) (w 0x1db40aa8b290e0a 0x121c07982130632 0x19bc312838f0d0e 0x4dc0018027106a))) (q (q (w 0x24416400d801a 0xc7c1d24009801a 0x9c0048833000e 0xa84320400d826e) (w 0x20d417c84e10852 0x244108343004e 0x340008007026e 0x58c091800e803b)) (q (w 0x26a402780d31606 0xd43f480b5024a 0x187c0fa801d0f4e 0x338453587d10792) (w 0x17cc4158513147a 0x9c41a831f008e 0x1c00488210686 0x4dc00d800d0002))))) (q (q (q (q (w 0x7d40e087a6803b 0x1f441e4803506fa 0x28f467080790072 0x744158855105a) (w 0x20d4001831f008e 0x20841a1801b004e 0x1c09b80050012 0xe82003c00d0002)) (q (w 0x8cc02e80cd0512 0x1ecc1ea86db087a 0x22344458b05163a 0x6c2a88a2b108e) (w 0x17842c6885518de 0xc00385e7105e 0x4dc002883305e2 0x7f45b6400985f6))) (q (q (w 0x24415877f1116 0x4419882f102a 0xc09b80070bce 0xc04180068013) (w 0x134c039400d826e 0x64c0b384770c22 0x2bf43f487d10a3a 0x122424d80d306fa)) (q (w 0x346c05583f500ba 0x225c5828b1d0f66 0x28f42a88a6b017e 0x19bc4b88cfd18de) (w 0x17a42f08001102a 0x163442a80070bce 0x3400281370006 0x9c41a80090036)))) (q (q (q (w 0xac3f4400d826e 0x20a441089710406 0x20ac40a883507f2 0x140008009001a) (w 0x20b409b80270006 0x4dc00180070bd2 0xc2f3882f0cce 0x9e2000c007026e)) (q (w 0x42c67940038a8e 0x2632002c1d90a02 0x1702003c001069e 0x2b458a40098c06) (w 0xf540ec8c3d033e 0xa5c173400d8cde 0x9dc3b0401b8216 0x763378c55018e))) (q (q (w 0x6a00fc47f0109 0x468f402b89fe 0xd60198820805b 0x9fc1dc40398002) (w 0x89c0f7824d02e6 0x104c58d403b8002 0x9043dd404190ea 0x423940438002)) (q (w 0x25bc1ad8208808f 0xefc23b806905ea 0x125c029823502e6 0x8a407086650102) (w 0x13e00084bf0316 0x1560078075077d 0x103c25f8541009d 0x11c3dd80010b1a)))))))) (q (q (q (q (q (q (q (w 0x20c2027c8290086 0xc42b4059804e 0x49c3f4400387aa 0x2c242a3855909f2) (w 0x179c11f8a790886 0x17641a882f07aa 0x17202fc3d50765 0x1d1a034c8150cca)) (q (w 0x21c22481190dbe 0xcb431085d10606 0x8fc4958a7911d6 0x1a4418406d87aa) (w 0x1eec4148059009e 0x16601c87ba809f 0x19345a68697064d 0x4027803480d3))) (q (q (w 0x23a414940358f76 0x20cc41a84fb0aa2 0xd401384bf008e 0x28ac417404f8002) (w 0xf5427d8b0b00df 0x1cc2f3806e80e7 0x20541ea84fb0be6 0xd4013804f106a)) (q (w 0xd601a8027022a 0x20c2027c0010dc5 0x20ca01ac059006a 0x9c41a80290f06) (w 0x2054000818b0452 0x1441a406f806a 0x130203ac815004e 0xe443e840778002)))) (q (q (q (w 0x21ec419807700f3 0x9c41a85af0052 0x110c25d801280ef 0x179c4958a790c3e) (w 0x33b43f48665105e 0x1dc28e85970a8e 0x1d4037840f1052 0x9c41a8cb903b2)) (q (w 0xc1403c4013806a 0xa441980770026 0x205401a8027106a 0x14a41da83148027) (w 0x2bf2037c001037a 0x20cc024806f0012 0x6240c2824d046a 0x20d4114818b0352))) (q (q (w 0x2d12004c001004e 0xbbc0698011009e 0x16c3d3892714c2 0x78c1da85f3092e) (w 0x8f404a40118002 0x8c453080d3032e 0x16c00887a7045e 0x19bc004817d0e9a)) (q (w 0x20a41e081e3076a 0x9c41a8ced0fd2 0x16c3d340098002 0x147c1e0800903ae) (w 0x1fa44198d270a4a 0x2084013883519da 0x26000851d1052 0x147400485b51149))))) (q (q (q (q (w 0x7a004c0011042 0x5f42cb859d0a96 0x1f441e0805a8023 0x440eb81cd0f4e) (w 0x19bc43a8afd052a 0x20d467687e90b5e 0x14200fc001004e 0x2400f40498002)) (q (w 0x12441982bd0036 0x32e401388351042 0x20c440a8013006a 0x41ab87ba8013) (w 0x2400dc5f70027 0x20a43618834803f 0x2084419865b0a7e 0x2440a8001068a))) (q (q (w 0x120c41a401f803e 0xd1441086570cb6 0x2600f8009102a 0x179c58580031051) (w 0xbc42d684bf1066 0x43dd80331042 0x8d41658418803f 0x154419806b07ae)) (q (w 0x62c120804708d6 0xbc41ea85c90452 0x7c3dd80331042 0xd600080091056) (w 0xf545278b0b0ef5 0x9441940518bce 0x24ac30f805100ab 0xbc400f87d1006a)))) (q (q (q (w 0xcc41080091056 0x1e9a00fc0010f76 0xf5c20d81cf00f6 0x11c25f88330fa2) (w 0xcc41082290482 0x9201ac0010f76 0x20cc00382870c5e 0x1682028c0010e42)) (q (w 0x20841ea84dd0cfe 0x7dc178866f0066 0x16e00480011056 0x170c12b82bb0c89) (w 0x11dc31684cb08aa 0x20ac02d85390a66 0x16e41785eb0012 0x29c23b854317b5))) (q (q (w 0x1fa446c81eb03ce 0x20a42bb800f135a 0x19943bf8455101a 0xd4028867b00b6) (w 0x7c1ea882f0bd6 0x208400d883105e2 0x243dd882b0066 0x4116401f8002)) (q (w 0x14600080e8806b 0xd9a02dc0010441 0x4459406b8002 0x1d600082b680df) (w 0xeba03bc00111dd 0x449840798002 0x1f6000829a80f7 0x1bfa041c0010781)))))) (q (q (q (q (q (w 0x402640858002 0x21e0008a5a809b 0x82045c00113e5 0x416240218002) (w 0x2460008430811b 0x171a049c0010b59 0x42e740958002 0x26600085f0812f)) (q (w 0x1a6a04dc0010c51 0x4356409d8002 0x29e00085ba814b 0x4fa054c00101dd) (w 0x42bb40ad8002 0x2c6000833c815f 0xed205ac00105d5 0x41b640b78002))) (q (q (w 0x2ee00082288173 0x902019c0010065 0x40d440bf8002 0x31600080c48183) (w 0x8a065c0010361 0x40f740238002 0x33e0008174819b 0xb1a068c0010369)) (q (w 0x407840d38002 0x35e000838881ab 0x2162000c001089d 0x3662f381c90a8e) (w 0x4740078051029d 0x9ca028c6cd011a 0x215c4d583830726 0x24415408d91ee)))) (q (q (q (w 0x11e023883281b7 0x196c00f80291061 0xbc441840dd808e 0x37632d80dd01bf) (w 0x156495861f00a9 0x2db403e82bf050d 0x213403ec007004a 0x196c06f80550cca)) (q (w 0x7c06d80dd0052 0x20c4178865b1062 0x9c19740558cb6 0x38602a801f01bb) (w 0x38e07083491061 0x20a411f810b0659 0x15407083d50e4e 0x20c202ac0e3003e))) (q (q (w 0x15607080551a56 0xfc03282c30499 0x137441080c10312 0x1540c580bb0cca) (w 0x2f410e406581b6 0x8fc03486a1065a 0x26004839880d3 0x199441780d90165)) (q (w 0x15406d8009106a 0x196c418802700ca 0x208406e84d68013 0x205400f80550012) (w 0x7e1b282a68013 0xea013c1eb00a1 0x2ec3dd80af0316 0x2406680d301a2))))) (q (q (q (q (w 0x196334800880ab 0x14ac291811f00cd 0x1cfc3378875083e 0x20a401185af05e2) (w 0x317c0048667105e 0x62c01d80ad00ca 0xdf406680d30176 0x154023800901a2)) (q (w 0x1ec0fc824c8077 0x2ec410818b0312 0xec00480d1019a 0x3d40088afc8077) (w 0x94c596825f0e0e 0x315433785af1056 0x8c333882f018e 0x1522008c03b0012))) (q (q (w 0x20ac41880df10aa 0x11e004818300ca 0x11e023807d1065 0x19441489ad01bd) (w 0x20c200dc01b008e 0x292c41840118022 0x6c03280479052 0x6e004865d01be)) (q (w 0x215202ac0651051 0x324399406780fa 0x2fc203dc55114ea 0x24354804d0146) (w 0x1ec41581eb000e 0x1f440338c551932 0x15403280230132 0x6c3f481250076)))) (q (q (q (w 0xb4c1c3404d8012 0x2c6c20d8875059a 0x134419809f083e 0x7fc3dd80df0162) (w 0x24011803b0b5e 0x1ac39887d0809b 0x29cc28e869106fa 0x32ac02b40678076)) (q (w 0x2ccc20f87a70e0a 0x187c1658aa31932 0x945b687d1000e 0x21ec033882b0126) (w 0x37c62a85af1066 0x194418873f184a 0x134004802300aa 0x28c14340078076))) (q (q (w 0xd4411e804f08ee 0x2419983311316 0x2652012c1e50be6 0x187c320861317a6) (w 0x215c4d58a7f0a8e 0xb2c16c84110f4e 0x2401d801b0fd2 0x103c1eb84dd0be6)) (q (w 0x99c030805a809f 0x15601d85af04d6 0x29404d8bd1066d 0xf2402a8237004a) (w 0xf5c376804f083a 0x97c020870106fa 0x31540038011018e 0x37c3f485e70be6))))))) (q (q (q (q (q (q (w 0x103c2d7882f1062 0x24333801b0046 0x2432e803b009a 0x4601987ba800f) (w 0x1c00480a91041 0x1e004865d1062 0x1743d385ed0485 0xedc58440099a2a)) (q (w 0x20404783d50ee2 0x71c2ac8009017e 0x20ac40a87e90f76 0x1a5441088291062) (w 0x205467687e88013 0x18f2004c82b0012 0x20b40cc85e900da 0x2ba00dc007102a))) (q (q (w 0x23c0a8802f08a6 0x1c05f80258102 0x20c43dd81270036 0x345a00dc8211052) (w 0x41c17787091956 0xe043d287010d62 0xff420d8a07051a 0x6438c402f87aa)) (q (w 0x143438486c90d6e 0x76401084e90e9e 0x16ac31e4019800e 0x2c740be801916e6) (w 0x41c146808b0cee 0x106c4f38a071192 0xa458a802f04de 0x20c440a8cb907aa)))) (q (q (q (w 0x7640108199105a 0xee00380090036 0x645b985ab0491 0x2a746688b1d02fa) (w 0x41c146808b0cee 0x106c4f38a071192 0x3458a802f04de 0x20ec41b83d504a6)) (q (w 0x840ec803b102e 0x1c004801b0332 0x20a4334882b1042 0x3600380248013) (w 0x6604e8079001d 0x6e05b81e31049 0x20cc33480491029 0x96004801104a6))) (q (q (w 0x2052017c0cb001d 0x106676803b8152 0xd4007808f0001 0x20c00d8283019e) (w 0x270a000c1890182 0x11fc3018a1d011e 0x8440be89eb097a 0x6f40e6871f15fa)) (q (w 0x20540c480010fa2 0x19bc02087e90cd2 0x240088253004a 0x843dd40019056) (w 0x1c00080090066 0x641888291056 0x2004c0071059 0x30a000c8290cb6))))) (q (q (q (q (w 0x20c4410885507aa 0x6e000855109d6 0x20bc1ea818f1455 0x13ac418882110aa) (w 0x2082010c01b0002 0x8643064005800a 0x10d40538bb51472 0x1df4404844308c2)) (q (w 0x1c5425e86ed0dea 0x222404780810e9a 0x16ac07d80c9157a 0x8c27d85510bc6) (w 0x205404c87d1105a 0x20544108427000e 0x441888330f76 0x1d745fb40258042))) (q (q (w 0x2cdc68d8b430062 0x215c25183cf0c42 0x19bc2a885e30b56 0xe8c003882d09f6) (w 0x401288311042 0x292452e40258042 0x2e4a018c0c900f6 0x1f4201ac0cd044e)) (q (w 0x222401a80190062 0x2f0c07d8417157a 0x178c02381d90fd2 0x20cc416882101ae) (w 0x1c066855109d6 0x844188815084e 0x660008025055a 0x22240af851f14b9)))) (q (q (q (w 0x76468d817d14e6 0x19bc00082ad0aa2 0x20c400c80251042 0x83c04340198692) (w 0x2ad427184f10baa 0x16ac2a884e51192 0x2ac52b89208043 0x19d455a8021060e)) (q (w 0x1cc2f6882e8043 0x17a404c88150036 0x20c400c8833105a 0x6e00380011042) (w 0x74c64c8c5500f5 0x6c3e8402589f6 0x644188821004a 0x840b2401b8002))) (q (q (w 0x29cc62a8a75157a 0x140ec8c25154a 0x1c34012801b0f76 0x20c441084fb0bd2) (w 0x400c8551105a 0x147c0bd4005800e 0x144c12f817d1462 0x42a8866f1a36)) (q (w 0x6c01188148037 0x20c400084fb11d2 0x1600c80051042 0x17ec009865d0571) (w 0x164108001000a 0x1eec41887a90749 0xcc20786951066 0x20c2009c001000a)))))) (q (q (q (q (q (w 0xec41840198056 0x400980110032 0x60028345000a 0xdbc32a84e5136d) (w 0x163598085042a 0x139c54d84050895 0x20aa008cc2501fe 0x5ac44240018002)) (q (w 0x4e00384dd011e 0x114c0298121005d 0xbdc0478081001a 0x2c2a006c0bf09ba) (w 0x178c04440198bce 0x8605f80b88037 0x31423b8457001d 0x15ac05f84d101aa))) (q (q (w 0x418f800c801f 0x54c4c3833e804b 0x2fc0f58127012e 0xbe05084768057) (w 0x12b2012c6650049 0x943dd40318ad6 0x7dc45d8030804b 0x17c31e403580d6)) (q (w 0x9641480250077 0x1f343f2837d19dd 0xac0108669001e 0xc2007c7bb0002) (w 0x1e8c1be820109a2 0xf6c4cd81b90836 0x401a86690f9a 0x1eec0008669007a)))) (q (q (q (w 0x20cc4148025001e 0x19a403f800c801f 0x227a006c8290002 0x99c4758015006e) (w 0xb3411c819b04d6 0x1d84046801d056a 0x19bc5ae83d50006 0x5fc00485e9001e)) (q (w 0x4143dd8829001a 0x23c01f40038072 0xc3dd400d89ba 0x3e00988328007) (w 0x4e00089d90a8e 0x4c000831d001d 0xa007c03b0006 0x3e0bf800f0052))) (q (q (w 0x343328069105d 0x20841f383530c3e 0x3c00180010166 0x1c0c228882e8007) (w 0x1784000800709ba 0x178c2f488210312 0xe00780090006 0xc00780710001)) (q (w 0x14ec04a83628007 0x20c40018828801b 0x2272001c8290cb6 0xa74001400f816a) (w 0x1a3452880748027 0x1e64419864906fa 0x8c3f489ad12b6 0xc0048013102a))))) (q (q (q (q (w 0x4c01380008027 0x5602c87bb0086 0x4013829d0745 0x178c3dd80331042) (w 0xc0048043002a 0x63c5f240159062 0xcb44f785d5105e 0x205408583d510ce)) (q (w 0x334001801d89fe 0x8600a80c11042 0x1cec0a4820b002d 0xdf46328cab00ea) (w 0xb7200bc5e30046 0x1c143858a0500ae 0x107c1e7812f0dfa 0x5c00480030836))) (q (q (w 0x8c20b81310b56 0x2400184ff0bc6 0x1ac45d800c802f 0x1f440f28833001b) (w 0x199c3f4882f002e 0xc5258001003a 0x2a940428654802f 0x10cc55d870109ca)) (q (w 0x16ac2f1801b082a 0x8c33380c7105e 0x19bc0148b5d102a 0x2400184ff002e) (w 0x7615e8070802f 0x13ac0008021002e 0x5641880150006 0x17b461789a5005d)))) (q (q (q (w 0x640c0882f0fd2 0x5e00088330f76 0x205405880270025 0x242f487bb002e) (w 0x32009c0030002 0x32ac600400d83ca 0x1f444e78ca718ca 0x309462a8833001a)) (q (w 0x13fc00080230fd2 0x3600180131496 0x1e2c3048aff0d55 0xc0447c86270156) (w 0x129402282b30ca2 0x28a44a78a41065a 0xf544f389ef1992 0x3440a810b0032))) (q (q (w 0x242f4801309fe 0x1bc206400d8006 0xe0c08080f90472 0xad40468561072a) (w 0xf543b083c319ca 0x17a43378b5d0032 0x142009c0090006 0x7ac00988150162)) (q (w 0x26b400087bb0fd2 0x4e0018015001a 0x47c55d8aa50009 0x242f485ab0036) (w 0x1c0400184ff0cde 0x273c65340058e0a 0x5e27f8c25072a 0x44490802d07c9))))))))) (q (q (q (w 0x1c1c380824b0e8e 0x5a008c4ff184a 0x1400840178396 0x8c6128c55018e) (w 0x13fc0148017102a 0x343378b5d0026 0xc00480150bd2 0x1400e8059000b)) (q (w 0x20c400184eb0002 0x2272006c349000b 0x1072008c00500ee 0x7c1ea81cb05ca) (w 0x2443e885e5047e 0x24419882f102a 0x1374008800d0cb2 0x2600280010bf6))) (q (q (w 0x124446880630e05 0x3614084710096 0x13742fd80090cf6 0x196400184eb0d2a) (w 0x260038001000a 0x1a5426e85fb0019 0x2c00380010cb2 0x13ac000858d0012)) (w 0x1400780050006 0x469580de8003 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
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
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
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
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h36 h42 h56 h58 h59 h64 h100 h106 h108 h120 h123 h128 h188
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
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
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
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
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
  have u17 := (R (R Z3995 u42 42) u106 106)
  have u81 := (R (R Z3996 u42 42) u106 106)
  have u33 := (R (R Z4081 u42 42) u106 106)
  have u97 := (R (R Z4082 u42 42) u106 106)
  have u53 := (R (R Z4118 u42 42) u106 106)
  have u117 := (R (R Z4119 u42 42) u106 106)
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
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2728370 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4027,(R u1 Z3 1),(R u1 Z3 1)⟩,Z821,Z1588,(R u100 Z2693 100)⟩,⟨(R u100 Z187 100),(R u85 Z1060 85),(R u37 Z1909 37),Z3178⟩,⟨Z517,(R u57 Z1248 57),Z2242,Z3521⟩,⟨Z691,Z1503,Z2426,Z3813⟩⟩,⟨⟨⟨(R Z61 u130 130),(R (R Z4068 u42 42) u106 106),(R Z61 u130 130),(R Z61 u130 130)⟩,(R Z908 u17 17),Z1635,Z2823⟩,⟨Z335,(R u85 Z1109 85),(R u37 Z1961 37),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z542,Z1353,Z2333,Z3602⟩,⟨(R Z748 u143 143),Z1524,(R Z2483 u108 108),Z3897⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4134,(R u1 Z102 1),(R u1 Z102 1)⟩,Z946,(R (R Z1763 u97 97) u106 106),(R u120 Z2908 120)⟩,⟨(R u1 Z415 1),(R u85 Z1167 85),Z2026,Z3376⟩,⟨(R (R Z586 u28 28) u140 140),Z1425,(R Z2378 u106 106),Z3644⟩,⟨Z784,Z1544,(R (R Z2589 u113 113) u122 122),Z3932⟩⟩,⟨⟨Z155,Z992,(R u100 Z1867 100),(R u123 (R u121 Z3037 121) 123)⟩,⟨Z476,Z1213,(R u120 (R u100 Z2056 100) 120),Z3445⟩,⟨(R Z644 u5 5),Z1442,Z2399,Z3697⟩,⟨Z805,Z1569,Z2647,Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4040,(R u65 Z19 65),(R u65 Z19 65)⟩,Z827,Z1596,Z2772⟩,⟨(R Z272 u5 5),Z1076,(R u37 Z1914 37),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z521,Z1288,(R u37 Z2284 37),Z3545⟩,⟨Z702,Z1510,Z2432,Z3818⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4114 u42 42) u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,Z924,Z1653,(R (R Z2830 u53 53) u56 56)⟩,⟨Z369,(R u21 Z1131 21),(R u37 Z1971 37),Z3318⟩,⟨Z546,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2345,Z3608⟩,⟨Z771,Z1529,(R (R Z2487 u108 108) u128 128),Z3908⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4146,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z959 u17 17),(R (R Z1787 u33 33) u36 36),(R u57 Z2923 57)⟩,⟨(R Z429 u137 137),Z1180,(R u100 Z2044 100),Z3390⟩,⟨(R (R Z591 u28 28) u140 140),Z1429,Z2383,Z3661⟩,⟨Z788,Z1553,Z2594,Z3940⟩⟩,⟨⟨(R u100 Z174 100),(R (R Z1013 u28 28) u148 148),(R u37 Z1873 37),(R u123 (R u121 Z3041 121) 123)⟩,⟨Z488,(R u120 Z1218 120),(R (R Z2086 u33 33) u42 42),Z3488⟩,⟨Z657,Z1447,Z2408,Z3745⟩,⟨Z809,Z1574,Z2662,(R (R Z3970 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4049,Z35,Z35⟩,Z897,Z1608,(R u120 Z2791 120)⟩,⟨Z291,(R u21 Z1081 21),(R u101 Z1937 101),(R (R Z3209 u122 122) u125 125)⟩,⟨Z529,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u37 Z2291 37),Z3550⟩,⟨Z719,Z1514,Z2439,Z3824⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4121 u42 42) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,Z929,(R Z1657 u128 128),(R u120 Z2840 120)⟩,⟨Z400,(R u21 Z1141 21),(R u101 Z1986 101),Z3323⟩,⟨Z555,(R u123 Z1374 123),Z2358,Z3613⟩,⟨Z775,Z1536,Z2547,Z3917⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4166,(R u65 Z128 65),(R u65 Z128 65)⟩,Z970,(R u100 Z1799 100),(R u57 Z2927 57)⟩,⟨(R (R Z455 u89 89) u105 105),Z1190,(R u100 Z2048 100),Z3417⟩,⟨(R Z615 u108 108),Z1433,Z2388,Z3668⟩,⟨Z792,Z1558,Z2606,(R (R Z3950 u42 42) u106 106)⟩⟩,⟨⟨Z178,Z1038,(R u101 Z1889 101),(R u57 Z3111 57)⟩,⟨Z499,(R u120 Z1223 120),(R (R Z2191 u59 59) u171 171),Z3498⟩,⟨Z672,(R u21 Z1456 21),Z2413,Z3750⟩,⟨Z813,Z1579,(R u100 Z2683 100),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4056,(R u1 Z40 1),(R u1 Z40 1)⟩,Z902,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u120 Z2795 120)⟩,⟨(R Z322 u5 5),(R u85 Z1104 85),Z1957,Z3227⟩,⟨Z534,(R (R Z1337 u89 89) u122 122),(R u101 Z2317 101),Z3559⟩,⟨Z724,Z1518,(R (R Z2459 u64 64) u176 176),Z3868⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4126,(R u1 Z91 1),(R u1 Z91 1)⟩,Z941,(R u100 Z1750 100),(R u120 Z2897 120)⟩,⟨Z405,(R Z1154 u151 151),(R u101 Z1999 101),Z3328⟩,⟨Z565,Z1421,Z2370,Z3637⟩,⟨Z780,Z1540,(R (R Z2565 u58 58) u178 178),Z3924⟩⟩,⟨⟨Z147,(R Z985 u81 81),(R Z1817 u97 97),(R u123 (R u121 Z3027 121) 123)⟩,⟨Z465,Z1199,Z2052,Z3425⟩,⟨(R Z639 u5 5),Z1437,Z2392,Z3691⟩,⟨Z796,Z1562,(R (R Z2616 u59 59) u179 179),Z3954⟩⟩,⟨⟨(R u100 Z183 100),(R u21 Z1044 21),Z1905,(R Z3129 u53 53)⟩,⟨Z512,(R u120 Z1228 120),(R (R Z2218 u105 105) u108 108),Z3505⟩,⟨Z687,(R u85 Z1475 85),Z2417,Z3756⟩,⟨Z817,Z1584,(R u100 Z2689 100),(R (R Z4023 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4033,(R u1 Z5 1),(R u1 Z5 1)⟩,Z822,Z1589,Z2753⟩,⟨Z188,(R u85 Z1062 85),(R u37 Z1910 37),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z518,(R u57 Z1251 57),Z2276,Z3522⟩,⟨(R Z692 u142 142),Z1504,Z2427,Z3814⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4072,(R u65 Z62 65),(R u65 Z62 65)⟩,Z920,Z1637,Z2824⟩,⟨Z346,(R u85 Z1112 85),(R u37 Z1962 37),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z543,Z1355,Z2339,Z3603⟩,⟨(R Z749 u143 143),Z1525,(R (R Z2484 u108 108) u128 128),Z3902⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4138,(R u1 Z103 1),(R u1 Z103 1)⟩,Z954,Z1765,(R (R u120 Z2909 120) u128 128)⟩,⟨(R u1 Z417 1),(R u85 Z1168 85),(R (R Z2034 u36 36) u56 56),Z3380⟩,⟨(R (R Z588 u28 28) u140 140),Z1426,(R Z2380 u106 106),Z3645⟩,⟨Z785,Z1545,(R Z2590 u113 113),Z3933⟩⟩,⟨⟨Z158,Z995,(R (R u100 Z1868 100) u108 108),(R u123 (R u121 Z3038 121) 123)⟩,⟨(R Z481 u42 42),(R u120 Z1215 120),(R u120 Z2057 120),Z3446⟩,⟨Z645,Z1444,Z2401,Z3703⟩,⟨Z806,Z1570,Z2649,Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4041,(R u65 Z21 65),(R u65 Z21 65)⟩,Z883,Z1598,(R (R Z2776 u53 53) u56 56)⟩,⟨Z284,(R u21 Z1077 21),(R u101 Z1932 101),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨Z522,Z1305,(R u37 Z2285 37),Z3546⟩,⟨Z705,Z1511,Z2434,Z3820⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4115 u42 42) u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,Z925,(R Z1654 u128 128),(R u120 Z2837 120)⟩,⟨(R Z374 u136 136),(R u21 Z1132 21),(R u37 Z1972 37),Z3319⟩,⟨Z547,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2349,Z3610⟩,⟨Z772,Z1530,(R u57 Z2490 57),Z3909⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4147,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z962 u17 17),(R (R Z1788 u33 33) u36 36),(R u57 Z2924 57)⟩,⟨(R u65 Z434 65),Z1182,(R u120 Z2045 120),Z3412⟩,⟨Z612,Z1430,Z2385,Z3663⟩,⟨Z789,Z1554,Z2600,Z3943⟩⟩,⟨⟨Z175,(R (R Z1014 u28 28) u148 148),(R u37 Z1875 37),Z3052⟩,⟨Z491,Z1219,Z2170,Z3489⟩,⟨Z660,(R u21 Z1449 21),Z2409,Z3746⟩,⟨Z810,Z1576,(R u120 Z2674 120),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4050,(R u1 Z37 1),(R u1 Z37 1)⟩,Z898,Z1609,(R u120 Z2792 120)⟩,⟨Z293,(R u21 Z1083 21),(R u101 Z1938 101),(R (R Z3210 u122 122) u128 128)⟩,⟨Z531,(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2299 u173 173),Z3551⟩,⟨Z720,Z1515,Z2450,Z3825⟩⟩,⟨⟨⟨Z87,(R (R Z4122 u42 42) u106 106),Z87,Z87⟩,(R Z930 u81 81),(R Z1658 u128 128),(R u120 Z2841 120)⟩,⟨Z401,(R u21 Z1142 21),(R u101 Z1987 101),Z3325⟩,⟨Z556,(R u123 Z1377 123),Z2359,Z3632⟩,⟨Z777,Z1537,Z2548,Z3918⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4167,(R u65 Z130 65),(R u65 Z130 65)⟩,Z971,(R u100 Z1800 100),(R u57 Z2928 57)⟩,⟨Z459,Z1193,(R u120 (R u100 Z2049 100) 120),Z3418⟩,⟨(R Z616 u108 108),Z1434,Z2389,Z3670⟩,⟨Z793,Z1559,Z2610,Z3951⟩⟩,⟨⟨(R u100 Z180 100),Z1039,(R u101 Z1891 101),(R u57 Z3112 57)⟩,⟨Z502,(R u120 Z1224 120),(R (R Z2193 u59 59) u171 171),Z3500⟩,⟨Z674,(R u21 Z1458 21),Z2414,Z3752⟩,⟨Z814,Z1580,(R u120 (R u100 Z2685 100) 120),Z3978⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4058,(R u1 Z43 1),(R u1 Z43 1)⟩,Z903,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2796⟩,⟨(R Z326 u5 5),(R u85 Z1106 85),Z1958,Z3231⟩,⟨Z538,(R (R Z1338 u89 89) u122 122),(R (R Z2325 u105 105) u125 125),Z3598⟩,⟨Z731,Z1519,(R (R Z2460 u64 64) u176 176),Z3872⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4130,(R u1 Z92 1),(R u1 Z92 1)⟩,Z943,(R u100 Z1751 100),(R u120 Z2904 120)⟩,⟨(R u1 Z408 1),(R u85 Z1156 85),Z2009,Z3351⟩,⟨Z566,Z1422,Z2371,Z3639⟩,⟨Z781,Z1541,(R (R Z2567 u58 58) u178 178),(R (R Z3929 u42 42) u106 106)⟩⟩,⟨⟨Z149,(R Z988 u81 81),(R u100 Z1848 100),(R u123 (R u121 Z3028 121) 123)⟩,⟨Z470,(R Z1204 u56 56),(R u120 Z2053 120),Z3427⟩,⟨(R Z640 u5 5),Z1438,Z2394,Z3692⟩,⟨Z797,Z1563,(R (R Z2618 u59 59) u179 179),Z3958⟩⟩,⟨⟨Z184,(R u21 Z1046 21),(R u37 Z1906 37),Z3158⟩,⟨Z513,(R u57 Z1239 57),Z2229,Z3506⟩,⟨Z688,(R (R Z1496 u89 89) u125 125),Z2418,Z3774⟩,⟨Z818,Z1585,(R u120 (R u100 Z2690 100) 120),Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4035,(R u1 Z9 1),(R u1 Z9 1)⟩,Z823,Z1591,Z2770⟩,⟨(R Z270 u5 5),(R u85 Z1066 85),(R u37 Z1911 37),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z519,(R u57 Z1254 57),(R u37 Z2278 37),Z3524⟩,⟨(R Z693 u142 142),Z1506,Z2428,Z3816⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4077,(R u65 Z63 65),(R u65 Z63 65)⟩,Z921,Z1640,(R (R Z2827 u53 53) u56 56)⟩,⟨(R Z348 u69 69),Z1129,(R u37 Z1969 37),(R (R Z3261 u125 125) u128 128)⟩,⟨Z544,Z1358,Z2343,Z3604⟩,⟨Z761,Z1526,(R Z2485 u128 128),Z3903⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4140,(R u1 Z104 1),(R u1 Z104 1)⟩,Z956,Z1782,(R (R u120 Z2910 120) u128 128)⟩,⟨(R u1 Z420 1),(R u85 Z1169 85),(R u100 Z2042 100),Z3382⟩,⟨(R (R Z589 u28 28) u140 140),Z1427,(R Z2381 u106 106),Z3649⟩,⟨Z786,Z1546,(R (R Z2591 u113 113) u122 122),Z3937⟩⟩,⟨⟨(R Z164 u36 36),Z1001,(R (R u100 Z1869 100) u108 108),(R u123 (R u121 Z3039 121) 123)⟩,⟨(R Z484 u42 42),Z1216,(R u57 Z2076 57),Z3447⟩,⟨Z647,Z1445,Z2404,Z3706⟩,⟨Z807,Z1571,Z2651,Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4043,(R u65 Z25 65),(R u65 Z25 65)⟩,Z894,Z1599,(R (R Z2777 u53 53) u56 56)⟩,⟨Z287,(R u21 Z1078 21),(R u101 Z1934 101),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨Z524,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u37 Z2287 37),Z3547⟩,⟨Z706,Z1512,Z2435,Z3821⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4116 u42 42) u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,Z926,(R Z1655 u128 128),(R u120 Z2838 120)⟩,⟨(R Z375 u136 136),(R u21 Z1133 21),(R u37 Z1974 37),Z3321⟩,⟨Z550,(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2351 u42 42),Z3611⟩,⟨Z773,Z1532,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3915⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4152,(R u65 Z125 65),(R u65 Z125 65)⟩,Z967,(R u100 Z1796 100),(R u57 Z2925 57)⟩,⟨(R u65 Z437 65),Z1187,Z2046,Z3413⟩,⟨(R Z613 u108 108),Z1431,Z2386,Z3665⟩,⟨Z790,Z1556,Z2601,Z3945⟩⟩,⟨⟨(R u100 Z176 100),(R (R Z1015 u28 28) u148 148),(R u37 Z1879 37),(R (R (R Z3104 u108 108) u122 122) u128 128)⟩,⟨Z496,(R u120 Z1221 120),Z2185,Z3491⟩,⟨(R Z666 u69 69),(R u21 Z1452 21),Z2411,Z3747⟩,⟨Z811,Z1577,(R u120 (R u100 Z2679 100) 120),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4054 u42 42) u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,Z899,Z1614,(R u120 Z2793 120)⟩,⟨(R Z296 u69 69),(R u21 Z1085 21),(R u101 Z1939 101),Z3211⟩,⟨Z532,(R Z1335 u89 89),(R u101 Z2304 101),Z3555⟩,⟨Z721,Z1516,(R (R Z2456 u64 64) u176 176),Z3854⟩⟩,⟨⟨⟨Z88,(R (R Z4123 u42 42) u106 106),Z88,Z88⟩,(R Z932 u81 81),Z1712,(R u120 Z2842 120)⟩,⟨Z403,(R u21 Z1143 21),(R u101 Z1995 101),Z3326⟩,⟨Z557,(R u123 Z1385 123),Z2365,Z3633⟩,⟨Z778,Z1538,(R (R Z2562 u58 58) u178 178),Z3919⟩⟩,⟨⟨Z141,Z980,(R u100 Z1801 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z460,Z1194,(R u100 Z2050 100),Z3422⟩,⟨(R Z617 u108 108),Z1435,Z2390,Z3689⟩,⟨Z794,Z1560,Z2613,Z3952⟩⟩,⟨⟨Z181,Z1040,(R u101 Z1895 101),(R u57 Z3117 57)⟩,⟨(R Z507 u106 106),(R u120 Z1226 120),(R (R Z2194 u59 59) u171 171),Z3501⟩,⟨Z681,(R u21 Z1462 21),Z2415,Z3753⟩,⟨Z815,Z1582,(R u120 Z2686 120),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4063,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z904 u17 17),(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2804 u117 117)⟩,⟨Z331,(R u85 Z1107 85),(R u37 Z1959 37),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z539,(R (R Z1339 u89 89) u122 122),Z2329,Z3599⟩,⟨Z743,Z1520,(R (R Z2461 u64 64) u176 176),Z3895⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4132,(R u1 Z99 1),(R u1 Z99 1)⟩,Z944,(R u100 Z1754 100),(R (R u120 Z2906 120) u128 128)⟩,⟨(R u1 Z411 1),(R u85 Z1157 85),Z2011,Z3372⟩,⟨Z567,Z1423,Z2375,Z3641⟩,⟨Z782,Z1542,Z2579,Z3930⟩⟩,⟨⟨Z152,Z989,(R (R u100 Z1865 100) u108 108),(R u123 (R u121 Z3029 121) 123)⟩,⟨Z471,(R Z1205 u56 56),(R u120 (R u100 Z2054 100) 120),Z3428⟩,⟨(R Z642 u5 5),Z1439,Z2395,Z3694⟩,⟨Z801,Z1565,(R (R Z2619 u59 59) u179 179),Z3959⟩⟩,⟨⟨(R u100 Z185 100),(R u21 Z1050 21),(R u37 Z1907 37),Z3167⟩,⟨Z515,(R u57 Z1242 57),Z2230,Z3517⟩,⟨Z689,Z1500,Z2421,Z3810⟩,⟨Z819,Z1586,(R u120 Z2691 120),Z4025⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R Z4039 u42 42) u106 106),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z825,Z1595,Z2771⟩,⟨(R Z271 u5 5),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1913 37),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z520,(R Z1256 u17 17),(R u37 Z2281 37),Z3525⟩,⟨(R Z695 u142 142),Z1507,Z2429,Z3817⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4078,(R u65 Z64 65),(R u65 Z64 65)⟩,Z923,Z1649,(R (R Z2829 u53 53) u56 56)⟩,⟨(R Z349 u69 69),(R u21 Z1130 21),(R u37 Z1970 37),Z3317⟩,⟨Z545,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2344,Z3606⟩,⟨Z764,Z1527,(R (R Z2486 u108 108) u128 128),(R (R Z3907 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4141,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z957 u17 17),Z1785,(R (R u120 Z2911 120) u128 128)⟩,⟨(R u1 Z421 1),(R u85 Z1171 85),(R u120 (R u100 Z2043 100) 120),Z3384⟩,⟨(R (R Z590 u28 28) u140 140),Z1428,Z2382,Z3651⟩,⟨Z787,Z1550,(R (R Z2592 u113 113) u122 122),Z3939⟩⟩,⟨⟨Z172,(R (R Z1011 u28 28) u148 148),(R (R u100 Z1870 100) u108 108),(R u123 (R u121 Z3040 121) 123)⟩,⟨Z486,(R u120 Z1217 120),(R u57 Z2080 57),Z3475⟩,⟨Z648,Z1446,Z2406,Z3742⟩,⟨Z808,Z1572,Z2656,Z3966⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4047,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z896,Z1606,(R u120 Z2790 120)⟩,⟨Z288,(R u21 Z1080 21),(R u101 Z1936 101),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨Z528,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u37 Z2290 37),Z3548⟩,⟨Z718,Z1513,Z2437,Z3823⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4117 u42 42) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,Z927,(R Z1656 u128 128),(R u120 Z2839 120)⟩,⟨(R Z376 u136 136),(R u21 Z1140 21),(R Z1983 u167 167),Z3322⟩,⟨Z551,Z1373,(R Z2354 u42 42),Z3612⟩,⟨Z774,Z1533,Z2541,Z3916⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4153,(R u65 Z126 65),(R u65 Z126 65)⟩,Z968,(R u100 Z1797 100),(R u57 Z2926 57)⟩,⟨(R u65 Z443 65),Z1188,(R u120 Z2047 120),Z3415⟩,⟨(R Z614 u108 108),Z1432,Z2387,Z3666⟩,⟨Z791,Z1557,Z2604,Z3946⟩⟩,⟨⟨(R u100 Z177 100),Z1037,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z3106 57)⟩,⟨Z497,Z1222,Z2188,Z3495⟩,⟨Z671,(R u21 Z1455 21),Z2412,Z3749⟩,⟨Z812,Z1578,(R u120 Z2680 120),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4055,(R u1 Z39 1),(R u1 Z39 1)⟩,Z901,(R (R Z1627 u28 28) u160 160),(R u120 Z2794 120)⟩,⟨(R Z297 u69 69),(R u85 Z1103 85),(R u101 Z1941 101),Z3226⟩,⟨Z533,(R (R Z1336 u89 89) u122 122),(R u101 Z2311 101),Z3557⟩,⟨Z723,Z1517,(R (R Z2458 u64 64) u176 176),Z3866⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4125,(R u1 Z90 1),(R u1 Z90 1)⟩,Z936,(R (R (R Z1734 u33 33) u36 36) u42 42),(R Z2858 u117 117)⟩,⟨Z404,(R u21 Z1144 21),(R u101 Z1996 101),Z3327⟩,⟨Z559,(R Z1388 u89 89),Z2369,Z3635⟩,⟨Z779,Z1539,(R (R Z2563 u58 58) u178 178),Z3922⟩⟩,⟨⟨Z146,(R Z983 u81 81),Z1809,(R u123 (R u121 Z3026 121) 123)⟩,⟨Z462,Z1196,(R u120 Z2051 120),Z3424⟩,⟨Z621,Z1436,Z2391,Z3690⟩,⟨Z795,Z1561,(R (R Z2615 u59 59) u179 179),Z3953⟩⟩,⟨⟨(R u100 Z182 100),Z1041,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z3118 57)⟩,⟨(R Z510 u106 106),(R u120 Z1227 120),(R (R Z2195 u59 59) u171 171),Z3503⟩,⟨Z684,(R Z1470 u157 157),Z2416,Z3755⟩,⟨Z816,Z1583,(R u100 Z2687 100),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4064,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z906 u17 17),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2806⟩,⟨Z334,(R u85 Z1108 85),(R u37 Z1960 37),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z541,Z1341,Z2332,Z3601⟩,⟨(R Z746 u143 143),Z1521,(R (R Z2482 u108 108) u128 128),Z3896⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4133,(R u1 Z100 1),(R u1 Z100 1)⟩,Z945,Z1757,(R (R u120 Z2907 120) u128 128)⟩,⟨(R u1 Z414 1),(R u85 Z1159 85),Z2020,Z3373⟩,⟨Z570,Z1424,(R Z2377 u106 106),Z3642⟩,⟨Z783,Z1543,(R (R Z2588 u113 113) u122 122),Z3931⟩⟩,⟨⟨Z153,Z990,(R (R u100 Z1866 100) u108 108),(R u123 (R u121 Z3036 121) 123)⟩,⟨Z473,(R Z1206 u56 56),(R u100 Z2055 100),Z3430⟩,⟨(R Z643 u5 5),Z1440,Z2398,Z3696⟩,⟨Z804,Z1566,(R Z2643 u113 113),Z3960⟩⟩,⟨⟨(R u100 Z186 100),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1908 37),Z3168⟩,⟨Z516,(R u57 Z1245 57),Z2233,Z3519⟩,⟨Z690,Z1501,Z2424,Z3811⟩,⟨Z820,Z1587,(R u120 (R u100 Z2692 100) 120),Z4026⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
